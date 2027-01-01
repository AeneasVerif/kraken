/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Init.Omega

/-!
# Pure Arithmetic, Prefix-Fold, & Spec Helpers for Exports 5 & 6
  (`BRep/Proofs/NurbsSsiPrunePairHelpers.lean`)

Reusable BitVec, memory, patch-grid prefix, integer-bound, and spec-witness lemmas supporting
`BRep/Proofs/NurbsSsiPrunePairWp.lean` (`<= std3`, `0 sorry`, `0 maxHeartbeats`).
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
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Load/Store, Join-Order, & BitVec Helpers -/

public theorem ns_wp_load64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a a' v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (heq : a' = a) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a') k) m := by
  rw [heq]; exact ⟨v, h, hk⟩

public theorem ns_wp_let {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs}
    (h : op.wp (fun r => wp Γ Q X (k r) m)) :
    wp Γ Q X (Expr.let_ op k) m := h

public theorem ns_wp_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs}
    (ht : c = true → wp Γ Q X t m) (he : c = false → wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz (Arg.var c) t e) m := ⟨ht, he⟩

public theorem ns_surfRo_fields {p : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (h : NurbsSsiSurfRoAt p s m) :
    s.kind < 2 ^ 32 ∧ NurbsSsiInI64 s.r1 ∧ NurbsSsiInI64 s.r2 ∧
    loadVal m i32 (p + 4#64) = some (BitVec.ofNat 32 s.kind) ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 s.frameScale) ∧
    loadVal m i64 (p + 112#64) = some (BitVec.ofInt 64 s.r1) ∧
    loadVal m i64 (p + 120#64) = some (BitVec.ofInt 64 s.r2) := by
  rcases h with ⟨_, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, hr1, hr2,
    _, lK, lS, _, _, _, _, _, _, _, _, _, _, _, _, lR1, lR2⟩
  exact ⟨hk, hr1, hr2, lK, lS, lR1, lR2⟩

public theorem ns_wp_store64_any {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a w0 : BitVec 64} {vArg : Arg Val i64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (h : (cell64 a w0 ⋆ R) m)
    (hk : ∀ m', (cell64 a vArg.val ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) vArg (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := store_cell64 vArg.val h; exact ⟨st, hk _ hm'⟩

public theorem ns_join_same_rev {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs} (P : Tup Val ts → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs, P xs → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs, P xs → wp Γ Q X ((bodies (J, ())).get Member.here xs) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  FC.Ext.wp_join_same P hbody hentry

public theorem ns_join0_same_rev {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs} (P : Prop)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X ((bodies (J, ())).get Member.here ()) m) :
    wp Γ Q X (Expr.group bodies entry) m :=
  FC.Ext.wp_join0_same P hbody hentry

public theorem ns_word64Slots_unpack1 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NurbsSsiWord64Slots p 1 ⋆ R) m) : ∃ w0 : BitVec 64, (cell64 p w0 ⋆ R) m := by
  simp only [NurbsSsiWord64Slots] at h
  obtain ⟨w0, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  exact ⟨w0, by fperm h⟩

public theorem ns_bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h
               rwa [ns_bv64_ofNat_toNat ha, ns_bv64_ofNat_toNat hb] at this,
   fun h => by subst h; rfl⟩

public theorem ns_zext32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem ns_k_eq {k n : Nat} (hk : k < 2 ^ 32) (hn : n < 2 ^ 64)
    (h : (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 n) : k = n := by
  rw [ns_zext32_ofNat hk] at h; exact (ns_bv64_ofNat_eq_iff (by omega) hn).mp h

public theorem ns_k_ne {k n : Nat} (hk : k < 2 ^ 32)
    (h : ¬ (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 n) : k ≠ n := by
  rw [ns_zext32_ofNat hk] at h; exact fun he => h (by rw [he])

public theorem ns_kind_gt_3 {k : Nat} (hk : k < 2 ^ 32)
    (h : 3 % 2 ^ 64 < k % 2 ^ 32 % 2 ^ 64) : ¬ (k ≤ vkabSurfSphere) := by
  have h3 : 3 % 2 ^ 64 = 3 := rfl
  rw [h3, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)] at h
  unfold vkabSurfSphere; omega

public theorem ns_kind_le_3 {k : Nat} (hk : k < 2 ^ 32)
    (h : ¬ 3 % 2 ^ 64 < k % 2 ^ 32 % 2 ^ 64) : k ≤ vkabSurfSphere := by
  have h3 : 3 % 2 ^ 64 = 3 := rfl
  rw [h3, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)] at h
  unfold vkabSurfSphere; omega

public theorem ns_shift256_ok {v : Int} (hv : NurbsSsiInI64 v)
    (h : ¬ BitVec.toNat (512 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64) :
    nurbsSsiInSym v 256 := by
  have h1 : BitVec.toNat (256 : BitVec 64) = 256 := rfl
  have h2 : BitVec.toNat (512 : BitVec 64) = 512 := rfl
  rw [h1, h2] at h
  exact (ns_bv64_shift_le_iff hv (B := 256) (by decide)).mp (by omega)

public theorem ns_shift256_fail {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.toNat (512 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (256 : BitVec 64)) % 2 ^ 64) :
    ¬ nurbsSsiInSym v 256 := by
  have h1 : BitVec.toNat (256 : BitVec 64) = 256 := rfl
  have h2 : BitVec.toNat (512 : BitVec 64) = 512 := rfl
  rw [h1, h2] at h
  exact fun hb => by
    have := (ns_bv64_shift_le_iff hv (B := 256) (by decide)).mpr hb; omega

public theorem ns_ule_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a % 2 ^ 64 ≤ b % 2 ^ 64) : a ≤ b := by
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

public theorem ns_ule_nat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : ¬ a % 2 ^ 64 ≤ b % 2 ^ 64) : b < a := by
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega

public theorem ns_ult3_true {a : Nat} (ha : a < 2 ^ 64)
    (h : a % 2 ^ 64 < BitVec.toNat (3 : BitVec 64)) : a < 3 := by
  have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  rw [h3, Nat.mod_eq_of_lt ha] at h; exact h

public theorem ns_ult3_false {a : Nat} (ha : a < 2 ^ 64)
    (h : ¬ a % 2 ^ 64 < BitVec.toNat (3 : BitVec 64)) : 3 ≤ a := by
  have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  rw [h3, Nat.mod_eq_of_lt ha] at h; omega

public theorem ns_flag_t {b : Bool} (h : ¬ (if b then 1#64 else 0#64) = 0#64) : b = true := by
  cases b <;> simp at h ⊢

public theorem ns_flag_f {b : Bool} (h : (if b then 1#64 else 0#64) = 0#64) : b = false := by
  cases b <;> simp at h ⊢

public theorem ns_step_mu {n lim : Nat} (h : n < lim) (hL : lim < 2 ^ 64) :
    lim - (BitVec.ofNat 64 n + 1#64).toNat < lim - (BitVec.ofNat 64 n).toNat := by
  rw [bv_add_ofNat_toNat (by rw [ns_bv64_ofNat_toNat (by omega)]; omega),
      ns_bv64_ofNat_toNat (by omega)]; omega

public theorem ns_step_bv (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv_add_ofNat]

public theorem ns_slt_true {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true) : a < b := by
  rw [ns_bv64_slt_iff ha hb] at h; exact of_decide_eq_true h

public theorem ns_slt_false {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : b ≤ a := by
  rw [ns_bv64_slt_iff ha hb] at h; have := of_decide_eq_false h; omega

public theorem ns_sle_true {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true) : a ≤ b := by
  rw [ns_bv64_sle_iff ha hb] at h; exact of_decide_eq_true h

public theorem ns_sle_false {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : b < a := by
  rw [ns_bv64_sle_iff ha hb] at h; have := of_decide_eq_false h; omega

public theorem ns_sle_not_le {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : ¬ (a ≤ b) := by
  have := ns_sle_false ha hb h; omega

public theorem ns_inI64_zero : NurbsSsiInI64 0 := by unfold NurbsSsiInI64; omega

public theorem ns_lt {a b B : Int} (ha : nurbsSsiInSym a B) (hb : nurbsSsiInSym b B)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true)
    (hB : B < 2 ^ 63 := by decide) : a < b :=
  ns_slt_true (ns_inI64_of_sym ha hB) (ns_inI64_of_sym hb hB) h

public theorem ns_ge {a b B : Int} (ha : nurbsSsiInSym a B) (hb : nurbsSsiInSym b B)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false)
    (hB : B < 2 ^ 63 := by decide) : ¬ (a < b) := by
  have := ns_slt_false (ns_inI64_of_sym ha hB) (ns_inI64_of_sym hb hB) h; omega

public theorem ns_bv64_shl2_add {i j : Nat} (hi : i < 4) (hj : j < 4) :
    (BitVec.ofNat 64 i <<< 2) + BitVec.ofNat 64 j = BitVec.ofNat 64 (i * 4 + j) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, ns_bv64_ofNat_toNat (by omega),
      ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega), Nat.shiftLeft_eq]
  omega

public theorem ns_dir_extract {dir axis : Nat} (hd : dir ≤ 1) (ha : axis < 3) :
    BitVec.ofNat 64 (dir * 4 + axis) >>> 2 = BitVec.ofNat 64 dir := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
      Nat.shiftRight_eq_div_pow]
  omega

public theorem ns_dir_extract_mod {dir axis : Nat} (hd : dir ≤ 1) (ha : axis < 3) :
    BitVec.ofNat 64 (dir * 4 + axis) >>> (BitVec.toNat (2 : BitVec 64) % 64) =
      BitVec.ofNat 64 dir :=
  ns_dir_extract hd ha

public theorem ns_axis_extract {dir axis : Nat} (hd : dir ≤ 1) (ha : axis < 3) :
    BitVec.ofNat 64 (dir * 4 + axis) &&& (3 : BitVec 64) = BitVec.ofNat 64 axis := by
  have h := bv_and_pow2_sub_one (a := dir * 4 + axis) (k := 2) (by omega)
  have h3 : BitVec.ofNat 64 (2 ^ 2 - 1) = (3 : BitVec 64) := rfl
  rw [h3] at h; rw [h]; congr 1; omega

public theorem ns_patch_ctrl_addr (p : BitVec 64) {idx : Nat} (hidx : idx < 16) :
    p + (16 : BitVec 64) + BitVec.ofNat 64 idx * (32 : BitVec 64) =
      p + BitVec.ofNat 64 (16 + 32 * idx) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
      show (32 : BitVec 64).toNat = 32 from rfl, ns_bv64_ofNat_toNat (by omega),
      ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

public theorem ns_patch_ctrl0_addr (p : BitVec 64) :
    p + (16 : BitVec 64) + (0 : BitVec 64) * (32 : BitVec 64) =
      p + BitVec.ofNat 64 (16 + 32 * (0 * 4 + 0)) :=
  ns_patch_ctrl_addr p (idx := 0) (by decide)

public theorem ns_patch_idx_addr (p : BitVec 64) {i j : Nat} (hi : i < 4) (hj : j < 4) :
    p + (16 : BitVec 64) + (BitVec.ofNat 64 i <<< 2 + BitVec.ofNat 64 j) * (32 : BitVec 64) =
      p + BitVec.ofNat 64 (16 + 32 * (i * 4 + j)) := by
  rw [ns_bv64_shl2_add hi hj]; exact ns_patch_ctrl_addr p (by omega)

public theorem ns_patch_idx_step_addr (p : BitVec 64) {i j step : Nat}
    (hi : i < 4) (hj : j < 4) (hs : i * 4 + j + step < 16) :
    p + (16 : BitVec 64) +
        (BitVec.ofNat 64 i <<< 2 + BitVec.ofNat 64 j + BitVec.ofNat 64 step) * (32 : BitVec 64) =
      p + BitVec.ofNat 64 (16 + 32 * (i * 4 + j + step)) := by
  rw [ns_bv64_shl2_add hi hj, bv_add_ofNat]; exact ns_patch_ctrl_addr p hs

public theorem ns_bv64_negLim :
    (0 : BitVec 64) - (268435456 : BitVec 64) = BitVec.ofInt 64 (-nurbsSsiNormShiftLim) := by
  decide

/-! ## 2. Pure Spec-Witness & Integer-Bound Lemmas -/

public theorem ns_fdiv_spec {v : Int} {d : Nat} {dBv : BitVec 64} {m : Mem 64} {Q : Cont [i64]}
    {X : XPost} (hv : nurbsSsiInSym v (2 ^ 61))
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiFloorDiv v d), ()) m)
    (hd1 : 1 ≤ d := by decide) (hdLt : d < 2 ^ 62 := by decide)
    (hdBv : dBv = BitVec.ofNat 64 d := by rfl) :
    nurbsSsiFloorDivSpec (BitVec.ofInt 64 v, dBv, ()) m Q X :=
  ⟨v, d, hv, hd1, hdLt, rfl, hdBv, hQ⟩

public theorem ns_cdiv_spec {v : Int} {d : Nat} {dBv : BitVec 64} {m : Mem 64} {Q : Cont [i64]}
    {X : XPost} (hv : nurbsSsiInSym v (2 ^ 61))
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiCeilDiv v d), ()) m)
    (hd1 : 1 ≤ d := by decide) (hdLt : d < 2 ^ 62 := by decide)
    (hdBv : dBv = BitVec.ofNat 64 d := by rfl) :
    nurbsSsiCeilDivSpec (BitVec.ofInt 64 v, dBv, ()) m Q X :=
  ⟨v, d, hv, hd1, hdLt, rfl, hdBv, hQ⟩

public theorem ns_localHl_spec {s : VkabSurfModel} {pt : NurbsSsiCtrlPtModel}
    {sPtr ptPtr : BitVec 64} {m : Mem 64} {Q : Cont [i64]} {X : XPost} (ax : Nat)
    (hs : NurbsSsiAnalyticSurfValid s)
    (hpt : nurbsSsiInSym pt.wx 4096 ∧ nurbsSsiInSym pt.wy 4096 ∧
      nurbsSsiInSym pt.wz 4096 ∧ 1 ≤ pt.w ∧ pt.w ≤ 64) (hax : ax < 3)
    (hSRo : NurbsSsiSurfRoAt sPtr s m) (hPRo : NurbsSsiCtrlPtRoAt ptPtr pt m)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiLocalHl s pt ax), ()) m) :
    nurbsSsiLocalHlSpec (sPtr, ptPtr, BitVec.ofNat 64 ax, ()) m Q X :=
  ⟨s, pt, ax, hs, hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2, hax, rfl, hSRo, hPRo, hQ⟩

public theorem ns_tan_spec {pm : NurbsSsiPatchModel} {pPtr daBv : BitVec 64} {m : Mem 64}
    {Q : Cont [i64]} {X : XPost} (d ax : Nat) (im : Bool)
    (hp : NurbsSsiPatchValid pm 4096 64) (hd : d ≤ 1) (hax : ax < 3)
    (hda : daBv = BitVec.ofNat 64 (d * 4 + ax)) (hPRo : NurbsSsiPatchActiveRoAt pPtr pm m)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiPatchTanBound pm d ax im), ()) m) :
    nurbsSsiPatchTanBoundSpec (pPtr, daBv, if im then 1#64 else 0#64, ()) m Q X :=
  ⟨pm, d, ax, im, hp, hd, hax, hda, rfl, hPRo, hQ⟩

public theorem ns_mul_sym_bound {a b A B : Int} (hB : 0 ≤ B)
    (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B) : nurbsSsiInSym (a * b) (A * B) := by
  unfold nurbsSsiInSym at ha hb ⊢
  by_cases h0 : 0 ≤ a
  · have := Int.mul_le_mul_of_nonneg_left hb.2 h0; have := Int.mul_le_mul_of_nonneg_right ha.2 hB
    have := Int.mul_le_mul_of_nonneg_left hb.1 h0
    have : a * (-B) = -(a * B) := by grind
    have : A * (-B) = -(A * B) := by grind
    omega
  · have hna : 0 ≤ -a := by omega
    have := Int.mul_le_mul_of_nonneg_left hb.2 hna
    have := Int.mul_le_mul_of_nonneg_right (show -a ≤ A by omega) hB
    have := Int.mul_le_mul_of_nonneg_left hb.1 hna
    have : (-a) * b = -(a * b) := by grind
    have : (-a) * (-B) = a * B := by grind
    have : (-a) * B = -(a * B) := by grind
    omega

public theorem ns_ivMul_spec_of_sym {aLo aHi bLo bHi A B : Int} (isMax : Bool)
    {m : Mem 64} {Q : Cont [i64]} {X : XPost}
    (ha0 : nurbsSsiInSym aLo A) (ha1 : nurbsSsiInSym aHi A)
    (hb0 : nurbsSsiInSym bLo B) (hb1 : nurbsSsiInSym bHi B)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiIvMul aLo aHi bLo bHi isMax), ()) m)
    (hA : A < 2 ^ 63 := by decide) (hB0 : 0 ≤ B := by decide)
    (hB : B < 2 ^ 63 := by decide) (hAB : A * B < 2 ^ 63 := by decide) :
    nurbsSsiIvMulSpec (BitVec.ofInt 64 aLo, BitVec.ofInt 64 aHi,
      BitVec.ofInt 64 bLo, BitVec.ofInt 64 bHi, if isMax then 1#64 else 0#64, ()) m Q X :=
  ⟨aLo, aHi, bLo, bHi, isMax, ns_inI64_of_sym ha0 hA, ns_inI64_of_sym ha1 hA,
   ns_inI64_of_sym hb0 hB, ns_inI64_of_sym hb1 hB,
   ns_inI64_of_sym (ns_mul_sym_bound hB0 ha0 hb0) hAB,
   ns_inI64_of_sym (ns_mul_sym_bound hB0 ha0 hb1) hAB,
   ns_inI64_of_sym (ns_mul_sym_bound hB0 ha1 hb0) hAB,
   ns_inI64_of_sym (ns_mul_sym_bound hB0 ha1 hb1) hAB, rfl, rfl, rfl, rfl, rfl, hQ⟩

public theorem ns_floorDiv_sym_of_mul {v B : Int} {d : Nat} (hd : 0 < d) (_hB : 0 ≤ B)
    (hv : nurbsSsiInSym v ((d : Int) * B)) : nurbsSsiInSym (nurbsSsiFloorDiv v d) B := by
  have hfl := nurbsSsi_floorDiv_spec (v := v) hd; unfold nurbsSsiInSym at hv ⊢
  constructor
  · refine Classical.byContradiction fun hlt => ?_
    have := Int.mul_le_mul_of_nonneg_right (show nurbsSsiFloorDiv v d + 1 ≤ -B by omega)
      (show (0 : Int) ≤ d by omega)
    have : (-B) * (d : Int) = -((d : Int) * B) := by grind
    omega
  · refine Classical.byContradiction fun hgt => ?_
    have := Int.mul_le_mul_of_nonneg_right (show B + 1 ≤ nurbsSsiFloorDiv v d by omega)
      (show (0 : Int) ≤ d by omega)
    have : (B + 1) * (d : Int) = (d : Int) * B + (d : Int) := by grind
    omega

public theorem ns_ceilDiv_sym_of_mul {v B : Int} {d : Nat} (hd : 0 < d) (hB : 0 ≤ B)
    (hv : nurbsSsiInSym v ((d : Int) * B)) : nurbsSsiInSym (nurbsSsiCeilDiv v d) B := by
  have h := ns_floorDiv_sym_of_mul (v := -v) hd hB (by unfold nurbsSsiInSym at *; omega)
  unfold nurbsSsiFloorDiv nurbsSsiInSym at h; unfold nurbsSsiCeilDiv nurbsSsiInSym; omega

public theorem ns_ctrlComp_sym {pt : NurbsSsiCtrlPtModel} {B : Int} {axis : Nat} (hax : axis < 3)
    (hx : nurbsSsiInSym pt.wx B) (hy : nurbsSsiInSym pt.wy B) (hz : nurbsSsiInSym pt.wz B) :
    nurbsSsiInSym (nurbsSsiCtrlComp pt axis) B := by
  unfold nurbsSsiCtrlComp
  by_cases h0 : axis = 0
  · simp [h0, hx]
  · by_cases h1 : axis = 1
    · simp [h1, hy]
    · have h2 : axis = 2 := by omega
      simp [h2, hz]

public theorem ns_localHl_bound {s : VkabSurfModel} {pt : NurbsSsiCtrlPtModel} {axis : Nat}
    (hs : NurbsSsiAnalyticSurfValid s)
    (hpt : nurbsSsiInSym pt.wx 4096 ∧ nurbsSsiInSym pt.wy 4096 ∧
      nurbsSsiInSym pt.wz 4096 ∧ 1 ≤ pt.w ∧ pt.w ≤ 64) :
    nurbsSsiInSym (nurbsSsiLocalHl s pt axis) (pt.w * 983040) := by
  rcases hs.1 with ⟨_, _, hcx, hcy, hcz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, _⟩
  rcases hpt with ⟨hpx, hpy, hpz, hpw1, _⟩
  have hDot (ax ay az : Int) (hax : nurbsSsiInSym ax 64) (hay : nurbsSsiInSym ay 64)
      (haz : nurbsSsiInSym az 64) :
      nurbsSsiInSym ((pt.wx - pt.w * s.cx) * ax + (pt.wy - pt.w * s.cy) * ay +
        (pt.wz - pt.w * s.cz) * az) (pt.w * 983040) := by
    have h1 := ns_mul_sym_bound (by decide) hpx hax; have h2 := ns_mul_sym_bound (by decide) hpy hay
    have h3 := ns_mul_sym_bound (by decide) hpz haz; have h4 := ns_mul_sym_bound (by decide) hcx hax
    have h5 := ns_mul_sym_bound (by decide) hcy hay; have h6 := ns_mul_sym_bound (by decide) hcz haz
    have h7 := ns_mul_sym_bound (B := 196608) (by decide)
      (show nurbsSsiInSym pt.w pt.w by unfold nurbsSsiInSym; omega)
      (show nurbsSsiInSym (s.cx * ax + s.cy * ay + s.cz * az) 196608 by
        unfold nurbsSsiInSym at h4 h5 h6 ⊢; omega)
    have hId : (pt.wx - pt.w * s.cx) * ax + (pt.wy - pt.w * s.cy) * ay +
        (pt.wz - pt.w * s.cz) * az =
      (pt.wx * ax + pt.wy * ay + pt.wz * az) - pt.w * (s.cx * ax + s.cy * ay + s.cz * az) := by
      grind
    rw [hId]; unfold nurbsSsiInSym at h1 h2 h3 h7 ⊢; omega
  unfold nurbsSsiLocalHl
  split
  · exact hDot _ _ _ hux huy huz
  · split
    · exact hDot _ _ _ hvx hvy hvz
    · exact hDot _ _ _ hwx hwy hwz

public theorem ns_ivMul_sym_bound {aLo aHi bLo bHi A B : Int} (hB : 0 ≤ B)
    (ha0 : nurbsSsiInSym aLo A) (ha1 : nurbsSsiInSym aHi A)
    (hb0 : nurbsSsiInSym bLo B) (hb1 : nurbsSsiInSym bHi B) (isMax : Bool) :
    nurbsSsiInSym (nurbsSsiIvMul aLo aHi bLo bHi isMax) (A * B) := by
  have := ns_mul_sym_bound hB ha0 hb0; have := ns_mul_sym_bound hB ha0 hb1
  have := ns_mul_sym_bound hB ha1 hb0; have := ns_mul_sym_bound hB ha1 hb1
  unfold nurbsSsiIvMul
  cases isMax <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
    repeat (first | assumption | split)

public theorem ns_minSq_bound {lo hi B : Int} (hB : 0 ≤ B)
    (h0 : nurbsSsiInSym lo B) (h1 : nurbsSsiInSym hi B) :
    0 ≤ nurbsSsiMinSq lo hi ∧ nurbsSsiMinSq lo hi ≤ B * B := by
  have s0 := ns_mul_sym_bound hB h0 h0; have s1 := ns_mul_sym_bound hB h1 h1
  unfold nurbsSsiInSym at s0 s1; unfold nurbsSsiMinSq
  split
  · exact ⟨Int.mul_nonneg (by omega) (by omega), s0.2⟩
  · split
    · exact ⟨by have : (-hi) * (-hi) = hi * hi := by grind
                rw [← this]; exact Int.mul_nonneg (by omega) (by omega), s1.2⟩
    · exact ⟨by omega, Int.mul_nonneg hB hB⟩

public theorem ns_maxSq_bound {lo hi B : Int} (hB : 0 ≤ B)
    (h0 : nurbsSsiInSym lo B) (h1 : nurbsSsiInSym hi B) :
    0 ≤ nurbsSsiMaxSq lo hi ∧ nurbsSsiMaxSq lo hi ≤ B * B := by
  have s0 := ns_mul_sym_bound hB h0 h0; have s1 := ns_mul_sym_bound hB h1 h1
  have hnn (x : Int) : 0 ≤ x * x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have : (-x) * (-x) = x * x := by grind
      rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
  unfold nurbsSsiInSym at s0 s1; unfold nurbsSsiMaxSq; dsimp only
  split
  · exact ⟨hnn lo, s0.2⟩
  · exact ⟨hnn hi, s1.2⟩

/-! ## 3. Patch-Grid Prefix, List Min/Max, & Prune/Pair Model Lemmas -/

@[expose] public def nsPatchPrefix (dv i j : Nat) : List (Nat × Nat) :=
  ((List.range i).flatMap fun i' => (List.range (dv + 1)).map fun j' => (i', j')) ++
  ((List.range j).map fun j' => (i, j'))

public theorem nsPatchPrefix_step_j (dv i j : Nat) :
    nsPatchPrefix dv i (j + 1) = nsPatchPrefix dv i j ++ [(i, j)] := by
  unfold nsPatchPrefix
  rw [List.range_succ (n := j), List.map_append, List.map_singleton, List.append_assoc]

public theorem nsPatchPrefix_step_i (dv i : Nat) :
    nsPatchPrefix dv (i + 1) 0 = nsPatchPrefix dv i (dv + 1) := by
  unfold nsPatchPrefix
  simp only [List.range_zero, List.map_nil, List.append_nil, List.range_succ,
    List.flatMap_append, List.flatMap_singleton]

public theorem nsPatchPrefix_done (du dv : Nat) :
    nsPatchPrefix dv (du + 1) 0 = nurbsSsiPatchIndices du dv := by
  unfold nsPatchPrefix nurbsSsiPatchIndices
  simp only [List.range_zero, List.map_nil, List.append_nil]

public theorem nsPatchPrefix_mem {dv i j a b : Nat}
    (h : (a, b) ∈ nsPatchPrefix dv i j) : a ≤ i ∧ (a < i ∧ b ≤ dv ∨ a = i ∧ b < j) := by
  unfold nsPatchPrefix at h; rw [List.mem_append] at h
  rcases h with h1 | h2
  · rw [List.mem_flatMap] at h1; rcases h1 with ⟨i', hi', h2⟩
    rw [List.mem_map] at h2; rcases h2 with ⟨j', hj', heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    rw [List.mem_range] at hi' hj'; omega
  · rw [List.mem_map] at h2; rcases h2 with ⟨j', hj', heq⟩
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    rw [List.mem_range] at hj'; omega

public theorem ns_listMin_append_singleton (xs : List Int) (x : Int) (hne : xs ≠ []) :
    nurbsSsiListMin (xs ++ [x]) =
      if x < nurbsSsiListMin xs then x else nurbsSsiListMin xs := by
  cases xs with
  | nil => contradiction
  | cons _ _ =>
    simp only [List.cons_append, nurbsSsiListMin, List.foldl_append, List.foldl_cons,
      List.foldl_nil]; rfl

public theorem ns_listMax_append_singleton (xs : List Int) (x : Int) (hne : xs ≠ []) :
    nurbsSsiListMax (xs ++ [x]) =
      if nurbsSsiListMax xs < x then x else nurbsSsiListMax xs := by
  cases xs with
  | nil => contradiction
  | cons _ _ =>
    simp only [List.cons_append, nurbsSsiListMax, List.foldl_append, List.foldl_cons,
      List.foldl_nil]; rfl

public theorem ns_listMin_dup_head (v0 : Int) (vs : List Int) :
    nurbsSsiListMin (v0 :: v0 :: vs) = nurbsSsiListMin (v0 :: vs) := by
  simp only [nurbsSsiListMin, List.foldl_cons, Int.lt_irrefl, ↓reduceIte]

public theorem ns_listMax_dup_head (v0 : Int) (vs : List Int) :
    nurbsSsiListMax (v0 :: v0 :: vs) = nurbsSsiListMax (v0 :: vs) := by
  simp only [nurbsSsiListMax, List.foldl_cons, Int.lt_irrefl, ↓reduceIte]

public theorem ns_patchIndices_head (du dv : Nat) :
    ∃ rest, nurbsSsiPatchIndices du dv = (0, 0) :: rest := by
  unfold nurbsSsiPatchIndices
  have hr (n : Nat) : ∃ tl, List.range (n + 1) = 0 :: tl := by
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ k ih =>
      rcases ih with ⟨tl, htl⟩
      exact ⟨tl ++ [k + 1], by rw [List.range_succ, htl]; rfl⟩
  rcases hr du with ⟨tu, htu⟩; rcases hr dv with ⟨tv, htv⟩
  rw [htu, List.flatMap_cons, htv, List.map_cons]; exact ⟨_, rfl⟩

private theorem ns_fold_bound {f : Int → Int → Int} {lo hi : Int}
    (hf : ∀ a b, lo ≤ a ∧ a ≤ hi → lo ≤ b ∧ b ≤ hi → lo ≤ f a b ∧ f a b ≤ hi) :
    ∀ (vs : List Int) (v0 : Int), lo ≤ v0 ∧ v0 ≤ hi → (∀ x ∈ vs, lo ≤ x ∧ x ≤ hi) →
      lo ≤ vs.foldl f v0 ∧ vs.foldl f v0 ≤ hi
  | [], _, h0, _ => h0
  | v1 :: tl, v0, h0, hvs =>
    ns_fold_bound hf tl (f v0 v1) (hf v0 v1 h0 (hvs v1 List.mem_cons_self))
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx))

public theorem ns_listMin_bound {xs : List Int} {lo hi : Int} (hne : xs ≠ [])
    (hall : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : lo ≤ nurbsSsiListMin xs ∧ nurbsSsiListMin xs ≤ hi := by
  cases xs with
  | nil => contradiction
  | cons v0 vs =>
    exact ns_fold_bound (fun _ _ ha hb => by split <;> assumption) vs v0
      (hall v0 List.mem_cons_self) (fun x hx => hall x (List.mem_cons_of_mem _ hx))

public theorem ns_listMax_bound {xs : List Int} {lo hi : Int} (hne : xs ≠ [])
    (hall : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : lo ≤ nurbsSsiListMax xs ∧ nurbsSsiListMax xs ≤ hi := by
  cases xs with
  | nil => contradiction
  | cons v0 vs =>
    exact ns_fold_bound (fun _ _ ha hb => by split <;> assumption) vs v0
      (hall v0 List.mem_cons_self) (fun x hx => hall x (List.mem_cons_of_mem _ hx))

public theorem ns_patchAxisBound_sym {pm : NurbsSsiPatchModel} {axis : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 4096 64) (hax : axis < 3) :
    nurbsSsiInSym (nurbsSsiPatchAxisBound pm axis isMax) 4194304 := by
  rcases hp with ⟨_, _, _, _, _, hctrl⟩
  have hne : nurbsSsiPatchIndices pm.degU pm.degV ≠ [] := by
    rcases ns_patchIndices_head pm.degU pm.degV with ⟨_, h⟩; rw [h]; simp
  have hall : ∀ x ∈ (nurbsSsiPatchIndices pm.degU pm.degV).map (fun (i, j) =>
      let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
      let num := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale
      if !isMax then nurbsSsiFloorDiv num pt.w.toNat else nurbsSsiCeilDiv num pt.w.toNat),
      (-4194304 : Int) ≤ x ∧ x ≤ 4194304 := by
    intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨⟨i, j⟩, hm, rfl⟩
    rw [← nsPatchPrefix_done] at hm; have hmem := nsPatchPrefix_mem hm
    have hc := hctrl i j (by omega) (by omega)
    have hcomp := ns_ctrlComp_sym hax hc.1 hc.2.1 hc.2.2.1
    have hwPos : 0 < (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat := by omega
    have hwEq : ((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat : Int) =
        (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w := Int.toNat_of_nonneg (by omega)
    have hnum : nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis *
        nurbsSsiAabbScale) (((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w.toNat : Int) * 4194304) := by
      rw [hwEq]; unfold nurbsSsiInSym at hcomp ⊢; unfold nurbsSsiAabbScale
      have := Int.mul_le_mul_of_nonneg_right hc.2.2.2.1 (show (0 : Int) ≤ 4194304 by decide)
      omega
    cases isMax
    · exact ns_floorDiv_sym_of_mul hwPos (by decide) hnum
    · exact ns_ceilDiv_sym_of_mul hwPos (by decide) hnum
  unfold nurbsSsiPatchAxisBound nurbsSsiInSym
  cases isMax
  · simpa [nurbsSsiListMin] using ns_listMin_bound (by simp [hne]) hall
  · simpa [nurbsSsiListMax] using ns_listMax_bound (by simp [hne]) hall

public theorem ns_axis_ab_lt (axis : Nat) :
    (if axis = 0 then 1 else if axis = 1 then 2 else 0) < 3 ∧
    (if axis = 0 then 2 else if axis = 1 then 0 else 1) < 3 := by
  by_cases h0 : axis = 0
  · simp [h0]
  · by_cases h1 : axis = 1 <;> simp [h0, h1]


/-! ## 4. Prune, Tangent/Normal, & Patch-Pair Model Lemmas -/

@[expose] public def nsPruneAllPos (s : VkabSurfModel) (pm : NurbsSsiPatchModel)
    (xs : List (Nat × Nat)) : Bool :=
  if s.kind = vkabSurfPlane then
    xs.all fun (i, j) => decide (0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2)
  else true

@[expose] public def nsPruneAllNeg (s : VkabSurfModel) (pm : NurbsSsiPatchModel)
    (xs : List (Nat × Nat)) : Bool :=
  let sr1 := (s.frameScale : Int) * s.r1
  if s.kind = vkabSurfPlane then
    xs.all fun (i, j) => decide (nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2 < 0)
  else if s.kind = vkabSurfCylinder then
    xs.all fun (i, j) =>
      let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
      let hlx := nurbsSsiLocalHl s pt 0; let hly := nurbsSsiLocalHl s pt 1
      decide (hlx * hlx + hly * hly < (pt.w * sr1) * (pt.w * sr1))
  else if s.kind = vkabSurfSphere then
    xs.all fun (i, j) =>
      let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
      let hlx := nurbsSsiLocalHl s pt 0; let hly := nurbsSsiLocalHl s pt 1
      let hlz := nurbsSsiLocalHl s pt 2
      decide (hlx * hlx + hly * hly + hlz * hlz < (pt.w * sr1) * (pt.w * sr1))
  else true

@[expose] public def nsPruneLocLo (s : VkabSurfModel) (pm : NurbsSsiPatchModel) (axis : Nat)
    (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMin (xs.map fun (i, j) =>
    let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
    nurbsSsiFloorDiv (nurbsSsiLocalHl s pt axis) pt.w.toNat)

@[expose] public def nsPruneLocHi (s : VkabSurfModel) (pm : NurbsSsiPatchModel) (axis : Nat)
    (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMax (xs.map fun (i, j) =>
    let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
    nurbsSsiCeilDiv (nurbsSsiLocalHl s pt axis) pt.w.toNat)

@[expose] public def nsPruneStateOk (s : VkabSurfModel) (pm : NurbsSsiPatchModel)
    (xs : List (Nat × Nat)) (ap an fr lx0 lx1 ly0 ly1 lz0 lz1 : BitVec 64) : Prop :=
  ap  = (if nsPruneAllPos s pm xs then 1#64 else 0#64) ∧
  an  = (if nsPruneAllNeg s pm xs then 1#64 else 0#64) ∧
  fr  = (if xs.isEmpty then 1#64 else 0#64) ∧
  lx0 = BitVec.ofInt 64 (nsPruneLocLo s pm 0 xs) ∧
  lx1 = BitVec.ofInt 64 (nsPruneLocHi s pm 0 xs) ∧
  ly0 = BitVec.ofInt 64 (nsPruneLocLo s pm 1 xs) ∧
  ly1 = BitVec.ofInt 64 (nsPruneLocHi s pm 1 xs) ∧
  lz0 = BitVec.ofInt 64 (nsPruneLocLo s pm 2 xs) ∧
  lz1 = BitVec.ofInt 64 (nsPruneLocHi s pm 2 xs)

public theorem ns_pruneLoc_sym {s : VkabSurfModel} {pm : NurbsSsiPatchModel}
    {xs : List (Nat × Nat)} (hs : NurbsSsiAnalyticSurfValid s)
    (hp : NurbsSsiPatchValid pm 4096 64) (axis : Nat)
    (hxs : ∀ p ∈ xs, p.1 ≤ pm.degU ∧ p.2 ≤ pm.degV) :
    nurbsSsiInSym (nsPruneLocLo s pm axis xs) 983040 ∧
    nurbsSsiInSym (nsPruneLocHi s pm axis xs) 983040 := by
  by_cases hnil : xs = []
  · subst hnil; unfold nsPruneLocLo nsPruneLocHi nurbsSsiListMin nurbsSsiListMax nurbsSsiInSym
    simp
  · have hEl (p : Nat × Nat) (hmem : p ∈ xs) :
        nurbsSsiInSym (nurbsSsiFloorDiv (nurbsSsiLocalHl s
          (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)) axis)
          (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w.toNat) 983040 ∧
        nurbsSsiInSym (nurbsSsiCeilDiv (nurbsSsiLocalHl s
          (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)) axis)
          (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w.toNat) 983040 := by
      have ⟨hi, hj⟩ := hxs p hmem; have hpt := hp.2.2.2.2.2 p.1 p.2 hi hj
      have hhl := ns_localHl_bound (axis := axis) hs hpt
      have hwPos : 0 < (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w.toNat := by omega
      have hwEq : ((nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w.toNat : Int) =
          (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w := Int.toNat_of_nonneg (by omega)
      rw [← hwEq] at hhl
      exact ⟨ns_floorDiv_sym_of_mul hwPos (by decide) hhl,
             ns_ceilDiv_sym_of_mul hwPos (by decide) hhl⟩
    exact ⟨ns_listMin_bound (by simp [hnil]) fun x hx => by
             rw [List.mem_map] at hx; rcases hx with ⟨p, hm, rfl⟩; exact (hEl p hm).1,
           ns_listMax_bound (by simp [hnil]) fun x hx => by
             rw [List.mem_map] at hx; rcases hx with ⟨p, hm, rfl⟩; exact (hEl p hm).2⟩

public theorem ns_prune_inner_i64 {s : VkabSurfModel} {pt : NurbsSsiCtrlPtModel}
    (hs : NurbsSsiAnalyticSurfValid s)
    (hpt : nurbsSsiInSym pt.wx 4096 ∧ nurbsSsiInSym pt.wy 4096 ∧
      nurbsSsiInSym pt.wz 4096 ∧ 1 ≤ pt.w ∧ pt.w ≤ 64) :
    let hlx := nurbsSsiLocalHl s pt 0; let hly := nurbsSsiLocalHl s pt 1
    let hlz := nurbsSsiLocalHl s pt 2
    let rhs := (pt.w * ((s.frameScale : Int) * s.r1)) * (pt.w * ((s.frameScale : Int) * s.r1))
    nurbsSsiInSym hlx (2 ^ 61) ∧ nurbsSsiInSym hly (2 ^ 61) ∧ nurbsSsiInSym hlz (2 ^ 61) ∧
    NurbsSsiInI64 hlz ∧ NurbsSsiInI64 rhs ∧
    NurbsSsiInI64 (hlx * hlx + hly * hly) ∧
    NurbsSsiInI64 (hlx * hlx + hly * hly + hlz * hlz) := by
  have hhl (ax : Nat) : nurbsSsiInSym (nurbsSsiLocalHl s pt ax) 62914560 := by
    have h := ns_localHl_bound (axis := ax) hs hpt; unfold nurbsSsiInSym at h ⊢; omega
  have hx2 := ns_mul_sym_bound (by decide) (hhl 0) (hhl 0)
  have hy2 := ns_mul_sym_bound (by decide) (hhl 1) (hhl 1)
  have hz2 := ns_mul_sym_bound (by decide) (hhl 2) (hhl 2)
  have hsr1 := ns_mul_sym_bound (by decide) (show nurbsSsiInSym (s.frameScale : Int) 64 by
    unfold nurbsSsiInSym; have := hs.1.1; have := hs.1.2.1; omega) hs.2.2.1
  have hws := ns_mul_sym_bound (by decide)
    (show nurbsSsiInSym pt.w 64 by unfold nurbsSsiInSym; omega) hsr1
  refine ⟨by have h := hhl 0; unfold nurbsSsiInSym at h ⊢; omega,
    by have h := hhl 1; unfold nurbsSsiInSym at h ⊢; omega,
    by have h := hhl 2; unfold nurbsSsiInSym at h ⊢; omega,
    ns_inI64_of_sym (hhl 2) (by decide),
    ns_inI64_of_sym (ns_mul_sym_bound (by decide) hws hws) (by decide),
    by unfold nurbsSsiInSym at hx2 hy2; unfold NurbsSsiInI64; omega,
    by unfold nurbsSsiInSym at hx2 hy2 hz2; unfold NurbsSsiInI64; omega⟩

public theorem ns_prune_post_i64 {s : VkabSurfModel} {pm : NurbsSsiPatchModel}
    (hs : NurbsSsiAnalyticSurfValid s) (hp : NurbsSsiPatchValid pm 4096 64) :
    let idxs := nurbsSsiPatchIndices pm.degU pm.degV
    let lx0 := nsPruneLocLo s pm 0 idxs; let lx1 := nsPruneLocHi s pm 0 idxs
    let ly0 := nsPruneLocLo s pm 1 idxs; let ly1 := nsPruneLocHi s pm 1 idxs
    let lz0 := nsPruneLocLo s pm 2 idxs; let lz1 := nsPruneLocHi s pm 2 idxs
    let rhoMin := nurbsSsiMinSq lx0 lx1 + nurbsSsiMinSq ly0 ly1
    let rhoMax := nurbsSsiMaxSq lx0 lx1 + nurbsSsiMaxSq ly0 ly1
    let lzMin := nurbsSsiMinSq lz0 lz1; let lzMax := nurbsSsiMaxSq lz0 lz1
    let sr1_2 := ((s.frameScale : Int) * s.r1) * ((s.frameScale : Int) * s.r1)
    nurbsSsiInSym lx0 (2 ^ 30) ∧ nurbsSsiInSym lx1 (2 ^ 30) ∧
    nurbsSsiInSym ly0 (2 ^ 30) ∧ nurbsSsiInSym ly1 (2 ^ 30) ∧
    nurbsSsiInSym lz0 (2 ^ 30) ∧ nurbsSsiInSym lz1 (2 ^ 30) ∧
    NurbsSsiInI64 sr1_2 ∧ NurbsSsiInI64 rhoMin ∧ NurbsSsiInI64 (rhoMin + lzMin) ∧
    NurbsSsiInI64 ((s.r2 * s.r2) * rhoMin) ∧ NurbsSsiInI64 ((s.r1 * s.r1) * lzMax) ∧
    NurbsSsiInI64 ((s.r2 * s.r2) * rhoMax) ∧ NurbsSsiInI64 ((s.r1 * s.r1) * lzMin) := by
  have hm : ∀ p ∈ nurbsSsiPatchIndices pm.degU pm.degV, p.1 ≤ pm.degU ∧ p.2 ≤ pm.degV :=
    fun p h => by rw [← nsPatchPrefix_done] at h; have := nsPatchPrefix_mem h; omega
  have bx := ns_pruneLoc_sym hs hp 0 hm; have by_ := ns_pruneLoc_sym hs hp 1 hm
  have bz := ns_pruneLoc_sym hs hp 2 hm
  have := ns_minSq_bound (by decide) bx.1 bx.2; have := ns_minSq_bound (by decide) by_.1 by_.2
  have := ns_minSq_bound (by decide) bz.1 bz.2; have := ns_maxSq_bound (by decide) bx.1 bx.2
  have := ns_maxSq_bound (by decide) by_.1 by_.2; have := ns_maxSq_bound (by decide) bz.1 bz.2
  have hsr1 := ns_mul_sym_bound (by decide) (show nurbsSsiInSym (s.frameScale : Int) 64 by
    unfold nurbsSsiInSym; have := hs.1.1; have := hs.1.2.1; omega) hs.2.2.1
  have hr1_2 := ns_mul_sym_bound (by decide) hs.2.2.1 hs.2.2.1
  have hr2_2 := ns_mul_sym_bound (by decide) hs.2.2.2.1 hs.2.2.2.1
  refine ⟨by unfold nurbsSsiInSym at bx ⊢; omega, by unfold nurbsSsiInSym at bx ⊢; omega,
    by unfold nurbsSsiInSym at by_ ⊢; omega, by unfold nurbsSsiInSym at by_ ⊢; omega,
    by unfold nurbsSsiInSym at bz ⊢; omega, by unfold nurbsSsiInSym at bz ⊢; omega,
    ns_inI64_of_sym (ns_mul_sym_bound (by decide) hsr1 hsr1) (by decide),
    by unfold NurbsSsiInI64; omega, by unfold NurbsSsiInI64; omega,
    ns_inI64_of_sym (ns_mul_sym_bound (by decide) hr2_2
      (show nurbsSsiInSym _ 1932735283200 by unfold nurbsSsiInSym; omega)) (by decide),
    ns_inI64_of_sym (ns_mul_sym_bound (by decide) hr1_2
      (show nurbsSsiInSym _ 966367641600 by unfold nurbsSsiInSym; omega)) (by decide),
    ns_inI64_of_sym (ns_mul_sym_bound (by decide) hr2_2
      (show nurbsSsiInSym _ 1932735283200 by unfold nurbsSsiInSym; omega)) (by decide),
    ns_inI64_of_sym (ns_mul_sym_bound (by decide) hr1_2
      (show nurbsSsiInSym _ 966367641600 by unfold nurbsSsiInSym; omega)) (by decide)⟩

public theorem ns_prune_allPos_step (s : VkabSurfModel) (pm : NurbsSsiPatchModel) (i j : Nat) :
    nsPruneAllPos s pm (nsPatchPrefix pm.degV i (j + 1)) =
      if s.kind = vkabSurfPlane then
        if nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2 ≤ 0 then false
        else nsPruneAllPos s pm (nsPatchPrefix pm.degV i j)
      else nsPruneAllPos s pm (nsPatchPrefix pm.degV i j) := by
  rw [nsPatchPrefix_step_j]; unfold nsPruneAllPos
  split
  · rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    by_cases h : nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2 ≤ 0
    · simp [h, show ¬ (0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2) by omega]
    · simp [h, show 0 < nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2 by omega]
  · rfl

public theorem ns_prune_allNeg_step (s : VkabSurfModel) (pm : NurbsSsiPatchModel) (i j : Nat) :
    let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
    let hlx := nurbsSsiLocalHl s pt 0; let hly := nurbsSsiLocalHl s pt 1
    let hlz := nurbsSsiLocalHl s pt 2
    let rhs := (pt.w * ((s.frameScale : Int) * s.r1)) * (pt.w * ((s.frameScale : Int) * s.r1))
    nsPruneAllNeg s pm (nsPatchPrefix pm.degV i (j + 1)) =
      if s.kind = vkabSurfPlane then
        if 0 ≤ hlz then false else nsPruneAllNeg s pm (nsPatchPrefix pm.degV i j)
      else if s.kind = vkabSurfCylinder then
        if rhs ≤ hlx * hlx + hly * hly then false
        else nsPruneAllNeg s pm (nsPatchPrefix pm.degV i j)
      else if s.kind = vkabSurfSphere then
        if rhs ≤ hlx * hlx + hly * hly + hlz * hlz then false
        else nsPruneAllNeg s pm (nsPatchPrefix pm.degV i j)
      else nsPruneAllNeg s pm (nsPatchPrefix pm.degV i j) := by
  rw [nsPatchPrefix_step_j]; unfold nsPruneAllNeg
  split
  · rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true]; dsimp only
    by_cases h : 0 ≤ nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2
    · rw [decide_eq_false (by omega), Bool.and_false, ite_eq_left h]
    · rw [decide_eq_true (by omega), Bool.and_true, ite_eq_right h]
  · split
    · rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true]; dsimp only
      by_cases h : (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1) *
          ((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1)) ≤
          nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 0 *
            nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 0 +
          nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 1 *
            nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 1
      · rw [decide_eq_false (by omega), Bool.and_false, ite_eq_left h]
      · rw [decide_eq_true (by omega), Bool.and_true, ite_eq_right h]
    · split
      · rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true]; dsimp only
        by_cases h : (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1) *
            ((nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w * ((s.frameScale : Int) * s.r1)) ≤
            nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 0 *
              nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 0 +
            nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 1 *
              nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 1 +
            nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2 *
              nurbsSsiLocalHl s (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) 2
        · rw [decide_eq_false (by omega), Bool.and_false, ite_eq_left h]
        · rw [decide_eq_true (by omega), Bool.and_true, ite_eq_right h]
      · rfl

public theorem ns_prune_loc_step (s : VkabSurfModel) (pm : NurbsSsiPatchModel) (ax i j : Nat)
    (hNe : nsPatchPrefix pm.degV i j ≠ []) :
    let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
    let v0 := nurbsSsiFloorDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat
    let v1 := nurbsSsiCeilDiv (nurbsSsiLocalHl s pt ax) pt.w.toNat
    nsPruneLocLo s pm ax (nsPatchPrefix pm.degV i (j + 1)) =
      (if v0 < nsPruneLocLo s pm ax (nsPatchPrefix pm.degV i j)
       then v0 else nsPruneLocLo s pm ax (nsPatchPrefix pm.degV i j)) ∧
    nsPruneLocHi s pm ax (nsPatchPrefix pm.degV i (j + 1)) =
      (if nsPruneLocHi s pm ax (nsPatchPrefix pm.degV i j) < v1
       then v1 else nsPruneLocHi s pm ax (nsPatchPrefix pm.degV i j)) := by
  dsimp only [nsPruneLocLo, nsPruneLocHi]
  rw [nsPatchPrefix_step_j, List.map_append, List.map_singleton,
      List.map_append, List.map_singleton]
  exact ⟨ns_listMin_append_singleton _ _ (by simp [hNe]),
         ns_listMax_append_singleton _ _ (by simp [hNe])⟩

public theorem ns_prune_post_eq (s : VkabSurfModel) (pm : NurbsSsiPatchModel) :
    let idxs := nurbsSsiPatchIndices pm.degU pm.degV
    let sr1_2 := ((s.frameScale : Int) * s.r1) * ((s.frameScale : Int) * s.r1)
    let rhoMin := nurbsSsiMinSq (nsPruneLocLo s pm 0 idxs) (nsPruneLocHi s pm 0 idxs) +
                  nurbsSsiMinSq (nsPruneLocLo s pm 1 idxs) (nsPruneLocHi s pm 1 idxs)
    let rhoMax := nurbsSsiMaxSq (nsPruneLocLo s pm 0 idxs) (nsPruneLocHi s pm 0 idxs) +
                  nurbsSsiMaxSq (nsPruneLocLo s pm 1 idxs) (nsPruneLocHi s pm 1 idxs)
    let lzMin := nurbsSsiMinSq (nsPruneLocLo s pm 2 idxs) (nsPruneLocHi s pm 2 idxs)
    let lzMax := nurbsSsiMaxSq (nsPruneLocLo s pm 2 idxs) (nsPruneLocHi s pm 2 idxs)
    nurbsSsiAnalyticPrune s pm =
      if s.kind = vkabSurfPlane then
        if nsPruneAllPos s pm idxs then 1
        else if nsPruneAllNeg s pm idxs then -1 else 0
      else if s.kind = vkabSurfCylinder then
        if nsPruneAllNeg s pm idxs then -1 else if sr1_2 < rhoMin then 1 else 0
      else if s.kind = vkabSurfSphere then
        if nsPruneAllNeg s pm idxs then -1 else if sr1_2 < rhoMin + lzMin then 1 else 0
      else
        if (s.r1 * s.r1) * lzMax < (s.r2 * s.r2) * rhoMin then 1
        else if (s.r2 * s.r2) * rhoMax < (s.r1 * s.r1) * lzMin then -1 else 0 := by
  unfold nurbsSsiAnalyticPrune nsPruneAllPos nsPruneAllNeg nsPruneLocLo nsPruneLocHi
    nurbsSsiListMin nurbsSsiListMax
  simp only [List.map_map, Function.comp_def, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

public theorem ns_prune_fail_ret {s : VkabSurfModel} {pm : NurbsSsiPatchModel}
    {outPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Cont [i64]}
    (hSlot : (NurbsSsiWord64Slots outPtr 1 ⋆ R) m)
    (hQ : ∀ rc m',
      (rc = 1#64 ↔ NurbsSsiAnalyticSurfValid s ∧ NurbsSsiPatchValid pm 4096 64) →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (cell64 outPtr (BitVec.ofInt 64 (nurbsSsiAnalyticPrune s pm)) ⋆ R) m') →
      (rc = 0#64 → (NurbsSsiWord64Slots outPtr 1 ⋆ R) m') → Q (rc, ()) m')
    (hNot : ¬ (NurbsSsiAnalyticSurfValid s ∧ NurbsSsiPatchValid pm 4096 64)) :
    Q (0#64, ()) m :=
  hQ 0#64 m (ns_fail0_iff hNot) (Or.inl rfl) (fun h => absurd h (by decide)) (fun _ => hSlot)

public theorem ns_prune_ok_store {Γ : Env} {X : XPost} {s : VkabSurfModel}
    {pm : NurbsSsiPatchModel} {outPtr : BitVec 64} {vArg : Arg Val i64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Cont [i64]}
    (hSlot : (NurbsSsiWord64Slots outPtr 1 ⋆ R) m)
    (hOk : NurbsSsiAnalyticSurfValid s ∧ NurbsSsiPatchValid pm 4096 64)
    (hv : vArg.val = BitVec.ofInt 64 (nurbsSsiAnalyticPrune s pm))
    (hQ : ∀ rc m',
      (rc = 1#64 ↔ NurbsSsiAnalyticSurfValid s ∧ NurbsSsiPatchValid pm 4096 64) →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (cell64 outPtr (BitVec.ofInt 64 (nurbsSsiAnalyticPrune s pm)) ⋆ R) m') →
      (rc = 0#64 → (NurbsSsiWord64Slots outPtr 1 ⋆ R) m') → Q (rc, ()) m') :
    wp Γ Q X (Expr.store (t := i64) vArg (Arg.var outPtr)
      (Expr.ret (Arg.imm 1#64, ()))) m := by
  obtain ⟨w0, hCell⟩ := ns_word64Slots_unpack1 hSlot
  apply ns_wp_store64_any hCell; intro m' hm'; rw [hv] at hm'
  exact hQ 1#64 m' ⟨fun _ => hOk, fun _ => rfl⟩ (Or.inr rfl) (fun _ => hm')
    (fun h => absurd h (by decide))

@[expose] public def nsTanWLo (pm : NurbsSsiPatchModel) (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMin (xs.map fun (i, j) => (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w)

@[expose] public def nsTanWHi (pm : NurbsSsiPatchModel) (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMax (xs.map fun (i, j) => (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w)

@[expose] public def nsTanHLo (pm : NurbsSsiPatchModel) (ax : Nat) (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMin (xs.map fun (i, j) => nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) ax)

@[expose] public def nsTanHHi (pm : NurbsSsiPatchModel) (ax : Nat) (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMax (xs.map fun (i, j) => nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) ax)

@[expose] public def nsTanDwLo (pm : NurbsSsiPatchModel) (step : Nat)
    (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMin (xs.map fun (i, j) =>
    (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + step)).w - (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w)

@[expose] public def nsTanDwHi (pm : NurbsSsiPatchModel) (step : Nat)
    (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMax (xs.map fun (i, j) =>
    (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + step)).w - (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w)

@[expose] public def nsTanDhLo (pm : NurbsSsiPatchModel) (ax step : Nat)
    (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMin (xs.map fun (i, j) =>
    nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + step)) ax -
    nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) ax)

@[expose] public def nsTanDhHi (pm : NurbsSsiPatchModel) (ax step : Nat)
    (xs : List (Nat × Nat)) : Int :=
  nurbsSsiListMax (xs.map fun (i, j) =>
    nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + step)) ax -
    nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) ax)

public theorem ns_tan1_bounds {pm : NurbsSsiPatchModel} {ax : Nat} {xs : List (Nat × Nat)}
    (hp : NurbsSsiPatchValid pm 4096 64) (hax : ax < 3) (hne : xs ≠ [])
    (hxs : ∀ p ∈ xs, p.1 ≤ pm.degU ∧ p.2 ≤ pm.degV) :
    nurbsSsiInSym (nsTanWLo pm xs) 64 ∧ nurbsSsiInSym (nsTanWHi pm xs) 64 ∧
    nurbsSsiInSym (nsTanHLo pm ax xs) 4096 ∧ nurbsSsiInSym (nsTanHHi pm ax xs) 4096 := by
  have hw : ∀ x ∈ xs.map (fun (i, j) => (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w),
      (-64 : Int) ≤ x ∧ x ≤ 64 := fun x hx => by
    rw [List.mem_map] at hx; rcases hx with ⟨⟨i, j⟩, hm, rfl⟩
    have ⟨hi, hj⟩ := hxs (i, j) hm; have hc := hp.2.2.2.2.2 i j hi hj; dsimp only; omega
  have hh : ∀ x ∈ xs.map (fun (i, j) => nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) ax),
      (-4096 : Int) ≤ x ∧ x ≤ 4096 := fun x hx => by
    rw [List.mem_map] at hx; rcases hx with ⟨⟨i, j⟩, hm, rfl⟩
    have ⟨hi, hj⟩ := hxs (i, j) hm; have hc := hp.2.2.2.2.2 i j hi hj
    exact ns_ctrlComp_sym hax hc.1 hc.2.1 hc.2.2.1
  exact ⟨ns_listMin_bound (by simp [hne]) hw, ns_listMax_bound (by simp [hne]) hw,
         ns_listMin_bound (by simp [hne]) hh, ns_listMax_bound (by simp [hne]) hh⟩

public theorem ns_tan2_bounds {pm : NurbsSsiPatchModel} {dir ax : Nat} {xs : List (Nat × Nat)}
    (hp : NurbsSsiPatchValid pm 4096 64) (_hdir : dir ≤ 1) (hax : ax < 3) (hne : xs ≠ [])
    (hxs : ∀ p ∈ xs, p.1 ≤ (if dir = 0 then pm.degU - 1 else pm.degU) ∧
      p.2 ≤ (if dir = 0 then pm.degV else pm.degV - 1)) :
    let step := if dir = 0 then 4 else 1
    nurbsSsiInSym (nsTanDwLo pm step xs) 63 ∧ nurbsSsiInSym (nsTanDwHi pm step xs) 63 ∧
    nurbsSsiInSym (nsTanDhLo pm ax step xs) 8192 ∧
    nurbsSsiInSym (nsTanDhHi pm ax step xs) 8192 := by
  rcases hp with ⟨_, hdu1, _, hdv1, _, hctrl⟩; let step := if dir = 0 then 4 else 1
  have hPair (p : Nat × Nat) (hm : p ∈ xs) :
      nurbsSsiInSym ((nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2 + step)).w -
        (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w) 63 ∧
      nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2 + step)) ax -
        nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)) ax) 8192 := by
    have ⟨hi, hj⟩ := hxs p hm
    have hBoth (i0 j0 i1 j1 : Nat) (h0 : i0 ≤ pm.degU ∧ j0 ≤ pm.degV)
        (h1 : i1 ≤ pm.degU ∧ j1 ≤ pm.degV) (he : p.1 * 4 + p.2 + step = i1 * 4 + j1)
        (he0 : p.1 * 4 + p.2 = i0 * 4 + j0) :
        nurbsSsiInSym ((nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2 + step)).w -
          (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)).w) 63 ∧
        nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2 + step)) ax -
          nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (p.1 * 4 + p.2)) ax) 8192 := by
      rw [he, he0]; have p0 := hctrl i0 j0 h0.1 h0.2; have p1 := hctrl i1 j1 h1.1 h1.2
      have c0 := ns_ctrlComp_sym hax p0.1 p0.2.1 p0.2.2.1
      have c1 := ns_ctrlComp_sym hax p1.1 p1.2.1 p1.2.2.1
      unfold nurbsSsiInSym at c0 c1 ⊢; omega
    by_cases hd0 : dir = 0
    · simp only [hd0, ↓reduceIte] at hi hj; have hs : step = 4 := by simp [step, hd0]
      exact hBoth p.1 p.2 (p.1 + 1) p.2 ⟨by omega, hj⟩ ⟨by omega, hj⟩ (by omega) rfl
    · simp only [hd0, ↓reduceIte] at hi hj; have hs : step = 1 := by simp [step, hd0]
      exact hBoth p.1 p.2 p.1 (p.2 + 1) ⟨hi, by omega⟩ ⟨hi, by omega⟩ (by omega) rfl
  exact ⟨ns_listMin_bound (by simp [hne]) fun x hx => by
           rw [List.mem_map] at hx; rcases hx with ⟨p, hm, rfl⟩; exact (hPair p hm).1,
         ns_listMax_bound (by simp [hne]) fun x hx => by
           rw [List.mem_map] at hx; rcases hx with ⟨p, hm, rfl⟩; exact (hPair p hm).1,
         ns_listMin_bound (by simp [hne]) fun x hx => by
           rw [List.mem_map] at hx; rcases hx with ⟨p, hm, rfl⟩; exact (hPair p hm).2,
         ns_listMax_bound (by simp [hne]) fun x hx => by
           rw [List.mem_map] at hx; rcases hx with ⟨p, hm, rfl⟩; exact (hPair p hm).2⟩

public theorem ns_patchTanBound_sym {pm : NurbsSsiPatchModel} {dir axis : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 4096 64) (hdir : dir ≤ 1) (hax : axis < 3) :
    nurbsSsiInSym (nurbsSsiPatchTanBound pm dir axis isMax) 782336 := by
  let uLim := if dir = 0 then pm.degU - 1 else pm.degU
  let vLim := if dir = 0 then pm.degV else pm.degV - 1
  have hne1 : nurbsSsiPatchIndices pm.degU pm.degV ≠ [] := by
    rcases ns_patchIndices_head pm.degU pm.degV with ⟨_, h⟩; rw [h]; simp
  have hne2 : nurbsSsiPatchIndices uLim vLim ≠ [] := by
    rcases ns_patchIndices_head uLim vLim with ⟨_, h⟩; rw [h]; simp
  have hB1 := ns_tan1_bounds hp hax hne1 fun p hm => by
    rw [← nsPatchPrefix_done] at hm; have := nsPatchPrefix_mem hm; omega
  have hB2 := ns_tan2_bounds hp hdir hax hne2 fun p hm => by
    rw [← nsPatchPrefix_done] at hm; have := nsPatchPrefix_mem hm; omega
  unfold nurbsSsiPatchTanBound
  cases isMax
  · simp only [Bool.not_false, ↓reduceIte]
    have m1 := ns_ivMul_sym_bound (A := 64) (B := 8192) (by decide)
      hB1.1 hB1.2.1 hB2.2.2.1 hB2.2.2.2 false
    have m2 := ns_ivMul_sym_bound (A := 4096) (B := 63) (by decide)
      hB1.2.2.1 hB1.2.2.2 hB2.1 hB2.2.1 true
    unfold nsTanWLo nsTanWHi nsTanDhLo nsTanDhHi nurbsSsiInSym at m1
    unfold nsTanHLo nsTanHHi nsTanDwLo nsTanDwHi nurbsSsiInSym at m2
    dsimp only [uLim, vLim] at m1 m2; unfold nurbsSsiInSym; omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have m1 := ns_ivMul_sym_bound (A := 64) (B := 8192) (by decide)
      hB1.1 hB1.2.1 hB2.2.2.1 hB2.2.2.2 true
    have m2 := ns_ivMul_sym_bound (A := 4096) (B := 63) (by decide)
      hB1.2.2.1 hB1.2.2.2 hB2.1 hB2.2.1 false
    unfold nsTanWLo nsTanWHi nsTanDhLo nsTanDhHi nurbsSsiInSym at m1
    unfold nsTanHLo nsTanHHi nsTanDwLo nsTanDwHi nurbsSsiInSym at m2
    dsimp only [uLim, vLim] at m1 m2; unfold nurbsSsiInSym; omega

public theorem ns_patchNormBound_sym {pm : NurbsSsiPatchModel} {axis : Nat} {isMax : Bool}
    (hp : NurbsSsiPatchValid pm 4096 64) (_hax : axis < 3) :
    nurbsSsiInSym (nurbsSsiPatchNormBound pm axis isMax) 1224099233792 := by
  have ⟨haLt, hbLt⟩ := ns_axis_ab_lt axis
  have ht (d x : Nat) (im : Bool) (hd : d ≤ 1) (hx : x < 3) :=
    ns_patchTanBound_sym (dir := d) (axis := x) (isMax := im) hp hd hx
  unfold nurbsSsiPatchNormBound
  cases isMax
  · simp only [Bool.not_false, ↓reduceIte]
    have m1 := ns_ivMul_sym_bound (A := 782336) (B := 782336) (by decide)
      (ht 0 _ false (by decide) haLt) (ht 0 _ true (by decide) haLt)
      (ht 1 _ false (by decide) hbLt) (ht 1 _ true (by decide) hbLt) false
    have m2 := ns_ivMul_sym_bound (A := 782336) (B := 782336) (by decide)
      (ht 0 _ false (by decide) hbLt) (ht 0 _ true (by decide) hbLt)
      (ht 1 _ false (by decide) haLt) (ht 1 _ true (by decide) haLt) true
    unfold nurbsSsiInSym at m1 m2 ⊢; omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have m1 := ns_ivMul_sym_bound (A := 782336) (B := 782336) (by decide)
      (ht 0 _ false (by decide) haLt) (ht 0 _ true (by decide) haLt)
      (ht 1 _ false (by decide) hbLt) (ht 1 _ true (by decide) hbLt) true
    have m2 := ns_ivMul_sym_bound (A := 782336) (B := 782336) (by decide)
      (ht 0 _ false (by decide) hbLt) (ht 0 _ true (by decide) hbLt)
      (ht 1 _ false (by decide) haLt) (ht 1 _ true (by decide) haLt) false
    unfold nurbsSsiInSym at m1 m2 ⊢; omega

public theorem ns_tan1_dup_eq (pm : NurbsSsiPatchModel) (ax : Nat) :
    let idxs := nurbsSsiPatchIndices pm.degU pm.degV
    nsTanWLo pm ((0, 0) :: idxs) = nsTanWLo pm idxs ∧
    nsTanWHi pm ((0, 0) :: idxs) = nsTanWHi pm idxs ∧
    nsTanHLo pm ax ((0, 0) :: idxs) = nsTanHLo pm ax idxs ∧
    nsTanHHi pm ax ((0, 0) :: idxs) = nsTanHHi pm ax idxs := by
  rcases ns_patchIndices_head pm.degU pm.degV with ⟨tl, htl⟩
  simp only [nsTanWLo, nsTanWHi, nsTanHLo, nsTanHHi, htl, List.map_cons,
    ns_listMin_dup_head, ns_listMax_dup_head, and_self]

public theorem ns_tan1_step (pm : NurbsSsiPatchModel) (ax i j : Nat) :
    let xsP := (0, 0) :: nsPatchPrefix pm.degV i j
    let xsN := (0, 0) :: nsPatchPrefix pm.degV i (j + 1)
    let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j); let hv := nurbsSsiCtrlComp pt ax
    nsTanWLo pm xsN = (if pt.w < nsTanWLo pm xsP then pt.w else nsTanWLo pm xsP) ∧
    nsTanWHi pm xsN = (if nsTanWHi pm xsP < pt.w then pt.w else nsTanWHi pm xsP) ∧
    nsTanHLo pm ax xsN = (if hv < nsTanHLo pm ax xsP then hv else nsTanHLo pm ax xsP) ∧
    nsTanHHi pm ax xsN = (if nsTanHHi pm ax xsP < hv then hv else nsTanHHi pm ax xsP) := by
  dsimp only [nsTanWLo, nsTanWHi, nsTanHLo, nsTanHHi]
  rw [nsPatchPrefix_step_j, ← List.cons_append, List.map_append, List.map_singleton,
      List.map_append, List.map_singleton]
  exact ⟨ns_listMin_append_singleton _ _ (by simp), ns_listMax_append_singleton _ _ (by simp),
         ns_listMin_append_singleton _ _ (by simp), ns_listMax_append_singleton _ _ (by simp)⟩

public theorem ns_tan2_step (pm : NurbsSsiPatchModel) (ax step vLim i j : Nat)
    (hNe : nsPatchPrefix vLim i j ≠ []) :
    let xsP := nsPatchPrefix vLim i j; let xsN := nsPatchPrefix vLim i (j + 1)
    let dw := (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + step)).w - (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)).w
    let dh := nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + step)) ax -
              nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) ax
    nsTanDwLo pm step xsN = (if dw < nsTanDwLo pm step xsP then dw else nsTanDwLo pm step xsP) ∧
    nsTanDwHi pm step xsN = (if nsTanDwHi pm step xsP < dw then dw else nsTanDwHi pm step xsP) ∧
    nsTanDhLo pm ax step xsN =
      (if dh < nsTanDhLo pm ax step xsP then dh else nsTanDhLo pm ax step xsP) ∧
    nsTanDhHi pm ax step xsN =
      (if nsTanDhHi pm ax step xsP < dh then dh else nsTanDhHi pm ax step xsP) := by
  dsimp only [nsTanDwLo, nsTanDwHi, nsTanDhLo, nsTanDhHi]
  rw [nsPatchPrefix_step_j, List.map_append, List.map_singleton,
      List.map_append, List.map_singleton]
  exact ⟨ns_listMin_append_singleton _ _ (by simp [hNe]),
         ns_listMax_append_singleton _ _ (by simp [hNe]),
         ns_listMin_append_singleton _ _ (by simp [hNe]),
         ns_listMax_append_singleton _ _ (by simp [hNe])⟩

public theorem ns_tan2_pt1_ro {pPtr : BitVec 64} {pm : NurbsSsiPatchModel} {m : Mem 64}
    {dir i j : Nat} (hPRo : NurbsSsiPatchActiveRoAt pPtr pm m)
    (hdu1 : 1 ≤ pm.degU) (hdv1 : 1 ≤ pm.degV)
    (hi : i ≤ (if dir = 0 then pm.degU - 1 else pm.degU))
    (hj : j ≤ (if dir = 0 then pm.degV else pm.degV - 1)) :
    let stepN := if dir = 0 then 4 else 1
    NurbsSsiCtrlPtRoAt (pPtr + BitVec.ofNat 64 (16 + 32 * (i * 4 + j + stepN)))
      (nurbsSsiCtrlAt pm.ctrl (i * 4 + j + stepN)) m := by
  by_cases hd0 : dir = 0
  · simp only [hd0, ↓reduceIte] at hi hj ⊢
    have h := hPRo.2.2.2.2.2 (i + 1) j (by omega) hj
    have heq : (i + 1) * 4 + j = i * 4 + j + 4 := by omega
    rwa [heq] at h
  · simp only [hd0, ↓reduceIte] at hi hj ⊢
    have h := hPRo.2.2.2.2.2 i (j + 1) hi (by omega)
    have heq : i * 4 + (j + 1) = i * 4 + j + 1 := by omega
    rwa [heq] at h

public theorem ns_ivMul_le (a0 a1 b0 b1 : Int) :
    nurbsSsiIvMul a0 a1 b0 b1 false ≤ nurbsSsiIvMul a0 a1 b0 b1 true := by
  unfold nurbsSsiIvMul
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  repeat split <;> omega

public theorem ns_patchNormBound_le (pm : NurbsSsiPatchModel) (ax : Nat) :
    nurbsSsiPatchNormBound pm ax false ≤ nurbsSsiPatchNormBound pm ax true := by
  let a := if ax = 0 then 1 else if ax = 1 then 2 else 0
  let b := if ax = 0 then 2 else if ax = 1 then 0 else 1
  unfold nurbsSsiPatchNormBound
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h1 := ns_ivMul_le (nurbsSsiPatchTanBound pm 0 a false) (nurbsSsiPatchTanBound pm 0 a true)
    (nurbsSsiPatchTanBound pm 1 b false) (nurbsSsiPatchTanBound pm 1 b true)
  have h2 := ns_ivMul_le (nurbsSsiPatchTanBound pm 0 b false) (nurbsSsiPatchTanBound pm 0 b true)
    (nurbsSsiPatchTanBound pm 1 a false) (nurbsSsiPatchTanBound pm 1 a true)
  dsimp only [a, b] at h1 h2; omega

@[expose] public def nsScaleNorm (p : NurbsSsiPatchModel) (a b : Nat) : Int × Int × Int × Int :=
  let naLo := nurbsSsiPatchNormBound p a false; let naHi := nurbsSsiPatchNormBound p a true
  let nbLo := nurbsSsiPatchNormBound p b false; let nbHi := nurbsSsiPatchNormBound p b true
  if naLo < -nurbsSsiNormShiftLim ∨ nurbsSsiNormShiftLim < naHi ∨
     nbLo < -nurbsSsiNormShiftLim ∨ nurbsSsiNormShiftLim < nbHi then
    (nurbsSsiFloorDiv naLo nurbsSsiNormShiftDen, nurbsSsiCeilDiv naHi nurbsSsiNormShiftDen,
     nurbsSsiFloorDiv nbLo nurbsSsiNormShiftDen, nurbsSsiCeilDiv nbHi nurbsSsiNormShiftDen)
  else (naLo, naHi, nbLo, nbHi)

public theorem ns_scaleNorm_sym {pm : NurbsSsiPatchModel} {a b : Nat}
    (hp : NurbsSsiPatchValid pm 4096 64) (ha : a < 3) (hb : b < 3) :
    let r := nsScaleNorm pm a b
    nurbsSsiInSym r.1 nurbsSsiNormShiftLim ∧ nurbsSsiInSym r.2.1 nurbsSsiNormShiftLim ∧
    nurbsSsiInSym r.2.2.1 nurbsSsiNormShiftLim ∧ nurbsSsiInSym r.2.2.2 nurbsSsiNormShiftLim := by
  have ha0 := ns_patchNormBound_sym (isMax := false) hp ha
  have ha1 := ns_patchNormBound_sym (isMax := true) hp ha
  have hb0 := ns_patchNormBound_sym (isMax := false) hp hb
  have hb1 := ns_patchNormBound_sym (isMax := true) hp hb
  have := ns_patchNormBound_le pm a; have := ns_patchNormBound_le pm b
  have hM {v : Int} (h : nurbsSsiInSym v 1224099233792) :
      nurbsSsiInSym v ((nurbsSsiNormShiftDen : Int) * nurbsSsiNormShiftLim) := by
    unfold nurbsSsiInSym at h ⊢; unfold nurbsSsiNormShiftDen nurbsSsiNormShiftLim; omega
  by_cases hC : nurbsSsiPatchNormBound pm a false < -nurbsSsiNormShiftLim ∨
      nurbsSsiNormShiftLim < nurbsSsiPatchNormBound pm a true ∨
      nurbsSsiPatchNormBound pm b false < -nurbsSsiNormShiftLim ∨
      nurbsSsiNormShiftLim < nurbsSsiPatchNormBound pm b true
  · simp only [nsScaleNorm, hC, ↓reduceIte]
    exact ⟨ns_floorDiv_sym_of_mul (by decide) (by decide) (hM ha0),
           ns_ceilDiv_sym_of_mul (by decide) (by decide) (hM ha1),
           ns_floorDiv_sym_of_mul (by decide) (by decide) (hM hb0),
           ns_ceilDiv_sym_of_mul (by decide) (by decide) (hM hb1)⟩
  · simp only [nsScaleNorm, hC, ↓reduceIte]; unfold nurbsSsiInSym; omega

@[expose] public def nsPairSepAxis (p1 p2 : NurbsSsiPatchModel) (ax : Nat) : Prop :=
  nurbsSsiPatchAxisBound p1 ax true < nurbsSsiPatchAxisBound p2 ax false ∨
  nurbsSsiPatchAxisBound p2 ax true < nurbsSsiPatchAxisBound p1 ax false

public theorem ns_pairGate_bounds (p1 p2 : NurbsSsiPatchModel) :
    (nurbsSsiPatchPairGate p1 p2).status < 2 ^ 64 ∧
    (nurbsSsiPatchPairGate p1 p2).axis < 2 ^ 64 := by
  unfold nurbsSsiPatchPairGate; dsimp only; repeat (first | split | exact ⟨by decide, by decide⟩)

public theorem ns_pairGate_disjoint {p1 p2 : NurbsSsiPatchModel} {ax : Nat}
    (hax : ax < 3) (hNo : ∀ k, k < ax → ¬ nsPairSepAxis p1 p2 k)
    (hSep : nsPairSepAxis p1 p2 ax) :
    nurbsSsiPatchPairGate p1 p2 = ⟨nurbsSsiPairDisjoint, ax⟩ := by
  unfold nurbsSsiPatchPairGate; dsimp only
  have hCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · unfold nsPairSepAxis at hSep; simp only [decide_eq_true hSep, ↓reduceIte]
  · have h0 := hNo 0 (by decide); unfold nsPairSepAxis at h0 hSep
    simp only [decide_eq_false h0, decide_eq_true hSep, Bool.false_eq_true, ↓reduceIte]
  · have h0 := hNo 0 (by decide); have h1 := hNo 1 (by decide)
    unfold nsPairSepAxis at h0 h1 hSep
    simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_true hSep,
      Bool.false_eq_true, ↓reduceIte]

public theorem ns_pairGate_transverse {p1 p2 : NurbsSsiPatchModel} {ax : Nat}
    (hax : ax < 3) (hNoSep : ∀ k, k < 3 → ¬ nsPairSepAxis p1 p2 k)
    (hNoTr : ∀ k, k < ax → nurbsSsiConesTransverseAxis p1 p2 k = false)
    (hTr : nurbsSsiConesTransverseAxis p1 p2 ax = true) :
    nurbsSsiPatchPairGate p1 p2 = ⟨nurbsSsiPairTransverse, ax⟩ := by
  unfold nurbsSsiPatchPairGate; dsimp only
  have h0 := hNoSep 0 (by decide); have h1 := hNoSep 1 (by decide)
  have h2 := hNoSep 2 (by decide); unfold nsPairSepAxis at h0 h1 h2
  simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2,
    Bool.false_eq_true, ↓reduceIte]
  have hCases : ax = 0 ∨ ax = 1 ∨ ax = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · simp only [hTr, ↓reduceIte]
  · simp only [hNoTr 0 (by decide), hTr, Bool.false_eq_true, ↓reduceIte]
  · simp only [hNoTr 0 (by decide), hNoTr 1 (by decide), hTr, Bool.false_eq_true, ↓reduceIte]

public theorem ns_pairGate_indet {p1 p2 : NurbsSsiPatchModel}
    (hNoSep : ∀ k, k < 3 → ¬ nsPairSepAxis p1 p2 k)
    (hNoTr : ∀ k, k < 3 → nurbsSsiConesTransverseAxis p1 p2 k = false) :
    nurbsSsiPatchPairGate p1 p2 = ⟨nurbsSsiPairIndet, 0⟩ := by
  unfold nurbsSsiPatchPairGate; dsimp only
  have h0 := hNoSep 0 (by decide); have h1 := hNoSep 1 (by decide)
  have h2 := hNoSep 2 (by decide); unfold nsPairSepAxis at h0 h1 h2
  simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_false h2,
    hNoTr 0 (by decide), hNoTr 1 (by decide), hNoTr 2 (by decide),
    Bool.false_eq_true, ↓reduceIte]

public theorem ns_pair_fail_ret {p1 p2 : NurbsSsiPatchModel} {outPtr : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Cont [i64]}
    (hSlot : (NurbsSsiPairOutSlot outPtr ⋆ R) m)
    (hQ : ∀ rc m',
      (rc = 1#64 ↔ NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64) →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (NurbsSsiPairOutAt outPtr (nurbsSsiPatchPairGate p1 p2) ⋆ R) m') →
      (rc = 0#64 → (NurbsSsiPairOutSlot outPtr ⋆ R) m') → Q (rc, ()) m')
    (hNot : ¬ (NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64)) :
    Q (0#64, ()) m :=
  hQ 0#64 m (ns_fail0_iff hNot) (Or.inl rfl) (fun h => absurd h (by decide)) (fun _ => hSlot)

public theorem ns_pair_finish {p1 p2 : NurbsSsiPatchModel} {outPtr st ax : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {Q : Cont [i64]}
    (hm2 : (cell64 (outPtr + 8#64) ax ⋆ (cell64 outPtr st ⋆ R)) m2)
    (hOk : NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64)
    (hst : st = BitVec.ofNat 64 (nurbsSsiPatchPairGate p1 p2).status)
    (hax : ax = BitVec.ofNat 64 (nurbsSsiPatchPairGate p1 p2).axis)
    (hQ : ∀ rc m',
      (rc = 1#64 ↔ NurbsSsiPatchValid p1 4096 64 ∧ NurbsSsiPatchValid p2 4096 64) →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (NurbsSsiPairOutAt outPtr (nurbsSsiPatchPairGate p1 p2) ⋆ R) m') →
      (rc = 0#64 → (NurbsSsiPairOutSlot outPtr ⋆ R) m') → Q (rc, ()) m') :
    Q (1#64, ()) m2 := by
  rw [hst, hax] at hm2; have ⟨hSLt, hALt⟩ := ns_pairGate_bounds p1 p2
  have hOut : (NurbsSsiPairOutAt outPtr (nurbsSsiPatchPairGate p1 p2) ⋆ R) m2 :=
    ns_sep_weaken_l
      (fperm% hm2 : ((cell64 outPtr (BitVec.ofNat 64 (nurbsSsiPatchPairGate p1 p2).status) ⋆
        cell64 (outPtr + 8#64) (BitVec.ofNat 64 (nurbsSsiPatchPairGate p1 p2).axis)) ⋆ R) m2)
      fun _ hc => ⟨hSLt, hALt, hc⟩
  exact hQ 1#64 m2 ⟨fun _ => hOk, fun _ => rfl⟩ (Or.inr rfl) (fun _ => hOut)
    (fun h => absurd h (by decide))

#assert_std3 ns_wp_load64_eq
#assert_std3 ns_wp_let
#assert_std3 ns_wp_jnz
#assert_std3 ns_surfRo_fields
#assert_std3 ns_wp_store64_any
#assert_std3 ns_join_same_rev
#assert_std3 ns_join0_same_rev
#assert_std3 ns_word64Slots_unpack1
#assert_std3 ns_bv64_ofNat_eq_iff
#assert_std3 ns_zext32_ofNat
#assert_std3 ns_k_eq
#assert_std3 ns_k_ne
#assert_std3 ns_kind_gt_3
#assert_std3 ns_kind_le_3
#assert_std3 ns_shift256_ok
#assert_std3 ns_shift256_fail
#assert_std3 ns_ule_nat
#assert_std3 ns_ule_nat_false
#assert_std3 ns_ult3_true
#assert_std3 ns_ult3_false
#assert_std3 ns_flag_t
#assert_std3 ns_flag_f
#assert_std3 ns_step_mu
#assert_std3 ns_step_bv
#assert_std3 ns_slt_true
#assert_std3 ns_slt_false
#assert_std3 ns_sle_true
#assert_std3 ns_sle_false
#assert_std3 ns_sle_not_le
#assert_std3 ns_inI64_zero
#assert_std3 ns_lt
#assert_std3 ns_ge
#assert_std3 ns_bv64_shl2_add
#assert_std3 ns_dir_extract
#assert_std3 ns_dir_extract_mod
#assert_std3 ns_axis_extract
#assert_std3 ns_patch_ctrl_addr
#assert_std3 ns_patch_ctrl0_addr
#assert_std3 ns_patch_idx_addr
#assert_std3 ns_patch_idx_step_addr
#assert_std3 ns_bv64_negLim
#assert_std3 ns_fdiv_spec
#assert_std3 ns_cdiv_spec
#assert_std3 ns_localHl_spec
#assert_std3 ns_tan_spec
#assert_std3 ns_mul_sym_bound
#assert_std3 ns_ivMul_spec_of_sym
#assert_std3 ns_floorDiv_sym_of_mul
#assert_std3 ns_ceilDiv_sym_of_mul
#assert_std3 ns_ctrlComp_sym
#assert_std3 ns_localHl_bound
#assert_std3 ns_ivMul_sym_bound
#assert_std3 ns_minSq_bound
#assert_std3 ns_maxSq_bound
#assert_std3 nsPatchPrefix_step_j
#assert_std3 nsPatchPrefix_step_i
#assert_std3 nsPatchPrefix_done
#assert_std3 nsPatchPrefix_mem
#assert_std3 ns_listMin_append_singleton
#assert_std3 ns_listMax_append_singleton
#assert_std3 ns_listMin_dup_head
#assert_std3 ns_listMax_dup_head
#assert_std3 ns_patchIndices_head
#assert_std3 ns_listMin_bound
#assert_std3 ns_listMax_bound
#assert_std3 ns_patchAxisBound_sym
#assert_std3 ns_axis_ab_lt
#assert_std3 ns_pruneLoc_sym
#assert_std3 ns_prune_inner_i64
#assert_std3 ns_prune_post_i64
#assert_std3 ns_prune_allPos_step
#assert_std3 ns_prune_allNeg_step
#assert_std3 ns_prune_loc_step
#assert_std3 ns_prune_post_eq
#assert_std3 ns_prune_fail_ret
#assert_std3 ns_prune_ok_store
#assert_std3 ns_tan1_bounds
#assert_std3 ns_tan2_bounds
#assert_std3 ns_patchTanBound_sym
#assert_std3 ns_patchNormBound_sym
#assert_std3 ns_tan1_dup_eq
#assert_std3 ns_tan1_step
#assert_std3 ns_tan2_step
#assert_std3 ns_tan2_pt1_ro
#assert_std3 ns_ivMul_le
#assert_std3 ns_patchNormBound_le
#assert_std3 ns_scaleNorm_sym
#assert_std3 ns_pairGate_bounds
#assert_std3 ns_pairGate_disjoint
#assert_std3 ns_pairGate_transverse
#assert_std3 ns_pairGate_indet
#assert_std3 ns_pair_fail_ret
#assert_std3 ns_pair_finish
end LeanQbe.T.Examples.BRep.Proofs
