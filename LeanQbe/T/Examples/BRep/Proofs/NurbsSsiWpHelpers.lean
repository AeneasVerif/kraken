/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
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
# Shared FrameCalc V2.10 WP Helpers (`BRep/Proofs/NurbsSsiWpHelpers.lean`)

Reusable BitVec arithmetic, load/store, frame-lifting, and slot-packing lemmas shared across
all `37` pure-GPR FrameCalc V2.10 WP proofs for `NativeBRepNurbsSsi` (`<= std3`, `0 sorry`,
`0 maxHeartbeats`).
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

/-! ## 1. BitVec 64 Arithmetic & Range Helpers -/

public structure NsHoldPost (P : Prop) : Prop where
  val : P

public theorem ns_bv32_zext64_toNat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem ns_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem ns_bv64_ofInt_toInt {v : Int} (hv : NurbsSsiInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem ns_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem ns_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem ns_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]

public theorem ns_bv64_ofInt_ofNat (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp

public theorem ns_bv64_ofInt_eq_iff {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h
               rwa [ns_bv64_ofInt_toInt ha, ns_bv64_ofInt_toInt hb] at hi,
   fun h => by subst h; rfl⟩

public theorem ns_bv64_slt_iff {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, ns_bv64_ofInt_toInt ha, ns_bv64_ofInt_toInt hb]

public theorem ns_bv64_sle_iff {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b) :
    BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle_eq_decide, ns_bv64_ofInt_toInt ha, ns_bv64_ofInt_toInt hb]

public theorem ns_bv64_shift_le_iff {v : Int} (hv : NurbsSsiInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ nurbsSsiInSym v (B : Int) := by
  have htoInt : (BitVec.ofInt 64 v).toInt = v := ns_bv64_ofInt_toInt hv
  rw [BitVec.toInt_eq_toNat_cond] at htoInt
  generalize hn : (BitVec.ofInt 64 v).toNat = n at htoInt ⊢
  have hlt64 : n < 2 ^ 64 := hn ▸ (BitVec.ofInt 64 v).isLt
  unfold nurbsSsiInSym
  split at htoInt
  case isTrue h2 =>
    subst htoInt
    have hn63 : n < 2 ^ 63 :=
      Nat.lt_of_mul_lt_mul_left (a := 2) (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact h2)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add hn63 hB) (by decide)),
        Nat.two_mul, Nat.add_le_add_iff_right]
    exact ⟨fun h => ⟨by omega, Int.ofNat_le.mpr h⟩, fun h => Int.ofNat_le.mp h.2⟩
  case isFalse h2 =>
    subst htoInt
    have hn63 : 2 ^ 63 ≤ n :=
      Nat.le_of_mul_le_mul_left (c := 2)
        (by rw [show 2 * 2 ^ 63 = 2 ^ 64 from rfl]; exact Nat.le_of_not_lt h2) (by decide)
    by_cases hwrap : n + B < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hwrap]; exact ⟨fun _ => by omega, fun _ => by omega⟩
    · have hwle : 2 ^ 64 ≤ n + B := Nat.le_of_not_lt hwrap
      have hsubLt : n + B - 2 ^ 64 < B := by omega
      rw [Nat.mod_eq_sub_mod hwle,
          Nat.mod_eq_of_lt (Nat.lt_trans hsubLt (Nat.lt_trans hB (by decide)))]
      exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

public theorem ns_bv64_shift_ok {v : Int} (hv : NurbsSsiInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    nurbsSsiInSym v (B : Int) := by
  rw [ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega)] at h
  exact (ns_bv64_shift_le_iff hv hB).mp (Nat.le_of_not_lt h)

public theorem ns_bv64_shift_fail {v : Int} (hv : NurbsSsiInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : BitVec.toNat (BitVec.ofNat 64 (2 * B)) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ nurbsSsiInSym v (B : Int) := by
  rw [ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega)] at h
  exact fun hb => Nat.not_lt.mpr ((ns_bv64_shift_le_iff hv hB).mpr hb) h

public theorem ns_fail0_iff {P : Prop} (hN : ¬ P) : 0#64 = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun h => absurd h hN⟩

public theorem ns_inI64_of_sym {v B : Int} (h : nurbsSsiInSym v B) (hB : B < 2 ^ 63) :
    NurbsSsiInI64 v := by
  unfold NurbsSsiInI64 nurbsSsiInSym at *; omega

/-! ## 2. Load/Store & Separation-Logic Lifting Helpers -/

public theorem ns_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem ns_wp_load32 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem ns_wp_store64_cell {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a w0 v : BitVec 64} {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (h : (cell64 a w0 ⋆ R) m)
    (hk : ∀ m', (cell64 a v ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := store_cell64 v h
  exact ⟨st, hk _ hm'⟩

public theorem ns_sep_weaken_l {P P' Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, P m0 → P' m0) : (P' ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, hw m1 h1, h2⟩

public theorem ns_sep_weaken_r {P Q Q' : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ Q) m) (hw : ∀ m0, Q m0 → Q' m0) : (P ⋆ Q') m := by
  obtain ⟨m1, m2, u, d, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, u, d, h1, hw m2 h2⟩

public theorem ns_sep_ex_l {α : Type} {F : α → Mem 64 → Prop} {Q : Mem 64 → Prop} {m : Mem 64}
    (h : ((fun mx => ∃ a, F a mx) ⋆ Q) m) : ∃ a, (F a ⋆ Q) m := by
  obtain ⟨m1, m2, u, d, ⟨a, h1⟩, h2⟩ := sep_iff.mp h
  exact ⟨a, sep_iff.mpr ⟨m1, m2, u, d, h1, h2⟩⟩

public theorem ns_w64 {a w : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a w ⋆ P) m) : ((fun mx => ∃ v, cell64 a v mx) ⋆ P) m :=
  ns_sep_weaken_l h fun _ c => ⟨w, c⟩

private theorem ns_frame_eq {P R : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) : ∃ m2, R m2 ∧ (Eq m2 ⋆ P) m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
  exact ⟨m2, hm2, by fperm h1⟩

public theorem ns_frame_ctrlPt {P R : Mem 64 → Prop} {p : BitVec 64} {pt : NurbsSsiCtrlPtModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiCtrlPtRoAt p pt mR) :
    NurbsSsiCtrlPtRoAt p pt m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a1, a2, a3, a4, l0, l1, l2, l3⟩
  exact ⟨a1, a2, a3, a4, loadVal_frame hEq l0, loadVal_frame hEq l1,
    loadVal_frame hEq l2, loadVal_frame hEq l3⟩

public theorem ns_frame_curve {P R : Mem 64 → Prop} {p : BitVec 64} {c : NurbsSsiCurveModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiCurveRoAt p c mR) :
    NurbsSsiCurveRoAt p c m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a1, a2, a3, a4, a5, l0, l1, l2, hC, hK⟩
  refine ⟨a1, a2, a3, a4, a5, loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    fun i hi => ?_, fun j hj => ⟨(hK j hj).1, loadVal_frame hEq (hK j hj).2⟩⟩
  rcases hC i hi with ⟨b1, b2, b3, b4, c0, c1, c2, c3⟩
  exact ⟨b1, b2, b3, b4, loadVal_frame hEq c0, loadVal_frame hEq c1,
    loadVal_frame hEq c2, loadVal_frame hEq c3⟩

public theorem ns_frame_patch {P R : Mem 64 → Prop} {p : BitVec 64} {pm : NurbsSsiPatchModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiPatchRoAt p pm mR) :
    NurbsSsiPatchRoAt p pm m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a1, a2, a3, l0, l1, hC⟩
  refine ⟨a1, a2, a3, loadVal_frame hEq l0, loadVal_frame hEq l1, fun i hi => ?_⟩
  rcases hC i hi with ⟨b1, b2, b3, b4, c0, c1, c2, c3⟩
  exact ⟨b1, b2, b3, b4, loadVal_frame hEq c0, loadVal_frame hEq c1,
    loadVal_frame hEq c2, loadVal_frame hEq c3⟩

public theorem ns_frame_patchActive {P R : Mem 64 → Prop} {p : BitVec 64} {pm : NurbsSsiPatchModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiPatchActiveRoAt p pm mR) :
    NurbsSsiPatchActiveRoAt p pm m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a1, a2, a3, l0, l1, hC⟩
  refine ⟨a1, a2, a3, loadVal_frame hEq l0, loadVal_frame hEq l1, fun i j hi hj => ?_⟩
  rcases hC i j hi hj with ⟨b1, b2, b3, b4, c0, c1, c2, c3⟩
  exact ⟨b1, b2, b3, b4, loadVal_frame hEq c0, loadVal_frame hEq c1,
    loadVal_frame hEq c2, loadVal_frame hEq c3⟩

public theorem ns_patchRo_to_active {p : BitVec 64} {pm : NurbsSsiPatchModel} {m : Mem 64}
    (hdu : pm.degU ≤ 3) (hdv : pm.degV ≤ 3) (h : NurbsSsiPatchRoAt p pm m) :
    NurbsSsiPatchActiveRoAt p pm m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    fun i j hi hj => h.2.2.2.2.2 (i * 4 + j) (by omega)⟩

public theorem ns_frame_surf {P R : Mem 64 → Prop} {p : BitVec 64} {s : VkabSurfModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiSurfRoAt p s mR) :
    NurbsSsiSurfRoAt p s m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12, loadVal_frame hEq l13, loadVal_frame hEq l14, loadVal_frame hEq l15,
    loadVal_frame hEq l16⟩

public theorem ns_frame_profile {P R : Mem 64 → Prop} {p : BitVec 64}
    {prof : List NurbsSsiCtrlPtModel} {degV : Nat} {m : Mem 64}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiProfileRoAt p prof degV mR) :
    NurbsSsiProfileRoAt p prof degV m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨hlen, hC⟩
  refine ⟨hlen, fun j hj => ?_⟩
  rcases hC j hj with ⟨b1, b2, b3, b4, c0, c1, c2, c3⟩
  exact ⟨b1, b2, b3, b4, loadVal_frame hEq c0, loadVal_frame hEq c1,
    loadVal_frame hEq c2, loadVal_frame hEq c3⟩

public theorem ns_frame_ray {P R : Mem 64 → Prop} {p : BitVec 64} {r : NurbsSsiRayModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiRayRoAt p r mR) :
    NurbsSsiRayRoAt p r m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a0, a1, a2, a3, a4, a5, a6, l0, l1, l2, l3, l4, l5, l6⟩
  exact ⟨a0, a1, a2, a3, a4, a5, a6,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6⟩

public theorem ns_frame_rayBox {P R : Mem 64 → Prop} {p : BitVec 64} {b : NurbsSsiRayBoxModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiRayBoxRoAt p b mR) :
    NurbsSsiRayBoxRoAt p b m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a0, a1, a2, a3, a4, a5, a6, l0, l1, l2, l3, l4, l5, l6⟩
  exact ⟨a0, a1, a2, a3, a4, a5, a6,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6⟩

public theorem ns_frame_hint {P R : Mem 64 → Prop} {p : BitVec 64} {h : NurbsSsiHintModel}
    {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → NurbsSsiHintRoAt p h mR) :
    NurbsSsiHintRoAt p h m := by
  obtain ⟨m2, hm2, hEq⟩ := ns_frame_eq hm
  rcases hR m2 hm2 with ⟨a0, a1, lD, hY⟩
  exact ⟨a0, a1, loadVal_frame hEq lD, fun k hk => ⟨(hY k hk).1, loadVal_frame hEq (hY k hk).2⟩⟩

/-! ## 3. Slot Unpacking & Conversion Lemmas -/

public theorem ns_word64Slots_step (p c : BitVec 64) (n : Nat) :
    NurbsSsiWord64Slots (p + c) (n + 1) =
      ((fun m => ∃ w : BitVec 64, cell64 (p + c) w m) ⋆
       NurbsSsiWord64Slots (p + (c + 8#64)) n) := by
  simp only [NurbsSsiWord64Slots, BitVec.add_assoc]

public theorem ns_word64Slots_unpack2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NurbsSsiWord64Slots p 2 ⋆ R) m) :
    ∃ w0 w1 : BitVec 64, (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R) m := by
  simp only [NurbsSsiWord64Slots] at h
  obtain ⟨w0, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, by fperm h⟩

public theorem ns_word64Slots_unpack4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NurbsSsiWord64Slots p 4 ⋆ R) m) :
    ∃ w0 w1 w2 w3 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
       cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆ R) m := by
  simp only [NurbsSsiWord64Slots] at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, by fperm h⟩

public theorem ns_word64Slots_unpack8 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NurbsSsiWord64Slots p 8 ⋆ R) m) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7 ⋆ R) m := by
  simp only [NurbsSsiWord64Slots] at h
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
      show p + 40#64 + 8#64 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
      show p + 48#64 + 8#64 = p + 56#64 by rw [BitVec.add_assoc]; rfl] at h
  obtain ⟨w0, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 p w mx) ⋆ _) m)
  obtain ⟨w1, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 8#64) w mx) ⋆ _) m)
  obtain ⟨w2, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 16#64) w mx) ⋆ _) m)
  obtain ⟨w3, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 24#64) w mx) ⋆ _) m)
  obtain ⟨w4, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 32#64) w mx) ⋆ _) m)
  obtain ⟨w5, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 40#64) w mx) ⋆ _) m)
  obtain ⟨w6, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 48#64) w mx) ⋆ _) m)
  obtain ⟨w7, h⟩ := ns_sep_ex_l (fperm% h : ((fun mx => ∃ w, cell64 (p + 56#64) w mx) ⋆ _) m)
  exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, by fperm h⟩

public theorem ns_ctrlRange_ro {base : BitVec 64} {pts : List NurbsSsiCtrlPtModel}
    {active : Nat → Bool} {start rem idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NurbsSsiCtrlRangeAt base pts active start rem ⋆ R) m)
    (hlo : start ≤ idx) (hhi : idx < start + rem) (hact : active idx = true) :
    NurbsSsiCtrlPtRoAt (base + BitVec.ofNat 64 (32 * idx)) (nurbsSsiCtrlAt pts idx) m := by
  induction rem generalizing start R with
  | zero => omega
  | succ rem ih =>
    unfold NurbsSsiCtrlRangeAt at h
    by_cases heq : idx = start
    · subst heq
      have hhd : ((fun m => if active idx then
          NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * idx)) (nurbsSsiCtrlAt pts idx) m
        else NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) m) ⋆
        (NurbsSsiCtrlRangeAt base pts active (idx + 1) rem ⋆ R)) m := by fperm h
      obtain ⟨m1, m2, hu, hdj, h1, _⟩ := sep_iff.mp hhd
      simp only [hact, ↓reduceIte] at h1
      rcases h1 with ⟨b1, b2, b3, b4, hC⟩
      have hTot :
          (cell64 (base + BitVec.ofNat 64 (32 * idx))
             (BitVec.ofInt 64 (nurbsSsiCtrlAt pts idx).wx) ⋆
           cell64 (base + BitVec.ofNat 64 (32 * idx) + 8#64)
             (BitVec.ofInt 64 (nurbsSsiCtrlAt pts idx).wy) ⋆
           cell64 (base + BitVec.ofNat 64 (32 * idx) + 16#64)
             (BitVec.ofInt 64 (nurbsSsiCtrlAt pts idx).wz) ⋆
           cell64 (base + BitVec.ofNat 64 (32 * idx) + 24#64)
             (BitVec.ofInt 64 (nurbsSsiCtrlAt pts idx).w) ⋆
           Eq m2) m := by
        have hsep : ((cell64 _ _ ⋆ cell64 _ _ ⋆ cell64 _ _ ⋆ cell64 _ _) ⋆ Eq m2) m :=
          sep_iff.mpr ⟨m1, m2, hu, hdj, hC, rfl⟩
        fperm hsep
      exact ⟨b1, b2, b3, b4,
        loadVal_cell64 (fperm% hTot : (cell64 (base + BitVec.ofNat 64 (32 * idx)) _ ⋆ _) m),
        loadVal_cell64 (fperm% hTot : (cell64 (base + BitVec.ofNat 64 (32 * idx) + 8#64) _ ⋆ _) m),
        loadVal_cell64 (fperm% hTot : (cell64 (base + BitVec.ofNat 64 (32 * idx) + 16#64) _ ⋆ _) m),
        loadVal_cell64 (fperm% hTot : (cell64 (base + BitVec.ofNat 64 (32 * idx) + 24#64) _ ⋆ _) m)⟩
    · exact ih (fperm% h : (NurbsSsiCtrlRangeAt base pts active (start + 1) rem ⋆ _) m)
        (by omega) (by omega)

public theorem ns_patchWritten_to_activeRo {p : BitVec 64} {pm : NurbsSsiPatchModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : pm.ctrl.length = 16) (hdu : pm.degU ≤ 3) (hdv : pm.degV ≤ 3)
    (h : (NurbsSsiPatchWrittenAt p pm ⋆ R) m) :
    NurbsSsiPatchActiveRoAt p pm m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hd1, hd2, hC⟩, _⟩ := sep_iff.mp h
  have hTot : (cell64 p (BitVec.ofNat 64 pm.degU) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
      NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl
        (fun idx => decide (idx / 4 ≤ pm.degU ∧ idx % 4 ≤ pm.degV)) 0 16 ⋆ Eq m2) m := by
    have hsep := sep_iff.mpr ⟨m1, m2, hu, hdj, hC, rfl⟩; fperm hsep
  refine ⟨hd1, hd2, hlen,
    loadVal_cell64 (fperm% hTot : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hTot : (cell64 (p + 8#64) _ ⋆ _) m),
    fun i j hi hj => ?_⟩
  have hcr := ns_ctrlRange_ro (idx := i * 4 + j)
    (fperm% hTot : (NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl _ 0 16 ⋆ _) m)
    (Nat.zero_le _) (by omega)
    (decide_eq_true ⟨by omega, by omega⟩)
  have hAddr : p + 16#64 + BitVec.ofNat 64 (32 * (i * 4 + j)) =
      p + BitVec.ofNat 64 (16 + 32 * (i * 4 + j)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp
  rwa [hAddr] at hcr

#assert_std3 ns_bv32_zext64_toNat
#assert_std3 ns_bv64_ofNat_toNat
#assert_std3 ns_bv64_ofInt_toInt
#assert_std3 ns_bv64_ofInt_mul
#assert_std3 ns_bv64_ofInt_add
#assert_std3 ns_bv64_ofInt_sub
#assert_std3 ns_bv64_ofInt_ofNat
#assert_std3 ns_bv64_ofInt_eq_iff
#assert_std3 ns_bv64_slt_iff
#assert_std3 ns_bv64_sle_iff
#assert_std3 ns_bv64_shift_le_iff
#assert_std3 ns_bv64_shift_ok
#assert_std3 ns_bv64_shift_fail
#assert_std3 ns_fail0_iff
#assert_std3 ns_inI64_of_sym
#assert_std3 ns_wp_load64
#assert_std3 ns_wp_load32
#assert_std3 ns_wp_store64_cell
#assert_std3 ns_sep_weaken_l
#assert_std3 ns_sep_weaken_r
#assert_std3 ns_sep_ex_l
#assert_std3 ns_w64
#assert_std3 ns_frame_ctrlPt
#assert_std3 ns_frame_curve
#assert_std3 ns_frame_patch
#assert_std3 ns_frame_patchActive
#assert_std3 ns_patchRo_to_active
#assert_std3 ns_frame_surf
#assert_std3 ns_frame_profile
#assert_std3 ns_frame_ray
#assert_std3 ns_frame_rayBox
#assert_std3 ns_frame_hint
#assert_std3 ns_word64Slots_step
#assert_std3 ns_word64Slots_unpack2
#assert_std3 ns_word64Slots_unpack4
#assert_std3 ns_word64Slots_unpack8
#assert_std3 ns_ctrlRange_ro
#assert_std3 ns_patchWritten_to_activeRo
end LeanQbe.T.Examples.BRep.Proofs
