/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepVerify
public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyMath
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyFieldsWp
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyPass1Wp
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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# FrameCalc V2.10 WP Proofs — Tier D Refs, Edge Curves, Loops & Faces (`StepVerifyLoopWp.lean`)

Verifies functions `24`–`27` of `BRep/Src/StepVerify.lean` (`<= std3`, `0` `sorry`,
`100%` `#assert_std3`, FrameCalc V2.10 — zero `maxHeartbeats`):
* `brep_stepv_check_all_refs_wp` (`24`)
* `brep_stepv_check_edge_crv_wp` (`25`)
* `brep_stepv_check_edge_loop_wp` (`26`: literal `VERTEX_POINT :=:` closure + `0x00010001` pairing)
* `brep_stepv_check_face_wp` (`27`: AIC 511 `ADVANCED_FACE`, `<= 1` `FACE_OUTER_BOUND`)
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
open LeanQbe.T.Examples.BRep.Src.StepVerify
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.StepVerifyKit (bv64_add1_c bv64_maxLen_lt_c bv64_maxSlots_lt_f
  raw_getD_eq_of_load slotKind_of_mod64 wp_peel_fwd1_c)
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (bv32_zext64_toNat)

public theorem bv64_meas_step {n p1 p2 : Nat} {dn : BitVec 64} (hlt : p1 < p2) (h2 : p2 ≤ n) :
    (n - p2) * 2 + (if dn = 0 then 1 else 0) < (n - p1) * 2 + (if dn = 0 then 1 else 0) :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
    (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt h2) hlt) (by decide)) _

public theorem bv64_meas_done {n p1 p2 : Nat} (hle : p1 ≤ p2) (h2 : p2 ≤ n) :
    (n - p2) * 2 + (if (1 : BitVec 64) = 0 then 1 else 0) <
      (n - p1) * 2 + (if (0 : BitVec 64) = 0 then 1 else 0) := by
  have _ := h2
  have h1 : (if (1 : BitVec 64) = 0 then 1 else 0) = 0 := by decide
  have h0 : (if (0 : BitVec 64) = 0 then 1 else 0) = 1 := by decide
  rw [h1, h0, Nat.add_zero]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left hle n))

private theorem bv32_mod64 (x : BitVec 32) : x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

private theorem sv_len_succ_lt64 {a n : Nat} (ha : a ≤ n) (hMax : n ≤ stepVMaxLen) :
    a + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans ha hMax) 1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) bv64_maxLen_lt_c)

private theorem sv_len_lt64 {a n : Nat} (ha : a ≤ n) (hMax : n ≤ stepVMaxLen) : a < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_succ_self _) (sv_len_succ_lt64 ha hMax)

private theorem sv_ms_succ_lt64 {a ms : Nat} (ha : a ≤ ms) (hMs : ms ≤ stepVMaxSlots) :
    a + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans ha hMs) 1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) bv64_maxSlots_lt_f)

private theorem sv_ms_lt64 {a ms : Nat} (ha : a ≤ ms) (hMs : ms ≤ stepVMaxSlots) : a < 2 ^ 64 :=
  Nat.lt_trans (Nat.lt_succ_self _) (sv_ms_succ_lt64 ha hMs)

private theorem sv_lt_pow32_ms {a ms : Nat} (ha : a < ms) (hMs : ms ≤ stepVMaxSlots) : a < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha hMs) (by decide)

private theorem slot8_ne {a b r s : Nat} (hr : r < 8) (hs : s < 8) (h : a ≠ b ∨ r ≠ s) :
    8 * a + r ≠ 8 * b + s := by
  intro heq; rcases h with hne | hne
  · have hq := congrArg (· / 8) heq
    rw [Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, Nat.add_zero, Nat.add_zero] at hq; exact hne hq
  · have hm := congrArg (· % 8) heq
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hm
    exact hne hm

private theorem slot8_lt {id f ms : Nat} (hid : id < ms) (hf : f < 8) : 8 * id + f < 8 * ms :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hf _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 8 hid)

private theorem sv_sub_lt_of_lt {n a b : Nat} (hab : a < b) (hbn : b ≤ n) : n - b < n - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hab hbn) hab

private theorem sv_lt_of_lt_succ_ne {j id : Nat} (hj : j < id + 1) (hne : j ≠ id) : j < id :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne

private theorem sv_lt_of_not_le_mod {a n : Nat} (hEq : (BitVec.ofNat 64 n).toNat = n)
    (h : ¬ n % 2 ^ 64 ≤ a) : a < n := by
  rw [BitVec.toNat_ofNat] at hEq; rw [← hEq]; exact Nat.lt_of_not_le h

private theorem sv_lt_of_mod_lt {a n : Nat} (hEq : (BitVec.ofNat 64 n).toNat = n)
    (h : a < n % 2 ^ 64) : a < n := by
  rw [BitVec.toNat_ofNat] at hEq; rwa [hEq] at h

private theorem sv_le_of_not_lt_mod {a n : Nat} (hEq : (BitVec.ofNat 64 n).toNat = n)
    (h : ¬ a < n % 2 ^ 64) : n ≤ a := by
  rw [BitVec.toNat_ofNat] at hEq; rw [← hEq]; exact Nat.le_of_not_lt h

private theorem slot_set6_aux1_eq (ws : List (BitVec 32)) (id : Nat) (v : BitVec 32) (c : Nat) :
    slotAux1 (ws.set (8 * id + 6) v) c = slotAux1 ws c := by
  simp only [slotAux1]; rw [getD_set_ne (slot8_ne (by decide) (by decide) (Or.inr (by decide)))]

private theorem raw_getD_ne_of_load {raw : List UInt8} {i : Nat} (hlt : i < raw.length) {v : Nat}
    (hv : v < 256) (h : BitVec.setWidth 64 (raw[i]'hlt).toBitVec ≠ BitVec.ofNat 64 v) :
    raw.getD i 0 ≠ UInt8.ofNat v := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (raw[i]'hlt).toBitVec.isLt (by decide)),
    UInt8.toNat_toBitVec, bv64_ofNat_toNat_sv (Nat.lt_trans hv (by decide))]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at heq
  have := congrArg UInt8.toNat heq
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hv] using this

private theorem cs_aux1_pres_set_non_cs {ms id f : Nat} {v : BitVec 32}
    {w1 : List (BitVec 32)} (hf : f = 6 ∨ f = 7) (hneCs : slotKind w1 id ≠ stepKCs) :
    ∀ c, c < ms → slotKind w1 c = stepKCs → slotAux1 (w1.set (8 * id + f) v) c = slotAux1 w1 c := by
  intro c _ hKc
  rcases hf with rfl | rfl
  · simp only [slotAux1]; rw [getD_set_ne (slot8_ne (by decide) (by decide) (Or.inr (by decide)))]
  · have hne : c ≠ id := fun h => hneCs (h ▸ hKc)
    simp only [slotAux1]; rw [getD_set_ne (slot8_ne (by decide) (by decide) (Or.inl hne.symm))]

private theorem cs_aux1_pres_trans {ms : Nat} {w0 w1 w2 : List (BitVec 32)}
    (hSc : StepVSlotsSameCore ms w0 w1)
    (h1 : ∀ c, c < ms → slotKind w0 c = stepKCs → slotAux1 w1 c = slotAux1 w0 c)
    (h2 : ∀ c, c < ms → slotKind w1 c = stepKCs → slotAux1 w2 c = slotAux1 w1 c) :
    ∀ c, c < ms → slotKind w0 c = stepKCs → slotAux1 w2 c = slotAux1 w0 c := by
  intro c hc hK0
  exact (h2 c hc ((hSc.2.2 c hc).1.symm.trans hK0)).trans (h1 c hc hK0)

/-- 0-heartbeat step for `if (slots[id].kind != kVal) goto Jerr; rest`. -/
private theorem wp_slot0_ne_jump {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i32.mask} {descPtr bufPtr slotsPtr id : BitVec 64} {kVal : BitVec 32}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {Jerr : Cont []} {rest : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hErr : Jerr PUnit.unit m)
    (hOk : slotKind ws id.toNat = kVal.toNat → wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var id, Arg.imm 32, PUnit.unit))
        fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var slotsPtr, Arg.var p1.1, PUnit.unit)) fun p2 =>
      Expr.load i32 (Arg.var p2.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h)
        (Arg.var ld, Arg.imm kVal, PUnit.unit)) fun b =>
      Expr.jnz (Arg.var b.1) (Expr.jump Jerr PUnit.unit) rest) m := by
  have hLd := stepv_load_slot_f id 0 hid (by decide) hm
  have hAddr : slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * 0) = slotsPtr + id * 32#64 := by
    c0_grind
  rw [hAddr] at hLd
  refine ⟨ws.getD (8 * id.toNat) 0#32, hLd, fun _ => hErr, fun hF => hOk ?_⟩
  have hEq : ws.getD (8 * id.toNat) 0#32 = kVal := by
    have : (ws.getD (8 * id.toNat) 0#32 != kVal) = false := hF
    simpa [bne_iff_ne] using this
  unfold slotKind; rw [hEq]

/-- 0-heartbeat step for `if (slots[id].a0 != kVal) goto Jerr; rest`. -/
private theorem wp_slot3_ne_jump {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i32.mask} {descPtr bufPtr slotsPtr id : BitVec 64} {kVal : BitVec 32}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {Jerr : Cont []} {rest : Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hErr : Jerr PUnit.unit m)
    (hOk : slotA0 ws id.toNat = kVal.toNat → wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var id, Arg.imm 32, PUnit.unit))
        fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var slotsPtr, Arg.var p1.1, PUnit.unit)) fun p2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var p2.1, Arg.imm 12, PUnit.unit)) fun p3 =>
      Expr.load i32 (Arg.var p3.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h)
        (Arg.var ld, Arg.imm kVal, PUnit.unit)) fun b =>
      Expr.jnz (Arg.var b.1) (Expr.jump Jerr PUnit.unit) rest) m := by
  have hLd := stepv_load_slot_f id 3 hid (by decide) hm
  refine ⟨ws.getD (8 * id.toNat + 3) 0#32, hLd, fun _ => hErr, fun hF => hOk ?_⟩
  have hEq : ws.getD (8 * id.toNat + 3) 0#32 = kVal := by
    have : (ws.getD (8 * id.toNat + 3) 0#32 != kVal) = false := hF
    simpa [bne_iff_ne] using this
  unfold slotA0; rw [hEq]

/-- 0-heartbeat step for `if (slots[id].kind != kVal) return 0; rest`. -/
private theorem wp_slot0_ne_ret0 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i32.mask} {descPtr bufPtr slotsPtr id : BitVec 64} {kVal : BitVec 32}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {rest : Expr Val Cont [i64]}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hRet0 : Q (0#64, PUnit.unit) m)
    (hOk : slotKind ws id.toNat = kVal.toNat → wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var id, Arg.imm 32, PUnit.unit))
        fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var slotsPtr, Arg.var p1.1, PUnit.unit)) fun p2 =>
      Expr.load i32 (Arg.var p2.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h)
        (Arg.var ld, Arg.imm kVal, PUnit.unit)) fun b =>
      Expr.jnz (Arg.var b.1) (Expr.ret (Arg.imm 0, PUnit.unit)) rest) m := by
  have hLd := stepv_load_slot_f id 0 hid (by decide) hm
  have hAddr : slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * 0) = slotsPtr + id * 32#64 := by
    c0_grind
  rw [hAddr] at hLd
  refine ⟨ws.getD (8 * id.toNat) 0#32, hLd, fun _ => hRet0, fun hF => hOk ?_⟩
  have hEq : ws.getD (8 * id.toNat) 0#32 = kVal := by
    have : (ws.getD (8 * id.toNat) 0#32 != kVal) = false := hF
    simpa [bne_iff_ne] using this
  unfold slotKind; rw [hEq]

/-- 0-heartbeat step for `if (slots[id].a0 != kVal) return 0; rest`. -/
private theorem wp_slot3_ne_ret0 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i32.mask} {descPtr bufPtr slotsPtr id : BitVec 64} {kVal : BitVec 32}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {rest : Expr Val Cont [i64]}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hRet0 : Q (0#64, PUnit.unit) m)
    (hOk : slotA0 ws id.toNat = kVal.toNat → wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var id, Arg.imm 32, PUnit.unit))
        fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var slotsPtr, Arg.var p1.1, PUnit.unit)) fun p2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var p2.1, Arg.imm 12, PUnit.unit)) fun p3 =>
      Expr.load i32 (Arg.var p3.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h)
        (Arg.var ld, Arg.imm kVal, PUnit.unit)) fun b =>
      Expr.jnz (Arg.var b.1) (Expr.ret (Arg.imm 0, PUnit.unit)) rest) m := by
  have hLd := stepv_load_slot_f id 3 hid (by decide) hm
  refine ⟨ws.getD (8 * id.toNat + 3) 0#32, hLd, fun _ => hRet0, fun hF => hOk ?_⟩
  have hEq : ws.getD (8 * id.toNat + 3) 0#32 = kVal := by
    have : (ws.getD (8 * id.toNat + 3) 0#32 != kVal) = false := hF
    simpa [bne_iff_ne] using this
  unfold slotA0; rw [hEq]

/-- 0-heartbeat step for `if (slots[id].kind != kVal) { desc->err_code = errV; return 0; } rest`. -/
private theorem wp_slot0_ne_err {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i32.mask} {descPtr bufPtr slotsPtr id errV : BitVec 64} {kVal : BitVec 32}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {rest : Expr Val Cont [i64]}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms)
    (hFail : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws ⋆ R)
        (storeMem m i64 (descPtr + 40#64) errV) →
      Q (0#64, PUnit.unit) (storeMem m i64 (descPtr + 40#64) errV))
    (hOk : slotKind ws id.toNat = kVal.toNat → wp Γ Q X rest m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var id, Arg.imm 32, PUnit.unit))
        fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var slotsPtr, Arg.var p1.1, PUnit.unit)) fun p2 =>
      Expr.load i32 (Arg.var p2.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h)
        (Arg.var ld, Arg.imm kVal, PUnit.unit)) fun b =>
      Expr.jnz (Arg.var b.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
          Expr.store (t := i64) (Arg.imm errV) (Arg.var pe.1) (Expr.ret (Arg.imm 0, PUnit.unit)))
        rest) m := by
  have hLd := stepv_load_slot_f id 0 hid (by decide) hm
  have hAddr : slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * 0) = slotsPtr + id * 32#64 := by
    c0_grind
  rw [hAddr] at hLd
  refine ⟨ws.getD (8 * id.toNat) 0#32, hLd, fun _ => wp_err_ret_imm hm hFail, fun hF => hOk ?_⟩
  have hEq : ws.getD (8 * id.toNat) 0#32 = kVal := by
    have : (ws.getD (8 * id.toNat) 0#32 != kVal) = false := hF
    simpa [bne_iff_ne] using this
  unfold slotKind; rw [hEq]

private theorem wp_zext32_64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {v : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (BitVec.setWidth 64 v, PUnit.unit)) m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64)
      (Arg.var v, PUnit.unit)) k) m := h

/-- 0-heartbeat step for `u64 x = (u64)slots[id].f; rest`. -/
private theorem wp_load_slot_u64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr id : BitVec 64} {f : Nat}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hid : id.toNat < ms) (hf : f < 8)
    (hOk : wp Γ Q X (k (BitVec.setWidth 64 (ws.getD (8 * id.toNat + f) 0#32), PUnit.unit)) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var id, Arg.imm 32, PUnit.unit))
        fun p1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var slotsPtr, Arg.var p1.1, PUnit.unit)) fun p2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var p2.1, Arg.imm (BitVec.ofNat 64 (4 * f)), PUnit.unit)) fun p3 =>
      Expr.load i32 (Arg.var p3.1) fun ld =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var ld, PUnit.unit)) k) m :=
  ⟨ws.getD (8 * id.toNat + f) 0#32, stepv_load_slot_f id f hid hf hm, hOk⟩

/-! ## 1. Reusable Call Combinators (`24`–`27`) -/

public theorem wp_call_stepv_check_all_refs {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_all_refs" brepStepvCheckAllRefsSpec)
    (hMs2 : 2 ≤ ms) (hWf : StepVSlotsWf raw.length ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → (r = 1#64 → StepVAllRefsOk raw ms ws) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "brep_stepv_check_all_refs"
      (Arg.var descPtr, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err', (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      (res.1 = 1#64 → StepVAllRefsOk raw ms ws) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hMs2, hWf, hm, ?_⟩
    intro r err' m' hr hok hm'; exact ⟨err', hr, hok, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', hr, hok, hm'⟩; exact hk r err' m' hr hok hm'

public theorem wp_call_stepv_check_edge_crv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr crvBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_edge_crv" brepStepvCheckEdgeCrvSpec)
    (hCrv : crvBv.toNat < ms) (hWf : StepVSlotsWf raw.length ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64), (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → isStepVPrimCrvKind (slotKind ws crvBv.toNat) = true ∨
        slotKind ws crvBv.toNat = stepKSurfCrv) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_stepv_check_edge_crv"
      (Arg.var descPtr, Arg.var crvBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      (res.1 = 1#64 → isStepVPrimCrvKind (slotKind ws crvBv.toNat) = true ∨
        slotKind ws crvBv.toNat = stepKSurfCrv),
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hCrv, hWf, hm, ?_⟩
    intro r hr hok; exact ⟨rfl, hr, hok⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, hr, hok⟩; exact hk r hr hok

public theorem wp_call_stepv_check_edge_loop {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr elBv fbOriBv csBv pmBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_edge_loop" brepStepvCheckEdgeLoopSpec)
    (hEl : elBv.toNat < ms) (hCs : csBv.toNat < ms) (hWf : StepVSlotsWf raw.length ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → StepVSlotsSameCore ms ws ws' →
      (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws' c = slotAux1 ws c) →
      (pmBv ≠ 0#64 → ws' = ws) →
      (r = 1#64 → pmBv = 0#64 → StepVEdgeLoopOk ms ws' elBv.toNat) →
      (r = 1#64 → pmBv ≠ 0#64 → StepVEdgeLoopPaired ms ws' elBv.toNat csBv.toNat) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_check_edge_loop"
      (Arg.var descPtr, Arg.var elBv, Arg.var fbOriBv, Arg.var csBv, Arg.var pmBv,
        PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err' ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      StepVSlotsSameCore ms ws ws' ∧
      (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws' c = slotAux1 ws c) ∧
      (pmBv ≠ 0#64 → ws' = ws) ∧
      (res.1 = 1#64 → pmBv = 0#64 → StepVEdgeLoopOk ms ws' elBv.toNat) ∧
      (res.1 = 1#64 → pmBv ≠ 0#64 → StepVEdgeLoopPaired ms ws' elBv.toNat csBv.toNat) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hEl, hCs, hWf, hm, ?_⟩
    intro r err' ws' m' hr hsc hcs hpm h0 h1 hm'
    exact ⟨err', ws', hr, hsc, hcs, hpm, h0, h1, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', ws', hr, hsc, hcs, hpm, h0, h1, hm'⟩
    exact hk r err' ws' m' hr hsc hcs hpm h0 h1 hm'

public theorem wp_call_stepv_check_face {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr afBv csBv pmBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_check_face" brepStepvCheckFaceSpec)
    (hAf : afBv.toNat < ms) (hCs : csBv.toNat < ms) (hWf : StepVSlotsWf raw.length ms ws)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 0#64 ∨ r = 1#64) → StepVSlotsSameCore ms ws ws' →
      (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws' c = slotAux1 ws c) →
      (pmBv ≠ 0#64 → ws' = ws) →
      (r = 1#64 → pmBv = 0#64 → StepVFaceOk ms ws' afBv.toNat) →
      (r = 1#64 → pmBv ≠ 0#64 → StepVFacePaired ms ws' afBv.toNat csBv.toNat) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_check_face"
      (Arg.var descPtr, Arg.var afBv, Arg.var csBv, Arg.var pmBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err' ws', (res.1 = 0#64 ∨ res.1 = 1#64) ∧
      StepVSlotsSameCore ms ws ws' ∧
      (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws' c = slotAux1 ws c) ∧
      (pmBv ≠ 0#64 → ws' = ws) ∧
      (res.1 = 1#64 → pmBv = 0#64 → StepVFaceOk ms ws' afBv.toNat) ∧
      (res.1 = 1#64 → pmBv ≠ 0#64 → StepVFacePaired ms ws' afBv.toNat csBv.toNat) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hAf, hCs, hWf, hm, ?_⟩
    intro r err' ws' m' hr hsc hcs hpm h0 h1 hm'
    exact ⟨err', ws', hr, hsc, hcs, hpm, h0, h1, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', ws', hr, hsc, hcs, hpm, h0, h1, hm'⟩
    exact hk r err' ws' m' hr hsc hcs hpm h0 h1 hm'

/-! ## 2. Functions `24`–`25` (`check_all_refs`, `check_edge_crv`) -/

/-- 24. `brep_stepv_check_all_refs_wp`. -/
public theorem brep_stepv_check_all_refs_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hU64End : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hU64Val : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec)
    (hSkipStr : Γ.Has "brep_stepv_skip_str" brepStepvSkipStrSpec) :
    ∀ xs m Q X, brepStepvCheckAllRefsSpec xs m Q X →
      Func.wp Γ brep_stepv_check_all_refs.body xs m Q X := by
  dsimp [brep_stepv_check_all_refs]
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hMs2, hWf, hm, hQ⟩
  have ⟨hMax, hMsMax, _, _, _⟩ := stepv_state_props hm
  have hBuf := stepv_state_buf hm
  obtain ⟨RBuf, hBufR⟩ := stepv_state_as_buf hm
  have hLenEq := bv64_ofNat_toNat_sv (sv_len_lt64 (Nat.le_refl raw.length) hMax)
  have hMsEq := bv64_ofNat_toNat_sv (sv_ms_lt64 (Nat.le_refl ms) hMsMax)
  have hFail : ∀ (errV : BitVec 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws ⋆ R)
        (storeMem m i64 (descPtr + 40#64) errV) →
      Q (0#64, ()) (storeMem m i64 (descPtr + 40#64) errV) := fun errV hm' =>
    hQ 0#64 errV.toNat _ (Or.inl rfl) (fun h => by cases h) hm'
  dsimp only [Func.wp, brep_stepv_check_all_refs_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (id, ()) ml =>
      ml = m ∧ 1 ≤ id.toNat ∧ id.toNat ≤ ms ∧
      ∀ j, 1 ≤ j → j < id.toNat → slotKind ws j ≠ 0 →
        slotBodySt ws j ≤ slotBodyEn ws j ∧ slotBodyEn ws j < raw.length ∧
        StepVBodyRefsOk raw ms ws (slotBodyEn ws j) (slotBodySt ws j))
    (μ := fun (id, ()) => ms - id.toNat)
  · fjump
    exact ⟨rfl, by decide, Nat.le_trans (by decide) hMs2,
      fun _ hj1 hj2 => absurd (Nat.lt_of_le_of_lt hj1 hj2) (Nat.lt_irrefl _)⟩
  · rename_i hM hId1 hIdLe hPref
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hidLt : id.toNat < ms := sv_lt_of_mod_lt hMsEq (by assumption)
        apply wp_join_group (ts := [])
          (P := fun () mlj =>
            mlj = m ∧
            (slotKind ws id.toNat ≠ 0 →
              slotBodySt ws id.toNat ≤ slotBodyEn ws id.toNat ∧
              slotBodyEn ws id.toNat < raw.length ∧
              StepVBodyRefsOk raw ms ws (slotBodyEn ws id.toNat) (slotBodySt ws id.toNat)))
        · intro _ _ mlj ⟨hmlj, hCur⟩; rw [hmlj]; try dsimp only [Blocks.get]
          sym =>
            fsteps_nogrp
            · ftactic =>
              have h1 := bv64_add1_c (x := id) (sv_ms_succ_lt64 hIdLe hMsMax)
              change ms - (id + 1).toNat < ms - id.toNat
              rw [h1]; exact sv_sub_lt_of_lt (Nat.lt_succ_self _) hidLt
            · ftactic =>
              have h1 := bv64_add1_c (x := id) (sv_ms_succ_lt64 hIdLe hMsMax)
              refine ⟨rfl, by rw [h1]; exact Nat.le_trans hId1 (Nat.le_succ _),
                by rw [h1]; exact hidLt, fun j hj1 hj2 hjNz => ?_⟩
              by_cases heq : j = id.toNat
              · subst heq; exact hCur hjNz
              · exact hPref j hj1 (sv_lt_of_lt_succ_ne (h1 ▸ hj2) heq) hjNz
        · intro _ _
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_slot0 hm hidLt
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hKindNz : slotKind ws id.toNat ≠ 0 := by
                have hne : ws.getD (8 * id.toNat) 0#32 ≠ 0 := by assumption
                intro h0; apply hne; apply BitVec.eq_of_toNat_eq; exact h0
              have hCore := hWf.2 id.toNat hidLt hKindNz
              apply wp_load_slot (f := 1) hm hidLt (by decide); sym => fsteps_nogrp; ftactic =>
              apply wp_load_slot (f := 2) hm hidLt (by decide); sym => fsteps_nogrp; ftactic =>
              have hStEq : (BitVec.setWidth 64 (ws.getD (8 * id.toNat + 1) 0#32)).toNat =
                  slotBodySt ws id.toNat := bv32_zext64_toNat _
              have hEnEq : (BitVec.setWidth 64 (ws.getD (8 * id.toNat + 2) 0#32)).toNat =
                  slotBodyEn ws id.toNat := bv32_zext64_toNat _
              floop_inv
                (inv := fun (p, ()) mlp =>
                  mlp = m ∧ p.toNat ≤ slotBodyEn ws id.toNat ∧
                  (StepVBodyRefsOk raw ms ws (slotBodyEn ws id.toNat) p.toNat →
                    StepVBodyRefsOk raw ms ws (slotBodyEn ws id.toNat) (slotBodySt ws id.toNat)))
                (μ := fun (p, ()) => slotBodyEn ws id.toNat - p.toNat)
              · fjump; exact ⟨rfl, by rw [hStEq]; exact hCore.1, by rw [hStEq]; exact fun h => h⟩
              · rename_i hMp hpLe hCont
                have hEnLt : slotBodyEn ws id.toNat < raw.length := hCore.2.1
                have hStLeEn : slotBodySt ws id.toNat ≤ slotBodyEn ws id.toNat := hCore.1
                clear hCore hStEq
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hpLtEn : p.toNat < slotBodyEn ws id.toNat := by
                      have h : p.toNat < (ws.getD (8 * id.toNat + 2) 0#32).toNat % 2 ^ 64 :=
                        by assumption
                      rw [bv32_mod64] at h; exact h
                    have hpLt : p.toNat < raw.length := Nat.lt_trans hpLtEn hEnLt
                    apply wp_load8_buf hBuf hpLt
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_join_group (ts := [i64])
                      (P := fun (p', ()) mlj =>
                        mlj = m ∧ p.toNat < p'.toNat ∧ p'.toNat ≤ slotBodyEn ws id.toNat ∧
                        (StepVBodyRefsOk raw ms ws (slotBodyEn ws id.toNat) p'.toNat →
                          StepVBodyRefsOk raw ms ws (slotBodyEn ws id.toNat) p.toNat))
                    · rintro _ ⟨p', ⟨⟩⟩ mlj ⟨hmlj, hGt, hLe, hStep⟩
                      rw [hmlj]; try dsimp only [Blocks.get]
                      exact hMp (p', ()) m (sv_sub_lt_of_lt hGt hLe)
                        ⟨rfl, hLe, fun hTail => hCont (hStep hTail)⟩
                    · intro Jp hJp
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hB39 : raw.getD p.toNat 0 = 39 :=
                            raw_getD_eq_of_load hpLt (v := 39) (by decide) (by assumption)
                          apply wp_call_stepv_skip_str (posBv := p) hSkipStr hLenEq hBufR
                          intro p1 hp1
                          sym =>
                            fsteps
                            · ftactic => apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                            · ftactic => apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                            · ftactic =>
                              rcases hp1 with hE | ⟨hGe, _⟩
                              · exact absurd hE (by assumption)
                              · have hLeEn : p1.toNat ≤ slotBodyEn ws id.toNat := by
                                  have h : ¬ (ws.getD (8 * id.toNat + 2) 0#32).toNat %
                                      2 ^ 64 < p1.toNat := by assumption
                                  rw [bv32_mod64] at h; exact Nat.le_of_not_lt h
                                exact ⟨rfl,
                                  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hGe,
                                  hLeEn, StepVBodyRefsOk.skipStr hpLtEn hB39 hGe hLeEn⟩
                        · ftactic =>
                          have hNe39 : raw.getD p.toNat 0 ≠ 39 :=
                            raw_getD_ne_of_load hpLt (v := 39) (by decide) (by assumption)
                          apply wp_peel_fwd1_c; intro Jp2 hJp2
                          apply wp_join_group (ts := []) (P := fun () mlc => mlc = m)
                          · intro _ _ mlc hmlc; rw [hmlc]; try dsimp only [Blocks.get]
                            apply wp_peel_fwd1_c; intro Jp3 hJp3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hB35 : raw.getD p.toNat 0 = 35 :=
                                  raw_getD_eq_of_load hpLt (v := 35) (by decide) (by assumption)
                                have hp1 := bv64_add1_c (x := p)
                                  (sv_len_succ_lt64 (Nat.le_of_lt hpLt) hMax)
                                apply wp_call_stepv_u64_end_det (posBv := p + 1) hU64End
                                  hLenEq hBufR; intro re _ hre
                                sym =>
                                  fsteps
                                  · ftactic =>
                                      apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                                  · ftactic =>
                                      apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                                  · ftactic =>
                                    rcases hre with hE | ⟨hGtR, hLeR, hLen18, hDig⟩
                                    · exact absurd hE (by assumption)
                                    · have hReLe : re.toNat ≤ slotBodyEn ws id.toNat := by
                                        have h : ¬ (ws.getD (8 * id.toNat + 2) 0#32).toNat %
                                            2 ^ 64 < re.toNat := by assumption
                                        rw [bv32_mod64] at h; exact Nat.le_of_not_lt h
                                      apply wp_call_stepv_u64_val_det (stBv := p + 1)
                                        (enBv := re) hU64Val (Nat.le_of_lt hGtR) hLeR hBufR
                                      intro rid hRidVal
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                            apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                                        · ftactic =>
                                            apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                                        · ftactic =>
                                          have hRidLt : rid.toNat < ms :=
                                            sv_lt_of_not_le_mod hMsEq (by assumption)
                                          have hRidPos : 1 ≤ rid.toNat := by
                                            have hne : rid ≠ 0 := by assumption
                                            exact Nat.pos_of_ne_zero fun h0 =>
                                              hne (BitVec.eq_of_toNat_eq h0)
                                          have hPure : rid.toNat =
                                              stepvU64ValPure raw (p.toNat + 1) re.toNat := by
                                            rw [← hp1]; exact hRidVal hLen18 hDig
                                          apply wp_load_slot0 hm hRidLt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                                apply wp_store_err_imm hm; intro hmE;
                                                exact hFail _ hmE
                                            · ftactic =>
                                              have hSlotNz : slotKind ws rid.toNat ≠ 0 := by
                                                have hne : ws.getD (8 * rid.toNat) 0#32 ≠ 0 :=
                                                  by assumption
                                                intro h0; apply hne
                                                exact BitVec.eq_of_toNat_eq h0
                                              rw [hPure] at hRidPos hRidLt hSlotNz
                                              rw [hp1] at hGtR hLen18 hDig
                                              exact hJp3 re m
                                                (hJp2 re m (hJp (re, ()) m
                                                  ⟨rfl, Nat.lt_trans (Nat.lt_succ_self _) hGtR,
                                                    hReLe,
                                                    StepVBodyRefsOk.ref hpLtEn hB35 hGtR hReLe
                                                      hLen18 hDig hRidPos hRidLt hSlotNz⟩))
                              · ftactic =>
                                have hNe35 : raw.getD p.toNat 0 ≠ 35 :=
                                  raw_getD_ne_of_load hpLt (v := 35) (by decide) (by assumption)
                                have hp1 := bv64_add1_c (x := p)
                                  (sv_len_succ_lt64 (Nat.le_of_lt hpLt) hMax)
                                exact hJp3 (p + 1) m
                                  (hJp2 (p + 1) m (hJp (p + 1, ()) m
                                    ⟨rfl, by rw [hp1]; exact Nat.lt_succ_self _,
                                      by rw [hp1]; exact hpLtEn, fun hTail =>
                                      StepVBodyRefsOk.other hpLtEn hNe39 hNe35 (hp1 ▸ hTail)⟩))
                          · intro _ _
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hp1 := bv64_add1_c (x := p)
                                  (sv_len_succ_lt64 (Nat.le_of_lt hpLt) hMax)
                                have hp1LtEn : (p + 1).toNat < slotBodyEn ws id.toNat := by
                                  have h : (p + 1).toNat <
                                      (ws.getD (8 * id.toNat + 2) 0#32).toNat % 2 ^ 64 :=
                                    by assumption
                                  rw [bv32_mod64] at h; exact h
                                have hp1Lt : (p + 1).toNat < raw.length :=
                                  Nat.lt_trans hp1LtEn hEnLt
                                apply wp_load8_buf hBuf hp1Lt
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hB0 : raw.getD p.toNat 0 = 47 :=
                                      raw_getD_eq_of_load hpLt (v := 47) (by decide) (by assumption)
                                    have hB1 : raw.getD (p.toNat + 1) 0 = 42 := by
                                      rw [← hp1]
                                      exact raw_getD_eq_of_load hp1Lt (v := 42) (by decide)
                                        (by assumption)
                                    apply wp_call_stepv_skip_ws (posBv := p) hSkipWs
                                      hLenEq (Or.inr (Nat.le_of_lt hpLt)) hBufR
                                    intro p1 hp1w
                                    sym =>
                                      fsteps
                                      · ftactic =>
                                          apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                                      · ftactic =>
                                          apply wp_store_err_imm hm; intro hmE; exact hFail _ hmE
                                      · ftactic =>
                                        rcases hp1w with hE | ⟨_, _, hCmt⟩
                                        · exact absurd hE (by assumption)
                                        · have hP1Le : p1.toNat ≤ slotBodyEn ws id.toNat := by
                                            have h : ¬ (ws.getD (8 * id.toNat + 2) 0#32).toNat %
                                                2 ^ 64 < p1.toNat := by assumption
                                            rw [bv32_mod64] at h; exact Nat.le_of_not_lt h
                                          have hGt := hCmt (hp1 ▸ hp1Lt) hB0 hB1
                                          exact hJp2 p1 m (hJp (p1, ()) m
                                            ⟨rfl, hGt, hP1Le,
                                              StepVBodyRefsOk.skipCmt (hp1 ▸ hp1LtEn) hB0 hB1
                                                hGt hP1Le⟩)
                                  · ftactic => exact rfl
                              · ftactic => exact rfl
                              · ftactic => exact rfl
                  · ftactic =>
                    have hpEq : p.toNat = slotBodyEn ws id.toNat := by
                      have h : ¬ p.toNat < (ws.getD (8 * id.toNat + 2) 0#32).toNat % 2 ^ 64 :=
                        by assumption
                      rw [bv32_mod64] at h
                      exact Nat.le_antisymm hpLe (Nat.le_of_not_lt h)
                    exact ⟨rfl, fun _ => ⟨hStLeEn, hEnLt,
                      hCont (by rw [hpEq]; exact StepVBodyRefsOk.done)⟩⟩
            · ftactic =>
              have hK0 : slotKind ws id.toNat = 0 := by
                have h : ws.getD (8 * id.toNat) 0#32 = 0 := by assumption
                unfold slotKind; rw [h]; rfl
              exact ⟨rfl, fun hnz => absurd hK0 hnz⟩
      · ftactic =>
        have hIdGe := sv_le_of_not_lt_mod hMsEq (by assumption)
        exact hQ 1#64 errCode m (Or.inr rfl)
          (fun _ j hj1 hj2 hjNz => hPref j hj1 (Nat.lt_of_lt_of_le hj2 hIdGe) hjNz) hm

/-- 25. `brep_stepv_check_edge_crv_wp`. -/
public theorem brep_stepv_check_edge_crv_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec) :
    ∀ xs m Q X, brepStepvCheckEdgeCrvSpec xs m Q X →
      Func.wp Γ brep_stepv_check_edge_crv.body xs m Q X := by
  dsimp [brep_stepv_check_edge_crv]
  rintro ⟨descPtr, crvBv, ⟨⟩⟩ m Q X ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R,
    hCrv, hWf, hm, hQ⟩
  have ⟨hMax, hMsMax, _, _, _⟩ := stepv_state_props hm
  have hBuf := stepv_state_buf hm
  obtain ⟨RBuf, hBufR⟩ := stepv_state_as_buf hm
  have hLenEq := bv64_ofNat_toNat_sv (sv_len_lt64 (Nat.le_refl raw.length) hMax)
  have hMsEq := bv64_ofNat_toNat_sv (sv_ms_lt64 (Nat.le_refl ms) hMsMax)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => by cases h)
  dsimp only [Func.wp, brep_stepv_check_edge_crv_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_slot0 hm hCrv; sym => fsteps_nogrp; ftactic =>
  have hKeq : (BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat) 0#32)).toNat =
      slotKind ws crvBv.toNat := bv32_zext64_toNat _
  apply wp_join_group (ts := [i64, i64])
    (P := fun (cid, kv, ()) ml =>
      ml = m ∧ cid.toNat < ms ∧ kv.toNat = slotKind ws cid.toNat ∧
      (cid = crvBv ∨ slotKind ws crvBv.toNat = stepKSurfCrv))
  · rintro _ ⟨cid, kv, ⟨⟩⟩ ml ⟨hml, hCidLt, hKvEq, hOrig⟩
    rw [hml]; try dsimp only [Blocks.get]
    have hRet1OfPrim : isStepVPrimCrvKind kv.toNat = true → Q (1#64, ()) m := by
      intro hp
      refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
      rcases hOrig with rfl | hSc
      · exact Or.inl (hKvEq ▸ hp)
      · exact Or.inr hSc
    sym =>
      fsteps_nogrp
      · ftactic =>
        -- `STEPK_CRV_LINE`
        have hKL : slotKind ws cid.toNat = stepKCrvLine := by
          have h : kv = 27#64 := by assumption
          rw [← hKvEq, h]; rfl
        have hCore := hWf.2 cid.toNat hCidLt (by rw [hKL]; decide)
        have hCpLt : slotA0 ws cid.toNat < ms := hCore.2.2.1 (by simp [hKL])
        have hVcLt : slotA1 ws cid.toNat < ms := hCore.2.2.2.1 (by simp [hKL])
        clear hCore
        apply wp_load_slot (f := 3) hm hCidLt (by decide); apply wp_zext32_64
        apply wp_load_slot_u64 (f := 4) hm hCidLt (by decide)
        have hCpEq : (BitVec.setWidth 64 (ws.getD (8 * cid.toNat + 3) 0#32)).toNat =
            slotA0 ws cid.toNat := bv32_zext64_toNat _
        have hVcEq : (BitVec.setWidth 64 (ws.getD (8 * cid.toNat + 4) 0#32)).toNat =
            slotA1 ws cid.toNat := bv32_zext64_toNat _
        apply wp_slot0_ne_ret0 hm (by rw [hCpEq]; exact hCpLt) hRet0; intro _
        apply wp_slot3_ne_ret0 hm (by rw [hCpEq]; exact hCpLt) hRet0; intro _
        apply wp_slot0_ne_ret0 hm (by rw [hVcEq]; exact hVcLt) hRet0; intro hVcK0
        have hVcK : slotKind ws (slotA1 ws cid.toNat) = stepKVec := by rw [← hVcEq]; exact hVcK0
        have hDrLt : slotA0 ws (slotA1 ws cid.toNat) < ms :=
          (hWf.2 _ hVcLt (by rw [hVcK]; decide)).2.2.1 (by simp [hVcK])
        apply wp_load_slot_u64 (f := 3) hm (by rw [hVcEq]; exact hVcLt) (by decide)
        have hDrEq : (BitVec.setWidth 64 (ws.getD (8 * (BitVec.setWidth 64
            (ws.getD (8 * cid.toNat + 4) 0#32)).toNat + 3) 0#32)).toNat =
            slotA0 ws (slotA1 ws cid.toNat) := by rw [bv32_zext64_toNat, hVcEq]; rfl
        apply wp_slot0_ne_ret0 hm (by rw [hDrEq]; exact hDrLt) hRet0; intro _
        apply wp_slot3_ne_ret0 hm (by rw [hDrEq]; exact hDrLt) hRet0; intro _
        exact hRet1OfPrim (by rw [hKvEq, hKL]; decide)
      · ftactic =>
        -- `CRV_POS1 || CRV_POS2`
        apply wp_join_group (ts := [])
          (P := fun () ml2 => ml2 = m ∧
            (slotKind ws cid.toNat = stepKCrvPos1 ∨ slotKind ws cid.toNat = stepKCrvPos2))
        · intro _ _ ml2 ⟨hml2, hKPos⟩; rw [hml2]; try dsimp only [Blocks.get]
          have hAxLt : slotA0 ws cid.toNat < ms :=
            (hWf.2 cid.toNat hCidLt (by rcases hKPos with h | h <;> (rw [h]; decide))).2.2.1
              (by rcases hKPos with h | h <;> simp [h])
          apply wp_load_slot_u64 (f := 3) hm hCidLt (by decide)
          have hAxEq : (BitVec.setWidth 64 (ws.getD (8 * cid.toNat + 3) 0#32)).toNat =
              slotA0 ws cid.toNat := bv32_zext64_toNat _
          apply wp_slot0_ne_ret0 hm (by rw [hAxEq]; exact hAxLt) hRet0; intro hAxK0
          have hAxK : slotKind ws (slotA0 ws cid.toNat) = stepKAx2 := by rw [← hAxEq]; exact hAxK0
          have hCpLt : slotA0 ws (slotA0 ws cid.toNat) < ms :=
            (hWf.2 _ hAxLt (by rw [hAxK]; decide)).2.2.1 (by simp [hAxK])
          apply wp_load_slot_u64 (f := 3) hm (by rw [hAxEq]; exact hAxLt) (by decide)
          have hCpEq : (BitVec.setWidth 64 (ws.getD (8 * (BitVec.setWidth 64
              (ws.getD (8 * cid.toNat + 3) 0#32)).toNat + 3) 0#32)).toNat =
              slotA0 ws (slotA0 ws cid.toNat) := by rw [bv32_zext64_toNat, hAxEq]; rfl
          apply wp_slot0_ne_ret0 hm (by rw [hCpEq]; exact hCpLt) hRet0; intro _
          apply wp_slot3_ne_ret0 hm (by rw [hCpEq]; exact hCpLt) hRet0; intro _
          exact hRet1OfPrim (by rcases hKPos with h | h <;> (rw [hKvEq, h]; decide))
        · intro _ _
          sym =>
            fsteps
            · ftactic =>
              have h : kv = 28#64 := by assumption
              exact ⟨rfl, Or.inl (by rw [← hKvEq, h]; rfl)⟩
            · ftactic =>
              have h : kv = 29#64 := by assumption
              exact ⟨rfl, Or.inr (by rw [← hKvEq, h]; rfl)⟩
            · ftactic =>
              have h : kv = 30#64 := by assumption
              exact hRet1OfPrim (by rw [h]; decide)
            · ftactic =>
              have h : kv = 31#64 := by assumption
              exact hRet1OfPrim (by rw [h]; decide)
            · ftactic => exact hRet0
  · intro Jcrv hJcrv
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hKSc : slotKind ws crvBv.toNat = stepKSurfCrv := by
          have h : BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat) 0#32) = (33 : BitVec 64) :=
            by assumption
          rw [← hKeq, h]; rfl
        have hCore := hWf.2 crvBv.toNat hCrv (by rw [hKSc]; decide)
        have hC3Lt : slotA0 ws crvBv.toNat < ms := hCore.2.2.1 (by simp [hKSc])
        have hA2Le : slotA2 ws crvBv.toNat + 1 ≤ raw.length :=
          hCore.2.2.2.2.2.1 (by simp [hKSc])
        clear hCore hWf
        apply wp_load_slot (f := 5) hm hCrv (by decide); sym => fsteps_nogrp; ftactic =>
        have hA2Eq : (BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 5) 0#32)).toNat =
            slotA2 ws crvBv.toNat := bv32_zext64_toNat _
        have hP0 := bv64_add1_c
          (x := BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 5) 0#32))
          (by rw [hA2Eq]; exact sv_len_lt64 hA2Le hMax)
        floop_inv
          (inv := fun (p, _cnt, dn, ()) mlp =>
            mlp = m ∧ p.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1))
          (μ := fun (p, _, dn, ()) =>
            (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
        · fjump; exact ⟨rfl, by rw [hP0, hA2Eq]; exact hA2Le, Or.inl rfl⟩
        · rename_i hM hpLe hDn
          apply wp_cmp_eq_jnz
          · intro hdn0
            dsimp only [Arg.val] at hdn0
            apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
            apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
            apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
            apply wp_call_stepv_parse_ref (posBv := p) hRef hLenEq (Or.inr hpLe)
              hMsLe hBufR; intro rf hrf
            sym =>
              fsteps_nogrp
              · ftactic => exact hRet0
              · ftactic =>
                rcases hrf with h0 | ⟨hGtR, hLeR, _, hIdR⟩
                · exact absurd h0 (by assumption)
                · rw [hMsEq] at hIdR
                  apply wp_load_slot0 hm hIdR
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hRet0
                    · ftactic =>
                      apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
                      apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
                      apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs
                        hLenEq (Or.inr hLeR) hBufR; intro p1 hp1
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hRet0
                        · ftactic =>
                          apply wp_load_desc_len hm
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hRet0
                            · ftactic =>
                              rcases hp1 with hE | ⟨hGe1, hLe1, _⟩
                              · exact absurd hE (by assumption)
                              · have hp1Lt : p1.toNat < raw.length :=
                                  sv_lt_of_not_le_mod hLenEq (by assumption)
                                have hPLt1 : p.toNat < p1.toNat := Nat.lt_of_lt_of_le hGtR hGe1
                                apply wp_join_group (ts := [i64, i64])
                                  (P := fun (p', dn', ()) mlb =>
                                    (raw.length - p'.toNat) * 2 +
                                      (if dn' = 0 then 1 else 0) <
                                    (raw.length - p.toNat) * 2 +
                                      (if dn = 0 then 1 else 0) ∧
                                    mlb = m ∧ p'.toNat ≤ raw.length ∧
                                    (dn' = 0 ∨ dn' = 1))
                                · rintro _ ⟨p', dn', ⟨⟩⟩ mlb ⟨hDec, hInv⟩
                                  try dsimp only [Blocks.get]
                                  exact hM (p', _cnt + 1, dn', ()) mlb hDec hInv
                                · intro _ _
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_load_desc_buf hm
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_load8_buf hBuf hp1Lt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have h1 := bv64_add1_c (x := p1) (sv_len_succ_lt64 hLe1 hMax)
                                      have hLeS : (p1 + 1).toNat ≤ raw.length := by
                                        rw [h1]; exact hp1Lt
                                      exact ⟨bv64_meas_step
                                        (by rw [h1]; exact Nat.lt_trans hPLt1 (Nat.lt_succ_self _))
                                        hLeS, rfl, hLeS, hDn⟩
                                    · ftactic =>
                                      apply wp_load_desc_buf hm
                                      sym => fsteps_nogrp; ftactic =>
                                      apply wp_load8_buf hBuf hp1Lt
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          exact ⟨by
                                            rw [hdn0]
                                            exact bv64_meas_done (Nat.le_of_lt hPLt1) hLe1,
                                            rfl, hLe1, Or.inr rfl⟩
                                        · ftactic => exact hRet0
          · intro _
            refine ⟨fun _ => hRet0, fun _ => ⟨fun _ => hRet0, fun _ => ?_⟩⟩
            apply wp_load_slot_u64 (f := 3) hm hCrv (by decide)
            have hC3Eq : (BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 3) 0#32)).toNat =
                slotA0 ws crvBv.toNat := bv32_zext64_toNat _
            have hLd := stepv_load_slot_f
              (BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 3) 0#32)) 0
              (by rw [hC3Eq]; exact hC3Lt) (by decide) hm
            have hAddr : slotsPtr + BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 3) 0#32) *
                32#64 + BitVec.ofNat 64 (4 * 0) =
                slotsPtr + BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 3) 0#32) * 32#64 := by
              c0_grind
            rw [hAddr] at hLd
            exact ⟨ws.getD (8 * (BitVec.setWidth 64 (ws.getD (8 * crvBv.toNat + 3) 0#32)).toNat)
              0#32, hLd, hJcrv (_, _, ()) m ⟨rfl, by dsimp only [Arg.val]; rw [hC3Eq]; exact hC3Lt,
                by dsimp only [Arg.val]; rw [bv32_zext64_toNat]; rfl, Or.inr hKSc⟩⟩
      · ftactic =>
        exact ⟨rfl, hCrv, hKeq, Or.inl rfl⟩

/-! ## 3. Pure Invariant Helpers & Function `26` (`check_edge_loop`) -/

private def LoopOeValid (ms : Nat) (ws : List (BitVec 32)) (oe : Nat) : Prop :=
  oe < ms ∧ slotKind ws oe = stepKOe ∧
  let ec := slotA0 ws oe
  ec < ms ∧ slotKind ws ec = stepKEc ∧
  let vs := slotA0 ws ec
  let ve := slotA1 ws ec
  vs < ms ∧ slotKind ws vs = stepKVp ∧
  ve < ms ∧ slotKind ws ve = stepKVp ∧
  let cpS := slotA0 ws vs
  let cpE := slotA0 ws ve
  cpS < ms ∧ slotKind ws cpS = stepKCp ∧ slotA0 ws cpS = 3 ∧
  cpE < ms ∧ slotKind ws cpE = stepKCp ∧ slotA0 ws cpE = 3 ∧
  let crv := slotA2 ws ec
  crv < ms ∧ (isStepVPrimCrvKind (slotKind ws crv) = true ∨ slotKind ws crv = stepKSurfCrv)

private theorem sameCore_preserves_loopOeValid {ms oe : Nat} {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : LoopOeValid ms w1 oe) : LoopOeValid ms w2 oe := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  rcases hs.2.2 oe h1 with ⟨c1, _, _, ca0, _, _⟩
  rcases hs.2.2 _ h3 with ⟨c2, _, _, ca1, ca2, ca3⟩
  rcases hs.2.2 _ h5 with ⟨c3, _, _, ca4, _, _⟩
  rcases hs.2.2 _ h7 with ⟨c4, _, _, ca5, _, _⟩
  rcases hs.2.2 _ h9 with ⟨c5, _, _, ca6, _, _⟩
  rcases hs.2.2 _ h12 with ⟨c6, _, _, ca7, _, _⟩
  rcases hs.2.2 _ h15 with ⟨c7, _, _, _, _, _⟩
  unfold LoopOeValid; dsimp only at *
  rw [← c1, ← ca0, ← c2, ← ca1, ← ca2, ← ca3, ← c3, ← c4, ← ca4, ← ca5, ← c5, ← ca6, ← c6,
    ← ca7, ← c7]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

private theorem sameCore_preserves_effEnd {ms oe : Nat} {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h1 : oe < ms) (h3 : slotA0 w1 oe < ms) :
    slotOeEffEndpoints w2 oe = slotOeEffEndpoints w1 oe := by
  rcases hs.2.2 oe h1 with ⟨_, _, _, a0, a1, _⟩
  rcases hs.2.2 _ h3 with ⟨_, _, _, b0, b1, _⟩
  unfold slotOeEffEndpoints; dsimp only
  rw [← a0, ← a1, ← b0, ← b1]

private theorem stepv_aux_update_pres_oe {ws : List (BitVec 32)} {ec f elId : Nat}
    {v : BitVec 32} {oes : List Nat} (hf : f = 6 ∨ f = 7)
    (hEcKind : slotKind ws ec = stepKEc) (hOesKind : ∀ x ∈ oes, slotKind ws x = stepKOe)
    (hOesAux : ∀ x ∈ oes, slotAux1 ws x = elId) :
    ∀ x ∈ oes, slotAux1 (ws.set (8 * ec + f) v) x = elId := by
  intro x hx
  have hne : x ≠ ec := fun h => by subst h; have h1 := hOesKind x hx; rw [hEcKind] at h1; cases h1
  have hlt : f < 8 := hf.elim (· ▸ by decide) (· ▸ by decide)
  simp only [slotAux1]; rw [getD_set_ne (slot8_ne hlt (by decide) (Or.inl hne.symm))]
  exact hOesAux x hx

private def LoopStepPost (ms elId csId : Nat) (pmBv fVs pVe : BitVec 64)
    (ws ws1 : List (BitVec 32)) (oes : List Nat) : Prop :=
  StepVSlotsSameCore ms ws ws1 ∧
  (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws1 c = slotAux1 ws c) ∧
  (pmBv ≠ 0#64 → ws1 = ws) ∧
  (pmBv = 0#64 →
    oes.Nodup ∧ (∀ x ∈ oes, slotAux1 ws1 x = elId) ∧ (∀ oe ∈ oes, LoopOeValid ms ws1 oe) ∧
    (∀ h0 : oes.length > 0,
      (slotOeEffEndpoints ws1 (oes[0]'h0)).1 = fVs.toNat ∧
      (slotOeEffEndpoints ws1 (oes[oes.length - 1]'(Nat.sub_lt h0 (by decide)))).2 = pVe.toNat) ∧
    (∀ i (hi : i + 1 < oes.length),
      (slotOeEffEndpoints ws1 (oes[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi))).2 =
      (slotOeEffEndpoints ws1 (oes[i + 1]'hi)).1)) ∧
  (pmBv ≠ 0#64 →
    ∀ oe ∈ oes, oe < ms ∧ slotKind ws1 oe = stepKOe ∧
      let ec := slotA0 ws1 oe
      ec < ms ∧ slotKind ws1 ec = stepKEc ∧
      slotAux1 ws1 ec = csId ∧ slotAux0 ws1 ec = 0x00010001)

private theorem loopStepPost_push_p0 {ms elId csId oeId : Nat}
    {pmBv fVs' eve : BitVec 64} {ws ws1 wsA wsD : List (BitVec 32)} {oes : List Nat}
    (hpm0 : pmBv = 0#64) (hNd : oes.Nodup) (hNotMem : oeId ∉ oes)
    (hSc1 : StepVSlotsSameCore ms ws ws1) (hSc1A : StepVSlotsSameCore ms ws1 wsA)
    (hScAD : StepVSlotsSameCore ms wsA wsD)
    (hCsD : ∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 wsD c = slotAux1 ws c)
    (hAllO : ∀ oe ∈ oes, LoopOeValid ms ws1 oe) (hOeNew : LoopOeValid ms wsA oeId)
    (hAuxD : ∀ x ∈ oes ++ [oeId], slotAux1 wsD x = elId)
    (hEff : (slotOeEffEndpoints wsA oeId).2 = eve.toNat)
    (hF0' : ∀ h0 : (oes ++ [oeId]).length > 0,
      (slotOeEffEndpoints wsA ((oes ++ [oeId])[0]'h0)).1 = fVs'.toNat)
    (hCh' : ∀ i (hi : i + 1 < (oes ++ [oeId]).length),
      (slotOeEffEndpoints wsA ((oes ++ [oeId])[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi))).2 =
      (slotOeEffEndpoints wsA ((oes ++ [oeId])[i + 1]'hi)).1) :
    LoopStepPost ms elId csId pmBv fVs' eve ws wsD (oes ++ [oeId]) := by
  have hScD := sameCore_trans (sameCore_trans hSc1 hSc1A) hScAD
  have hAllA : ∀ oe ∈ oes ++ [oeId], LoopOeValid ms wsA oe := by
    intro oe hoe; simp only [List.mem_append, List.mem_singleton] at hoe
    rcases hoe with hm | rfl
    · exact sameCore_preserves_loopOeValid hSc1A (hAllO oe hm)
    · exact hOeNew
  have hEndAD : ∀ oe ∈ oes ++ [oeId],
      slotOeEffEndpoints wsD oe = slotOeEffEndpoints wsA oe := fun oe hoe =>
    let h := hAllA oe hoe; sameCore_preserves_effEnd hScAD h.1 h.2.2.1
  refine ⟨hScD, hCsD, fun h => absurd hpm0 h, fun _ => ⟨?_, hAuxD, ?_, ?_, ?_⟩,
    fun h => absurd hpm0 h⟩
  · exact List.nodup_append.mpr ⟨hNd, by simp, fun a ha b hb => by
      simp at hb; subst hb; intro heq; exact hNotMem (heq ▸ ha)⟩
  · intro oe hoe; exact sameCore_preserves_loopOeValid hScAD (hAllA oe hoe)
  · intro h0
    refine ⟨by rw [hEndAD _ (List.getElem_mem h0)]; exact hF0' h0, ?_⟩
    have hLast : (oes ++ [oeId])[(oes ++ [oeId]).length - 1]'(Nat.sub_lt h0 (by decide)) = oeId :=
      by simp
    rw [hEndAD _ (List.getElem_mem _), hLast, hEff]
  · intro i hi
    rw [hEndAD _ (List.getElem_mem _), hEndAD _ (List.getElem_mem hi)]; exact hCh' i hi

private theorem el_aux_push_oe {ms oeId : Nat} {elBv : BitVec 64}
    {ws1 : List (BitVec 32)} {oes : List Nat}
    (hWs1Len : ws1.length = 8 * ms) (hMsMax : ms ≤ stepVMaxSlots) (hEl : elBv.toNat < ms)
    (hOeLt : oeId < ms) (hNotMem : oeId ∉ oes)
    (hAuxO : ∀ x ∈ oes, slotAux1 ws1 x = elBv.toNat) :
    ∀ x ∈ oes ++ [oeId], slotAux1 (ws1.set (8 * oeId + 7) (elBv.truncate 32)) x = elBv.toNat := by
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hm | rfl
  · have hne : x ≠ oeId := fun h => hNotMem (h ▸ hm)
    simp only [slotAux1]
    rw [getD_set_ne (slot8_ne (by decide) (by decide) (Or.inl hne.symm))]; exact hAuxO x hm
  · simp only [slotAux1]
    rw [getD_set_eq (hWs1Len ▸ slot8_lt hOeLt (by decide)),
      bv64_trunc32_toNat_sv (sv_lt_pow32_ms hEl hMsMax)]

private theorem el_ec_reset_aux_pres {ms elId oeId ec : Nat} {csBv : BitVec 64}
    {ws1 wsA : List (BitVec 32)} {oes : List Nat}
    (hWsALen : wsA.length = 8 * ms) (hOeLt : oeId < ms) (hOeK : slotKind ws1 oeId = stepKOe)
    (hEcLt : ec < ms) (hEcK' : slotKind wsA ec = stepKEc) (hSc1A : StepVSlotsSameCore ms ws1 wsA)
    (hAllO : ∀ oe ∈ oes, LoopOeValid ms ws1 oe)
    (hAuxA : ∀ x ∈ oes ++ [oeId], slotAux1 wsA x = elId) :
    let wsB1 := wsA.set (8 * ec + 7) (BitVec.setWidth 32 csBv)
    let wsB2 := wsB1.set (8 * ec + 6) 0#32
    StepVSlotsSameCore ms wsA wsB2 ∧ ∀ x ∈ oes ++ [oeId], slotAux1 wsB2 x = elId := by
  have hS1 : StepVSlotsSameCore ms wsA (wsA.set (8 * ec + 7) (BitVec.setWidth 32 csBv)) :=
    sameCore_of_set_aux hWsALen (Or.inr rfl)
  have hS2 := sameCore_of_set_aux hS1.2.1 (id := ec) (f := 6) (v := 0#32) (Or.inl rfl)
  have hOesKA : ∀ x ∈ oes ++ [oeId], slotKind wsA x = stepKOe := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · have h1 := hAllO x hm; exact (hSc1A.2.2 x h1.1).1.symm.trans h1.2.1
    · exact (hSc1A.2.2 x hOeLt).1.symm.trans hOeK
  have hAux1 := stepv_aux_update_pres_oe (ec := ec) (f := 7) (v := BitVec.setWidth 32 csBv)
    (Or.inr rfl) hEcK' hOesKA hAuxA
  have hOesKB : ∀ x ∈ oes ++ [oeId],
      slotKind (wsA.set (8 * ec + 7) (BitVec.setWidth 32 csBv)) x = stepKOe := fun x hx =>
    (hS1.2.2 x (by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hm | rfl
      · exact (hAllO x hm).1
      · exact hOeLt)).1.symm.trans (hOesKA x hx)
  have hEcKB : slotKind (wsA.set (8 * ec + 7) (BitVec.setWidth 32 csBv)) ec = stepKEc :=
    (hS1.2.2 ec hEcLt).1.symm.trans hEcK'
  exact ⟨sameCore_trans hS1 hS2, stepv_aux_update_pres_oe (ec := ec) (f := 6) (v := 0#32)
    (Or.inl rfl) hEcKB hOesKB hAux1⟩

private theorem el_ec_inc_aux_pres {ms elId oeId ec : Nat} {v : BitVec 32}
    {ws1 wsA wsC : List (BitVec 32)} {oes : List Nat}
    (hOeLt : oeId < ms) (hOeK : slotKind ws1 oeId = stepKOe) (hEcLt : ec < ms)
    (hEcK' : slotKind wsA ec = stepKEc) (hSc1A : StepVSlotsSameCore ms ws1 wsA)
    (hScAC : StepVSlotsSameCore ms wsA wsC)
    (hAllO : ∀ oe ∈ oes, LoopOeValid ms ws1 oe)
    (hAuxC : ∀ x ∈ oes ++ [oeId], slotAux1 wsC x = elId) :
    StepVSlotsSameCore ms wsA (wsC.set (8 * ec + 6) v) ∧
    ∀ x ∈ oes ++ [oeId], slotAux1 (wsC.set (8 * ec + 6) v) x = elId := by
  have hScCD := sameCore_of_set_aux hScAC.2.1 (id := ec) (f := 6) (v := v) (Or.inl rfl)
  have hEcKC : slotKind wsC ec = stepKEc := (hScAC.2.2 ec hEcLt).1.symm.trans hEcK'
  have hOesKC : ∀ x ∈ oes ++ [oeId], slotKind wsC x = stepKOe := by
    intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · have h1 := hAllO x hm
      exact (hScAC.2.2 x h1.1).1.symm.trans ((hSc1A.2.2 x h1.1).1.symm.trans h1.2.1)
    · exact (hScAC.2.2 x hOeLt).1.symm.trans ((hSc1A.2.2 x hOeLt).1.symm.trans hOeK)
  exact ⟨sameCore_trans hScAC hScCD,
    stepv_aux_update_pres_oe (ec := ec) (f := 6) (v := v) (Or.inl rfl) hEcKC hOesKC hAuxC⟩

private theorem el_chain_push_nonempty {ms oeId fVsN pVeN evsN eveN : Nat}
    {ws1 wsA : List (BitVec 32)} {oes : List Nat}
    (hPos : oes.length > 0) (hPvEq : pVeN = evsN)
    (hSc1A : StepVSlotsSameCore ms ws1 wsA) (hAllO : ∀ oe ∈ oes, LoopOeValid ms ws1 oe)
    (hEndsO : ∀ h0 : oes.length > 0,
      (slotOeEffEndpoints ws1 (oes[0]'h0)).1 = fVsN ∧
      (slotOeEffEndpoints ws1 (oes[oes.length - 1]'(Nat.sub_lt h0 (by decide)))).2 = pVeN)
    (hChainO : ∀ i (hi : i + 1 < oes.length),
      (slotOeEffEndpoints ws1 (oes[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi))).2 =
      (slotOeEffEndpoints ws1 (oes[i + 1]'hi)).1)
    (hEff : (evsN, eveN) = slotOeEffEndpoints wsA oeId) :
    (∀ h0 : (oes ++ [oeId]).length > 0,
      (slotOeEffEndpoints wsA ((oes ++ [oeId])[0]'h0)).1 = fVsN) ∧
    (∀ i (hi : i + 1 < (oes ++ [oeId]).length),
      (slotOeEffEndpoints wsA ((oes ++ [oeId])[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi))).2 =
      (slotOeEffEndpoints wsA ((oes ++ [oeId])[i + 1]'hi)).1) := by
  have hEnd1A : ∀ oe ∈ oes, slotOeEffEndpoints wsA oe = slotOeEffEndpoints ws1 oe := fun oe hoe =>
    let h := hAllO oe hoe; sameCore_preserves_effEnd hSc1A h.1 h.2.2.1
  refine ⟨fun _ => ?_, fun i hi => ?_⟩
  · rw [List.getElem_append_left hPos, hEnd1A _ (List.getElem_mem hPos)]; exact (hEndsO hPos).1
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < oes.length
    · rw [List.getElem_append_left (Nat.lt_trans (Nat.lt_succ_self i) hlt),
        List.getElem_append_left hlt, hEnd1A _ (List.getElem_mem _),
        hEnd1A _ (List.getElem_mem hlt)]
      exact hChainO i hlt
    · have hEqS : i + 1 = oes.length :=
        Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt)
      have hiLt : i < oes.length := hEqS ▸ Nat.lt_succ_self i
      rw [List.getElem_append_left hiLt, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hIdx0 : i + 1 - oes.length = 0 := by rw [hEqS, Nat.sub_self]
      simp only [hIdx0, List.getElem_cons_zero]
      rw [hEnd1A _ (List.getElem_mem hiLt), ← hEff]
      have hEqI : oes[i]'hiLt = oes[oes.length - 1]'(Nat.sub_lt hPos (by decide)) := by
        congr 1; rw [← hEqS, Nat.add_sub_cancel]
      rw [hEqI, (hEndsO hPos).2, hPvEq]

private theorem el_loop_close_p0 {ms elId fVsN pVeN : Nat}
    {ws ws1 : List (BitVec 32)} {oes : List Nat}
    (hEl : elId < ms) (hElKind : slotKind ws elId = stepKEl)
    (hSc1 : StepVSlotsSameCore ms ws ws1) (hCntPos : oes.length ≥ 1)
    (hWrap : pVeN = fVsN) (hNd : oes.Nodup)
    (hAllO : ∀ oe ∈ oes, LoopOeValid ms ws1 oe)
    (hEndsO : ∀ h0 : oes.length > 0,
      (slotOeEffEndpoints ws1 (oes[0]'h0)).1 = fVsN ∧
      (slotOeEffEndpoints ws1 (oes[oes.length - 1]'(Nat.sub_lt h0 (by decide)))).2 = pVeN)
    (hChainO : ∀ i (hi : i + 1 < oes.length),
      (slotOeEffEndpoints ws1 (oes[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi))).2 =
      (slotOeEffEndpoints ws1 (oes[i + 1]'hi)).1) :
    StepVEdgeLoopOk ms ws1 elId := by
  refine ⟨hEl, (hSc1.2.2 elId hEl).1.symm.trans hElKind, oes, hCntPos, hNd, hAllO, fun i hi => ?_⟩
  by_cases hlt : i + 1 < oes.length
  · simp only [Nat.mod_eq_of_lt hlt]; exact hChainO i hlt
  · have hEqS : i + 1 = oes.length := Nat.le_antisymm hi (Nat.le_of_not_lt hlt)
    have hMod : (i + 1) % oes.length = 0 := by rw [hEqS, Nat.mod_self]
    simp only [hMod]
    have hEqI : oes[i]'hi = oes[oes.length - 1]'(Nat.sub_lt hCntPos (by decide)) := by
      congr 1; rw [← hEqS, Nat.add_sub_cancel]
    rw [hEqI, (hEndsO hCntPos).2, (hEndsO hCntPos).1, hWrap]

private theorem wp_el_comma_rparen_step {Γ : Env} {Q : Cont [i64]} {X : XPost} {ml2 : Mem 64}
    {h1 h2 h3 h4 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr p rf cnt dn e1 e2 : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws2 : List (BitVec 32)} {R : Mem 64 → Prop}
    {hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec}
    {kBack : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hMax : raw.length ≤ stepVMaxLen) (hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length)
    (hGtR : p.toNat < (rf >>> 32#64).toNat) (hLeR : (rf >>> 32#64).toNat ≤ raw.length)
    (hCntLe : cnt.toNat ≤ p.toNat) (hDn : dn = 0 ∨ dn = 1) (hdn0 : dn = 0)
    (hm2 : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws2 ⋆ R) ml2)
    (hFail2 : ∀ {ml : Mem 64} (errV : BitVec 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws2 ⋆ R)
        (storeMem ml i64 (descPtr + 40#64) errV) →
      Q (0#64, ()) (storeMem ml i64 (descPtr + 40#64) errV))
    (hBack : ∀ p' dn' : BitVec 64,
      (raw.length - p'.toNat) * 2 + (if dn' = 0 then 1 else 0) <
        (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0) →
      p'.toNat ≤ raw.length → (cnt + 1).toNat ≤ p'.toNat → (dn' = 0 ∨ dn' = 1) →
      wp Γ Q X (kBack (p', dn', PUnit.unit)) ml2) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var cnt, Arg.imm 1, PUnit.unit)) fun _ =>
      Expr.load i64 (Arg.var descPtr) fun bf1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var descPtr, Arg.imm 8, PUnit.unit)) fun l1p =>
      Expr.load i64 (Arg.var l1p.1) fun ln1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.lshr i64)
        (Arg.var rf, Arg.imm 32, PUnit.unit)) fun rfhi =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (Arg.var bf1, Arg.var ln1, Arg.var rfhi.1, PUnit.unit) fun p2 =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
            Expr.store (t := i64) (Arg.imm e1) (Arg.var pe.1) (Expr.ret (Arg.imm 0, PUnit.unit)))
          Blocks.nil)
        fun Je =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
          (Arg.var p2.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit)) fun be1 =>
        Expr.jnz (Arg.var be1.1) (Expr.jump Je.1 PUnit.unit)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 8, PUnit.unit)) fun l2p =>
          Expr.load i64 (Arg.var l2p.1) fun ln2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
            (Arg.var p2.1, Arg.var ln2, PUnit.unit)) fun be2 =>
          Expr.jnz (Arg.var be2.1) (Expr.jump Je.1 PUnit.unit)
            (Expr.group (sig := [[i64, i64]])
              (fun _ => Blocks.cons kBack Blocks.nil)
              fun Jb =>
              Expr.load i64 (Arg.var descPtr) fun bf2 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var bf2, Arg.var p2.1, PUnit.unit)) fun bp1 =>
              Expr.load i8 (Arg.var bp1.1) fun ch1 =>
              Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch1, PUnit.unit))
                fun c1u =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                (Arg.var c1u.1, Arg.imm 44, PUnit.unit)) fun isc =>
              Expr.jnz (Arg.var isc.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var p2.1, Arg.imm 1, PUnit.unit)) fun p2n =>
                  Expr.jump Jb.1 (Arg.var p2n.1, Arg.var dn, PUnit.unit))
                (Expr.load i64 (Arg.var descPtr) fun bf3 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var bf3, Arg.var p2.1, PUnit.unit)) fun bp2 =>
                Expr.load i8 (Arg.var bp2.1) fun ch2 =>
                Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch2, PUnit.unit))
                  fun c2u =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                  (Arg.var c2u.1, Arg.imm 41, PUnit.unit)) fun isr =>
                Expr.jnz (Arg.var isr.1)
                  (Expr.jump Jb.1 (Arg.var p2.1, Arg.imm 1, PUnit.unit))
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
                    Expr.store (t := i64) (Arg.imm e2) (Arg.var pe.1)
                      (Expr.ret (Arg.imm 0, PUnit.unit))))))) ml2 := by
  obtain ⟨RBuf2, hBufR2⟩ := stepv_state_as_buf hm2
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_buf hm2; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm2; sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepv_skip_ws (posBv := rf >>> 32#64) hSkipWs hLenEq (Or.inr hLeR) hBufR2
  intro p2 hp2
  intro Je ⟨hJe, _⟩
  have hErrJe : Je.1 PUnit.unit ml2 := hJe PUnit.unit ml2 (wp_err_ret_imm hm2 (hFail2 _))
  apply wp_cmp_eq_jnz
  · intro _; exact hErrJe
  · intro hp2Ne
    sym => fsteps_nogrp; ftactic =>
    apply wp_load_desc_len hm2
    sym =>
      fsteps_nogrp
      · ftactic => exact hErrJe
      · ftactic =>
        rcases hp2 with hE | ⟨hGe2, hLe2, _⟩
        · exact absurd hE hp2Ne
        · have hp2Lt : p2.toNat < raw.length := sv_lt_of_not_le_mod hLenEq (by assumption)
          have hPLt2 : p.toNat < p2.toNat := Nat.lt_of_lt_of_le hGtR hGe2
          have hCntLt2 : cnt.toNat < p2.toNat := Nat.lt_of_le_of_lt hCntLe hPLt2
          have hcnt1 := bv64_add1_c (x := cnt)
            (sv_len_succ_lt64 (Nat.le_of_lt (Nat.lt_trans hCntLt2 hp2Lt)) hMax)
          intro Jb ⟨hJb, _⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_load_desc_buf hm2; sym => fsteps_nogrp; ftactic =>
          apply wp_load8_buf (stepv_state_buf hm2) hp2Lt
          sym =>
            fsteps_nogrp
            · ftactic =>
              have h1 := bv64_add1_c (x := p2) (sv_len_succ_lt64 hLe2 hMax)
              have hP2SLe : (p2 + 1).toNat ≤ raw.length := by rw [h1]; exact hp2Lt
              exact hJb (p2 + 1, dn, ()) ml2
                (hBack (p2 + 1) dn
                  (bv64_meas_step (h1.symm ▸ Nat.lt_trans hPLt2 (Nat.lt_succ_self _)) hP2SLe)
                  hP2SLe (by rw [hcnt1, h1]; exact Nat.le_trans hCntLt2 (Nat.le_succ _)) hDn)
            · ftactic =>
              apply wp_load_desc_buf hm2; sym => fsteps_nogrp; ftactic =>
              apply wp_load8_buf (stepv_state_buf hm2) hp2Lt
              sym =>
                fsteps_nogrp
                · ftactic =>
                  exact hJb (p2, 1, ()) ml2
                    (hBack p2 1 (by rw [hdn0]; exact bv64_meas_done (Nat.le_of_lt hPLt2) hLe2)
                      hLe2 (by rw [hcnt1]; exact hCntLt2) (Or.inr rfl))
                · ftactic => exact wp_err_ret_imm hm2 (hFail2 _)

private theorem wp_el_check_oe_geom {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h1 h2 h3 h4 h5 h6 h7 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr ecBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode oeId : Nat}
    {ws1 wsA : List (BitVec 32)} {R : Mem 64 → Prop}
    {hEdgeCrv : Γ.Has "brep_stepv_check_edge_crv" brepStepvCheckEdgeCrvSpec}
    {kOk : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hOeLt : oeId < ms) (hOeK : slotKind ws1 oeId = stepKOe)
    (hSc1A : StepVSlotsSameCore ms ws1 wsA)
    (hEcLt : slotA0 ws1 oeId < ms) (hEcEq : ecBv.toNat = slotA0 ws1 oeId)
    (hEcK' : slotKind wsA (slotA0 ws1 oeId) = stepKEc)
    (hWfA : StepVSlotsWf raw.length ms wsA)
    (hmA : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode wsA ⋆ R) m)
    (hFailA : ∀ {ml : Mem 64} (errV : BitVec 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat wsA ⋆ R)
        (storeMem ml i64 (descPtr + 40#64) errV) →
      Q (0#64, ()) (storeMem ml i64 (descPtr + 40#64) errV))
    (hOk : ∀ vsBv veBv : BitVec 64,
      vsBv.toNat = slotA0 wsA (slotA0 ws1 oeId) →
      veBv.toNat = slotA1 wsA (slotA0 ws1 oeId) →
      LoopOeValid ms wsA oeId → wp Γ Q X (kOk (vsBv, PUnit.unit) (veBv, PUnit.unit)) m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var ecBv, Arg.imm 32,
        PUnit.unit)) fun o1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var o1.1,
        PUnit.unit)) fun a1 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var a1.1, Arg.imm 12,
        PUnit.unit)) fun f1 =>
      Expr.load i32 (Arg.var f1.1) fun v1 =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var v1, PUnit.unit)) fun vsBv =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var ecBv, Arg.imm 32,
        PUnit.unit)) fun o2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var o2.1,
        PUnit.unit)) fun a2 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var a2.1, Arg.imm 16,
        PUnit.unit)) fun f2 =>
      Expr.load i32 (Arg.var f2.1) fun v2 =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var v2, PUnit.unit)) fun veBv =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var ecBv, Arg.imm 32,
        PUnit.unit)) fun o3 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var o3.1,
        PUnit.unit)) fun a3 =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var a3.1, Arg.imm 20,
        PUnit.unit)) fun f3 =>
      Expr.load i32 (Arg.var f3.1) fun v3 =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var v3, PUnit.unit)) fun crvBv =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var descPtr, Arg.imm 40,
            PUnit.unit)) fun pe =>
          Expr.store (t := i64) (Arg.imm 306) (Arg.var pe.1) (Expr.ret (Arg.imm 0, PUnit.unit)))
          Blocks.nil)
        fun J306 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var vsBv.1, Arg.imm 32,
          PUnit.unit)) fun vo1 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var vo1.1,
          PUnit.unit)) fun va1 =>
        Expr.load i32 (Arg.var va1.1) fun vk1 =>
        Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h1) (Arg.var vk1,
          Arg.imm 16, PUnit.unit)) fun c1 =>
        Expr.jnz (Arg.var c1.1) (Expr.jump J306.1 PUnit.unit)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var veBv.1, Arg.imm 32,
            PUnit.unit)) fun vo2 =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var vo2.1,
            PUnit.unit)) fun va2 =>
          Expr.load i32 (Arg.var va2.1) fun vk2 =>
          Expr.let_ (Op.mk (sig := [i32, i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h2) (Arg.var vk2,
            Arg.imm 16, PUnit.unit)) fun c2 =>
          Expr.jnz (Arg.var c2.1) (Expr.jump J306.1 PUnit.unit)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var vsBv.1, Arg.imm 32,
              PUnit.unit)) fun co1 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var co1.1,
              PUnit.unit)) fun ca1 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ca1.1, Arg.imm 12,
              PUnit.unit)) fun cf1 =>
            Expr.load i32 (Arg.var cf1.1) fun cv1 =>
            Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var cv1,
              PUnit.unit)) fun cpsBv =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var veBv.1, Arg.imm 32,
              PUnit.unit)) fun co2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr, Arg.var co2.1,
              PUnit.unit)) fun ca2 =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var ca2.1, Arg.imm 12,
              PUnit.unit)) fun cf2 =>
            Expr.load i32 (Arg.var cf2.1) fun cv2 =>
            Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.var cv2,
              PUnit.unit)) fun cpeBv =>
            Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var descPtr, Arg.imm 40,
                  PUnit.unit)) fun pe =>
                Expr.store (t := i64) (Arg.imm 307) (Arg.var pe.1) (Expr.ret (Arg.imm 0,
                  PUnit.unit)))
                Blocks.nil)
              fun J307 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var cpsBv.1, Arg.imm 32,
                PUnit.unit)) fun po1 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr,
                Arg.var po1.1, PUnit.unit)) fun pa1 =>
              Expr.load i32 (Arg.var pa1.1) fun pk1 =>
              Expr.let_ (Op.mk (sig := [i32,
                i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h3) (Arg.var pk1, Arg.imm 17,
                PUnit.unit)) fun pc1 =>
              Expr.jnz (Arg.var pc1.1) (Expr.jump J307.1 PUnit.unit)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var cpsBv.1,
                  Arg.imm 32, PUnit.unit)) fun po2 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr,
                  Arg.var po2.1, PUnit.unit)) fun pa2 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var pa2.1, Arg.imm 12,
                  PUnit.unit)) fun pf2 =>
                Expr.load i32 (Arg.var pf2.1) fun pd1 =>
                Expr.let_ (Op.mk (sig := [i32,
                  i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h4) (Arg.var pd1, Arg.imm 3,
                  PUnit.unit)) fun pc2 =>
                Expr.jnz (Arg.var pc2.1) (Expr.jump J307.1 PUnit.unit)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var cpeBv.1,
                    Arg.imm 32, PUnit.unit)) fun po3 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr,
                    Arg.var po3.1, PUnit.unit)) fun pa3 =>
                  Expr.load i32 (Arg.var pa3.1) fun pk2 =>
                  Expr.let_ (Op.mk (sig := [i32,
                    i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h5) (Arg.var pk2, Arg.imm 17,
                    PUnit.unit)) fun pc3 =>
                  Expr.jnz (Arg.var pc3.1) (Expr.jump J307.1 PUnit.unit)
                    (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64) (Arg.var cpeBv.1,
                      Arg.imm 32, PUnit.unit)) fun po4 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var slotsPtr,
                      Arg.var po4.1, PUnit.unit)) fun pa4 =>
                    Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var pa4.1,
                      Arg.imm 12, PUnit.unit)) fun pf4 =>
                    Expr.load i32 (Arg.var pf4.1) fun pd2 =>
                    Expr.let_ (Op.mk (sig := [i32,
                      i32]) (OpCode.cmp CmpOp.ne i32 Ty.bool h6) (Arg.var pd2, Arg.imm 3,
                      PUnit.unit)) fun pc4 =>
                    Expr.jnz (Arg.var pc4.1) (Expr.jump J307.1 PUnit.unit)
                      (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_stepv_check_edge_crv"
                        (Arg.var descPtr, Arg.var crvBv.1, PUnit.unit) fun rcrv =>
                      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h7)
                        (Arg.var rcrv.1, Arg.imm 0, PUnit.unit)) fun bcrv =>
                      Expr.jnz (Arg.var bcrv.1)
                        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64) (Arg.var descPtr,
                          Arg.imm 40, PUnit.unit)) fun pe =>
                        Expr.store (t := i64) (Arg.imm 308) (Arg.var pe.1) (Expr.ret (Arg.imm 0,
                          PUnit.unit)))
                        (kOk vsBv veBv)))))))) m := by
  have hEcCore := hWfA.2 (slotA0 ws1 oeId) hEcLt (by rw [hEcK']; decide)
  have hVsLt : slotA0 wsA (slotA0 ws1 oeId) < ms := hEcCore.2.2.1 (by simp [hEcK'])
  have hVeLt : slotA1 wsA (slotA0 ws1 oeId) < ms := hEcCore.2.2.2.1 (Or.inl hEcK')
  have hCrvLt : slotA2 wsA (slotA0 ws1 oeId) < ms := hEcCore.2.2.2.2.1 hEcK'
  apply wp_load_slot_u64 (f := 3) hmA (by rw [hEcEq]; exact hEcLt) (by decide)
  apply wp_load_slot_u64 (f := 4) hmA (by rw [hEcEq]; exact hEcLt) (by decide)
  apply wp_load_slot_u64 (f := 5) hmA (by rw [hEcEq]; exact hEcLt) (by decide)
  have hVsEq : (BitVec.setWidth 64 (wsA.getD (8 * ecBv.toNat + 3) 0#32)).toNat =
      slotA0 wsA (slotA0 ws1 oeId) := by rw [bv32_zext64_toNat, hEcEq]; rfl
  have hVeEq : (BitVec.setWidth 64 (wsA.getD (8 * ecBv.toNat + 4) 0#32)).toNat =
      slotA1 wsA (slotA0 ws1 oeId) := by rw [bv32_zext64_toNat, hEcEq]; rfl
  have hCrvEq : (BitVec.setWidth 64 (wsA.getD (8 * ecBv.toNat + 5) 0#32)).toNat =
      slotA2 wsA (slotA0 ws1 oeId) := by rw [bv32_zext64_toNat, hEcEq]; rfl
  intro J306 ⟨hJ306, _⟩
  have hErr306 : J306.1 PUnit.unit m := hJ306 PUnit.unit m (wp_err_ret_imm hmA (hFailA _))
  apply wp_slot0_ne_jump hmA (by rw [hVsEq]; exact hVsLt) hErr306; intro hVsK0
  apply wp_slot0_ne_jump hmA (by rw [hVeEq]; exact hVeLt) hErr306; intro hVeK0
  have hVsK : slotKind wsA (slotA0 wsA (slotA0 ws1 oeId)) = stepKVp := by rw [← hVsEq]; exact hVsK0
  have hVeK : slotKind wsA (slotA1 wsA (slotA0 ws1 oeId)) = stepKVp := by rw [← hVeEq]; exact hVeK0
  have hCpSLt : slotA0 wsA (slotA0 wsA (slotA0 ws1 oeId)) < ms :=
    (hWfA.2 _ hVsLt (by rw [hVsK]; decide)).2.2.1 (Or.inl hVsK)
  have hCpELt : slotA0 wsA (slotA1 wsA (slotA0 ws1 oeId)) < ms :=
    (hWfA.2 _ hVeLt (by rw [hVeK]; decide)).2.2.1 (Or.inl hVeK)
  apply wp_load_slot_u64 (f := 3) hmA (by rw [hVsEq]; exact hVsLt) (by decide)
  apply wp_load_slot_u64 (f := 3) hmA (by rw [hVeEq]; exact hVeLt) (by decide)
  have hCpSEq : (BitVec.setWidth 64 (wsA.getD (8 * (BitVec.setWidth 64
      (wsA.getD (8 * ecBv.toNat + 3) 0#32)).toNat + 3) 0#32)).toNat =
      slotA0 wsA (slotA0 wsA (slotA0 ws1 oeId)) := by rw [bv32_zext64_toNat, hVsEq]; rfl
  have hCpEEq : (BitVec.setWidth 64 (wsA.getD (8 * (BitVec.setWidth 64
      (wsA.getD (8 * ecBv.toNat + 4) 0#32)).toNat + 3) 0#32)).toNat =
      slotA0 wsA (slotA1 wsA (slotA0 ws1 oeId)) := by rw [bv32_zext64_toNat, hVeEq]; rfl
  intro J307 ⟨hJ307, _⟩
  have hErr307 : J307.1 PUnit.unit m := hJ307 PUnit.unit m (wp_err_ret_imm hmA (hFailA _))
  apply wp_slot0_ne_jump hmA (by rw [hCpSEq]; exact hCpSLt) hErr307; intro hCpSK0
  apply wp_slot3_ne_jump hmA (by rw [hCpSEq]; exact hCpSLt) hErr307; intro hCpS30
  apply wp_slot0_ne_jump hmA (by rw [hCpEEq]; exact hCpELt) hErr307; intro hCpEK0
  apply wp_slot3_ne_jump hmA (by rw [hCpEEq]; exact hCpELt) hErr307; intro hCpE30
  apply wp_call_stepv_check_edge_crv hEdgeCrv (by rw [hCrvEq]; exact hCrvLt) hWfA hmA
  intro rcrv hrcrv hCrvOk
  apply wp_cmp_eq_jnz
  · intro _; exact wp_err_ret_imm hmA (hFailA _)
  · intro hrcrvNe
    refine hOk _ _ hVsEq hVeEq ?_
    unfold LoopOeValid
    have hA0Eq : slotA0 wsA oeId = slotA0 ws1 oeId := (hSc1A.2.2 _ hOeLt).2.2.2.1.symm
    have hKOeA : slotKind wsA oeId = stepKOe := (hSc1A.2.2 _ hOeLt).1.symm.trans hOeK
    dsimp only; rw [hA0Eq]
    refine ⟨hOeLt, hKOeA, hEcLt, hEcK', hVsLt, hVsK, hVeLt, hVeK,
      hCpSLt, by rw [← hCpSEq]; exact hCpSK0, by rw [← hCpSEq]; exact hCpS30,
      hCpELt, by rw [← hCpEEq]; exact hCpEK0, by rw [← hCpEEq]; exact hCpE30,
      hCrvLt, by rw [← hCrvEq]; exact hCrvOk (hrcrv.resolve_left hrcrvNe)⟩

private theorem el_pass1_push_oe {ms csId oeId : Nat} {ws1 : List (BitVec 32)} {oes : List Nat}
    (hOeLt : oeId < ms) (hOeK : slotKind ws1 oeId = stepKOe) (hEcLt : slotA0 ws1 oeId < ms)
    (hEcK : slotKind ws1 (slotA0 ws1 oeId) = stepKEc)
    (hAux1Eq : slotAux1 ws1 (slotA0 ws1 oeId) = csId)
    (hAux0Eq : slotAux0 ws1 (slotA0 ws1 oeId) = 0x00010001)
    (hP1 : ∀ oe ∈ oes, oe < ms ∧ slotKind ws1 oe = stepKOe ∧
      let ec := slotA0 ws1 oe
      ec < ms ∧ slotKind ws1 ec = stepKEc ∧ slotAux1 ws1 ec = csId ∧ slotAux0 ws1 ec = 0x00010001) :
    ∀ oe ∈ oes ++ [oeId], oe < ms ∧ slotKind ws1 oe = stepKOe ∧
      let ec := slotA0 ws1 oe
      ec < ms ∧ slotKind ws1 ec = stepKEc ∧ slotAux1 ws1 ec = csId ∧
        slotAux0 ws1 ec = 0x00010001 := by
  intro oe hoe; simp only [List.mem_append, List.mem_singleton] at hoe
  rcases hoe with hm | rfl
  · exact hP1 oe hm
  · exact ⟨hOeLt, hOeK, hEcLt, hEcK, hAux1Eq, hAux0Eq⟩

/-- 26. `brep_stepv_check_edge_loop_wp`: literal `VERTEX_POINT :=:` closure + `0x00010001`. -/
public theorem brep_stepv_check_edge_loop_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hEdgeCrv : Γ.Has "brep_stepv_check_edge_crv" brepStepvCheckEdgeCrvSpec) :
    ∀ xs m Q X, brepStepvCheckEdgeLoopSpec xs m Q X →
      Func.wp Γ brep_stepv_check_edge_loop.body xs m Q X := by
  dsimp [brep_stepv_check_edge_loop]
  rintro ⟨descPtr, elBv, fbOriBv, csBv, pmBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hEl, hCs, hWf, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hLenEq := bv64_ofNat_toNat_sv (sv_len_lt64 (Nat.le_refl raw.length) hMax)
  have hMsEq := bv64_ofNat_toNat_sv (sv_ms_lt64 (Nat.le_refl ms) hMsMax)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  dsimp only [Func.wp, brep_stepv_check_edge_loop_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_slot0 hm hEl
  sym =>
    fsteps_nogrp
    · ftactic =>
      apply wp_store_err_imm hm; intro hmE
      sym => fsteps_nogrp; ftactic =>
        exact hQ 0#64 _ ws _ (Or.inl rfl) (sameCore_refl hWsLen) (fun _ _ _ => rfl) (fun _ => rfl)
          (fun h => by cases h) (fun h => by cases h) hmE
    · ftactic =>
      have hElKind : slotKind ws elBv.toNat = stepKEl := by
        have h : ws.getD (8 * elBv.toNat) 0#32 = (12 : BitVec 32) := by assumption
        unfold slotKind; rw [h]; rfl
      have hElA2 : slotA2 ws elBv.toNat + 1 ≤ raw.length :=
        (hWf.2 elBv.toNat hEl (by rw [hElKind]; decide)).2.2.2.2.2.1
          (Or.inr (Or.inr (Or.inl hElKind)))
      apply wp_load_slot (f := 5) hm hEl (by decide); sym => fsteps_nogrp; ftactic =>
      have hA2Eq : (BitVec.setWidth 64 (ws.getD (8 * elBv.toNat + 5) 0#32)).toNat =
          slotA2 ws elBv.toNat := bv32_zext64_toNat _
      have hP0 := bv64_add1_c
        (x := BitVec.setWidth 64 (ws.getD (8 * elBv.toNat + 5) 0#32))
        (by rw [hA2Eq]; exact sv_len_lt64 hElA2 hMax)
      floop_inv
        (inv := fun (p, fVs, pVe, cnt, dn, ()) ml =>
          p.toNat ≤ raw.length ∧ cnt.toNat ≤ p.toNat ∧ (dn = 0 ∨ dn = 1) ∧
          ∃ ws1 oes, (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws1 ⋆ R) ml ∧
            oes.length = cnt.toNat ∧
            LoopStepPost ms elBv.toNat csBv.toNat pmBv fVs pVe ws ws1 oes)
        (μ := fun (p, _, _, _, dn, ()) =>
          (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
      · fjump
        refine ⟨by rw [hP0, hA2Eq]; exact hElA2, Nat.zero_le _, Or.inl rfl,
          ⟨ws, [], hm, rfl, sameCore_refl hWsLen, fun _ _ _ => rfl, fun _ => rfl,
            fun _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil,
              fun _ h => absurd h List.not_mem_nil, fun h => by simp at h,
              fun _ h => by simp at h⟩,
            fun _ _ h => absurd h List.not_mem_nil⟩⟩
      · rename_i hM hpLe hCntLe hDn ws1 oes hm1 hOeLen hPost1
        rcases hPost1 with ⟨hSc1, hCs1, hPm1, hP0Inv, hP1Inv⟩
        have hWf1 := sameCore_preserves_slotsWf hSc1 hWf
        have ⟨_, _, hWs1Len, _, _⟩ := stepv_state_props hm1
        obtain ⟨RBuf1, hBufR1⟩ := stepv_state_as_buf hm1
        have hFail1 : ∀ {ml : Mem 64} (errV : BitVec 64),
            (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws1 ⋆ R)
              (storeMem ml i64 (descPtr + 40#64) errV) →
            Q (0#64, ()) (storeMem ml i64 (descPtr + 40#64) errV) := fun errV hmE =>
          hQ 0#64 errV.toNat ws1 _ (Or.inl rfl) hSc1 hCs1 hPm1
            (fun h => by cases h) (fun h => by cases h) hmE
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hdn0 : dn = 0 := by assumption
            apply wp_load_desc_buf hm1; sym => fsteps_nogrp; ftactic =>
            apply wp_load_desc_len hm1; sym => fsteps_nogrp; ftactic =>
            apply wp_load_desc_ms hm1; sym => fsteps_nogrp; ftactic =>
            apply wp_call_stepv_parse_ref (posBv := p) hRef hLenEq (Or.inr hpLe) hMsLe hBufR1
            intro rf hrf
            sym =>
              fsteps_nogrp
              · ftactic =>
                apply wp_store_err_imm hm1; intro hmE
                sym => fsteps_nogrp; ftactic => exact hFail1 _ hmE
              · ftactic =>
                rcases hrf with h0 | ⟨hGtR, hLeR, _, hOeLt⟩
                · exact absurd h0 (by assumption)
                · rw [hMsEq] at hOeLt
                  let oeBv := rf &&& 0xFFFFFFFF#64
                  apply wp_load_slot0 hm1 hOeLt
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      apply wp_store_err_imm hm1; intro hmE
                      sym => fsteps_nogrp; ftactic => exact hFail1 _ hmE
                    · ftactic =>
                      have hOeK : slotKind ws1 oeBv.toNat = stepKOe := by
                        have h : ws1.getD (8 * oeBv.toNat) 0#32 = (14 : BitVec 32) :=
                          by assumption
                        unfold slotKind; rw [h]; rfl
                      have hEcLt : slotA0 ws1 oeBv.toNat < ms :=
                        (hWf1.2 oeBv.toNat hOeLt (by rw [hOeK]; decide)).2.2.1
                          (by simp [hOeK])
                      apply wp_load_slot (f := 3) hm1 hOeLt (by decide)
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_load_slot (f := 4) hm1 hOeLt (by decide)
                      sym => fsteps_nogrp; ftactic =>
                      have hEcEq : (BitVec.setWidth 64
                          (ws1.getD (8 * oeBv.toNat + 3) 0#32)).toNat =
                          slotA0 ws1 oeBv.toNat := bv32_zext64_toNat_sv _
                      have hOriEq : (BitVec.setWidth 64
                          (ws1.getD (8 * oeBv.toNat + 4) 0#32)).toNat =
                          slotA1 ws1 oeBv.toNat := bv32_zext64_toNat_sv _
                      apply wp_load_slot0 hm1 (by rw [hEcEq]; exact hEcLt)
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          apply wp_store_err_imm hm1; intro hmE
                          sym => fsteps_nogrp; ftactic => exact hFail1 _ hmE
                        · ftactic =>
                          have hEcK : slotKind ws1 (slotA0 ws1 oeBv.toNat) = stepKEc :=
                            slotKind_of_mod64 (k := stepKEc) (by assumption) (by decide)
                          apply wp_join_group (ts := [i64, i64])
                            (P := fun (fVs', pVe', ()) ml2 =>
                              ∃ ws2, (StepVStateAt descPtr bufPtr slotsPtr raw ms flags
                                errCode ws2 ⋆ R) ml2 ∧
                                LoopStepPost ms elBv.toNat csBv.toNat pmBv fVs' pVe'
                                  ws ws2 (oes ++ [oeBv.toNat]))
                          · rintro _ ⟨fVs', pVe', ⟨⟩⟩ ml2 ⟨ws2, hm2, hPost2⟩
                            try dsimp only [Blocks.get]
                            try dsimp only
                            apply wp_el_comma_rparen_step (hSkipWs := hSkipWs)
                              hMax hLenEq hGtR hLeR hCntLe hDn hdn0 hm2
                              (fun errV hmE => hQ 0#64 errV.toNat ws2 _ (Or.inl rfl)
                                hPost2.1 hPost2.2.1 hPost2.2.2.1 (fun h => by cases h)
                                (fun h => by cases h) hmE)
                            intro p' dn' hDec hp'L hc'L hdn'
                            have hcnt1 := bv64_add1_c (x := cnt)
                              (sv_len_succ_lt64 (Nat.le_trans hCntLe hpLe) hMax)
                            exact hM (p', fVs', pVe', cnt + 1, dn', ()) ml2 hDec
                              ⟨hp'L, hc'L, hdn',
                               ⟨ws2, oes ++ [oeBv.toNat], hm2,
                                by simp [hOeLen]; exact hcnt1.symm, hPost2⟩⟩
                          · intro Jpm hJpm
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hpm0 : pmBv = 0#64 := by assumption
                                rcases hP0Inv hpm0 with
                                  ⟨hNd, hAuxO, hAllO, hEndsO, hChainO⟩
                                apply wp_load_slot (f := 7) hm1 hOeLt (by decide)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    apply wp_store_err_imm hm1; intro hmE
                                    sym => fsteps_nogrp; ftactic => exact hFail1 _ hmE
                                  · ftactic =>
                                    have hOeNotMem : oeBv.toNat ∉ oes := by
                                      intro hmem
                                      have h1 := hAuxO oeBv.toNat hmem
                                      have hne : BitVec.setWidth 64
                                          (ws1.getD (8 * oeBv.toNat + 7) 0#32) ≠
                                          elBv := by assumption
                                      apply hne; apply BitVec.eq_of_toNat_eq
                                      rw [bv32_zext64_toNat_sv]; exact h1
                                    apply wp_store_slot (f := 7) hm1 hOeLt (by decide)
                                    intro hmA
                                    let wsA := ws1.set (8 * oeBv.toNat + 7)
                                      (elBv.truncate 32)
                                    have hSc1A : StepVSlotsSameCore ms ws1 wsA :=
                                      sameCore_of_set_aux hWs1Len (Or.inr rfl)
                                    have hScA := sameCore_trans hSc1 hSc1A
                                    have hCsA : ∀ c, c < ms → slotKind ws c = stepKCs →
                                        slotAux1 wsA c = slotAux1 ws c :=
                                      cs_aux1_pres_trans hSc1 hCs1
                                        (cs_aux1_pres_set_non_cs (Or.inr rfl)
                                          (by rw [hOeK]; decide))
                                    have hWfA := sameCore_preserves_slotsWf hSc1A hWf1
                                    have hWsALen : wsA.length = 8 * ms := hSc1A.2.1
                                    have hFailA : ∀ {ml : Mem 64} (errV : BitVec 64),
                                        (StepVStateAt descPtr bufPtr slotsPtr raw ms
                                          flags errV.toNat wsA ⋆ R)
                                          (storeMem ml i64 (descPtr + 40#64) errV) →
                                        Q (0#64, ())
                                          (storeMem ml i64 (descPtr + 40#64) errV) :=
                                      fun errV hmE =>
                                        hQ 0#64 errV.toNat wsA _ (Or.inl rfl) hScA hCsA
                                          (fun h => absurd hpm0 h)
                                          (fun h => by cases h)
                                          (fun h => by cases h) hmE
                                    have hAuxA : ∀ x ∈ oes ++ [oeBv.toNat],
                                        slotAux1 wsA x = elBv.toNat :=
                                      el_aux_push_oe hWs1Len hMsMax hEl hOeLt
                                        hOeNotMem hAuxO
                                    have hEcK' : slotKind wsA (slotA0 ws1 oeBv.toNat) =
                                        stepKEc := (hSc1A.2.2 _ hEcLt).1.symm.trans hEcK
                                    try dsimp only
                                    apply wp_el_check_oe_geom (hEdgeCrv := hEdgeCrv)
                                      hOeLt hOeK hSc1A hEcLt hEcEq hEcK' hWfA hmA hFailA
                                    intro vsBv veBv hVsEq hVeEq hOeNew
                                    clear hWfA hBufR1 hFail1 hP1Inv
                                    apply wp_join_group (ts := [i64, i64])
                                      (P := fun (evs, eve, ()) mle =>
                                        (StepVStateAt descPtr bufPtr slotsPtr raw ms
                                          flags errCode wsA ⋆ R) mle ∧
                                        (evs.toNat, eve.toNat) =
                                          slotOeEffEndpoints wsA oeBv.toNat)
                                    · rintro _ ⟨evs, eve, ⟨⟩⟩ mle ⟨hmAe, hEff⟩
                                      try dsimp only [Blocks.get]
                                      apply wp_join_group (ts := [i64])
                                        (P := fun (fVs', ()) mlf =>
                                          (StepVStateAt descPtr bufPtr slotsPtr raw ms
                                            flags errCode wsA ⋆ R) mlf ∧
                                          (∀ h0 : (oes ++ [oeBv.toNat]).length > 0,
                                            (slotOeEffEndpoints wsA
                                              ((oes ++ [oeBv.toNat])[0]'h0)).1 = fVs'.toNat) ∧
                                          (∀ i (hi : i + 1 < (oes ++ [oeBv.toNat]).length),
                                            (slotOeEffEndpoints wsA
                                              ((oes ++
                                                [oeBv.toNat])[i]'(Nat.lt_trans (Nat.lt_succ_self i)
                                                hi))).2 =
                                            (slotOeEffEndpoints wsA
                                              ((oes ++ [oeBv.toNat])[i + 1]'hi)).1))
                                      · rintro _ ⟨fVs', ⟨⟩⟩ mlf ⟨hmAf, hF0', hCh'⟩
                                        try dsimp only [Blocks.get]
                                        apply wp_join_group (ts := [])
                                          (P := fun () mlc =>
                                            ∃ wsC,
                                              (StepVStateAt descPtr bufPtr slotsPtr raw ms flags
                                              errCode wsC ⋆ R) mlc ∧
                                              StepVSlotsSameCore ms wsA wsC ∧
                                              (∀ c, c < ms → slotKind ws c = stepKCs →
                                                slotAux1 wsC c = slotAux1 ws c) ∧
                                              ∀ x ∈ oes ++ [oeBv.toNat],
                                                slotAux1 wsC x = elBv.toNat)
                                        · intro _ _ mlc ⟨wsC, hmC, hScAC, hCsC, hAuxC⟩
                                          try dsimp only [Blocks.get]
                                          have hScC := sameCore_trans hScA hScAC
                                          apply wp_load_slot_u64 (f := 6) hmC
                                            (by rw [hEcEq]; exact hEcLt) (by decide)
                                          intro Jfwd ⟨hJfwd, _⟩
                                          have hStepPost : ∀ (v : BitVec 32)
                                              {mD : Mem 64},
                                              (StepVStateAt descPtr bufPtr slotsPtr
                                                raw ms flags errCode
                                                (wsC.set (8 * (BitVec.setWidth 64
                                                  (ws1.getD (8 * oeBv.toNat + 3)
                                                    0#32)).toNat + 6) v) ⋆ R) mD →
                                              Jfwd.1 PUnit.unit mD :=
                                            fun v mD hmD => by
                                              have hP := el_ec_inc_aux_pres
                                                (ec := (BitVec.setWidth 64
                                                  (ws1.getD (8 * oeBv.toNat + 3)
                                                    0#32)).toNat) (v := v)
                                                hOeLt hOeK (by rw [hEcEq]; exact hEcLt)
                                                (by rw [hEcEq]; exact hEcK') hSc1A
                                                hScAC hAllO hAuxC
                                              exact hJfwd PUnit.unit mD
                                                (hJpm (fVs', eve, ()) mD
                                                  ⟨_, hmD, loopStepPost_push_p0 hpm0
                                                    hNd hOeNotMem hSc1 hSc1A hP.1
                                                    (fun c hc hKc =>
                                                      (slot_set6_aux1_eq wsC _ v c).trans
                                                        (hCsC c hc hKc))
                                                    hAllO hOeNew hP.2
                                                    (by rw [← hEff]) hF0' hCh'⟩)
                                          sym =>
                                            fsteps_nogrp
                                            all_goals (ftactic =>
                                              first
                                              | (apply wp_store_err_imm hmC; intro hmE
                                                 exact hQ 0#64 _ wsC _ (Or.inl rfl)
                                                   hScC hCsC (fun h => absurd hpm0 h)
                                                   (fun h => by cases h)
                                                   (fun h => by cases h) hmE)
                                              | (apply wp_store_slot (f := 6) hmC
                                                   (by rw [hEcEq]; exact hEcLt)
                                                   (by decide)
                                                 intro hmD; exact hStepPost _ hmD))
                                        · intro Jec1 hJec1
                                          clear hAllO hEndsO hChainO hOeNew hEff
                                            hF0' hCh'
                                          apply wp_load_slot_u64 (f := 7) hmAf
                                            (by rw [hEcEq]; exact hEcLt) (by decide)
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              apply wp_store_slot (f := 7) hmAf
                                                (by rw [hEcEq]; exact hEcLt)
                                                (by decide)
                                              intro hmB1; sym => fsteps_nogrp; ftactic =>
                                              apply wp_store_slot_imm (f := 6) hmB1
                                                (by rw [hEcEq]; exact hEcLt)
                                                (by decide)
                                              intro hmB2
                                              have hP := el_ec_reset_aux_pres
                                                (ec := (BitVec.setWidth 64
                                                  (ws1.getD (8 * oeBv.toNat + 3)
                                                    0#32)).toNat) (csBv := csBv)
                                                hWsALen hOeLt hOeK
                                                (by rw [hEcEq]; exact hEcLt)
                                                (by rw [hEcEq]; exact hEcK') hSc1A
                                                (hP0Inv hpm0).2.2.1 hAuxA
                                              have hCsB2 : ∀ c, c < ms → slotKind ws c = stepKCs →
                                                  slotAux1 ((wsA.set (8 * (BitVec.setWidth 64
                                                    (ws1.getD (8 * oeBv.toNat + 3) 0#32)).toNat + 7)
                                                    (BitVec.setWidth 32 csBv)).set (8 *
                                                    (BitVec.setWidth 64 (ws1.getD (8 * oeBv.toNat
                                                    + 3) 0#32)).toNat + 6) 0#32) c =
                                                  slotAux1 ws c :=
                                                fun c hc hKc =>
                                                  (slot_set6_aux1_eq _ _ 0#32 c).trans
                                                    (cs_aux1_pres_trans hScA hCsA
                                                      (cs_aux1_pres_set_non_cs (Or.inr rfl)
                                                        (by rw [hEcEq, hEcK']; decide)) c hc hKc)
                                              exact hJec1 () _
                                                ⟨_, hmB2, hP.1, hCsB2, hP.2⟩
                                            · ftactic =>
                                              exact ⟨wsA, hmAf,
                                                sameCore_refl hWsALen, hCsA, hAuxA⟩
                                      · intro Jfvs hJfvs
                                        apply wp_cmp_eq_jnz
                                        · intro h0
                                          dsimp only [Arg.val] at h0
                                          have hNil : oes = [] :=
                                            List.eq_nil_of_length_eq_zero
                                              (by rw [hOeLen, h0]; rfl)
                                          subst hNil
                                          exact hJfvs (evs, ()) _ ⟨hmAe,
                                            fun _ => by simp [← hEff],
                                            fun _ hi => by simp at hi⟩
                                        · intro hne
                                          dsimp only [Arg.val] at hne
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              apply wp_store_err_imm hmAe; intro hmE
                                              exact hFailA _ hmE
                                            · ftactic =>
                                              have hPos : oes.length > 0 := by
                                                rw [hOeLen]
                                                exact Nat.pos_of_ne_zero fun h0 =>
                                                  hne (BitVec.eq_of_toNat_eq h0)
                                              have hPvEq : pVe.toNat = evs.toNat := by
                                                have h : pVe = evs := by assumption
                                                rw [h]
                                              have hC := el_chain_push_nonempty
                                                hPos hPvEq hSc1A hAllO hEndsO
                                                hChainO hEff
                                              exact ⟨hmAe, hC.1, hC.2⟩
                                    · intro _ _
                                      have hA0OeA : slotA0 wsA oeBv.toNat = slotA0 ws1 oeBv.toNat :=
                                        (hSc1A.2.2 _ hOeLt).2.2.2.1.symm
                                      have hA1OeA : slotA1 wsA oeBv.toNat = slotA1 ws1 oeBv.toNat :=
                                        (hSc1A.2.2 _ hOeLt).2.2.2.2.1.symm
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hOriNz : slotA1 wsA oeBv.toNat ≠ 0 := by
                                            rw [hA1OeA, ← hOriEq]
                                            have hne : BitVec.setWidth 64
                                                (ws1.getD (8 * oeBv.toNat + 4) 0#32) ≠ 0 :=
                                              by assumption
                                            intro h0; apply hne; apply BitVec.eq_of_toNat_eq;
                                            exact h0
                                          refine ⟨hmA, ?_⟩
                                          unfold slotOeEffEndpoints; dsimp only
                                          rw [ite_eq_left hOriNz, hA0OeA, hVsEq, hVeEq]
                                        · ftactic =>
                                          have hOri0 : slotA1 wsA oeBv.toNat = 0 := by
                                            rw [hA1OeA, ← hOriEq]
                                            have h0 : BitVec.setWidth 64
                                                (ws1.getD (8 * oeBv.toNat + 4) 0#32) = 0 :=
                                              by assumption
                                            rw [h0]; rfl
                                          refine ⟨hmA, ?_⟩
                                          unfold slotOeEffEndpoints; dsimp only
                                          rw [ite_eq_right (fun h => h hOri0), hA0OeA, hVsEq, hVeEq]
                              · ftactic =>
                                have hpmNz : pmBv ≠ 0#64 := by assumption
                                apply wp_join_group (ts := [])
                                  (P := fun () mle =>
                                    (StepVStateAt descPtr bufPtr slotsPtr raw ms flags
                                      errCode ws1 ⋆ R) mle)
                                · intro _ _ mle hmle; try dsimp only [Blocks.get]
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_store_err_imm hmle; intro hmE
                                  sym => fsteps_nogrp; ftactic => exact hFail1 _ hmE
                                · intro _ _
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_load_slot (f := 7) hm1
                                    (by rw [hEcEq]; exact hEcLt) (by decide)
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hm1
                                    · ftactic =>
                                      apply wp_load_slot (f := 6) hm1
                                        (by rw [hEcEq]; exact hEcLt) (by decide)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact hm1
                                        · ftactic =>
                                          have hAux1Eq : slotAux1 ws1
                                              (slotA0 ws1 oeBv.toNat) = csBv.toNat := by
                                            have h : BitVec.setWidth 64
                                                (ws1.getD (8 * ((ws1.getD (8 * oeBv.toNat + 3)
                                                  0#32).toNat % 2 ^ 64) + 7) 0#32) = csBv :=
                                              by assumption
                                            have hn := congrArg BitVec.toNat h
                                            rw [bv32_zext64_toNat, bv32_mod64] at hn
                                            exact hn
                                          have hAux0Eq : slotAux0 ws1
                                              (slotA0 ws1 oeBv.toNat) = 0x00010001 := by
                                            have h : ws1.getD (8 * ((ws1.getD (8 * oeBv.toNat + 3)
                                              0#32).toNat % 2 ^ 64) + 6) 0#32 =
                                                (0x00010001 : BitVec 32) := by assumption
                                            rw [bv32_mod64] at h
                                            unfold slotAux0 slotA0; rw [h]; rfl
                                          exact ⟨ws1, hm1, hSc1, hCs1, hPm1,
                                            fun h => absurd h hpmNz,
                                            fun _ => el_pass1_push_oe hOeLt hOeK
                                              hEcLt hEcK hAux1Eq hAux0Eq
                                              (hP1Inv hpmNz)⟩
          · ftactic =>
            apply wp_store_err_imm hm1; intro hmE; exact hFail1 _ hmE
          · ftactic =>
            apply wp_store_err_imm hm1; intro hmE; exact hFail1 _ hmE
          · ftactic =>
            have hCntPos : oes.length ≥ 1 := by
              have hne : cnt ≠ 0 := by assumption
              rw [hOeLen]
              exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
            refine hQ 1#64 errCode ws1 _ (Or.inr rfl) hSc1 hCs1 hPm1 ?_ ?_ hm1
            · intro _ hpm0
              rcases hP0Inv hpm0 with ⟨hNd, _, hAllO, hEndsO, hChainO⟩
              have hWrap : pVe.toNat = fVs.toNat := by
                have h : pVe = fVs := by assumption
                rw [h]
              exact el_loop_close_p0 hEl hElKind hSc1 hCntPos hWrap hNd hAllO hEndsO hChainO
            · intro _ hpmNz
              exact ⟨hEl, (hSc1.2.2 elBv.toNat hEl).1.symm.trans hElKind, oes,
                hCntPos, hP1Inv hpmNz⟩
          · ftactic =>
            have hCntPos : oes.length ≥ 1 := by
              have hne : cnt ≠ 0 := by assumption
              rw [hOeLen]
              exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
            have hpmNz : pmBv ≠ 0#64 := by assumption
            exact hQ 1#64 errCode ws1 _ (Or.inr rfl) hSc1 hCs1 hPm1
              (fun _ h0 => absurd h0 hpmNz)
              (fun _ _ => ⟨hEl, (hSc1.2.2 elBv.toNat hEl).1.symm.trans hElKind, oes,
                hCntPos, hP1Inv hpmNz⟩) hm1

/-! ## 4. Function `27` (`brep_stepv_check_face_wp`) -/

private def FaceFbP0 (ms : Nat) (ws : List (BitVec 32)) (fb : Nat) : Prop :=
  fb < ms ∧ (slotKind ws fb = stepKFob ∨ slotKind ws fb = stepKFb) ∧
  let lp := slotA0 ws fb
  lp < ms ∧
  (StepVEdgeLoopOk ms ws lp ∨
    (slotKind ws lp = stepKVl ∧
     let vp := slotA0 ws lp
     vp < ms ∧ slotKind ws vp = stepKVp ∧
     let cp := slotA0 ws vp
     cp < ms ∧ slotKind ws cp = stepKCp ∧ slotA0 ws cp = 3))

private def FaceFbP1 (ms csId : Nat) (ws : List (BitVec 32)) (fb : Nat) : Prop :=
  fb < ms ∧ (slotKind ws fb = stepKFob ∨ slotKind ws fb = stepKFb) ∧
  let lp := slotA0 ws fb
  lp < ms ∧ (StepVEdgeLoopPaired ms ws lp csId ∨ slotKind ws lp = stepKVl)

private theorem sameCore_preserves_faceFbP0 {ms fb : Nat} {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : FaceFbP0 ms w1 fb) : FaceFbP0 ms w2 fb := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases hs.2.2 fb h1 with ⟨c1, _, _, ca0, _, _⟩
  refine ⟨h1, c1 ▸ h2, ca0 ▸ h3, ?_⟩
  rw [← ca0]
  rcases h4 with hEl | ⟨hVl, hVp, hkVp, hCp, hkCp, h3c⟩
  · exact Or.inl (sameCore_preserves_edgeLoopOk hs hEl)
  · rcases hs.2.2 _ h3 with ⟨c2, _, _, ca1, _, _⟩
    rcases hs.2.2 _ hVp with ⟨c3, _, _, ca2, _, _⟩
    rcases hs.2.2 _ hCp with ⟨c4, _, _, ca3, _, _⟩
    exact Or.inr ⟨c2 ▸ hVl, ca1 ▸ hVp, by rw [← ca1, ← c3]; exact hkVp,
      by rw [← ca1, ← ca2]; exact hCp, by rw [← ca1, ← ca2, ← c4]; exact hkCp,
      by rw [← ca1, ← ca2, ← ca3]; exact h3c⟩

/-- 27. `brep_stepv_check_face_wp`: proves `StepVFaceOk` (`pm = 0`) & `StepVFacePaired` (`pm ≠ 0`).
  -/
public theorem brep_stepv_check_face_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hRef : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hLoop : Γ.Has "brep_stepv_check_edge_loop" brepStepvCheckEdgeLoopSpec) :
    ∀ xs m Q X, brepStepvCheckFaceSpec xs m Q X →
      Func.wp Γ brep_stepv_check_face.body xs m Q X := by
  dsimp [brep_stepv_check_face]
  rintro ⟨descPtr, afBv, csBv, pmBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hAf, hCs, hWf, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hLenEq := bv64_ofNat_toNat_sv (sv_len_lt64 (Nat.le_refl raw.length) hMax)
  have hMsEq := bv64_ofNat_toNat_sv (sv_ms_lt64 (Nat.le_refl ms) hMsMax)
  have hMsLe : (BitVec.ofNat 64 ms).toNat ≤ stepVMaxSlots := by rw [hMsEq]; exact hMsMax
  dsimp only [Func.wp, brep_stepv_check_face_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_slot0 hm hAf
  sym =>
    fsteps_nogrp
    · ftactic =>
      apply wp_store_err_imm hm; intro hmE
      sym => fsteps_nogrp; ftactic =>
        exact hQ 0#64 _ ws _ (Or.inl rfl) (sameCore_refl hWsLen) (fun _ _ _ => rfl) (fun _ => rfl)
          (fun h => by cases h) (fun h => by cases h) hmE
    · ftactic =>
      have hAfK : slotKind ws afBv.toNat = stepKAf := by
        have h : ws.getD (8 * afBv.toNat) 0#32 = (9 : BitVec 32) := by assumption
        unfold slotKind; rw [h]; rfl
      have hAfCore := hWf.2 afBv.toNat hAf (by rw [hAfK]; decide)
      have hSfLt : slotA0 ws afBv.toNat < ms := hAfCore.2.2.1 (by simp [hAfK])
      have hAfA2 : slotA2 ws afBv.toNat + 1 ≤ raw.length :=
        hAfCore.2.2.2.2.2.1 (by right; right; right; left; exact hAfK)
      clear hAfCore
      have hFail0 : ∀ {ml : Mem 64} (errV : BitVec 64),
          (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws ⋆ R)
            (storeMem ml i64 (descPtr + 40#64) errV) →
          Q (0#64, ()) (storeMem ml i64 (descPtr + 40#64) errV) := fun errV hmE =>
        hQ 0#64 errV.toNat ws _ (Or.inl rfl) (sameCore_refl hWsLen) (fun _ _ _ => rfl)
          (fun _ => rfl) (fun h => by cases h) (fun h => by cases h) hmE
      apply wp_load_slot (f := 3) hm hAf (by decide); sym => fsteps_nogrp; ftactic =>
      have hSfEq : (BitVec.setWidth 64 (ws.getD (8 * afBv.toNat + 3) 0#32)).toNat =
          slotA0 ws afBv.toNat := bv32_zext64_toNat_sv _
      apply wp_load_slot0 hm (by rw [hSfEq]; exact hSfLt); sym => fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [])
        (P := fun () ml => ml = m ∧ isStepVSurfKind (slotKind ws (slotA0 ws afBv.toNat)) = true)
      · intro _ _ ml ⟨hml, hSfOk⟩; rw [hml]; try dsimp only [Blocks.get]
        apply wp_join_group (ts := []) (P := fun () mla => mla = m)
        · intro _ _ mla hmla; rw [hmla]; try dsimp only [Blocks.get]
          apply wp_load_slot (f := 5) hm hAf (by decide); sym => fsteps_nogrp; ftactic =>
          have hA2Eq : (BitVec.setWidth 64 (ws.getD (8 * afBv.toNat + 5) 0#32)).toNat =
              slotA2 ws afBv.toNat := bv32_zext64_toNat_sv _
          have hP0 := bv64_add1_c
            (x := BitVec.setWidth 64 (ws.getD (8 * afBv.toNat + 5) 0#32))
            (by rw [hA2Eq]; exact sv_len_lt64 hAfA2 hMax)
          floop_inv
            (inv := fun (p, cnt, ocnt, dn, ()) ml =>
              p.toNat ≤ raw.length ∧ cnt.toNat ≤ p.toNat ∧ ocnt.toNat ≤ cnt.toNat ∧
              (dn = 0 ∨ dn = 1) ∧
              ∃ (err1 : Nat) (ws1 : List (BitVec 32)) (fbs : List Nat),
                (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) ml ∧
                StepVSlotsSameCore ms ws ws1 ∧
                (∀ c, c < ms → slotKind ws c = stepKCs → slotAux1 ws1 c = slotAux1 ws c) ∧
                (pmBv ≠ 0#64 → ws1 = ws) ∧
                fbs.length = cnt.toNat ∧
                (fbs.filter fun fb => slotKind ws1 fb == stepKFob).length = ocnt.toNat ∧
                (pmBv = 0#64 → ∀ fb ∈ fbs, FaceFbP0 ms ws1 fb) ∧
                (pmBv ≠ 0#64 → ∀ fb ∈ fbs, FaceFbP1 ms csBv.toNat ws1 fb))
            (μ := fun (p, _, _, dn, ()) =>
              (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
          · fjump
            exact ⟨by rw [hP0, hA2Eq]; exact hAfA2, Nat.zero_le _, Nat.le_refl _, Or.inl rfl,
              ⟨errCode, ws, [], hm, sameCore_refl hWsLen, fun _ _ _ => rfl, fun _ => rfl, rfl, rfl,
                fun _ _ h => absurd h List.not_mem_nil, fun _ _ h => absurd h List.not_mem_nil⟩⟩
          · rename_i hM hpLe hCntLe hOcLe hDn err1 ws1 fbs hm1 hSc1 hCs1 hPm1 hFbLen hOcEq
              hP0F hP1F
            have hWf1 := sameCore_preserves_slotsWf hSc1 hWf
            obtain ⟨RBuf1, hBufR1⟩ := stepv_state_as_buf hm1
            have hFail1 : ∀ {ml : Mem 64} (errV : BitVec 64),
                (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws1 ⋆ R)
                  (storeMem ml i64 (descPtr + 40#64) errV) →
                Q (0#64, ()) (storeMem ml i64 (descPtr + 40#64) errV) := fun errV hmE =>
              hQ 0#64 errV.toNat ws1 _ (Or.inl rfl) hSc1 hCs1 hPm1
                (fun h => by cases h) (fun h => by cases h) hmE
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hdn0 : dn = 0 := by assumption
                apply wp_load_desc_buf hm1; sym => fsteps_nogrp; ftactic =>
                apply wp_load_desc_len hm1; sym => fsteps_nogrp; ftactic =>
                apply wp_load_desc_ms hm1; sym => fsteps_nogrp; ftactic =>
                apply wp_call_stepv_parse_ref (posBv := p) hRef hLenEq (Or.inr hpLe) hMsLe hBufR1
                intro rf hrf
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    apply wp_store_err_imm hm1; intro hmE
                    sym => fsteps_nogrp; ftactic => exact hFail1 _ hmE
                  · ftactic =>
                    rcases hrf with h0 | ⟨hGtR, hLeR, _, hFbLt⟩
                    · exact absurd h0 (by assumption)
                    · rw [hMsEq] at hFbLt
                      let fbBv := rf &&& 0xFFFFFFFF#64
                      apply wp_load_slot0 hm1 hFbLt; sym => fsteps_nogrp; ftactic =>
                      have hFkEq : (BitVec.setWidth 64
                          (ws1.getD (8 * fbBv.toNat) 0#32)).toNat =
                          slotKind ws1 fbBv.toNat := bv32_zext64_toNat _
                      apply wp_join_group (ts := [])
                        (P := fun () ml1 =>
                          (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) ml1 ∧
                          (slotKind ws1 fbBv.toNat = stepKFob ∨ slotKind ws1 fbBv.toNat = stepKFb))
                      · intro _ _ ml1 ⟨hm1b, hFbKind⟩; try dsimp only [Blocks.get]
                        apply wp_join_group (ts := [i64])
                          (P := fun (oc', ()) mlo =>
                            (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err1 ws1 ⋆ R) mlo ∧
                            oc'.toNat =
                              ((fbs ++ [fbBv.toNat]).filter fun fb =>
                                slotKind ws1 fb == stepKFob).length)
                        · rintro _ ⟨oc', ⟨⟩⟩ mlo ⟨hm1o, hOc'⟩; try dsimp only [Blocks.get]
                          have hLpLt : slotA0 ws1 fbBv.toNat < ms :=
                            (hWf1.2 fbBv.toNat hFbLt
                              (by rcases hFbKind with h | h <;> (rw [h]; decide))).2.2.1
                              (by rcases hFbKind with h | h <;> simp [h])
                          apply wp_load_slot (f := 3) hm1o hFbLt (by decide)
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_load_slot (f := 4) hm1o hFbLt (by decide)
                          sym => fsteps_nogrp; ftactic =>
                          have hLpEq : (BitVec.setWidth 64
                              (ws1.getD (8 * fbBv.toNat + 3) 0#32)).toNat =
                              slotA0 ws1 fbBv.toNat := bv32_zext64_toNat _
                          apply wp_load_slot0 hm1o (by rw [hLpEq]; exact hLpLt)
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_join_group (ts := [])
                            (P := fun () ml2 =>
                              ∃ err2 ws2,
                                (StepVStateAt descPtr bufPtr slotsPtr raw ms flags
                                  err2 ws2 ⋆ R) ml2 ∧
                                StepVSlotsSameCore ms ws ws2 ∧
                                (∀ c, c < ms → slotKind ws c = stepKCs →
                                  slotAux1 ws2 c = slotAux1 ws c) ∧
                                (pmBv ≠ 0#64 → ws2 = ws) ∧
                                (fbs ++ [fbBv.toNat]).filter
                                  (fun fb => slotKind ws2 fb == stepKFob) =
                                (fbs ++ [fbBv.toNat]).filter
                                  (fun fb => slotKind ws1 fb == stepKFob) ∧
                                (pmBv = 0#64 → ∀ fb ∈ fbs ++ [fbBv.toNat],
                                  FaceFbP0 ms ws2 fb) ∧
                                (pmBv ≠ 0#64 → ∀ fb ∈ fbs ++ [fbBv.toNat],
                                  FaceFbP1 ms csBv.toNat ws2 fb))
                          · intro _ _ ml2 ⟨err2, ws2, hm2, hSc2, hCs2, hPm2, hFilt, hP0', hP1'⟩
                            try dsimp only [Blocks.get]
                            have hcnt1 := bv64_add1_c (x := cnt)
                              (sv_len_succ_lt64 (Nat.le_trans hCntLe hpLe) hMax)
                            have hOcLe' : oc'.toNat ≤ (cnt + 1).toNat := by
                              rw [hOc', hcnt1]
                              have := List.length_filter_le
                                (fun fb => slotKind ws1 fb == stepKFob) (fbs ++ [fbBv.toNat])
                              rw [List.length_append, List.length_singleton, hFbLen] at this
                              exact this
                            apply wp_el_comma_rparen_step (hSkipWs := hSkipWs)
                              hMax hLenEq hGtR hLeR hCntLe hDn hdn0 hm2
                              (fun errV hmE => hQ 0#64 errV.toNat ws2 _ (Or.inl rfl) hSc2 hCs2 hPm2
                                (fun h => by cases h) (fun h => by cases h) hmE)
                            intro p' dn' hDec hp'L hc'L hdn'
                            exact hM (p', cnt + 1, oc', dn', ()) ml2 hDec
                              ⟨hp'L, hc'L, hOcLe', hdn',
                               ⟨err2, ws2, fbs ++ [fbBv.toNat], hm2, hSc2, hCs2, hPm2,
                                by simp [hFbLen]; exact hcnt1.symm, by rw [hFilt, hOc'],
                                hP0', hP1'⟩⟩
                          · intro Jlp hJlp
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                apply wp_call_stepv_check_edge_loop hLoop
                                  (by rw [hLpEq]; exact hLpLt) hCs hWf1 hm1o
                                intro rlp err2 ws2 m2 hrlp hSc12 hCs12 hPm12 hL0 hL1 hm2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    exact hQ 0#64 err2 ws2 m2 (Or.inl rfl)
                                      (sameCore_trans hSc1 hSc12)
                                      (cs_aux1_pres_trans hSc1 hCs1 hCs12)
                                      (fun h => (hPm12 h).trans (hPm1 h))
                                      (fun h => by cases h) (fun h => by cases h) hm2
                                  · ftactic =>
                                    have hr1 : rlp = 1#64 :=
                                      hrlp.resolve_left (by assumption)
                                    have hSc2 := sameCore_trans hSc1 hSc12
                                    have hCs2 := cs_aux1_pres_trans hSc1 hCs1 hCs12
                                    have hPm2 : pmBv ≠ 0#64 → ws2 = ws :=
                                      fun h => (hPm12 h).trans (hPm1 h)
                                    have hFilt : (fbs ++ [fbBv.toNat]).filter
                                        (fun fb => slotKind ws2 fb == stepKFob) =
                                        (fbs ++ [fbBv.toNat]).filter
                                        (fun fb => slotKind ws1 fb == stepKFob) := by
                                      apply List.filter_congr; intro fb hfb
                                      simp only [List.mem_append, List.mem_singleton] at hfb
                                      have hlt : fb < ms := by
                                        rcases hfb with hm | rfl
                                        · by_cases hp0 : pmBv = 0#64
                                          · exact (hP0F hp0 fb hm).1
                                          · exact (hP1F hp0 fb hm).1
                                        · exact hFbLt
                                      rw [(hSc12.2.2 fb hlt).1]
                                    refine ⟨err2, ws2, hm2, hSc2, hCs2, hPm2, hFilt,
                                      fun h0 fb hfb => ?_, fun hnz fb hfb => ?_⟩
                                    · simp only [List.mem_append, List.mem_singleton] at hfb
                                      rcases hfb with hm | rfl
                                      · exact sameCore_preserves_faceFbP0 hSc12
                                          (hP0F h0 fb hm)
                                      · rcases hSc12.2.2 fbBv.toNat hFbLt with
                                          ⟨c1, _, _, ca0, _, _⟩
                                        exact ⟨hFbLt, c1 ▸ hFbKind, ca0 ▸ hLpLt,
                                          Or.inl (by rw [← ca0, ← hLpEq]; exact hL0 hr1 h0)⟩
                                    · have hEqW : ws2 = ws1 := hPm12 hnz; subst hEqW
                                      simp only [List.mem_append, List.mem_singleton] at hfb
                                      rcases hfb with hm | rfl
                                      · exact hP1F hnz fb hm
                                      · exact ⟨hFbLt, hFbKind, hLpLt,
                                          Or.inl (by rw [← hLpEq]; exact hL1 hr1 hnz)⟩
                              · ftactic =>
                                have hVlK : slotKind ws1 (slotA0 ws1 fbBv.toNat) = stepKVl := by
                                  have h : BitVec.setWidth 64
                                      (ws1.getD (8 * ((ws1.getD (8 * (rf &&&
                                        4294967295#64).toNat + 3) 0#32).toNat % 2 ^ 64)) 0#32) =
                                      (13 : BitVec 64) := by assumption
                                  have hn := congrArg BitVec.toNat h
                                  rw [bv32_zext64_toNat, bv32_mod64] at hn
                                  exact hn
                                have hVpLt : slotA0 ws1 (slotA0 ws1 fbBv.toNat) < ms :=
                                  (hWf1.2 _ hLpLt (by rw [hVlK]; decide)).2.2.1
                                    (Or.inr (Or.inl hVlK))
                                apply wp_load_slot (f := 3) hm1o
                                  (by rw [hLpEq]; exact hLpLt) (by decide)
                                sym => fsteps_nogrp; ftactic =>
                                have hVpEq : (BitVec.setWidth 64 (ws1.getD (8 * (BitVec.setWidth 64
                                    (ws1.getD (8 * fbBv.toNat + 3) 0#32)).toNat + 3)
                                    0#32)).toNat = slotA0 ws1 (slotA0 ws1 fbBv.toNat) := by
                                  rw [bv32_zext64_toNat, hLpEq]; rfl
                                apply wp_load_slot0 hm1o (by rw [hVpEq]; exact hVpLt)
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    apply wp_store_err_imm hm1o; intro hmE
                                    exact hFail1 _ hmE
                                  · ftactic =>
                                    have hVpK : slotKind ws1 (slotA0 ws1 (slotA0 ws1 fbBv.toNat)) =
                                      stepKVp := by
                                      have h : ws1.getD (8 * ((ws1.getD (8 * ((ws1.getD (8 * (rf &&&
                                        4294967295#64).toNat + 3) 0#32).toNat % 2 ^ 64) + 3)
                                        0#32).toNat % 2 ^ 64)) 0#32 = 16 := by assumption
                                      rw [bv32_mod64, bv32_mod64] at h
                                      unfold slotKind slotA0; exact congrArg BitVec.toNat h
                                    have hCpLt : slotA0 ws1 (slotA0 ws1 (slotA0 ws1 fbBv.toNat)) <
                                      ms :=
                                      (hWf1.2 _ hVpLt (by rw [hVpK]; decide)).2.2.1
                                        (Or.inl hVpK)
                                    apply wp_load_slot (f := 3) hm1o
                                      (by rw [hVpEq]; exact hVpLt) (by decide)
                                    sym => fsteps_nogrp; ftactic =>
                                    have hCpEq : (BitVec.setWidth 64
                                        (ws1.getD (8 * (BitVec.setWidth 64
                                          (ws1.getD (8 * (BitVec.setWidth 64
                                            (ws1.getD (8 * fbBv.toNat + 3) 0#32)).toNat + 3)
                                              0#32)).toNat + 3) 0#32)).toNat =
                                        slotA0 ws1 (slotA0 ws1 (slotA0 ws1 fbBv.toNat)) := by
                                      rw [bv32_zext64_toNat, hVpEq]; rfl
                                    intro J406 ⟨hJ406, _⟩
                                    have hErr406 : J406.1 PUnit.unit _ :=
                                      hJ406 PUnit.unit _ (wp_err_ret_imm hm1o (hFail1 _))
                                    apply wp_slot0_ne_jump hm1o
                                      (by rw [hCpEq]; exact hCpLt) hErr406
                                    intro hCpK0
                                    apply wp_slot3_ne_jump hm1o
                                      (by rw [hCpEq]; exact hCpLt) hErr406
                                    intro hCp30
                                    have hCpK : slotKind ws1 (slotA0 ws1 (slotA0 ws1 (slotA0 ws1
                                      fbBv.toNat))) = stepKCp := by
                                      rw [← hCpEq]; exact hCpK0
                                    have hCp3 : slotA0 ws1 (slotA0 ws1 (slotA0 ws1 (slotA0 ws1
                                      fbBv.toNat))) = 3 := by
                                      rw [← hCpEq]; exact hCp30
                                    refine hJlp PUnit.unit mlo ⟨err1, ws1, hm1o, hSc1, hCs1, hPm1,
                                      rfl, fun h0 fb hfb => ?_, fun hnz fb hfb => ?_⟩
                                    · simp only [List.mem_append, List.mem_singleton] at hfb
                                      rcases hfb with hm | rfl
                                      · exact hP0F h0 fb hm
                                      · exact ⟨hFbLt, hFbKind, hLpLt,
                                          Or.inr ⟨hVlK, hVpLt, hVpK, hCpLt, hCpK, hCp3⟩⟩
                                    · simp only [List.mem_append, List.mem_singleton] at hfb
                                      rcases hfb with hm | rfl
                                      · exact hP1F hnz fb hm
                                      · exact ⟨hFbLt, hFbKind, hLpLt, Or.inr hVlK⟩
                              · ftactic =>
                                apply wp_store_err_imm hm1o; intro hmE; exact hFail1 _ hmE
                        · intro _ _
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have hFob : slotKind ws1 fbBv.toNat = stepKFob := by
                                have h : BitVec.setWidth 64
                                    (ws1.getD (8 * fbBv.toNat) 0#32) = (10 : BitVec 64) :=
                                  by assumption
                                rw [← hFkEq, h]; rfl
                              have h1 := bv64_add1_c (x := ocnt)
                                (sv_len_succ_lt64 (Nat.le_trans hOcLe (Nat.le_trans hCntLe hpLe))
                                  hMax)
                              refine ⟨hm1b, ?_⟩
                              rw [h1]; simp [List.filter_append, hFob, hOcEq]
                            · ftactic =>
                              have hNe : slotKind ws1 fbBv.toNat ≠ stepKFob := by
                                have h : BitVec.setWidth 64
                                    (ws1.getD (8 * fbBv.toNat) 0#32) ≠ (10 : BitVec 64) :=
                                  by assumption
                                intro heq; apply h; apply BitVec.eq_of_toNat_eq
                                rw [hFkEq, heq]; rfl
                              refine ⟨hm1b, ?_⟩
                              have hB : (slotKind ws1 fbBv.toNat == stepKFob) = false :=
                                beq_false_of_ne hNe
                              simp [List.filter_append, hB, hOcEq]
                      · intro _ _
                        sym =>
                          fsteps
                          · ftactic =>
                            apply wp_store_err_imm hm1; intro hmE; exact hFail1 _ hmE
                          · ftactic =>
                            have h : BitVec.setWidth 64
                                (ws1.getD (8 * fbBv.toNat) 0#32) = 11#64 := by assumption
                            exact ⟨hm1, Or.inr (by rw [← hFkEq, h]; rfl)⟩
                          · ftactic =>
                            have h : BitVec.setWidth 64
                                (ws1.getD (8 * fbBv.toNat) 0#32) = 10#64 := by assumption
                            exact ⟨hm1, Or.inl (by rw [← hFkEq, h]; rfl)⟩
              · ftactic =>
                sym =>
                  fsteps
                  · ftactic => exact wp_err_ret_imm hm1 (hFail1 _)
                  · ftactic => exact wp_err_ret_imm hm1 (hFail1 _)
                  · ftactic =>
                    have hCntPos : fbs.length ≥ 1 := by
                      have hne : cnt ≠ 0 := by assumption
                      rw [hFbLen]
                      exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                    have hOcLe1 : (fbs.filter fun fb => slotKind ws1 fb == stepKFob).length ≤ 1 :=
                      by
                      rw [hOcEq]
                      have h : ¬ (1 : BitVec 64).toNat < ocnt.toNat := by assumption
                      exact Nat.le_of_not_lt h
                    rcases hSc1.2.2 afBv.toNat hAf with ⟨cAf, _, _, ca0Af, _, _⟩
                    have hSf1 := (hSc1.2.2 _ hSfLt).1
                    refine hQ 1#64 err1 ws1 _ (Or.inr rfl) hSc1 hCs1 hPm1 ?_ ?_ hm1
                    · intro _ h0
                      exact ⟨hAf, cAf.symm.trans hAfK, ca0Af ▸ hSfLt,
                        by rw [← ca0Af, ← hSf1]; exact hSfOk,
                        fbs, hCntPos, hOcLe1, hP0F h0⟩
                    · intro _ hnz
                      exact ⟨hAf, cAf.symm.trans hAfK, fbs, hCntPos, hP1F hnz⟩
        · intro Jsurf hJsurf
          let skBv := BitVec.setWidth 64
            (ws.getD (8 * ((ws.getD (8 * afBv.toNat + 3) 0#32).toNat % 2 ^ 64)) 0#32)
          have hSkEq : skBv.toNat = slotKind ws (slotA0 ws afBv.toNat) := by
            dsimp only [skBv]; rw [bv32_zext64_toNat, bv32_mod64]; rfl
          apply wp_join_group (ts := [])
            (P := fun () mlk => mlk = m ∧
              (slotKind ws (slotA0 ws afBv.toNat) = stepKSurfPlane ∨
               slotKind ws (slotA0 ws afBv.toNat) = stepKSurfPos1 ∨
               slotKind ws (slotA0 ws afBv.toNat) = stepKSurfCone ∨
               slotKind ws (slotA0 ws afBv.toNat) = stepKSurfPos2))
          · intro _ _ mlk ⟨hmlk, hSkAx⟩; rw [hmlk]; try dsimp only [Blocks.get]
            have hAxLt : slotA0 ws (slotA0 ws afBv.toNat) < ms :=
              (hWf.2 _ hSfLt (by rcases hSkAx with h | h | h | h <;> (rw [h]; decide))).2.2.1
                (by rcases hSkAx with h | h | h | h <;> simp [h])
            apply wp_load_slot_u64 (f := 3) hm (by rw [hSfEq]; exact hSfLt) (by decide)
            have hAxEq : (BitVec.setWidth 64 (ws.getD (8 * (BitVec.setWidth 64
                (ws.getD (8 * afBv.toNat + 3) 0#32)).toNat + 3) 0#32)).toNat =
                slotA0 ws (slotA0 ws afBv.toNat) := by rw [bv32_zext64_toNat, hSfEq]; rfl
            apply wp_slot0_ne_err hm (by rw [hAxEq]; exact hAxLt) (hFail0 _); intro hAxK0
            have hAxK : slotKind ws (slotA0 ws (slotA0 ws afBv.toNat)) = stepKAx2 := by
              rw [← hAxEq]; exact hAxK0
            have hCpLt : slotA0 ws (slotA0 ws (slotA0 ws afBv.toNat)) < ms :=
              (hWf.2 _ hAxLt (by rw [hAxK]; decide)).2.2.1 (by simp [hAxK])
            apply wp_load_slot_u64 (f := 3) hm (by rw [hAxEq]; exact hAxLt) (by decide)
            have hCpEq : (BitVec.setWidth 64 (ws.getD (8 * (BitVec.setWidth 64 (ws.getD
                (8 * (BitVec.setWidth 64 (ws.getD (8 * afBv.toNat + 3) 0#32)).toNat + 3)
                0#32)).toNat + 3) 0#32)).toNat =
                slotA0 ws (slotA0 ws (slotA0 ws afBv.toNat)) := by
              rw [bv32_zext64_toNat, hAxEq]; rfl
            intro J402 ⟨hJ402, _⟩
            have hErr402 : J402.1 PUnit.unit m := hJ402 PUnit.unit m (wp_err_ret_imm hm (hFail0 _))
            apply wp_slot0_ne_jump hm (by rw [hCpEq]; exact hCpLt) hErr402; intro _
            apply wp_slot3_ne_jump hm (by rw [hCpEq]; exact hCpLt) hErr402; intro _
            exact hJsurf PUnit.unit m rfl
          · intro _ _
            sym =>
              fsteps
              all_goals (ftactic =>
                first
                | (refine ⟨rfl, ?_⟩
                   first
                   | (have h : skBv = 22#64 := (by assumption); rw [← hSkEq, h]; left; rfl)
                   | (have h : skBv = 23#64 := (by assumption); rw [← hSkEq, h]; right; left; rfl)
                   | (have h : skBv = 24#64 := (by assumption); rw [← hSkEq, h]
                      right; right; left; rfl)
                   | (have h : skBv = 25#64 := (by assumption); rw [← hSkEq, h]
                      right; right; right; rfl))
                | exact rfl)
      · intro _ _
        let skBv := BitVec.setWidth 64
          (ws.getD (8 * ((ws.getD (8 * afBv.toNat + 3) 0#32).toNat % 2 ^ 64)) 0#32)
        have hSkEq : skBv.toNat = slotKind ws (slotA0 ws afBv.toNat) := by
          dsimp only [skBv]; rw [bv32_zext64_toNat, bv32_mod64]; rfl
        sym =>
          fsteps
          all_goals (ftactic =>
            first
            | (refine ⟨rfl, ?_⟩
               first
               | (have h : skBv = 22#64 := (by assumption); rw [← hSkEq, h]; decide)
               | (have h : skBv = 23#64 := (by assumption); rw [← hSkEq, h]; decide)
               | (have h : skBv = 24#64 := (by assumption); rw [← hSkEq, h]; decide)
               | (have h : skBv = 25#64 := (by assumption); rw [← hSkEq, h]; decide)
               | (have h : skBv = 26#64 := (by assumption); rw [← hSkEq, h]; decide))
            | exact wp_err_ret_imm hm (hFail0 _))

#assert_std3 bv64_meas_step
#assert_std3 bv64_meas_done
#assert_std3 wp_call_stepv_check_all_refs
#assert_std3 wp_call_stepv_check_edge_crv
#assert_std3 wp_call_stepv_check_edge_loop
#assert_std3 wp_call_stepv_check_face
#assert_std3 brep_stepv_check_all_refs_wp
#assert_std3 brep_stepv_check_edge_crv_wp
#assert_std3 brep_stepv_check_edge_loop_wp
#assert_std3 brep_stepv_check_face_wp

end LeanQbe.T.Examples.BRep.Proofs
