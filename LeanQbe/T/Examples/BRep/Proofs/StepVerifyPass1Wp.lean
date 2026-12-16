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
import Init.Omega

/-!
# FrameCalc V2.10 WP Proof — Tier C Pass 1 Entity Indexing (`StepVerifyPass1Wp.lean`)

Verifies function `23` (`brep_stepv_pass1_index`) of `BRep/Src/StepVerify.lean` (`<= std3`,
`0` `sorry`, `100%` `#assert_std3`, FrameCalc V2.10 — zero `maxHeartbeats`):
* Zeroes all `slots[0..ms)`.
* Indexes every `#id = ...;` record, rejecting `#0`, duplicate `#id`, capacity overflow
  (`BREP_ERR_CAPACITY`), unsorted complex entities (`StepVComplexSortedRange`), malformed
  entity fields, and missing `APD`/`SDR`/`ABSR` roots (`StepVPass1Ok`).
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

private theorem bv64_add1_p1 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by c0_grind

private theorem bv64_maxLen_lt_p1 : stepVMaxLen + 1024 < 2 ^ 64 := by
  unfold stepVMaxLen; omega

private theorem bv64_maxSlots_lt_p1 : stepVMaxSlots + 1024 < 2 ^ 64 := by
  unfold stepVMaxSlots; omega

private theorem bv64_setWidth32_eq_ofNat {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    BitVec.setWidth 32 x = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem stepv_complex_mono {raw : List UInt8} {st en1 en2 : Nat}
    (h : StepVComplexSortedRange raw st en1) (hle : en1 ≤ en2) (hMax : en2 ≤ raw.length) :
    StepVComplexSortedRange raw st en2 := by
  rcases h with ⟨hLt, _, kws, hKLen, hKMem, hKOrd⟩
  exact ⟨by omega, hMax, kws, hKLen,
    fun p hp => let h1 := hKMem p hp; ⟨h1.1, h1.2.1, by omega⟩, hKOrd⟩

/-- 0-heartbeat pure step for `if (a == b) t else e` (`i64`). -/
public theorem wp_cmp_eq_jnz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {a b : Arg Val i64} {t e : Expr Val Cont rs}
    (ht : a.val = b.val → wp Γ Q X t m) (he : a.val ≠ b.val → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
      (a, b, PUnit.unit)) fun p => Expr.jnz (Arg.var p.1) t e) m :=
  ⟨fun h1 => ht (beq_iff_eq.mp h1), fun h0 => he (beq_eq_false_iff_ne.mp h0)⟩

/-- 0-heartbeat pure step for `desc->err_code = errV; return rcV;`. -/
public theorem wp_err_ret_imm {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {descPtr bufPtr slotsPtr errV rcV : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hQ : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws ⋆ R)
        (storeMem m i64 (descPtr + 40#64) errV) →
      Q (rcV, PUnit.unit) (storeMem m i64 (descPtr + 40#64) errV)) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
        (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun p =>
      Expr.store (t := i64) (Arg.imm errV) (Arg.var p.1) (Expr.ret (Arg.imm rcV, PUnit.unit))) m :=
  wp_store_err_imm hm hQ

private theorem wp_pass1_flag_if {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {kd oldFlag : BitVec 64} {kVal : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ f' : BitVec 64, (f' ≠ 0 → oldFlag ≠ 0 ∨ kd.toNat = kVal.toNat) →
      wp Γ Q X (k (f', PUnit.unit)) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) fun Js =>
      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm kVal, PUnit.unit)) fun pk =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
        (Arg.var kd, Arg.var pk.1, PUnit.unit)) fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.jump Js.1 (Arg.imm 1, PUnit.unit))
          (Expr.jump Js.1 (Arg.var oldFlag, PUnit.unit))) m := by
  intro Js ⟨hJs, _⟩
  exact ⟨fun h1 => hJs (1, PUnit.unit) m (hk 1 (fun _ => Or.inr (by
      have heq : kd = BitVec.zeroExtend 64 kVal := beq_iff_eq.mp h1
      have hn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := kVal.isLt; omega)] at hn
      exact hn))),
    fun _ => hJs (oldFlag, PUnit.unit) m (hk oldFlag Or.inl)⟩

/-- Reusable call combinator for `brep_stepv_pass1_index` (`23`). -/
public theorem wp_call_stepv_pass1_index {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {descPtr bufPtr slotsPtr posBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFn : Γ.Has "brep_stepv_pass1_index" brepStepvPass1IndexSpec)
    (hPos : posBv.toNat ≤ raw.length) (hMs2 : 2 ≤ ms)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (err' : Nat) (ws' : List (BitVec 32)) (m' : Mem 64),
      (r = 1#64 ∨ r = 5#64 ∨ r = 6#64) →
      (r = 1#64 → StepVPass1Ok raw ms ws' ∧ ∀ i, i < ms → slotAux1 ws' i = 0) →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m' →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "brep_stepv_pass1_index"
      (Arg.var descPtr, Arg.var posBv, PUnit.unit) k) m := by
  refine ⟨fun res m' => ∃ err' ws', (res.1 = 1#64 ∨ res.1 = 5#64 ∨ res.1 = 6#64) ∧
      (res.1 = 1#64 → StepVPass1Ok raw ms ws' ∧ ∀ i, i < ms → slotAux1 ws' i = 0) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' ws' ⋆ R) m',
    X, ?_, ?_, fun _ _ _ _ hx => hx⟩
  · apply hFn _ m _ X
    refine ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hPos, hMs2, hm, ?_⟩
    intro r err' ws' m' hr hp1 hm'; exact ⟨err', ws', hr, hp1, hm'⟩
  · rintro ⟨r, ⟨⟩⟩ m' ⟨err', ws', hr, hp1, hm'⟩; exact hk r err' ws' m' hr hp1 hm'

/-! ## 1. Pure Slot-Table Invariants & Combination Helpers -/

private def SlotCoreFieldsOk (len ms k id : Nat) (ws : List (BitVec 32)) : Prop :=
  ((k = stepKVp ∨ k = stepKVl ∨ k = stepKMsb ∨ k = stepKBwv ∨ k = stepKOcs ∨
    k = stepKFob ∨ k = stepKFb ∨ k = stepKOe ∨ k = stepKEc ∨ k = stepKAf ∨
    k = stepKAbsr ∨ k = stepKSdr ∨ k = stepKRepmap ∨ k = stepKMapped ∨ k = stepKSurfCrv ∨
    k = stepKApd ∨ k = stepKVec ∨ k = stepKAx2 ∨ k = stepKSurfPlane ∨ k = stepKSurfPos1 ∨
    k = stepKSurfCone ∨ k = stepKSurfPos2 ∨ k = stepKCrvLine ∨ k = stepKCrvPos1 ∨
    k = stepKCrvPos2) →
    slotA0 ws id < ms) ∧
  ((k = stepKEc ∨ k = stepKSdr ∨ k = stepKRepmap ∨ k = stepKMapped ∨ k = stepKCrvLine) →
    slotA1 ws id < ms) ∧
  (k = stepKEc → slotA2 ws id < ms) ∧
  ((k = stepKBwv ∨ k = stepKCs ∨ k = stepKEl ∨ k = stepKAf ∨ k = stepKAbsr ∨
    k = stepKSurfCrv) → slotA2 ws id + 1 ≤ len) ∧
  ((k = stepKOcs ∨ k = stepKFob ∨ k = stepKFb ∨ k = stepKOe ∨ k = stepKAf) →
    slotA1 ws id ≤ 1)

private def Pass1SlotsInv (raw : List UInt8) (ms : Nat) (hApd hSdr hAbsr : BitVec 64)
    (ws : List (BitVec 32)) : Prop :=
  StepVSlotsWf raw.length ms ws ∧
  (hApd ≠ 0 → ∃ idA, 1 ≤ idA ∧ idA < ms ∧ slotKind ws idA = stepKApd) ∧
  (hSdr ≠ 0 → ∃ idS, 1 ≤ idS ∧ idS < ms ∧ slotKind ws idS = stepKSdr) ∧
  (hAbsr ≠ 0 → ∃ idR, 1 ≤ idR ∧ idR < ms ∧ slotKind ws idR = stepKAbsr) ∧
  (∀ j, 1 ≤ j → j < ms → slotKind ws j ≠ 0 →
    raw.getD (slotBodySt ws j) 0 = 40 →
    StepVComplexSortedRange raw (slotBodySt ws j) (slotBodyEn ws j)) ∧
  (∀ j, j < ms → slotAux1 ws j = 0)

private theorem stepv_zero_slot_pres {ws : List (BitVec 32)} {ms i : Nat}
    (hl : ws.length = 8 * ms) (hi : i < ms)
    (hPrev : ∀ j, j < i → slotKind ws j = 0 ∧ slotAux1 ws j = 0) :
    let ws3 := ((ws.set (8 * i) 0#32).set (8 * i + 6) 0#32).set (8 * i + 7) 0#32
    ws3.length = 8 * ms ∧ ∀ j, j < i + 1 → slotKind ws3 j = 0 ∧ slotAux1 ws3 j = 0 := by
  refine ⟨by simp [hl], fun j hj => ⟨?_, ?_⟩⟩
  · simp only [slotKind]; rw [getD_set_ne (by omega), getD_set_ne (by omega)]
    by_cases heq : j = i
    · subst heq; rw [getD_set_eq (by omega)]; rfl
    · rw [getD_set_ne (by omega)]; exact (hPrev j (by omega)).1
  · simp only [slotAux1]
    by_cases heq : j = i
    · subst heq; rw [getD_set_eq (by simp [hl]; omega)]; rfl
    · rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
      exact (hPrev j (by omega)).2

private theorem pass1SlotsInv_init {raw : List UInt8} {ms : Nat} {ws0 : List (BitVec 32)}
    (hl : ws0.length = 8 * ms)
    (hAllZero : ∀ j, j < ms → slotKind ws0 j = 0 ∧ slotAux1 ws0 j = 0) :
    Pass1SlotsInv raw ms 0#64 0#64 0#64 ws0 := by
  refine ⟨⟨hl, fun j hj => ?_⟩, fun h => absurd rfl h, fun h => absurd rfl h,
    fun h => absurd rfl h, fun j _ hj hnz => absurd (hAllZero j hj).1 hnz,
    fun j hj => (hAllZero j hj).2⟩
  unfold StepVSlotCoreWf; dsimp only; rw [(hAllZero j hj).1]; intro h; exact absurd rfl h

private theorem stepv_not40_of_load {raw : List UInt8} {bSt : BitVec 64}
    (hLt : bSt.toNat < raw.length)
    (hNe : BitVec.setWidth 64 (raw[bSt.toNat]'hLt).toBitVec ≠ (40 : BitVec 64)) :
    raw.getD bSt.toNat 0 ≠ 40 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
  intro hEq; apply hNe; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := (raw[bSt.toNat]'hLt).toBitVec.isLt; omega),
    UInt8.toNat_toBitVec]
  exact congrArg UInt8.toNat hEq

private theorem stepv_complex_kind_props {cx : BitVec 64} {len ms id : Nat}
    {ws : List (BitVec 32)}
    (hK : (cx &&& 255#64).toNat = stepKOther ∨ (cx &&& 255#64).toNat = stepKSurfOther ∨
      (cx &&& 255#64).toNat = stepKCrvOther ∨ (cx &&& 255#64).toNat = stepKCtx3d) :
    1 ≤ (cx &&& (255 : BitVec 64)).toNat ∧
    (cx &&& (255 : BitVec 64)).toNat ≤ stepKCtx3d ∧
    SlotCoreFieldsOk len ms (cx &&& (255 : BitVec 64)).toNat id ws := by
  have heq : (cx &&& (255 : BitVec 64)) = cx &&& 255#64 := rfl
  rw [heq]
  refine ⟨?_, ?_, ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rcases hK with h | h | h | h <;> (rw [h]; decide)
  · rcases hK with h | h | h | h <;> (rw [h]; decide)
  all_goals (rcases hK with h0 | h0 | h0 | h0 <;> (rw [h0] at h; exact absurd h (by decide)))

private theorem stepv_combine_fields_ok {raw : List UInt8} {ms id k : Nat}
    {hApd hSdr hAbsr : BitVec 64} {ws1 wsG wsT wsR : List (BitVec 32)}
    (hRLen : wsR.length = 8 * ms) (hSlot0 : slotKind ws1 id = 0)
    (hGK : slotKind wsG id = slotKind ws1 id)
    (hTK : slotKind wsT id = slotKind wsG id)
    (hRK : slotKind wsR id = slotKind wsT id)
    (hGAux1 : ∀ j, j < ms → slotAux1 wsG j = slotAux1 ws1 j)
    (hTAux1 : ∀ j, j < ms → slotAux1 wsT j = slotAux1 wsG j)
    (hRAux1 : ∀ j, j < ms → slotAux1 wsR j = slotAux1 wsT j)
    (hGOth : ∀ j, j < ms → j ≠ id →
      slotKind wsG j = slotKind ws1 j ∧ slotBodySt wsG j = slotBodySt ws1 j ∧
      slotBodyEn wsG j = slotBodyEn ws1 j ∧ slotA0 wsG j = slotA0 ws1 j ∧
      slotA1 wsG j = slotA1 ws1 j ∧ slotA2 wsG j = slotA2 ws1 j)
    (hTOth : ∀ j, j < ms → j ≠ id →
      slotKind wsT j = slotKind wsG j ∧ slotBodySt wsT j = slotBodySt wsG j ∧
      slotBodyEn wsT j = slotBodyEn wsG j ∧ slotA0 wsT j = slotA0 wsG j ∧
      slotA1 wsT j = slotA1 wsG j ∧ slotA2 wsT j = slotA2 wsG j)
    (hROth : ∀ j, j < ms → j ≠ id →
      slotKind wsR j = slotKind wsT j ∧ slotBodySt wsR j = slotBodySt wsT j ∧
      slotBodyEn wsR j = slotBodyEn wsT j ∧ slotA0 wsR j = slotA0 wsT j ∧
      slotA1 wsR j = slotA1 wsT j ∧ slotA2 wsR j = slotA2 wsT j)
    (hInv1 : Pass1SlotsInv raw ms hApd hSdr hAbsr ws1)
    (hG1 :
      (k = stepKCp → slotA0 wsG id = 2 ∨ slotA0 wsG id = 3) ∧
      ((k = stepKVec ∨ k = stepKAx2 ∨ k = stepKSurfPos1 ∨ k = stepKCrvPos1 ∨
        k = stepKSurfPos2 ∨ k = stepKCrvPos2 ∨ k = stepKSurfCone) →
        slotA0 wsG id < ms))
    (hT1 :
      ((k = stepKVp ∨ k = stepKVl ∨ k = stepKMsb ∨ k = stepKSurfPlane ∨
        k = stepKBwv ∨ k = stepKOcs ∨ k = stepKFob ∨ k = stepKFb ∨
        k = stepKOe ∨ k = stepKEc) → slotA0 wsT id < ms) ∧
      (k = stepKEc → slotA1 wsT id < ms ∧ slotA2 wsT id < ms) ∧
      ((k = stepKBwv ∨ k = stepKCs ∨ k = stepKEl) → slotA2 wsT id + 1 ≤ raw.length) ∧
      ((k = stepKOcs ∨ k = stepKFob ∨ k = stepKFb ∨ k = stepKOe) → slotA1 wsT id ≤ 1) ∧
      (¬ (k = stepKVp ∨ k = stepKVl ∨ k = stepKMsb ∨ k = stepKSurfPlane ∨
          k = stepKBwv ∨ k = stepKCs ∨ k = stepKEl ∨ k = stepKOcs ∨
          k = stepKFob ∨ k = stepKFb ∨ k = stepKOe ∨ k = stepKEc) →
        slotA0 wsT id = slotA0 wsG id ∧ slotA1 wsT id = slotA1 wsG id ∧
        slotA2 wsT id = slotA2 wsG id))
    (hR1 :
      ((k = stepKAf ∨ k = stepKAbsr ∨ k = stepKSdr ∨ k = stepKRepmap ∨
        k = stepKMapped ∨ k = stepKCrvLine ∨ k = stepKSurfCrv ∨ k = stepKApd) →
        slotA0 wsR id < ms) ∧
      ((k = stepKSdr ∨ k = stepKRepmap ∨ k = stepKMapped ∨ k = stepKCrvLine) →
        slotA1 wsR id < ms) ∧
      ((k = stepKAf ∨ k = stepKAbsr ∨ k = stepKSurfCrv) → slotA2 wsR id + 1 ≤ raw.length) ∧
      (k = stepKAf → slotA1 wsR id ≤ 1) ∧
      (¬ (k = stepKAf ∨ k = stepKAbsr ∨ k = stepKSdr ∨ k = stepKRepmap ∨
          k = stepKMapped ∨ k = stepKCrvLine ∨ k = stepKSurfCrv ∨ k = stepKApd) →
        slotA0 wsR id = slotA0 wsT id ∧ slotA1 wsR id = slotA1 wsT id ∧
        slotA2 wsR id = slotA2 wsT id)) :
    slotKind wsR id = 0 ∧ Pass1SlotsInv raw ms hApd hSdr hAbsr wsR ∧
    SlotCoreFieldsOk raw.length ms k id wsR := by
  rcases hInv1 with ⟨hWf1, hApdW, hSdrW, hAbsrW, hCx1, hAux1⟩
  have hK0R : slotKind wsR id = 0 := hRK.trans (hTK.trans (hGK.trans hSlot0))
  have hOth : ∀ j, j < ms → j ≠ id →
      slotKind wsR j = slotKind ws1 j ∧ slotBodySt wsR j = slotBodySt ws1 j ∧
      slotBodyEn wsR j = slotBodyEn ws1 j ∧ slotA0 wsR j = slotA0 ws1 j ∧
      slotA1 wsR j = slotA1 ws1 j ∧ slotA2 wsR j = slotA2 ws1 j := by
    intro j hj hne
    have a := hGOth j hj hne; have b := hTOth j hj hne; have c := hROth j hj hne
    exact ⟨c.1.trans (b.1.trans a.1), c.2.1.trans (b.2.1.trans a.2.1),
      c.2.2.1.trans (b.2.2.1.trans a.2.2.1), c.2.2.2.1.trans (b.2.2.2.1.trans a.2.2.2.1),
      c.2.2.2.2.1.trans (b.2.2.2.2.1.trans a.2.2.2.2.1),
      c.2.2.2.2.2.trans (b.2.2.2.2.2.trans a.2.2.2.2.2)⟩
  refine ⟨hK0R, ⟨⟨hRLen, fun j hj => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · by_cases heq : j = id
    · subst heq; unfold StepVSlotCoreWf; dsimp only; rw [hK0R]; intro h; exact absurd rfl h
    · have ho := hOth j hj heq; unfold StepVSlotCoreWf; dsimp only
      rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2]; exact hWf1.2 j hj
  · intro hnz; rcases hApdW hnz with ⟨j, hj1, hj2, hjk⟩
    have hne : j ≠ id := fun h => by subst h; rw [hSlot0] at hjk; exact absurd hjk (by decide)
    exact ⟨j, hj1, hj2, (hOth j hj2 hne).1.trans hjk⟩
  · intro hnz; rcases hSdrW hnz with ⟨j, hj1, hj2, hjk⟩
    have hne : j ≠ id := fun h => by subst h; rw [hSlot0] at hjk; exact absurd hjk (by decide)
    exact ⟨j, hj1, hj2, (hOth j hj2 hne).1.trans hjk⟩
  · intro hnz; rcases hAbsrW hnz with ⟨j, hj1, hj2, hjk⟩
    have hne : j ≠ id := fun h => by subst h; rw [hSlot0] at hjk; exact absurd hjk (by decide)
    exact ⟨j, hj1, hj2, (hOth j hj2 hne).1.trans hjk⟩
  · intro j hj1 hj2 hnz h40
    have hne : j ≠ id := fun h => by subst h; exact hnz hK0R
    have ho := hOth j hj2 hne
    rw [ho.1] at hnz; rw [ho.2.1] at h40; rw [ho.2.1, ho.2.2.1]; exact hCx1 j hj1 hj2 hnz h40
  · intro j hj; exact (hRAux1 j hj).trans ((hTAux1 j hj).trans ((hGAux1 j hj).trans (hAux1 j hj)))
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · exact hR1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1]; exact hT1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
    · exact hR1.1 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).1, (hT1.2.2.2.2 (by rw [h]; decide)).1]
      exact hG1.2 (by simp [h])
  · rcases h with h | h | h | h | h
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.1]; exact (hT1.2.1 h).1
    · exact hR1.2.1 (by simp [h])
    · exact hR1.2.1 (by simp [h])
    · exact hR1.2.1 (by simp [h])
    · exact hR1.2.1 (by simp [h])
  · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.2]; exact (hT1.2.1 h).2
  · rcases h with h | h | h | h | h | h
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.2]; exact hT1.2.2.1 (Or.inl h)
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.2]; exact hT1.2.2.1 (Or.inr (Or.inl h))
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.2]; exact hT1.2.2.1 (Or.inr (Or.inr h))
    · exact hR1.2.2.1 (Or.inl h)
    · exact hR1.2.2.1 (Or.inr (Or.inl h))
    · exact hR1.2.2.1 (Or.inr (Or.inr h))
  · rcases h with h | h | h | h | h
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.1]; exact hT1.2.2.2.1 (Or.inl h)
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.1]; exact hT1.2.2.2.1 (Or.inr (Or.inl h))
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.1]
      exact hT1.2.2.2.1 (by right; right; left; exact h)
    · rw [(hR1.2.2.2.2 (by rw [h]; decide)).2.1]
      exact hT1.2.2.2.1 (by right; right; right; exact h)
    · exact hR1.2.2.2.1 h

private theorem stepv_commit_slot_inv {raw : List UInt8} {ms id k bSt bEn : Nat}
    {hApd hSdr hAbsr hApd' hSdr' hAbsr' : BitVec 64} {ws : List (BitVec 32)}
    (hl : ws.length = 8 * ms) (hid1 : 1 ≤ id) (hid : id < ms)
    (hkLt : k < 2 ^ 32) (hBnd : bSt ≤ bEn ∧ bEn < raw.length) (hMax : raw.length ≤ stepVMaxLen)
    (hEmpty : slotKind ws id = 0)
    (hInvOld : Pass1SlotsInv raw ms hApd hSdr hAbsr ws)
    (hNewCore : SlotCoreFieldsOk raw.length ms k id ws)
    (hNewCx : raw.getD bSt 0 = 40 → StepVComplexSortedRange raw bSt bEn)
    (hFlagA : hApd' ≠ 0 → hApd ≠ 0 ∨ k = stepKApd)
    (hFlagS : hSdr' ≠ 0 → hSdr ≠ 0 ∨ k = stepKSdr)
    (hFlagR : hAbsr' ≠ 0 → hAbsr ≠ 0 ∨ k = stepKAbsr) :
    Pass1SlotsInv raw ms hApd' hSdr' hAbsr'
      (((ws.set (8 * id) (BitVec.ofNat 32 k)).set (8 * id + 1) (BitVec.ofNat 32 bSt)).set
        (8 * id + 2) (BitVec.ofNat 32 bEn)) := by
  rcases hInvOld with ⟨hWfOld, hApdW, hSdrW, hAbsrW, hCxOld, hAuxOld⟩
  let ws1 := ws.set (8 * id) (BitVec.ofNat 32 k)
  let ws2 := ws1.set (8 * id + 1) (BitVec.ofNat 32 bSt)
  let ws3 := ws2.set (8 * id + 2) (BitVec.ofNat 32 bEn)
  have hLen3 : ws3.length = 8 * ms := by simp [ws3, ws2, ws1, hl]
  have hBstLt : bSt < 2 ^ 32 := by unfold stepVMaxLen at hMax; omega
  have hBenLt : bEn < 2 ^ 32 := by unfold stepVMaxLen at hMax; omega
  have hKId : slotKind ws3 id = k := by
    simp only [ws3, ws2, ws1, slotKind]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq (by omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt]
  have hStId : slotBodySt ws3 id = bSt := by
    simp only [ws3, ws2, ws1, slotBodySt]
    rw [getD_set_ne (by omega), getD_set_eq (by simp [hl]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBstLt]
  have hEnId : slotBodyEn ws3 id = bEn := by
    simp only [ws3, ws2, ws1, slotBodyEn]
    rw [getD_set_eq (by simp [hl]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBenLt]
  have hA0Id : slotA0 ws3 id = slotA0 ws id := by
    simp only [ws3, ws2, ws1, slotA0]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  have hA1Id : slotA1 ws3 id = slotA1 ws id := by
    simp only [ws3, ws2, ws1, slotA1]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  have hA2Id : slotA2 ws3 id = slotA2 ws id := by
    simp only [ws3, ws2, ws1, slotA2]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
  have hOth : ∀ j, j ≠ id →
      slotKind ws3 j = slotKind ws j ∧ slotBodySt ws3 j = slotBodySt ws j ∧
      slotBodyEn ws3 j = slotBodyEn ws j ∧ slotA0 ws3 j = slotA0 ws j ∧
      slotA1 ws3 j = slotA1 ws j ∧ slotA2 ws3 j = slotA2 ws j := by
    intro j hj
    have o1 := slot_set_preserves_other (ws := ws) (id := id) (f := 0)
      (v := BitVec.ofNat 32 k) (by decide) hj
    have o2 := slot_set_preserves_other (ws := ws1) (id := id) (f := 1)
      (v := BitVec.ofNat 32 bSt) (by decide) hj
    have o3 := slot_set_preserves_other (ws := ws2) (id := id) (f := 2)
      (v := BitVec.ofNat 32 bEn) (by decide) hj
    exact ⟨o3.1.trans (o2.1.trans o1.1), o3.2.1.trans (o2.2.1.trans o1.2.1),
      o3.2.2.1.trans (o2.2.2.1.trans o1.2.2.1), o3.2.2.2.1.trans (o2.2.2.2.1.trans o1.2.2.2.1),
      o3.2.2.2.2.1.trans (o2.2.2.2.2.1.trans o1.2.2.2.2.1),
      o3.2.2.2.2.2.trans (o2.2.2.2.2.2.trans o1.2.2.2.2.2)⟩
  refine ⟨⟨hLen3, fun j hj => ?_⟩, ?_, ?_, ?_, fun j hj1 hj2 hnz h40 => ?_, fun j hj => ?_⟩
  · by_cases heq : j = id
    · subst heq; unfold StepVSlotCoreWf; dsimp only
      rw [hKId, hStId, hEnId, hA0Id, hA1Id, hA2Id]; intro _; exact ⟨hBnd.1, hBnd.2, hNewCore⟩
    · have ho := hOth j heq; unfold StepVSlotCoreWf; dsimp only
      rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2]; exact hWfOld.2 j hj
  · intro hnz; rcases hFlagA hnz with hOld | hEq
    · rcases hApdW hOld with ⟨j, hj1, hj2, hjk⟩
      have hne : j ≠ id := fun h => by subst h; rw [hEmpty] at hjk; exact absurd hjk (by decide)
      exact ⟨j, hj1, hj2, (hOth j hne).1.trans hjk⟩
    · exact ⟨id, hid1, hid, hKId.trans hEq⟩
  · intro hnz; rcases hFlagS hnz with hOld | hEq
    · rcases hSdrW hOld with ⟨j, hj1, hj2, hjk⟩
      have hne : j ≠ id := fun h => by subst h; rw [hEmpty] at hjk; exact absurd hjk (by decide)
      exact ⟨j, hj1, hj2, (hOth j hne).1.trans hjk⟩
    · exact ⟨id, hid1, hid, hKId.trans hEq⟩
  · intro hnz; rcases hFlagR hnz with hOld | hEq
    · rcases hAbsrW hOld with ⟨j, hj1, hj2, hjk⟩
      have hne : j ≠ id := fun h => by subst h; rw [hEmpty] at hjk; exact absurd hjk (by decide)
      exact ⟨j, hj1, hj2, (hOth j hne).1.trans hjk⟩
    · exact ⟨id, hid1, hid, hKId.trans hEq⟩
  · by_cases heq : j = id
    · subst heq; rw [hStId] at h40; rw [hStId, hEnId]; exact hNewCx h40
    · have ho := hOth j heq; rw [ho.1] at hnz; rw [ho.2.1] at h40
      rw [ho.2.1, ho.2.2.1]; exact hCxOld j hj1 hj2 hnz h40
  · simp only [slotAux1]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
    exact hAuxOld j hj

/-! ## 2. WP Proof — Function `23`: `brep_stepv_pass1_index_wp` -/

private theorem pass1_bst_gt_of_chunk {raw : List UInt8} {p p1 idEn q1 q2 bSt : BitVec 64}
    {P1 P2 P3 : Prop}
    (hMax : raw.length ≤ stepVMaxLen) (hGe1 : p.toNat ≤ p1.toNat) (_hp1Lt : p1.toNat < raw.length)
    (hGtId : p1.toNat + 1 < idEn.toNat)
    (hq1 : q1 = stepVErr ∨ idEn.toNat ≤ q1.toNat ∧ q1.toNat ≤ raw.length ∧ P1)
    (hq2 : q2 = stepVErr ∨ q1 ≠ stepVErr ∧ q2 = BitVec.ofNat 64 (q1.toNat + 1) ∧
      P2 ∧ q1.toNat + 1 ≤ raw.length ∧ P3)
    (hGeB : q2.toNat ≤ bSt.toNat) (hbStLt : bSt.toNat < raw.length) :
    p.toNat < bSt.toNat := by
  have hLt64 := bv64_maxLen_lt_p1
  rcases hq2 with rfl | ⟨hq1Ne, rfl, _, hLen2, _⟩
  · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
    omega
  · rcases hq1 with hE1 | ⟨hq1Ge, _, _⟩
    · exact absurd hE1 hq1Ne
    · rw [bv64_ofNat_toNat_sv (by omega)] at hGeB
      omega

private theorem wp_pass1_endsec_branch {Γ : Env} {Q : Cont [i64]} {X : XPost} {ml : Mem 64}
    {h1 h2 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr p1 lenBv : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws1 : List (BitVec 32)} {R : Mem 64 → Prop}
    {kOk : Tup Val [i64] → Expr Val Cont [i64]}
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hMax : raw.length ≤ stepVMaxLen) (hLenEq : lenBv.toNat = raw.length)
    (hm1 : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws1 ⋆ R) ml)
    (hFail : ∀ (errV : BitVec 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws1 ⋆ R)
        (storeMem ml i64 (descPtr + 40#64) errV) →
      Q (6#64, ()) (storeMem ml i64 (descPtr + 40#64) errV))
    (hOk : ∀ e5 : BitVec 64, e5.toNat = raw.length → wp Γ Q X (kOk (e5, PUnit.unit)) ml) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
        (Arg.var bufPtr, Arg.var lenBv, Arg.var p1,
          Arg.imm 0x003B434553444E45#64, Arg.imm 7#64, PUnit.unit) fun es =>
      Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
        (Arg.var es.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit)) fun b1 =>
      Expr.jnz (Arg.var b1.1)
        (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
          (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
          Expr.store (t := i64) (Arg.imm 102) (Arg.var pe.1) (Expr.ret (Arg.imm 6, PUnit.unit)))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
          (Arg.var bufPtr, Arg.var lenBv, Arg.var es.1, PUnit.unit) fun e1 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
          (Arg.var bufPtr, Arg.var lenBv, Arg.var e1.1,
            Arg.imm 0x2D4F53492D444E45#64, Arg.imm 8#64, PUnit.unit) fun e2 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
          (Arg.var bufPtr, Arg.var lenBv, Arg.var e2.1,
            Arg.imm 0x31322D3330333031#64, Arg.imm 8#64, PUnit.unit) fun e3 =>
        Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_match_chunk"
          (Arg.var bufPtr, Arg.var lenBv, Arg.var e3.1,
            Arg.imm 59#64, Arg.imm 1#64, PUnit.unit) fun e4 =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
          (Arg.var bufPtr, Arg.var lenBv, Arg.var e4.1, PUnit.unit) fun e5 =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h2)
          (Arg.var e5.1, Arg.var lenBv, PUnit.unit)) fun b2 =>
        Expr.jnz (Arg.var b2.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
            Expr.store (t := i64) (Arg.imm 103) (Arg.var pe.1) (Expr.ret (Arg.imm 6, PUnit.unit)))
          (kOk e5))) ml := by
  obtain ⟨RBuf1, hBufR1⟩ := stepv_state_as_buf hm1
  apply wp_call_stepv_match_chunk (posBv := p1) hChunk hLenEq hBufR1; intro es hes
  apply wp_cmp_eq_jnz
  · intro _; exact wp_err_ret_imm hm1 (hFail _)
  · intro _
    apply wp_call_stepv_skip_ws (posBv := es) hSkipWs hLenEq
      (stepv_in_of_chunk_f hMax hes) hBufR1; intro e1 _
    apply wp_call_stepv_match_chunk (posBv := e1) hChunk hLenEq hBufR1; intro e2 _
    apply wp_call_stepv_match_chunk (posBv := e2) hChunk hLenEq hBufR1; intro e3 _
    apply wp_call_stepv_match_chunk (posBv := e3) hChunk hLenEq hBufR1; intro e4 he4
    apply wp_call_stepv_skip_ws (posBv := e4) hSkipWs hLenEq
      (stepv_in_of_chunk_f hMax he4) hBufR1; intro e5 _
    sym =>
      fsteps_nogrp
      · ftactic => exact wp_err_ret_imm hm1 (hFail _)
      · ftactic =>
        have he5Eq : e5.toNat = raw.length := by
          have h : e5 = lenBv := by assumption
          rw [h, hLenEq]
        exact hOk e5 he5Eq

private theorem wp_pass1_commit_tail {Γ : Env} {Q : Cont [i64]} {X : XPost} {mlb : Mem 64}
    {h1 h2 h3 h4 h5 h6 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr lenBv idBv bSt pEnd kd hApd hSdr hAbsr : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {wsB : List (BitVec 32)} {R : Mem 64 → Prop}
    {hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec}
    {kNext : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hMax : raw.length ≤ stepVMaxLen) (hLenEq : lenBv.toNat = raw.length)
    (hidPos : 1 ≤ idBv.toNat) (hidLt : idBv.toNat < ms)
    (hGtE : bSt.toNat < pEnd.toNat) (hLeE : pEnd.toNat ≤ raw.length)
    (hkLe : kd.toNat ≤ stepKCtx3d) (hWsBLen : wsB.length = 8 * ms)
    (hEmptyB : slotKind wsB idBv.toNat = 0) (hInvB : Pass1SlotsInv raw ms hApd hSdr hAbsr wsB)
    (hCoreB : SlotCoreFieldsOk raw.length ms kd.toNat idBv.toNat wsB)
    (hCxNew : raw.getD bSt.toNat 0 = 40 → StepVComplexSortedRange raw bSt.toNat pEnd.toNat)
    (hmB : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode wsB ⋆ R) mlb)
    (hFailB : ∀ (errV : BitVec 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat wsB ⋆ R)
        (storeMem mlb i64 (descPtr + 40#64) errV) →
      Q (6#64, ()) (storeMem mlb i64 (descPtr + 40#64) errV))
    (hNext : ∀ (pSemi hApd' hSdr' hAbsr' : BitVec 64) (wsC : List (BitVec 32)) (mC : Mem 64),
      pEnd.toNat ≤ pSemi.toNat → pSemi.toNat < raw.length →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode wsC ⋆ R) mC →
      Pass1SlotsInv raw ms hApd' hSdr' hAbsr' wsC →
      wp Γ Q X (kNext (pSemi, PUnit.unit) (hApd', PUnit.unit) (hSdr', PUnit.unit)
        (hAbsr', PUnit.unit)) mC) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
        (Arg.var bufPtr, Arg.var lenBv, Arg.var pEnd, PUnit.unit) fun pSemi =>
      Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
          Expr.store (t := i64) (Arg.imm 112) (Arg.var pe.1) (Expr.ret (Arg.imm 6, PUnit.unit)))
          Blocks.nil)
        fun Je =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
          (Arg.var pSemi.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit)) fun b1 =>
        Expr.jnz (Arg.var b1.1) (Expr.jump Je.1 PUnit.unit)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h2)
            (Arg.var pSemi.1, Arg.var lenBv, PUnit.unit)) fun b2 =>
          Expr.jnz (Arg.var b2.1) (Expr.jump Je.1 PUnit.unit)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var bufPtr, Arg.var pSemi.1, PUnit.unit)) fun bp =>
            Expr.load i8 (Arg.var bp.1) fun ch =>
            Expr.let_ (Op.mk (sig := [i8]) (OpCode.zext 8 64) (Arg.var ch, PUnit.unit)) fun cu =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h3)
              (Arg.var cu.1, Arg.imm 59, PUnit.unit)) fun b3 =>
            Expr.jnz (Arg.var b3.1) (Expr.jump Je.1 PUnit.unit)
              (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                (Arg.var idBv, Arg.imm 32, PUnit.unit)) fun o0 =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                (Arg.var slotsPtr, Arg.var o0.1, PUnit.unit)) fun a0 =>
              Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var kd, PUnit.unit))
                fun kd32 =>
              Expr.store (t := i32) (Arg.var kd32.1) (Arg.var a0.1)
                (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                  (Arg.var idBv, Arg.imm 32, PUnit.unit)) fun o1 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var slotsPtr, Arg.var o1.1, PUnit.unit)) fun a1 =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var a1.1, Arg.imm 4, PUnit.unit)) fun f1 =>
                Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32) (Arg.var bSt, PUnit.unit))
                  fun bs32 =>
                Expr.store (t := i32) (Arg.var bs32.1) (Arg.var f1.1)
                  (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.mul i64)
                    (Arg.var idBv, Arg.imm 32, PUnit.unit)) fun o2 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var slotsPtr, Arg.var o2.1, PUnit.unit)) fun a2 =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                    (Arg.var a2.1, Arg.imm 8, PUnit.unit)) fun f2 =>
                  Expr.let_ (Op.mk (sig := [i64]) (OpCode.trunc 64 32)
                    (Arg.var pSemi.1, PUnit.unit)) fun pe32 =>
                  Expr.store (t := i32) (Arg.var pe32.1) (Arg.var f2.1)
                    (Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons (fun (a : Tup Val [i64]) =>
                        Expr.group (sig := [[i64]])
                          (fun _ => Blocks.cons (fun (b : Tup Val [i64]) =>
                            Expr.group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun (c : Tup Val [i64]) =>
                                kNext pSemi a b c) Blocks.nil)
                              fun Jc =>
                              Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64)
                                (Arg.imm 4, PUnit.unit)) fun kc =>
                              Expr.let_ (Op.mk (sig := [i64, i64])
                                (OpCode.cmp CmpOp.eq i64 Ty.bool h6)
                                (Arg.var kd, Arg.var kc.1, PUnit.unit)) fun fc =>
                              Expr.jnz (Arg.var fc.1) (Expr.jump Jc.1 (Arg.imm 1, PUnit.unit))
                                (Expr.jump Jc.1 (Arg.var hAbsr, PUnit.unit))) Blocks.nil)
                          fun Jb =>
                          Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64)
                            (Arg.imm 3, PUnit.unit)) fun kb =>
                          Expr.let_ (Op.mk (sig := [i64, i64])
                            (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
                            (Arg.var kd, Arg.var kb.1, PUnit.unit)) fun fb =>
                          Expr.jnz (Arg.var fb.1) (Expr.jump Jb.1 (Arg.imm 1, PUnit.unit))
                            (Expr.jump Jb.1 (Arg.var hSdr, PUnit.unit))) Blocks.nil)
                      fun Ja =>
                      Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64)
                        (Arg.imm 2, PUnit.unit)) fun ka =>
                      Expr.let_ (Op.mk (sig := [i64, i64])
                        (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                        (Arg.var kd, Arg.var ka.1, PUnit.unit)) fun fa =>
                      Expr.jnz (Arg.var fa.1) (Expr.jump Ja.1 (Arg.imm 1, PUnit.unit))
                        (Expr.jump Ja.1 (Arg.var hApd, PUnit.unit))))))))) mlb := by
  obtain ⟨RBufB, hBufRB⟩ := stepv_state_as_buf hmB
  apply wp_call_stepv_skip_ws (posBv := pEnd) hSkipWs hLenEq (Or.inr hLeE) hBufRB
  intro pSemi hpSemi
  sym =>
    fsteps
    · ftactic => exact wp_err_ret_imm hmB (hFailB _)
    · ftactic => exact wp_err_ret_imm hmB (hFailB _)
    · ftactic =>
      rcases hpSemi with hE | ⟨hGeS, hLeS, _⟩
      · exact absurd hE (by assumption)
      · have hpSLt : pSemi.toNat < raw.length := by omega
        apply wp_load8_buf (stepv_state_buf hmB) hpSLt
        sym =>
          fsteps_nogrp
          · ftactic => exact wp_err_ret_imm hmB (hFailB _)
          · ftactic =>
            sym => fsteps_nogrp; ftactic =>
            apply wp_store_slot0 hmB hidLt; intro hmC1; sym => fsteps_nogrp; ftactic =>
            apply wp_store_slot (f := 1) hmC1 hidLt (by decide); intro hmC2
            sym => fsteps_nogrp; ftactic =>
            apply wp_store_slot (f := 2) hmC2 hidLt (by decide); intro hmC3
            have hkLt32 : kd.toNat < 2 ^ 32 := by unfold stepKCtx3d at hkLe; omega
            have hStLt32 : bSt.toNat < 2 ^ 32 := by unfold stepVMaxLen at hMax; omega
            have hEnLt32 : pSemi.toNat < 2 ^ 32 := by unfold stepVMaxLen at hMax; omega
            dsimp only at hmC3 ⊢
            rw [bv64_setWidth32_eq_ofNat hkLt32, bv64_setWidth32_eq_ofNat hStLt32,
              bv64_setWidth32_eq_ofNat hEnLt32] at hmC3 ⊢
            apply wp_pass1_flag_if; intro hApd' hFA
            apply wp_pass1_flag_if; intro hSdr' hFS
            apply wp_pass1_flag_if; intro hAbsr' hFR
            exact hNext pSemi hApd' hSdr' hAbsr' _ _ hGeS hpSLt hmC3
              (stepv_commit_slot_inv hWsBLen hidPos hidLt hkLt32 ⟨by omega, hpSLt⟩ hMax
                hEmptyB hInvB hCoreB
                (fun h40 => stepv_complex_mono (hCxNew h40) hGeS hLeS) hFA hFS hFR)

private theorem wp_pass1_parse_3fields {Γ : Env} {Q : Cont [i64]} {X : XPost} {mlk : Mem 64}
    {h1 h2 h3 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr idBv kd argSt : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {hApd hSdr hAbsr : BitVec 64}
    {ws1 : List (BitVec 32)} {R : Mem 64 → Prop} {kOk : Expr Val Cont [i64]}
    (hGeomF : Γ.Has "brep_stepv_parse_geom_fields" brepStepvParseGeomFieldsSpec)
    (hTopoF : Γ.Has "brep_stepv_parse_topo_fields" brepStepvParseTopoFieldsSpec)
    (hRootF : Γ.Has "brep_stepv_parse_root_fields" brepStepvParseRootFieldsSpec)
    (hidLt : idBv.toNat < ms) (hArgLt : argSt.toNat < raw.length)
    (hSlot0 : slotKind ws1 idBv.toNat = 0)
    (hInv1 : Pass1SlotsInv raw ms hApd hSdr hAbsr ws1)
    (hm1k : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws1 ⋆ R) mlk)
    (hFailQ : ∀ (err' : Nat) (wsE : List (BitVec 32)) (mE : Mem 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' wsE ⋆ R) mE → Q (6#64, ()) mE)
    (hOk : ∀ (wsR : List (BitVec 32)) (mR : Mem 64),
      wsR.length = 8 * ms → slotKind wsR idBv.toNat = 0 →
      Pass1SlotsInv raw ms hApd hSdr hAbsr wsR →
      SlotCoreFieldsOk raw.length ms kd.toNat idBv.toNat wsR →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode wsR ⋆ R) mR →
      wp Γ Q X kOk mR) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
            (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun p =>
            Expr.store (t := i64) (Arg.imm 111) (Arg.var p.1)
              (Expr.ret (Arg.imm 6, PUnit.unit)))
          Blocks.nil)
        fun Js =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_geom_fields"
          (Arg.var descPtr, Arg.var idBv, Arg.var kd, Arg.var argSt, PUnit.unit) fun pg =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
          (Arg.var pg.1, Arg.imm 0, PUnit.unit)) fun bg =>
        Expr.jnz (Arg.var bg.1) (Expr.jump Js.1 PUnit.unit)
          (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_topo_fields"
            (Arg.var descPtr, Arg.var idBv, Arg.var kd, Arg.var argSt, PUnit.unit) fun pt =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h2)
            (Arg.var pt.1, Arg.imm 0, PUnit.unit)) fun bt =>
          Expr.jnz (Arg.var bt.1) (Expr.jump Js.1 PUnit.unit)
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_root_fields"
              (Arg.var descPtr, Arg.var idBv, Arg.var kd, Arg.var argSt, PUnit.unit) fun pr =>
            Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
              (Arg.var pr.1, Arg.imm 0, PUnit.unit)) fun br =>
            Expr.jnz (Arg.var br.1) (Expr.jump Js.1 PUnit.unit) kOk))) mlk := by
  intro Js ⟨hJs, _⟩
  apply wp_call_stepv_parse_geom_fields hGeomF hidLt hArgLt hm1k
  intro rg wsG mG hrg _ hGAux1 hGOth hGK _ _ _ _ hGOk hmG
  apply wp_cmp_eq_jnz
  · intro _; exact hJs PUnit.unit mG (wp_err_ret_imm hmG (fun hmE => hFailQ _ wsG _ hmE))
  · intro hrgNe
    apply wp_call_stepv_parse_topo_fields hTopoF hidLt hArgLt hmG
    intro rt wsT mT hrt _ hTAux1 hTOth hTK _ _ hTOk hmT
    apply wp_cmp_eq_jnz
    · intro _; exact hJs PUnit.unit mT (wp_err_ret_imm hmT (fun hmE => hFailQ _ wsT _ hmE))
    · intro hrtNe
      apply wp_call_stepv_parse_root_fields hRootF hidLt hArgLt hmT
      intro rr wsR mR hrr hRLen hRAux1 hROth hRK _ _ hROk hmR
      apply wp_cmp_eq_jnz
      · intro _; exact hJs PUnit.unit mR (wp_err_ret_imm hmR (fun hmE => hFailQ _ wsR _ hmE))
      · intro hrrNe
        have hC := stepv_combine_fields_ok hRLen hSlot0 hGK hTK hRK hGAux1 hTAux1 hRAux1
          hGOth hTOth hROth hInv1
          (hGOk (hrg.resolve_left hrgNe)) (hTOk (hrt.resolve_left hrtNe))
          (hROk (hrr.resolve_left hrrNe))
        exact hOk wsR mR hRLen hC.1 hC.2.1 hC.2.2 hmR

private theorem wp_pass1_simple_body {Γ : Env} {Q : Cont [i64]} {X : XPost} {ml : Mem 64}
    {h1 h2 h3 h4 h5 : Ty.bool = i64.mask}
    {descPtr bufPtr slotsPtr lenBv idBv bSt kwEn hApd hSdr hAbsr : BitVec 64}
    {raw : List UInt8} {ms flags errCode : Nat} {ws1 : List (BitVec 32)} {R : Mem 64 → Prop}
    {kAfter : Tup Val [i64] → Tup Val [i64] → Expr Val Cont [i64]}
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hClsTopo : Γ.Has "brep_stepv_classify_topo" brepStepvClassifyTopoSpec)
    (hClsGeom : Γ.Has "brep_stepv_classify_geom" brepStepvClassifyGeomSpec)
    (hGeomF : Γ.Has "brep_stepv_parse_geom_fields" brepStepvParseGeomFieldsSpec)
    (hTopoF : Γ.Has "brep_stepv_parse_topo_fields" brepStepvParseTopoFieldsSpec)
    (hRootF : Γ.Has "brep_stepv_parse_root_fields" brepStepvParseRootFieldsSpec)
    (_hMax : raw.length ≤ stepVMaxLen) (hLenEq : lenBv.toNat = raw.length)
    (hidLt : idBv.toNat < ms) (hGtKw : bSt.toNat < kwEn.toNat) (hLeKw : kwEn.toNat ≤ raw.length)
    (hSlot0 : slotKind ws1 idBv.toNat = 0)
    (hInv1 : Pass1SlotsInv raw ms hApd hSdr hAbsr ws1)
    (hm1 : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws1 ⋆ R) ml)
    (hFailQ : ∀ (err' : Nat) (wsE : List (BitVec 32)) (mE : Mem 64),
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags err' wsE ⋆ R) mE → Q (6#64, ()) mE)
    (hOk : ∀ (argEn kd : BitVec 64) (wsR : List (BitVec 32)) (mR : Mem 64),
      bSt.toNat < argEn.toNat → argEn.toNat ≤ raw.length →
      1 ≤ kd.toNat → kd.toNat ≤ stepKCtx3d → wsR.length = 8 * ms →
      slotKind wsR idBv.toNat = 0 → Pass1SlotsInv raw ms hApd hSdr hAbsr wsR →
      SlotCoreFieldsOk raw.length ms kd.toNat idBv.toNat wsR →
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode wsR ⋆ R) mR →
      wp Γ Q X (kAfter (argEn, PUnit.unit) (kd, PUnit.unit)) mR) :
    wp Γ Q X
      (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.sub i64)
        (Arg.var kwEn, Arg.var bSt, PUnit.unit)) fun kl =>
      Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_classify_topo"
        (Arg.var bufPtr, Arg.var bSt, Arg.var kl.1, PUnit.unit) fun k0 =>
      Expr.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun (kd : Tup Val [i64]) =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_ws"
            (Arg.var bufPtr, Arg.var lenBv, Arg.var kwEn, PUnit.unit) fun argSt =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_skip_parens"
            (Arg.var bufPtr, Arg.var lenBv, Arg.var argSt.1, PUnit.unit) fun argEn =>
          Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h1)
            (Arg.var argEn.1, Arg.imm 0xFFFFFFFFFFFFFFFF#64, PUnit.unit)) fun ba =>
          Expr.jnz (Arg.var ba.1)
            (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
              (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun pe =>
              Expr.store (t := i64) (Arg.imm 110) (Arg.var pe.1) (Expr.ret (Arg.imm 6, PUnit.unit)))
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun (_ : Tup Val []) =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
                  (Arg.var descPtr, Arg.imm 40, PUnit.unit)) fun p =>
                  Expr.store (t := i64) (Arg.imm 111) (Arg.var p.1)
                    (Expr.ret (Arg.imm 6, PUnit.unit))) Blocks.nil)
              fun Js =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_geom_fields"
                (Arg.var descPtr, Arg.var idBv, Arg.var kd.1, Arg.var argSt.1, PUnit.unit) fun pg =>
              Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h2)
                (Arg.var pg.1, Arg.imm 0, PUnit.unit)) fun bg =>
              Expr.jnz (Arg.var bg.1) (Expr.jump Js.1 PUnit.unit)
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "brep_stepv_parse_topo_fields"
                  (Arg.var descPtr, Arg.var idBv, Arg.var kd.1, Arg.var argSt.1,
                    PUnit.unit) fun pt =>
                Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h3)
                  (Arg.var pt.1, Arg.imm 0, PUnit.unit)) fun bt =>
                Expr.jnz (Arg.var bt.1) (Expr.jump Js.1 PUnit.unit)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                    "brep_stepv_parse_root_fields"
                    (Arg.var descPtr, Arg.var idBv, Arg.var kd.1, Arg.var argSt.1, PUnit.unit)
                    fun pr =>
                  Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h4)
                    (Arg.var pr.1, Arg.imm 0, PUnit.unit)) fun br =>
                  Expr.jnz (Arg.var br.1) (Expr.jump Js.1 PUnit.unit)
                    (kAfter argEn kd))))) Blocks.nil)
        fun Jk =>
        Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h5)
          (Arg.var k0.1, Arg.imm 0, PUnit.unit)) fun bk =>
        Expr.jnz (Arg.var bk.1)
          (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.sub i64)
            (Arg.var kwEn, Arg.var bSt, PUnit.unit)) fun kl2 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_stepv_classify_geom"
            (Arg.var bufPtr, Arg.var bSt, Arg.var kl2.1, PUnit.unit) fun k1 =>
          Expr.jump Jk.1 (Arg.var k1.1, PUnit.unit))
          (Expr.jump Jk.1 (Arg.var k0.1, PUnit.unit))) ml := by
  have hSubKw : (kwEn - bSt).toNat = kwEn.toNat - bSt.toNat := by c0_grind
  obtain ⟨RBuf1, hBufR1⟩ := stepv_state_as_buf hm1
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_stepv_classify_topo (stBv := bSt) (klBv := kwEn - bSt) hClsTopo (by omega) hBufR1
  intro k0 hk0
  apply wp_join_group (ts := [i64])
    (P := fun (kd, ()) mlk =>
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws1 ⋆ R) mlk ∧
      1 ≤ kd.toNat ∧ kd.toNat ≤ stepKCtx3d)
  · rintro _ ⟨kd, ⟨⟩⟩ mlk ⟨hm1k, hk1, hkLe⟩
    try dsimp only [Blocks.get]
    obtain ⟨RBuf1k, hBufR1k⟩ := stepv_state_as_buf hm1k
    apply wp_call_stepv_skip_ws (posBv := kwEn) hSkipWs hLenEq (Or.inr hLeKw) hBufR1k
    intro argSt hargSt
    apply wp_call_stepv_skip_parens (posBv := argSt) hSkipPar hLenEq hBufR1k
    intro argEn hargEn
    apply wp_cmp_eq_jnz
    · intro _; exact wp_err_ret_imm hm1k (fun hmE => hFailQ _ ws1 _ hmE)
    · intro hneA
      rcases hargEn with hE | ⟨hGtA, hLeA⟩
      · exact absurd hE hneA
      · have hArgLt : argSt.toNat < raw.length := by omega
        have hArgGe : kwEn.toNat ≤ argSt.toNat := by
          rcases hargSt with rfl | ⟨hGe, _, _⟩
          · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
            omega
          · exact hGe
        apply wp_pass1_parse_3fields hGeomF hTopoF hRootF hidLt hArgLt hSlot0 hInv1 hm1k hFailQ
        intro wsR mR hRLen hEmptyR hInvR hCoreR hmR
        exact hOk argEn kd wsR mR (by omega) hLeA hk1 hkLe hRLen hEmptyR hInvR hCoreR hmR
  · intro Jk hJk
    apply wp_cmp_eq_jnz
    · intro _
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_stepv_classify_geom (stBv := bSt) (klBv := kwEn - bSt) hClsGeom
        (by omega) hBufR1
      intro k1 hk1
      exact hJk (k1, ()) ml ⟨hm1, hk1.1, hk1.2⟩
    · intro hne
      have hPos : 1 ≤ k0.toNat :=
        Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
      exact hJk (k0, ()) ml ⟨hm1, hPos, hk0⟩

/-- 23. `brep_stepv_pass1_index_wp`: proves `StepVPass1Ok`. -/
public theorem brep_stepv_pass1_index_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hU64End : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hU64Val : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec)
    (hKwEnd : Γ.Has "brep_stepv_kw_end" brepStepvKwEndSpec)
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hClsTopo : Γ.Has "brep_stepv_classify_topo" brepStepvClassifyTopoSpec)
    (hClsGeom : Γ.Has "brep_stepv_classify_geom" brepStepvClassifyGeomSpec)
    (hScanCx : Γ.Has "brep_stepv_scan_complex" brepStepvScanComplexSpec)
    (hGeomF : Γ.Has "brep_stepv_parse_geom_fields" brepStepvParseGeomFieldsSpec)
    (hTopoF : Γ.Has "brep_stepv_parse_topo_fields" brepStepvParseTopoFieldsSpec)
    (hRootF : Γ.Has "brep_stepv_parse_root_fields" brepStepvParseRootFieldsSpec) :
    ∀ xs m Q X, brepStepvPass1IndexSpec xs m Q X →
      Func.wp Γ brep_stepv_pass1_index.body xs m Q X := by
  dsimp [brep_stepv_pass1_index]
  rintro ⟨descPtr, posBv, ⟨⟩⟩ m Q X
    ⟨bufPtr, slotsPtr, raw, ms, flags, errCode, ws, R, hPosLe, hMs2, hm, hQ⟩
  have ⟨hMax, hMsMax, hWsLen, _, _⟩ := stepv_state_props hm
  have hLt64 := bv64_maxLen_lt_p1
  have hMsLt64 := bv64_maxSlots_lt_p1
  have hLenEq : (BitVec.ofNat 64 raw.length).toNat = raw.length := bv64_ofNat_toNat_sv (by omega)
  have hMsEq : (BitVec.ofNat 64 ms).toNat = ms := bv64_ofNat_toNat_sv (by omega)
  unfold Func.wp brep_stepv_pass1_index_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_buf hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_len hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_slots hm; sym => fsteps_nogrp; ftactic =>
  apply wp_load_desc_ms hm; sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ ms ∧ ∃ ws0 : List (BitVec 32),
        (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws0 ⋆ R) ml ∧
        ∀ j, j < i.toNat → slotKind ws0 j = 0 ∧ slotAux1 ws0 j = 0)
    (μ := fun (i, ()) => ms - i.toNat)
  · fjump
    exact ⟨Nat.zero_le _, ⟨ws, hm, fun j hj => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩⟩
  · rename_i hM1 hiLe ws0 hm0 hZero
    have ⟨_, _, hWs0Len, _, _⟩ := stepv_state_props hm0
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiLt : i.toNat < ms := by omega
        apply wp_store_slot0_imm hm0 hiLt; intro hm1; sym => fsteps_nogrp; ftactic =>
        apply wp_store_slot_imm (f := 6) hm1 hiLt (by decide); intro hm2
        sym => fsteps_nogrp; ftactic =>
        apply wp_store_slot_imm (f := 7) hm2 hiLt (by decide); intro hm3
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hi1 := bv64_add1_p1 (x := i) (by omega)
            change ms - (i + 1).toNat < ms - i.toNat; omega
          · ftactic =>
            have hi1 := bv64_add1_p1 (x := i) (by omega)
            have hz := stepv_zero_slot_pres hWs0Len hiLt hZero
            exact ⟨by omega, ⟨_, hm3, fun j hj => hz.2 j (by omega)⟩⟩
      · ftactic =>
        have hInv0 : Pass1SlotsInv raw ms 0#64 0#64 0#64 ws0 :=
          pass1SlotsInv_init hWs0Len (fun j hj => hZero j (by omega))
        clear hM1 hiLe hZero hWs0Len hWsLen hm hMs2
        sym => fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (p, hApd, hSdr, hAbsr, dn, ()) ml =>
            p.toNat ≤ raw.length ∧ (dn = 0 ∨ dn = 1) ∧
            ∃ ws1 : List (BitVec 32),
              (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws1 ⋆ R) ml ∧
              Pass1SlotsInv raw ms hApd hSdr hAbsr ws1)
          (μ := fun (p, _, _, _, dn, ()) =>
            (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
        · fjump; exact ⟨hPosLe, Or.inl rfl, ⟨ws0, hm0, hInv0⟩⟩
        · rename_i hM2 hpLe hDn ws1 hm1 hInv1
          clear hPosLe hInv0 hm0
          have hWs1Len : ws1.length = 8 * ms := (stepv_state_props hm1).2.2.1
          obtain ⟨RBuf1, hBufR1⟩ := stepv_state_as_buf hm1
          have hFail : ∀ {ml : Mem 64} (errV rcV : BitVec 64), (rcV = 5#64 ∨ rcV = 6#64) →
              (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errV.toNat ws1 ⋆ R)
                (storeMem ml i64 (descPtr + 40#64) errV) →
              Q (rcV, ()) (storeMem ml i64 (descPtr + 40#64) errV) := fun errV rcV hrc hm' =>
            hQ rcV errV.toNat ws1 _ (Or.inr hrc)
              (fun h1 => by rcases hrc with rfl | rfl <;> cases h1) hm'
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hdn0 : dn = 0 := by assumption
              apply wp_call_stepv_skip_ws (posBv := p) hSkipWs hLenEq (Or.inr hpLe) hBufR1
              intro p1 hp1
              sym =>
                fsteps
                · ftactic => exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                · ftactic => exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                · ftactic =>
                  rcases hp1 with hE | ⟨hGe1, hLe1, _⟩
                  · exact absurd hE (by assumption)
                  · have hp1Lt : p1.toNat < raw.length := by omega
                    apply wp_load8_buf (stepv_state_buf hm1) hp1Lt
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        dsimp only
                        apply wp_pass1_endsec_branch hSkipWs hChunk hMax hLenEq hm1
                          (fun errV => hFail errV 6#64 (Or.inr rfl))
                        intro e5 he5Eq
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            change (raw.length - e5.toNat) * 2 +
                              (if (1 : BitVec 64) = 0 then 1 else 0) < _
                            rw [he5Eq, hdn0]; simp
                          · ftactic =>
                            exact ⟨by omega, Or.inr rfl, ⟨ws1, hm1, hInv1⟩⟩
                      · ftactic =>
                        have hp11 := bv64_add1_p1 (x := p1) (by omega)
                        apply wp_call_stepv_u64_end (posBv := p1 + 1) hU64End hLenEq hBufR1
                        intro idEn hidEn
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                          · ftactic =>
                            rcases hidEn with hE | ⟨hGtId, hLeId, _⟩
                            · exact absurd hE (by assumption)
                            · apply wp_call_stepv_u64_val (stBv := p1 + 1) (enBv := idEn)
                                hU64Val (by omega) hLeId hBufR1; intro idBv
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                                · ftactic =>
                                  apply wp_store_err_var hm1; intro hmE
                                  sym => fsteps_nogrp; ftactic =>
                                    exact hFail _ 5#64 (Or.inl rfl) hmE
                                · ftactic =>
                                  have hidPos : 1 ≤ idBv.toNat := by
                                    have hne : idBv ≠ 0 := by assumption
                                    exact Nat.pos_of_ne_zero fun h0 =>
                                      hne (BitVec.eq_of_toNat_eq h0)
                                  have hidLt : idBv.toNat < ms := by omega
                                  apply wp_load_slot0 hm1 hidLt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      exact wp_err_ret_imm hm1
                                        (hFail _ 6#64 (Or.inr rfl))
                                    · ftactic =>
                                      have hSlot0 : slotKind ws1 idBv.toNat = 0 := by
                                        have h : ws1.getD (8 * idBv.toNat) 0#32 = 0 :=
                                          by assumption
                                        unfold slotKind; rw [h]; rfl
                                      apply wp_call_stepv_skip_ws (posBv := idEn)
                                        hSkipWs hLenEq (Or.inr hLeId) hBufR1
                                      intro q1 hq1
                                      apply wp_call_stepv_match_chunk (posBv := q1)
                                        hChunk hLenEq hBufR1; intro q2 hq2
                                      apply wp_call_stepv_skip_ws (posBv := q2)
                                        hSkipWs hLenEq (stepv_in_of_chunk_f hMax hq2)
                                        hBufR1; intro bSt hbSt
                                      apply wp_join_group (ts := [])
                                        (P := fun () mle =>
                                          (StepVStateAt descPtr bufPtr slotsPtr raw ms
                                            flags errCode ws1 ⋆ R) mle)
                                      · intro _ _ mle hmle; try dsimp only [Blocks.get]
                                        sym => fsteps_nogrp; ftactic =>
                                        exact wp_err_ret_imm hmle
                                          (hFail _ 6#64 (Or.inr rfl))
                                      · intro _ _
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact hm1
                                          · ftactic => exact hm1
                                          · ftactic =>
                                            rcases hbSt with hE | ⟨hGeB, hLeB, _⟩
                                            · exact absurd hE (by assumption)
                                            · have hbStLt : bSt.toNat < raw.length :=
                                                by omega
                                              have hBstGt : p.toNat < bSt.toNat :=
                                                pass1_bst_gt_of_chunk hMax hGe1 hp1Lt
                                                  (by rw [hp11] at hGtId; exact hGtId)
                                                  hq1 (by dsimp only [Arg.val] at hq2
                                                          exact hq2)
                                                  hGeB hbStLt
                                              clear hq1 hq2 hGeB hLeB hGtId hLeId hp11
                                                hGe1 hLe1
                                              apply wp_join_group (ts := [i64, i64])
                                                (P := fun (pEnd, kd, ()) mlb =>
                                                  bSt.toNat < pEnd.toNat ∧
                                                  pEnd.toNat ≤ raw.length ∧
                                                  1 ≤ kd.toNat ∧
                                                  kd.toNat ≤ stepKCtx3d ∧
                                                  ∃ wsB : List (BitVec 32),
                                                    (StepVStateAt descPtr bufPtr
                                                      slotsPtr raw ms flags errCode
                                                      wsB ⋆ R) mlb ∧
                                                    wsB.length = 8 * ms ∧
                                                    slotKind wsB idBv.toNat = 0 ∧
                                                    Pass1SlotsInv raw ms hApd hSdr
                                                      hAbsr wsB ∧
                                                    SlotCoreFieldsOk raw.length ms
                                                      kd.toNat idBv.toNat wsB ∧
                                                    (raw.getD bSt.toNat 0 = 40 →
                                                      StepVComplexSortedRange raw
                                                        bSt.toNat pEnd.toNat))
                                              · rintro _ ⟨pEnd, kd, ⟨⟩⟩ mlb
                                                  ⟨hGtE, hLeE, hk1, hkLe, wsB, hmB,
                                                   hWsBLen, hEmptyB, hInvB, hCoreB,
                                                   hCxNew⟩
                                                try dsimp only [Blocks.get]
                                                clear hSlot0 hInv1 hFail hWs1Len hBufR1
                                                apply wp_pass1_commit_tail
                                                  (hSkipWs := hSkipWs) hMax hLenEq
                                                  hidPos hidLt hGtE hLeE hkLe hWsBLen
                                                  hEmptyB hInvB hCoreB hCxNew hmB
                                                  (fun _ hmE => hQ 6#64 _ wsB _
                                                    (Or.inr (Or.inr rfl))
                                                    (fun h => by cases h) hmE)
                                                intro pSemi hApd' hSdr' hAbsr' wsC mC
                                                  hGeS hpSLt hmC hInvC
                                                have hPS1 := bv64_add1_p1
                                                  (x := pSemi) (by omega)
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    change (raw.length -
                                                      (pSemi + 1).toNat) * 2 + _ < _
                                                    rw [hPS1, hdn0]; simp; omega
                                                  · ftactic =>
                                                    exact ⟨by omega, hDn,
                                                      ⟨wsC, hmC, hInvC⟩⟩
                                              · intro J_after hJ_after
                                                sym => fsteps_nogrp; ftactic =>
                                                apply wp_load8_buf
                                                  (stepv_state_buf hm1) hbStLt
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    apply wp_load_desc_flags hm1
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_call_stepv_scan_complex
                                                      (posBv := bSt) hScanCx hLenEq
                                                      hBufR1
                                                    intro cx hcx
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                        exact wp_err_ret_imm hm1
                                                          (hFail _ 6#64
                                                            (Or.inr rfl))
                                                      · ftactic =>
                                                        rcases hcx with h0 |
                                                          ⟨hGtCx, hLeCx, hKCx,
                                                           hCxOk⟩
                                                        · exact absurd h0
                                                            (by assumption)
                                                        · have hP :=
                                                            stepv_complex_kind_props
                                                              (len := raw.length)
                                                              (ms := ms)
                                                              (id := idBv.toNat)
                                                              (ws := ws1) hKCx
                                                          exact ⟨hGtCx, hLeCx,
                                                            hP.1, hP.2.1,
                                                            ⟨ws1, hm1, hWs1Len,
                                                             hSlot0, hInv1,
                                                             hP.2.2,
                                                             fun _ => hCxOk⟩⟩
                                                  · ftactic =>
                                                    have hNot40 :=
                                                      stepv_not40_of_load hbStLt
                                                        (by assumption)
                                                    apply wp_call_stepv_kw_end
                                                      (posBv := bSt) hKwEnd hLenEq
                                                      hBufR1
                                                    intro kwEn hkwEn
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                        exact wp_err_ret_imm hm1
                                                          (hFail _ 6#64
                                                            (Or.inr rfl))
                                                      · ftactic =>
                                                        rcases hkwEn with hE |
                                                          ⟨hGtKw, hLeKw⟩
                                                        · exact absurd hE
                                                            (by assumption)
                                                        · try dsimp only
                                                          apply wp_pass1_simple_body
                                                            hSkipWs hSkipPar
                                                            hClsTopo hClsGeom
                                                            hGeomF hTopoF hRootF
                                                            hMax hLenEq hidLt
                                                            hGtKw hLeKw hSlot0
                                                            hInv1 hm1
                                                            (fun _ wsE _ hmE =>
                                                              hQ 6#64 _ wsE _
                                                                (Or.inr
                                                                  (Or.inr rfl))
                                                                (fun h => by
                                                                  cases h) hmE)
                                                          intro argEn kd wsR mR
                                                            hGtA hLeA hk1 hkLe
                                                            hRLen hEmptyR hInvR
                                                            hCoreR hmR
                                                          exact hJ_after
                                                            (argEn, kd, ()) mR
                                                            ⟨hGtA, hLeA, hk1,
                                                             hkLe, wsR, hmR,
                                                             hRLen, hEmptyR,
                                                             hInvR, hCoreR,
                                                             fun h40 =>
                                                               absurd h40 hNot40⟩
            · ftactic =>
              sym =>
                fsteps
                · ftactic => exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                · ftactic => exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                · ftactic => exact wp_err_ret_imm hm1 (hFail _ 6#64 (Or.inr rfl))
                · ftactic =>
                  exact hQ 1#64 errCode ws1 _ (Or.inl rfl)
                    (fun _ => ⟨⟨hInv1.1, hInv1.2.1 (by assumption),
                      hInv1.2.2.1 (by assumption), hInv1.2.2.2.1 (by assumption),
                      hInv1.2.2.2.2.1⟩, hInv1.2.2.2.2.2⟩) hm1

#assert_std3 wp_cmp_eq_jnz
#assert_std3 wp_err_ret_imm
#assert_std3 wp_call_stepv_pass1_index
#assert_std3 brep_stepv_pass1_index_wp

end LeanQbe.T.Examples.BRep.Proofs
