/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Spec
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.C0Step

/-!
# `Bitblast.PropSls.Proofs1`: WP Proofs for `PropSls.Host` Helpers, Validator & `BVM1` Loader

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`) for:
`ev_rd32`, `ev_mask64`, `ev_rotl64`, `ev_rotr64`, `ev_ashr64`, `ev_rev64`, `ev_clz64`,
`ev_cpop64`, `ev_validate_node`, `ev_validate_bvp1`, `ev_load_bvm1`, `ev_bv_bin`, `ev_bv_un`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

/-! ## 1. Internal Specs for `PropSls.Host` Helpers -/

public section

@[expose] def evMask64Spec : Spec [i32] [i64] :=
  fun ⟨w, ⟨⟩⟩ mem Q _ => Q (mask64 w.toNat, ()) mem

@[expose] def evRotl64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotl64 x w.toNat n.toNat, ()) mem

@[expose] def evRotr64Spec : Spec [i64, i32, i32] [i64] :=
  fun ⟨x, w, n, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRotr64 x w.toNat n.toNat, ()) mem

@[expose] def evAshr64Spec : Spec [i64, i32, i64] [i64] :=
  fun ⟨x, w, s, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evAshr64 x w.toNat s.toNat, ()) mem

@[expose] def evRev64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evRev64 x w.toNat, ()) mem

@[expose] def evClz64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evClz64 x w.toNat, ()) mem

@[expose] def evCpop64Spec : Spec [i64, i32] [i64] :=
  fun ⟨x, w, ⟨⟩⟩ mem Q _ => w.toNat ≤ 64 ∧ Q (evCpop64 x w.toNat, ()) mem

@[expose] def evValidateBvp1Spec : Spec [i64, i64] [Ty.bool] :=
  fun ⟨progPtr, progLen, ⟨⟩⟩ mem Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      (bytes progPtr bs ⋆ R) mem ∧
      progLen.toNat = bs.length ∧
      bs.length < 2 ^ 40 ∧
      ∀ b : Bool, (b = true → ValidBvp1W64 bs) → Q (b, ()) mem

@[expose] def evLoadBvm1Spec : Spec [i64, i32, i64, i64, i64] [Ty.bool] :=
  fun ⟨progPtr, nVars, modelPtr, modelLen, varValsPtr, ⟨⟩⟩ mem Q _ =>
    ∃ (progBs modelBs : List UInt8) (vs0 : List (BitVec 64)) (R : Mem 64 → Prop),
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) varValsPtr vs0 ⋆ R) mem ∧
      ValidBvp1W64 progBs ∧
      nVars.toNat = u32At progBs 2 ∧
      modelLen.toNat = modelBs.length ∧
      modelBs.length < 2 ^ 40 ∧
      progBs.length < 2 ^ 40 ∧
      vs0.length = nVars.toNat ∧
      ∀ (ok : Bool) (vs' : List (BitVec 64)) (mem' : Mem 64),
        vs'.length = vs0.length →
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆
          array (t := i64) varValsPtr vs' ⋆ R) mem' →
        (ok = true → VarValsConsistent progBs vs') →
        Q (ok, ()) mem'

@[expose] def evBvBinSpec : Spec [i32, i32, i64, i64] [i64] :=
  fun ⟨op, w, va, vb, ⟨⟩⟩ mem Q _ =>
    w.toNat ≤ 64 ∧ opAnd ≤ op.toNat ∧ op.toNat ≤ opUmod ∧
    (op.toNat = opAnd → Q ((va &&& vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opOr → Q ((va ||| vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opXor → Q ((va ^^^ vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opAdd → Q ((va + vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opMul → Q ((va * vb) &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opUdiv →
      let m := mask64 w.toNat
      let a := va &&& m; let b := vb &&& m
      Q (if b == 0#64 then 0#64 else a / b, ()) mem) ∧
    (op.toNat = opUmod →
      let m := mask64 w.toNat
      let a := va &&& m; let b := vb &&& m
      Q (if b == 0#64 then a else a % b, ()) mem)

@[expose] def evBvUnSpec : Spec [i32, i32, i64, i32] [i64] :=
  fun ⟨op, w, va, arg, ⟨⟩⟩ mem Q _ =>
    w.toNat ≤ 64 ∧ opNot ≤ op.toNat ∧ op.toNat ≤ opCpop ∧
    (op.toNat = opNot → Q (~~~va &&& mask64 w.toNat, ()) mem) ∧
    (op.toNat = opRotL → Q (evRotl64 va w.toNat arg.toNat, ()) mem) ∧
    (op.toNat = opRotR → Q (evRotr64 va w.toNat arg.toNat, ()) mem) ∧
    (op.toNat = opAshrC → Q (evAshr64 va w.toNat arg.toNat, ()) mem) ∧
    (op.toNat = opReverse → Q (evRev64 va w.toNat, ()) mem) ∧
    (op.toNat = opClz → Q (evClz64 va w.toNat, ()) mem) ∧
    (op.toNat = opCpop → Q (evCpop64 va w.toNat, ()) mem)

end

/-! ## 2. Pure Arithmetic & Byte Helpers -/

private theorem nat_or_shl (x y k : Nat) (hx : x < 2 ^ k) :
    x ||| (y <<< k) = x + y * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬ (k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hmul : y * 2 ^ k = y * 2 ^ (k - i) * 2 ^ i := by rw [hpow]; ac_rfl
    have hx1 : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + y * 2 ^ (k - i) := by
      rw [hmul]; exact Nat.add_mul_div_right x (y * 2 ^ (k - i)) (Nat.two_pow_pos i)
    have hk_sub : k - i = (k - i - 1) + 1 := by omega
    have hdiv2 : (x / 2 ^ i + y * 2 ^ (k - i)) % 2 = (x / 2 ^ i) % 2 := by
      rw [hk_sub, Nat.pow_succ, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
      hx1, hdiv2]
  · have hge : k ≤ i := by omega
    have hx_div : x / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have htot_div : (x + y * 2 ^ k) / 2 ^ i = y / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right x y (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [hge, decide_true, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.and_comm 1, Nat.and_one_is_mod, hx_div, Nat.zero_mod, bne_self_eq_false, Bool.false_or,
      htot_div]

public theorem bv32_u32At_toNat (bs : List UInt8) (idx : Nat) :
    (BitVec.ofNat 32 (u32At bs idx)).toNat = u32At bs idx := by
  have hlt : u32At bs idx < 2 ^ 32 := by simpa [u32Bound] using u32At_lt bs idx
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

public theorem ofInt8_ofBytes_take1 (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop k bs))) =
      BitVec.ofNat 8 (bs[k]'hk).toNat := by
  rw [List.drop_eq_getElem_cons hk]
  simp only [List.take_succ_cons, List.take_zero]
  apply BitVec.eq_of_toNat_eq
  simp [Int.ofBytes]

private theorem u32OfBytesLE_pack (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 8 b0.toNat).setWidth 32 |||
      ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)) |||
      ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)) |||
      ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)) =
      BitVec.ofNat 32 (u32OfBytesLE b0 b1 b2 b3) := by
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt
  have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hsh8 : ((BitVec.ofNat 8 b1.toNat).setWidth 32 <<< (8 : Nat)).toNat = b1.toNat <<< 8 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 32)]
  have hsh16 : ((BitVec.ofNat 8 b2.toNat).setWidth 32 <<< (16 : Nat)).toNat = b2.toNat <<< 16 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b2.toNat * 2 ^ 16 < 2 ^ 32)]
  have hsh24 : ((BitVec.ofNat 8 b3.toNat).setWidth 32 <<< (24 : Nat)).toNat = b3.toNat <<< 24 := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : b3.toNat * 2 ^ 24 < 2 ^ 32)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_or, hsh8, hsh16, hsh24]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 8),
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32)]
  rw [nat_or_shl b0.toNat b1.toNat 8 (by omega),
    nat_or_shl _ b2.toNat 16 (by omega),
    nat_or_shl _ b3.toNat 24 (by omega)]
  unfold u32OfBytesLE
  have hlt32 : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt32]; omega

/-! ## 3. WP Proofs for `ev_rd32`, `ev_mask64`, `ev_rotl64` .. `ev_cpop64` -/

public theorem ev_rd32_wp (Γ : Env) :
    ∀ xs m Q X, evRd32Spec xs m Q X → Func.wp Γ ev_rd32_body xs m Q X := by
  rintro ⟨ptr, idx, ⟨⟩⟩ mem Q X ⟨bs, R, hm, hfit, hlen, hQ⟩
  unfold Func.wp ev_rd32_body
  have hsh : (idx <<< (2 : Nat)).toNat = 4 * idx.toNat := by
    rw [BitVec.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i ld0 ld1 ld2 ld3
      have hk0 : (idx <<< (2 : Nat)).toNat < bs.length := by omega
      have hk1 : (idx <<< (2 : Nat)).toNat + 1 < bs.length := by omega
      have hk2 : (idx <<< (2 : Nat)).toNat + 2 < bs.length := by omega
      have hk3 : (idx <<< (2 : Nat)).toNat + 3 < bs.length := by omega
      have hb0 : ld0 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat]'hk0).toNat :=
        ofInt8_ofBytes_take1 bs _ hk0
      have hb1 : ld1 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1).toNat :=
        ofInt8_ofBytes_take1 bs _ hk1
      have hb2 : ld2 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2).toNat :=
        ofInt8_ofBytes_take1 bs _ hk2
      have hb3 : ld3 = BitVec.ofNat 8 (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3).toNat :=
        ofInt8_ofBytes_take1 bs _ hk3
      rw [hb0, hb1, hb2, hb3]
      have hpack := u32OfBytesLE_pack (bs[(idx <<< (2 : Nat)).toNat]'hk0)
        (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1) (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2)
        (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3)
      have hgetD : u32At bs idx.toNat =
          u32OfBytesLE (bs[(idx <<< (2 : Nat)).toNat]'hk0)
            (bs[(idx <<< (2 : Nat)).toNat + 1]'hk1)
            (bs[(idx <<< (2 : Nat)).toNat + 2]'hk2)
            (bs[(idx <<< (2 : Nat)).toNat + 3]'hk3) := by
        unfold u32At
        simp [List.getD_eq_getElem?_getD, hsh,
          show 4 * idx.toNat < bs.length by omega,
          show 4 * idx.toNat + 1 < bs.length by omega,
          show 4 * idx.toNat + 2 < bs.length by omega,
          show 4 * idx.toNat + 3 < bs.length by omega]
      rw [hgetD] at hQ
      change Q ((BitVec.ofNat 8 _).setWidth 32 |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (8 : Nat)) |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (16 : Nat)) |||
        ((BitVec.ofNat 8 _).setWidth 32 <<< (24 : Nat)), ()) mem
      rw [hpack]
      exact hQ

public theorem ev_mask64_wp (Γ : Env) :
    ∀ xs m Q X, evMask64Spec xs m Q X → Func.wp Γ ev_mask64_body xs m Q X := by
  rintro ⟨w, ⟨⟩⟩ mem Q X hQ
  dsimp only [evMask64Spec] at hQ
  unfold Func.wp ev_mask64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [mask64, hw0] using hQ
    · tactic =>
        have hw64 : 64 ≤ w.toNat := by bv_omega
        have hne : w.toNat ≠ 0 := by omega
        simpa [mask64, hne, hw64] using hQ
    · tactic =>
        have hne : w.toNat ≠ 0 := by bv_omega
        have hlt : ¬ (64 ≤ w.toNat) := by bv_omega
        have hmod : w.toNat % 64 = w.toNat := Nat.mod_eq_of_lt (by omega)
        simpa [mask64, hne, hlt, hmod] using hQ

public theorem ev_rotl64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evRotl64Spec xs m Q X → Func.wp Γ ev_rotl64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_rotl64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evRotl64, hw0] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [evMask64Spec]
        sym =>
          fsteps
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hr0 : n.toNat % w.toNat = 0 := by
                have h : n % w = 0#32 := by assumption
                have := congrArg BitVec.toNat h; rw [hmod] at this; exact this
              simpa [evRotl64, hwne, hr0] using hQ
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hrne : n.toNat % w.toNat ≠ 0 := by
                intro hz; apply ‹n % w ≠ 0#32›; apply BitVec.eq_of_toNat_eq; rw [hmod]; exact hz
              have hlt : n.toNat % w.toNat < w.toNat := Nat.mod_lt _ (by omega)
              have hmod64a : (BitVec.setWidth 64 (n % w)).toNat % 64 = n.toNat % w.toNat := by
                rw [BitVec.toNat_setWidth, hmod, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hmod64b : (BitVec.setWidth 64 (w - n % w)).toNat % 64 =
                  w.toNat - n.toNat % w.toNat := by
                have hsub : (w - n % w).toNat = w.toNat - n.toNat % w.toNat := by
                  rw [BitVec.toNat_sub, hmod]; omega
                rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              rw [hmod64a, hmod64b]
              simpa [evRotl64, hwne, hrne] using hQ

public theorem ev_rotr64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evRotr64Spec xs m Q X → Func.wp Γ ev_rotr64_body xs m Q X := by
  rintro ⟨x, w, n, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_rotr64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evRotr64, hw0] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [evMask64Spec]
        sym =>
          fsteps
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hr0 : n.toNat % w.toNat = 0 := by
                have h : n % w = 0#32 := by assumption
                have := congrArg BitVec.toNat h; rw [hmod] at this; exact this
              simpa [evRotr64, hwne, hr0] using hQ
          · tactic =>
              have hmod : (n % w).toNat = n.toNat % w.toNat := BitVec.toNat_umod
              have hrne : n.toNat % w.toNat ≠ 0 := by
                intro hz; apply ‹n % w ≠ 0#32›; apply BitVec.eq_of_toNat_eq; rw [hmod]; exact hz
              have hlt : n.toNat % w.toNat < w.toNat := Nat.mod_lt _ (by omega)
              have hmod64a : (BitVec.setWidth 64 (n % w)).toNat % 64 = n.toNat % w.toNat := by
                rw [BitVec.toNat_setWidth, hmod, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              have hmod64b : (BitVec.setWidth 64 (w - n % w)).toNat % 64 =
                  w.toNat - n.toNat % w.toNat := by
                have hsub : (w - n % w).toNat = w.toNat - n.toNat % w.toNat := by
                  rw [BitVec.toNat_sub, hmod]; omega
                rw [BitVec.toNat_setWidth, hsub, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
              rw [hmod64a, hmod64b]
              simpa [evRotr64, hwne, hrne] using hQ

public theorem ev_ashr64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evAshr64Spec xs m Q X → Func.wp Γ ev_ashr64_body xs m Q X := by
  rintro ⟨x, w, s, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_ashr64_body
  sym =>
    fsteps
    · tactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evAshr64, hw0] using hQ
    · tactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [evMask64Spec]
        have hwm1 : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + w.toNat) % 2 ^ 32 % 2 ^ 64 % 64 =
            w.toNat - 1 := by
          have : (1 : BitVec 32).toNat = 1 := rfl; omega
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hge : w.toNat ≤ s.toNat := by bv_omega
              sym =>
                fsteps
                · tactic =>
                    rename_i hc
                    rw [hwm1] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hc
                    simpa [evAshr64, hwne, hge, hc'] using hQ
                · tactic =>
                    rename_i hc
                    rw [hwm1] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 = 0#64 := hc
                    simpa [evAshr64, hwne, hge, hc'] using hQ
          · ftactic =>
              have hlt : ¬ (w.toNat ≤ s.toNat) := by bv_omega
              have hs64 : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt (by omega)
              refine wp_join_state (ts := [i64]) (fun res' : BitVec 64 => (res', ()))
                (fun res' mJ => mJ = mem ∧ res' = evAshr64 x w.toNat s.toNat) ?_ ?_
              · intro _J res' mJ ⟨hmem, hres⟩
                subst hmem; subst hres
                sym => fsteps
              · intro J hJ
                sym =>
                  fsteps
                  · tactic =>
                      rename_i hc1 hc2
                      rw [hwm1] at hc2
                      have hc2' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 ≠ 0#64 := hc2
                      have hspos : 0 < s.toNat := by bv_omega
                      have hsub64 : (BitVec.setWidth 64 w - s).toNat % 64 = w.toNat - s.toNat := by
                        bv_omega
                      rw [hs64, hsub64]
                      refine ⟨rfl, ?_⟩
                      simp [evAshr64, hwne, hlt, hspos, hc2']
                  · tactic =>
                      have hsz : s.toNat = 0 := by bv_omega
                      rw [hs64]
                      refine ⟨rfl, ?_⟩
                      simp [evAshr64, hwne, hsz]
                  · tactic =>
                      have hc1' : (x &&& mask64 w.toNat) >>> (w.toNat - 1) &&& 1#64 = 0#64 := by
                        rw [← hwm1]; assumption
                      rw [hs64]
                      refine ⟨rfl, ?_⟩
                      simp [evAshr64, hwne, hlt, hc1']

public theorem ev_rev64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evRev64Spec xs m Q X → Func.wp Γ ev_rev64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_rev64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [evMask64Spec]
      let v := x &&& mask64 w.toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i32])
            (fun (r, i, ()) ml =>
              ml = mem ∧ i.toNat ≤ w.toNat ∧
              evRev64Aux v w.toNat (w.toNat - i.toNat) r = evRev64 x w.toNat)
            (fun (_, i, ()) _ => w.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (r, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, Nat.zero_le _, by simp [evRev64, v]⟩
          · rcases hi with ⟨rfl, hle, heq⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hilt : i.toNat < w.toNat := by bv_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  refine wp_join_state (ts := [i64]) (fun r' : BitVec 64 => (r', ()))
                    (fun r' mJ => mJ = ml ∧
                      evRev64Aux v w.toNat (w.toNat - (i.toNat + 1)) r' = evRev64 x w.toNat) ?_ ?_
                  · intro _J r' mJ ⟨rfl, hreq⟩
                    sym =>
                      fsteps
                      · tactic => rw [hi1]; omega
                      · tactic => exact ⟨rfl, by rw [hi1]; omega, by rw [hi1]; exact hreq⟩
                  · intro J hJ
                    have hi64 : i.toNat % 2 ^ 64 % 64 = i.toNat := by omega
                    sym =>
                      fsteps
                      · tactic =>
                          rename_i hc
                          rw [hi64] at hc
                          have hc' : (x &&& mask64 w.toNat) >>> i.toNat &&& 1#64 ≠ 0#64 := hc
                          have hrem : w.toNat - i.toNat = (w.toNat - (i.toNat + 1)) + 1 := by omega
                          have hsub1 : w.toNat - ((w.toNat - (i.toNat + 1)) + 1) = i.toNat := by
                            omega
                          have h1sub : (BitVec.setWidth 64 (w - 1 - i)).toNat % 64 =
                              w.toNat - 1 - i.toNat := by bv_omega
                          rw [h1sub]
                          refine ⟨rfl, ?_⟩
                          rw [hrem] at heq
                          conv at heq => lhs; unfold evRev64Aux
                          dsimp only at heq
                          rw [hsub1] at heq
                          simpa [v, hc'] using heq
                      · tactic =>
                          rename_i hc
                          rw [hi64] at hc
                          have hc' : (x &&& mask64 w.toNat) >>> i.toNat &&& 1#64 = 0#64 := hc
                          have hrem : w.toNat - i.toNat = (w.toNat - (i.toNat + 1)) + 1 := by omega
                          have hsub1 : w.toNat - ((w.toNat - (i.toNat + 1)) + 1) = i.toNat := by
                            omega
                          refine ⟨rfl, ?_⟩
                          rw [hrem] at heq
                          conv at heq => lhs; unfold evRev64Aux
                          dsimp only at heq
                          rw [hsub1] at heq
                          simpa [v, hc'] using heq
              · ftactic =>
                  have hdone : i.toNat = w.toNat := by bv_omega
                  rw [hdone, Nat.sub_self] at heq
                  simp only [evRev64Aux] at heq
                  rwa [heq]

public theorem ev_clz64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evClz64Spec xs m Q X → Func.wp Γ ev_clz64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_clz64_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hw0 : w.toNat = 0 := by bv_omega
        simpa [evClz64, hw0] using hQ
    · ftactic =>
        have hwne : w.toNat ≠ 0 := by bv_omega
        refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
        dsimp only [evMask64Spec]
        let v := x &&& mask64 w.toNat
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_loop_inv (ts := [i64, i32])
              (fun (c, bit, ()) ml =>
                ml = mem ∧ bit.toNat ≤ w.toNat ∧ c.toNat + bit.toNat = w.toNat ∧
                evClz64Aux v bit.toNat c.toNat = evClz64Aux v w.toNat 0)
              (fun (_, bit, ()) _ => bit.toNat)
              (fun J hJ => ?_) (fun J (c, bit, ()) ml hi ih => ?_)
            · sym =>
                fsteps
                tactic => exact ⟨rfl, Nat.le_refl _, by simp, rfl⟩
            · rcases hi with ⟨rfl, hle, hsum, heq⟩
              sym =>
                fsteps
                · tactic =>
                    rename_i hc
                    have hpos : 0 < bit.toNat := by bv_omega
                    have hbm64 : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + bit.toNat) % 2 ^ 32 %
                        2 ^ 64 % 64 = bit.toNat - 1 := by
                      have : (1 : BitVec 32).toNat = 1 := rfl; omega
                    rw [hbm64] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (bit.toNat - 1) &&& 1#64 ≠ 0#64 := hc
                    have hbit : bit.toNat = (bit.toNat - 1) + 1 := by omega
                    have heq1 : evClz64Aux v ((bit.toNat - 1) + 1) c.toNat =
                        evClz64Aux v w.toNat 0 := by
                      rwa [← hbit]
                    conv at heq1 => lhs; unfold evClz64Aux
                    simp only [v, bne_iff_ne, ne_eq, hc', not_false_eq_true, ↓reduceIte] at heq1
                    have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = c := by
                      rw [← heq1]; exact BitVec.eq_of_toNat_eq (by simp)
                    simpa [evClz64, hwne, v, hc_eq] using hQ
                · tactic => bv_omega
                · tactic =>
                    rename_i hc
                    have hpos : 0 < bit.toNat := by bv_omega
                    have hbm1 : (bit - 1).toNat = bit.toNat - 1 := by bv_omega
                    have hbm64 : (2 ^ 32 - BitVec.toNat (1 : BitVec 32) + bit.toNat) % 2 ^ 32 %
                        2 ^ 64 % 64 = bit.toNat - 1 := by
                      have : (1 : BitVec 32).toNat = 1 := rfl; omega
                    rw [hbm64] at hc
                    have hc' : (x &&& mask64 w.toNat) >>> (bit.toNat - 1) &&& 1#64 = 0#64 := hc
                    have hc1 : (c + 1).toNat = c.toNat + 1 := by bv_omega
                    have hbit : bit.toNat = (bit.toNat - 1) + 1 := by omega
                    have heq1 : evClz64Aux v ((bit.toNat - 1) + 1) c.toNat =
                        evClz64Aux v w.toNat 0 := by
                      rwa [← hbit]
                    conv at heq1 => lhs; unfold evClz64Aux
                    simp only [v, bne_iff_ne, ne_eq, hc', not_true_eq_false, ↓reduceIte] at heq1
                    refine ⟨rfl, by rw [hbm1]; omega, by rw [hbm1, hc1]; omega, ?_⟩
                    rw [hbm1, hc1]; exact heq1
                · tactic =>
                    have hb0 : bit.toNat = 0 := by bv_omega
                    have heq1 : evClz64Aux v 0 c.toNat = evClz64Aux v w.toNat 0 := by
                      simpa [hb0] using heq
                    conv at heq1 => lhs; unfold evClz64Aux
                    have hc_eq : BitVec.ofNat 64 (evClz64Aux v w.toNat 0) = c := by
                      rw [← heq1]; exact BitVec.eq_of_toNat_eq (by simp)
                    simpa [evClz64, hwne, v, hc_eq] using hQ

private theorem evCpop64Aux_add (v : BitVec 64) :
    ∀ k c d, evCpop64Aux v k (c + d) = evCpop64Aux v k c + d
  | 0, _, _ => rfl
  | k + 1, c, d => by
    unfold evCpop64Aux
    have : c + d + (if (v >>> k &&& 1#64) != 0#64 then 1 else 0) =
        (c + (if (v >>> k &&& 1#64) != 0#64 then 1 else 0)) + d := by omega
    rw [this]; exact evCpop64Aux_add v k _ d

public theorem ev_cpop64_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evCpop64Spec xs m Q X → Func.wp Γ ev_cpop64_body xs m Q X := by
  rintro ⟨x, w, ⟨⟩⟩ mem Q X ⟨hw64, hQ⟩
  unfold Func.wp ev_cpop64_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [evMask64Spec]
      let v := x &&& mask64 w.toNat
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_loop_inv (ts := [i64, i32])
            (fun (c, i, ()) ml =>
              ml = mem ∧ i.toNat ≤ w.toNat ∧ c.toNat ≤ i.toNat ∧
              c.toNat = evCpop64Aux v i.toNat 0)
            (fun (_, i, ()) _ => w.toNat - i.toNat)
            (fun J hJ => ?_) (fun J (c, i, ()) ml hi ih => ?_)
          · sym =>
              fsteps
              tactic => exact ⟨rfl, Nat.zero_le _, Nat.le_refl _, rfl⟩
          · rcases hi with ⟨rfl, hle, hcle, hceq⟩
            sym =>
              fsteps
              · tactic => bv_omega
              · tactic =>
                  have hilt : i.toNat < w.toNat := by bv_omega
                  have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                  have hi64 : (BitVec.setWidth 64 i).toNat % 64 = i.toNat := by bv_omega
                  have hbit : (v >>> i.toNat &&& 1#64).toNat =
                      if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0 := by
                    have hle1 : (v >>> i.toNat &&& 1#64).toNat ≤ 1 := by
                      rw [BitVec.toNat_and]; exact Nat.and_le_right
                    cases hne : ((v >>> i.toNat &&& 1#64) != 0#64)
                    · simp only [bne_eq_false_iff_eq] at hne; simp [hne]
                    · simp only [bne_iff_ne] at hne
                      have hne0 : (v >>> i.toNat &&& 1#64).toNat ≠ 0 :=
                        fun h => hne (BitVec.eq_of_toNat_eq h)
                      simp only [↓reduceIte]; omega
                  have hc1' : (c + ((x &&& mask64 w.toNat) >>>
                      ((BitVec.setWidth 64 i).toNat % 64) &&& 1)).toNat =
                      c.toNat + (if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0) := by
                    rw [hi64]; change (c + (v >>> i.toNat &&& 1#64)).toNat = _
                    rw [BitVec.toNat_add, hbit]; split <;> exact Nat.mod_eq_of_lt (by omega)
                  have hcle' : (c + ((x &&& mask64 w.toNat) >>>
                      ((BitVec.setWidth 64 i).toNat % 64) &&& 1)).toNat ≤
                      (i + 1).toNat := by
                    rw [hc1', hi1]; split <;> omega
                  refine ⟨rfl, by rw [hi1]; omega, hcle', ?_⟩
                  rw [hc1', hi1, evCpop64Aux, Nat.zero_add]
                  have hadd := evCpop64Aux_add v i.toNat 0
                    (if (v >>> i.toNat &&& 1#64) != 0#64 then 1 else 0)
                  rw [Nat.zero_add] at hadd
                  rw [hadd, hceq]
              · tactic =>
                  have hdone : i.toNat = w.toNat := by bv_omega
                  rw [hdone] at hceq
                  have hc_eq : BitVec.ofNat 64 (evCpop64Aux v w.toNat 0) = c := by
                    rw [← hceq]; exact BitVec.eq_of_toNat_eq (by simp)
                  simpa [evCpop64, v, hc_eq] using hQ

/-! ## 4. WP Proofs for `ev_bv_bin`, `ev_bv_un` -/

public theorem ev_bv_bin_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec) :
    ∀ xs m Q X, evBvBinSpec xs m Q X → Func.wp Γ ev_bv_bin_body xs m Q X := by
  rintro ⟨op, w, va, vb, ⟨⟩⟩ mem Q X ⟨_hw, hopLo, hopHi, hAnd, hOr, hXor, hAdd, hMul, hUdiv, hUmod⟩
  unfold Func.wp ev_bv_bin_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [evMask64Spec]
      sym =>
        fsteps
        · tactic => exact hAnd (by unfold opAnd; bv_omega)
        · tactic => exact hOr (by unfold opOr; bv_omega)
        · tactic => exact hXor (by unfold opXor; bv_omega)
        · tactic => exact hAdd (by unfold opAdd; bv_omega)
        · tactic => exact hMul (by unfold opMul; bv_omega)
        · tactic =>
            have h := hUdiv (by unfold opUdiv; bv_omega)
            dsimp only at h
            have hb0 : (vb &&& mask64 w.toNat) = 0#64 := by assumption
            simpa [hb0] using h
        · tactic =>
            have h := hUdiv (by unfold opUdiv; bv_omega)
            dsimp only at h
            have hbne : (vb &&& mask64 w.toNat) ≠ 0#64 := by assumption
            simpa [hbne] using h
        · tactic =>
            have h := hUmod (by unfold opAnd opUmod at *; bv_omega)
            dsimp only at h
            have hb0 : (vb &&& mask64 w.toNat) = 0#64 := by assumption
            simpa [hb0] using h
        · tactic =>
            have h := hUmod (by unfold opAnd opUmod at *; bv_omega)
            dsimp only at h
            have hbne : (vb &&& mask64 w.toNat) ≠ 0#64 := by assumption
            simpa [hbne] using h

public theorem ev_bv_un_wp (Γ : Env)
    (hMask : Γ.Has "ev_mask64" evMask64Spec)
    (hRotl : Γ.Has "ev_rotl64" evRotl64Spec)
    (hRotr : Γ.Has "ev_rotr64" evRotr64Spec)
    (hAshr : Γ.Has "ev_ashr64" evAshr64Spec)
    (hRev : Γ.Has "ev_rev64" evRev64Spec)
    (hClz : Γ.Has "ev_clz64" evClz64Spec)
    (hCpop : Γ.Has "ev_cpop64" evCpop64Spec) :
    ∀ xs m Q X, evBvUnSpec xs m Q X → Func.wp Γ ev_bv_un_body xs m Q X := by
  rintro ⟨op, w, va, arg, ⟨⟩⟩ mem Q X
    ⟨hw, hopLo, hopHi, hNot, hRotL, hRotR, hAshrC, hRev_, hClz_, hCpop_⟩
  unfold Func.wp ev_bv_un_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ (hMask (w, ()) mem _ X ?_)
      dsimp only [evMask64Spec]
      sym =>
        fsteps
        · tactic => exact hNot (by unfold opNot; bv_omega)
        · tactic =>
            refine wp_call_of_spec _ _ (hRotl (va, w, arg, ()) mem _ X
              ⟨hw, hRotL (by unfold opRotL; bv_omega)⟩)
        · tactic =>
            refine wp_call_of_spec _ _ (hRotr (va, w, arg, ()) mem _ X
              ⟨hw, hRotR (by unfold opRotR; bv_omega)⟩)
        · tactic =>
            refine wp_call_of_spec _ _ (hAshr (va, w, arg.setWidth 64, ()) mem _ X
              ⟨hw, by
                have harg : (arg.setWidth 64).toNat = arg.toNat := by
                  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : arg.toNat < 2 ^ 64)]
                have hq := hAshrC (by unfold opAshrC; bv_omega)
                rw [← harg] at hq; exact hq⟩)
        · tactic =>
            refine wp_call_of_spec _ _ (hRev (va, w, ()) mem _ X
              ⟨hw, hRev_ (by unfold opReverse; bv_omega)⟩)
        · tactic =>
            refine wp_call_of_spec _ _ (hClz (va, w, ()) mem _ X
              ⟨hw, hClz_ (by unfold opClz; bv_omega)⟩)
        · tactic =>
            refine wp_call_of_spec _ _ (hCpop (va, w, ()) mem _ X
              ⟨hw, hCpop_ (by unfold opNot opCpop at *; bv_omega)⟩)

end LeanQbe.T.Examples.Bitblast.PropSls
