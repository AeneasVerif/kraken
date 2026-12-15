/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ModProofsOps
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Modular Gate-Emitting Op WP Proofs (`Quartz.Backend.WordAigNative.ModProofsGates`)

Proves the separation-logic WP specifications for `mw_check_gate_lo` (`and`, `or`, `xor`, `add`,
`sub`, `mul`) and `mw_check_gate_hi` (`shl`, `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`), directly
reusing `WordAigNative.ProofsCore`'s already-proved `wa_check_*` specs on `CEC2` buffers!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Shared Gate-Op Spec, Micro-Kit, & Bridge Helpers (`addsub`/`mul`/`shift`/`eq`/`cmp`) -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a < c :=
  Nat.lt_of_lt_of_le h (d_true hd)
private theorem le_d {a b c : Nat} (hd : decide (a ≤ b) = true) (h : b ≤ c) : a ≤ c :=
  Nat.le_trans (d_true hd) h
private theorem u32_lt64 (a : UInt32) : a.toNat < 2 ^ 64 := Nat.lt_trans a.toNat_lt (by decide)
private theorem fit0 {off m len : Nat} (h : off + m ≤ len) (hd : decide (4 ≤ m) = true) :
    off + 4 ≤ len := Nat.le_trans (Nat.add_le_add_left (d_true hd) off) h
private theorem step_fit {off s j w len : Nat} (hj : j < w) (h : off + s * w ≤ len) :
    off + s * j + s ≤ len :=
  Nat.add_assoc off (s * j) s ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_succ s j ▸ Nat.mul_le_mul_left s hj) off) h
private theorem step_lt64 {off s j w len : Nat} (hs : 0 < s) (hj : j < w)
    (h : off + s * w ≤ len) (hl : len ≤ 2 ^ 64) : off + s * j < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hs) (Nat.le_trans (step_fit hj h) hl)
private theorem sec4_fit {b off w lim len : Nat} (ho : off + w ≤ lim) (hb : b + 4 * lim ≤ len) :
    b + 4 * off + 4 * w ≤ len := by
  rw [Nat.add_assoc, ← Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ho) b) hb
private theorem slot_lt_nSl {a b c d : Nat} (h1 : a < 1 + b) (h2 : c + 1 + b < d) : c + a < d :=
  Nat.lt_of_lt_of_le (Nat.add_assoc c 1 b ▸ Nat.add_lt_add_left h1 c) (Nat.le_of_lt h2)
private theorem mul_u32_le_lt64 (k : Nat) {a : Nat} (ha : a < 2 ^ 32)
    (hk : decide (k * 2 ^ 32 < 2 ^ 64) = true) : k * a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.le_of_lt ha)) (d_true hk)
private theorem add_mul_u32_lt64 (k : Nat) {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hk : decide (2 ^ 32 + k * 2 ^ 32 ≤ 2 ^ 64) = true) : a + k * b < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_left k (Nat.le_of_lt hb)))
    (d_true hk)
private theorem eq_of_ge_le2 {x a : Nat} (h1 : a ≤ x) (h2 : x ≤ a + 1) : x = a ∨ x = a + 1 :=
  if h : x = a then Or.inl h else Or.inr (Nat.le_antisymm h2 (Nat.lt_of_le_of_ne h1 (Ne.symm h)))
private theorem eq_of_ge_le3 {x a : Nat} (h1 : a ≤ x) (h2 : x ≤ a + 2) :
    x = a ∨ x = a + 1 ∨ x = a + 2 :=
  if h : x = a then Or.inl h else Or.inr (eq_of_ge_le2 (Nat.lt_of_le_of_ne h1 (Ne.symm h)) h2)
private theorem add4_eq (b x y : Nat) : b + 4 * x + 4 * y = b + 4 * (x + y) := by
  rw [Nat.add_assoc, ← Nat.mul_add]
private theorem add4_mul_eq (b x c y d : Nat) :
    b + 4 * x + (4 * c) * y + 4 * d = b + 4 * (x + (c * y + d)) := by
  rw [Nat.mul_assoc 4 c y, add4_eq, add4_eq]
private theorem add4_pack2 (b x y z : Nat) :
    b + 4 * x + 4 * y + 4 * z = b + 4 * (x + (y + z)) := by rw [add4_eq, add4_eq]
private theorem add4_pack3 (b x y z w : Nat) :
    b + 4 * x + 4 * y + 4 * z + 4 * w = b + 4 * (x + (y + z + w)) := by
  rw [add4_eq, add4_eq, add4_eq, ← Nat.add_assoc y]
private theorem add4_pack4 (b x y z w u : Nat) :
    b + 4 * x + 4 * y + 4 * z + 4 * w + 4 * u = b + 4 * (x + (y + z + w + u)) := by
  rw [add4_eq, add4_eq, add4_eq, add4_eq, ← Nat.add_assoc y, ← Nat.add_assoc (y + z)]
private theorem mul_base_eq (b x p k : Nat) :
    b + 4 * x + 12 * p + 48 * p * k = b + 4 * (x + (3 * p + 12 * p * k)) := by
  have h1 : 12 * p = 4 * (3 * p) := Nat.mul_assoc 4 3 p
  have h2 : 48 * p * k = 4 * (12 * p * k) := by rw [Nat.mul_assoc 4 12 p, Nat.mul_assoc]
  conv => lhs; rw [h2]; arg 1; rw [h1]
  rw [add4_pack2]
private theorem add4_join (b x a c : Nat) :
    b + 4 * (x + a) + 4 * c = b + 4 * (x + (a + c)) := by rw [add4_eq, Nat.add_assoc x]
private theorem mul_acc_eq (b x p k j : Nat) :
    b + 4 * x + 12 * p + 48 * p * k + 12 * p + 4 * j =
    b + 4 * (x + (3 * p + 12 * p * k + 3 * p + j)) := by
  rw [mul_base_eq]; conv => lhs; arg 1; arg 2; rw [Nat.mul_assoc 4 3 p]
  rw [add4_join, add4_join]
private theorem wp_load_u32_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a baseV : BitVec 64} {bs : List UInt8} {base lim : Nat} (off : Nat) {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = baseV + BitVec.ofNat 64 base)
    (hfit : base + lim ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hd : decide (off + 4 ≤ lim) = true)
    (hm : (Eq (bs.At baseV) ⋆ R) m) (hk : wp Γ Q X (k (rdU32At bs (base + off)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + OfNat.ofNat off)) k) m :=
  wp_load_u32_eq (by
    rw [ha, bv64_add_lit baseV base off (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (d_true hd)) base)
      (Nat.le_trans hfit hlen))])
    (Nat.add_assoc base off 4 ▸ Nat.le_trans (Nat.add_le_add_left (d_true hd) base) hfit) hlen hm hk
private theorem wp_load_u32_2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a baseV : BitVec 64} {bs : List UInt8} {base lim : Nat} {R : Mem 64 → Prop}
    {k : BitVec 32 → BitVec 32 → Expr Val Cont rs} (ha : a = baseV + BitVec.ofNat 64 base)
    (hfit : base + lim ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) (hd : decide (8 ≤ lim) = true)
    (hm : (Eq (bs.At baseV) ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At bs base).toBitVec (rdU32At bs (base + 4)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var a) fun v0 =>
      .let_ (Op.mk (.add i64) (.var a, .imm 4, ())) fun p4 =>
      .load i32 (.var p4.1) fun v1 => k v0 v1) m := by
  refine wp_load_u32_eq ha (fit0 hfit (decide_eq_true (Nat.le_trans (by decide) (d_true hd))))
    hlen hm ?_; c0_hfast_nogrp_nobound
  exact wp_load_u32_off 4 ha hfit hlen hd hm hk
private theorem wp_load_u32_sl {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a wit : BitVec 64} {bs : List UInt8} {slBase off j w nSL : Nat} {R : Mem 64 → Prop}
    {k : BitVec 32 → Expr Val Cont rs} (ha : a = wit + BitVec.ofNat 64 (slBase + 4 * off))
    (hj : j < w) (ho : off + w ≤ nSL) (hsl : slBase + 4 * nSL ≤ bs.length)
    (hlen : bs.length ≤ 2 ^ 64) (hm : (Eq (bs.At wit) ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At bs (slBase + 4 * off + 4 * j)).toBitVec) m) :
    wp Γ Q X (.load i32 (.var (a + (BitVec.ofNat 64 j <<< 2))) k) m := by
  have hfit : slBase + 4 * off + 4 * j + 4 ≤ bs.length := step_fit hj (sec4_fit ho hsl)
  have h64 : slBase + 4 * off + 4 * j < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 4)) (Nat.le_trans hfit hlen)
  exact wp_load_u32_eq (by
    rw [ha, bv64_shl2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h64), bv64_add_ofNat wit h64])
    hfit hlen hm hk
private theorem mww_gate_ptrs {pkgBs cecBs witBs : List UInt8} {wit : BitVec 64}
    {slotBase s : Nat} (hMww : MwwBufWf pkgBs cecBs witBs)
    (hSlLt : slotBase + 1 + s < (rdU32At witBs 12).toNat)
    (hOutFit : mwwSlotLitOff witBs (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (slotBase + 1 + s) + mwwSlotWidth witBs (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (slotBase + 1 + s) ≤ (rdU32At witBs 16).toNat)
    (hPrior : ∀ u < 1 + s, mwwSlotLitOff witBs (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (slotBase + u) + mwwSlotWidth witBs (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat
      (slotBase + u) ≤ (rdU32At witBs 16).toNat) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat; let metaBase := mwwSlotMetaOff nFns nFr
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let gSlot := slotBase + 1 + s
    let mP := wit + (40 : BitVec 64) +
      (((rdU32At witBs 4).toBitVec.setWidth 64 + (rdU32At witBs 8).toBitVec.setWidth 64) <<< 3)
    let sP := mP + (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64)
    let aP := sP + ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2)
    (metaBase + 12 * nSl ≤ witBs.length ∧ slBase + 4 * nSL ≤ witBs.length ∧
      auxBase + 4 * nAux ≤ witBs.length ∧ 1 + s < 2 ^ 64) ∧
    (mP + (BitVec.ofNat 64 slotBase + ((1 : BitVec 64) + BitVec.ofNat 64 s)) * 12 =
      wit + BitVec.ofNat 64 (metaBase + 12 * gSlot)) ∧
    (∀ (u : UInt32), u.toNat < 1 + s →
      mP + (BitVec.ofNat 64 slotBase + u.toBitVec.setWidth 64) * 12 =
        wit + BitVec.ofNat 64 (metaBase + 12 * (slotBase + u.toNat))) ∧
    (∀ k < 1 + s, sP + ((rdU32At witBs (metaBase + 12 * (slotBase + k))).toBitVec.setWidth 64
        <<< 2) = wit + BitVec.ofNat 64 (slBase + 4 * mwwSlotLitOff witBs nFns nFr (slotBase + k))) ∧
    (sP + ((rdU32At witBs (metaBase + 12 * gSlot)).toBitVec.setWidth 64 <<< 2) =
      wit + BitVec.ofNat 64 (slBase + 4 * mwwSlotLitOff witBs nFns nFr gSlot)) ∧
    (∀ _ : mwwSlotAux witBs nFns nFr gSlot ≤ nAux,
      aP + ((rdU32At witBs (metaBase + 12 * gSlot + 8)).toBitVec.setWidth 64 <<< 2) =
        wit + BitVec.ofNat 64 (auxBase + 4 * mwwSlotAux witBs nFns nFr gSlot)) := by
  have hL := mww_layout_bounds hMww
  rcases hMww with ⟨_, _, _, _, _, hW64, _, _, _, hF, _, hFr, hSlBd, hSL, hAx, _, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat
  have hAuxBaseLt : mwwAuxOff nFns nFr nSl nSL + 4 * nAux ≤ witBs.length := by
    rw [hL.2.2.2.1, ← hL.2.2.2.2]; exact Nat.le_add_right _ _
  have hSlBaseLt : mwwSlotLitsOff nFns nFr nSl + 4 * nSL ≤ witBs.length := by
    have := Nat.le_trans (Nat.le_add_right _ (4 * nAux)) hAuxBaseLt
    rwa [hL.2.2.2.1, ← hL.2.2.1] at this
  have hMetaBd : mwwSlotMetaOff nFns nFr + 12 * nSl ≤ witBs.length := by
    have := Nat.le_trans (Nat.le_add_right _ (4 * nSL)) hSlBaseLt; rwa [hL.2.2.1, ← hL.2.1] at this
  have h1 : 40 + 8 * (nFns + nFr) < 0x100000000 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add hF hFr) (by decide)) 40)
    (by decide)
  have h2 : mwwSlotMetaOff nFns nFr + 12 * nSl < 0x200000000 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add (by rw [hL.2.1]; exact h1) (Nat.mul_lt_mul_of_pos_left hSlBd (by decide)))
    (by decide)
  have h3 : mwwSlotLitsOff nFns nFr nSl + 4 * nSL < 0x300000000 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add h2 (Nat.mul_lt_mul_of_pos_left hSL (by decide))) (by decide)
  have hP4 : mwwAuxOff nFns nFr nSl nSL + 4 * nAux < 2 ^ 64 := Nat.lt_of_lt_of_le
    (Nat.add_lt_add h3 (Nat.mul_lt_mul_of_pos_left hAx (by decide))) (by decide)
  have hGSlotEq : slotBase + (1 + s) = slotBase + 1 + s := (Nat.add_assoc slotBase 1 s).symm
  have hGSlot64 : slotBase + 1 + s < 2 ^ 64 := Nat.lt_trans hSlLt (lt_d hSlBd rfl)
  have h1s64 : 1 + s < 2 ^ 64 := Nat.lt_of_le_of_lt (hGSlotEq ▸ Nat.le_add_left _ _) hGSlot64
  have hMetaPtr := mww_metaBase_ptr wit (lt_d h1 rfl)
  have hSlPtr := (congrArg (· + (rdU32At witBs 12).toBitVec.setWidth 64 * (12 : BitVec 64))
    hMetaPtr).trans (mww_slBase_ptr wit (lt_d h2 rfl))
  have hAuxPtr0 := (congrArg (· + ((rdU32At witBs 16).toBitVec.setWidth 64 <<< 2))
    hSlPtr).trans (mww_u32_ptr wit (lt_d h3 rfl))
  refine ⟨⟨hMetaBd, hSlBaseLt, hAuxBaseLt, h1s64⟩, ?_, fun u hu => ?_, fun k hk => ?_, ?_,
    fun hax => ?_⟩
  · rw [hMetaPtr, bv64_lit_add_ofNat 1 s h1s64, bv64_ofNat_add (hGSlotEq.symm ▸ hGSlot64),
      hGSlotEq, mww_slotMeta_ptr wit (step_lt64 (by decide : 0 < 12) hSlLt hMetaBd hW64)]
  · have hSlU := slot_lt_nSl hu hSlLt
    rw [hMetaPtr, extuw_toBitVec, bv64_ofNat_add (Nat.lt_trans hSlU (lt_d hSlBd rfl)),
      mww_slotMeta_ptr wit (step_lt64 (by decide : 0 < 12) hSlU hMetaBd hW64)]
  · rw [hSlPtr]; exact mww_u32_ptr wit (Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _) (hPrior k hk))) _) (lt_d h3 rfl))
  · rw [hSlPtr]; exact mww_u32_ptr wit (Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (Nat.le_trans (Nat.le_add_right _ _) hOutFit)) _) (lt_d h3 rfl))
  · rw [hAuxPtr0]; exact mww_u32_ptr wit (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hax) _) hP4)

@[expose] def mwCheckGateSpec (tagLo tagHi : Nat) : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pkg, cec, wit, opOffV, slotBaseV, sV, ()) m Q _ =>
    ∃ (pkgBs cecBs witBs : List UInt8) (fnIdx fr slotBase s opOff : Nat) (R : Mem 64 → Prop),
      CecBufWf cecBs ∧
      MwwBufWf pkgBs cecBs witBs ∧
      let nFns := (rdU32At witBs 4).toNat
      let nFrames := (rdU32At witBs 8).toNat
      let nSl := (rdU32At witBs 12).toNat
      let nSL := (rdU32At witBs 16).toNat
      slotBase + 1 + s < nSl ∧
      tagLo ≤ (rdU32At pkgBs opOff).toNat ∧ (rdU32At pkgBs opOff).toNat ≤ tagHi ∧
      opOff + w2agOpBytes (rdU32At pkgBs opOff).toNat (rdU32At pkgBs (opOff + 4)).toNat ≤
        pkgBs.length ∧
      mwwSlotLitOff witBs nFns nFrames (slotBase + 1 + s) +
        mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ nSL ∧
      mwwSlotWidth witBs nFns nFrames (slotBase + 1 + s) ≤ waMaxWidth ∧
      (∀ u < 1 + s,
        mwwSlotLitOff witBs nFns nFrames (slotBase + u) +
          mwwSlotWidth witBs nFns nFrames (slotBase + u) ≤ nSL) ∧
      opOffV = BitVec.ofNat 64 opOff ∧
      slotBaseV = BitVec.ofNat 64 slotBase ∧
      sV = BitVec.ofNat 64 s ∧
      (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff)) →
        Q (rc, ()) m)

/-- Lift raw `wa_check_mul` postcondition on `CEC2` into `ModOpPost` (`tag = 7`). -/
private theorem mwMul_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat} (hMag : rdU32At cecBs 0 = cec2Magic)
    (ht7 : (rdU32At pkgBs opOff).toNat = 7) (hp0Pos : 0 < (rdU32At pkgBs (opOff + 4)).toNat) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = p0 → p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 → ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux →
    (0 < p0 →
      let accAt (k j : Nat) :=
        if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 12 * p0 + 4 * j)
      let termAt (k j : Nat) :=
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * j)
      (∀ j < p0, CheckIteRaw cecBs (accAt 0 j) (rdU32At witBs (slBase + 4 * bOff))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) 0
        (rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j))
        (rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j + 4))) ∧
      (∀ k, 1 ≤ k → k < p0 →
        let base := auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1)
        (∀ j < p0, CheckIteRaw cecBs (termAt k j) (rdU32At witBs (slBase + 4 * bOff + 4 * k))
          (if k ≤ j then rdU32At witBs (slBase + 4 * aOff + 4 * (j - k)) else 0) 0
          (rdU32At witBs (base + 4 * p0 + 8 * j))
          (rdU32At witBs (base + 4 * p0 + 8 * j + 4))) ∧
        (∀ j < p0,
          let faOff := base + 16 * p0 + 32 * j
          let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * p0 + 32 * (j - 1) + 28)
          CheckFaRaw cecBs (accAt k j) (rdU32At witBs (faOff + 28))
            (accAt (k - 1) j) (termAt k j) cin
            (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
            (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
            (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
            (rdU32At witBs (faOff + 24)))) ∧
      (∀ j < p0, rdU32At witBs (slBase + 4 * outOff + 4 * j) = accAt (p0 - 1) j)) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit hmul g hA hSz hNd
  dsimp only [ModOpWitOk]; rw [ht7]
  refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, fun _ => ⟨haxFit, ?_⟩⟩
  obtain ⟨hst0, hstg, hcp⟩ := hmul hp0Pos
  have h16 : 16 * p0 = 4 * (4 * p0) := Nat.mul_assoc 4 4 p0
  have hTm (k j : Nat) :
      rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * j) =
      rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + j))) :=
    rdU32At_congr (by rw [mul_base_eq, add4_join])
  refine ⟨fun j hj => ?_, fun k hk1 hk2 => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · have hi := checkIteRaw_to_cec_aig hMag hA hSz hNd (hst0 j hj)
    have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + (p0 + 2 * j))) :=
      rdU32At_congr (by rw [show 8 * j = 4 * (2 * j) from Nat.mul_assoc 4 2 j, add4_pack2])
    have hX1 : rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + (p0 + 2 * j + 1))) := rdU32At_congr (by
      rw [show 8 * j = 4 * (2 * j) from Nat.mul_assoc 4 2 j, show (4 : Nat) = 4 * 1 from rfl,
        add4_pack3])
    rw [hX0, hX1] at hi
    simpa only [mwwAuxLit, mwwSlotLit, ↓reduceIte, add4_eq, Nat.add_zero] using hi
  · have hi := checkIteRaw_to_cec_aig hMag hA hSz hNd ((hstg k hk1 hk2).1 j hj)
    have hCond : (if k ≤ j then rdU32At witBs (slBase + 4 * aOff + 4 * (j - k)) else 0) =
        (if k ≤ j then rdU32At witBs (slBase + 4 * (aOff + (j - k))) else 0) := by
      by_cases hkj : k ≤ j <;> simp only [hkj, ↓reduceIte]
      exact rdU32At_congr (add4_eq ..)
    have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + p0 + 2 * j))) :=
      rdU32At_congr (by
        rw [mul_base_eq, show 8 * j = 4 * (2 * j) from Nat.mul_assoc 4 2 j, add4_join, add4_join])
    have hX1 :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + p0 + 2 * j + 1))) :=
      rdU32At_congr (by
        rw [mul_base_eq, show 8 * j = 4 * (2 * j) from Nat.mul_assoc 4 2 j,
          show (4 : Nat) = 4 * 1 from rfl, add4_join, add4_join, add4_join])
    simpa only [mwwAuxLit, mwwSlotLit, hTm, add4_eq, hCond, hX0, hX1] using hi
  · have hf := checkFaRaw_to_cec_aig hMag hA hSz hNd ((hstg k hk1 hk2).2 j hj)
    have hPrevAcc : (if k - 1 = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (k - 1 - 1) + 12 * p0 + 4 * j)) =
        (if k = 1 then rdU32At witBs (auxBase + 4 * (ax0 + j))
        else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 2) + 3 * p0 + j)))) := by
      by_cases hk1' : k = 1
      · subst hk1'; simp only [Nat.sub_self, ↓reduceIte]; exact rdU32At_congr (add4_eq ..)
      · have hne : k - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne hk1 (Ne.symm hk1'))
        simp only [hk1', hne, Nat.sub_sub, ↓reduceIte]; exact rdU32At_congr (mul_acc_eq ..)
    have hCurAcc : (if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 12 * p0 + 4 * j)) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + 3 * p0 + j))) := by
      simp only [Nat.ne_of_gt hk1, ↓reduceIte]; exact rdU32At_congr (mul_acc_eq ..)
    have hCin : (if j = 0 then (0 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) +
          16 * p0 + 32 * (j - 1) + 28)) = (if j = 0 then 0
        else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) +
          4 * p0 + 8 * (j - 1) + 7)))) := by
      cases j <;> simp only [↓reduceIte, Nat.add_one_ne_zero]
      exact rdU32At_congr (by
        rw [mul_base_eq, h16, show 32 * _ = 4 * (8 * _) from Nat.mul_assoc 4 8 _,
          show (28 : Nat) = 4 * 7 from rfl, add4_join, add4_join, add4_join])
    have hF (d : Nat) :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 16 * p0 + 32 * j + 4 * d) =
        rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (k - 1) + 4 * p0 + 8 * j + d))) :=
      rdU32At_congr (by
        rw [mul_base_eq, h16, show 32 * j = 4 * (8 * j) from Nat.mul_assoc 4 8 j,
          add4_join, add4_join, add4_join])
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    simpa only [mwwAuxLit, hCurAcc, hPrevAcc, hTm, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6,
      hF 7] using hf
  · have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by
      rw [← Nat.add_assoc, mwwSlotLit_eq]
    have hFinAcc : (if p0 - 1 = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (p0 - 1 - 1) + 12 * p0 + 4 * j)) =
        if p0 = 1 then rdU32At witBs (auxBase + 4 * (ax0 + j))
        else rdU32At witBs (auxBase + 4 * (ax0 + (3 * p0 + 12 * p0 * (p0 - 2) + 3 * p0 + j))) := by
      by_cases hw1 : p0 = 1
      · simp only [hw1, Nat.sub_self, ↓reduceIte]; exact rdU32At_congr (add4_eq ..)
      · have hne : p0 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne hp0Pos (Ne.symm hw1))
        simp only [hw1, hne, Nat.sub_sub, ↓reduceIte]; exact rdU32At_congr (mul_acc_eq ..)
    simpa only [mwwAuxLit, hSlO, hFinAcc] using hcp j hj

local fc_recipe! split_ret0 :=
  "c0_hsplit_nobound; rotate_left; · c0_hfast_nogrp_nobound; exact hRet0"

/-- Lift raw `wa_check_addsub` postcondition on `CEC2` into `ModOpPost` (`tag ∈ {5, 6}`). -/
private theorem mwAddSub_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat} (hMag : rdU32At cecBs 0 = cec2Magic)
    (h56 : (rdU32At pkgBs opOff).toNat = 5 ∨ (rdU32At pkgBs opOff).toNat = 6) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let isSub : Bool := (rdU32At pkgBs opOff).toNat == 6
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = p0 → p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 → ax0 + 8 * p0 ≤ nAux →
    (∀ j < p0,
      let cin := if j = 0 then (if isSub then 1 else 0)
                 else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)
      let bLit := if isSub then rdU32At witBs (slBase + 4 * bOff + 4 * j) ^^^ 1
                  else rdU32At witBs (slBase + 4 * bOff + 4 * j)
      let faOff := auxBase + 4 * ax0 + 32 * j
      CheckFaRaw cecBs (rdU32At witBs (slBase + 4 * outOff + 4 * j)) (rdU32At witBs (faOff + 28))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) bLit cin (rdU32At witBs faOff)
        (rdU32At witBs (faOff + 4)) (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
        (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20)) (rdU32At witBs (faOff + 24))) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff isSub
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit hfa g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have hBody :
      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = p0 ∧
      p1 < 1 + s ∧ p2 < 1 + s ∧ mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 ∧ ax0 + 8 * p0 ≤ nAux ∧
      ∀ j < p0,
        let cin := if j = 0 then (if isSub then 1 else 0)
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * (j - 1) + 7))
        let bj := if isSub then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j ^^^ 1
          else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
        CheckFaLit g (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j)
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 7)))
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j) bj cin
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 8 * j))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 1)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 2)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 3)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 4)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 5)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + 6))) := by
    refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_⟩
    have hf := checkFaRaw_to_cec_aig hMag hA hSz hNd (hfa j hj)
    have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by rw [hGSlotEq, mwwSlotLit_eq]
    have hCin : (if j = 0 then (if isSub then (1 : UInt32) else 0)
        else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)) =
        (if j = 0 then (if isSub then 1 else 0)
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * (j - 1) + 7))) := by
      cases j <;> simp only [↓reduceIte, Nat.add_one_ne_zero]
      exact rdU32At_congr (add4_mul_eq auxBase ax0 8 _ 7)
    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 32 * j + 4 * d) =
        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (8 * j + d)) :=
      rdU32At_congr (add4_mul_eq auxBase ax0 8 j d)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    simpa only [hSlO, mwwSlotLit_eq, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7] using hf
  rcases h56 with h | h <;>
    (dsimp only [ModOpWitOk]; rw [h]; simp only [isSub, h] at hBody; exact hBody)

/-- Lift raw `wa_check_shift` postcondition on `CEC2` into `ModOpPost` (`tag ∈ {8, 9, 10}`). -/
private theorem mwShift_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat} (hMag : rdU32At cecBs 0 = cec2Magic)
    (h8910 : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
      (rdU32At pkgBs opOff).toNat = 10) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
    let outW := mwwSlotWidth witBs nFns nFr gSlot; let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let sOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let kind := (rdU32At pkgBs opOff).toNat - 8
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = p0 → p0 < 2 ^ 24 → p1 < 2 ^ 24 →
    p2 < 1 + s → p3 < 1 + s → mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p3) = p1 → ax0 + 3 * p1 * p0 ≤ nAux →
    (let stageAt (p j : Nat) :=
      if p = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
      else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p - 1) + 4 * j)
     (∀ p < p1, ∀ j < p0,
      let step := if p < 24 then 2 ^ p else p0
      let base := auxBase + 4 * ax0 + 12 * p0 * p
      CheckIteRaw cecBs (stageAt (p + 1) j) (rdU32At witBs (slBase + 4 * sOff + 4 * p))
        (shiftBitLit kind p0 step (stageAt p) j) (stageAt p j)
        (rdU32At witBs (base + 4 * p0 + 8 * j)) (rdU32At witBs (base + 4 * p0 + 8 * j + 4))) ∧
     (∀ j < p0, rdU32At witBs (slBase + 4 * outOff + 4 * j) = stageAt p1 j)) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 p3 gSlot outOff outW ax0 aOff sOff kind
    houtFit houtBd hwEq hp024 hp124 haLt hsLt haW hsW haxFit hsh g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have h12p (q : Nat) : 12 * p0 * q = 4 * (3 * p0 * q) := by
    rw [show 12 * p0 = 4 * (3 * p0) from Nat.mul_assoc 4 3 p0, Nat.mul_assoc]
  have hBody :
      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = p0 ∧
      p0 < 2 ^ 24 ∧ p1 < 2 ^ 24 ∧ p2 < 1 + s ∧ p3 < 1 + s ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p3) = p1 ∧ ax0 + 3 * p1 * p0 ≤ nAux ∧
      (∀ p < p1, ∀ j < p0,
        let prevLit (idx : Nat) :=
          if p = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) idx
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p - 1) + idx))
        CheckIteLit g (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + j)))
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p3) p)
          (shiftBitLit kind p0 (if p < 24 then 2 ^ p else p0) prevLit j) (prevLit j)
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j + 1)))) ∧
      (∀ j < p0, mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j =
        if p1 = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p1 - 1) + j))) := by
    refine ⟨houtFit, houtBd, hwEq, hp024, hp124, haLt, hsLt, haW, hsW, haxFit,
      fun p hp j hj => ?_, fun j hj => ?_⟩
    · have hi := checkIteRaw_to_cec_aig hMag hA hSz hNd (hsh.1 p hp j hj)
      have hPrev : (fun idx =>
          if p = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * idx)
          else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p - 1) + 4 * idx)) =
        (fun idx =>
          if p = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) idx
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p - 1) + idx))) := by
        funext idx; cases p
        · exact (mwwSlotLit_eq ..).symm
        · simp only [Nat.add_one_ne_zero, ↓reduceIte, mwwAuxLit]
          exact rdU32At_congr (by rw [h12p, add4_pack2])
      have hRes : (if p + 1 = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
          else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p + 1 - 1) + 4 * j)) =
          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + j)) := by
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact rdU32At_congr (by rw [h12p, add4_pack2])
      have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j) =
          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j)) :=
        rdU32At_congr (by rw [h12p, show 8 * j = 4 * (2 * j) from Nat.mul_assoc 4 2 j, add4_pack3])
      have hX1 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j + 4) =
          mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * p + p0 + 2 * j + 1)) :=
        rdU32At_congr (by
          rw [h12p, show 8 * j = 4 * (2 * j) from Nat.mul_assoc 4 2 j,
            show (4 : Nat) = 4 * 1 from rfl, add4_pack4])
      simpa only [hPrev, congrFun hPrev j, hRes, mwwSlotLit_eq, hX0, hX1] using hi
    · have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
          mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) j := by rw [hGSlotEq, mwwSlotLit_eq]
      have hRhs : (if p1 = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
          else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p1 - 1) + 4 * j)) =
          (if p1 = 0 then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (3 * p0 * (p1 - 1) + j))) := by
        cases p1 with
        | zero => exact (mwwSlotLit_eq ..).symm
        | succ n =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mwwAuxLit]
            exact rdU32At_congr (by rw [h12p, add4_pack2])
      simpa only [hSlO, hRhs] using hsh.2 j hj
  rcases h8910 with h | h | h <;>
    (dsimp only [ModOpWitOk]; rw [h]; simp only [kind, h] at hBody; exact hBody)

/-- Lift raw `wa_check_eq` postcondition on `CEC2` into `ModOpPost` (`tag = 11`). -/
private theorem mwEq_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat}
    (hMag : rdU32At cecBs 0 = cec2Magic) (hTag11 : (rdU32At pkgBs opOff).toNat = 11) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = 1 → p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 → ax0 + 4 * p0 ≤ nAux →
    (let accAt (k : Nat) :=
      if k = 0 then 1 else rdU32At witBs (auxBase + 4 * ax0 + 16 * (k - 1) + 12)
     (∀ j < p0,
      let base := auxBase + 4 * ax0 + 16 * j
      CheckXorRaw cecBs (rdU32At witBs (base + 8))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) (rdU32At witBs (slBase + 4 * bOff + 4 * j))
        (rdU32At witBs base) (rdU32At witBs (base + 4)) ∧
      CheckAndRaw cecBs (accAt (j + 1)) (accAt j) (rdU32At witBs (base + 8) ^^^ 1)) ∧
     rdU32At witBs (slBase + 4 * outOff) = accAt p0) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit heq g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  dsimp only [ModOpWitOk]; rw [hTag11]
  refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_, ?_⟩
  · obtain ⟨hx, ha⟩ := heq.1 j hj
    have hx' := checkXorRaw_to_cec_aig hMag hA hSz hNd hx
    have ha' := checkAndRaw_to_cec_aig hMag hA hSz hNd ha
    have hPrev : (if j = 0 then (1 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 16 * (j - 1) + 12)) =
        (if j = 0 then 1 else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * (j - 1) + 3))) := by
      cases j <;> simp only [↓reduceIte, Nat.add_one_ne_zero]
      exact rdU32At_congr (add4_mul_eq auxBase ax0 4 _ 3)
    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 16 * j + 4 * d) =
        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * j + d)) :=
      rdU32At_congr (add4_mul_eq auxBase ax0 4 j d)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    have hNext : (if j + 1 = 0 then (1 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 16 * (j + 1 - 1) + 12)) =
        mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * j + 3)) := by
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact rdU32At_congr (add4_mul_eq auxBase ax0 4 j 3)
    exact ⟨by simpa only [mwwSlotLit_eq, h0, hF 1, hF 2] using hx',
      by simpa only [hNext, hPrev, hF 2] using ha'⟩
  · have hSlO : rdU32At witBs (slBase + 4 * outOff) =
        mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 := by
      rw [hGSlotEq, mwwSlotLit_eq, Nat.mul_zero, Nat.add_zero]
    have hRhs : (if p0 = 0 then (1 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 16 * (p0 - 1) + 12)) =
        (if p0 = 0 then 1 else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (4 * (p0 - 1) + 3))) := by
      cases p0 <;> simp only [↓reduceIte, Nat.add_one_ne_zero]
      exact rdU32At_congr (add4_mul_eq auxBase ax0 4 _ 3)
    simpa only [hSlO, hRhs] using heq.2

/-- Lift raw `wa_check_cmp` postcondition on `CEC2` into `ModOpPost` (`tag ∈ {12, 13}`). -/
private theorem mwCmp_to_modOpPost {pkgBs cecBs witBs : List UInt8}
    {fnIdx fr slotBase s opOff : Nat} (hMag : rdU32At cecBs 0 = cec2Magic)
    (h1213 : (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13) :
    let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
    let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
    let nAux := (rdU32At witBs 20).toNat
    let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
    let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
    let p2 := (rdU32At pkgBs (opOff + 12)).toNat; let gSlot := slotBase + 1 + s
    let outOff := mwwSlotLitOff witBs nFns nFr gSlot; let outW := mwwSlotWidth witBs nFns nFr gSlot
    let ax0 := mwwSlotAux witBs nFns nFr gSlot
    let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let isSlt : Bool := (rdU32At pkgBs opOff).toNat == 13
    outOff + outW ≤ nSL → outW ≤ waMaxWidth → outW = 1 → p1 < 1 + s → p2 < 1 + s →
    mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 →
    mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 → ax0 + 9 * p0 ≤ nAux →
    (if p0 = 0 then rdU32At witBs (slBase + 4 * outOff) = 0
     else
       let flip (j : Nat) (l : UInt32) := if isSlt && j == p0 - 1 then l ^^^ 1 else l
       let cinAt (k : Nat) :=
         if k = 0 then 1 else rdU32At witBs (auxBase + 4 * ax0 + 36 * (k - 1) + 32)
       (∀ j < p0,
         let base := auxBase + 4 * ax0 + 36 * j
         CheckFaRaw cecBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
           (flip j (rdU32At witBs (slBase + 4 * aOff + 4 * j)))
           (flip j (rdU32At witBs (slBase + 4 * bOff + 4 * j)) ^^^ 1) (cinAt j)
           (rdU32At witBs base) (rdU32At witBs (base + 4)) (rdU32At witBs (base + 8))
           (rdU32At witBs (base + 12)) (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
           (rdU32At witBs (base + 24))) ∧
       rdU32At witBs (slBase + 4 * outOff) = cinAt p0 ^^^ 1) →
    ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff := by
  intro nFns nFr nSl nSL nAux slBase auxBase p0 p1 p2 gSlot outOff outW ax0 aOff bOff isSlt
    houtFit houtBd hwEq haLt hbLt haW hbW haxFit hcmp g hA hSz hNd
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have hSlO : rdU32At witBs (slBase + 4 * outOff) =
      mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 := by
    rw [hGSlotEq, mwwSlotLit_eq, Nat.mul_zero, Nat.add_zero]
  have hBody :
      outOff + outW ≤ nSL ∧ outW ≤ waMaxWidth ∧ outW = 1 ∧
      p1 < 1 + s ∧ p2 < 1 + s ∧ mwwSlotWidth witBs nFns nFr (slotBase + p1) = p0 ∧
      mwwSlotWidth witBs nFns nFr (slotBase + p2) = p0 ∧ ax0 + 9 * p0 ≤ nAux ∧
      (∀ j < p0,
        let flip := isSlt && (j == p0 - 1)
        let al := if flip then mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j ^^^ 1
          else mwwSlotLit witBs nFns nFr nSl (slotBase + p1) j
        let bl := (if flip then mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j ^^^ 1
          else mwwSlotLit witBs nFns nFr nSl (slotBase + p2) j) ^^^ 1
        let cin := if j = 0 then 1
          else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (j - 1) + 8))
        CheckFaLit g (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 7)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 8))) al bl cin
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 9 * j))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 1)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 2)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 3)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 4)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 5)))
          (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + 6)))) ∧
      mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) 0 = (if p0 = 0 then 0
        else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (p0 - 1) + 8)) ^^^ 1) := by
    by_cases hp00 : p0 = 0
    · simp only [hp00, ↓reduceIte] at hcmp
      refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit,
        fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j), ?_⟩
      simp only [hp00, ↓reduceIte]; rw [← hSlO]; exact hcmp
    · simp only [hp00, ↓reduceIte] at hcmp
      refine ⟨houtFit, houtBd, hwEq, haLt, hbLt, haW, hbW, haxFit, fun j hj => ?_, ?_⟩
      · have hf := checkFaRaw_to_cec_aig hMag hA hSz hNd (hcmp.1 j hj)
        have hCin : (if j = 0 then (1 : UInt32)
            else rdU32At witBs (auxBase + 4 * ax0 + 36 * (j - 1) + 32)) =
            (if j = 0 then 1 else mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (j - 1) + 8))) := by
          cases j <;> simp only [↓reduceIte, Nat.add_one_ne_zero]
          exact rdU32At_congr (add4_mul_eq auxBase ax0 9 _ 8)
        have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 36 * j + 4 * d) =
            mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * j + d)) :=
          rdU32At_congr (add4_mul_eq auxBase ax0 9 j d)
        have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
        simpa only [mwwSlotLit_eq, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7,
          hF 8] using hf
      · simp only [hp00, ↓reduceIte]
        have hRhs : rdU32At witBs (auxBase + 4 * ax0 + 36 * (p0 - 1) + 32) =
            mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (9 * (p0 - 1) + 8)) :=
          rdU32At_congr (add4_mul_eq auxBase ax0 9 _ 8)
        simpa only [hp00, ↓reduceIte, hSlO, hRhs] using hcmp.2
  rcases h1213 with h | h <;>
    (dsimp only [ModOpWitOk]; rw [h]; simp only [isSlt, h] at hBody; exact hBody)

/-! ## 2. `mw_check_gate_lo` WP Proof (`and`, `or`, `xor`, `add`, `sub`, `mul`) -/

theorem mwCheckGateLo_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X)
    (hAddSub : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMul : ∀ xs m Q X, waCheckMulSpec xs m Q X →
      Γ "wa_check_mul" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 2 7 xs m Q X → Func.wp Γ mwCheckGateLoBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hAGWf := hCecWf.toAigGatesWf; have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  obtain ⟨⟨hMetaBd, hSlBaseLt, hAuxBaseLt, h1s64⟩, hGSlotPtr, hSlotMetaPtr, hSlotLitPtr, hOutPtr,
    hAuxPtrOf⟩ := mww_gate_ptrs hMww hSlLt hOutFit hPrior
  rcases hMww with ⟨_, hP64, _, _, hW40, hW64, _, _, _, _, _, _, _, _, _, _, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat; let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot; let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have hOp16 : opOff + 16 ≤ pkgBs.length := Nat.le_trans (Nat.add_le_add_left
    (w2agOpBytes_ge16 hTagLo (Nat.le_trans hTagHi (by decide))) opOff) hOpEnd
  have hGSlotFit : metaBase + 12 * gSlot + 12 ≤ witBs.length := step_fit hSlLt hMetaBd
  dsimp only [Func.wp, mwCheckGateLoBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 20) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_2 hGSlotPtr hGSlotFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 hGSlotPtr hGSlotFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_2 rfl hOp16 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 rfl hOp16 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 12 rfl hOp16 hP64 rfl hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat; have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  frecipe split_ret0; clear hc
  frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have haLt : p1 < 1 + s := u32_lt_1add_of_mod h1s64 hc; clear hc
  frecipe split_ret0; have hbLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc; clear hc
  c0_hfast_nogrp_nobound
  refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 8)) haLt)
    (step_fit (slot_lt_nSl haLt hSlLt) hMetaBd) hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) hbLt)
    (step_fit (slot_lt_nSl hbLt hSlLt) hMetaBd) hW64 rfl hmW ?_
  let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
  let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
  let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
  let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
  have haFit : aOff + aW ≤ nSL := hPrior p1 haLt; have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
  frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
  frecipe split_ret0; have hbW : bW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
  have hAPtr := hSlotLitPtr p1 haLt; have hBPtr := hSlotLitPtr p2 hbLt
  c0_hsplit_nobound
  · -- Case 2: and
    have hTag2 : (rdU32At pkgBs opOff).toNat = 2 := u32_toNat_eq_of_setWidth64_lit 2 (by decide) hc
    clear hc; c0_hsplit_nobound
    · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag2]
      exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
        fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j)⟩
    · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
      let inv2 (lim : Nat) : Prop := ∀ k < lim, CheckAndRaw cecBs
        (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
      refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv2 p0)
        (fun rem xs mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv2 j)
        (fun _ _ mEnd h => by
          rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag2]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
            fun k hk => checkAndRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
        ?_ (fun _ L _ hL => hL p0 (0, ()) m
          ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      have haF : aOff + p0 ≤ nSL := haW ▸ haFit; have hbF : bOff + p0 ≤ nSL := hbW ▸ hbFit
      refine wp_load_u32_sl hAPtr hjLt haF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl hBPtr hjLt hbF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl hOutPtr hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
      refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨
        cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hAndJ => ?_
      exact wp_loop_inc_bv (P := inv2) (extuw_toBitVec _) hjLt (u32_lt64 _) hL hB
        (forall_lt_succ hPrev (by
          rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq]; exact hAndJ))
  · have hNe2 : (rdU32At pkgBs opOff).toNat ≠ 2 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
    clear hc; c0_hsplit_nobound
    · -- Case 3: or
      have hTag3 : (rdU32At pkgBs opOff).toNat = 3 :=
        u32_toNat_eq_of_setWidth64_lit 3 (by decide) hc
      clear hc; c0_hsplit_nobound
      · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
        c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
        dsimp only [ModOpWitOk]; rw [hTag3]
        exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
          fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j)⟩
      · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
        let inv3 (lim : Nat) : Prop := ∀ k < lim, CheckOrRaw cecBs
          (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
          (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
        refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv3 p0)
          (fun rem xs mL =>
            ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv3 j)
          (fun _ _ mEnd h => by
            rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag3]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
              fun k hk => checkOrRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
          ?_ (fun _ L _ hL => hL p0 (0, ()) m
            ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
        subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
        have haF : aOff + p0 ≤ nSL := haW ▸ haFit; have hbF : bOff + p0 ≤ nSL := hbW ▸ hbFit
        refine wp_load_u32_sl hAPtr hjLt haF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
        refine wp_load_u32_sl hBPtr hjLt hbF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
        refine wp_load_u32_sl hOutPtr hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
        c0_hfast_nogrp_nobound
        refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hAnd _ m _ X ⟨
          cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hOrJ => ?_
        exact wp_loop_inc_bv (P := inv3) (extuw_toBitVec _) hjLt (u32_lt64 _) hL hB
          (forall_lt_succ hPrev (by
            unfold CheckOrRaw; rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq]
            exact hOrJ))
    · have hNe3 : (rdU32At pkgBs opOff).toNat ≠ 3 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
      clear hc; c0_hsplit_nobound
      · -- Case 4: xor
        have hTag4 : (rdU32At pkgBs opOff).toNat = 4 :=
          u32_toNat_eq_of_setWidth64_lit 4 (by decide) hc
        clear hc; frecipe split_ret0
        have haxFit : ax0 + 2 * p0 ≤ nAux := by
          have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
          rwa [extuw_toBitVec, bv64_shl1 (mul_u32_le_lt64 2 hp0Lt rfl), BitVec.toNat_ofNat,
            UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
            Nat.mod_eq_of_lt (mul_u32_le_lt64 2 hp0Lt rfl),
            Nat.mod_eq_of_lt (add_mul_u32_lt64 2 haxLt hp0Lt rfl)] at hc
        clear hc; c0_hsplit_nobound
        · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
          c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag4]
          exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit,
            fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j)⟩
        · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
          have hAuxPtr := hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _) haxFit)
          have hAx8Fit : auxBase + 4 * ax0 + 8 * p0 ≤ witBs.length :=
            Nat.mul_assoc 4 2 p0 ▸ sec4_fit haxFit hAuxBaseLt
          let inv4 (lim : Nat) : Prop := ∀ k < lim, CheckXorRaw cecBs
            (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) k)
            (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * k))
            (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * k + 1)))
          refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv4 p0)
            (fun rem xs mL =>
              ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv4 j)
            (fun _ _ mEnd h => by
              rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
              dsimp only [ModOpWitOk]; rw [hTag4]
              exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW, haxFit,
                fun k hk => checkXorRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
            ?_ (fun _ L _ hL => hL p0 (0, ()) m
              ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
          subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
          have haF : aOff + p0 ≤ nSL := haW ▸ haFit; have hbF : bOff + p0 ≤ nSL := hbW ▸ hbFit
          refine wp_load_u32_sl hAPtr hjLt haF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
          refine wp_load_u32_sl hBPtr hjLt hbF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
          refine wp_load_u32_sl hOutPtr hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
          c0_hfast_nogrp_nobound
          have hPw1Fit : auxBase + 4 * ax0 + 8 * j + 8 ≤ witBs.length := step_fit hjLt hAx8Fit
          have hPw1_64 : auxBase + 4 * ax0 + 8 * j < 2 ^ 64 :=
            step_lt64 (by decide : 0 < 8) hjLt hAx8Fit hW64
          have hPw1 := (congrArg (· + (BitVec.ofNat 64 j <<< 3)) hAuxPtr).trans (by
            rw [bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hPw1_64),
              bv64_add_ofNat wit hPw1_64])
          refine wp_load_u32_2 hPw1 hPw1Fit hW64 rfl hmW ?_
          refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hXor _ m _ X ⟨
            cecBs, _, hAGWf, hmC, fun rc h => ⟨rfl, h⟩⟩) fun hXorJ => ?_
          exact wp_loop_inc_bv (P := inv4) (extuw_toBitVec _) hjLt (u32_lt64 _) hL hB
            (forall_lt_succ hPrev (by
              rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq, mwwAuxLit_eq, mwwAuxLit_eq]
              simpa only [show ∀ a, a + 4 * (2 * j) = a + 8 * j from fun a => by
                  rw [← Nat.mul_assoc],
                show ∀ a, a + 4 * (2 * j + 1) = a + 8 * j + 4 from fun a => by
                  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]] using hXorJ))
      · have hNe4 : (rdU32At pkgBs opOff).toNat ≠ 4 := fun h => hc (by rw [extuw_toBitVec, h]; rfl)
        clear hc; c0_hsplit_nobound
        · -- Cases 5 (add) & 6 (sub)
          have hLe6 : (rdU32At pkgBs opOff).toNat ≤ 6 := u32_le_lit_of_mod (by decide) hc
          have hGe5 : 5 ≤ (rdU32At pkgBs opOff).toNat :=
            Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne hTagLo hNe2.symm)
              hNe3.symm) hNe4.symm
          have h56 : (rdU32At pkgBs opOff).toNat = 5 ∨ (rdU32At pkgBs opOff).toNat = 6 :=
            eq_of_ge_le2 hGe5 hLe6
          clear hc; frecipe split_ret0
          have haxFit : ax0 + 8 * p0 ≤ nAux := by
            have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
            rwa [extuw_toBitVec, bv64_shl3 (mul_u32_le_lt64 8 hp0Lt rfl), BitVec.toNat_ofNat,
              UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
              Nat.mod_eq_of_lt (mul_u32_le_lt64 8 hp0Lt rfl),
              Nat.mod_eq_of_lt (add_mul_u32_lt64 8 haxLt hp0Lt rfl)] at hc
          clear hc; c0_hfast_nogrp_nobound
          let isSub : Bool := (rdU32At pkgBs opOff).toNat == 6
          have hSubBit : (rdU32At pkgBs opOff).toNat - 5 = if isSub then 1 else 0 := by
            rcases h56 with h | h <;> simp [isSub, h]
          have hSubLt2 : (rdU32At pkgBs opOff).toNat - 5 < 2 := by
            rcases h56 with h | h <;> rw [h] <;> decide
          exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
            dsimp only [vals, Arg.val]
            exact hAddSub _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
              slBase + 4 * outOff, auxBase + 4 * ax0, p0, isSub, _, _, hAGWf, hW64, hp0Lt,
              sec4_fit (haW ▸ haFit) hSlBaseLt, sec4_fit (hbW ▸ hbFit) hSlBaseLt,
              sec4_fit (hOutWEq ▸ hOutFit') hSlBaseLt,
              Nat.mul_assoc 4 8 p0 ▸ sec4_fit haxFit hAuxBaseLt, hAPtr, hBPtr, hOutPtr,
              hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _) haxFit), by
                rw [extuw_toBitVec, extuw_toBitVec, bv64_shl1 (mul_u32_le_lt64 2 hp0Lt rfl),
                  bv64_sub_lit _ 5 hGe5 (u32_lt64 _),
                  bv64_or_2mul_bit (Nat.lt_of_lt_of_le (Nat.add_lt_add
                    (Nat.mul_lt_mul_of_pos_left hp0Lt (by decide)) hSubLt2) (by decide)) hSubLt2,
                  hSubBit],
              hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun h2 =>
                ⟨h2.1, mwAddSub_to_modOpPost hCMag h56 hOutFit hOutBd hOutWEq haLt hbLt haW hbW
                  haxFit h2.2⟩⟩⟩) hQ
        · -- Case 7: mul
          clear hc; frecipe split_ret0
          have hTag7 : (rdU32At pkgBs opOff).toNat = 7 :=
            u32_toNat_eq_of_setWidth64_lit 7 (by decide) hc
          clear hc; c0_hsplit_nobound
          · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
            c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
            dsimp only [ModOpWitOk]; rw [hTag7]
            exact ⟨hOutFit, hOutBd, hOutWEq, haLt, hbLt, haW, hbW,
              fun hp => absurd (hp00 ▸ hp) (Nat.lt_irrefl 0)⟩
          · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc
            have hp0Bd : p0 ≤ 1048576 := hOutWEq ▸ hOutBd
            have hMulLt50 : 12 * p0 * (p0 - 1) < 2 ^ 50 := Nat.lt_of_le_of_lt
              (Nat.mul_le_mul (Nat.mul_le_mul_left 12 hp0Bd)
                (Nat.le_trans (Nat.sub_le p0 1) hp0Bd)) (by decide)
            frecipe split_ret0
            have haxFit : ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux := by
              have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
              have hsub64 : (2 ^ 64 - 1 + p0) % 2 ^ 64 = p0 - 1 := by
                rw [Nat.add_comm, ← Nat.add_sub_assoc (by decide : 1 ≤ 2 ^ 64),
                  Nat.add_comm p0 (2 ^ 64), Nat.add_sub_assoc hp0Pos, Nat.add_mod_left,
                  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le p0 1) hp0Bd)
                    (by decide))]
              have hTotLt : (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat +
                  ((rdU32At pkgBs (opOff + 4)).toNat * 3 + 12 * p0 * (p0 - 1)) < 2 ^ 64 :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add haxLt (Nat.add_lt_add_of_le_of_lt
                  (Nat.mul_le_mul_right 3 hp0Bd) hMulLt50)) (by decide)
              simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
              rwa [show (1 : BitVec 64).toNat = 1 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
                show (12 : BitVec 64).toNat = 12 from rfl, hsub64,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 12 (Nat.le_of_lt hp0Lt))
                  (by decide)),
                show p0 * 12 * (p0 - 1) = 12 * p0 * (p0 - 1) by rw [Nat.mul_comm p0 12],
                Nat.mod_eq_of_lt hTotLt, Nat.mul_comm (rdU32At pkgBs (opOff + 4)).toNat 3,
                ← Nat.add_assoc] at hc
            have hAuxMulFit : auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (p0 - 1) ≤ witBs.length := by
              rw [show 12 * p0 = 4 * (3 * p0) from Nat.mul_assoc 4 3 p0,
                show 48 * p0 * (p0 - 1) = 4 * (12 * p0 * (p0 - 1)) by
                  rw [Nat.mul_assoc 4 12 p0, Nat.mul_assoc],
                Nat.add_assoc (auxBase + 4 * ax0), ← Nat.mul_add]
              exact sec4_fit (Nat.add_assoc ax0 (3 * p0) _ ▸ haxFit) hAuxBaseLt
            exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
              dsimp only [vals, Arg.val]
              exact hMul _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
                slBase + 4 * outOff, auxBase + 4 * ax0, p0, _, _, hAGWf, hW64, hp0Bd,
                sec4_fit (haW ▸ haFit) hSlBaseLt, sec4_fit (hbW ▸ hbFit) hSlBaseLt,
                sec4_fit (hOutWEq ▸ hOutFit') hSlBaseLt, fun _ => hAuxMulFit,
                hAPtr, hBPtr, hOutPtr,
                hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _)
                  (Nat.le_trans (Nat.le_add_right _ _) haxFit)),
                extuw_toBitVec _, hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun h2 =>
                  ⟨h2.1, mwMul_to_modOpPost hCMag hTag7 hp0Pos hOutFit hOutBd hOutWEq
                    haLt hbLt haW hbW haxFit h2.2⟩⟩⟩) hQ

/-! ## 3. `mw_check_gate_hi` WP Proof (`shl`, `lshr`, `ashr`, `eq`, `ult`, `slt`, `ite`) -/

theorem mwCheckGateHi_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (hCmp : ∀ xs m Q X, waCheckCmpSpec xs m Q X →
      Γ "wa_check_cmp" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hEq : ∀ xs m Q X, waCheckEqSpec xs m Q X →
      Γ "wa_check_eq" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hSh : ∀ xs m Q X, waCheckShiftSpec xs m Q X →
      Γ "wa_check_shift" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, mwCheckGateSpec 8 19 xs m Q X → Func.wp Γ mwCheckGateHiBody xs m Q X := by
  rintro ⟨pkg, cec, wit, opOffV, slotBaseV, sV, ⟨⟩⟩ m Q X
    ⟨pkgBs, cecBs, witBs, fnIdx, fr, slotBase, s, opOff, R, hCecWf, hMww, hSlLt, hTagLo, hTagHi,
      hOpEnd, hOutFit, hOutBd, hPrior, hOpEq, hSbEq, hSEq, hm, hQ⟩
  subst hOpEq hSbEq hSEq
  have hmP : (Eq (pkgBs.At pkg) ⋆ (Eq (cecBs.At cec) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmC : (Eq (cecBs.At cec) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (witBs.At wit) ⋆ R)) m := by fperm hm
  have hmW : (Eq (witBs.At wit) ⋆ (Eq (pkgBs.At pkg) ⋆ Eq (cecBs.At cec) ⋆ R)) m := by fperm hm
  have hAGWf := hCecWf.toAigGatesWf; have hCMag : rdU32At cecBs 0 = cec2Magic := hCecWf.2.2.1
  obtain ⟨⟨hMetaBd, hSlBaseLt, hAuxBaseLt, h1s64⟩, hGSlotPtr, hSlotMetaPtr, hSlotLitPtr, hOutPtr,
    hAuxPtrOf⟩ := mww_gate_ptrs hMww hSlLt hOutFit hPrior
  rcases hMww with ⟨_, hP64, _, _, hW40, hW64, _, _, _, _, _, _, _, _, _, _, _⟩
  let nFns := (rdU32At witBs 4).toNat; let nFr := (rdU32At witBs 8).toNat
  let nSl := (rdU32At witBs 12).toNat; let nSL := (rdU32At witBs 16).toNat
  let nAux := (rdU32At witBs 20).toNat; let metaBase := mwwSlotMetaOff nFns nFr
  let slBase := mwwSlotLitsOff nFns nFr nSl; let auxBase := mwwAuxOff nFns nFr nSl nSL
  let gSlot := slotBase + 1 + s; let outOff := mwwSlotLitOff witBs nFns nFr gSlot
  let outW := mwwSlotWidth witBs nFns nFr gSlot; let ax0 := mwwSlotAux witBs nFns nFr gSlot
  have hRet0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl)
  have hOutFit' : outOff + outW ≤ nSL := hOutFit
  have hGSlotEq : slotBase + (1 + s) = gSlot := (Nat.add_assoc slotBase 1 s).symm
  have hOp16 : opOff + 16 ≤ pkgBs.length := Nat.le_trans (Nat.add_le_add_left
    (w2agOpBytes_ge16 (Nat.le_trans (by decide) hTagLo) (Nat.le_trans hTagHi (by decide))) opOff)
    hOpEnd
  have hGSlotFit : metaBase + 12 * gSlot + 12 ≤ witBs.length := step_fit hSlLt hMetaBd
  dsimp only [Func.wp, mwCheckGateHiBody]; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 4) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 8) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 12) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 16) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_eq (off := 20) rfl (le_d rfl hW40) hW64 hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_2 hGSlotPtr hGSlotFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 hGSlotPtr hGSlotFit hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_2 rfl hOp16 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 8 rfl hOp16 hP64 rfl hmP ?_; c0_hfast_nogrp_nobound
  refine wp_load_u32_off 12 rfl hOp16 hP64 rfl hmP ?_
  let p0 := (rdU32At pkgBs (opOff + 4)).toNat; let p1 := (rdU32At pkgBs (opOff + 8)).toNat
  let p2 := (rdU32At pkgBs (opOff + 12)).toNat; have hp0Lt := (rdU32At pkgBs (opOff + 4)).toNat_lt
  c0_hsplit_nobound
  · -- Case 19: ite(w=p0, c=p1, t=p2, f=p3)
    have hTag19 : (rdU32At pkgBs opOff).toNat = 19 :=
      u32_toNat_eq_of_setWidth64_lit 19 (by decide) hc
    have hOp20 : opOff + 20 ≤ pkgBs.length := by
      rwa [hTag19, show w2agOpBytes 19 _ = 20 from rfl] at hOpEnd
    clear hc; c0_hfast_nogrp_nobound
    refine wp_load_u32_off 16 rfl hOp20 hP64 rfl hmP ?_
    let p3 := (rdU32At pkgBs (opOff + 16)).toNat
    frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0; have hcLt : p1 < 1 + s := u32_lt_1add_of_mod h1s64 hc; clear hc
    frecipe split_ret0; have htLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc; clear hc
    frecipe split_ret0; have hfLt : p3 < 1 + s := u32_lt_1add_of_mod h1s64 hc; clear hc
    c0_hfast_nogrp_nobound
    refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 8)) hcLt)
      (step_fit (slot_lt_nSl hcLt hSlLt) hMetaBd) hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) htLt)
      (step_fit (slot_lt_nSl htLt hSlLt) hMetaBd) hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
    refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 16)) hfLt)
      (step_fit (slot_lt_nSl hfLt hSlLt) hMetaBd) hW64 rfl hmW ?_
    let cOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
    let cW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
    let tOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
    let tW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
    let fOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
    let fW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
    have hcFit : cOff + cW ≤ nSL := hPrior p1 hcLt; have htFit : tOff + tW ≤ nSL := hPrior p2 htLt
    have hfFit : fOff + fW ≤ nSL := hPrior p3 hfLt
    frecipe split_ret0; have hcW : cW = 1 := u32_toNat_eq_of_setWidth64_lit 1 (by decide) hc
    clear hc; frecipe split_ret0; have htW : tW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0; have hfW : fW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
    frecipe split_ret0
    have haxFit : ax0 + 2 * p0 ≤ nAux := by
      have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
      rwa [extuw_toBitVec, bv64_shl1 (mul_u32_le_lt64 2 hp0Lt rfl), BitVec.toNat_ofNat,
        UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
        Nat.mod_eq_of_lt (mul_u32_le_lt64 2 hp0Lt rfl),
        Nat.mod_eq_of_lt (add_mul_u32_lt64 2 haxLt hp0Lt rfl)] at hc
    clear hc; c0_hsplit_nobound
    · have hp00 : p0 = 0 := u32_toNat_eq_of_setWidth64_lit 0 (by decide) hc
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => ?_⟩)
      dsimp only [ModOpWitOk]; rw [hTag19]
      exact ⟨hOutFit, hOutBd, hOutWEq, hcLt, htLt, hfLt, hcW, htW, hfW, haxFit,
        fun j hj => absurd (hp00 ▸ hj) (Nat.not_lt_zero j)⟩
    · have hp0Pos : 0 < p0 := u32_toNat_pos_of_setWidth64_ne0 hc; clear hc; c0_hfast_nogrp_nobound
      have hCPtr := hSlotLitPtr p1 hcLt; have hTPtr := hSlotLitPtr p2 htLt
      have hFPtr := hSlotLitPtr p3 hfLt
      have hAuxPtr := hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _) haxFit)
      have hAx8Fit : auxBase + 4 * ax0 + 8 * p0 ≤ witBs.length :=
        Nat.mul_assoc 4 2 p0 ▸ sec4_fit haxFit hAuxBaseLt
      refine wp_load_u32_eq hCPtr (sec4_fit (hcW ▸ hcFit) hSlBaseLt) hW64 hmW ?_
      c0_hfast_nogrp_nobound
      let inv19 (lim : Nat) : Prop := ∀ k < lim, CheckIteRaw cecBs
        (mwwSlotLit witBs nFns nFr nSl (slotBase + (1 + s)) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p1) 0)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p2) k)
        (mwwSlotLit witBs nFns nFr nSl (slotBase + p3) k)
        (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + 2 * k))
        (mwwAuxLit witBs nFns nFr nSl nSL (ax0 + (2 * k + 1)))
      refine wp_loop_break_group (fun _ mEnd => m = mEnd ∧ inv19 p0)
        (fun rem xs mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ xs.1 = BitVec.ofNat 64 j ∧ m = mL ∧ inv19 j)
        (fun _ _ mEnd h => by
          rcases h with ⟨rfl, hAll⟩; refine hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩)
          dsimp only [ModOpWitOk]; rw [hTag19]
          exact ⟨hOutFit, hOutBd, hOutWEq, hcLt, htLt, hfLt, hcW, htW, hfW, haxFit,
            fun k hk => checkIteRaw_to_cec_aig hCMag hA hSz hNd (hAll k hk)⟩)
        ?_ (fun _ L _ hL => hL p0 (0, ()) m
          ⟨0, hp0Pos, (Nat.sub_zero p0).symm, rfl, rfl, fun _ hk => nomatch hk⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hPrev⟩
      subst hrem; dsimp only [Blocks.get_here]; c0_hfast_nogrp_nobound
      have htF : tOff + p0 ≤ nSL := htW ▸ htFit; have hfF : fOff + p0 ≤ nSL := hfW ▸ hfFit
      refine wp_load_u32_sl hTPtr hjLt htF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl hFPtr hjLt hfF hSlBaseLt hW64 hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_sl hOutPtr hjLt (hOutWEq ▸ hOutFit') hSlBaseLt hW64 hmW ?_
      c0_hfast_nogrp_nobound
      have hAx64J : auxBase + 4 * ax0 + 8 * j < 2 ^ 64 :=
        step_lt64 (by decide : 0 < 8) hjLt hAx8Fit hW64
      refine stepCall_nz hRet0 (by dsimp only [vals, Arg.val]; exact hIte _ m _ X ⟨
        cecBs, witBs, wit, auxBase + 4 * ax0 + 8 * j, _, _, hAGWf, hW64, step_fit hjLt hAx8Fit,
        by rw [hAuxPtr, bv64_shl3 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hAx64J),
          bv64_add_ofNat wit hAx64J], hmC, hmW, fun rc h => ⟨rfl, h⟩⟩) fun hIteJ => ?_
      exact wp_loop_inc_bv (P := inv19) (extuw_toBitVec _) hjLt (u32_lt64 _) hL hB
        (forall_lt_succ hPrev (by
          rw [hGSlotEq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq, mwwSlotLit_eq,
            mwwAuxLit_eq, mwwAuxLit_eq]
          simpa only [Nat.mul_zero, Nat.add_zero,
            show ∀ a, a + 4 * (2 * j) = a + 8 * j from fun a => by rw [← Nat.mul_assoc],
            show ∀ a, a + 4 * (2 * j + 1) = a + 8 * j + 4 from fun a => by
              rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_assoc]] using hIteJ))
  · clear hc; frecipe split_ret0
    have hge8N : 8 ≤ (rdU32At pkgBs opOff).toNat := by
      rwa [UInt32.toNat_toBitVec, u32_toNat_mod64, show (8 : BitVec 64).toNat = 8 from rfl] at hc
    clear hc; c0_hsplit_nobound
    · -- Cases 8, 9, 10: shl/lshr/ashr(w=p0, nw=p1, a=p2, s=p3)
      have hle10N : (rdU32At pkgBs opOff).toNat ≤ 10 := u32_le_lit_of_mod (by decide) hc
      have h8910 : (rdU32At pkgBs opOff).toNat = 8 ∨ (rdU32At pkgBs opOff).toNat = 9 ∨
          (rdU32At pkgBs opOff).toNat = 10 := eq_of_ge_le3 hge8N hle10N
      have hOp20 : opOff + 20 ≤ pkgBs.length := by
        rcases h8910 with h | h | h <;> rwa [h, show w2agOpBytes _ _ = 20 from rfl] at hOpEnd
      clear hc; c0_hfast_nogrp_nobound
      refine wp_load_u32_off 16 rfl hOp20 hP64 rfl hmP ?_
      let p3 := (rdU32At pkgBs (opOff + 16)).toNat
      frecipe split_ret0; have hOutWEq : outW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0
      have hp024 : p0 < 2 ^ 24 := by
        rwa [UInt32.toNat_toBitVec, u32_toNat_mod64,
          show (0x1000000 : BitVec 64).toNat = 2 ^ 24 from rfl] at hc
      clear hc; frecipe split_ret0
      have hp124 : p1 < 2 ^ 24 := by
        rwa [UInt32.toNat_toBitVec, u32_toNat_mod64,
          show (0x1000000 : BitVec 64).toNat = 2 ^ 24 from rfl] at hc
      clear hc; frecipe split_ret0; have haLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc
      clear hc; frecipe split_ret0; have hsLt : p3 < 1 + s := u32_lt_1add_of_mod h1s64 hc
      clear hc; c0_hfast_nogrp_nobound
      refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) haLt)
        (step_fit (slot_lt_nSl haLt hSlLt) hMetaBd) hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 16)) hsLt)
        (step_fit (slot_lt_nSl hsLt hSlLt) hMetaBd) hW64 rfl hmW ?_
      let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let aW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      let sOff := mwwSlotLitOff witBs nFns nFr (slotBase + p3)
      let sW := mwwSlotWidth witBs nFns nFr (slotBase + p3)
      have haFit : aOff + aW ≤ nSL := hPrior p2 haLt; have hsFit : sOff + sW ≤ nSL := hPrior p3 hsLt
      frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0; have hsW : sW = p1 := u32_toNat_eq_of_setWidth64 hc; clear hc
      have h3pLt52 : 3 * p0 * p1 < 2 ^ 52 := Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left hp024 (by decide)) hp124)
        (by decide)
      frecipe split_ret0
      have haxFit : ax0 + 3 * p1 * p0 ≤ nAux := by
        have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
        have h3eq : 3 * p1 * p0 = 3 * p0 * p1 := by
          rw [Nat.mul_assoc, Nat.mul_comm p1 p0, ← Nat.mul_assoc]
        simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
        rwa [show (3 : BitVec 64).toNat = 3 from rfl,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 3 (Nat.le_of_lt hp0Lt))
            (by decide)), show p0 * 3 * p1 = 3 * p1 * p0 by rw [Nat.mul_comm p0 3, ← h3eq],
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add haxLt (h3eq ▸ h3pLt52))
            (by decide))] at hc
      clear hc; c0_hfast_nogrp_nobound; let kind := (rdU32At pkgBs opOff).toNat - 8
      have hKind3 : kind < 3 := by
        rcases h8910 with h | h | h <;> dsimp only [kind] <;> rw [h] <;> decide
      have h12 : 12 * p0 * p1 = 4 * (3 * p1 * p0) := by
        rw [show 12 * p0 = 4 * (3 * p0) from Nat.mul_assoc 4 3 p0, Nat.mul_assoc, Nat.mul_assoc,
          Nat.mul_comm p0 p1, ← Nat.mul_assoc]
        exact Nat.mul_assoc 4 3 (p1 * p0) |>.trans (by rw [Nat.mul_assoc])
      exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
        dsimp only [vals, Arg.val]
        exact hSh _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * sOff,
          slBase + 4 * outOff, auxBase + 4 * ax0, p0, p1, kind, _, _, hAGWf, hW64, hp024, hp124,
          hKind3, sec4_fit (haW ▸ haFit) hSlBaseLt, sec4_fit (hsW ▸ hsFit) hSlBaseLt,
          sec4_fit (hOutWEq ▸ hOutFit') hSlBaseLt, h12 ▸ sec4_fit haxFit hAuxBaseLt,
          hSlotLitPtr p2 haLt, hSlotLitPtr p3 hsLt, hOutPtr,
          hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _) haxFit), by
            rw [extuw_toBitVec, extuw_toBitVec, extuw_toBitVec,
              bv64_sub_lit _ 8 hge8N (u32_lt64 _),
              bv64_shl_nat (n := p1) (s := 24) (Nat.lt_of_lt_of_le
                (Nat.mul_lt_mul_of_pos_right hp124 (by decide)) (by decide)),
              bv64_shl_nat (n := kind) (s := 48) (Nat.lt_of_lt_of_le
                (Nat.mul_lt_mul_of_pos_right hKind3 (by decide)) (by decide)),
              bv64_pack_shift hp024 hp124 hKind3],
          hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun h2 =>
            ⟨h2.1, mwShift_to_modOpPost hCMag h8910 hOutFit hOutBd hOutWEq hp024 hp124 haLt hsLt
              haW hsW haxFit h2.2⟩⟩⟩) hQ
    · -- Cases 11 (eq), 12 (ult), 13 (slt)
      have hGt10N : 11 ≤ (rdU32At pkgBs opOff).toNat := by
        rw [UInt32.toNat_toBitVec, u32_toNat_mod64, show (10 : BitVec 64).toNat = 10 from rfl] at hc
        exact Nat.lt_of_not_ge hc
      clear hc; frecipe split_ret0
      have hOutWEq : outW = 1 := u32_toNat_eq_of_setWidth64_lit 1 (by decide) hc
      clear hc; frecipe split_ret0; have haLt : p1 < 1 + s := u32_lt_1add_of_mod h1s64 hc
      clear hc; frecipe split_ret0; have hbLt : p2 < 1 + s := u32_lt_1add_of_mod h1s64 hc
      clear hc; c0_hfast_nogrp_nobound
      refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 8)) haLt)
        (step_fit (slot_lt_nSl haLt hSlLt) hMetaBd) hW64 rfl hmW ?_; c0_hfast_nogrp_nobound
      refine wp_load_u32_2 (hSlotMetaPtr (rdU32At pkgBs (opOff + 12)) hbLt)
        (step_fit (slot_lt_nSl hbLt hSlLt) hMetaBd) hW64 rfl hmW ?_
      let aOff := mwwSlotLitOff witBs nFns nFr (slotBase + p1)
      let aW := mwwSlotWidth witBs nFns nFr (slotBase + p1)
      let bOff := mwwSlotLitOff witBs nFns nFr (slotBase + p2)
      let bW := mwwSlotWidth witBs nFns nFr (slotBase + p2)
      have haFit : aOff + aW ≤ nSL := hPrior p1 haLt; have hbFit : bOff + bW ≤ nSL := hPrior p2 hbLt
      frecipe split_ret0; have haW : aW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      frecipe split_ret0; have hbW : bW = p0 := u32_toNat_eq_of_setWidth64 hc; clear hc
      c0_hsplit_nobound
      · -- Case 11: eq
        have hTag11 : (rdU32At pkgBs opOff).toNat = 11 :=
          u32_toNat_eq_of_setWidth64_lit 11 (by decide) hc
        clear hc; frecipe split_ret0
        have haxFit : ax0 + 4 * p0 ≤ nAux := by
          have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
          rwa [extuw_toBitVec, bv64_shl2 (mul_u32_le_lt64 4 hp0Lt rfl), BitVec.toNat_ofNat,
            UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, u32_toNat_mod64,
            Nat.mod_eq_of_lt (mul_u32_le_lt64 4 hp0Lt rfl),
            Nat.mod_eq_of_lt (add_mul_u32_lt64 4 haxLt hp0Lt rfl)] at hc
        exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
          dsimp only [vals, Arg.val]
          exact hEq _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
            slBase + 4 * outOff, auxBase + 4 * ax0, p0, _, _, hAGWf, hW64, hp0Lt,
            sec4_fit (haW ▸ haFit) hSlBaseLt, sec4_fit (hbW ▸ hbFit) hSlBaseLt,
            sec4_fit (hOutWEq ▸ hOutFit') hSlBaseLt,
            Nat.mul_assoc 4 4 p0 ▸ sec4_fit haxFit hAuxBaseLt,
            hSlotLitPtr p1 haLt, hSlotLitPtr p2 hbLt, hOutPtr,
            hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _) haxFit), extuw_toBitVec _, hmC, hmW,
            fun rc h => ⟨rfl, h.imp_right fun h2 =>
              ⟨h2.1, mwEq_to_modOpPost hCMag hTag11 hOutFit hOutBd hOutWEq haLt hbLt haW hbW
                haxFit h2.2⟩⟩⟩) hQ
      · -- Cases 12 (ult) & 13 (slt)
        have hNe11 : (rdU32At pkgBs opOff).toNat ≠ 11 := fun h =>
          hc (by rw [extuw_toBitVec, h]; rfl)
        clear hc; frecipe split_ret0
        have hLe13 : (rdU32At pkgBs opOff).toNat ≤ 13 := u32_le_lit_of_mod (by decide) hc
        have hGe12 : 12 ≤ (rdU32At pkgBs opOff).toNat := Nat.lt_of_le_of_ne hGt10N hNe11.symm
        have h1213 : (rdU32At pkgBs opOff).toNat = 12 ∨ (rdU32At pkgBs opOff).toNat = 13 :=
          eq_of_ge_le2 hGe12 hLe13
        clear hc; frecipe split_ret0
        have haxFit : ax0 + 9 * p0 ≤ nAux := by
          have haxLt := (rdU32At witBs (metaBase + 12 * gSlot + 8)).toNat_lt
          simp only [UInt32.toNat_toBitVec, u32_toNat_mod64] at hc
          rwa [show (9 : BitVec 64).toNat = 9 from rfl, Nat.mul_comm p0 9,
            Nat.mod_eq_of_lt (add_mul_u32_lt64 9 haxLt hp0Lt rfl)] at hc
        clear hc; c0_hfast_nogrp_nobound; let isSlt : Bool := (rdU32At pkgBs opOff).toNat == 13
        have hSltBit : (rdU32At pkgBs opOff).toNat - 12 = if isSlt then 1 else 0 := by
          rcases h1213 with h | h <;> simp [isSlt, h]
        have hSltLt2 : (rdU32At pkgBs opOff).toNat - 12 < 2 := by
          rcases h1213 with h | h <;> rw [h] <;> decide
        exact stepCall_tail (P := ModOpPost pkgBs cecBs witBs fnIdx fr slotBase s opOff) (by
          dsimp only [vals, Arg.val]
          exact hCmp _ m _ X ⟨cecBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff,
            slBase + 4 * outOff, auxBase + 4 * ax0, p0, isSlt, _, _, hAGWf, hW64, hp0Lt,
            sec4_fit (haW ▸ haFit) hSlBaseLt, sec4_fit (hbW ▸ hbFit) hSlBaseLt,
            sec4_fit (hOutWEq ▸ hOutFit') hSlBaseLt,
            Nat.mul_assoc 4 9 p0 ▸ sec4_fit haxFit hAuxBaseLt,
            hSlotLitPtr p1 haLt, hSlotLitPtr p2 hbLt, hOutPtr,
            hAuxPtrOf (Nat.le_trans (Nat.le_add_right _ _) haxFit), by
              rw [extuw_toBitVec, extuw_toBitVec, bv64_shl1 (mul_u32_le_lt64 2 hp0Lt rfl),
                bv64_sub_lit _ 12 hGe12 (u32_lt64 _),
                bv64_or_2mul_bit (Nat.lt_of_lt_of_le (Nat.add_lt_add
                  (Nat.mul_lt_mul_of_pos_left hp0Lt (by decide)) hSltLt2) (by decide)) hSltLt2,
                hSltBit],
            hmC, hmW, fun rc h => ⟨rfl, h.imp_right fun h2 =>
              ⟨h2.1, mwCmp_to_modOpPost hCMag h1213 hOutFit hOutBd hOutWEq haLt hbLt haW hbW
                haxFit h2.2⟩⟩⟩) hQ

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
