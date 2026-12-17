/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_der_parse_int32`

Proves `ecdsa_der_parse_int32_wp` against `ecdsaDerParseInt32Spec ro`, refining
`Ref.ecdsaDerParseInt32` (strict canonical positive ASN.1 DER `INTEGER` parser `≤ 32` B magnitude,
leaving memory unchanged on every rejection path).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

private theorem cbs_At_eq_cells (p : BitVec 64) (cbs : CBS) :
    Eq (cbs.At p) = (cell64 p cbs.data ⋆ cell64 (p + 8#64) cbs.len) := by
  have hbytes : cbs.toBytes = Int.toBytes 8 cbs.data.toInt ++ Int.toBytes 8 cbs.len.toInt := rfl
  have hAt : cbs.At p = (Int.toBytes 8 cbs.data.toInt ++ Int.toBytes 8 cbs.len.toInt).At p := by
    change cbs.toBytes.At p = _; rw [hbytes]
  rw [hAt, Mem.At_append_sep _ _ p (by simp [Int.toBytes_length])]
  simp only [Int.toBytes_length, cell64]

private theorem byte_hi_bit_bv32 (b : UInt8) :
    decide (BitVec.setWidth 32 b.toBitVec &&& (128 : BitVec 32) ≠ (0 : BitVec 32)) =
      ((b &&& 0x80) != 0) := by
  by_cases h : ((b &&& 0x80) != 0) = true
  · rw [h]; simp only [decide_eq_true_eq]; intro hz
    have hnz : (b &&& 0x80) ≠ 0 := bne_iff_ne.mp h
    apply hnz; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hbv : (b &&& 0x80).toBitVec = b.toBitVec &&& 128#8 := rfl
    rw [hbv, BitVec.toNat_and]
    have := congrArg BitVec.toNat hz
    simpa [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.toBitVec.isLt] using this
  · simp only [Bool.not_eq_true] at h; rw [h]
    simp only [decide_eq_false_iff_not, Classical.not_not]; apply BitVec.eq_of_toNat_eq
    have h0 : (b &&& 0x80) = 0 := by
      by_cases hbz : (b &&& 0x80) = 0
      · exact hbz
      · exact absurd (bne_iff_ne.mpr hbz) (by rw [h]; decide)
    have h0n : (b.toBitVec &&& 128#8).toNat = 0 := by
      have hbv : (b &&& 0x80).toBitVec = b.toBitVec &&& 128#8 := rfl
      rw [← hbv, h0]; rfl
    simpa [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.toBitVec.isLt] using h0n

private theorem byte_hi_bit_zero_bv32 (b : UInt8) :
    decide (BitVec.setWidth 32 b.toBitVec &&& (128 : BitVec 32) = (0 : BitVec 32)) =
      ((b &&& 0x80) == 0) := by
  have h := byte_hi_bit_bv32 b
  by_cases hb : (b &&& 0x80) = 0
  · have h1 : ((b &&& 0x80) != 0) = false := by simp [hb]
    have h2 : ((b &&& 0x80) == 0) = true := by simp [hb]
    rw [h1] at h; simp only [decide_eq_false_iff_not, Classical.not_not] at h
    rw [h2]; exact decide_eq_true h
  · have h1 : ((b &&& 0x80) != 0) = true := bne_iff_ne.mpr hb
    have h2 : ((b &&& 0x80) == 0) = false := beq_eq_false_iff_ne.mpr hb
    rw [h1] at h; simp only [decide_eq_true_eq] at h
    rw [h2]; exact decide_eq_false h

private theorem byte_eq_bv32 (b c : UInt8) :
    (BitVec.setWidth 32 b.toBitVec == BitVec.setWidth 32 c.toBitVec) = (b == c) := by
  by_cases h : b = c
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr h]; apply beq_eq_false_iff_ne.mpr; intro heq; apply h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat heq
    simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt b.toBitVec.isLt,
      Nat.mod_eq_of_lt c.toBitVec.isLt] using this

private theorem ecdsaDerParseInt32_02 (len0 : UInt8) (rest : List UInt8) :
    ecdsaDerParseInt32 (0x02 :: len0 :: rest) =
      let ilen := len0.toNat
      if ilen == 0 || ilen ≥ 0x80 || ilen > 33 || rest.length < ilen then none
      else
        let val := rest.take ilen
        let rem := rest.drop ilen
        match val with
        | [] => none
        | [0x00] => none
        | b0 :: tl =>
          if (b0 &&& 0x80) != 0 then none
          else if b0 == 0x00 then
            match tl with
            | b1 :: _ =>
              if (b1 &&& 0x80) == 0 || tl.length > 32 then none
              else some (List.replicate (32 - tl.length) 0 ++ tl, rem)
            | [] => none
          else if val.length > 32 then none
          else some (List.replicate (32 - val.length) 0 ++ val, rem) := rfl

private theorem ecdsaDerParseInt32_lt3 {bs : List UInt8} (h : bs.length < 3) :
    ecdsaDerParseInt32 bs = none := by
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · rfl
  · unfold ecdsaDerParseInt32; split
    · rename_i he; cases he
    · rfl
  · by_cases ha : a = 0x02
    · subst ha; rw [ecdsaDerParseInt32_02]; dsimp only
      simp only [List.length_nil]
      have ht : (b.toNat == 0 || decide (b.toNat ≥ 0x80) || decide (b.toNat > 33) ||
          decide (0 < b.toNat)) = true := by
        by_cases h0 : b.toNat = 0 <;> simp [h0] <;> omega
      simp only [ht, ↓reduceIte]
    · unfold ecdsaDerParseInt32; split
      · rename_i he; injection he with h1; exact absurd h1 ha
      · rfl
  · simp at h; omega

private theorem parseInt32_gt32_none {len0 v0 : UInt8} {rest1 : List UInt8}
    {off : Nat} (hgeIlen : len0.toNat ≤ (v0 :: rest1).length)
    (hhdrF : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
      decide (len0.toNat > 33) || decide ((v0 :: rest1).length < len0.toNat)) = false)
    (hneg : ((v0 &&& 0x80) != 0) = false)
    (hoffEq : off = if v0 = 0 then 1 else 0) (hmagGt32 : 32 < len0.toNat - off) :
    ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: rest1) = none := by
  have hvalCons : (v0 :: rest1).take len0.toNat = v0 :: rest1.take (len0.toNat - 1) := by
    cases h : len0.toNat with
    | zero => simp [h] at hhdrF
    | succ k => simp
  have hv0Ne : v0 ≠ 0 := by intro hz; rw [ite_eq_left hz] at hoffEq; simp at hhdrF; omega
  rw [ecdsaDerParseInt32_02]; dsimp only
  rw [hhdrF]; simp only [Bool.false_eq_true, ↓reduceIte, hvalCons]
  cases htl : rest1.take (len0.toNat - 1) with
  | nil =>
    have : (v0 :: rest1.take (len0.toNat - 1)).length = len0.toNat := by
      rw [← hvalCons, List.length_take]; simp only [List.length_cons] at hgeIlen ⊢; omega
    rw [htl] at this; simp at this; omega
  | cons b1 tl1 =>
    split
    · rename_i he; cases he
    · rename_i he; cases he
    · rename_i b0 tl _ he; injection he with hb0 htl'; subst hb0; subst htl'
      rw [hneg, show (v0 == 0) = false by exact beq_eq_false_iff_ne.mpr hv0Ne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hvl : (v0 :: b1 :: tl1).length = len0.toNat := by
        rw [← htl, ← hvalCons, List.length_take]; simp only [List.length_cons] at hgeIlen ⊢; omega
      have hgt32 : len0.toNat > 32 := by rw [ite_eq_right hv0Ne] at hoffEq; omega
      simp [hvl, hgt32]

private theorem parseInt32_valid_eq {len0 v0 : UInt8} {rest1 : List UInt8}
    {off : Nat} (hgeIlen : len0.toNat ≤ (v0 :: rest1).length)
    (hhdrF : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
      decide (len0.toNat > 33) || decide ((v0 :: rest1).length < len0.toNat)) = false)
    (hneg : ((v0 &&& 0x80) != 0) = false)
    (hnot5 : ¬(2 ≤ len0.toNat ∧ v0 = 0 ∧
      ∀ (h2 : 2 ≤ len0.toNat), ((rest1[0]'(by simp at hgeIlen; omega)) &&& 0x80) = 0))
    (hnot6 : ¬(len0.toNat = 1 ∧ v0 = 0))
    (hoffEq : off = if v0 = 0 then 1 else 0) (hmagLe32 : len0.toNat - off ≤ 32) :
    let magLen := len0.toNat - off
    let padLen := 32 - magLen
    let magBs := ((v0 :: rest1).drop off).take magLen
    let rem := (v0 :: rest1).drop len0.toNat
    ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: rest1) =
      some (List.replicate padLen 0 ++ magBs, rem) := by
  intro magLen padLen magBs rem
  have hlenPos : 0 < len0.toNat := by
    cases h : len0.toNat with
    | zero => simp [h] at hhdrF
    | succ _ => omega
  have hvalCons : (v0 :: rest1).take len0.toNat = v0 :: rest1.take (len0.toNat - 1) := by
    cases h : len0.toNat with
    | zero => omega
    | succ k => simp
  rw [ecdsaDerParseInt32_02]; dsimp only
  rw [hhdrF]; simp only [Bool.false_eq_true, ↓reduceIte, hvalCons]
  by_cases hv0 : v0 = 0
  · subst hv0
    have hge2 : 2 ≤ len0.toNat := by
      by_cases h1 : len0.toNat = 1
      · exact absurd ⟨h1, rfl⟩ hnot6
      · omega
    rcases rest1 with _ | ⟨v1, rest2⟩
    · simp at hgeIlen; omega
    have htlCons : (v1 :: rest2).take (len0.toNat - 1) =
        v1 :: rest2.take (len0.toNat - 2) := by
      cases h : len0.toNat - 1 with
      | zero => omega
      | succ k => simp only [List.take_succ_cons]; congr 2; omega
    have hv1Hi : ((v1 &&& 0x80) == 0) = false := by
      apply beq_eq_false_iff_ne.mpr; intro hz
      apply hnot5; exact ⟨hge2, rfl, fun _ => hz⟩
    have hoff1 : off = 1 := by simp [hoffEq]
    have htlL : (v1 :: rest2.take (len0.toNat - 2)).length = magLen := by
      rw [← htlCons, List.length_take]
      simp only [List.length_cons] at hgeIlen ⊢
      dsimp only [magLen]; rw [hoff1]; omega
    rw [htlCons]
    split
    · rename_i he; cases he
    · rename_i he; cases he
    · rename_i b0 tl _ he; injection he with hb0 htl'; subst hb0; subst htl'
      simp only [hneg, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        hv1Hi, show ¬ (magLen > 32) by omega, htlL, decide_false, Bool.or_self]
      simp only [padLen, magBs, hoff1, rem, List.drop_succ_cons, List.drop_zero]
      congr 1; congr 1; congr 1
      dsimp only [magLen]; rw [hoff1, ← htlCons]
  · have hoff0 : off = 0 := by simp [hoffEq, hv0]
    have hv0F : (v0 == 0) = false := beq_eq_false_iff_ne.mpr hv0
    have hvl : (v0 :: rest1.take (len0.toNat - 1)).length = magLen := by
      rw [← hvalCons, List.length_take]; simp only [List.length_cons] at hgeIlen ⊢
      dsimp only [magLen]; omega
    cases htl : rest1.take (len0.toNat - 1) with
    | nil =>
      have hlen1 : len0.toNat = 1 := by
        rw [htl] at hvl; simp only [List.length_cons, List.length_nil] at hvl
        dsimp only [magLen] at hvl; omega
      have hne00 : [v0] ≠ [0x00] := fun h => hv0 (List.cons.inj h).1
      split
      · rename_i he; cases he
      · rename_i he; exact absurd he hne00
      · rename_i b0 tl _ he; injection he with hb0 htl'
        subst hb0; subst htl'
        simp only [hneg, hv0F, Bool.false_eq_true, ↓reduceIte,
          List.length_singleton, show ¬(1 > 32) by decide]
        congr 1; simp [padLen, magBs, hoff0, magLen, hlen1, rem]
    | cons b1 tl1 =>
      split
      · rename_i he; cases he
      · rename_i he; cases he
      · rename_i b0 tl _ he; injection he with hb0 htl'
        subst hb0; subst htl'
        rw [hneg, hv0F]
        simp only [Bool.false_eq_true, ↓reduceIte,
          show (v0 :: b1 :: tl1).length = magLen by rw [← htl]; exact hvl,
          show ¬ (magLen > 32) by omega]
        congr 1; simp [padLen, magBs, hoff0, ← htl, ← hvalCons, rem]
        dsimp only [magLen]; rw [hoff0, Nat.sub_zero]

private theorem parseInt32_frSlice {ro : RoState} {m1 : Mem 64} {R F : Mem 64 → Prop}
    {data : BitVec 64} {len0 v0 : UInt8} {rest1 : List UInt8} {off magLen : Nat}
    (hoffLe : off + magLen ≤ (v0 :: rest1).length)
    (hbsLe : (0x02 :: len0 :: v0 :: rest1).length ≤ 2 ^ 64)
    (hfr1 : EcdsaFrameReadable ro m1 R data (0x02 :: len0 :: v0 :: rest1)) :
    let magBs := ((v0 :: rest1).drop off).take magLen
    (∀ mr, (F ⋆ R) mr → ∃ R', (Eq (magBs.At (data + BitVec.ofNat 64 (2 + off))) ⋆ R') mr) ∨
      (m1.inter ro.mem = ∅ ∧ ∃ R_ro,
        (Eq (magBs.At (data + BitVec.ofNat 64 (2 + off))) ⋆ R_ro) ro.mem) := by
  intro magBs
  have hmagDrop : ((0x02 :: len0 :: v0 :: rest1).drop (2 + off)).take magLen = magBs := by
    dsimp only [magBs]
    rw [← List.drop_drop, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
  rcases hfr1 with hram | ⟨hdisj1, R_ro, hro⟩
  · left; intro mr hmr
    obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmr : (R ⋆ F) mr)
    obtain ⟨R0, hR0⟩ := hram mR hmRP
    obtain ⟨R1, hR1⟩ := ecdsaRamReadable_slice ⟨R0, hR0⟩
      (off := 2 + off) (len := magLen) (by simp only [List.length_cons] at hoffLe ⊢; omega) hbsLe
    rw [hmagDrop] at hR1
    exact ⟨R1 ⋆ _, by have h := sep_subst_eq_l hmREq hR1; fperm h⟩
  · right; refine ⟨hdisj1, ?_⟩
    obtain ⟨R1, hR1⟩ := ecdsaRamReadable_slice ⟨R_ro, hro⟩
      (off := 2 + off) (len := magLen) (by simp only [List.length_cons] at hoffLe ⊢; omega) hbsLe
    rw [hmagDrop] at hR1; exact ⟨R1, hR1⟩

private theorem parseInt32_pad_zero {outPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (region outPtr 0 ⋆ F) m) :
    (Eq ((List.replicate 0 (0 : UInt8)).At outPtr) ⋆ F) m := by
  simp only [List.replicate_zero]
  have h1 : (emp ⋆ F) m := sep_mono (fun mx hx => region_len0 outPtr 0 rfl mx hx) h
  exact sep_mono (fun mx hx => bytes_nil_imp outPtr mx hx) h1

private theorem parseInt32_step5_none {len0 v0 v1 : UInt8} {rest2 : List UInt8}
    (hge2 : 2 ≤ len0.toNat) (hv0 : v0 = 0)
    (hhdrF : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
      decide (len0.toNat > 33) || decide ((v0 :: v1 :: rest2).length < len0.toNat)) = false)
    (hv1z : ((v1 &&& 0x80) == 0) = true) :
    ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: v1 :: rest2) = none := by
  have hvalCons : (v0 :: v1 :: rest2).take len0.toNat =
      v0 :: (v1 :: rest2).take (len0.toNat - 1) := by
    cases h : len0.toNat with
    | zero => omega
    | succ k => simp
  have htlCons : (v1 :: rest2).take (len0.toNat - 1) = v1 :: rest2.take (len0.toNat - 2) := by
    cases h : len0.toNat - 1 with
    | zero => omega
    | succ k => simp only [List.take_succ_cons]; congr 2; omega
  rw [ecdsaDerParseInt32_02]; dsimp only
  rw [hhdrF]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hvalCons, htlCons, hv0]; simp [hv1z]

private theorem parseInt32_fin_mem {seqPtr outPtr : BitVec 64} {cbs : CBS}
    {len0 v0 : UInt8} {rest1 magBs : List UInt8} {padLen : Nat} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hgeIlen : len0.toNat ≤ (v0 :: rest1).length) (hbsLt : (0x02 :: len0 :: v0 :: rest1).length <
      2 ^ 64)
    (hmagL : magBs.length = 32 - padLen) (hpadLe : padLen ≤ 32)
    (hilenNat : (BitVec.setWidth 64 len0.toBitVec).toNat = len0.toNat)
    (hm4 : (cell64 (seqPtr + 8#64) (cbs.len - ((2 : BitVec 64) +
      BitVec.setWidth 64 len0.toBitVec)) ⋆
        cell64 seqPtr (cbs.data + (2 : BitVec 64) + BitVec.setWidth 64 len0.toBitVec) ⋆
        Eq (magBs.At (outPtr + BitVec.ofNat 64 padLen)) ⋆
        Eq ((List.replicate padLen (0 : UInt8)).At outPtr) ⋆ R) m2) :
    let rem := (v0 :: rest1).drop len0.toNat
    let adv := BitVec.ofNat 64 ((0x02 :: len0 :: v0 :: rest1).length - rem.length)
    let cbs' : CBS := { data := cbs.data + adv, len := cbs.len - adv }
    (Eq (cbs'.At seqPtr) ⋆ Eq ((List.replicate padLen 0 ++ magBs).At outPtr) ⋆ R) m2 := by
  intro rem adv cbs'
  have h2add : ((2 : BitVec 64) + BitVec.setWidth 64 len0.toBitVec).toNat = 2 + len0.toNat := by
    rw [BitVec.toNat_add, hilenNat, show (2 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by simp only [List.length_cons] at hgeIlen hbsLt; omega)]
  have hadvEq : (2 : BitVec 64) + BitVec.setWidth 64 len0.toBitVec = adv := by
    apply BitVec.eq_of_toNat_eq; rw [h2add, BitVec.toNat_ofNat]
    have hremL : rem.length = (v0 :: rest1).length - len0.toNat := by simp [rem]
    have hsub : (0x02 :: len0 :: v0 :: rest1).length - rem.length = 2 + len0.toNat := by
      rw [hremL]; simp at hgeIlen ⊢; omega
    rw [hsub, Nat.mod_eq_of_lt (by simp at hbsLt; omega)]
  have hdataEq : cbs.data + (2 : BitVec 64) + BitVec.setWidth 64 len0.toBitVec = cbs.data + adv :=
    by
    rw [BitVec.add_assoc, hadvEq]
  rw [hdataEq, hadvEq] at hm4
  rw [cbs_At_eq_cells, Mem.At_append_sep _ _ outPtr
    (by rw [List.length_replicate, hmagL]; omega), List.length_replicate]
  fperm hm4

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_der_parse_int32`. -/
public theorem ecdsa_der_parse_int32_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ a m Q X, ecdsaDerParseInt32Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_der_parse_int32_body a m Q X := by
  rintro ⟨seqPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, bs, R, hlen, hm0, hfr, hQ⟩
  unfold Func.wpRoInd ecdsa_der_parse_int32_body
  have hmCells : (cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len ⋆
      region outPtr 32 ⋆ R) m := by
    have h := hm0; rw [cbs_At_eq_cells] at h; fperm h
  have hldData : loadVal (roLoadMem ro.mem m) i64 seqPtr = some cbs.data :=
    load_cell64_ro (by fperm hmCells)
  have hldLen : loadVal (roLoadMem ro.mem m) i64 (seqPtr + 8#64) = some cbs.len :=
    load_cell64_ro (by fperm hmCells)
  have hbsLt : bs.length < 2 ^ 64 := hlen ▸ cbs.len.isLt
  have hbsLe : bs.length ≤ 2 ^ 64 := Nat.le_of_lt hbsLt
  have hbr : BytesReadable ro m cbs.data bs :=
    ecdsaFrameReadable_to_bytesReadable (by fperm hm0 : ((Eq (cbs.At seqPtr) ⋆ region outPtr 32) ⋆
      R) m) hfr
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
    CmpOp.evalBits, i8, i32, i64]
  -- 1. `if (seq->len < 3 || seq->data[0] != 0x02) return 0;`
  refine ⟨cbs.len, hldLen, ?_⟩
  by_cases hlt3 : bs.length < 3
  · have hUlt : cbs.len.ult (3 : BitVec 64) = true := by
      simp only [BitVec.ult, ← hlen, show (3 : BitVec 64).toNat = 3 from rfl, decide_eq_true_eq]
      exact hlt3
    have hnone : ecdsaDerParseInt32 bs = none := ecdsaDerParseInt32_lt3 hlt3
    rw [hnone] at hQ
    exact ⟨fun _ => hQ, fun hf => absurd (hUlt.symm.trans hf) (by decide)⟩
  · have hUltF : cbs.len.ult (3 : BitVec 64) = false := by
      simp only [BitVec.ult, ← hlen, show (3 : BitVec 64).toNat = 3 from rfl,
        decide_eq_false_iff_not]
      omega
    refine ⟨fun ht => absurd (hUltF.symm.trans ht) (by decide), fun _ => ?_⟩
    rcases bs with _ | ⟨t0, _ | ⟨len0, rest⟩⟩ <;> try (simp at hlt3; done)
    have hrestPos : 1 ≤ rest.length := by simp at hlt3; omega
    have hld0 : loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.signExtend 64 (0 : BitVec 32)) =
        some t0.toBitVec := by
      rw [hse0, BitVec.add_zero]
      have h := load_byte_of_bytesReadable hbr (i := 0) (by simp) hbsLt
      simpa using h
    refine ⟨cbs.data, hldData, t0.toBitVec, hld0, ?_⟩
    by_cases ht2 : t0 = 0x02
    · subst ht2
      have hneF : (BitVec.setWidth 32 (0x02 : UInt8).toBitVec != (2 : BitVec 32)) = false := by
        decide
      refine ⟨fun ht => absurd (hneF.symm.trans ht) (by decide), fun _ => ?_⟩
      -- 2. `u8 len0 = seq->data[1]; if (len0 == 0 || len0 >= 0x80) return 0;`
      have hld1 : loadVal (roLoadMem ro.mem m) i8 (cbs.data + BitVec.signExtend 64
        (1 : BitVec 32)) =
          some len0.toBitVec := by
        rw [hse1]; exact load_byte_of_bytesReadable hbr (i := 1) (by simp) hbsLt
      refine ⟨cbs.data, hldData, len0.toBitVec, hld1, ?_⟩
      by_cases hlen0Bad : len0.toNat = 0 ∨ 128 ≤ len0.toNat
      · have hnone : ecdsaDerParseInt32 (0x02 :: len0 :: rest) = none := by
          rw [ecdsaDerParseInt32_02]; dsimp only
          have ht : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
              decide (len0.toNat > 33) || decide (rest.length < len0.toNat)) = true := by
            rcases hlen0Bad with h | h <;> simp [h]
          rw [ht]; rfl
        rw [hnone] at hQ
        by_cases hz : len0 = 0
        · subst hz; exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
        · have hne0 : (BitVec.setWidth 32 len0.toBitVec == (0 : BitVec 32)) = false := by
            change (BitVec.setWidth 32 len0.toBitVec == BitVec.setWidth 32 (0 : UInt8).toBitVec) =
              false
            rw [byte_eq_bv32, beq_eq_false_iff_ne.mpr hz]
          have hge128 : (128 : BitVec 32).ule (BitVec.setWidth 32 len0.toBitVec) = true := by
            simp only [BitVec.ule, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_trans len0.toBitVec.isLt (by decide : 256 < 2 ^ 32)),
              show (128 : BitVec 32).toNat = 128 from rfl, decide_eq_true_eq]
            have hnz : len0.toNat ≠ 0 := fun h =>
              hz (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
            exact hlen0Bad.resolve_left hnz
          refine ⟨fun ht => absurd (hne0.symm.trans ht) (by decide), fun _ => ?_⟩
          exact ⟨fun _ => hQ, fun hf => absurd (hge128.symm.trans hf) (by decide)⟩
      · have hlen0Pos : 1 ≤ len0.toNat := by omega
        have hlen0Lt128 : len0.toNat < 128 := by omega
        have hne0 : (BitVec.setWidth 32 len0.toBitVec == (0 : BitVec 32)) = false := by
          have hne : len0 ≠ 0 := fun h => by subst h; simp at hlen0Pos
          change (BitVec.setWidth 32 len0.toBitVec == BitVec.setWidth 32 (0 : UInt8).toBitVec) =
            false
          rw [byte_eq_bv32, beq_eq_false_iff_ne.mpr hne]
        have hlt128 : (128 : BitVec 32).ule (BitVec.setWidth 32 len0.toBitVec) = false := by
          simp only [BitVec.ule, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (Nat.lt_trans len0.toBitVec.isLt (by decide : 256 < 2 ^ 32)),
            show (128 : BitVec 32).toNat = 128 from rfl, decide_eq_false_iff_not]
          exact Nat.not_le.mpr hlen0Lt128
        refine ⟨fun ht => absurd (hne0.symm.trans ht) (by decide), fun _ => ?_⟩
        refine ⟨fun ht => absurd (hlt128.symm.trans ht) (by decide), fun _ => ?_⟩
        -- 3. `size_t ilen = len0; if (ilen > 33 || seq->len < 2 + ilen) return 0;`
        let ilenBv : BitVec 64 := BitVec.setWidth 64 len0.toBitVec
        have hilenNat : ilenBv.toNat = len0.toNat := by
          simp [ilenBv]
        by_cases hgt33 : 33 < len0.toNat
        · have hnone : ecdsaDerParseInt32 (0x02 :: len0 :: rest) = none := by
            rw [ecdsaDerParseInt32_02]; dsimp only
            have ht : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
                decide (len0.toNat > 33) || decide (rest.length < len0.toNat)) = true := by
              simp [hgt33]
            rw [ht]; rfl
          rw [hnone] at hQ
          have hultT : (33 : BitVec 64).ult ilenBv = true := by
            simp only [BitVec.ult, hilenNat, show (33 : BitVec 64).toNat = 33 from rfl,
              decide_eq_true_eq]; exact hgt33
          exact ⟨fun _ => hQ, fun hf => absurd (hultT.symm.trans hf) (by decide)⟩
        · have hle33 : len0.toNat ≤ 33 := by omega
          have hultF : (33 : BitVec 64).ult ilenBv = false := by
            simp only [BitVec.ult, hilenNat, show (33 : BitVec 64).toNat = 33 from rfl,
              decide_eq_false_iff_not]; omega
          refine ⟨fun ht => absurd (hultF.symm.trans ht) (by decide), fun _ => ?_⟩
          refine ⟨cbs.len, hldLen, ?_⟩
          have h2add : ((2 : BitVec 64) + ilenBv).toNat = 2 + len0.toNat := by
            rw [BitVec.toNat_add, hilenNat, show (2 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          by_cases hshort : rest.length < len0.toNat
          · have hnone : ecdsaDerParseInt32 (0x02 :: len0 :: rest) = none := by
              rw [ecdsaDerParseInt32_02]; dsimp only
              have ht : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
                  decide (len0.toNat > 33) || decide (rest.length < len0.toNat)) = true := by
                simp [hshort]
              rw [ht]; rfl
            rw [hnone] at hQ
            have hltT : cbs.len.ult ((2 : BitVec 64) + ilenBv) = true := by
              simp only [BitVec.ult, ← hlen, h2add, List.length_cons, decide_eq_true_eq]; omega
            exact ⟨fun _ => hQ, fun hf => absurd (hltT.symm.trans hf) (by decide)⟩
          · have hgeIlen : len0.toNat ≤ rest.length := by omega
            have hltF : cbs.len.ult ((2 : BitVec 64) + ilenBv) = false := by
              simp only [BitVec.ult, ← hlen, h2add, List.length_cons, decide_eq_false_iff_not]
              omega
            refine ⟨fun ht => absurd (hltF.symm.trans ht) (by decide), fun _ => ?_⟩
            -- 4. `const u8 *val = seq->data + 2; if ((val[0] & 0x80) != 0) return 0;`
            rcases rest with _ | ⟨v0, rest1⟩
            · simp at hgeIlen; omega
            have hldV0 : loadVal (roLoadMem ro.mem m) i8
                (cbs.data + (2 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32)) =
                some v0.toBitVec := by
              rw [hse0, BitVec.add_zero]
              exact load_byte_of_bytesReadable hbr (i := 2) (by simp) hbsLt
            refine ⟨cbs.data, hldData, v0.toBitVec, hldV0, ?_⟩
            have hhdrF : (len0.toNat == 0 || decide (len0.toNat ≥ 128) ||
                decide (len0.toNat > 33) || decide ((v0 :: rest1).length < len0.toNat)) = false :=
                  by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by simp at hgeIlen; omega⟩
            have hvalCons : (v0 :: rest1).take len0.toNat = v0 :: rest1.take (len0.toNat - 1) := by
              cases h : len0.toNat with
              | zero => omega
              | succ k => simp
            by_cases hneg : ((v0 &&& 0x80) != 0) = true
            · have hnone : ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: rest1) = none := by
                rw [ecdsaDerParseInt32_02]; dsimp only
                rw [hhdrF]; simp only [Bool.false_eq_true, ↓reduceIte, hvalCons]
                cases htl : rest1.take (len0.toNat - 1) with
                | nil =>
                  by_cases hvz : v0 = 0
                  · subst hvz; rfl
                  · have hne00 : [v0] ≠ [0x00] := fun h => hvz (List.cons.inj h).1
                    split
                    · rfl
                    · rfl
                    · rename_i b0 tl he; injection he with hb0 _; subst hb0; simp [hneg]
                | cons _ _ => simp [hneg]
              rw [hnone] at hQ
              rw [byte_hi_bit_bv32, hneg]
              exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
            · simp only [Bool.not_eq_true] at hneg
              rw [byte_hi_bit_bv32, hneg]
              refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
              -- 5. `if (ilen >= 2 && val[0] == 0 && (val[1] & 0x80) == 0) return 0;`
              -- Followed by `if (ilen == 1 && val[0] == 0) return 0;`
              -- Followed by `off = (val[0] == 0) ? 1 : 0; mag_len = ilen - off; ...`
              -- Shared continuation after the `&&` join block for step 5:
              intro ⟨K_after5, ⟨⟩⟩ hK5
              have hStep6 : ¬(2 ≤ len0.toNat ∧ v0 = 0 ∧
                  ∀ (h2 : 2 ≤ len0.toNat), ((rest1[0]'(by simp at hgeIlen; omega)) &&& 0x80) = 0) →
                  K_after5 () m := fun hnot5 => by
                apply hK5.1
                dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
                  lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
                intro ⟨K_after6, ⟨⟩⟩ hK6
                have hStep7 : ¬(len0.toNat = 1 ∧ v0 = 0) → K_after6 () m := fun hnot6 => by
                  apply hK6.1
                  dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
                    lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
                  intro ⟨K_off, ⟨⟩⟩ hKoff
                  have hOff : ∀ (off : Nat), (off = if v0 = 0 then 1 else 0) →
                      K_off (BitVec.ofNat 64 off, ()) m := fun off hoffEq => by
                    apply hKoff.1
                    dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                      lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64]
                    let magLen := len0.toNat - off
                    have hsubMag : ilenBv - BitVec.ofNat 64 off = BitVec.ofNat 64 magLen := by
                      have hoffLe : off ≤ len0.toNat := by subst hoffEq; split <;> omega
                      apply BitVec.eq_of_toNat_eq
                      simp [BitVec.toNat_sub, hilenNat, BitVec.toNat_ofNat, magLen,
                        Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
                        Nat.mod_eq_of_lt (by omega : len0.toNat - off < 2 ^ 64)]
                      omega
                    rw [hsubMag]
                    have hmagPos : 1 ≤ magLen := by
                      dsimp only [magLen]; subst hoffEq; split
                      · rename_i hv0
                        by_cases h1 : len0.toNat = 1
                        · exact absurd ⟨h1, hv0⟩ hnot6
                        · omega
                      · omega
                    have hmagNzF : (BitVec.ofNat 64 magLen == (0 : BitVec 64)) = false := by
                      apply beq_eq_false_iff_ne.mpr; intro hz
                      have := congrArg BitVec.toNat hz
                      simp [BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : magLen < 2 ^ 64)] at this
                      omega
                    refine ⟨fun ht => absurd (hmagNzF.symm.trans ht) (by decide), fun _ => ?_⟩
                    by_cases hmagGt32 : 32 < magLen
                    · have hgtT : (32 : BitVec 64).ult (BitVec.ofNat 64 magLen) = true := by
                        simp only [BitVec.ult, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : magLen < 2 ^ 64),
                          show (32 : BitVec 64).toNat = 32 from rfl, decide_eq_true_eq]
                        exact hmagGt32
                      have hnone : ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: rest1) = none :=
                        parseInt32_gt32_none hgeIlen hhdrF hneg hoffEq hmagGt32
                      rw [hnone] at hQ
                      exact ⟨fun _ => hQ, fun hf => absurd (hgtT.symm.trans hf) (by decide)⟩
                    · have hmagLe32 : magLen ≤ 32 := by omega
                      have hgtF : (32 : BitVec 64).ult (BitVec.ofNat 64 magLen) = false := by
                        simp only [BitVec.ult, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : magLen < 2 ^ 64),
                          show (32 : BitVec 64).toNat = 32 from rfl, decide_eq_false_iff_not]; omega
                      refine ⟨fun ht => absurd (hgtF.symm.trans ht) (by decide), fun _ => ?_⟩
                      -- Valid canonical positive DER integer! Compute exact `magBs` and `rem`.
                      let padLen := 32 - magLen
                      let magBs := ((v0 :: rest1).drop off).take magLen
                      let rem := (v0 :: rest1).drop len0.toNat
                      have hmagBsL : magBs.length = magLen := by
                        simp only [magBs, List.length_take, List.length_drop, List.length_cons]
                        have : off ≤ len0.toNat := by subst hoffEq; split <;> omega
                        simp at hgeIlen; omega
                      have hsome : ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: rest1) =
                          some (List.replicate padLen 0 ++ magBs, rem) :=
                        parseInt32_valid_eq hgeIlen hhdrF hneg hnot5 hnot6 hoffEq hmagLe32
                      rw [hsome] at hQ
                      have hpadSub : (32 : BitVec 64) - BitVec.ofNat 64 magLen =
                          BitVec.ofNat 64 padLen := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat,
                          padLen, Nat.mod_eq_of_lt (by omega : magLen < 2 ^ 64),
                          Nat.mod_eq_of_lt (by omega : 32 - magLen < 2 ^ 64)]; omega
                      rw [hpadSub]
                      -- Split `region outPtr 32` into `padLen + magLen`
                      have hregSp : (region outPtr padLen ⋆
                          region (outPtr + BitVec.ofNat 64 padLen) magLen ⋆
                          cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len ⋆ R) m := by
                        have h := region_split_sep (p := outPtr) (a := padLen) (b := magLen)
                          (by omega) (by rw [show padLen + magLen = 32 by omega]; fperm hmCells)
                        fperm h
                      -- Join block after `if (pad_len > 0) bssl_memzero_u8(out_be32, pad_len);`
                      intro ⟨K_pad, ⟨⟩⟩ hKpad
                      have hAfterPad : ∀ m1,
                          (Eq ((List.replicate padLen (0 : UInt8)).At outPtr) ⋆
                            region (outPtr + BitVec.ofNat 64 padLen) magLen ⋆
                            cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len ⋆ R) m1 →
                          EcdsaFrameReadable ro m1 R cbs.data (0x02 :: len0 :: v0 :: rest1) →
                          K_pad () m1 := fun m1 hm1 hfr1 => by
                        apply hKpad.1
                        dsimp only [Blocks.get, wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
                          lift1, lift2, i32, i64]
                        -- `bssl_memcpy_u8(outPtr + padLen, cbs.data + 2 + off, magLen)`
                        have haddrSrc : cbs.data + (2 : BitVec 64) + BitVec.ofNat 64 off =
                            cbs.data + BitVec.ofNat 64 (2 + off) := by
                          have hoffLe : off ≤ 1 := by subst hoffEq; split <;> omega
                          rw [BitVec.add_assoc]; congr 1
                          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
                        have hfrSlice := parseInt32_frSlice (off := off) (magLen := magLen)
                          (F := Eq ((List.replicate padLen (0 : UInt8)).At outPtr) ⋆
                            cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len)
                          (by have : off ≤ len0.toNat := by subst hoffEq; split <;> omega
                              simp at hgeIlen ⊢; omega) hbsLe hfr1
                        rw [haddrSrc]
                        refine ⟨fun _ m2 => (Eq (magBs.At (outPtr + BitVec.ofNat 64 padLen)) ⋆
                            (Eq ((List.replicate padLen (0 : UInt8)).At outPtr) ⋆
                              cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len ⋆ R)) m2, X,
                          hCpy _ _ _ _ (Or.inr (Or.inr ⟨magBs, _,
                            by rw [hmagBsL, BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega : magLen < 2 ^ 64)],
                            by rw [BitVec.toNat_ofNat,
                              Nat.mod_eq_of_lt (by omega : magLen < 2 ^ 64)]; fperm hm1,
                            hfrSlice, fun _ h => h⟩)),
                          fun ⟨⟩ m2 hm2 => ?_, fun _ _ _ _ hx => hx⟩
                        dsimp only at hm2
                        -- Update `seq->data += 2 + ilen; seq->len -= (2 + ilen);`
                        have hldD2 : loadVal (roLoadMem ro.mem m2) i64 seqPtr = some cbs.data :=
                          load_cell64_ro (by fperm hm2)
                        obtain ⟨hsD, hm3⟩ := store_cell64 (cbs.data + (2 : BitVec 64) + ilenBv)
                          (by fperm hm2 : (cell64 seqPtr cbs.data ⋆ _) m2)
                        have hldL3 : loadVal (roLoadMem ro.mem _) i64 (seqPtr + 8#64) =
                          some cbs.len :=
                          load_cell64_ro (by fperm hm3)
                        obtain ⟨hsL, hm4⟩ := store_cell64 (cbs.len - ((2 : BitVec 64) + ilenBv))
                          (by fperm hm3 : (cell64 (seqPtr + 8#64) cbs.len ⋆ _) _)
                        refine ⟨cbs.data, hldD2, hsD, cbs.len, hldL3, hsL, ?_⟩
                        exact hQ _ (parseInt32_fin_mem hgeIlen hbsLt (by rw [hmagBsL]; omega)
                          (by omega) hilenNat (by fperm hm4))
                      by_cases hpad0 : padLen = 0
                      · have hposF : (0#64 : BitVec 64).ult (BitVec.ofNat 64 padLen) = false := by
                          rw [hpad0]; decide
                        refine ⟨fun ht => absurd (hposF.symm.trans ht) (by decide), fun _ => ?_⟩
                        have hmEmpty : (Eq ((List.replicate padLen (0 : UInt8)).At outPtr) ⋆
                            region (outPtr + BitVec.ofNat 64 padLen) magLen ⋆
                            cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len ⋆ R) m := by
                          rw [hpad0] at hregSp ⊢
                          have h := parseInt32_pad_zero (by fperm hregSp : (region outPtr 0 ⋆ _) m)
                          fperm h
                        exact hAfterPad m hmEmpty hfr
                      · have hposT : (0#64 : BitVec 64).ult (BitVec.ofNat 64 padLen) = true := by
                          simp only [BitVec.ult, show (0#64 : BitVec 64).toNat = 0 from rfl,
                            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padLen < 2 ^ 64),
                            decide_eq_true_eq]; omega
                        refine ⟨fun _ => ?_, fun hf => absurd (hposT.symm.trans hf) (by decide)⟩
                        obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hregSp :
                          ((region (outPtr + BitVec.ofNat 64 padLen) magLen ⋆
                            cell64 seqPtr cbs.data ⋆ cell64 (seqPtr + 8#64) cbs.len ⋆ R) ⋆
                            region outPtr padLen) m)
                        refine ⟨fun _ m1 => (Eq ((List.replicate padLen (0 : UInt8)).At outPtr) ⋆
                            Eq mF) m1, X,
                          hMz _ _ _ _ ⟨Eq mF, by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padLen < 2 ^ 64)]
                            fperm hmFEq,
                            fun m1 hm1 => by
                              rw [BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : padLen < 2 ^ 64)] at hm1
                              exact hm1⟩,
                          fun ⟨⟩ m1 hm1 => ?_, fun _ _ _ _ hx => hx⟩
                        dsimp only at hm1
                        have hm1' := sep_subst_eq_l (by fperm hm1 : (Eq mF ⋆
                          Eq ((List.replicate padLen 0).At outPtr)) m1) hmFP
                        have hfr1 : EcdsaFrameReadable ro m1 R cbs.data (0x02 :: len0 :: v0 ::
                          rest1) := by
                          rcases hfr with hram | ⟨hdisj, R_ro, hro⟩
                          · exact Or.inl hram
                          · right
                            obtain ⟨bs', hlen', hAt'⟩ :=
                              sep_region_to_bytes (by fperm hmFEq : (region outPtr padLen ⋆
                                Eq mF) m)
                            exact ⟨sep_inter_empty_replace (by rw [hlen', List.length_replicate])
                              hdisj hAt' hm1, R_ro, hro⟩
                        exact hAfterPad m1 (by fperm hm1') hfr1
                  -- Compute `off = (val[0] == 0) ? 1 : 0`
                  refine ⟨v0.toBitVec, hldV0, ?_⟩
                  by_cases hv0 : v0 = 0
                  · have heqT : (BitVec.setWidth 32 v0.toBitVec == (0 : BitVec 32)) = true := by
                      rw [hv0]; decide
                    refine ⟨fun _ => hOff 1 (by simp [hv0]), fun hf =>
                      absurd (heqT.symm.trans hf) (by decide)⟩
                  · have heqF : (BitVec.setWidth 32 v0.toBitVec == (0 : BitVec 32)) = false := by
                      change (BitVec.setWidth 32 v0.toBitVec == BitVec.setWidth 32
                        (0 : UInt8).toBitVec) = false
                      rw [byte_eq_bv32, beq_eq_false_iff_ne.mpr hv0]
                    refine ⟨fun ht => absurd (heqF.symm.trans ht) (by decide),
                      fun _ => hOff 0 (by simp [hv0])⟩
                -- Step 6: `if (ilen == 1 && val[0] == 0) return 0;`
                by_cases h1 : len0.toNat = 1
                · have heq1T : (ilenBv == (1 : BitVec 64)) = true := by
                    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; rw [hilenNat, h1]; rfl
                  refine ⟨fun _ => ?_, fun hf => absurd (heq1T.symm.trans hf) (by decide)⟩
                  refine ⟨v0.toBitVec, hldV0, ?_⟩
                  by_cases hv0 : v0 = 0
                  · have heq0T : (BitVec.setWidth 32 v0.toBitVec == (0 : BitVec 32)) = true := by
                      rw [hv0]; decide
                    have hnone : ecdsaDerParseInt32 (0x02 :: len0 :: v0 :: rest1) = none := by
                      rw [ecdsaDerParseInt32_02]; dsimp only
                      rw [hhdrF]; simp only [Bool.false_eq_true, ↓reduceIte, h1, hv0]; rfl
                    rw [hnone] at hQ
                    exact ⟨fun _ => hQ, fun hf => absurd (heq0T.symm.trans hf) (by decide)⟩
                  · have heq0F : (BitVec.setWidth 32 v0.toBitVec == (0 : BitVec 32)) = false := by
                      change (BitVec.setWidth 32 v0.toBitVec == BitVec.setWidth 32
                        (0 : UInt8).toBitVec) = false
                      rw [byte_eq_bv32, beq_eq_false_iff_ne.mpr hv0]
                    exact ⟨fun ht => absurd (heq0F.symm.trans ht) (by decide),
                      fun _ => hStep7 (fun ⟨_, hz⟩ => hv0 hz)⟩
                · have heq1F : (ilenBv == (1 : BitVec 64)) = false := by
                    apply beq_eq_false_iff_ne.mpr; intro heq; apply h1
                    have := congrArg BitVec.toNat heq; rw [hilenNat] at this; exact this
                  exact ⟨fun ht => absurd (heq1F.symm.trans ht) (by decide),
                    fun _ => hStep7 (fun ⟨h1', _⟩ => h1 h1')⟩
              -- Step 5: `if (ilen >= 2 && val[0] == 0 && (val[1] & 0x80) == 0) return 0;`
              by_cases hge2 : 2 ≤ len0.toNat
              · have hge2T : (2 : BitVec 64).ule ilenBv = true := by
                  simp only [BitVec.ule, hilenNat, show (2 : BitVec 64).toNat = 2 from rfl,
                    decide_eq_true_eq]; exact hge2
                refine ⟨fun _ => ?_, fun hf => absurd (hge2T.symm.trans hf) (by decide)⟩
                refine ⟨v0.toBitVec, hldV0, ?_⟩
                by_cases hv0 : v0 = 0
                · have heq0T : (BitVec.setWidth 32 v0.toBitVec == (0 : BitVec 32)) = true := by
                    rw [hv0]; decide
                  refine ⟨fun _ => ?_, fun hf => absurd (heq0T.symm.trans hf) (by decide)⟩
                  rcases rest1 with _ | ⟨v1, rest2⟩
                  · simp at hgeIlen; omega
                  have hldV1 : loadVal (roLoadMem ro.mem m) i8
                      (cbs.data + (2 : BitVec 64) + BitVec.signExtend 64 (1 : BitVec 32)) =
                      some v1.toBitVec := by
                    rw [hse1, BitVec.add_assoc, show (2 : BitVec 64) + 1#64 = 3#64 from rfl]
                    exact load_byte_of_bytesReadable hbr (i := 3) (by simp) hbsLt
                  refine ⟨v1.toBitVec, hldV1, ?_⟩
                  rw [byte_hi_bit_zero_bv32]
                  by_cases hv1z : ((v1 &&& 0x80) == 0) = true
                  · rw [parseInt32_step5_none hge2 hv0 hhdrF hv1z] at hQ
                    rw [hv1z]; exact ⟨fun _ => hQ, fun hf => absurd hf (by decide)⟩
                  · simp only [Bool.not_eq_true] at hv1z
                    rw [hv1z]
                    refine ⟨fun ht => absurd ht (by decide), fun _ => hStep6 fun ⟨_, _, h⟩ => ?_⟩
                    have hz := h hge2; exact absurd (beq_iff_eq.mpr hz) (by simp [hv1z])
                · have heq0F : (BitVec.setWidth 32 v0.toBitVec == (0 : BitVec 32)) = false := by
                    change (BitVec.setWidth 32 v0.toBitVec == BitVec.setWidth 32
                      (0 : UInt8).toBitVec) = false
                    rw [byte_eq_bv32, beq_eq_false_iff_ne.mpr hv0]
                  exact ⟨fun ht => absurd (heq0F.symm.trans ht) (by decide),
                    fun _ => hStep6 fun ⟨_, hz, _⟩ => hv0 hz⟩
              · have hge2F : (2 : BitVec 64).ule ilenBv = false := by
                  simp only [BitVec.ule, hilenNat, show (2 : BitVec 64).toNat = 2 from rfl,
                    decide_eq_false_iff_not]; omega
                exact ⟨fun ht => absurd (hge2F.symm.trans ht) (by decide),
                  fun _ => hStep6 fun ⟨h2, _, _⟩ => hge2 h2⟩
    · have hneT : (BitVec.setWidth 32 t0.toBitVec != (2 : BitVec 32)) = true := by
        change (BitVec.setWidth 32 t0.toBitVec != BitVec.setWidth 32 (0x02 : UInt8).toBitVec) = true
        have h1 := byte_eq_bv32 t0 0x02
        rw [beq_eq_false_iff_ne.mpr ht2] at h1
        rw [bne, h1]; rfl
      have hnone : ecdsaDerParseInt32 (t0 :: len0 :: rest) = none := by
        unfold ecdsaDerParseInt32; split
        · rename_i he; injection he with h; exact absurd h ht2
        · rfl
      rw [hnone] at hQ
      exact ⟨fun _ => hQ, fun hf => absurd (hneT.symm.trans hf) (by decide)⟩

#assert_std3 ecdsa_der_parse_int32_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
