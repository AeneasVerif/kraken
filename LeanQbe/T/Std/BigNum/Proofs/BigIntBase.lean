/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind
import Kraken.Separation

/-!
# WP Soundness Proofs for Base `BigInt` Operations (`Proofs/BigIntBase.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for the 10 foundational
`BigInt` functions:
`bi_pool_init`, `bi_is_neg`, `bi_limb_len`, `bi_unpack_mag`, `bi_from_mag1`, `bi_pack_limbs`,
`bi_from_i64`, `bi_cmp_pool_mag`, `bi_cmp`, `bi_neg`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.C0Grind
open LeanQbe.T.LimbGrind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## Shared BitVec / Pool Helper Lemmas -/

public section

theorem bv64_hdr_decode {n neg : Nat} (hn : n < biMaxLimbs) (hneg : neg = 0 ∨ neg = 1) :
    (BitVec.ofNat 64 (2 * n + neg) &&& 1#64) = BitVec.ofNat 64 neg ∧
    (BitVec.ofNat 64 (2 * n + neg) >>> (1 : Nat)) = BitVec.ofNat 64 n := by
  unfold biMaxLimbs at hn
  exact ⟨by apply BitVec.eq_of_toNat_eq; c0_grind,
         by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega⟩

theorem bv64_idx_of_handle {h : BitVec 64} {idx : Nat} (hidx : idx < 2 ^ 58)
    (hh : h = BitVec.ofNat 64 (2 * (idx + 1))) :
    ((h >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
    ((h >>> (1 : Nat)) - 1#64).toNat = idx := by
  have h1 : (h >>> (1 : Nat)).toNat = idx + 1 := by
    rw [hh]; simp [Nat.shiftRight_eq_div_pow]; omega
  have h2 : ((h >>> (1 : Nat)) - 1#64).toNat = idx := by c0_grind
  exact ⟨by apply BitVec.eq_of_toNat_eq; c0_grind, h2⟩

theorem bv64_handle_of_idx {len : Nat} (hlen : len < 2 ^ 58) :
    let h := (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat)
    h = BitVec.ofNat 64 (2 * (len + 1)) ∧
    h ≠ 0#64 ∧
    (h &&& 1#64) = 0#64 ∧
    (h >>> (1 : Nat)).toNat - 1 = len := by
  dsimp only
  have heq : (BitVec.ofNat 64 len + 1#64) <<< (1 : Nat) = BitVec.ofNat 64 (2 * (len + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  refine ⟨heq, by rw [heq]; intro h0; have := congrArg BitVec.toNat h0; c0_grind,
    by rw [heq]; apply BitVec.eq_of_toNat_eq; c0_grind,
    by rw [heq]; simp [Nat.shiftRight_eq_div_pow]; omega⟩

theorem bv64_shl1_or_neg {n : Nat} {neg : BitVec 64}
    (_hn : n < biMaxLimbs) (hneg : neg = 0#64 ∨ neg = 1#64) :
    (BitVec.ofNat 64 n <<< (1 : Nat)) ||| neg = BitVec.ofNat 64 (2 * n + neg.toNat) := by
  rcases hneg with rfl | rfl
  · apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and, show (1#64 : BitVec 64).toNat = 1 from rfl]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have hk : k < 64 := by omega
      simp [hk, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show (2 * n + 1) / 2 = n by omega]

theorem bv64_ptr_mul8 (p : BitVec 64) {k : Nat} (_hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8#64 = p + BitVec.ofNat 64 (8 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

theorem bv64_ptr_add_mul8 (p : BitVec 64) {k1 k2 : Nat} (_h1 : k1 < 2 ^ 58) (_h2 : k2 < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k1) + BitVec.ofNat 64 k2 * (8 : BitVec 64) =
      p + BitVec.ofNat 64 (8 * (k1 + k2)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

theorem bv64_ptr_add8 (p : BitVec 64) (k : Nat) (_hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k) + (8 : BitVec 64) = p + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

theorem bv64_ptr_add_mul8_one (p : BitVec 64) {k : Nat} (_hk : k < 2 ^ 58) :
    p + BitVec.ofNat 64 k * 8#64 + 1#64 * 8#64 = p + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

theorem bv64_ptr_add_off8 (p : BitVec 64) {k n : Nat} (_hk : k < 2 ^ 58) (_hn : n < 2 ^ 58) :
    p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * n) =
      p + BitVec.ofNat 64 (8 * (k + n)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

theorem bv64_add_one_add {k n : Nat} (_hk : k < 2 ^ 58) (_hn : n < 2 ^ 58) :
    BitVec.ofNat 64 k + 1#64 + BitVec.ofNat 64 n = BitVec.ofNat 64 (k + 1 + n) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

theorem bv64_inline_both {st : PoolState} {a b : BitVec 64} {za zb : Int}
    (hda : BigInt.Denotes st a za) (hdb : BigInt.Denotes st b zb)
    (hodd : ((a &&& b) &&& 1#64) ≠ 0#64) :
    isInlineInt za ∧ isInlineInt zb := by
  have ha1 : (a &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
  have hb1 : (b &&& 1#64) ≠ 0#64 := fun h => hodd (by c0_bv_bit_grind)
  exact ⟨(BigInt.Denotes.inline_iff hda).mp ha1, (BigInt.Denotes.inline_iff hdb).mp hb1⟩

theorem biLimbs_pos_of_ne_zero {z : Int} (hz : z ≠ 0) : 0 < biLimbs z := by
  unfold biLimbs limbLenNat
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  simp only [hne, ↓reduceIte]; omega

theorem bv64_inline_mag {z : Int} (hi : isInlineInt z) :
    let a := encodeInline z
    let ua := (a >>> 1#64) ||| (a &&& biSignBit)
    a >>> 63#64 = (if z < 0 then 1#64 else 0#64) ∧
    (if z < 0 then 0#64 - ua else ua).toNat = z.natAbs := by
  dsimp only; have hmag := encodeInline_mag hi; dsimp only at hmag
  refine ⟨encodeInline_shr63 hi, ?_⟩
  rw [hmag, BitVec.toNat_ofNat]; unfold isInlineInt at hi; omega

/-! ## 1. `bi_pool_init_wp` -/

theorem wp_call_spec {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  ⟨fun r m' => wp Γ Q X (k r) m', X, hHas _ m _ X hPre, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem bi_pool_init_wp (Γ : Env) :
    ∀ xs m Q X, biPoolInitSpec xs m Q X → Func.wp Γ bi_pool_init.body xs m Q X := by
  rintro ⟨pool, buf, totalW, scrW, ⟨⟩⟩ m Q X
    ⟨p0, p1, p2, p3, p4, ws, R, hlen, hlt58, hm, hErr, hOk⟩
  dsimp only [Func.wp, bi_pool_init, bi_pool_init_body]
  sym =>
    fsteps
    · ftactic =>
        have hgt : totalW.toNat < scrW.toNat := by c0_grind
        exact hErr hgt
    · ftactic =>
        rename_i hle_c m1 hm1
        have hle : scrW.toNat ≤ totalW.toNat := by c0_grind
        let limbsCap := totalW.toNat - scrW.toNat
        have hsubBv : totalW - scrW = BitVec.ofNat 64 limbsCap := by
          apply BitVec.eq_of_toNat_eq; c0_grind
        have hscrBv : scrW = BitVec.ofNat 64 scrW.toNat := by simp
        have hptr := bv64_ptr_mul8 buf (k := limbsCap) (by omega)
        have htkLen : (ws.take limbsCap).length = limbsCap := List.length_take_of_le (by omega)
        have hdpLen : (ws.drop limbsCap).length = scrW.toNat := by
          rw [List.length_drop]; omega
        have hwf : PoolState.Wf
            { limbsPtr := buf, len := 0, limbs := ws.take limbsCap,
              scratchPtr := buf + BitVec.ofNat 64 (8 * limbsCap),
              scratch := ws.drop limbsCap } := by
          dsimp only [PoolState.Wf]
          rw [htkLen, hdpLen]
          exact ⟨Nat.zero_le _, by omega, by omega⟩
        apply hOk hle m1 hwf
        unfold BiPool.At BiPool.LimbsAt
        dsimp only
        rw [htkLen, hdpLen]
        rw [array64_split2 buf ws limbsCap (by omega)] at hm1
        rw [hsubBv, hptr] at hm1
        rw [← hscrBv]
        framecalc using hm1

private theorem sep_swap12_base (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem unpack_copy_iff {C0 L0 L1 L2 Dst R : Mem 64 → Prop} {m : Mem 64} :
    (C0 ⋆ (L0 ⋆ L1 ⋆ L2) ⋆ Dst ⋆ R) m ↔ (Dst ⋆ L1 ⋆ (C0 ⋆ L0 ⋆ L2 ⋆ R)) m := by
  simp only [sep_assoc]
  rw [sep_swap12_base L2 Dst, sep_swap12_base L1 Dst, sep_swap12_base L0 Dst,
    sep_swap12_base C0 Dst, sep_swap12_base L0 L1, sep_swap12_base C0 L1]

private theorem pack_copy_iff {C0 C1 C2 L0 L1 L2 Src Rsc : Mem 64 → Prop} {m : Mem 64} :
    (C0 ⋆ C1 ⋆ C2 ⋆ (L0 ⋆ L1 ⋆ L2) ⋆ Src ⋆ Rsc) m ↔
    (L1 ⋆ Src ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ L0 ⋆ L2 ⋆ Rsc)) m := by
  simp only [sep_assoc]
  rw [sep_swap12_base L0 L1, sep_swap12_base C2 L1, sep_swap12_base C1 L1, sep_swap12_base C0 L1,
    sep_swap12_base L2 Src, sep_swap12_base L0 Src,
    sep_swap12_base C2 Src, sep_swap12_base C1 Src, sep_swap12_base C0 Src]

private theorem unpack_inline_set0 {dstXs pk : List (BitVec 64)} {z : Int}
    (hi : isInlineInt z) (hne0 : z ≠ 0) (hdst0 : 0 < dstXs.length)
    (hpk : pk = dstXs.set 0 (BitVec.ofNat 64 z.natAbs)) :
    limbsVal (pk.take 1) = z.natAbs ∧ pk[0]! ≠ 0#64 := by
  rw [hpk]
  rcases dstXs with _ | ⟨x0, rest⟩
  · simp at hdst0
  · simp only [List.set_cons_zero, List.take_succ_cons, List.take_zero,
      limbsVal_singleton, List.getElem!_cons_zero, BitVec.toNat_ofNat]
    refine ⟨by unfold isInlineInt at hi; omega, fun h0 => ?_⟩
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, show (0#64).toNat = 0 from rfl] at this
    unfold isInlineInt at hi; omega

private theorem pool_hdr_elem {st : PoolState} {a : BitVec 64} {z : Int}
    (hwf1 : st.len ≤ st.limbs.length) (hwf2 : st.limbs.length < 2 ^ 58)
    (hden : BigInt.Denotes st a z) (hev : (a &&& 1#64) = 0#64) :
    let idx := (a >>> (1 : Nat)).toNat - 1
    ∃ (hbound : a.toNat / 2 - 1 < st.limbs.length),
      ¬ isInlineInt z ∧ idx + 1 + biLimbs z ≤ st.len ∧ biLimbs z < biMaxLimbs ∧
      idx = a.toNat / 2 - 1 ∧
      ((a >>> (1 : Nat)) - 1#64) = BitVec.ofNat 64 idx ∧
      st.limbs[a.toNat / 2 - 1]'hbound =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) ∧
      (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1#64) =
        BitVec.ofNat 64 (if z < 0 then 1 else 0) ∧
      (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) >>> (1 : Nat)) =
        BitVec.ofNat 64 (biLimbs z) ∧
      limbsVal ((st.limbs.drop (idx + 1)).take (biLimbs z)) = z.natAbs ∧
      st.limbs.getD (idx + biLimbs z) 0#64 ≠ 0#64 := by
  have hni : ¬ isInlineInt z := fun hi => by
    have := BigInt.Denotes.and1_eq_one_of_inline hden hi
    rw [hev] at this; exact absurd this (by decide)
  rcases hden with ⟨hi, _⟩ | ⟨_, _, _, hlen, _, hnm, hbv, hhdr, hval, htop⟩
  · exact absurd hi hni
  · let idx := (a >>> (1 : Nat)).toNat - 1
    have hidxEq : idx = a.toNat / 2 - 1 := by
      simp only [idx, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have ⟨hidxBv, _⟩ := bv64_idx_of_handle (idx := idx) (by omega) hbv
    have hbound : a.toNat / 2 - 1 < st.limbs.length := by omega
    have hget : st.limbs[a.toNat / 2 - 1]'hbound =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
      rw [← C0Grind.list_getD_eq_getElem hbound (d := 0#64), ← hidxEq]; exact hhdr
    have ⟨hdecS, hdecN⟩ := bv64_hdr_decode (neg := if z < 0 then 1 else 0) hnm
      (by split <;> simp)
    exact ⟨hbound, hni, hlen, hnm, hidxEq, hidxBv, hget, hdecS, hdecN, hval, htop⟩

/-! ## 2. `bi_is_neg_wp` -/

theorem bi_is_neg_wp (Γ : Env) :
    ∀ xs m Q X, biIsNegSpec xs m Q X → Func.wp Γ bi_is_neg.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, bi_is_neg, bi_is_neg_body]
  sym =>
    fsteps
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi
          rw [show encodeInline z >>> (63 : Nat) = encodeInline z >>> 63#64 from rfl, hsh]
          exact hQ
        · exact absurd hi hni
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by c0_grind
        obtain ⟨hbound, _, _, _, _, _, hget, hdec, _, _, _⟩ :=
          pool_hdr_elem hwf.1 hwf.2.1 hden hev
        have hres : (st.limbs[a.toNat / 2 - 1]'hbound &&& 1#64) =
            if z < 0 then 1#64 else 0#64 := by
          rw [hget, hdec]; split <;> rfl
        have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
               (cell64 (pool + 24#64) st.scratchPtr ⋆
                (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                 (array64 st.limbsPtr st.limbs ⋆
                  (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
            unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
          rw [sep_swap12_base (cell64 (pool + 32#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12_base (cell64 (pool + 24#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12_base (cell64 (pool + 16#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12_base (cell64 (pool + 8#64) _) (array64 st.limbsPtr st.limbs)] at h0
          simpa only [sep_assoc] using h0
        clear hm
        generalize hRb : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rb at hm0
        clear hRb
        sym =>
          fsteps
          ftactic =>
            change Q (st.limbs[a.toNat / 2 - 1]'hbound &&& 1#64, ()) m
            rw [hres]; exact hQ

/-! ## 3. `bi_limb_len_wp` -/

theorem bi_limb_len_wp (Γ : Env) :
    ∀ xs m Q X, biLimbLenSpec xs m Q X → Func.wp Γ bi_limb_len.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, bi_limb_len, bi_limb_len_body]
  sym =>
    fsteps
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hz : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp (by assumption)
        subst hz
        simpa [biLimbs_zero] using hQ
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        have hne0 : z ≠ 0 := fun hz => by
          have := (BigInt.Denotes.eq_one_iff hden).mpr hz
          contradiction
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        simpa [hbl] using hQ
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by c0_grind
        obtain ⟨hbound, _, _, _, _, _, hget, _, hdec, _, _⟩ :=
          pool_hdr_elem hwf.1 hwf.2.1 hden hev
        have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          have h0 : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
               (cell64 (pool + 24#64) st.scratchPtr ⋆
                (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                 (array64 st.limbsPtr st.limbs ⋆
                  (array64 st.scratchPtr st.scratch ⋆ R))))))) m := by
            unfold BiPool.At BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
          rw [sep_swap12_base (cell64 (pool + 32#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12_base (cell64 (pool + 24#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12_base (cell64 (pool + 16#64) _) (array64 st.limbsPtr st.limbs),
            sep_swap12_base (cell64 (pool + 8#64) _) (array64 st.limbsPtr st.limbs)] at h0
          simpa only [sep_assoc] using h0
        clear hm
        generalize hRb : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rb at hm0
        clear hRb
        sym =>
          fsteps
          ftactic =>
            change Q (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat), ()) m
            rw [hget, hdec]; exact hQ

/-! ## 4. `bi_unpack_mag_wp` -/

private theorem bi_unpack_inline_ret {pool dst : BitVec 64} {st : PoolState} {z : Int}
    {dstXs pk : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hi : isInlineInt z) (hne0 : z ≠ 0) (hbl : biLimbs z = 1) (hdstLen : biLimbs z ≤ dstXs.length)
    (hpk_len : pk.length = dstXs.length)
    (hm1 : (cell64 pool st.limbsPtr ⋆
        (array64 st.limbsPtr st.limbs ⋆ (array64 dst pk ⋆ R))) m1)
    (hmagEq : pk = dstXs.set 0 (BitVec.ofNat 64 z.natAbs))
    (hres : (2#64 ||| encodeInline z >>> 63#64) =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0))
    (hQ : ∀ dstXs' m', dstXs'.length = dstXs.length →
        limbsVal (dstXs'.take (biLimbs z)) = z.natAbs →
        (0 < biLimbs z → dstXs'[biLimbs z - 1]! ≠ 0#64) →
        (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
          array64 dst dstXs' ⋆ R) m' →
        Q (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0), ()) m') :
    Q (2#64 ||| encodeInline z >>> 63#64, ()) m1 := by
  have ⟨htake, hnz⟩ :=
    unpack_inline_set0 hi hne0 (by rw [hbl] at hdstLen; omega) hmagEq
  have hret := hQ pk m1 hpk_len (by rw [hbl]; exact htake)
    (fun _ => by rw [hbl]; exact hnz) (by simpa only [sep_assoc] using hm1)
  rwa [hres]

theorem bi_unpack_mag_wp (Γ : Env) (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biUnpackMagSpec xs m Q X → Func.wp Γ bi_unpack_mag.body xs m Q X := by
  rintro ⟨pool, a, dst, ⟨⟩⟩ m Q X ⟨st, z, dstXs, R, hwf, hden, hdstLen, hm, hQ⟩
  dsimp only [Func.wp, bi_unpack_mag, bi_unpack_mag_body]
  sym =>
    fsteps
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hz : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp (by assumption)
        subst hz
        have hret := hQ dstXs m rfl
          (by simp only [biLimbs_zero, List.take_zero, limbsVal, Int.natAbs_zero])
          (fun h => by rw [biLimbs_zero] at h; exact absurd h (Nat.lt_irrefl 0)) hm
        simpa [biLimbs_zero] using hret
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        have hne0 : z ≠ 0 := fun hz => by
          have := (BigInt.Denotes.eq_one_iff hden).mpr hz; contradiction
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi; have hmag := encodeInline_mag hi; dsimp only at hmag
          have hsh1 : encodeInline z >>> 63#64 ≠ 0#64 := by assumption
          have hneg : z < 0 := by
            by_cases hlt : z < 0
            · exact hlt
            · rw [hsh] at hsh1; simp only [hlt, ↓reduceIte] at hsh1; exact absurd rfl hsh1
          sym =>
            fsteps
            ftactic =>
              rename_i m1 pk hpk_eq hpk_len hm1
              have hmagEq : (0#64 - (encodeInline z >>> (1 : Nat) |||
                  encodeInline z &&& 0x8000000000000000#64)) = BitVec.ofNat 64 z.natAbs := by
                simpa [hneg, biSignBit] using hmag
              have hres : (2#64 ||| encodeInline z >>> 63#64) =
                  BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
                rw [hbl, hsh]; simp only [hneg, ↓reduceIte]; decide
              exact bi_unpack_inline_ret hi hne0 hbl hdstLen hpk_len hm1
                (by simpa only [hmagEq] using hpk_eq) hres hQ
        · exact absurd hi hni
    · ftactic =>
        have hodd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hi : isInlineInt z := (BigInt.Denotes.inline_iff hden).mp hodd
        have hne0 : z ≠ 0 := fun hz => by
          have := (BigInt.Denotes.eq_one_iff hden).mpr hz; contradiction
        have hbl : biLimbs z = 1 := by rw [biLimbs_inline hi, ite_eq_right hne0]
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hsh := encodeInline_shr63 hi; have hmag := encodeInline_mag hi; dsimp only at hmag
          have hsh0 : encodeInline z >>> 63#64 = 0#64 := by assumption
          have hnn : ¬ z < 0 := fun hlt => by
            rw [hsh] at hsh0; simp only [hlt, ↓reduceIte] at hsh0; exact absurd hsh0 (by decide)
          sym =>
            fsteps
            ftactic =>
              rename_i m1 pk hpk_eq hpk_len hm1
              have hmagEq : (encodeInline z >>> (1 : Nat) |||
                  encodeInline z &&& 0x8000000000000000#64) = BitVec.ofNat 64 z.natAbs := by
                simpa [hnn, biSignBit] using hmag
              have hres : (2#64 ||| encodeInline z >>> 63#64) =
                  BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
                rw [hbl, hsh0]; simp only [hnn, ↓reduceIte]; decide
              exact bi_unpack_inline_ret hi hne0 hbl hdstLen hpk_len hm1
                (by simpa only [hmagEq] using hpk_eq) hres hQ
        · exact absurd hi hni
    · ftactic =>
        have hev : (a &&& 1#64) = 0#64 := by c0_grind
        have hwf1 := hwf.1; have hwf2 := hwf.2.1
        let idx := (a >>> (1 : Nat)).toNat - 1; let n := biLimbs z
        obtain ⟨hbound, hni, hlen, hnm, _, hidxBv, hget, _, hdecN, hval, htop⟩ :=
          pool_hdr_elem hwf1 hwf2 hden hev
        have hsp := array64_split3 st.limbsPtr st.limbs (idx + 1) n (by omega)
        obtain ⟨srcSlice, hsrcDef⟩ : ∃ s, s = (st.limbs.drop (idx + 1)).take n := ⟨_, rfl⟩
        rw [← hsrcDef] at hsp
        have hsrcLen : srcSlice.length = n := by
          rw [hsrcDef]; simp only [List.length_take, List.length_drop]; omega
        have hptrSrc : st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64 =
            st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := by
          rw [hidxBv]; exact bv64_ptr_add_mul8_one st.limbsPtr (by omega)
        sym =>
          fsteps
          ftactic =>
            refine wp_call_spec hCopy ?_
            refine ⟨dstXs, srcSlice,
              cell64 pool st.limbsPtr ⋆
              array64 st.limbsPtr (st.limbs.take (idx + 1)) ⋆
              array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + n)))
                (st.limbs.drop (idx + 1 + n)) ⋆ R,
              ?_, ?_, ?_, ?_⟩
            · change (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat ≤ dstXs.length
              rw [hget, hdecN, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
              omega
            · change (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat ≤ srcSlice.length
              rw [hget, hdecN, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
              omega
            · dsimp only [vals, Arg.val]
              change (array64 dst dstXs ⋆
                array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                  srcSlice ⋆ _) m
              rw [hptrSrc]; rw [hsp] at hm
              exact unpack_copy_iff.mp hm
            · intro m' hm'
              dsimp only [vals, Arg.val] at hm'
              have hnbv : (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat = n := by
                rw [hget, hdecN, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
              obtain ⟨dstXs', hdst'Def⟩ : ∃ s, s = srcSlice.take n ++ dstXs.drop n := ⟨_, rfl⟩
              have hdl' : dstXs'.length = dstXs.length := by
                rw [hdst'Def]
                simp only [List.length_append, List.length_take, List.length_drop, hsrcLen]
                omega
              have htk_eq : dstXs'.take n = srcSlice := by
                have h1 : srcSlice.take n = srcSlice := List.take_of_length_le (by omega)
                rw [hdst'Def, h1]
                have := List.take_left (l₁ := srcSlice) (l₂ := dstXs.drop n)
                rwa [hsrcLen] at this
              have hval' : limbsVal (dstXs'.take n) = z.natAbs := by
                rw [htk_eq, hsrcDef]; exact hval
              have htop' : 0 < n → dstXs'[n - 1]! ≠ 0#64 := fun _ => by
                have hlt1 : n - 1 < (dstXs'.take n).length := by rw [htk_eq, hsrcLen]; omega
                have h1 : dstXs'[n - 1]! = (dstXs'.take n)[n - 1]! := by
                  rw [getElem!_pos dstXs' (n - 1) (by omega),
                    getElem!_pos (dstXs'.take n) (n - 1) hlt1, List.getElem_take]
                rw [h1, htk_eq, getElem!_pos srcSlice (n - 1) (by omega)]
                simp only [hsrcDef, List.getElem_take, List.getElem_drop]
                have heqEl : st.limbs[idx + 1 + (n - 1)]'(by omega) =
                    st.limbs[idx + n]'(by omega) := by congr 1; omega
                rw [heqEl, ← C0Grind.list_getD_eq_getElem (by omega) (d := 0#64)]
                exact htop
              have hm_rest : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
                  array64 dst dstXs' ⋆ R) m' := by
                rw [hsp]
                change (array64 dst
                  (srcSlice.take
                      (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat ++
                    dstXs.drop
                      (st.limbs[a.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat) ⋆
                  array64 (st.limbsPtr + (((a >>> (1 : Nat)) - 1#64) * 8#64) + 1#64 * 8#64)
                    srcSlice ⋆ _) m' at hm'
                rw [hptrSrc, hnbv, ← hdst'Def] at hm'
                exact unpack_copy_iff.mpr hm'
              dsimp only [wp]
              change Q (st.limbs[a.toNat / 2 - 1]'hbound, ()) m'
              rw [hget]
              exact hQ dstXs' m' hdl' hval' htop' hm_rest

/-! ## 5. `bi_from_mag1_wp` -/

private theorem bi_from_mag1_alloc_step {pool neg mag : BitVec 64} {st : PoolState}
    {pk0 pk1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64) (hfree : 2 ≤ st.limbs.length - st.len)
    (hmag_ne : mag ≠ 0#64)
    (hni : ¬ isInlineInt (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)))
    (hpk0 : pk0 = st.limbs.set st.len (2#64 ||| neg))
    (hpk1 : pk1 = pk0.set (st.len + 1) mag)
    (hm1 : (cell64 pool st.limbsPtr ⋆
        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len + 2#64) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        array64 st.limbsPtr pk1 ⋆
        (cell64 (pool + 24#64) st.scratchPtr ⋆
         cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)) m1)
    (hQ : let z : Int := if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)
      ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + 2 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ R) m' → Q (res, ()) m') :
    Q ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64, ()) m1 := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hpos : 0 < mag.toNat :=
    Nat.pos_of_ne_zero (fun h0 => hmag_ne (BitVec.eq_of_toNat_eq h0))
  obtain ⟨z, hzDef⟩ : ∃ x : Int, x = if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int) :=
    ⟨_, rfl⟩
  rw [← hzDef] at hni hQ
  have hnatAbs : z.natAbs = mag.toNat := by
    rw [hzDef]; rcases hneg with rfl | rfl <;> simp
  have hbl : biLimbs z = 1 := by
    unfold biLimbs; rw [hnatAbs]
    exact limbLenNat_eq_one_of_pos_lt hpos mag.isLt
  have hlen2Bv : BitVec.ofNat 64 st.len + 2#64 = BitVec.ofNat 64 (st.len + 2) := by
    apply BitVec.eq_of_toNat_eq; c0_grind
  have hlen' : pk1.length = st.limbs.length := by rw [hpk1, hpk0]; simp
  have hwf' : PoolState.Wf { st with len := st.len + 2, limbs := pk1 } :=
    ⟨by dsimp only; omega, by dsimp only; omega, hwf3⟩
  have hExt : st.Extends { st with len := st.len + 2, limbs := pk1 } := by
    refine ⟨rfl, rfl, hlen', rfl, by dsimp only; omega, ?_⟩
    dsimp only; rw [hpk1, hpk0, pool_set_extends_take (by omega), pool_set_extends_take (by omega)]
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len) (by omega)
  have hden' : BigInt.Denotes { st with len := st.len + 2, limbs := pk1 }
      ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) z := by
    refine Or.inr ⟨hni, hresNe, hresEv, by dsimp only; rw [hresIdx, hbl]; omega,
      by omega, by rw [hbl]; decide, by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩
    · dsimp only
      rw [hresIdx, hbl, C0Grind.list_getD_eq_getElem (by omega)]
      simp only [hpk1, hpk0, List.getElem_set_ne (by omega : st.len + 1 ≠ st.len),
        List.getElem_set_self, hzDef]
      rcases hneg with rfl | rfl
      · have hnot : ¬ (mag.toNat : Int) < 0 := by omega
        simp only [↓reduceIte, hnot]; decide
      · have hlt0 : -(mag.toNat : Int) < 0 := by omega
        simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte, hlt0]; decide
    · dsimp only
      rw [hresIdx, hbl]
      have hsl : (pk1.drop (st.len + 1)).take 1 = [mag] := by
        rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
        simp [hpk1]
      rw [hsl, limbsVal_singleton, hnatAbs]
    · dsimp only
      rw [hresIdx, hbl, C0Grind.list_getD_eq_getElem (by omega)]
      simp [hpk1, hmag_ne]
  apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
    { st with len := st.len + 2, limbs := pk1 } m1 hwf' hExt (by dsimp only; omega)
    rfl hresNe hden'
  unfold BiPool.LimbsAt; dsimp only
  rw [hlen']; rw [hlen2Bv] at hm1
  have h0 : (cell64 pool st.limbsPtr ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 (st.len + 2)) ⋆
       (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        (array64 st.limbsPtr pk1 ⋆
         (cell64 (pool + 24#64) st.scratchPtr ⋆
          (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)))))) m1 := by
    simpa only [sep_assoc] using hm1
  rw [sep_swap12_base (array64 st.limbsPtr pk1) (cell64 (pool + 24#64) _),
    sep_swap12_base (array64 st.limbsPtr pk1) (cell64 (pool + 32#64) _)] at h0
  simpa only [sep_assoc] using h0

theorem bi_from_mag1_wp (Γ : Env) :
    ∀ xs m Q X, biFromMag1Spec xs m Q X → Func.wp Γ bi_from_mag1.body xs m Q X := by
  rintro ⟨pool, neg, mag, ⟨⟩⟩ m Q X ⟨st, R, hwf, hneg, hfree, hm, hQ⟩
  unfold PoolState.freeLimbs at hfree
  have hm_orig := hm
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hlenIdx : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 = st.len :=
    bv64_mul8_toNat_div8 (by omega)
  have hlen1Idx : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 = st.len + 1 := by
    rw [bv64_add_mul8_div8 (by rw [BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hbound0 : (BitVec.ofNat 64 st.len * 8#64).toNat / 8 < st.limbs.length := by
    rw [hlenIdx]; omega
  have hbound1 : ((BitVec.ofNat 64 st.len + 1#64) * 8#64).toNat / 8 < st.limbs.length := by
    rw [hlen1Idx]; omega
  have hm0 : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      (cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)) m := by
    have h0 : (cell64 pool st.limbsPtr ⋆
        (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
         (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          (cell64 (pool + 24#64) st.scratchPtr ⋆
           (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            (array64 st.limbsPtr st.limbs ⋆ R)))))) m := by
      unfold BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
    rw [sep_swap12_base (cell64 (pool + 32#64) _) (array64 st.limbsPtr st.limbs),
      sep_swap12_base (cell64 (pool + 24#64) _) (array64 st.limbsPtr st.limbs)] at h0
    simpa only [sep_assoc] using h0
  clear hm
  generalize hRm1 : (cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R) = Rm1 at hm0
  dsimp only [Func.wp, bi_from_mag1, bi_from_mag1_body]
  sym =>
    fsteps
    · ftactic =>
        have hmag0 : mag = 0#64 := by assumption
        subst hmag0
        have hz0 : (if neg = 0#64 then ((0#64).toNat : Int) else -((0#64).toNat : Int)) = 0 := by
          split <;> simp
        rw [hz0] at hQ
        exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) rfl (by decide)
          (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm_orig
    · ftactic =>
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg0 : neg = 0#64 := by assumption
        have hlt : mag.toNat < 2 ^ 62 := by c0_grind
        have hz : (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
            (mag.toNat : Int) := by simp [hneg0]
        rw [hz] at hQ
        have hi : isInlineInt (mag.toNat : Int) := by unfold isInlineInt; omega
        have henc : (mag <<< 1#64) ||| 1#64 = encodeInline (mag.toNat : Int) := by
          rw [encodeInline_of_nonneg hlt, show BitVec.ofNat 64 mag.toNat = mag from by simp]
        change Q ((mag <<< 1#64) ||| 1#64, ()) m
        rw [henc]
        exact hQ (encodeInline (mag.toNat : Int)) st m hwf (PoolState.Extends.refl st) (by omega)
          rfl (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm_orig
    · ftactic =>
        rename_i m0 pk0 hpk0 _ _ m1 pk1 hpk1 _ _ m2 hm2
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg0 : neg = 0#64 := by assumption
        have hge : 2 ^ 62 ≤ mag.toNat := by c0_grind
        have hni : ¬ isInlineInt
            (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) := by
          unfold isInlineInt; simp only [hneg0, ↓reduceIte]; omega
        rw [← hRm1] at hm2
        exact bi_from_mag1_alloc_step hwf hneg hfree hmag_ne hni hpk0 hpk1
          (by simpa only [sep_assoc] using hm2) hQ
    · ftactic =>
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg1 : neg = 1#64 := by
          have : neg ≠ 0#64 := by assumption
          rcases hneg with rfl | rfl
          · exact absurd rfl this
          · rfl
        have hle : mag.toNat ≤ 2 ^ 62 := by c0_grind
        have hpos : 0 < mag.toNat :=
          Nat.pos_of_ne_zero (fun h0 => hmag_ne (BitVec.eq_of_toNat_eq h0))
        have hz : (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) =
            -(mag.toNat : Int) := by simp [hneg1]
        rw [hz] at hQ
        have hi : isInlineInt (-(mag.toNat : Int)) := by unfold isInlineInt; omega
        have henc : ((0#64 - mag) <<< 1#64) ||| 1#64 = encodeInline (-(mag.toNat : Int)) := by
          rw [encodeInline_of_neg hpos hle, show BitVec.ofNat 64 mag.toNat = mag from by simp]
        change Q (((0#64 - mag) <<< 1#64) ||| 1#64, ()) m
        rw [henc]
        exact hQ (encodeInline (-(mag.toNat : Int))) st m hwf (PoolState.Extends.refl st) (by omega)
          rfl (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm_orig
    · ftactic =>
        rename_i m0 pk0 hpk0 _ _ m1 pk1 hpk1 _ _ m2 hm2
        have hmag_ne : mag ≠ 0#64 := by assumption
        have hneg1 : neg = 1#64 := by
          have : neg ≠ 0#64 := by assumption
          rcases hneg with rfl | rfl
          · exact absurd rfl this
          · rfl
        have hgt : 2 ^ 62 < mag.toNat := by c0_grind
        have hni : ¬ isInlineInt
            (if neg = 0#64 then (mag.toNat : Int) else -(mag.toNat : Int)) := by
          unfold isInlineInt
          simp only [hneg1, show (1#64 = 0#64) = False from by decide, ↓reduceIte]
          omega
        rw [← hRm1] at hm2
        exact bi_from_mag1_alloc_step hwf hneg hfree hmag_ne hni hpk0 hpk1
          (by simpa only [sep_assoc] using hm2) hQ

/-! ## 6. `bi_pack_limbs_wp` -/

private theorem limbLenNat_eq_of_bounds {v k : Nat}
    (hlo : 2 ^ (64 * k) ≤ v) (hhi : v < 2 ^ (64 * (k + 1))) :
    limbLenNat v = k + 1 := by
  have hpos : 0 < v := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hne : v ≠ 0 := by omega
  unfold limbLenNat
  simp only [hne, ↓reduceIte]
  have h1 : 64 * k ≤ v.log2 := (Nat.le_log2 hne).mpr hlo
  have h2 : v.log2 < 64 * (k + 1) := (Nat.log2_lt hne).mpr hhi
  omega

private theorem trimLenLoop_eq_limbLenNat (xs : List (BitVec 64)) (n : Nat) (hn : n ≤ xs.length) :
    trimLenLoop xs n = limbLenNat (limbsVal (xs.take n)) := by
  have hle : trimLenLoop xs n ≤ xs.length := Nat.le_trans (trimLenLoop_le xs n) hn
  have hval : limbsVal (xs.take (trimLenLoop xs n)) = limbsVal (xs.take n) :=
    limbsVal_trimLenLoop xs n hn
  cases htn : trimLenLoop xs n with
  | zero =>
    have h0 : limbsVal (xs.take n) = 0 := (trimLenLoop_eq_zero_iff xs n hn).mp htn
    rw [h0]; rfl
  | succ k =>
    have hpos : 0 < trimLenLoop xs n := by omega
    have hlast := getLast_take_ne_zero xs n hpos hn
    rw [htn] at hlast hle hval
    have hlen : (xs.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
    have hne : xs.take (k + 1) ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hlb : 2 ^ (64 * k) ≤ limbsVal (xs.take (k + 1)) := by
      rw [list_getLast!_eq_getLast _ hne] at hlast
      simpa [hlen] using limbsVal_ge_pow_of_nonzero_last hne hlast
    have hub : limbsVal (xs.take (k + 1)) < 2 ^ (64 * (k + 1)) := limbsVal_take_lt_pow xs (k + 1)
    rw [← hval]
    exact (limbLenNat_eq_of_bounds (k := k) hlb hub).symm

private theorem bi_pack_limbs_multi_finish {pool neg : BitVec 64} {st : PoolState}
    {srcXs limbs0 limbs' : List (BitVec 64)} {srcPtr : BitVec 64}
    {v tn : Nat} {z : Int}
    {R : Mem 64 → Prop} {m3 : Mem 64} {Q : BitVec 64 × PUnit → Mem 64 → Prop}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (htnLeSrc : tn ≤ srcXs.length)
    (htv : limbsVal (srcXs.take tn) = v)
    (hnz : srcXs[tn - 1]! ≠ 0#64)
    (hzDef : z = if neg = 0#64 then (v : Int) else -(v : Int))
    (htnDef : tn = biLimbs z)
    (hmax' : tn < biMaxLimbs)
    (hfree' : tn + 1 ≤ st.limbs.length - st.len)
    (hge2' : 2 ≤ tn)
    (hlimbs0 : limbs0 = st.limbs.set st.len ((BitVec.ofNat 64 tn <<< 1#64) ||| neg))
    (hlimbs' : limbs' = limbs0.take (st.len + 1) ++ srcXs.take tn ++ limbs0.drop (st.len + 1 + tn))
    (hm3 : (cell64 pool st.limbsPtr ⋆
        cell64 (pool + 8#64) (BitVec.ofNat 64 st.len + 1#64 + BitVec.ofNat 64 tn) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        array64 st.limbsPtr limbs' ⋆
        (cell64 (pool + 24#64) st.scratchPtr ⋆
         cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
         array64 srcPtr srcXs ⋆ R)) m3)
    (hQ : ∀ res st' m',
        st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
        st'.scratch = st.scratch →
        res ≠ 0#64 → BigInt.Denotes st' res z →
        (BiPool.LimbsAt pool st' ⋆ array64 srcPtr srcXs ⋆ R) m' →
        Q (res, ()) m') :
    Q ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64, ()) m3 := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hnatAbs : z.natAbs = v := by
    rw [hzDef]
    rcases hneg with rfl | rfl <;> simp only [↓reduceIte,
      Int.natAbs_natCast, Int.natAbs_neg, show ¬ (1#64 : BitVec 64) = 0#64 by decide]
  have hlimbs0Len : limbs0.length = st.limbs.length := by rw [hlimbs0, List.length_set]
  have hlimbs'Len : limbs'.length = st.limbs.length := by
    rw [hlimbs']; simp only [List.length_append, List.length_take, List.length_drop, hlimbs0Len]
    omega
  have hlenBv := bv64_add_one_add (k := st.len) (n := tn) (by omega)
    (by unfold biMaxLimbs at hmax'; omega)
  have hwf' : PoolState.Wf { st with len := st.len + 1 + tn, limbs := limbs' } :=
    ⟨by dsimp only; omega, by dsimp only; omega, hwf3⟩
  have hExt : st.Extends { st with len := st.len + 1 + tn, limbs := limbs' } := by
    refine ⟨rfl, rfl, hlimbs'Len, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [hlimbs', List.append_assoc, List.take_append_of_le_length
      (by simp only [List.length_take, hlimbs0Len]; omega),
      List.take_take, Nat.min_eq_left (by omega), hlimbs0]
    exact pool_set_extends_take (by omega)
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len) (by omega)
  have hvGe : 2 ^ 64 ≤ v := by
    have hneNil : srcXs.take tn ≠ [] := by
      intro h
      have hl := List.length_take_of_le htnLeSrc
      rw [h] at hl; simp only [List.length_nil] at hl; omega
    have hlast : (srcXs.take tn).getLast hneNil ≠ 0#64 := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      simp only [List.length_take_of_le htnLeSrc]
      rwa [getElem!_pos srcXs (tn - 1) (by omega)] at hnz
    have hlb := limbsVal_ge_pow_of_nonzero_last hneNil hlast
    rw [List.length_take_of_le htnLeSrc, htv] at hlb
    have hp : 2 ^ 64 ≤ 2 ^ (64 * (tn - 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hp hlb
  have hni : ¬ isInlineInt z := by
    unfold isInlineInt; rw [hzDef]
    rcases hneg with rfl | rfl
    · simp only [↓reduceIte]; omega
    · simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte]; omega
  have hden' : BigInt.Denotes { st with len := st.len + 1 + tn, limbs := limbs' }
      ((BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)) z := by
    refine Or.inr ⟨hni, hresNe, hresEv, by dsimp only; rw [hresIdx, ← htnDef]; omega,
      by omega, htnDef ▸ hmax', by rw [hresIdx]; exact hresEq, ?_, ?_, ?_⟩
    · dsimp only
      rw [hresIdx, ← htnDef, C0Grind.list_getD_eq_getElem (by omega)]
      have h1 : limbs'[st.len]'(by omega) =
          (limbs0.take (st.len + 1))[st.len]'(by
            simp only [List.length_take, hlimbs0Len]; omega) := by
        simp only [hlimbs', List.append_assoc]
        rw [List.getElem_append_left (by simp only [List.length_take, hlimbs0Len]; omega)]
      rw [h1, List.getElem_take]
      simp only [hlimbs0, List.getElem_set_self]
      have hsh := bv64_shl1_or_neg hmax' hneg
      rw [show (BitVec.ofNat 64 tn <<< 1#64) = (BitVec.ofNat 64 tn <<< (1 : Nat)) from rfl, hsh,
        hzDef]
      rcases hneg with rfl | rfl
      · have hnot : ¬ (v : Int) < 0 := by omega
        simp only [↓reduceIte, hnot]; rfl
      · have hlt0 : -(v : Int) < 0 := by omega
        simp only [show (1#64 = 0#64) = False from by decide, ↓reduceIte, hlt0]; rfl
    · dsimp only
      rw [hresIdx, ← htnDef]
      have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
        simp only [List.length_take, hlimbs0Len]; omega
      have hl2 : (srcXs.take tn).length = tn := List.length_take_of_le htnLeSrc
      have hd := List.drop_left (l₁ := limbs0.take (st.len + 1))
        (l₂ := srcXs.take tn ++ limbs0.drop (st.len + 1 + tn))
      rw [hl1] at hd
      have ht := List.take_left (l₁ := srcXs.take tn) (l₂ := limbs0.drop (st.len + 1 + tn))
      rw [hl2] at ht
      have hsl : (limbs'.drop (st.len + 1)).take tn = srcXs.take tn := by
        simp only [hlimbs', List.append_assoc]; rw [hd, ht]
      rw [hsl]
      exact htv.trans hnatAbs.symm
    · dsimp only
      rw [hresIdx, ← htnDef, C0Grind.list_getD_eq_getElem (by omega)]
      have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
        simp only [List.length_take, hlimbs0Len]; omega
      have hget : limbs'[st.len + tn]'(by omega) = srcXs[tn - 1]'(by omega) := by
        simp only [hlimbs', List.append_assoc]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]
        congr 1; omega
      rw [hget]
      rwa [getElem!_pos srcXs (tn - 1) (by omega)] at hnz
  apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
    { st with len := st.len + 1 + tn, limbs := limbs' } m3 hwf' hExt
    (by dsimp only; rw [← htnDef]; omega) rfl hresNe hden'
  unfold BiPool.LimbsAt; dsimp only
  rw [hlimbs'Len]; rw [hlenBv] at hm3
  have h0 : (cell64 pool st.limbsPtr ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 (st.len + 1 + tn)) ⋆
       (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        (array64 st.limbsPtr limbs' ⋆
         (cell64 (pool + 24#64) st.scratchPtr ⋆
          (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
           (array64 srcPtr srcXs ⋆ R))))))) m3 := by simpa only [sep_assoc] using hm3
  rw [sep_swap12_base (array64 st.limbsPtr limbs') (cell64 (pool + 24#64) _),
    sep_swap12_base (array64 st.limbsPtr limbs') (cell64 (pool + 32#64) _)] at h0
  simpa only [sep_assoc] using h0

private c0_subexpr! bi_pack_limbs_multi_sub from bi_pack_limbs_body at
  [callSkip, to_jnz, jnzF, to_jnz, jnzF]

private theorem bi_pack_limbs_multi_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pool neg src : BitVec 64} {st : PoolState} {srcXs : List (BitVec 64)}
    {v tn : Nat} {z : Int} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hneg : neg = 0#64 ∨ neg = 1#64)
    (htnLeSrc : tn ≤ srcXs.length)
    (htv : limbsVal (srcXs.take tn) = v)
    (hnz : srcXs[tn - 1]! ≠ 0#64)
    (hzDef : z = if neg = 0#64 then (v : Int) else -(v : Int))
    (htnDef : tn = biLimbs z)
    (hmax : tn < biMaxLimbs)
    (hfree : tn + 1 ≤ st.limbs.length - st.len)
    (hge2 : 2 ≤ tn)
    (htnToNat : (BitVec.ofNat 64 tn).toNat = tn)
    (hm : (BiPool.LimbsAt pool st ⋆ array64 src srcXs ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
      st'.scratch = st.scratch →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X (bi_pack_limbs_multi_sub pool neg src (BitVec.ofNat 64 tn)) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  have hm0 : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      array64 src srcXs ⋆
      (cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R)) m := by
    have h0 : (cell64 pool st.limbsPtr ⋆
        (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
         (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          (cell64 (pool + 24#64) st.scratchPtr ⋆
           (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
            (array64 st.limbsPtr st.limbs ⋆ (array64 src srcXs ⋆ R))))))) m := by
      unfold BiPool.LimbsAt at hm; simpa only [sep_assoc] using hm
    rw [sep_swap12_base (cell64 (pool + 32#64) _) (array64 st.limbsPtr st.limbs),
      sep_swap12_base (cell64 (pool + 24#64) _) (array64 st.limbsPtr st.limbs),
      sep_swap12_base (cell64 (pool + 32#64) _) (array64 src srcXs),
      sep_swap12_base (cell64 (pool + 24#64) _) (array64 src srcXs)] at h0
    simpa only [sep_assoc] using h0
  clear hm
  generalize hRsc : (cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆ R) = Rsc at hm0
  dsimp only [bi_pack_limbs_multi_sub]
  sym =>
    fsteps
    · ftactic =>
        unfold biMaxLimbs at hmax
        have hlt : (BitVec.ofNat 64 tn).toNat < 268435455 := by rw [htnToNat]; omega
        exfalso; c0_grind
    · ftactic =>
        rename_i m1 pk0 hpk0 hpk0Len hm1
        clear hm0
        have hsp := array64_split3 st.limbsPtr pk0 (st.len + 1) tn (by omega)
        obtain ⟨dstSlice, hdstDef⟩ : ∃ s, s = (pk0.drop (st.len + 1)).take tn := ⟨_, rfl⟩
        rw [← hdstDef] at hsp
        have hdstLen : dstSlice.length = tn := by
          rw [hdstDef]; simp only [List.length_take, List.length_drop, hpk0Len]; omega
        have hptrDst := bv64_ptr_add_mul8_one st.limbsPtr (k := st.len) (by omega)
        refine wp_call_spec hCopy ?_
        dsimp only [vals, Arg.val]
        refine ⟨dstSlice, srcXs,
          cell64 pool st.limbsPtr ⋆
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          array64 st.limbsPtr (pk0.take (st.len + 1)) ⋆
          array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1 + tn)))
            (pk0.drop (st.len + 1 + tn)) ⋆ Rsc,
          by change (BitVec.ofNat 64 tn).toNat ≤ dstSlice.length; rw [htnToNat]; omega,
          by change (BitVec.ofNat 64 tn).toNat ≤ srcXs.length; rw [htnToNat]; omega,
          ?_, ?_⟩
        · change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
            dstSlice ⋆ array64 src srcXs ⋆ _) m1
          rw [hptrDst]; rw [hsp] at hm1
          exact pack_copy_iff.mp (by simpa only [sep_assoc] using hm1)
        · intro m2 hm2
          clear hm1
          obtain ⟨limbs', hlimbs'Def⟩ :
              ∃ l, l = pk0.take (st.len + 1) ++ srcXs.take tn ++
                pk0.drop (st.len + 1 + tn) := ⟨_, rfl⟩
          have hdstUpd : srcXs.take (BitVec.ofNat 64 tn).toNat ++
              dstSlice.drop (BitVec.ofNat 64 tn).toNat = srcXs.take tn := by
            rw [htnToNat, List.drop_eq_nil_of_le (by omega), List.append_nil]
          have hm2Re : (cell64 pool st.limbsPtr ⋆
              cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
              array64 st.limbsPtr limbs' ⋆ array64 src srcXs ⋆ Rsc) m2 := by
            change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
              (srcXs.take (BitVec.ofNat 64 tn).toNat ++
                dstSlice.drop (BitVec.ofNat 64 tn).toNat) ⋆
              array64 src srcXs ⋆ _) m2 at hm2
            rw [hptrDst, hdstUpd] at hm2
            have hjn := array64_join3 st.limbsPtr (pk0.take (st.len + 1))
              (srcXs.take tn) (pk0.drop (st.len + 1 + tn)) (st.len + 1) tn
              (by simp only [List.length_take, hpk0Len]; omega)
              (by simp only [List.length_take]; omega)
            have h0 := pack_copy_iff.mpr hm2
            rwa [hjn, ← hlimbs'Def] at h0
          clear hm2
          sym =>
            fsteps
            ftactic =>
              rename_i m3 hm3
              rw [← hRsc] at hm3
              have hm3' : (cell64 pool st.limbsPtr ⋆
                  cell64 (pool + 8#64)
                    (BitVec.ofNat 64 st.len + 1#64 + BitVec.ofNat 64 tn) ⋆
                  cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                  array64 st.limbsPtr limbs' ⋆
                  (cell64 (pool + 24#64) st.scratchPtr ⋆
                   cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                   array64 src srcXs ⋆ R)) m3 := by
                have h0 : (cell64 pool st.limbsPtr ⋆
                    (cell64 (pool + 8#64)
                      (BitVec.ofNat 64 st.len + 1#64 + BitVec.ofNat 64 tn) ⋆
                     (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
                      (array64 st.limbsPtr limbs' ⋆
                       (array64 src srcXs ⋆
                        (cell64 (pool + 24#64) st.scratchPtr ⋆
                         (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
                          R))))))) m3 := by simpa only [sep_assoc] using hm3
                rw [sep_swap12_base (array64 src srcXs) (cell64 (pool + 24#64) _),
                  sep_swap12_base (array64 src srcXs) (cell64 (pool + 32#64) _)] at h0
                simpa only [sep_assoc] using h0
              exact bi_pack_limbs_multi_finish hwf hneg htnLeSrc htv hnz hzDef htnDef
                hmax hfree hge2 hpk0 hlimbs'Def hm3' hQ

theorem bi_pack_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biPackLimbsSpec xs m Q X → Func.wp Γ bi_pack_limbs.body xs m Q X := by
  rintro ⟨pool, neg, src, n, ⟨⟩⟩ m Q X ⟨st, srcXs, R, hwf, hneg, hnLe, hmax0, hfree0, hm, hQ0⟩
  unfold PoolState.freeLimbs at hfree0
  obtain ⟨v, hvDef⟩ : ∃ k, k = limbsVal (srcXs.take n.toNat) := ⟨_, rfl⟩
  obtain ⟨z, hzDef⟩ : ∃ x : Int, x = if neg = 0#64 then (v : Int) else -(v : Int) := ⟨_, rfl⟩
  rw [← hvDef, ← hzDef] at hmax0 hfree0 hQ0
  obtain ⟨tn, htnDef⟩ : ∃ k, k = biLimbs z := ⟨_, rfl⟩
  have hmax : tn < biMaxLimbs := htnDef ▸ hmax0
  have hfree : tn + 1 ≤ st.limbs.length - st.len := htnDef ▸ hfree0
  have hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs z + 1 →
      st'.scratch = st.scratch →
      res ≠ 0#64 → BigInt.Denotes st' res z →
      (BiPool.LimbsAt pool st' ⋆ array64 src srcXs ⋆ R) m' →
      Q (res, ()) m' := hQ0
  clear hmax0 hfree0 hQ0
  have hnatAbs : z.natAbs = v := by
    rw [hzDef]; rcases hneg with rfl | rfl <;> simp only [↓reduceIte,
      Int.natAbs_natCast, Int.natAbs_neg, show ¬ (1#64 : BitVec 64) = 0#64 by decide]
  have htnEq : trimLenLoop srcXs n.toNat = tn := by
    rw [htnDef]; unfold biLimbs; rw [hnatAbs, hvDef]
    exact trimLenLoop_eq_limbLenNat srcXs n.toNat hnLe
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have htnLt64 : tn < 2 ^ 64 := by unfold biMaxLimbs at hmax; omega
  have htnToNat : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htnLt64]
  dsimp only [Func.wp, bi_pack_limbs, bi_pack_limbs_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_call_spec hTrim ?_
      dsimp only [vals, Arg.val]
      refine ⟨srcXs, BiPool.LimbsAt pool st ⋆ R, hnLe,
        by
          have h0 : (BiPool.LimbsAt pool st ⋆ (array64 src srcXs ⋆ R)) m := by
            simpa only [sep_assoc] using hm
          rwa [sep_swap12_base (BiPool.LimbsAt pool st) (array64 src srcXs)] at h0, ?_⟩
      rw [htnEq]
      have hsrc0 : 0 < tn → 0 < srcXs.length := by
        intro hpos; have := trimLenLoop_le srcXs n.toNat; omega
      sym =>
        fsteps
        · ftactic =>
            have hbz0 : BitVec.ofNat 64 tn = 0#64 := by assumption
            have h0 : tn = 0 := by
              have := congrArg BitVec.toNat hbz0; rwa [htnToNat] at this
            have hv0 : v = 0 := by
              rw [hvDef]; exact (trimLenLoop_eq_zero_iff srcXs n.toNat hnLe).mp (by rw [htnEq, h0])
            have hz0 : z = 0 := by
              rw [hzDef, hv0]; rcases hneg with rfl | rfl <;> simp only [↓reduceIte,
                Int.natCast_zero, Int.neg_zero, show ¬ (1#64 : BitVec 64) = 0#64 by decide]
            rw [hz0] at hQ
            exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (by omega) rfl (by decide)
              (Or.inl ⟨isInlineInt_zero, encodeInline_zero⟩) hm
        · ftactic =>
            have hbz1 : BitVec.ofNat 64 tn = 1#64 := by assumption
            have h1 : tn = 1 := by
              have := congrArg BitVec.toNat hbz1; rwa [htnToNat] at this
            have hsrcPos : 0 < srcXs.length := hsrc0 (by omega)
            have hvEq : v = (srcXs[0]'hsrcPos).toNat := by
              have htv := limbsVal_trimLenLoop srcXs n.toNat hnLe
              rw [htnEq, h1, ← hvDef] at htv
              rcases srcXs with _ | ⟨x0, rest⟩
              · simp at hsrcPos
              · simp only [List.take_succ_cons, List.take_zero, limbsVal_singleton] at htv
                exact htv.symm
            have hmSrc : (array64 src srcXs ⋆ (BiPool.LimbsAt pool st ⋆ R)) m := by
              have h0 : (BiPool.LimbsAt pool st ⋆ (array64 src srcXs ⋆ R)) m := by
                simpa only [sep_assoc] using hm
              rwa [sep_swap12_base (BiPool.LimbsAt pool st) (array64 src srcXs)] at h0
            sym =>
              fsteps
              ftactic =>
                refine wp_call_spec hMag1 ?_
                dsimp only [vals, Arg.val]
                refine ⟨st, array64 src srcXs ⋆ R, hwf, hneg,
                  by unfold PoolState.freeLimbs; omega,
                  by simpa only [sep_assoc] using hm, ?_⟩
                dsimp only
                intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
                have hget0 : srcXs[0 / 8]'(by omega) = srcXs[0]'hsrcPos := rfl
                rw [hget0, ← hvEq, ← hzDef] at hden'
                dsimp only [wp]
                exact hQ res st' m' hwf' hExt (by rw [← htnDef]; omega) hscr' hne' hden'
                  (by simpa only [sep_assoc] using hm')
        · ftactic =>
            have hne0 : BitVec.ofNat 64 tn ≠ 0#64 := by assumption
            have hne1 : BitVec.ofNat 64 tn ≠ 1#64 := by assumption
            have hge2 : 2 ≤ tn := by
              have h0 : tn ≠ 0 := fun h => hne0 (by rw [h])
              have h1 : tn ≠ 1 := fun h => hne1 (by rw [h])
              omega
            have htnLeSrc : tn ≤ srcXs.length := by
              have := trimLenLoop_le srcXs n.toNat; omega
            have htv : limbsVal (srcXs.take tn) = v := by
              have h := limbsVal_trimLenLoop srcXs n.toNat hnLe
              rwa [htnEq, ← hvDef] at h
            have hnz : srcXs[tn - 1]! ≠ 0#64 := by
              have h := trimLenLoop_nonzero srcXs n.toNat (by omega)
              rwa [htnEq] at h
            exact bi_pack_limbs_multi_wp hCopy hwf hneg htnLeSrc htv hnz hzDef htnDef
              hmax hfree hge2 htnToNat hm hQ

/-! ## 7. `bi_from_i64_wp` -/

theorem bi_from_i64_wp (Γ : Env) (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec) :
    ∀ xs m Q X, biFromI64Spec xs m Q X → Func.wp Γ bi_from_i64.body xs m Q X := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hfree, hm, hQ⟩
  unfold Func.wp bi_from_i64 bi_from_i64_body
  wp_unfold
  constructor
  · intro hlt
    have h1 : (x + 0x4000000000000000#64).toNat < (0x8000000000000000#64).toNat :=
      of_decide_eq_true hlt
    have hi : isInlineInt x.toInt := (bv64_inline_check x).mp h1
    have henc := bv64_ofNat_lt_2_62_encode hi
    change Q ((x <<< 1#64) ||| 1#64, ()) m
    rw [henc]
    exact hQ (encodeInline x.toInt) st m hwf (PoolState.Extends.refl st) (by omega)
      (encodeInline_ne_zero _) (Or.inl ⟨hi, rfl⟩) hm
  · intro _
    refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧
        mv.1.toNat = x.toInt.natAbs) ?_ ?_
    · rintro _ ⟨mv, ⟨⟩⟩ m1 ⟨rfl, hmv⟩
      dsimp only [Blocks.get_here]
      have ⟨hshr, _⟩ := bv64_sign_mag x
      have hneg : x >>> 63#64 = 0#64 ∨ x >>> 63#64 = 1#64 := by
        rw [hshr]; split <;> simp
      refine wp_call_spec hMag1 ?_
      dsimp only [vals, Arg.val]
      unfold BiPool.At at hm
      refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, hneg, hfree,
        by simpa only [sep_assoc] using hm, ?_⟩
      dsimp only
      intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
      have hzEq : (if x >>> 63#64 = 0#64 then (mv.toNat : Int) else -(mv.toNat : Int)) =
          x.toInt := by
        rw [hshr, hmv]
        by_cases h : x.toInt < 0
        · simp only [h, ↓reduceIte, show (1#64 = 0#64) = False from by decide]; omega
        · simp only [h, ↓reduceIte]; omega
      have hden'' : BigInt.Denotes st' res x.toInt := by
        have : BigInt.Denotes st' res
            (if x >>> 63#64 = 0#64 then (mv.toNat : Int) else -(mv.toNat : Int)) := hden'
        rwa [hzEq] at this
      dsimp only [wp]
      refine hQ res st' m' hwf' hExt hlen' hne' hden'' ?_
      unfold BiPool.At; rw [hExt.2.1, hscr']; simpa only [sep_assoc] using hm'
    · intro J hJ
      wp_unfold
      have ⟨hshr, hmag⟩ := bv64_sign_mag x
      constructor
      · intro hne
        have hneg : x.toInt < 0 := by
          by_cases h : x.toInt < 0
          · exact h
          · rw [show x >>> 63 = x >>> 63#64 from rfl, hshr] at hne
            simp only [h, ↓reduceIte] at hne; exact absurd rfl hne
        exact hJ _ _ ⟨rfl, by
          change (0#64 - x).toNat = _
          simpa only [hneg, ↓reduceIte] using hmag⟩
      · intro h0
        have hnn : ¬ x.toInt < 0 := fun h => by
          rw [show x >>> 63 = x >>> 63#64 from rfl, hshr] at h0
          simp only [h, ↓reduceIte] at h0; exact absurd h0 (by decide)
        exact hJ _ _ ⟨rfl, by simpa only [hnn, ↓reduceIte] using hmag⟩

end

end LeanQbe.T.Std.BigNum.Proofs
