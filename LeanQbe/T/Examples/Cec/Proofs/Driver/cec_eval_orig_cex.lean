/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_eval_orig_cex
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_rd32
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proof for `cec_eval_orig_cex` (`Proofs.Driver.cec_eval_orig_cex`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Model
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common

private def bitBv (b : Bool) : BitVec 32 := if b then 1#32 else 0#32

private theorem bitBv_xor (a b : Bool) : bitBv a ^^^ bitBv b = bitBv (xor a b) := by
  cases a <;> cases b <;> decide

private theorem bitBv_and (a b : Bool) : bitBv a &&& bitBv b = bitBv (a && b) := by
  cases a <;> cases b <;> decide

private theorem bitBv_ne_eq {a b : Bool} (h : bitBv a ≠ bitBv b) : a ≠ b := by
  intro hab; subst hab; exact h rfl

private theorem u32_and1_eq_bitBv (l : UInt32) :
    (l.toBitVec &&& 1#32) = bitBv ((l &&& 1) != 0) := by
  have hm : (l.toBitVec &&& 1#32).toNat = l.toNat % 2 := bv32_and1_toNat l.toBitVec
  have hm2 : ((l &&& 1 : UInt32).toNat) = l.toNat % 2 := by
    change (l.toBitVec &&& 1#32).toNat = _; exact hm
  apply BitVec.eq_of_toNat_eq
  rcases Nat.mod_two_eq_zero_or_one l.toNat with h0 | h1
  · simp only [hm, h0, bitBv]
    have hb : ((l &&& 1 : UInt32) != 0) = false := by
      rw [Bool.eq_false_iff]; intro hne; rw [bne_iff_ne] at hne; apply hne
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hm2.trans h0
    simp [hb]
  · simp only [hm, h1, bitBv]
    have hb : ((l &&& 1 : UInt32) != 0) = true := by
      rw [bne_iff_ne]; intro heq
      have ht := congrArg UInt32.toNat heq
      rw [hm2] at ht; simp [h1] at ht
    simp [hb]

private theorem evalLit_bitBv (g : Aig) (ρ : Nat → Bool) (l : UInt32) :
    bitBv (g.evalNode ρ (l >>> 1).toNat) ^^^ (l.toBitVec &&& 1#32) =
      bitBv (g.evalLit ρ l) := by
  rw [u32_and1_eq_bitBv, bitBv_xor]
  rfl

private theorem u32_lsr1_toNat_eq (l : UInt32) :
    (l.toBitVec >>> 1#32).toNat = (l >>> 1).toNat := by
  rw [bv32_lsr1_toNat]
  change _ = (l.toBitVec >>> (1#32 : BitVec 32)).toNat
  rw [bv32_lsr1_toNat]

private theorem u32_nat_lsr1_toNat (l : UInt32) :
    (l.toBitVec >>> (1 : Nat)).toNat = (l >>> 1).toNat := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  rw [← u32_lsr1_toNat_eq, bv32_lsr1_toNat]

private theorem u32_and31_toNat (k : BitVec 32) : (k &&& 31#32).toNat = k.toNat % 32 := by
  rw [BitVec.toNat_and, show (31#32 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod k.toNat 5

private theorem u32_lsr5_toNat (k : BitVec 32) : (k >>> 5#32).toNat = k.toNat / 32 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem bv64_add_u32_mul4 (p : BitVec 64) (x : BitVec 32) :
    p + BitVec.setWidth 64 x * 4#64 = p + BitVec.ofNat 64 (4 * x.toNat) := by
  have hx := x.isLt
  have hcx : 4 * x.toNat < 2 ^ 64 := by omega
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm x.toNat 4,
    Nat.mod_eq_of_lt hcx]

private theorem piWord_bit_eq (nPi nWords i : Nat) (piBytes : List UInt8)
    (hi1 : 1 ≤ i) (hi2 : i ≤ nPi) (w : BitVec 32)
    (hw : (i - 1) / 32 < nWords → w = (rd32At piBytes (4 * ((i - 1) / 32))).toBitVec)
    (_hz : ¬ (i - 1) / 32 < nWords → w = 0#32) :
    let piWords := Array.ofFn (fun j : Fin nWords => rd32At piBytes (4 * j.1))
    let ρ := assignOfPiBits nPi piWords
    let k := BitVec.ofNat 32 (i - 1)
    let bit := if (i - 1) / 32 < nWords then (w >>> (k &&& 31#32)) &&& 1#32 else 0#32
    (i < 2 ^ 32) → bit = bitBv (ρ i) := by
  intro piWords ρ k bit hi32
  dsimp only [ρ, assignOfPiBits, bitBv]
  simp only [hi1, hi2, and_self, ↓reduceIte]
  have hkNat : k.toNat = i - 1 := by
    dsimp only [k]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : (i - 1) / 32 < nWords
  · simp only [hlt, ↓reduceIte, bit]
    have hgetD : piWords.getD ((i - 1) / 32) 0 = rd32At piBytes (4 * ((i - 1) / 32)) := by
      simp [piWords, Array.getD, hlt]
    rw [hgetD, hw hlt]
    let wd := rd32At piBytes (4 * ((i - 1) / 32))
    have hs1 : (k &&& 31#32).toNat = (i - 1) % 32 := by rw [u32_and31_toNat, hkNat]
    have hshift : (wd.toBitVec >>> (k &&& 31#32)) =
        (wd >>> UInt32.ofNat ((i - 1) % 32)).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      change (wd.toBitVec >>> (k &&& 31#32)).toNat = (wd >>> UInt32.ofNat ((i - 1) % 32)).toNat
      simp only [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, UInt32.toNat_shiftRight, hs1]
      congr 1; simp [Nat.mod_eq_of_lt (by omega : (i - 1) % 32 < 32)]
    rw [hshift]
    have hand1 : (wd >>> UInt32.ofNat ((i - 1) % 32)).toBitVec &&& 1#32 =
        bitBv (((wd >>> UInt32.ofNat ((i - 1) % 32)) &&& 1) != 0) :=
      u32_and1_eq_bitBv _
    exact hand1
  · simp only [hlt, ↓reduceIte, bit]
    have hgetD : piWords.getD ((i - 1) / 32) 0 = 0 := by
      simp [piWords, Array.getD, hlt]
    rw [hgetD]
    have h0 : ((0 : UInt32) >>> UInt32.ofNat ((i - 1) % 32) &&& 1 != 0) = false := by
      rw [Bool.eq_false_iff]; intro hne; rw [bne_iff_ne] at hne; apply hne
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change ((0 : UInt32) >>> UInt32.ofNat ((i - 1) % 32) &&& 1).toNat = 0
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight, show (0 : UInt32).toNat = 0 from rfl,
        Nat.zero_shiftRight, Nat.zero_and]
    rw [h0]; rfl

private structure EvalPiSt (orig : Aig) (ρ : Nat → Bool) (len : Nat) where
  i : BitVec 32
  l2n : List (BitVec 32)
  hi_ge : 1 ≤ i.toNat
  hi_le : i.toNat ≤ orig.A + 1
  hlen : l2n.length = len
  hall : ∀ u, u < i.toNat → l2n[u]? = some (bitBv (orig.evalNode ρ u))

private structure EvalGateSt (orig : Aig) (ρ : Nat → Bool) (origLen len : Nat) where
  i : BitVec 32
  l2n : List (BitVec 32)
  hi_ge : orig.A + 1 ≤ i.toNat
  hi_le : i.toNat ≤ origLen
  hlen : l2n.length = len
  hall : ∀ u, u < i.toNat → l2n[u]? = some (bitBv (orig.evalNode ρ u))

private theorem bv32_add1_lt_eo {x n : BitVec 32} (h : x.toNat < n.toNat) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem bv32_add1_le_eo {x n : BitVec 32} (h1 : x.toNat ≤ n.toNat)
    (h2 : n.toNat + 1 < 2 ^ 32) : (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem bv32_sub1_ge1_eo {x : BitVec 32} (h : 1 ≤ x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by bv_omega

private theorem bv32_ofNat_sub1_eq {x : BitVec 32} (h : 1 ≤ x.toNat) :
    BitVec.ofNat 32 (x.toNat - 1) = x - 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv32_sub1_ge1_eo h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem eo_origLen_bounds {a sz origLen l2nLen : Nat}
    (hOrigLen : origLen = a + 1 + sz) (hl2nLe : origLen ≤ l2nLen) :
    a + 1 ≤ origLen ∧ 0 < l2nLen := by omega

private theorem eo_pi_init_le (a : Nat) : (1#32 : BitVec 32).toNat ≤ a + 1 := by
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega

private theorem eo_eq_zero_of_lt1 {u : Nat} (h : u < (1#32 : BitVec 32).toNat) : u = 0 := by
  rw [show (1#32 : BitVec 32).toNat = 1 from rfl] at h; omega

private theorem eo_pi_step_bounds {i a origLen l2nLen : Nat}
    (hige : 1 ≤ i) (hle : i ≤ a) (hnpiLt : a + 1 ≤ origLen) (hl2nLe : origLen ≤ l2nLen) :
    i < l2nLen ∧ 1 ≤ i + 1 ∧ i + 1 ≤ a + 1 ∧ a + 1 - (i + 1) < a + 1 - i := by omega

private theorem eo_lt_prev {u i : Nat} (h1 : u < i + 1) (h2 : u ≠ i) : u < i := by omega

private theorem eo_rd32_bounds {widx nWords piLen : Nat}
    (hltw : widx < nWords) (hpiLen : 4 * nWords ≤ piLen) :
    4 * widx ≤ piLen ∧ 4 ≤ piLen - 4 * widx := by omega

private theorem eo_and31_mod32_lt (x : BitVec 32) : (x &&& 31#32).toNat < 32 := by
  rw [u32_and31_toNat]; exact Nat.mod_lt _ (by decide)

private theorem eo_pi_exit_eq {i a : Nat} (hle : i ≤ a + 1) (hnot : ¬ i ≤ a) : i = a + 1 := by
  omega

private theorem eo_gate_step_bounds {i a sz origLen origWLen l2nLen : Nat}
    (hige : a + 1 ≤ i) (hlt : i < origLen) (hOrigLen : origLen = a + 1 + sz)
    (hOrigWLen : origWLen = origLen) (hl2nLe : origLen ≤ l2nLen) :
    i < origWLen ∧ i < l2nLen ∧ i - (a + 1) < sz ∧ a + 1 + (i - (a + 1)) = i ∧
    a + 1 ≤ i + 1 ∧ i + 1 ≤ origLen ∧ origLen - (i + 1) < origLen - i := by omega

private theorem eo_div2_lt_l2n {g i origLen l2nLen : Nat}
    (hg : g / 2 < i) (hi : i < origLen) (hl2n : origLen ≤ l2nLen) : g / 2 < l2nLen := by omega

private theorem eo_div2_lt_l2n_out {p origLen l2nLen : Nat}
    (hp : p / 2 < origLen) (hl2n : origLen ≤ l2nLen) : p / 2 < l2nLen := by omega

private theorem eo_out_step_bounds {j nOut : Nat} (h : j < nOut) :
    j + 1 ≤ nOut ∧ nOut - (j + 1) < nOut - j := by omega

private theorem eo_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega

private theorem eo_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private def evalCexR1 (s : CecCtxState) (origW outW : List (BitVec 64))
    (bitsPtr : BitVec 64) (piBytes : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig origW ⋆ array64 s.out_pairs outW ⋆ bytesMem bitsPtr piBytes ⋆ R

private def evalCexGateR (s : CecCtxState) (outW : List (BitVec 64))
    (bitsPtr : BitVec 64) (piBytes : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.out_pairs outW ⋆ bytesMem bitsPtr piBytes ⋆ R

private def evalCexOutR (s : CecCtxState) (origW : List (BitVec 64))
    (bitsPtr : BitVec 64) (piBytes : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.orig_aig origW ⋆ bytesMem bitsPtr piBytes ⋆ R

/-- WP soundness proof for `cec_eval_orig_cex`. -/
public theorem cec_eval_orig_cex_wp (Γ : Env)
    (hRd32 : ∀ xs m Q X, cecRd32Spec xs m Q X → Γ "cec_rd32" [i64] [i32] xs m Q X) :
    ∀ xs m Q X, cecEvalOrigCexSpec xs m Q X → Func.wp Γ cec_eval_orig_cex_body xs m Q X := by
  rintro ⟨cxPtr, nWords, bitsPtr, ⟨⟩⟩ m Q X
    ⟨s, origW, outW, l2n, piBytes, orig, outs, R, hOrigInv, hOutInv, hl2nLe, hpiLen, hm, hQ⟩
  rcases hOrigInv with ⟨hwf, hnPi, hOrigLen, hOrigBd, hOrigWLen, hOrigGates⟩
  rcases hOutInv with ⟨hOutGe, hOutLe, hOutsLen, hOutWLen, hOutPairs⟩
  have hol32 : s.orig_len.toNat < 2 ^ 32 := s.orig_len.isLt
  have ⟨hnpiLt, hl2nPos⟩ := eo_origLen_bounds hOrigLen hl2nLe
  have hnpiAdd1Lt : s.n_pi.toNat + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (hnPi ▸ hnpiLt) hol32
  let piWords := Array.ofFn (fun j : Fin nWords.toNat => rd32At piBytes (4 * j.1))
  let ρ := assignOfPiBits orig.A piWords
  rw [cecCtxMem_eq_At] at hm
  have hmR1 : (Eq ((toCecCtx s).At cxPtr) ⋆ array (t := i32) s.local_to_node l2n ⋆
      evalCexR1 s origW outW bitsPtr piBytes R) m := by
    unfold evalCexR1; exact eo_sep_of_eq hm (by ac_rfl)
  clear hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32])
          (proj := fun st : EvalPiSt orig ρ l2n.length => (st.i, ()))
          (μ := fun st => orig.A + 1 - st.i.toNat)
          (Inv := fun _ => True)
          (MemPred := fun st => Eq ((toCecCtx s).At cxPtr) ⋆
            array (t := i32) s.local_to_node st.l2n)
          (R := evalCexR1 s origW outW bitsPtr piBytes R) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic =>
              refine hJ ⟨1#32, l2n.set 0 0#32, by decide,
                eo_pi_init_le orig.A, by simp, fun u hu => ?_⟩
                _ trivial ?_
              · have hu0 : u = 0 := eo_eq_zero_of_lt1 hu
                subst hu0
                rw [List.getElem?_set_self hl2nPos, Aig.evalNode_zero]; rfl
              · dsimp only; rename_i pk pk_h _ hm; rw [pk_h] at hm
                exact eo_sep_of_eq hm (by ac_rfl)
        · rintro J st ml _ hm1 ih
          dsimp only
          rw [Blocks.get_here]
          dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hilt : st.i.toNat ≤ s.n_pi.toNat := ‹st.i.toNat ≤ s.n_pi.toNat›
                have hi1 : (st.i + 1#32).toNat = st.i.toNat + 1 :=
                  bv32_add1_le_eo hilt hnpiAdd1Lt
                have hkEq : (st.i - 1#32).toNat = st.i.toNat - 1 :=
                  bv32_sub1_ge1_eo st.hi_ge
                have hwidxEq : ((st.i - 1#32) >>> 5#32).toNat = (st.i.toNat - 1) / 32 := by
                  rw [u32_lsr5_toNat, hkEq]
                have hileA : st.i.toNat ≤ orig.A := hnPi ▸ hilt
                refine wp_join_state (ts := [i32]) (proj := fun bit : BitVec 32 => (bit, ()))
                  (Inv := fun bit m' =>
                    bit = bitBv (ρ st.i.toNat) ∧
                    (Eq ((toCecCtx s).At cxPtr) ⋆ array (t := i32) s.local_to_node st.l2n ⋆
                      evalCexR1 s origW outW bitsPtr piBytes R) m') ?_ ?_
                · intro Jbit bit m' ⟨hbit, hm'⟩
                  rw [Blocks.get_here]
                  dsimp only
                  have hslen := st.hlen
                  have ⟨hib, hge1, hle1, hdec1⟩ :=
                    eo_pi_step_bounds st.hi_ge hileA hnpiLt hl2nLe
                  have hib' : st.i.toNat < st.l2n.length := hslen.symm ▸ hib
                  sym =>
                    fsteps
                    ftactic =>
                      refine ih ⟨st.i + 1#32, st.l2n.set st.i.toNat bit,
                        hi1 ▸ hge1, hi1 ▸ hle1, by simp [hslen], fun u hu => ?_⟩
                        _ (hi1 ▸ hdec1) trivial ?_
                      · rw [hi1] at hu
                        by_cases hue : u = st.i.toNat
                        · subst hue
                          rw [List.getElem?_set_self hib', hbit,
                            Aig.evalNode_atom orig ρ st.hi_ge hileA]
                        · rw [List.getElem?_set_ne (Ne.symm hue)]
                          exact st.hall u (eo_lt_prev hu hue)
                      · dsimp only; rename_i pk pk_h _ hm; rw [pk_h] at hm
                        exact eo_sep_of_eq hm (by ac_rfl)
                · intro Jbit hJbit
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hltw : ((st.i - 1#32) >>> 5#32).toNat < nWords.toNat := by
                          assumption
                        have ⟨hoff0, hdrop4⟩ := eo_rd32_bounds hltw hpiLen
                        have hmSplit : (bytesMem (bitsPtr +
                              BitVec.ofNat 64 (4 * ((st.i - 1#32) >>> 5#32).toNat))
                              (piBytes.drop (4 * ((st.i - 1#32) >>> 5#32).toNat)) ⋆
                            (bytesMem bitsPtr
                              (piBytes.take (4 * ((st.i - 1#32) >>> 5#32).toNat)) ⋆
                            Eq ((toCecCtx s).At cxPtr) ⋆
                            array (t := i32) s.local_to_node st.l2n ⋆
                            array64 s.orig_aig origW ⋆
                            array64 s.out_pairs outW ⋆ R)) ml := by
                          unfold evalCexR1 at hm1
                          rw [bytesMem_split bitsPtr piBytes hoff0] at hm1
                          exact eo_sep_of_eq hm1 (by ac_rfl)
                        have hpa := bv64_add_u32_mul4 bitsPtr ((st.i - 1#32) >>> 5#32)
                        apply wp_call_of_spec
                        refine hRd32 _ _ _ _
                          ⟨piBytes.drop (4 * ((st.i - 1#32) >>> 5#32).toNat), _,
                            by rw [List.length_drop]; exact hdrop4, hpa ▸ hmSplit, ?_⟩
                        dsimp only
                        sym =>
                          fsteps
                          ftactic =>
                            have hrd := rd32At_drop piBytes (4 * ((st.i - 1#32) >>> 5#32).toNat)
                            have hbit := piWord_bit_eq orig.A nWords.toNat st.i.toNat piBytes
                              st.hi_ge hileA
                              (rd32At
                                (piBytes.drop (4 * ((st.i - 1#32) >>> 5#32).toNat)) 0).toBitVec
                              (fun _ => by rw [hrd, hwidxEq, Nat.add_zero])
                              (fun hge => absurd (hwidxEq ▸ hltw) hge) st.i.isLt
                            have hmJoin : (Eq ((toCecCtx s).At cxPtr) ⋆
                                array (t := i32) s.local_to_node st.l2n ⋆
                                evalCexR1 s origW outW bitsPtr piBytes R) ml := by
                              unfold evalCexR1
                              rw [bytesMem_split bitsPtr piBytes hoff0]
                              exact eo_sep_of_eq hmSplit (by ac_rfl)
                            have hkBv : BitVec.ofNat 32 (st.i.toNat - 1) = st.i - 1#32 :=
                              bv32_ofNat_sub1_eq st.hi_ge
                            rw [hkBv] at hbit
                            simp only [hwidxEq ▸ hltw, ↓reduceIte] at hbit
                            have handMod : ((st.i - 1#32) &&& 31#32).toNat % 32 =
                                ((st.i - 1#32) &&& 31#32).toNat :=
                              Nat.mod_eq_of_lt (eo_and31_mod32_lt _)
                            have hshEq : ((rd32At (piBytes.drop
                                (4 * ((st.i - 1#32) >>> 5#32).toNat)) 0).toBitVec >>>
                                ((st.i - 1 &&& 31).toNat % 32)) =
                                (rd32At (piBytes.drop
                                  (4 * ((st.i - 1#32) >>> 5#32).toNat)) 0).toBitVec >>>
                                  (st.i - 1#32 &&& 31#32) := by
                              rw [BitVec.ushiftRight_eq',
                                show (st.i - 1 &&& 31 : BitVec 32) = st.i - 1#32 &&& 31#32 from rfl,
                                handMod]
                              exact (BitVec.ushiftRight_eq' _ _).symm
                            refine ⟨?_, hmJoin⟩
                            rw [hshEq]
                            exact hbit
                    · ftactic =>
                        have hgew : ¬ ((st.i - 1#32) >>> 5#32).toNat < nWords.toNat := by
                          assumption
                        have hbit := piWord_bit_eq orig.A nWords.toNat st.i.toNat piBytes
                          st.hi_ge hileA 0#32
                          (fun hlt => absurd (hwidxEq ▸ hlt) hgew) (fun _ => rfl) st.i.isLt
                        simp only [hwidxEq ▸ hgew, ↓reduceIte] at hbit
                        exact ⟨hbit, hm1⟩
            · ftactic =>
                have hiEq : st.i.toNat = orig.A + 1 :=
                  eo_pi_exit_eq st.hi_le (hnPi ▸ ‹¬ st.i.toNat ≤ s.n_pi.toNat›)
                have hm1G : (Eq ((toCecCtx s).At cxPtr) ⋆
                    array (t := i32) s.local_to_node st.l2n ⋆ array64 s.orig_aig origW ⋆
                    evalCexGateR s outW bitsPtr piBytes R) ml := by
                  unfold evalCexR1 at hm1; unfold evalCexGateR; exact eo_sep_of_eq hm1 (by ac_rfl)
                clear hm1
                refine wp_while_record (ts := [i32])
                  (proj := fun st2 : EvalGateSt orig ρ s.orig_len.toNat l2n.length =>
                    (st2.i, ()))
                  (μ := fun st2 => s.orig_len.toNat - st2.i.toNat)
                  (Inv := fun _ => True)
                  (MemPred := fun st2 => Eq ((toCecCtx s).At cxPtr) ⋆
                    array (t := i32) s.local_to_node st2.l2n ⋆ array64 s.orig_aig origW)
                  (R := evalCexGateR s outW bitsPtr piBytes R) ?_ ?_
                · intro J2 hJ2
                  sym =>
                    fsteps
                    ftactic =>
                      exact hJ2 ⟨st.i, st.l2n, Nat.le_of_eq hiEq.symm, hiEq ▸ hnpiLt,
                        st.hlen, st.hall⟩ _ trivial hm1G
                · rintro J2 st2 ml2 _ hm2 ih2
                  dsimp only
                  rw [Blocks.get_here]
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt : st2.i.toNat < s.orig_len.toNat :=
                          ‹st2.i.toNat < s.orig_len.toNat›
                        have hi1 : (st2.i + 1#32).toNat = st2.i.toNat + 1 := bv32_add1_lt_eo hlt
                        have hige2 := st2.hi_ge
                        obtain ⟨g, hgNodes, hOrigW, hg1, hg2⟩ :=
                          hOrigGates st2.i.toNat hige2 hlt
                        have hslen := st2.hlen
                        have ⟨hib, hibL0, hidx, hsum, hge2', hle2', hdec2⟩ :=
                          eo_gate_step_bounds hige2 hlt hOrigLen hOrigWLen hl2nLe
                        have hibL : st2.i.toNat < st2.l2n.length := hslen.symm ▸ hibL0
                        have hlt0 : (g.1.toBitVec >>> (1 : Nat)).toNat < st2.l2n.length := by
                          rw [u32_nat_lsr1_toNat, hslen]
                          exact Nat.lt_of_lt_of_le (Nat.lt_trans hg1 hlt) hl2nLe
                        have hlt1 : (g.2.toBitVec >>> (1 : Nat)).toNat < st2.l2n.length := by
                          rw [u32_nat_lsr1_toNat, hslen]
                          exact Nat.lt_of_lt_of_le (Nat.lt_trans hg2 hlt) hl2nLe
                        have hOrigEq : origW[st2.i.toNat]'hib = encodeGate64 g.1 g.2 :=
                          Option.some.inj ((List.getElem?_eq_getElem hib).symm.trans hOrigW)
                        have hlo : BitVec.setWidth 32 (encodeGate64 g.1 g.2 &&& 0xFFFFFFFF#64) =
                            g.1.toBitVec := bv64_encodeGate64_lo g.1 g.2
                        have hhi : BitVec.setWidth 32 (encodeGate64 g.1 g.2 >>> (32 : Nat)) =
                            g.2.toBitVec := bv64_encodeGate64_hi g.1 g.2
                        have hev0 : st2.l2n[(g.1.toBitVec >>> (1 : Nat)).toNat]'hlt0 =
                            bitBv (orig.evalNode ρ (g.1 >>> 1).toNat) := by
                          rw [← Option.some_inj, ← List.getElem?_eq_getElem hlt0,
                            u32_nat_lsr1_toNat]
                          exact st2.hall _ hg1
                        have hev1 : st2.l2n[(g.2.toBitVec >>> (1 : Nat)).toNat]'hlt1 =
                            bitBv (orig.evalNode ρ (g.2 >>> 1).toNat) := by
                          rw [← Option.some_inj, ← List.getElem?_eq_getElem hlt1,
                            u32_nat_lsr1_toNat]
                          exact st2.hall _ hg2
                        have hevGate : orig.evalNode ρ st2.i.toNat =
                            (orig.evalLit ρ g.1 && orig.evalLit ρ g.2) := by
                          have hgEq : orig.nodes[st2.i.toNat - (orig.A + 1)] = g := by
                            have := List.getElem?_eq_getElem (by simpa using hidx :
                              st2.i.toNat - (orig.A + 1) < orig.nodes.toList.length)
                            rw [← Array.getElem?_toList] at hgNodes
                            rw [hgNodes] at this; exact Option.some.inj this.symm
                          rw [← hsum, Aig.evalNode_gate hwf ρ hidx, hgEq]
                        sym =>
                          fsteps
                          ftactic =>
                            simp only [hOrigEq, hlo, hhi, hev0, hev1,
                              show (1 : BitVec 32) = 1#32 from rfl,
                              evalLit_bitBv, bitBv_and, ← hevGate] at *
                            refine ih2 ⟨st2.i + 1#32,
                              st2.l2n.set st2.i.toNat (bitBv (orig.evalNode ρ st2.i.toNat)),
                              hi1 ▸ hge2', hi1 ▸ hle2', by simp [hslen], ?_⟩
                              _ (hi1 ▸ hdec2) trivial ?_
                            · intro u hu; rw [hi1] at hu
                              by_cases hue : u = st2.i.toNat
                              · subst hue; exact List.getElem?_set_self hibL
                              · rw [List.getElem?_set_ne (Ne.symm hue)]
                                exact st2.hall u (eo_lt_prev hu hue)
                            · framecalc
                    · ftactic =>
                        have hiEq2 : st2.i.toNat = s.orig_len.toNat :=
                          eo_eq_of_le_not_lt st2.hi_le ‹¬ st2.i.toNat < s.orig_len.toNat›
                        have hm2O : (Eq ((toCecCtx s).At cxPtr) ⋆
                            array (t := i32) s.local_to_node st2.l2n ⋆ array64 s.out_pairs outW ⋆
                            evalCexOutR s origW bitsPtr piBytes R) ml2 := by
                          unfold evalCexGateR at hm2; unfold evalCexOutR
                          exact eo_sep_of_eq hm2 (by ac_rfl)
                        clear hm2
                        refine wp_while_state_pure (ts := [i32])
                          (proj := fun j : BitVec 32 => (j, ()))
                          (μ := fun j => s.n_out.toNat - j.toNat)
                          (Inv := fun j => j.toNat ≤ s.n_out.toNat) ?_ ?_
                        · intro J3 hJ3
                          sym =>
                            fsteps
                            ftactic => exact Nat.zero_le _
                        · rintro J3 j hjle ih3
                          rw [Blocks.get_here]
                          dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : j.toNat < s.n_out.toNat := ‹j.toNat < s.n_out.toNat›
                                obtain ⟨p, hpOuts, hpOutW, hp1, hp2⟩ := hOutPairs j.toNat hlt
                                have hslen := st2.hlen
                                have hibO : j.toNat < outW.length := hOutWLen.symm ▸ hlt
                                have hlt0 : (p.1.toBitVec >>> (1 : Nat)).toNat <
                                    st2.l2n.length := by
                                  rw [u32_nat_lsr1_toNat, hslen]
                                  exact Nat.lt_of_lt_of_le hp1 hl2nLe
                                have hlt1 : (p.2.toBitVec >>> (1 : Nat)).toNat <
                                    st2.l2n.length := by
                                  rw [u32_nat_lsr1_toNat, hslen]
                                  exact Nat.lt_of_lt_of_le hp2 hl2nLe
                                have hOutEq : outW[j.toNat]'hibO = encodeGate64 p.1 p.2 :=
                                  Option.some.inj
                                    ((List.getElem?_eq_getElem hibO).symm.trans hpOutW)
                                have hlo : BitVec.setWidth 32
                                    (encodeGate64 p.1 p.2 &&& 0xFFFFFFFF#64) =
                                    p.1.toBitVec := bv64_encodeGate64_lo p.1 p.2
                                have hloOf : BitVec.setWidth 32
                                    (encodeGate64 p.1 p.2 &&&
                                      (OfNat.ofNat 4294967295 : BitVec 64)) =
                                    p.1.toBitVec := bv64_encodeGate64_lo p.1 p.2
                                have hhi : BitVec.setWidth 32
                                    (encodeGate64 p.1 p.2 >>> (32 : Nat)) =
                                    p.2.toBitVec := bv64_encodeGate64_hi p.1 p.2
                                have hhiOf : BitVec.setWidth 32
                                    (encodeGate64 p.1 p.2 >>> (OfNat.ofNat 32 : BitVec 64)) =
                                    p.2.toBitVec := by
                                  rw [BitVec.ushiftRight_eq',
                                    show (OfNat.ofNat 32 : BitVec 64).toNat = 32 from rfl]
                                  exact bv64_encodeGate64_hi p.1 p.2
                                have hp1i : (p.1 >>> 1).toNat < st2.i.toNat := by
                                  rw [hiEq2]; exact hp1
                                have hp2i : (p.2 >>> 1).toNat < st2.i.toNat := by
                                  rw [hiEq2]; exact hp2
                                have hev0 : st2.l2n[(p.1.toBitVec >>> (1 : Nat)).toNat]'hlt0 =
                                    bitBv (orig.evalNode ρ (p.1 >>> 1).toNat) := by
                                  rw [← Option.some_inj, ← List.getElem?_eq_getElem hlt0,
                                    u32_nat_lsr1_toNat]
                                  exact st2.hall _ hp1i
                                have hev1 : st2.l2n[(p.2.toBitVec >>> (1 : Nat)).toNat]'hlt1 =
                                    bitBv (orig.evalNode ρ (p.2 >>> 1).toNat) := by
                                  rw [← Option.some_inj, ← List.getElem?_eq_getElem hlt1,
                                    u32_nat_lsr1_toNat]
                                  exact st2.hall _ hp2i
                                have hj1 : (j + 1#32).toNat = j.toNat + 1 := bv32_add1_lt_eo hlt
                                have ⟨hjle', hjdec'⟩ := eo_out_step_bounds hlt
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      refine hQ true st2.l2n _ st2.hlen ?_ ?_
                                      · unfold evalCexOutR at hm2O; rw [← cecCtxMem_eq_At] at hm2O
                                        exact eo_sep_of_eq hm2O (by ac_rfl)
                                      · intro _
                                        have hpMem : p ∈ outs := by
                                          have hje : j.toNat < outs.length := hOutsLen.symm ▸ hlt
                                          have := List.getElem?_eq_getElem hje
                                          rw [hpOuts] at this; cases this
                                          exact List.getElem_mem hje
                                        refine ⟨ρ, p, hpMem, bitBv_ne_eq ?_⟩
                                        simp only [← evalLit_bitBv]
                                        simp only [hOutEq, hlo, hloOf, hhi, hhiOf, hev0, hev1,
                                          show (1 : BitVec 32) = 1#32 from rfl] at *
                                        exact by assumption
                                  · ftactic =>
                                      rw [show (1 : BitVec 32) = 1#32 from rfl, hj1]; exact hjdec'
                                  · ftactic =>
                                      rw [show (1 : BitVec 32) = 1#32 from rfl, hj1]; exact hjle'
                            · ftactic =>
                                sym =>
                                  fsteps
                                  ftactic =>
                                    refine hQ false st2.l2n _ st2.hlen ?_ (fun h => by cases h)
                                    unfold evalCexOutR at hm2O; rw [← cecCtxMem_eq_At] at hm2O
                                    exact eo_sep_of_eq hm2O (by ac_rfl)

end LeanQbe.T.Examples.Cec.Proofs.Driver
