/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Data.Rat.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Proofs.Spectral.ApplyEntry`: WP Proof for `bwen_spectral_apply_banded_bytes` (`<= std3`)

Verifies EXPORT 1 (`bwen_spectral_apply_banded_bytes`) by composing:
- Entry buffer/alignment guards → `apply_s1_wp` (`BWN1` header & size) → `apply_s2_wp` (`SPC1`
  header, size & section split) → `apply_s3_wp` (`L_band` finiteness scan) → `apply_s4_wp`
  (optional weights & `cap_ratio` validation) → `apply_s5_wp` (optional banded Cholesky check +
  `BWN1` tail validation/copy) → `ApplyEntryTail.apply_s6_wp` (column loop + `y` apply +
  `iv64.h` error certificate emission).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral
open LeanQbe.T.Examples.NumOpt.Src.Spectral
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntryTail
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

/-! ## 1. Bit-Packing, Flag, & Error-Exit Helpers -/

private theorem pack_n_and_b_eq {nBV bBV : BitVec 64}
    (hnM : nBV.toNat ≤ bwenMaxDim) (hbM : bBV.toNat ≤ spcMaxBw) :
    ((nBV ||| (bBV <<< 32#64)) &&& 0xFFFFFFFF#64).toNat = nBV.toNat ∧
    ((nBV ||| (bBV <<< 32#64)) >>> 32#64).toNat = bBV.toNat := by
  unfold bwenMaxDim at hnM; unfold spcMaxBw at hbM
  have hsh : bBV <<< 32#64 = bBV <<< 32 := rfl
  have hsr : ∀ x : BitVec 64, x >>> 32#64 = x >>> 32 := fun _ => rfl
  rw [hsh, hsr]
  have hlo : (nBV ||| (bBV <<< 32)) &&& 0xFFFFFFFF#64 = nBV := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
    by_cases h32 : i < 32
    · have hm : (0xFFFFFFFF#64 : BitVec 64)[i] = true := by
        rw [BitVec.getElem_eq_testBit_toNat]
        change (2 ^ 32 - 1).testBit i = true
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h32
      simp [hm, show ¬ 32 ≤ i by omega]
    · have hm : (0xFFFFFFFF#64 : BitVec 64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        change (2 ^ 32 - 1).testBit i = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false h32
      have hn0 : nBV[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt : nBV.toNat < 2 ^ i := by omega
        rw [Nat.div_eq_of_lt hlt]; rfl
      simp [hm, hn0]
  have hhi : (nBV ||| (bBV <<< 32)) >>> 32 = bBV := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_ushiftRight]
    by_cases h32 : 32 + i < 64
    · have hn0 : nBV[32 + i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 32 ≤ 2 ^ (32 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt : nBV.toNat < 2 ^ (32 + i) := by omega
        rw [Nat.div_eq_of_lt hlt]; rfl
      simp [h32, hn0]
    · have hb0 : bBV[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt : bBV.toNat < 2 ^ i := by omega
        rw [Nat.div_eq_of_lt hlt]; rfl
      have hge : nBV.getLsbD (32 + i) = false := by
        rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 64 ≤ 2 ^ (32 + i) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le nBV.isLt hpow)]; rfl
      simp [h32, hb0, hge]
  exact ⟨congrArg BitVec.toNat hlo, congrArg BitVec.toNat hhi⟩

private theorem spcHasWeights_iff (f : BitVec 64) :
    spcHasWeights f = true ↔ (f &&& 1#64) ≠ 0#64 := by
  unfold spcHasWeights spcFlagHasWeights; simp

private theorem spcHasCheckCap_iff (f : BitVec 64) :
    spcHasCheckCap f = true ↔ (f &&& 4#64) ≠ 0#64 := by
  unfold spcHasCheckCap spcFlagCheckCap; simp

private theorem spcHasNormalM_iff (f : BitVec 64) :
    spcHasNormalM f = true ↔ (f &&& 2#64) ≠ 0#64 := by
  unfold spcHasNormalM spcFlagHasNormalM; simp

private theorem bytes64_ofBytes_take8 (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    BitVec.ofInt 64 (Int.ofBytes (((bytes64 ws).drop (8 * k)).take 8)) = ws.getD k 0#64 := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    have hcons : bytes64 (w :: rest) = Int.toBytes 8 w.toInt ++ bytes64 rest := rfl
    have hlen8 : (Int.toBytes 8 w.toInt).length = 8 := Int.toBytes_length 8 w.toInt
    cases k with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some]
      rw [hcons, List.take_left' hlen8, BitVec.ofInt_ofBytes_toBytes 64 8 rfl w]
    | succ k' =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [hcons, show 8 * (k' + 1) = 8 + 8 * k' by omega, ← List.drop_drop,
        List.drop_left' hlen8]
      exact ih k' (by simp at hk; omega)

private c0_subexpr! applyErr1 from applyS1 at
  [after_call "bwen_sc_prob_bytes_size", to_group 1, body 0]

private c0_subexpr! applyErr2 from applyS2 at
  [after_call "bwen_sc_cond_bytes_size", to_group 1, body 0]

private c0_subexpr! applyErr3 from applyS3 at
  [to_group 1, body 0, to_jnz 1, jnzT, to_jnz 1, jnzF]

private c0_subexpr! applyErr4a from applyS4 at
  [to_group 1, entry, to_jnz 1, jnzT, to_group 1, body 0,
   after_call "bwen_sc_validate_weights", to_jnz 1, jnzF]

private c0_subexpr! applyErr4b from applyS4 at
  [to_group 1, entry, to_jnz 1, jnzF, to_jnz 1, jnzT]

private c0_subexpr! applyErr5c from applyS5 at
  [to_group 1, entry, to_jnz 1, jnzT, after_call "bwen_sc_check_chol_banded", to_jnz 1, jnzF]

private c0_subexpr! applyErr5t from applyS5 at
  [to_group 1, body 0, after_call "bwen_sc_validate_and_copy_tail", to_jnz 1, jnzF]

private theorem wp_err_entry {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErrBlock workPtr wlen) m := by
  by_cases hok : workPtr ≠ 0#64 ∧ 64 ≤ wb.length ∧ (workPtr &&& 7#64) = 0#64
  · obtain ⟨hwNe, hw64, hwAl⟩ := hok
    obtain ⟨hdrWs, hhdrL, _, hsp⟩ := work_split_hdr_only hw64 hwb60 (workPtr := workPtr)
    rw [hsp, array64_hdr8_split hhdrL] at hm
    unfold applyErrBlock
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact absurd (by assumption : workPtr = 0#64) hwNe
        | (have hlt : wlen.toNat < 64 := by assumption; omega)
        | exact absurd hwAl (by assumption)
        | (rename_i m' hm'
           obtain ⟨hlen', hjoin⟩ := work_rejoin_hdr_only hw64 (hdrWs' :=
             [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
              6#64, 0#64, 0#64, 0x7FF0000000000000#64]) rfl hwb60 (workPtr := workPtr)
           refine hQ 0#64 _ m' hlen' (Or.inl rfl) ?_ (fun h => absurd h (by decide))
           rw [← hjoin, ← array64_hdr8_join]
           exact sep_cast hm' (by fperm))
  · unfold applyErrBlock
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (have h1 : workPtr ≠ 0#64 := by assumption
           have h2 : ¬ wlen.toNat < 64 := by assumption
           have h3 : (workPtr &&& 7#64) = 0#64 := by assumption
           exact absurd ⟨h1, by omega, h3⟩ hok)
        | exact hQ 0#64 wb m rfl (Or.inl rfl) (by assumption) (fun h => absurd h (by decide))

private theorem wp_err_code1 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr1 workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold applyErr1
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0#64) hworkNe
      | (have hltW : wlen.toNat < 64 := by assumption; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes condPtr cb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 1#64, 0#64, 0#64, 0x7FF0000000000000#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit houtL hwb60 hmJ rfl hQ)

private theorem wp_err_code2 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr2 workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold applyErr2
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0#64) hworkNe
      | (have hltW : wlen.toNat < 64 := by assumption; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes condPtr cb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 2#64, 0#64, 0#64, 0x7FF0000000000000#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit houtL hwb60 hmJ rfl hQ)

private theorem wp_err_code3 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr4a workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold applyErr4a
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0#64) hworkNe
      | (have hltW : wlen.toNat < 64 := by assumption; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes condPtr cb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 3#64, 0#64, 0#64, 0x7FF0000000000000#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit houtL hwb60 hmJ rfl hQ)

private theorem wp_err_code4 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr condPtr workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes condPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness pb cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyErr5c workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold applyErr5c
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0#64) hworkNe
      | (have hltW : wlen.toNat < 64 := by assumption; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes condPtr cb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 4#64, 0#64, 0#64, 0x7FF0000000000000#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit houtL hwb60 hmJ rfl hQ)

private theorem loadVal_f64_cell64 {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal m f64 a = some v :=
  loadVal_cell (t := f64) (by decide) h

/-! ## 2. Stage 5 (`applyS5`): Optional Banded Cholesky Check & Tail Validation/Copy -/

private theorem apply_s5_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hCheckChol : Γ.Has "bwen_sc_check_chol_banded" bwenScCheckCholBandedSpec)
    (hApplyVec : Γ.Has "bwen_sc_apply_vec_banded" bwenScApplyVecBandedSpec)
    (hValTail : Γ.Has "bwen_sc_validate_and_copy_tail" bwenScValidateAndCopyTailSpec)
    (C : ApplyCtx) {lPtr curOff wPtr : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (_hlPtrEq : lPtr = C.condPtr + 64#64)
    (hcurOff : curOff = BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
      if spcHasWeights C.cflags then C.nBV.toNat else 0)))
    (hlFin : ∀ k : Fin ((C.bBV.toNat + 1) * C.nBV.toNat),
      f64IsFinite (C.lws.getD k.val 0#64) = true)
    (hwPtrIff : (wPtr != 0#64) = spcHasWeights C.cflags)
    (hwFin : spcHasWeights C.cflags = true →
      ∀ i : Fin C.nBV.toNat, f64IsFinite (C.wws.getD i.val 0#64) = true)
    (hnoCap : spcHasWeights C.cflags = false → spcHasCheckCap C.cflags = false)
    (hWCap : WeightsCapValid (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
      (spcHasCheckCap C.cflags) (f64ValRat (scEffCapBits C.capBit)))
    (hCondSplit : bytes C.condPtr C.cb =
      (array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
        (array64 C.condPtr (C.cws.take 8) ⋆
          (if spcHasNormalM C.cflags then
            array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
              if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp))))
    (hm0 : (array64 C.workPtr C.hdrWs ⋆ bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
      array64 (C.workPtr + 64#64) C.outWs ⋆
      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
        (C.wb.drop (64 + C.pb.length)) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = C.wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆ bytes C.workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness C.pb C.cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyS5 C.probPtr C.plen C.condPtr C.workPtr C.wlen C.nBV C.pBV C.ngBV C.bBV
      C.cflags C.tolBit lPtr curOff wPtr) m0 := by
  have houtL8 : C.outWs.length * 8 = C.pb.length := by
    rw [C.houtWsL, C.hpwsL, C.hpLenEq]
  have hpwsB_mem : array64 C.probPtr C.pws = bytes C.probPtr C.pb := by
    rw [array64_eq_bytes C.probPtr C.pws (by
      have := bwenProbBytesSize_lt_2_60 C.nBV.toNat C.pBV.toNat C.ngBV.toNat
      have := C.hpwsL; omega), C.hpwsB]
  have hnb := pack_n_and_b_eq C.hnM C.hbM
  unfold applyS5
  sym =>
    fsteps_nogrp
    fjoin (fun (cholHiBit, ()) mJ =>
      ∃ hdrWsJ : List (BitVec 64),
        hdrWsJ.length = 8 ∧
        f64IsFinite cholHiBit = true ∧ 0 ≤ f64ValRat cholHiBit ∧
        (spcHasNormalM C.cflags = true →
          ∀ k : Fin ((C.bBV.toNat + 1) * C.nBV.toNat),
            f64IsFinite (C.mws.getD k.val 0#64) = true) ∧
        (spcHasNormalM C.cflags = true →
          f64IsFinite C.tolBit = true ∧ 0 ≤ f64ValRat C.tolBit ∧
          (∀ j : Fin C.nBV.toNat,
            0 ≤ (decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).band 0 j.val) ∧
          frobSq (matSub (decodeLowerBand C.nBV.toNat C.bBV.toNat C.lws).gram
            (decodeSymBandMat C.nBV.toNat C.bBV.toNat C.mws)) ≤ ratSq (f64ValRat cholHiBit) ∧
          (0 < f64ValRat C.tolBit → f64ValRat cholHiBit ≤ f64ValRat C.tolBit)) ∧
        (array64 C.workPtr hdrWsJ ⋆ bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
          array64 (C.workPtr + 64#64) C.outWs ⋆
          bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
            (C.wb.drop (64 + C.pb.length)) ⋆ R) mJ)
    · tactic =>
        rename_i cholHiBit mJ hdrWsJ hhdrJL hCholFin hCholNN hmFin hCholOk hmJ
        sym =>
          fsteps_nogrp
          tactic =>
            by_cases hnullT : C.probPtr = 0#64 ∨ C.workPtr + 64#64 = 0#64
            · refine head_wp_call (vs := (C.probPtr, C.workPtr + 64#64, C.nBV, C.pBV, C.ngBV,
                C.plen, ())) rfl
                (hValTail _ mJ _ X ⟨fun _ => ?_, fun h1 h2 => by
                  rcases hnullT with h | h <;> first | exact absurd h h1 | exact absurd h h2⟩)
              sym =>
                fsteps_nogrp
                tactic =>
                  exact wp_err_code1 C.hworkNe C.hworkAl C.hwl C.hfit hhdrJL houtL8 C.hwb60
                    hmJ hQ
            · have hpNe : C.probPtr ≠ 0#64 := fun h => hnullT (Or.inl h)
              have hoNe : C.workPtr + 64#64 ≠ 0#64 := fun h => hnullT (Or.inr h)
              have hFrameT : (array64 C.probPtr C.pws ⋆ array64 (C.workPtr + 64#64) C.outWs ⋆
                  (array64 C.workPtr hdrWsJ ⋆ bytes C.condPtr C.cb ⋆
                    bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                      (C.wb.drop (64 + C.pb.length)) ⋆ R)) mJ := by
                rw [hpwsB_mem]; exact sep_cast hmJ (by fperm)
              refine head_wp_call (vs := (C.probPtr, C.workPtr + 64#64, C.nBV, C.pBV, C.ngBV,
                C.plen, ())) rfl
                (hValTail _ mJ _ X ⟨fun hbad => by
                    rcases hbad with h | h
                    · exact absurd h hpNe
                    · exact absurd h hoNe,
                  fun _ _ =>
                    ⟨C.hn1, C.hnM, C.hp1, C.hpM, C.hng, by rw [C.hpl, C.hpLenEq],
                     C.pws, C.outWs, _, hFrameT, by rw [C.hpl, C.hpLenEq]; exact C.hpwsL,
                     C.houtWsL, fun okT outWs' mT houtWs'L hmT hokT => ?_⟩⟩)
              have hmT' : (array64 C.workPtr hdrWsJ ⋆ bytes C.probPtr C.pb ⋆
                  bytes C.condPtr C.cb ⋆ array64 (C.workPtr + 64#64) outWs' ⋆
                  bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                    (C.wb.drop (64 + C.pb.length)) ⋆ R) mT := by
                rw [← hpwsB_mem]; exact sep_cast hmT (by fperm)
              have hout'L8 : outWs'.length * 8 = C.pb.length := by
                rw [houtWs'L, C.hpwsL, C.hpLenEq]
              cases okT
              · sym =>
                  fsteps_nogrp
                  tactic =>
                    exact wp_err_code1 C.hworkNe C.hworkAl C.hwl C.hfit hhdrJL hout'L8 C.hwb60
                      hmT' hQ
              · obtain ⟨hlp, hln, hrho, hbox, hgrp, hhc, htc⟩ := hokT rfl
                sym =>
                  fstep
                  tactic =>
                    let C' : ApplyCtx := { C with hdrWs := hdrWsJ, hhdrL := hhdrJL }
                    let P' : ApplyPostTail C' lPtr wPtr (C.nBV ||| (C.bBV <<< 32#64))
                        cholHiBit outWs' :=
                      { houtWs'L := houtWs'L, hnAndBEq := hnb, hlFin := hlFin,
                        hwPtrIff := hwPtrIff, hwFin := hwFin, hnoCap := hnoCap, hmFin := hmFin,
                        hWCap := hWCap, hCholFin := ⟨hCholFin, hCholNN⟩, hCholOk := hCholOk,
                        htailLp := hlp, htailLn := hln, htailRho := hrho, htailBox := hbox,
                        htailGrp := hgrp, hhdrCopy := hhc, htailCopy := htc,
                        hCondSplit := hCondSplit }
                    fsplit_wp (apply_s6_wp hSqrtHi hApplyVec C' P' hmT' hQ)
    · fsteps_nogrp
      · tactic =>
          have hhasM : spcHasNormalM C.cflags = true :=
            (spcHasNormalM_iff C.cflags).mpr (by assumption)
          have hmLen : C.mws.length = (C.bBV.toNat + 1) * C.nBV.toNat := (C.hmwsEq hhasM).2
          by_cases hnullM : lPtr = 0#64 ∨ C.condPtr + curOff = 0#64 ∨ C.workPtr + 8#64 = 0#64
          · refine head_wp_call (vs := (lPtr, C.condPtr + curOff, C.nBV ||| (C.bBV <<< 32#64),
              C.tolBit, C.workPtr + 8#64, ())) rfl
              (hCheckChol _ m0 _ X ⟨fun _ => ?_, fun h1 h2 h3 _ _ _ _ => by
                rcases hnullM with h | h | h
                · exact absurd h h1
                · exact absurd h h2
                · exact absurd h h3⟩)
            sym =>
              fsteps_nogrp
              tactic =>
                exact wp_err_code4 C.hworkNe C.hworkAl C.hwl C.hfit C.hhdrL houtL8 C.hwb60
                  hm0 hQ
          · have hlNeM : lPtr ≠ 0#64 := fun h => hnullM (Or.inl h)
            have hmNe : C.condPtr + curOff ≠ 0#64 := fun h => hnullM (Or.inr (Or.inl h))
            have hsNe : C.workPtr + 8#64 ≠ 0#64 := fun h => hnullM (Or.inr (Or.inr h))
            have hmSp : (cell64 (C.workPtr + 8#64) (C.hdrWs.getD 1 0#64) ⋆
                array64 lPtr C.lws ⋆ array64 (C.condPtr + curOff) C.mws ⋆
                (cell64 C.workPtr (C.hdrWs.getD 0 0#64) ⋆
                 cell64 (C.workPtr + 16#64) (C.hdrWs.getD 2 0#64) ⋆
                 cell64 (C.workPtr + 24#64) (C.hdrWs.getD 3 0#64) ⋆
                 cell64 (C.workPtr + 32#64) (C.hdrWs.getD 4 0#64) ⋆
                 cell64 (C.workPtr + 40#64) (C.hdrWs.getD 5 0#64) ⋆
                 cell64 (C.workPtr + 48#64) (C.hdrWs.getD 6 0#64) ⋆
                 cell64 (C.workPtr + 56#64) (C.hdrWs.getD 7 0#64) ⋆
                 bytes C.probPtr C.pb ⋆
                 (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
                 array64 C.condPtr (C.cws.take 8) ⋆
                 array64 (C.workPtr + 64#64) C.outWs ⋆
                 bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                   (C.wb.drop (64 + C.pb.length)) ⋆ R)) m0 := by
              rw [array64_hdr8_split C.hhdrL, hCondSplit, ite_eq_left hhasM, ← hcurOff] at hm0
              exact sep_cast hm0 (by fperm)
            refine head_wp_call (vs := (lPtr, C.condPtr + curOff, C.nBV ||| (C.bBV <<< 32#64),
              C.tolBit, C.workPtr + 8#64, ())) rfl
              (hCheckChol _ m0 _ X ⟨fun hbad => by
                  rcases hbad with h | h | h | h | h | h | h
                  · exact absurd h hlNeM
                  · exact absurd h hmNe
                  · exact absurd h hsNe
                  · rw [hnb.1] at h; have := C.hn1; omega
                  · rw [hnb.1] at h; have := C.hnM; omega
                  · rw [hnb.2] at h; have := C.hbM; omega
                  · rw [hnb.1, hnb.2] at h; have := C.hbn; omega,
                fun _ _ _ _ _ _ _ =>
                  ⟨C.lws, C.mws, C.hdrWs.getD 1 0#64, _, hmSp,
                   by rw [hnb.1, hnb.2]; exact C.hlwsL, by rw [hnb.1, hnb.2]; exact hmLen,
                   fun okC err' mC hmC hokC => ?_⟩⟩)
            let hdrWs' := [C.hdrWs.getD 0 0#64, err', C.hdrWs.getD 2 0#64, C.hdrWs.getD 3 0#64,
              C.hdrWs.getD 4 0#64, C.hdrWs.getD 5 0#64, C.hdrWs.getD 6 0#64, C.hdrWs.getD 7 0#64]
            have hmCRej : (array64 C.workPtr hdrWs' ⋆ bytes C.probPtr C.pb ⋆
                bytes C.condPtr C.cb ⋆ array64 (C.workPtr + 64#64) C.outWs ⋆
                bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                  (C.wb.drop (64 + C.pb.length)) ⋆ R) mC := by
              rw [hCondSplit, ite_eq_left hhasM, ← hcurOff, ← array64_hdr8_join]
              exact sep_cast hmC (by fperm)
            cases okC
            · sym =>
                fsteps_nogrp
                tactic =>
                  exact wp_err_code4 C.hworkNe C.hworkAl C.hwl C.hfit rfl houtL8 C.hwb60
                    hmCRej hQ
            · obtain ⟨htF, htNN, heF, heNN, hlmF, hDiagNN, hfr, htol⟩ := hokC rfl
              dsimp only at hmC
              sym =>
                fsteps_nogrp
                tactic =>
                  have ha8 : C.workPtr + (8 : BitVec 64) + (0 : BitVec 64) * (8 : BitVec 64) =
                      C.workPtr + 8#64 := by simp
                  have hld : loadVal mC f64 (C.workPtr + 8#64) = some err' :=
                    loadVal_f64_cell64 (sep_cast hmC (by fperm))
                  refine ⟨err', by dsimp only; rw [ha8]; exact hld, ?_⟩
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      refine ⟨hdrWs', rfl, heF, heNN, (fun _ k => ?_),
                        (fun _ => ⟨htF, htNN, ?_, ?_, htol⟩), hmCRej⟩
                      · exact (hlmF ⟨k.val, by rw [hnb.1, hnb.2]; exact k.isLt⟩).2
                      · intro j
                        have hj := hDiagNN ⟨j.val, by rw [hnb.1]; exact j.isLt⟩
                        unfold decodeLowerBand at hj ⊢; dsimp only at hj ⊢
                        rw [ite_eq_left ⟨Nat.zero_le _, by rw [hnb.1]; exact j.isLt⟩,
                          Nat.zero_mul] at hj
                        rw [ite_eq_left ⟨Nat.zero_le _, j.isLt⟩, Nat.zero_mul]; exact hj
                      · generalize hN :
                          ((C.nBV ||| (C.bBV <<< 32#64)) &&& 0xFFFFFFFF#64).toNat = n' at hfr
                        generalize hB : ((C.nBV ||| (C.bBV <<< 32#64)) >>> 32#64).toNat = b' at hfr
                        have hn' : n' = C.nBV.toNat := hN ▸ hnb.1
                        have hb' : b' = C.bBV.toNat := hB ▸ hnb.2
                        subst hn' hb'; exact hfr
      · tactic =>
          have hnoM : spcHasNormalM C.cflags = false := by
            cases h : spcHasNormalM C.cflags with
            | false => rfl
            | true =>
              have h0 : (C.cflags &&& 2#64) = 0#64 := by assumption
              exact absurd h0 ((spcHasNormalM_iff C.cflags).mp h)
          refine ⟨C.hdrWs, C.hhdrL, (by decide),
            (by change 0 ≤ f64ValRat 0#64; rw [f64ValRat_zero]; exact Rat.le_refl),
            (fun h => by rw [hnoM] at h; cases h), (fun h => by rw [hnoM] at h; cases h), hm0⟩

/-! ## 3. Stage 4 (`applyS4`): Optional Weights Validation & `2.5×` Cap -/

private theorem apply_s4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hValW : Γ.Has "bwen_sc_validate_weights" bwenScValidateWeightsSpec)
    (hCheckChol : Γ.Has "bwen_sc_check_chol_banded" bwenScCheckCholBandedSpec)
    (hApplyVec : Γ.Has "bwen_sc_apply_vec_banded" bwenScApplyVecBandedSpec)
    (hValTail : Γ.Has "bwen_sc_validate_and_copy_tail" bwenScValidateAndCopyTailSpec)
    (C : ApplyCtx) {bandBytes lPtr : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hlPtrEq : lPtr = C.condPtr + 64#64)
    (hbandB : bandBytes = BitVec.ofNat 64 (8 * ((C.bBV.toNat + 1) * C.nBV.toNat)))
    (hlFin : ∀ k : Fin ((C.bBV.toNat + 1) * C.nBV.toNat),
      f64IsFinite (C.lws.getD k.val 0#64) = true)
    (hCondBase : bytes C.condPtr C.cb =
      (array64 C.condPtr (C.cws.take 8) ⋆ array64 (C.condPtr + 64#64) C.lws ⋆
        (if spcHasWeights C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat)))
            C.wws else emp) ⋆
        (if spcHasNormalM C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
            if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)))
    (hm0 : (array64 C.workPtr C.hdrWs ⋆ bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
      array64 (C.workPtr + 64#64) C.outWs ⋆
      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
        (C.wb.drop (64 + C.pb.length)) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = C.wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆ bytes C.workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness C.pb C.cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyS4 C.probPtr C.plen C.condPtr C.workPtr C.wlen C.nBV C.pBV C.ngBV C.bBV
      C.cflags C.capBit C.tolBit bandBytes lPtr) m0 := by
  have houtL8 : C.outWs.length * 8 = C.pb.length := by rw [C.houtWsL, C.hpwsL, C.hpLenEq]
  have hbn_le : (C.bBV.toNat + 1) * C.nBV.toNat ≤ (spcMaxBw + 1) * bwenMaxDim :=
    Nat.mul_le_mul (Nat.add_le_add_right C.hbM 1) C.hnM
  have hcur0 : (64 : BitVec 64) + bandBytes =
      BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat)) := by
    rw [hbandB]; apply BitVec.eq_of_toNat_eq
    unfold spcMaxBw bwenMaxDim at hbn_le
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h64 : (64 : BitVec 64).toNat = 64 := rfl
    rw [h64, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hcur1 : (64 : BitVec 64) + bandBytes + C.nBV * (8 : BitVec 64) =
      BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat + C.nBV.toNat)) := by
    rw [hcur0]; apply BitVec.eq_of_toNat_eq
    have hnM := C.hnM; unfold spcMaxBw bwenMaxDim at hbn_le hnM
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h8 : (8 : BitVec 64).toNat = 8 := rfl
    rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  unfold applyS4
  sym =>
    fsteps_nogrp
    fjoin (fun (curOff, wPtr, ()) mJ =>
      curOff = BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
        if spcHasWeights C.cflags then C.nBV.toNat else 0)) ∧
      (wPtr != 0#64) = spcHasWeights C.cflags ∧
      (spcHasWeights C.cflags = true →
        ∀ i : Fin C.nBV.toNat, f64IsFinite (C.wws.getD i.val 0#64) = true) ∧
      (spcHasWeights C.cflags = false → spcHasCheckCap C.cflags = false) ∧
      WeightsCapValid (decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags) C.wws)
        (spcHasCheckCap C.cflags) (f64ValRat (scEffCapBits C.capBit)) ∧
      (bytes C.condPtr C.cb =
        (array64 lPtr C.lws ⋆ (if wPtr = 0#64 then emp else array64 wPtr C.wws) ⋆
          (array64 C.condPtr (C.cws.take 8) ⋆
            (if spcHasNormalM C.cflags then
              array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
                if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)))) ∧
      mJ = m0)
    · tactic =>
        rename_i hco hwp hwf hnc hwc hcs hmJ
        rw [hmJ]
        fsplit_wp (apply_s5_wp hSqrtHi hCheckChol hApplyVec hValTail C hlPtrEq hco hlFin hwp hwf hnc
          hwc hcs hm0 hQ)
    · fsteps_nogrp
      · tactic =>
          have hhasW : spcHasWeights C.cflags = true :=
            (spcHasWeights_iff C.cflags).mpr (by assumption)
          have hwLen : C.wws.length = C.nBV.toNat := (C.hwwsEq hhasW).2
          sym =>
            fjoin (fun (effCap, ()) mE => effCap = scEffCapBits C.capBit ∧ mE = m0)
            · tactic =>
                rename_i heff hmE
                rw [heff, hmE]
                by_cases hnullW : C.condPtr + (64#64 + bandBytes) = 0#64
                · refine head_wp_call (vs := (C.condPtr + (64#64 + bandBytes), C.nBV, C.cflags,
                    scEffCapBits C.capBit, ())) rfl
                    (hValW _ m0 _ X ⟨fun _ => ?_, fun h1 _ _ => absurd hnullW h1⟩)
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      exact wp_err_code3 C.hworkNe C.hworkAl C.hwl C.hfit C.hhdrL houtL8
                        C.hwb60 hm0 hQ
                · have hmW : (array64 (C.condPtr + (64#64 + bandBytes)) C.wws ⋆
                      (array64 C.workPtr C.hdrWs ⋆ bytes C.probPtr C.pb ⋆
                       array64 C.condPtr (C.cws.take 8) ⋆ array64 (C.condPtr + 64#64) C.lws ⋆
                       (if spcHasNormalM C.cflags then
                         array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 +
                           (C.bBV.toNat + 1) * C.nBV.toNat +
                           if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws
                       else emp) ⋆
                       array64 (C.workPtr + 64#64) C.outWs ⋆
                       bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
                         (C.wb.drop (64 + C.pb.length)) ⋆ R)) m0 := by
                    rw [hCondBase, ite_eq_left hhasW, ← hcur0] at hm0
                    exact sep_cast hm0 (by fperm)
                  refine head_wp_call (vs := (C.condPtr + (64#64 + bandBytes), C.nBV, C.cflags,
                    scEffCapBits C.capBit, ())) rfl
                    (hValW _ m0 _ X ⟨fun hbad => by
                        rcases hbad with h | h | h
                        · exact absurd h hnullW
                        · dsimp only at h; have := C.hn1; simp [h] at this
                        · dsimp only at h; have := C.hnM; omega,
                      fun _ _ _ => ⟨C.wws, _, hmW, hwLen, fun okW hokW => ?_⟩⟩)
                  cases okW
                  · sym =>
                      fsteps_nogrp
                      tactic =>
                        exact wp_err_code3 C.hworkNe C.hworkAl C.hwl C.hfit C.hhdrL houtL8
                          C.hwb60 hm0 hQ
                  · obtain ⟨hwF, hcapOk⟩ := hokW rfl
                    sym =>
                      fsteps_nogrp
                      tactic =>
                        have hdecW : decodeDiagWeights C.nBV.toNat (spcHasWeights C.cflags)
                            C.wws = fun i => f64ValRat (C.wws.getD i.val 0#64) := by
                          unfold decodeDiagWeights; rw [hhasW]; rfl
                        have hnullW' : C.condPtr + ((64 : BitVec 64) + bandBytes) ≠ 0#64 := hnullW
                        refine ⟨(by rw [hcur1, hhasW]; rfl), (by simp [hnullW, hhasW]),
                          (fun _ => hwF), (fun h => by rw [hhasW] at h; cases h),
                          (by rw [hdecW]; exact hcapOk), ?_, rfl⟩
                        rw [hCondBase, hlPtrEq, ite_eq_left hhasW, ite_eq_right hnullW', hcur0]
                        fperm
            · fsteps_nogrp
              · tactic =>
                  have heq : fcmpLeaf .eq .d C.capBit 0#64 = true := by assumption
                  exact ⟨(by unfold scEffCapBits; rw [ite_eq_left heq]; rfl), rfl⟩
              · tactic =>
                  have hne : fcmpLeaf .eq .d C.capBit 0#64 = false := by assumption
                  exact ⟨(by unfold scEffCapBits; rw [hne]; rfl), rfl⟩
      · tactic =>
          exact wp_err_code3 C.hworkNe C.hworkAl C.hwl C.hfit C.hhdrL houtL8 C.hwb60 hm0 hQ
      · tactic =>
          have hnoW : spcHasWeights C.cflags = false := by
            cases h : spcHasWeights C.cflags with
            | false => rfl
            | true =>
              have h0 : (C.cflags &&& 1#64) = 0#64 := by assumption
              exact absurd h0 ((spcHasWeights_iff C.cflags).mp h)
          have hnoC : spcHasCheckCap C.cflags = false := by
            cases h : spcHasCheckCap C.cflags with
            | false => rfl
            | true =>
              have h0 : (C.cflags &&& 4#64) = 0#64 := by assumption
              exact absurd h0 ((spcHasCheckCap_iff C.cflags).mp h)
          refine ⟨(by rw [hcur0, hnoW]; simp), (by simp [hnoW]),
            (fun h => by rw [hnoW] at h; cases h), (fun _ => hnoC), ?_, ?_, rfl⟩
          · unfold WeightsCapValid decodeDiagWeights
            rw [hnoW, hnoC]
            exact ⟨fun _ => by simp; decide, fun h => by cases h⟩
          · rw [hCondBase, hlPtrEq, hnoW]
            have h0eq : (0 : BitVec 64) = 0#64 := rfl
            simp only [Bool.false_eq_true, ↓reduceIte, h0eq]
            fperm

/-! ## 4. Stage 3 (`applyS3Loop`): Banded Cholesky Factor `L_band` Finiteness Scan -/

private c0_subexpr! applyS3Loop from applyS3 at [to_group 1]

private theorem wp_load_f64_array64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {a : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = base + BitVec.ofNat 64 (8 * i)) (hi : i < xs.length)
    (hm : (array64 base xs ⋆ R) m) (hk : wp Γ Q X (k xs[i]) m) :
    wp Γ Q X (.load f64 a k) m :=
  ⟨xs[i], heq ▸ loadVal_array64 hi hm, hk⟩

private theorem apply_s3_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hValW : Γ.Has "bwen_sc_validate_weights" bwenScValidateWeightsSpec)
    (hCheckChol : Γ.Has "bwen_sc_check_chol_banded" bwenScCheckCholBandedSpec)
    (hApplyVec : Γ.Has "bwen_sc_apply_vec_banded" bwenScApplyVecBandedSpec)
    (hValTail : Γ.Has "bwen_sc_validate_and_copy_tail" bwenScValidateAndCopyTailSpec)
    (C : ApplyCtx) {R : Mem 64 → Prop} {m0 : Mem 64}
    (hCondBase : bytes C.condPtr C.cb =
      (array64 C.condPtr (C.cws.take 8) ⋆ array64 (C.condPtr + 64#64) C.lws ⋆
        (if spcHasWeights C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat)))
            C.wws else emp) ⋆
        (if spcHasNormalM C.cflags then
          array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
            if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp)))
    (hm0 : (array64 C.workPtr C.hdrWs ⋆ bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆
      array64 (C.workPtr + 64#64) C.outWs ⋆
      bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
        (C.wb.drop (64 + C.pb.length)) ⋆ R) m0)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = C.wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes C.probPtr C.pb ⋆ bytes C.condPtr C.cb ⋆ bytes C.workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenSpectralApplyWitness C.pb C.cb wb') → Q (rc, ()) m') :
    wp Γ Q X (applyS3Loop C.probPtr C.plen C.condPtr C.workPtr C.wlen C.nBV C.pBV C.ngBV C.bBV
      C.cflags C.capBit C.tolBit ((C.bBV + 1#64) * C.nBV * 8#64) (C.condPtr + 64#64)
      ((C.bBV + 1#64) * C.nBV)) m0 := by
  have houtL8 : C.outWs.length * 8 = C.pb.length := by rw [C.houtWsL, C.hpwsL, C.hpLenEq]
  have hbn_le : (C.bBV.toNat + 1) * C.nBV.toNat ≤ (spcMaxBw + 1) * bwenMaxDim :=
    Nat.mul_le_mul (Nat.add_le_add_right C.hbM 1) C.hnM
  have hlCntEq : ((C.bBV + 1#64) * C.nBV).toNat = (C.bBV.toNat + 1) * C.nBV.toNat := by
    have hbM := C.hbM; have hnM := C.hnM
    unfold spcMaxBw at hbM hbn_le; unfold bwenMaxDim at hnM hbn_le
    rw [BitVec.toNat_mul, BitVec.toNat_add]
    have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
    have hm1 : (C.bBV.toNat + 1) % 2 ^ 64 = C.bBV.toNat + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, hm1, Nat.mod_eq_of_lt (by omega)]
  have hbandB : (C.bBV + 1#64) * C.nBV * 8#64 =
      BitVec.ofNat 64 (8 * ((C.bBV.toNat + 1) * C.nBV.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    unfold spcMaxBw bwenMaxDim at hbn_le
    rw [BitVec.toNat_mul, hlCntEq]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hmL : (array64 (C.condPtr + 64#64) C.lws ⋆
      (array64 C.workPtr C.hdrWs ⋆ bytes C.probPtr C.pb ⋆
       array64 C.condPtr (C.cws.take 8) ⋆
       (if spcHasWeights C.cflags then
         array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat)))
           C.wws else emp) ⋆
       (if spcHasNormalM C.cflags then
         array64 (C.condPtr + BitVec.ofNat 64 (8 * (8 + (C.bBV.toNat + 1) * C.nBV.toNat +
           if spcHasWeights C.cflags then C.nBV.toNat else 0))) C.mws else emp) ⋆
       array64 (C.workPtr + 64#64) C.outWs ⋆
       bytes (C.workPtr + BitVec.ofNat 64 (64 + C.pb.length))
         (C.wb.drop (64 + C.pb.length)) ⋆ R)) m0 := by
    rw [hCondBase] at hm0; exact sep_cast hm0 (by fperm)
  unfold applyS3Loop
  let lCnt := (C.bBV.toNat + 1) * C.nBV.toNat
  refine wp_loop_inv (ts := [i64])
    (fun (li, ()) mL => mL = m0 ∧ li.toNat ≤ lCnt ∧
      ∀ k : Nat, k < li.toNat → f64IsFinite (C.lws.getD k 0#64) = true)
    (fun (li, ()) _ => lCnt - li.toNat)
    (fun J hJ => by
      sym =>
        fsteps_nogrp
        tactic => exact ⟨rfl, Nat.zero_le _, fun k hk => by simp at hk⟩)
    (fun J (li, ()) mL ⟨hmEq, hliLe, hPrev⟩ ih => ?_)
  subst hmEq
  sym =>
    fstep; fstep
    · tactic =>
        have hliLt : li.toNat < lCnt := by assumption
        have haddr : C.condPtr + 64#64 + li * 8#64 =
            C.condPtr + 64#64 + BitVec.ofNat 64 (8 * li.toNat) := by
          congr 1; apply BitVec.eq_of_toNat_eq
          unfold spcMaxBw bwenMaxDim at hbn_le
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_load_f64_array64 (i := li.toNat) haddr (by rw [C.hlwsL]; exact hliLt)
              hmL ?_
            sym =>
              fsteps_nogrp
              · tactic =>
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  have hli1 : (li + (1 : BitVec 64)).toNat = li.toNat + 1 := by
                    unfold spcMaxBw bwenMaxDim at hbn_le
                    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
                  omega
              · tactic =>
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  have hli1 : (li + (1 : BitVec 64)).toNat = li.toNat + 1 := by
                    unfold spcMaxBw bwenMaxDim at hbn_le
                    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
                  have hfin : f64IsFinite (C.lws.getD li.toNat 0#64) = true := by
                    rw [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by rw [C.hlwsL]; exact hliLt), Option.getD_some]
                    exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                  refine ⟨rfl, by omega, fun k hk => ?_⟩
                  rw [hli1] at hk
                  by_cases hltK : k < li.toNat
                  · exact hPrev k hltK
                  · have : k = li.toNat := by omega
                    subst this; exact hfin
              · tactic =>
                  exact wp_err_code2 C.hworkNe C.hworkAl C.hwl C.hfit C.hhdrL houtL8
                    C.hwb60 hm0 hQ
    · tactic =>
        have hge : (C.bBV.toNat + 1) * C.nBV.toNat ≤ li.toNat := by assumption
        have hliEq : li.toNat = lCnt := by omega
        have hlFin : ∀ k : Fin lCnt, f64IsFinite (C.lws.getD k.val 0#64) = true :=
          fun k => hPrev k.val (by omega)
        fsplit_wp (apply_s4_wp hSqrtHi hValW hCheckChol hApplyVec hValTail C rfl hbandB hlFin
          hCondBase hm0 hQ)

/-! ## 5. Sliced Stage 2 (`applyS2Slice`), Stage 1 (`applyS1Slice`), Entry, & Exported WP -/

private c0_subexpr_slice! applyEntrySlice from bwen_spectral_apply_banded_bytes_body at [] cut
  [kErr at [to_group 1, body 0],
   kNext at [to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private c0_subexpr_slice! applyS1Slice from applyS1 at [] cut
  [kErr at [after_call "bwen_sc_prob_bytes_size", to_group 1, body 0],
   kNext at [after_call "bwen_sc_prob_bytes_size", to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private c0_subexpr_slice! applyS2Slice from applyS2 at [] cut
  [kErr at [after_call "bwen_sc_cond_bytes_size", to_group 1, body 0],
   kNext at [after_call "bwen_sc_cond_bytes_size", to_group 1, entry,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
     to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_group 1]]

private theorem applySplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_spectral_apply_banded_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      applyEntrySlice p0 p1 p2 p3 p4 p5 (applyErrBlock p4 p5)
        (applyS1Slice p0 p1 (applyErr1 p4 p5) (fun n p ng =>
          applyS2Slice p2 p3 n (applyErr2 p4 p5) (fun b cf cap tol bb lp lc =>
            applyS3Loop p0 p1 p2 p4 p5 n p ng b cf cap tol bb lp lc))) :=
  rfl

private theorem apply_s2_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCondSz : Γ.Has "bwen_sc_cond_bytes_size" bwenScCondBytesSizeSpec)
    {condPtr clen nBV : BitVec 64} {cb : List UInt8} {cws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {kErr : Expr Val Cont [i64]}
    {kNext : Val i64 → Val i64 → Val f64 → Val f64 → Val i64 → Val i64 → Val i64 →
      Expr Val Cont [i64]}
    (hcl : clen.toNat = cb.length) (hcb64 : 64 ≤ cb.length) (hcb60 : cb.length < 2 ^ 60)
    (hcwsB : bytes64 cws = cb) (hcwsL : cws.length * 8 = cb.length)
    (hn1 : 1 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hm0 : (bytes condPtr cb ⋆ R) m0)
    (hErr : wp Γ Q X kErr m0)
    (hNext : ∀ (bBV cflags capBit tolBit : BitVec 64),
      bBV.toNat ≤ spcMaxBw → bBV.toNat < nBV.toNat → (cflags &&& ~~~7#64) = 0#64 →
      8 ≤ cws.length → cws.getD 0 0#64 = spc1WireMagic → cws.getD 1 0#64 = spc1WireVersion →
      (cws.getD 2 0#64).toNat = nBV.toNat → (cws.getD 3 0#64).toNat = bBV.toNat →
      cws.getD 4 0#64 = cflags → cws.getD 5 0#64 = capBit → cws.getD 6 0#64 = tolBit →
      spc1CondBytesSize nBV.toNat bBV.toNat cflags = cb.length →
      (cws.getD 7 0#64).toNat = cb.length →
      wp Γ Q X (kNext bBV cflags capBit tolBit ((bBV + 1#64) * nBV * 8#64) (condPtr + 64#64)
        ((bBV + 1#64) * nBV)) m0) :
    wp Γ Q X (applyS2Slice condPtr clen nBV kErr kNext) m0 := by
  have hcLen8 : 8 ≤ cws.length := by omega
  have hcld : ∀ k, k < 8 →
      BitVec.ofInt 64 (Int.ofBytes ((cb.drop (8 * k)).take 8)) = cws.getD k 0#64 :=
    fun k hk => by rw [← hcwsB]; exact bytes64_ofBytes_take8 cws k (by omega)
  unfold applyS2Slice
  sym =>
    fsteps_nogrp
    fcall hCondSz
    fjoin (fun _ mE => mE = m0)
    · tactic =>
        rename_i mE hE; subst hE; exact hErr
    · fsteps_nogrp
      all_goals tactic =>
        first
        | rfl
        | (let bBV := BitVec.ofInt 64 (Int.ofBytes ((cb.drop 24).take 8))
           let cflags := BitVec.ofInt 64 (Int.ofBytes ((cb.drop 32).take 8))
           let capBit := BitVec.ofInt 64 (Int.ofBytes ((cb.drop 40).take 8))
           let tolBit := BitVec.ofInt 64 (Int.ofBytes ((cb.drop 48).take 8))
           have hbEq : bBV = cws.getD 3 0#64 := hcld 3 (by omega)
           have hflEq : cflags = cws.getD 4 0#64 := hcld 4 (by omega)
           have hcapEq : capBit = cws.getD 5 0#64 := hcld 5 (by omega)
           have htolEq : tolBit = cws.getD 6 0#64 := hcld 6 (by omega)
           have hmagC : cws.getD 0 0#64 = spc1WireMagic := by
             have h : BitVec.ofInt 64 (Int.ofBytes (cb.take 8)) = spc1WireMagic := by assumption
             have h0 := hcld 0 (by omega); simp only [Nat.mul_zero, List.drop_zero] at h0
             rw [← h0]; exact h
           have hverC : cws.getD 1 0#64 = spc1WireVersion := by
             have h : BitVec.ofInt 64 (Int.ofBytes ((cb.drop 8).take 8)) = spc1WireVersion :=
               by assumption
             have h1 := hcld 1 (by omega); rw [← h1]; exact h
           have hnC : cws.getD 2 0#64 = nBV := by
             have h : BitVec.ofInt 64 (Int.ofBytes ((cb.drop 16).take 8)) = nBV := by assumption
             have h2 := hcld 2 (by omega); rw [← h2]; exact h
           have hcexNe : BitVec.ofNat 64 (spc1CondBytesSize nBV.toNat bBV.toNat cflags) ≠ 0#64 :=
             by assumption
           have htotC0 : BitVec.ofInt 64 (Int.ofBytes ((cb.drop 56).take 8)) =
               BitVec.ofNat 64 (spc1CondBytesSize nBV.toNat bBV.toNat cflags) := by assumption
           have htotC : cws.getD 7 0#64 =
               BitVec.ofNat 64 (spc1CondBytesSize nBV.toNat bBV.toNat cflags) := by
             have h7 := hcld 7 (by omega); rw [← h7]; exact htotC0
           have hclenEq : clen =
               BitVec.ofNat 64 (spc1CondBytesSize nBV.toNat bBV.toNat cflags) := by assumption
           have hszNe : spc1CondBytesSize nBV.toNat bBV.toNat cflags ≠ 0 :=
             fun h0 => hcexNe (by rw [h0])
           obtain ⟨_, _, hbM, hbn, hflMask⟩ := spc1_valid_dims_of_ne_zero hszNe
           have hszLt : spc1CondBytesSize nBV.toNat bBV.toNat cflags < 2 ^ 60 := by
             rw [spc1CondBytesSize_eq_of_valid hn1 hnM hbM hbn hflMask]
             have hbn_le : (bBV.toNat + 1) * nBV.toNat ≤ (spcMaxBw + 1) * bwenMaxDim :=
               Nat.mul_le_mul (Nat.add_le_add_right hbM 1) hnM
             unfold spc1HdrBytes
             unfold spcMaxBw at hbn_le; unfold bwenMaxDim at hbn_le hnM
             split <;> split <;> omega
           have hcexToNat : (BitVec.ofNat 64 (spc1CondBytesSize nBV.toNat bBV.toNat cflags)).toNat =
               spc1CondBytesSize nBV.toNat bBV.toNat cflags := by
             simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
           have hcSz : spc1CondBytesSize nBV.toNat bBV.toNat cflags = cb.length := by
             rw [← hcl, hclenEq, hcexToNat]
           have hc7 : (cws.getD 7 0#64).toNat = cb.length := by rw [htotC, hcexToNat, hcSz]
           exact hNext bBV cflags capBit tolBit hbM hbn hflMask hcLen8 hmagC hverC
             (congrArg BitVec.toNat hnC) (congrArg BitVec.toNat hbEq.symm)
             hflEq.symm hcapEq.symm htolEq.symm hcSz hc7)

private theorem apply_s1_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hProbSz : Γ.Has "bwen_sc_prob_bytes_size" bwenScProbBytesSizeSpec)
    {probPtr plen : BitVec 64} {pb : List UInt8} {pws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hpb64 : 64 ≤ pb.length) (hpb60 : pb.length < 2 ^ 60)
    (hpwsB : bytes64 pws = pb) (hpwsL8 : pws.length * 8 = pb.length)
    (hm0 : (bytes probPtr pb ⋆ R) m0)
    (hErr : wp Γ Q X kErr m0)
    (hNext : ∀ nBV pBV ngBV : BitVec 64,
      1 ≤ nBV.toNat → nBV.toNat ≤ bwenMaxDim →
      1 ≤ pBV.toNat → pBV.toNat ≤ bwenMaxDim → ngBV.toNat ≤ pBV.toNat →
      pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      pws.getD 0 0#64 = bwenWireMagic → pws.getD 1 0#64 = bwenWireVersion →
      (pws.getD 2 0#64).toNat = nBV.toNat → (pws.getD 3 0#64).toNat = pBV.toNat →
      (pws.getD 4 0#64).toNat = ngBV.toNat → pws.getD 5 0#64 = 0#64 →
      (pws.getD 7 0#64).toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      wp Γ Q X (kNext nBV pBV ngBV) m0) :
    wp Γ Q X (applyS1Slice probPtr plen kErr kNext) m0 := by
  have hld : ∀ k, k < 8 →
      BitVec.ofInt 64 (Int.ofBytes ((pb.drop (8 * k)).take 8)) = pws.getD k 0#64 :=
    fun k hk => by rw [← hpwsB]; exact bytes64_ofBytes_take8 pws k (by omega)
  unfold applyS1Slice
  sym =>
    fsteps_nogrp
    fcall hProbSz
    fjoin (fun _ mE => mE = m0)
    · tactic =>
        rename_i mE hE; subst hE; exact hErr
    · fsteps_nogrp
      all_goals tactic =>
        first
        | rfl
        | (let nBV := BitVec.ofInt 64 (Int.ofBytes ((pb.drop 16).take 8))
           let pBV := BitVec.ofInt 64 (Int.ofBytes ((pb.drop 24).take 8))
           let ngBV := BitVec.ofInt 64 (Int.ofBytes ((pb.drop 32).take 8))
           have hnEq : nBV = pws.getD 2 0#64 := hld 2 (by omega)
           have hpEq : pBV = pws.getD 3 0#64 := hld 3 (by omega)
           have hngEq : ngBV = pws.getD 4 0#64 := hld 4 (by omega)
           have hmagP : pws.getD 0 0#64 = bwenWireMagic := by
             have h : BitVec.ofInt 64 (Int.ofBytes (pb.take 8)) = bwenWireMagic := by assumption
             have h0 := hld 0 (by omega); simp only [Nat.mul_zero, List.drop_zero] at h0
             rw [← h0]; exact h
           have hverP : pws.getD 1 0#64 = bwenWireVersion := by
             have h : BitVec.ofInt 64 (Int.ofBytes ((pb.drop 8).take 8)) = bwenWireVersion :=
               by assumption
             have h1 := hld 1 (by omega); rw [← h1]; exact h
           have hflP : pws.getD 5 0#64 = 0#64 := by
             have h : BitVec.ofInt 64 (Int.ofBytes ((pb.drop 40).take 8)) = 0#64 := by assumption
             have h5 := hld 5 (by omega); rw [← h5]; exact h
           have htotEq := hld 7 (by omega)
           have hpexNe : BitVec.ofNat 64 (bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat) ≠
               0#64 := by assumption
           have htotP00 : BitVec.ofInt 64 (Int.ofBytes ((pb.drop 56).take 8)) =
               BitVec.ofNat 64 (bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat) := by assumption
           have htotP0 : pws.getD 7 0#64 =
               BitVec.ofNat 64 (bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat) := by
             rw [← htotEq]; exact htotP00
           have hplenEq : plen =
               BitVec.ofNat 64 (bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat) := by assumption
           have hszNe : bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat ≠ 0 :=
             fun h0 => hpexNe (by rw [h0])
           obtain ⟨hn1, hnM, hp1, hpM, hng⟩ := bwenProb_valid_dims_of_ne_zero hszNe
           have hszLt := bwenProbBytesSize_lt_2_60 nBV.toNat pBV.toNat ngBV.toNat
           have hpexToNat : (BitVec.ofNat 64
               (bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)).toNat =
               bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat := by
             simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
           have hpLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat := by
             rw [← hpl, hplenEq, hpexToNat]
           have hpwsL : pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat := by
             omega
           have htotP : (pws.getD 7 0#64).toNat =
               bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat := by rw [htotP0, hpexToNat]
           exact hNext nBV pBV ngBV hn1 hnM hp1 hpM hng hpwsL hpLenEq hmagP hverP
             (congrArg BitVec.toNat hnEq.symm) (congrArg BitVec.toNat hpEq.symm)
             (congrArg BitVec.toNat hngEq.symm) hflP htotP)

private theorem apply_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen condPtr clen workPtr wlen : BitVec 64}
    {pb cb wb : List UInt8} {m : Mem 64} {kErr kNext : Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hcl : clen.toNat = cb.length) (hwl : wlen.toNat = wb.length)
    (hErr : wp Γ Q X kErr m)
    (hNext : workPtr ≠ 0#64 → (workPtr &&& 7#64) = 0#64 →
      pb.length % 8 = 0 → cb.length % 8 = 0 →
      64 ≤ pb.length → 64 ≤ cb.length → 64 + pb.length ≤ wb.length →
      wp Γ Q X kNext m) :
    wp Γ Q X (applyEntrySlice probPtr plen condPtr clen workPtr wlen kErr kNext) m := by
  unfold applyEntrySlice
  sym =>
    fjoin (fun _ mE => mE = m)
    · tactic =>
        rename_i mE hE; subst hE; exact hErr
    · fsteps_nogrp
      all_goals tactic =>
        first
        | rfl
        | (have hworkNe : workPtr ≠ 0#64 := by assumption
           have hallAl : (((probPtr ||| condPtr) ||| workPtr) &&& 7#64) = 0#64 := by assumption
           have hworkAl : (workPtr &&& 7#64) = 0#64 := bv64_or_and7_zero_right hallAl
           have hplenMod : pb.length % 8 = 0 := by
             rw [← hpl]; exact mod8_of_and7_eq_zero (by assumption)
           have hclenMod : cb.length % 8 = 0 := by
             rw [← hcl]; exact mod8_of_and7_eq_zero (by assumption)
           have h64 : (64 : BitVec 64).toNat = 64 := rfl
           have hpb64 : 64 ≤ pb.length := by
             have h : ¬ plen.toNat < (64 : BitVec 64).toNat := by assumption
             rw [h64, hpl] at h; omega
           have hcb64 : 64 ≤ cb.length := by
             have h : ¬ clen.toNat < (64 : BitVec 64).toNat := by assumption
             rw [h64, hcl] at h; omega
           have hwb64 : 64 ≤ wb.length := by
             have h : ¬ wlen.toNat < (64 : BitVec 64).toNat := by assumption
             rw [h64, hwl] at h; omega
           have hfit : 64 + pb.length ≤ wb.length := by
             have h : plen.toNat ≤ wlen.toNat - 64 := by assumption
             rw [hpl, hwl] at h; omega
           exact hNext hworkNe hworkAl hplenMod hclenMod hpb64 hcb64 hfit)

/-- **EXPORT 1 (`bwen_spectral_apply_banded_bytes`) WP Soundness (`<= std3`, `0` sorry):**
Certifies that on return code `1#64`, `work[0..64+pb.length)` carries a valid `SPC1` certificate
header and a valid transformed `BWN1` problem satisfying `BwenSpectralApplyWitness pb cb wb'`. -/
public theorem bwen_spectral_apply_banded_bytes_wp {Γ : Env}
    (hSqrtHi : Γ.Has "f64_sqrt_hi" f64SqrtHiSpec)
    (hProbSz : Γ.Has "bwen_sc_prob_bytes_size" bwenScProbBytesSizeSpec)
    (hCondSz : Γ.Has "bwen_sc_cond_bytes_size" bwenScCondBytesSizeSpec)
    (hValW : Γ.Has "bwen_sc_validate_weights" bwenScValidateWeightsSpec)
    (hCheckChol : Γ.Has "bwen_sc_check_chol_banded" bwenScCheckCholBandedSpec)
    (hApplyVec : Γ.Has "bwen_sc_apply_vec_banded" bwenScApplyVecBandedSpec)
    (hValTail : Γ.Has "bwen_sc_validate_and_copy_tail" bwenScValidateAndCopyTailSpec) :
    ∀ xs m Q X, bwenSpectralApplyBandedBytesSpec xs m Q X →
      Func.wp Γ bwen_spectral_apply_banded_bytes_body xs m Q X := by
  intro (probPtr, plen, condPtr, clen, workPtr, wlen, ()) m Q X hspec
  obtain ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb60, hcb60, hwb60, hQ⟩ := hspec
  unfold Func.wp
  rw [applySplit_eq]
  refine apply_entry_slice_wp hpl hcl hwl (wp_err_entry hwl hwb60 hm hQ) ?_
  intro hworkNe hworkAl hplenMod hclenMod hpb64 hcb64 hfit
  obtain ⟨pws, hpwsB, hpwsL8, _⟩ := bytes_mod8_to_array64 (p := probPtr) hplenMod hpb60
  obtain ⟨cws, hcwsB, hcwsL8, _⟩ := bytes_mod8_to_array64 (p := condPtr) hclenMod hcb60
  obtain ⟨hdrWs, outWs, hhdrL, houtL8, _, _, hWorkSp⟩ :=
    work_split_hdr_body hfit hplenMod hwb60 (workPtr := workPtr)
  have hm0 : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes condPtr cb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
        (wb.drop (64 + pb.length)) ⋆ R) m := by
    rw [hWorkSp] at hm; exact sep_cast hm (by fperm)
  have hmP : (bytes probPtr pb ⋆ (bytes condPtr cb ⋆ bytes workPtr wb ⋆ R)) m :=
    sep_cast hm (by fperm)
  have hmC : (bytes condPtr cb ⋆ (bytes probPtr pb ⋆ bytes workPtr wb ⋆ R)) m :=
    sep_cast hm (by fperm)
  refine apply_s1_slice_wp hProbSz hpl hpb64 hpb60 hpwsB hpwsL8 hmP
    (wp_err_code1 hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro nBV pBV ngBV hn1 hnM hp1 hpM hng hpwsL hpLenEq hmagP hverP hnP hpP hngP hflP htotP
  refine apply_s2_slice_wp hCondSz hcl hcb64 hcb60 hcwsB hcwsL8 hn1 hnM hmC
    (wp_err_code2 hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro bBV cflags capBit tolBit hbM hbn hflMask hcLen8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hcSz hc7
  have hcwsMem : bytes condPtr cb = array64 condPtr cws := by
    rw [array64_eq_bytes condPtr cws (by omega), hcwsB]
  obtain ⟨_, hlL, hwL, hmL, hCondArr⟩ :=
    cond_split_sections (condPtr := condPtr) (cws := cws)
      hn1 hnM hbM hbn hflMask (by rw [hcwsL8, ← hcSz])
  let lws := (cws.drop 8).take ((bBV.toNat + 1) * nBV.toNat)
  let wws := (cws.drop (8 + (bBV.toNat + 1) * nBV.toNat)).take nBV.toNat
  let offM := 8 + (bBV.toNat + 1) * nBV.toNat + if spcHasWeights cflags then nBV.toNat else 0
  let mws := (cws.drop offM).take ((bBV.toNat + 1) * nBV.toNat)
  let C : ApplyCtx :=
    { probPtr, plen, condPtr, workPtr, wlen, nBV, pBV, ngBV, bBV, cflags, capBit, tolBit,
      pb, cb, wb, pws, cws, hdrWs, outWs, lws, wws, mws,
      hworkNe, hworkAl, hpl, hwl, hfit, hwb60, hpwsB, hcwsB, hpwsL, hpLenEq,
      houtWsL := by omega, hhdrL, hn1, hnM, hp1, hpM, hng, hbM, hbn, hflMask,
      hmagP, hverP, hnP, hpP, hngP, hflP, htotP, hcLen8,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcSz, hc7,
      hlwsEq := rfl, hlwsL := hlL,
      hwwsEq := fun hw => ⟨rfl, hwL hw⟩,
      hmwsEq := fun hm => ⟨rfl, hmL hm⟩ }
  exact apply_s3_wp hSqrtHi hValW hCheckChol hApplyVec hValTail C
    (by rw [hcwsMem]; exact hCondArr) hm0 hQ

#assert_std3 bwen_spectral_apply_banded_bytes_wp

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.ApplyEntry