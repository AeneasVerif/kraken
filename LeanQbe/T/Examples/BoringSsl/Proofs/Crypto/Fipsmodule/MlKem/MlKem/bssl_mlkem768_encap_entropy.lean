/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Kissat-Style Proof: `bssl_mlkem768_encap_entropy`

Proves `bssl_mlkem768_encap_entropy_wp` (`<= std3`, `0` `public section`, `framecalc.check true`)
matching `bsslMlkem768EncapEntropySpec` (FIPS 203 Alg. 17 `ML-KEM.Encaps_internal` with both
`64`-byte stack temporaries scrubbed).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Keccak.Keccak
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem ptr0_u8 (p : BitVec 64) : p + BitVec.signExtend 64 (0 : BitVec 32) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem ptr32_u8 (p : BitVec 64) :
    p + BitVec.signExtend 64 (32 : BitVec 32) = p + 32#64 := by
  have h : BitVec.signExtend 64 (32 : BitVec 32) = 32#64 := by decide
  rw [h]

private theorem sha3_512_len (msg : List UInt8) : (sha3_512 msg).length = 64 := by
  unfold sha3_512 keccakSponge; rw [List.length_take]
  have h1 : (64 + 72 - 1) / 72 = 1 := rfl
  rw [h1]
  simp [keccakSqueezeAux, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, storeU64LE]

private theorem sha3_256_len (msg : List UInt8) : (sha3_256 msg).length = 32 := by
  unfold sha3_256 keccakSponge; rw [List.length_take]
  have h1 : (32 + 136 - 1) / 136 = 1 := rfl
  rw [h1]
  have hfl8 : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 8) →
      l.flatten.length = 8 * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
  rw [keccakSqueezeAux, keccakSqueezeAux, List.append_nil,
    hfl8 _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
    List.length_map, List.length_range]
  rfl

/-- WP soundness proof for `bssl_mlkem768_encap_entropy` against `bsslMlkem768EncapEntropySpec`. -/
public theorem bssl_mlkem768_encap_entropy_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hHash : Γ.Has "bssl_keccak_oneshot" (bsslKeccakOneshotSpec ro))
    (hEnc : Γ.Has "mlkem_encrypt_cpa" (mlkemEncryptCpaSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslMlkem768EncapEntropySpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_mlkem768_encap_entropy_body xs m Q X := by
  rintro ⟨outCtPtr, outSsPtr, pubPtr, entPtr, ⟨⟩⟩ m Q X hpre
  unfold bsslMlkem768EncapEntropySpec at hpre
  unfold Func.wpRoInd bssl_mlkem768_encap_entropy_body
  dsimp only at hpre ⊢
  by_cases hnull : outCtPtr = 0#64 ∨ outSsPtr = 0#64 ∨ pubPtr = 0#64 ∨ entPtr = 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnull)] at hpre
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases h1 : outCtPtr = 0#64
    · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
        (fun hf => by dsimp only [Arg.val] at hf; rw [h1] at hf; cases hf)
    · refine mlkem_wp_jnz (fun ht => False.elim (h1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases h2 : outSsPtr = 0#64
      · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h2] at hf; cases hf)
      · refine mlkem_wp_jnz (fun ht => False.elim (h2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases h3 : pubPtr = 0#64
        · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
            (fun hf => by dsimp only [Arg.val] at hf; rw [h3] at hf; cases hf)
        · refine mlkem_wp_jnz (fun ht => False.elim (h3 (by
            dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
            (fun _ => ?_)
          refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
            exact hp) ?_
          have h4 : entPtr = 0#64 := by
            rcases hnull with h | h | h | h <;> first | exact h | contradiction
          refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
            (fun hf => by dsimp only [Arg.val] at hf; rw [h4] at hf; cases hf)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnull)] at hpre
    have hne1 : outCtPtr ≠ 0#64 := fun h => hnull (Or.inl h)
    have hne2 : outSsPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inl h))
    have hne3 : pubPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inr (Or.inl h)))
    have hne4 : entPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inr (Or.inr h)))
    rcases hpre with ⟨ek, ent32, ct, ss, t, rho, pkHash, mat, R,
      hPubMatch, hentL, hencRef, hro, hd0, hm0, hQ⟩
    -- Unpack mlkem768EncapsInternal
    unfold mlkem768EncapsInternal at hencRef
    simp only [hPubMatch.1, hentL, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte] at hencRef
    let kr := sha3_512 (ent32 ++ sha3_256 ek)
    have hkrL : kr.length = 64 := sha3_512_len _
    have hkL : (kr.take 32).length = 32 := by rw [List.length_take, hkrL]; rfl
    have hrL : (kr.drop 32).length = 32 := by rw [List.length_drop, hkrL]
    cases hkpke : kpkeEncrypt ek ent32 (kr.drop 32) with
    | none =>
      change (match kpkeEncrypt ek ent32 (kr.drop 32) with | none => none | some _ => _) =
        _ at hencRef
      rw [hkpke] at hencRef; cases hencRef
    | some ct' =>
      change (match kpkeEncrypt ek ent32 (kr.drop 32) with
        | none => none
        | some ct' => some (ct', kr.take 32)) = _ at hencRef
      rw [hkpke] at hencRef; simp only [Option.some.injEq, Prod.mk.injEq] at hencRef
      rcases hencRef with ⟨rfl, rfl⟩
      have hpkhEq : pkHash = sha3_256 ek := hPubMatch.2.2.2.1
      have hpkhL : pkHash.length = 32 := by rw [hpkhEq]; exact sha3_256_len ek
      -- Pass 4 null checks
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      refine mlkem_wp_jnz (fun ht => False.elim (hne1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      refine mlkem_wp_jnz (fun ht => False.elim (hne2 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      refine mlkem_wp_jnz (fun ht => False.elim (hne3 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      refine mlkem_wp_jnz (fun ht => False.elim (hne4 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      -- Stackalloc 1: u8 input[64] (8*8 zero-init)
      refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun inPtr bsIn _
        hbsInL hbsInDisj m_in hm_in doneIn hDoneIn => ?_
      obtain ⟨hm_in0, hd_in0⟩ := stackalloc_region_disj hbsInL hd0 hbsInDisj hm_in
      obtain ⟨st8a, hm_i8'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_array64_len 8 (by decide) h) hm_in0)
      obtain ⟨hst8aL, hm_i8⟩ := sep_pure_l.mp hm_i8'
      refine wpRoInd_zero_slot64_0 8 (by decide) hst8aL hm_i8 hd_in0 fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 1 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 2 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 3 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 4 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 5 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 6 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 7 (by decide) hL hm hd fun _ m_in1 hL hm_in1 hd_in1 => ?_
      have hm_in1_r : (region inPtr 64 ⋆ Eq m) m_in1 :=
        sep_mono (fun _ h => by
          have hr := array64_to_region (by rw [hL]; decide) h; rwa [hL] at hr) hm_in1
      -- Stackalloc 2: u8 kr[64] (8*8 zero-init)
      refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun krPtr bsKr _
        hbsKrL hbsKrDisj m_kr hm_kr doneKr hDoneKr => ?_
      obtain ⟨hm_kr0, hd_kr0⟩ := stackalloc_region_disj hbsKrL hd_in1 hbsKrDisj hm_kr
      obtain ⟨st8b, hm_k8'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
        region_to_array64_len 8 (by decide) h) hm_kr0)
      obtain ⟨hst8bL, hm_k8⟩ := sep_pure_l.mp hm_k8'
      refine wpRoInd_zero_slot64_0 8 (by decide) hst8bL hm_k8 hd_kr0 fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 1 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 2 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 3 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 4 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 5 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 6 (by decide) hL hm hd fun _ _ hL hm hd => ?_
      refine wpRoInd_zero_slot64 8 7 (by decide) hL hm hd fun _ m0 hL hm0_k hd0_k => ?_
      have hspIn64 : region inPtr 64 = (region inPtr 32 ⋆ region (inPtr + 32#64) 32) := by
        change region inPtr (32 + 32) = _; rw [region_split (by decide)]
      have hm0_all : (region inPtr 32 ⋆ region (inPtr + 32#64) 32 ⋆ region krPtr 64 ⋆
          region outCtPtr mlkem768CtBytes ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq (ent32.At entPtr) ⋆ R) m0 := by
        have hk : (region krPtr 64 ⋆ Eq m_in1) m0 :=
          sep_mono (fun _ h => by
            have hr := array64_to_region (by rw [hL]; decide) h; rwa [hL] at hr) hm0_k
        rw [sep_iff] at hk; obtain ⟨mkr, min1, rfl, hdj1, hrkr, rfl⟩ := hk
        rw [sep_iff] at hm_in1_r; obtain ⟨min0, mm, rfl, hdj2, hrin, rfl⟩ := hm_in1_r
        rw [hspIn64] at hrin
        have h1 := sep_iff.mpr ⟨min0, m, rfl, hdj2, hrin, hm0⟩
        have h2 := sep_iff.mpr ⟨mkr, min0.union m, rfl, hdj1, hrkr, h1⟩
        fperm h2
      -- Step 1: bssl_memcpy_u8(&input[0], ent32, 32)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestC1 : Mem 64 → Prop :=
        region (inPtr + 32#64) 32 ⋆ region krPtr 64 ⋆ region outCtPtr mlkem768CtBytes ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆
        Eq (ent32.At entPtr) ⋆ R
      have hm0_c1 : (region inPtr 32 ⋆ RestC1) m0 := by dsimp only [RestC1]; fperm hm0_all
      refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨ent32,
        fun mf => RestC1 mf ∧ mf.inter ro.mem = ∅,
        by simpa using hentL,
        by dsimp only [vals, Arg.val]; rw [ptr0_u8]
           exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm0_c1 hd0_k),
        Or.inl fun mr hmr => ⟨region (inPtr + 32#64) 32 ⋆ region krPtr 64 ⋆
          region outCtPtr mlkem768CtBytes ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          MlKemPubMem pubPtr t rho pkHash mat ⋆ R, by dsimp only [RestC1] at hmr; fperm hmr.1⟩,
        fun m1 hm1 => ?_⟩))
      dsimp only [vals, Arg.val] at hm1; rw [ptr0_u8] at hm1
      obtain ⟨hm1_p, hd1⟩ := mlkem_region_update_inter hm0_c1 hd0_k
        (fun _ (h : Eq (ent32.At inPtr) _) => ⟨_, hentL, h.symm⟩) hm1
      -- Step 2: bssl_memcpy_u8(&input[32], &pub->public_key_hash[0], 32)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      have hpkhOff : pubPtr + (1568 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
          pubPtr + 1568#64 := by
        have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
        rw [h0, BitVec.add_zero]; rfl
      let RestC2 : Mem 64 → Prop :=
        Eq (ent32.At inPtr) ⋆ region krPtr 64 ⋆ region outCtPtr mlkem768CtBytes ⋆
        region outSsPtr mlkemSharedSecretBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆
        Eq (ent32.At entPtr) ⋆ R
      have hm1_c2 : (region (inPtr + 32#64) 32 ⋆ RestC2) m1 := by
        dsimp only [RestC1, RestC2] at hm1_p ⊢; fperm hm1_p
      refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨pkHash,
        fun mf => RestC2 mf ∧ mf.inter ro.mem = ∅,
        by simpa using hpkhL,
        by dsimp only [vals, Arg.val]; rw [show (32 : BitVec 64) = 32#64 from rfl]
           exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hm1_c2 hd1),
        Or.inl fun mr hmr => ⟨Eq (ent32.At inPtr) ⋆ region krPtr 64 ⋆
          region outCtPtr mlkem768CtBytes ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          VecMem pubPtr t ⋆ Eq (rho.At (pubPtr + 1536#64)) ⋆ MatMem (pubPtr + 1600#64) mat ⋆
          Eq (ent32.At entPtr) ⋆ R,
          by dsimp only [RestC2, MlKemPubMem] at hmr; rw [hpkhOff]; fperm hmr.1⟩,
        fun m2 hm2 => ?_⟩))
      dsimp only [vals, Arg.val] at hm2; rw [show (32 : BitVec 64) = 32#64 from rfl] at hm2
      obtain ⟨hm2_p, hd2⟩ := mlkem_region_update_inter hm1_c2 hd1
        (fun _ (h : Eq (pkHash.At (inPtr + 32#64)) _) => ⟨_, hpkhL, h.symm⟩) hm2
      -- Combine inBs = ent32 ++ pkHash at inPtr
      let inBs := ent32 ++ pkHash
      have hinL : inBs.length = 64 := by simp [inBs, hentL, hpkhL]
      have hinAt := Mem.At_append_sep ent32 pkHash inPtr (by rw [hentL, hpkhL]; decide)
      rw [hentL] at hinAt
      have hm2_in : (region krPtr 64 ⋆ (Eq (inBs.At inPtr) ⋆
          region outCtPtr mlkem768CtBytes ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
          MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq (ent32.At entPtr) ⋆ R)) m2 := by
        have h1 : ((Eq (ent32.At inPtr) ⋆ Eq (pkHash.At (inPtr + 32#64))) ⋆ region krPtr 64 ⋆
            region outCtPtr mlkem768CtBytes ⋆ region outSsPtr mlkemSharedSecretBytes ⋆
            MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq (ent32.At entPtr) ⋆ R) m2 := by
          dsimp only [RestC2] at hm2_p; fperm hm2_p
        rw [← hinAt] at h1; fperm h1
      -- Step 3: bssl_keccak_oneshot(&kr[0], 64, &input[0], 64, BSSL_KECCAK_SHA3_512 = 2)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_call_m hHash ?_
      dsimp only [bsslKeccakOneshotSpec, vals, Arg.val]
      have hcfg2 : ¬ (¬ keccakConfigValid (2 : BitVec 32).toNat = true ∨
          (keccakReqOutLen (2 : BitVec 32).toNat ≠ 0 ∧
            (64 : BitVec 64).toNat ≠ keccakReqOutLen (2 : BitVec 32).toNat)) := by decide
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcfg2)]
      refine ⟨inBs, Eq (inBs.At inPtr) ⋆ region outCtPtr mlkem768CtBytes ⋆
          region outSsPtr mlkemSharedSecretBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆
          Eq (ent32.At entPtr) ⋆ R,
        hro.2, hd2, by simpa using hinL, by rw [ptr0_u8]; exact hm2_in,
        Or.inr (Or.inl fun mr hmr => ⟨region outCtPtr mlkem768CtBytes ⋆
          region outSsPtr mlkemSharedSecretBytes ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆
          Eq (ent32.At entPtr) ⋆ R, by rw [ptr0_u8]; fperm hmr⟩),
        fun m3 hm3 hd3 => ?_⟩
      rw [ptr0_u8] at hm3
      have hkrEq : keccakSponge (keccakRateBytes (2 : BitVec 32).toNat)
          (keccakDomainSep (2 : BitVec 32).toNat) (64 : BitVec 64).toNat inBs = kr := by
        dsimp only [kr, inBs, sha3_512]; rw [hpkhEq]; rfl
      rw [hkrEq] at hm3
      -- Split kr into k (32) || r (32)
      have hkrSp : kr = kr.take 32 ++ kr.drop 32 := (List.take_append_drop 32 kr).symm
      have hkrAt := Mem.At_append_sep (kr.take 32) (kr.drop 32) krPtr (by rw [hkL, hrL]; decide)
      rw [hkL, ← hkrSp] at hkrAt
      rw [hkrAt] at hm3
      -- Step 4: mlkem_encrypt_cpa(out_ct, pub, ent32, &kr[32])
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let EncFrame : Mem 64 → Prop :=
        Eq ((kr.take 32).At krPtr) ⋆ Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆
        Eq (inBs.At inPtr) ⋆ region outSsPtr mlkemSharedSecretBytes ⋆ Eq (ent32.At entPtr) ⋆ R
      refine wpRoInd_call_m hEnc ⟨ek, ent32, kr.drop 32, ct', t, rho, pkHash, mat, EncFrame,
        hPubMatch, hentL, hrL, hkpke, hro, hd3,
        by dsimp only [EncFrame]; fperm hm3,
        fun mr hmr => ⟨Eq ((kr.take 32).At krPtr) ⋆ Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆
          Eq (inBs.At inPtr) ⋆ region outSsPtr mlkemSharedSecretBytes ⋆ R,
          by dsimp only [EncFrame] at hmr; fperm hmr⟩,
        fun mr hmr => ⟨Eq ((kr.take 32).At krPtr) ⋆ Eq (inBs.At inPtr) ⋆
          region outSsPtr mlkemSharedSecretBytes ⋆ Eq (ent32.At entPtr) ⋆ R,
          by dsimp only [Arg.val, EncFrame] at hmr ⊢; rw [ptr32_u8]; fperm hmr⟩,
        fun m4 hm4 hd4 => ?_⟩
      -- Step 5: bssl_memcpy_u8(out_ss, &kr[0], 32)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestC3 : Mem 64 → Prop :=
        Eq (ct'.At outCtPtr) ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆
        Eq ((kr.take 32).At krPtr) ⋆ Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆
        Eq (inBs.At inPtr) ⋆ Eq (ent32.At entPtr) ⋆ R
      have hm4_c3 : (region outSsPtr 32 ⋆ RestC3) m4 := by
        dsimp only [EncFrame, RestC3, mlkemSharedSecretBytes] at hm4 ⊢; fperm hm4
      refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨kr.take 32,
        fun mf => RestC3 mf ∧ mf.inter ro.mem = ∅,
        by simpa using hkL,
        sep_mono (fun _ h => h.1) (sep_inter_empty_split hm4_c3 hd4),
        Or.inl fun mr hmr => ⟨Eq (ct'.At outCtPtr) ⋆ MlKemPubMem pubPtr t rho pkHash mat ⋆
          Eq ((kr.drop 32).At (krPtr + 32#64)) ⋆ Eq (inBs.At inPtr) ⋆ Eq (ent32.At entPtr) ⋆ R,
          by dsimp only [RestC3] at hmr; rw [ptr0_u8]; fperm hmr.1⟩,
        fun m5 hm5 => ?_⟩))
      obtain ⟨hm5_p, hd5⟩ := mlkem_region_update_inter hm4_c3 hd4
        (fun _ (h : Eq ((kr.take 32).At outSsPtr) _) => ⟨_, hkL, h.symm⟩) hm5
      -- Step 6: 2× bssl_memzero_u8(&input[0], 64), (&kr[0], 64) + stack reclaim
      let FinalOut : Mem 64 → Prop :=
        Eq (ct'.At outCtPtr) ⋆ Eq ((kr.take 32).At outSsPtr) ⋆
        MlKemPubMem pubPtr t rho pkHash mat ⋆ Eq (ent32.At entPtr) ⋆ R
      have hm5_regs : (region inPtr 64 ⋆ region krPtr 64 ⋆ FinalOut) m5 := by
        have h1 : (Eq (inBs.At inPtr) ⋆ (Eq ((kr.take 32).At krPtr) ⋆
            Eq ((kr.drop 32).At (krPtr + 32#64))) ⋆ FinalOut) m5 := by
          dsimp only [RestC3, FinalOut] at hm5_p ⊢; fperm hm5_p
        rw [← hkrAt] at h1
        have ha := sep_mono (fun _ (h : Eq (inBs.At inPtr) _) =>
          show region inPtr 64 _ from ⟨inBs, hinL, h.symm⟩) (by fperm h1)
        have hb := sep_mono (fun _ (h : Eq (kr.At krPtr) _) =>
          show region krPtr 64 _ from ⟨kr, hkrL, h.symm⟩) (by fperm ha)
        fperm hb
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      have hz1 : (region inPtr 64 ⋆ (region krPtr 64 ⋆ FinalOut)) m5 := by fperm hm5_regs
      refine wpRoInd_call_m hZero ⟨fun mf => (region krPtr 64 ⋆ FinalOut) mf ∧ mf.inter ro.mem = ∅,
        by dsimp only [Arg.val]; rw [ptr0_u8]
           exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hz1 hd5),
        fun m6 hm6 => ?_⟩
      dsimp only [Arg.val] at hm6; rw [ptr0_u8] at hm6
      obtain ⟨hm6_p, hd6⟩ := region_to_At_preserve_inter hz1 hd5
        (by rw [List.length_replicate]; rfl :
          (List.replicate (64 : BitVec 64).toNat (0 : UInt8)).length = 64) hm6
      have hm6_r : (region inPtr 64 ⋆ region krPtr 64 ⋆ FinalOut) m6 := by
        have h := sep_mono (fun _
            (h : Eq ((List.replicate (64 : BitVec 64).toNat (0 : UInt8)).At inPtr) _) =>
          show region inPtr 64 _ from ⟨List.replicate 64 0, List.length_replicate, h.symm⟩) hm6_p
        fperm h
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      have hz2 : (region krPtr 64 ⋆ (region inPtr 64 ⋆ FinalOut)) m6 := by fperm hm6_r
      refine wpRoInd_call_m hZero ⟨fun mf => (region inPtr 64 ⋆ FinalOut) mf ∧ mf.inter ro.mem = ∅,
        by dsimp only [Arg.val]; rw [ptr0_u8]
           exact sep_mono (fun _ h => h.1) (sep_inter_empty_split hz2 hd6),
        fun m7 hm7 => ?_⟩
      dsimp only [Arg.val] at hm7; rw [ptr0_u8] at hm7
      obtain ⟨hm7_p, hd7⟩ := region_to_At_preserve_inter hz2 hd6
        (by rw [List.length_replicate]; rfl :
          (List.replicate (64 : BitVec 64).toNat (0 : UInt8)).length = 64) hm7
      have hm7_r : (FinalOut ⋆ region inPtr 64 ⋆ region krPtr 64) m7 := by
        have h := sep_mono (fun _
            (h : Eq ((List.replicate (64 : BitVec 64).toNat (0 : UInt8)).At krPtr) _) =>
          show region krPtr 64 _ from ⟨List.replicate 64 0, List.length_replicate, h.symm⟩) hm7_p
        fperm h
      dsimp only [wpRoInd, vals, Arg.val]
      have hsKr := sep_inter_empty_split (P := FinalOut ⋆ region inPtr 64) (Q := region krPtr 64)
        (by fperm hm7_r) hd7
      rw [sep_iff] at hsKr
      obtain ⟨m_noKr, m_k', rfl, hdjK, ⟨hm_noKr, hd_noKr⟩, ⟨hregK, _⟩⟩ := hsKr
      refine hDoneKr (1#32, ()) (m_noKr.union m_k') ⟨m_noKr,
        sep_iff.mpr ⟨m_noKr, m_k', rfl, hdjK, rfl, hregK⟩, ?_⟩
      have hsIn := sep_inter_empty_split (P := FinalOut) (Q := region inPtr 64)
        (by fperm hm_noKr) hd_noKr
      rw [sep_iff] at hsIn
      obtain ⟨m_out, m_i', rfl, hdjI, ⟨hm_out, hd_out⟩, ⟨hregI, _⟩⟩ := hsIn
      refine hDoneIn (1#32, ()) (m_out.union m_i') ⟨m_out,
        sep_iff.mpr ⟨m_out, m_i', rfl, hdjI, rfl, hregI⟩, ?_⟩
      exact hQ m_out hm_out hd_out

#assert_std3 bssl_mlkem768_encap_entropy_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
