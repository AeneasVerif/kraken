/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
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
# FrameCalc V2.9 Functional Proof for `bssl_x25519_mlkem768_decap`

Proves exact RFC 10024 client hybrid decapsulation (`kemSs (32 B) || xSs (32 B)`), including
low-order X25519 rejection with full 64-byte output zeroization, against
`Ref.MlKem768.x25519MlKem768Decaps` (`bsslX25519Mlkem768DecapSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.FiatCrypto
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem region_update_preserve_inter {ro : RoState} {p : BitVec 64} {n : Nat}
    {P Rest : Mem 64 → Prop} {m m' : Mem 64}
    (h0 : (region p n ⋆ Rest) m) (hd0 : m.inter ro.mem = ∅)
    (hsub : ∀ mx, P mx → region p n mx)
    (hm' : (P ⋆ (fun mf => Rest mf ∧ mf.inter ro.mem = ∅)) m') :
    (P ⋆ Rest) m' ∧ m'.inter ro.mem = ∅ := by
  have hsp0 := sep_inter_empty_split h0 hd0
  rw [sep_iff] at hsp0 hm'
  obtain ⟨m0a, m0b, _, _, ⟨⟨bs0, hbs0L, rfl⟩, hd0a⟩, _⟩ := hsp0
  obtain ⟨m1a, m1b, rfl, hdj1, hP1, ⟨hR1, hd1b⟩⟩ := hm'
  obtain ⟨bs1, hbs1L, hm1aEq⟩ := hsub m1a hP1
  subst hm1aEq
  have hd1a : (bs1.At p).inter ro.mem = ∅ := At_inter_empty_of_len hd0a (by omega)
  refine ⟨sep_iff.mpr ⟨bs1.At p, m1b, rfl, hdj1, hP1, hR1⟩, ?_⟩
  exact (sep_inter_empty_join (P := P) (Q := Rest)
    (sep_iff.mpr ⟨bs1.At p, m1b, rfl, hdj1, ⟨hP1, hd1a⟩, ⟨hR1, hd1b⟩⟩)).2

private theorem mlkem768DecapsInternal_isSome {dk ct : List UInt8}
    (hdk : dk.length = mlkem768DkBytes) (hct : ct.length = mlkem768CtBytes) :
    ∃ kemSs, kemSs.length = 32 ∧ mlkem768DecapsInternal dk ct = some kemSs := by
  unfold mlkem768DecapsInternal
  simp only [hdk, hct, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hkpke : ∃ m', kpkeDecrypt (dk.take mlkem768DkPkeBytes) ct = some m' := by
    unfold kpkeDecrypt
    have htk : (dk.take mlkem768DkPkeBytes).length = mlkem768DkPkeBytes := by
      rw [List.length_take, hdk]; rfl
    simp only [htk, hct, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  rcases hkpke with ⟨m', hm'⟩
  rw [hm']; dsimp only
  have hlen32 : ∀ (rate : Nat) (dom : UInt8) (n : Nat) (msg : List UInt8),
      rate % 8 = 0 → 0 < rate → (keccakSponge rate dom n msg).length = n := by
    intro rate dom n msg hmod hr
    unfold keccakSponge; rw [List.length_take]
    have hfl8 : ∀ (l : List (List UInt8)), (∀ xs ∈ l, xs.length = 8) →
        l.flatten.length = 8 * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
          ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
    have hsq : ∀ (k : Nat) (st : KeccakState), (keccakSqueezeAux rate k st).length = k * rate := by
      intro k; induction k with
      | zero => intro _; simp [keccakSqueezeAux]
      | succ k ih =>
        intro st
        rw [keccakSqueezeAux, List.length_append, ih,
          hfl8 _ (fun xs hxs => by
            simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
          List.length_map, List.length_range,
          show 8 * (rate / 8) = rate by omega, Nat.succ_mul, Nat.add_comm]
    rw [hsq]
    have hge : n ≤ (n + rate - 1) / rate * rate := by
      have h1 := Nat.div_add_mod (n + rate - 1) rate
      have h2 := Nat.mod_lt (n + rate - 1) hr
      rw [Nat.mul_comm] at h1; omega
    exact Nat.min_eq_left hge
  cases hre : kpkeEncrypt ((dk.drop mlkem768DkPkeBytes).take mlkem768EkBytes) m'
      ((sha3_512 (m' ++ (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32)).drop 32) with
  | none =>
    refine ⟨kdfJ (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes + 32) ++ ct), ?_, rfl⟩
    unfold kdfJ shake256; exact hlen32 136 0x1f 32 _ (by decide) (by decide)
  | some ct' =>
    by_cases heq : (ct == ct') = true
    · refine ⟨(sha3_512 (m' ++ (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes)).take 32)).take 32,
        ?_, by simp [heq]⟩
      rw [List.length_take]; unfold sha3_512
      rw [hlen32 72 0x06 64 _ (by decide) (by decide)]; rfl
    · refine ⟨kdfJ (dk.drop (mlkem768DkPkeBytes + mlkem768EkBytes + 32) ++ ct), ?_, by simp [heq]⟩
      unfold kdfJ shake256; exact hlen32 136 0x1f 32 _ (by decide) (by decide)

private theorem all_zero_iff_littleEndian_zero (bs : List UInt8) (_hl : bs.length = 32) :
    bs.all (· == 0) = true ↔ Native.littleEndian bs = 0 := by
  have hgo : ∀ (l : List UInt8), l.all (· == 0) = true ↔ Native.littleEndian l = 0 := by
    intro l; induction l with
    | nil => simp [Native.littleEndian]
    | cons b rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, Native.littleEndian, ih]
      constructor
      · rintro ⟨rfl, h⟩; rw [h]; rfl
      · intro h
        have hlt := b.toBitVec.isLt
        have h1 : b.toNat = 0 ∧ Native.littleEndian rest = 0 := by omega
        exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h1.1)), h1.2⟩
  exact hgo bs

/-- WP soundness proof for `bssl_x25519_mlkem768_decap` against
`bsslX25519Mlkem768DecapSpec`. -/
public theorem bssl_x25519_mlkem768_decap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDecap : Γ.Has "bssl_mlkem768_decap" (bsslMlkem768DecapSpec ro))
    (hX25519 : Γ.Has "X25519" X25519.x25519EcdhSpec_wp)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslX25519Mlkem768DecapSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x25519_mlkem768_decap_body xs m Q X := by
  rintro ⟨outSharedPtr, sharePtr, shareLen, privPtr, ⟨⟩⟩ m Q X hpre
  unfold bsslX25519Mlkem768DecapSpec at hpre
  unfold Func.wpRoInd bssl_x25519_mlkem768_decap_body
  dsimp only at hpre ⊢
  by_cases hbad : outSharedPtr = 0#64 ∨ sharePtr = 0#64 ∨ privPtr = 0#64 ∨
      shareLen ≠ BitVec.ofNat 64 x25519MlKem768ServerShareBytes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at hpre
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases h1 : outSharedPtr = 0#64
    · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
        (fun hf => by dsimp only [Arg.val] at hf; rw [h1] at hf; cases hf)
    · refine mlkem_wp_jnz (fun ht => False.elim (h1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases h2 : sharePtr = 0#64
      · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h2] at hf; cases hf)
      · refine mlkem_wp_jnz (fun ht => False.elim (h2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases h3 : privPtr = 0#64
        · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
            (fun hf => by dsimp only [Arg.val] at hf; rw [h3] at hf; cases hf)
        · refine mlkem_wp_jnz (fun ht => False.elim (h3 (by
            dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
            (fun _ => ?_)
          refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
            exact hp) ?_
          have h4 : shareLen ≠ 1120#64 := by
            rcases hbad with h | h | h | h <;> first | exact h | contradiction
          refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
            (fun hf => False.elim ((of_decide_eq_false
              (by dsimp only [Arg.val] at hf; exact hf)) h4))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at hpre
    have hne1 : outSharedPtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hne2 : sharePtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hne3 : privPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hlenEq : shareLen = 1120#64 :=
      Classical.byContradiction fun h => hbad (Or.inr (Or.inr (Or.inr h)))
    rcases hpre with ⟨srvShare, privRef, t, rho, pkHash, mat, s, fo, R,
      hsrvL, hxPrivL, hPrivMatch, hro, hd0, hm0, hPost⟩
    -- Pass arg checks
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => False.elim (hne1 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => False.elim (hne2 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => False.elim (hne3 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => by
      dsimp only [Arg.val] at ht; rw [hlenEq] at ht; cases ht) (fun _ => ?_)
    -- Split outShared (32 + 32) and srvShare (1088 + 32)
    have hspOut : region outSharedPtr x25519MlKem768SharedBytes =
        (region outSharedPtr mlkemSharedSecretBytes ⋆ region (outSharedPtr + 32#64) 32) := by
      dsimp only [x25519MlKem768SharedBytes, mlkemSharedSecretBytes]
      change region outSharedPtr (32 + 32) = _; rw [region_split (by decide)]
    have hctL : (srvShare.take 1088).length = mlkem768CtBytes := by
      rw [List.length_take, hsrvL]; rfl
    have hpxL : (srvShare.drop 1088).length = 32 := by rw [List.length_drop, hsrvL]; rfl
    have hsrvSp : srvShare = srvShare.take 1088 ++ srvShare.drop 1088 :=
      (List.take_append_drop 1088 srvShare).symm
    have hsrvAt := Mem.At_append_sep (srvShare.take 1088) (srvShare.drop 1088) sharePtr
      (by rw [hctL, hpxL]; decide)
    rw [hctL, show BitVec.ofNat 64 mlkem768CtBytes = 1088#64 from rfl, ← hsrvSp] at hsrvAt
    rw [hspOut, hsrvAt] at hm0
    dsimp only [X25519MlKem768PrivMem] at hm0
    obtain ⟨kemSs, hkemSsL, hkemDec⟩ :=
      mlkem768DecapsInternal_isSome hPrivMatch.1 hctL
    -- Call bssl_mlkem768_decap
    refine wpRoInd_call_m hDecap ?_
    dsimp only [bsslMlkem768DecapSpec, vals, Arg.val]
    have hdecCond : ¬ (outSharedPtr = 0#64 ∨ sharePtr = 0#64 ∨ privPtr = 0#64 ∨
        (1088 : BitVec 64) ≠ BitVec.ofNat 64 mlkem768CtBytes) := by
      simp [hne1, hne2, hne3, mlkem768CtBytes]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hdecCond)]
    refine ⟨privRef.mlkemDk, srvShare.take 1088, kemSs, t, rho, pkHash, mat, s, fo,
      region (outSharedPtr + 32#64) 32 ⋆ Eq ((srvShare.drop 1088).At (sharePtr + 1088#64)) ⋆
        Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆ R,
      hPrivMatch, hctL, hkemDec, hro, hd0, by fperm hm0, fun m1 hm1 hd1 => ?_⟩
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]; exact hp) ?_
    refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
    -- Call X25519(out_shared64 + 32, &priv->x25519_priv[0], server_share + 1088)
    repeat (refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
      exact hp) ?_)
    have hprivOff : privPtr + (7776 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
        privPtr + 7776#64 := by
      have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
      rw [h0, BitVec.add_zero]; rfl
    let RestX : Mem 64 → Prop :=
      Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
      Eq ((srvShare.drop 1088).At (sharePtr + 1088#64)) ⋆
      Eq (kemSs.At outSharedPtr) ⋆
      Eq ((srvShare.take 1088).At sharePtr) ⋆
      MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R
    let RestX2 : Mem 64 → Prop :=
      Eq (kemSs.At outSharedPtr) ⋆
      Eq ((srvShare.take 1088).At sharePtr) ⋆
      MlKemPrivMem privPtr t rho pkHash mat s fo ⋆ R
    have hm1_rx : (region (outSharedPtr + 32#64) 32 ⋆ RestX) m1 := by
      dsimp only [RestX]; fperm hm1
    obtain ⟨out0Bs, hm1_out0⟩ := sep_ex_l.mp (sep_mono
      (fun mx (h : region (outSharedPtr + 32#64) 32 mx) =>
        show (∃ bs : List UInt8, bs.length = 8 * 4 ∧ bs.At (outSharedPtr + 32#64) = mx) from
          let ⟨bs, hL, hEq⟩ := h; ⟨bs, hL, hEq.symm⟩) hm1_rx)
    obtain ⟨hout0L_eq, hm1_o0⟩ := sep_pure_l.mp hm1_out0
    obtain ⟨out0, hout0L, _, hout0Eq⟩ :=
      Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hout0L_eq (p := outSharedPtr + 32#64)
    obtain ⟨ss, hssL, hvalS, hssEq⟩ :=
      Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hxPrivL (p := privPtr + 7776#64)
    obtain ⟨pp, hppL, hvalP, hppEq⟩ :=
      Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hpxL (p := sharePtr + 1088#64)
    have hm1_xpre : (array64 (outSharedPtr + 32#64) out0 ⋆
        array64 (privPtr + 7776#64) ss ⋆ array64 (sharePtr + 1088#64) pp ⋆
        (fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅)) m1 := by
      have h1 : ((Eq (out0Bs.At (outSharedPtr + 32#64)) ⋆
          Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
          Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) ⋆ RestX2) m1 := by
        dsimp only [RestX, RestX2] at hm1_o0 ⊢; fperm hm1_o0
      have h2 := sep_inter_empty_split h1 hd1
      have h3 := sep_mono (fun _ h => h.1) h2
      rw [hout0Eq, hssEq, hppEq] at h3; fperm h3
    refine wpRoInd_call_m hX25519 ⟨ss, pp, out0, fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅,
      hssL, hppL, hout0L, by dsimp only [Arg.val]; rw [hprivOff]; fperm hm1_xpre,
      fun rc shWs m2 hshWL hshVal _ hrc hrc1 hrc0 hm2 => ?_⟩
    dsimp only [Arg.val] at hm2; rw [hprivOff] at hm2
    rw [show (32 : BitVec 64) = 32#64 from rfl, show (1088 : BitVec 64) = 1088#64 from rfl] at hm2
    let shBs := bytes64 shWs
    have hshBsL : shBs.length = 32 := by rw [bytes64_length, hshWL]
    have hshBsAt : array64 (outSharedPtr + 32#64) shWs = Eq (shBs.At (outSharedPtr + 32#64)) :=
      Curve25519.array64_eq_bytes_pred (outSharedPtr + 32#64) shWs (by omega)
    rw [hshBsAt, ← hssEq, ← hppEq] at hm2
    have hshEq : shBs = X25519.x25519Spec privRef.x25519Priv (srvShare.drop 1088) := by
      apply Native.encodeBytes_injective; unfold Native.encodeBytes
      rw [hshBsL, X25519.x25519Spec_length, FiatCrypto.Kit.littleEndian_bytes64, hshVal,
        hvalS, hvalP, X25519.x25519Spec, X25519.littleEndian_encodeUCoordinate,
        Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
    -- Recover m2.inter ro.mem = ∅
    have hpd_sp : (Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
        Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) =
        fun mx => (Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
          Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) mx := rfl
    have hm2_join : (Eq (shBs.At (outSharedPtr + 32#64)) ⋆
        (fun mf => RestX mf ∧ mf.inter ro.mem = ∅)) m2 := by
      have hd_priv : (privRef.x25519Priv.At (privPtr + 7776#64)).inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split (P := Eq (privRef.x25519Priv.At (privPtr + 7776#64)))
          (Q := region (outSharedPtr + 32#64) 32 ⋆
            Eq ((srvShare.drop 1088).At (sharePtr + 1088#64)) ⋆ RestX2)
          (by dsimp only [RestX, RestX2] at hm1_rx ⊢; fperm hm1_rx) hd1
        rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
      have hd_peer : ((srvShare.drop 1088).At (sharePtr + 1088#64)).inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split
          (P := Eq ((srvShare.drop 1088).At (sharePtr + 1088#64)))
          (Q := region (outSharedPtr + 32#64) 32 ⋆
            Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆ RestX2)
          (by dsimp only [RestX, RestX2] at hm1_rx ⊢; fperm hm1_rx) hd1
        rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
      have h1 : (((Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
          Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) ⋆
          (fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅)) ⋆
          Eq (shBs.At (outSharedPtr + 32#64))) m2 := by fperm hm2
      have hrepack : ∀ mf, ((Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
          Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) ⋆
          (fun mr => RestX2 mr ∧ mr.inter ro.mem = ∅)) mf → RestX mf ∧ mf.inter ro.mem = ∅ := by
        intro mf hmf
        have h2 := sep_mono
          (P := Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
            Eq ((srvShare.drop 1088).At (sharePtr + 1088#64)))
          (P' := fun mx => (Eq (privRef.x25519Priv.At (privPtr + 7776#64)) ⋆
            Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) mx ∧ mx.inter ro.mem = ∅)
          (fun mx h => sep_inter_empty_join (sep_mono
            (fun _ ha => ⟨ha, by subst ha; exact hd_priv⟩)
            (sep_mono_r (fun _ hb => ⟨hb, by subst hb; exact hd_peer⟩) h))) hmf
        obtain ⟨hp, hd⟩ := sep_inter_empty_join h2
        exact ⟨by dsimp only [RestX, RestX2] at hp ⊢; fperm hp, hd⟩
      have h3 := sep_mono hrepack h1; fperm h3
    obtain ⟨hm2_plain, hd2⟩ := region_update_preserve_inter hm1_rx hd1
      (fun _ (h : Eq (shBs.At (outSharedPtr + 32#64)) _) => ⟨_, hshBsL, h.symm⟩) hm2_join
    dsimp only [RestX] at hm2_plain
    -- Branch on rc != 1#64
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    have hshValEq : Native.littleEndian shBs = limbsVal shWs := by
      dsimp only [shBs]; exact FiatCrypto.Kit.littleEndian_bytes64 shWs
    rcases hrc with rfl | rfl
    · -- rc = 0#64: all-zero low-order X25519 -> memzero(out_shared64, 64), return 0
      refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
      have hlim0 : limbsVal shWs = 0 := hrc0.mp rfl
      have hall0 : shBs.all (· == 0) = true :=
        (all_zero_iff_littleEndian_zero shBs hshBsL).mpr (by rw [hshValEq, hlim0])
      have hecdhNone : mlkemX25519Ecdh privRef.x25519Priv (srvShare.drop 1088) = none := by
        unfold mlkemX25519Ecdh
        simp [hxPrivL, hpxL, ← hshEq, hall0]
      have hdecNone : x25519MlKem768Decaps mlkemX25519Ecdh privRef srvShare = none := by
        unfold x25519MlKem768Decaps
        simp [hsrvL, x25519MlKem768ServerShareBytes, mlkem768CtBytes, hkemDec, hecdhNone]
      rw [hdecNone] at hPost; dsimp only at hPost
      let RestZ : Mem 64 → Prop :=
        Eq (srvShare.At sharePtr) ⋆
        X25519MlKem768PrivMem privPtr t rho pkHash mat s fo privRef.x25519Priv ⋆ R
      have hm2_comb : ((Eq (kemSs.At outSharedPtr) ⋆ Eq (shBs.At (outSharedPtr + 32#64))) ⋆
          RestZ) m2 := by
        have h1 : ((Eq (kemSs.At outSharedPtr) ⋆ Eq (shBs.At (outSharedPtr + 32#64))) ⋆
            (Eq ((srvShare.take 1088).At sharePtr) ⋆
              Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) ⋆
            (MlKemPrivMem privPtr t rho pkHash mat s fo ⋆
              Eq (privRef.x25519Priv.At (privPtr + 7776#64))) ⋆ R) m2 := by fperm hm2_plain
        rw [← hsrvAt] at h1
        dsimp only [RestZ, X25519MlKem768PrivMem]; fperm h1
      have hm2_reg : (region outSharedPtr 64 ⋆ RestZ) m2 := by
        have h1 : (region outSharedPtr 32 ⋆ region (outSharedPtr + 32#64) 32 ⋆ RestZ) m2 := by
          have ha := sep_mono (fun mx (h : Eq (kemSs.At outSharedPtr) mx) =>
              show region outSharedPtr 32 mx from ⟨kemSs, hkemSsL, h.symm⟩)
            (by fperm hm2_comb)
          have hb := sep_mono (fun mx (h : Eq (shBs.At (outSharedPtr + 32#64)) mx) =>
              show region (outSharedPtr + 32#64) 32 mx from ⟨shBs, hshBsL, h.symm⟩)
            (by fperm ha)
          fperm hb
        have hsp64 : region outSharedPtr 64 =
            (region outSharedPtr 32 ⋆ region (outSharedPtr + 32#64) 32) := by
          change region outSharedPtr (32 + 32) = _; rw [region_split (by decide)]
        rw [hsp64]; fperm h1
      have hsp2 := sep_inter_empty_split hm2_reg hd2
      refine wpRoInd_call_m hZero ⟨fun mf => RestZ mf ∧ mf.inter ro.mem = ∅,
        sep_mono (fun _ h => h.1) hsp2, fun m3 hm3 => ?_⟩
      obtain ⟨hm3_plain, hd3⟩ := region_to_At_preserve_inter hm2_reg hd2
        (by rw [List.length_replicate]; rfl :
          (List.replicate (64 : BitVec 64).toNat (0 : UInt8)).length = 64) hm3
      dsimp only [wpRoInd, vals, Arg.val]
      exact hPost m3
        (by dsimp only [RestZ, x25519MlKem768SharedBytes] at hm3_plain ⊢; fperm hm3_plain) hd3
    · -- rc = 1#64: non-zero X25519 -> return 1 with kemSs ++ shBs
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
      have hlimNe : limbsVal shWs ≠ 0 := hrc1.mp rfl
      have hallF : shBs.all (· == 0) = false := by
        cases hc : shBs.all (· == 0)
        · rfl
        · exact False.elim (hlimNe (by
            rw [← hshValEq]; exact (all_zero_iff_littleEndian_zero shBs hshBsL).mp hc))
      have hecdhSome : mlkemX25519Ecdh privRef.x25519Priv (srvShare.drop 1088) = some shBs := by
        unfold mlkemX25519Ecdh
        simp [hxPrivL, hpxL, ← hshEq, hallF]
      have hdecSome : x25519MlKem768Decaps mlkemX25519Ecdh privRef srvShare =
          some (kemSs ++ shBs) := by
        unfold x25519MlKem768Decaps
        simp [hsrvL, x25519MlKem768ServerShareBytes, mlkem768CtBytes, hkemDec, hecdhSome,
          hshBsL, x25519KeyBytes]
      rw [hdecSome] at hPost; dsimp only at hPost
      have houtAt := Mem.At_append_sep kemSs shBs outSharedPtr (by omega)
      rw [hkemSsL] at houtAt
      have hm2_fin : ((Eq (kemSs.At outSharedPtr) ⋆ Eq (shBs.At (outSharedPtr + 32#64))) ⋆
          (Eq ((srvShare.take 1088).At sharePtr) ⋆
            Eq ((srvShare.drop 1088).At (sharePtr + 1088#64))) ⋆
          (MlKemPrivMem privPtr t rho pkHash mat s fo ⋆
            Eq (privRef.x25519Priv.At (privPtr + 7776#64))) ⋆ R) m2 := by fperm hm2_plain
      rw [← houtAt, ← hsrvAt] at hm2_fin
      dsimp only [wpRoInd, vals, Arg.val]
      exact hPost m2 (by dsimp only [X25519MlKem768PrivMem]; fperm hm2_fin) hd2

#assert_std3 bssl_x25519_mlkem768_decap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
