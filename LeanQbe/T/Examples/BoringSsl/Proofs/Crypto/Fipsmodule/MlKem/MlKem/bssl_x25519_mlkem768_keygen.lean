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
# FrameCalc V2.9 Functional Proof for `bssl_x25519_mlkem768_keygen`

Proves exact RFC 10024 client `key_share` generation (`mlkem768_ek (1184 B) || x25519_pub (32 B)`)
against `Ref.MlKem768.x25519MlKem768KeyGen` (`bsslX25519Mlkem768KeygenSpec`).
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

/-- WP soundness proof for `bssl_x25519_mlkem768_keygen` against
`bsslX25519Mlkem768KeygenSpec`. -/
public theorem bssl_x25519_mlkem768_keygen_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGen : Γ.Has "bssl_mlkem768_generate_key_seed" (bsslMlkem768GenerateKeySeedSpec ro))
    (hCpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hXPub : Γ.Has "X25519_public_from_private" X25519.x25519PubFromPrivSpec_wp) :
    ∀ xs m Q X, bsslX25519Mlkem768KeygenSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x25519_mlkem768_keygen_body xs m Q X := by
  rintro ⟨outSharePtr, outPrivPtr, seedPtr, ⟨⟩⟩ m Q X hpre
  unfold bsslX25519Mlkem768KeygenSpec at hpre
  unfold Func.wpRoInd bssl_x25519_mlkem768_keygen_body
  dsimp only at hpre ⊢
  by_cases hnull : outSharePtr = 0#64 ∨ outPrivPtr = 0#64 ∨ seedPtr = 0#64
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hnull)] at hpre
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases h1 : outSharePtr = 0#64
    · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
        (fun hf => by dsimp only [Arg.val] at hf; rw [h1] at hf; cases hf)
    · refine mlkem_wp_jnz (fun ht => False.elim (h1 (by
        dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
        (fun _ => ?_)
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases h2 : outPrivPtr = 0#64
      · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h2] at hf; cases hf)
      · refine mlkem_wp_jnz (fun ht => False.elim (h2 (by
          dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
          (fun _ => ?_)
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        have h3 : seedPtr = 0#64 := by
          rcases hnull with h | h | h <;> first | exact h | contradiction
        refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
          (fun hf => by dsimp only [Arg.val] at hf; rw [h3] at hf; cases hf)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hnull)] at hpre
    have hne1 : outSharePtr ≠ 0#64 := fun h => hnull (Or.inl h)
    have hne2 : outPrivPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inl h))
    have hne3 : seedPtr ≠ 0#64 := fun h => hnull (Or.inr (Or.inr h))
    rcases hpre with ⟨seed96, share1216, privRef, R, hseedL, hkgRef, hro, hd0, hm0, hQ⟩
    -- Unpack x25519MlKem768KeyGen
    have hxPrivL : (seed96.drop 64).length = 32 := by rw [List.length_drop, hseedL]
    unfold x25519MlKem768KeyGen at hkgRef
    simp only [hxPrivL, x25519KeyBytes, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hkgRef
    cases hkem : mlkem768KeyGenInternal (seed96.take 32) ((seed96.drop 32).take 32) with
    | none => rw [hkem] at hkgRef; cases hkgRef
    | some p =>
      rcases p with ⟨ek, dk⟩
      rw [hkem] at hkgRef; dsimp only at hkgRef
      have hxPubL : (mlkemX25519PubFromPriv (seed96.drop 64)).length = 32 := by
        unfold mlkemX25519PubFromPriv; exact X25519.encodeUCoordinate_length _
      simp only [hxPubL, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hkgRef
      rcases hkgRef with ⟨rfl, rfl⟩
      -- Pass null checks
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
      -- Split output share (1184 + 32), priv (7776 + 32), and seed96 (64 + 32)
      have hspShare : region outSharePtr x25519MlKem768ClientShareBytes =
          (region outSharePtr mlkem768EkBytes ⋆ region (outSharePtr + 1184#64) 32) := by
        dsimp only [x25519MlKem768ClientShareBytes, mlkem768EkBytes]
        rw [show (1216 : Nat) = 1184 + 32 from rfl, region_split (by decide)]
      have hspPriv : region outPrivPtr bsslX25519MlKemPrivBytes =
          (region outPrivPtr bsslMlKemPrivBytes ⋆ region (outPrivPtr + 7776#64) 32) := by
        dsimp only [bsslX25519MlKemPrivBytes, bsslMlKemPrivBytes]
        rw [show (7808 : Nat) = 7776 + 32 from rfl, region_split (by decide)]
      have hseedSp : seed96 = seed96.take 64 ++ seed96.drop 64 :=
        (List.take_append_drop 64 seed96).symm
      have hseedAt := Mem.At_append_sep (seed96.take 64) (seed96.drop 64) seedPtr
        (by rw [List.length_take, hseedL]; omega)
      rw [List.length_take, hseedL, show min 64 96 = 64 from rfl, ← hseedSp] at hseedAt
      rw [hspShare, hspPriv, hseedAt] at hm0
      have hs64L : (seed96.take 64).length = mlkemSeedBytes := by
        rw [List.length_take, hseedL]; rfl
      have hs64Tk : (seed96.take 64).take 32 = seed96.take 32 := by
        rw [List.take_take]; rfl
      have hs64Dr : (seed96.take 64).drop 32 = (seed96.drop 32).take 32 := by
        rw [List.drop_take]
      -- Call bssl_mlkem768_generate_key_seed
      refine wpRoInd_call_m hGen ?_
      dsimp only [bsslMlkem768GenerateKeySeedSpec, vals, Arg.val]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnull)]
      refine ⟨seed96.take 64, ek, dk,
        region (outSharePtr + 1184#64) 32 ⋆ region (outPrivPtr + 7776#64) 32 ⋆
          Eq ((seed96.drop 64).At (seedPtr + 64#64)) ⋆ R,
        hs64L, by rw [hs64Tk, hs64Dr]; exact hkem, hro, hd0, by fperm hm0,
        fun t rho pkHash mat s fo m1 hPrivMatch hm1 hd1 => ?_⟩
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
        exact hp) ?_
      refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
      -- Step pointer arithmetic for bssl_memcpy_u8(&out_priv->x25519_priv[0], seed96 + 64, 32)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      have hprivOff : outPrivPtr + (7776 : BitVec 64) + BitVec.signExtend 64 (0 : BitVec 32) =
          outPrivPtr + 7776#64 := by
        have h0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
        rw [h0, BitVec.add_zero]; rfl
      let RestCpy : Mem 64 → Prop :=
        Eq ((seed96.drop 64).At (seedPtr + 64#64)) ⋆
        Eq ((seed96.take 64).At seedPtr) ⋆
        region (outSharePtr + 1184#64) 32 ⋆
        Eq (ek.At outSharePtr) ⋆
        MlKemPrivMem outPrivPtr t rho pkHash mat s fo ⋆ R
      have hm1_r : (region (outPrivPtr + 7776#64) 32 ⋆ RestCpy) m1 := by
        dsimp only [RestCpy]; fperm hm1
      have hm1_c : (region (outPrivPtr + 7776#64) 32 ⋆
          (fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅)) m1 :=
        sep_mono (fun _ h => h.1) (sep_inter_empty_split hm1_r hd1)
      refine wpRoInd_call_m hCpy (Or.inr (Or.inr ⟨seed96.drop 64,
        fun mf => RestCpy mf ∧ mf.inter ro.mem = ∅,
        by simpa using hxPrivL,
        by dsimp only [vals, Arg.val]; rw [hprivOff]; exact hm1_c,
        Or.inl fun mr hmr => ⟨Eq ((seed96.take 64).At seedPtr) ⋆
          region (outSharePtr + 1184#64) 32 ⋆ Eq (ek.At outSharePtr) ⋆
          MlKemPrivMem outPrivPtr t rho pkHash mat s fo ⋆ R,
          by dsimp only [RestCpy] at hmr; fperm hmr.1⟩,
        fun m2 hm2 => ?_⟩))
      dsimp only [vals, Arg.val] at hm2; rw [hprivOff] at hm2
      obtain ⟨hm2_plain, hd2⟩ := region_update_preserve_inter hm1_r hd1
        (fun _ (h : Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)) _) => ⟨_, hxPrivL, h.symm⟩)
        hm2
      dsimp only [RestCpy] at hm2_plain
      -- Call X25519_public_from_private(outSharePtr + 1184, outPrivPtr + 7776)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      let RestX : Mem 64 → Prop :=
        Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)) ⋆
        Eq ((seed96.drop 64).At (seedPtr + 64#64)) ⋆
        Eq ((seed96.take 64).At seedPtr) ⋆
        Eq (ek.At outSharePtr) ⋆
        MlKemPrivMem outPrivPtr t rho pkHash mat s fo ⋆ R
      have hm2_rx : (region (outSharePtr + 1184#64) 32 ⋆ RestX) m2 := by
        dsimp only [RestX]; fperm hm2_plain
      obtain ⟨out0Bs, hm2_out0⟩ := sep_ex_l.mp (sep_mono
        (fun mx (h : region (outSharePtr + 1184#64) 32 mx) =>
          show (∃ bs : List UInt8, bs.length = 8 * 4 ∧ bs.At (outSharePtr + 1184#64) = mx) from
            let ⟨bs, hL, hEq⟩ := h; ⟨bs, hL, hEq.symm⟩) hm2_rx)
      obtain ⟨hout0L_eq, hm2_o0⟩ := sep_pure_l.mp hm2_out0
      obtain ⟨out0, hout0L, _, hout0Eq⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hout0L_eq
          (p := outSharePtr + 1184#64)
      obtain ⟨ss, hssL, hvalS, hssEq⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hxPrivL
          (p := outPrivPtr + 7776#64)
      let RestX2 : Mem 64 → Prop :=
        Eq ((seed96.drop 64).At (seedPtr + 64#64)) ⋆
        Eq ((seed96.take 64).At seedPtr) ⋆
        Eq (ek.At outSharePtr) ⋆
        MlKemPrivMem outPrivPtr t rho pkHash mat s fo ⋆ R
      have hm2_xpre : (array64 (outSharePtr + 1184#64) out0 ⋆
          array64 (outPrivPtr + 7776#64) ss ⋆
          (fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅)) m2 := by
        have h1 : ((Eq (out0Bs.At (outSharePtr + 1184#64)) ⋆
            Eq ((seed96.drop 64).At (outPrivPtr + 7776#64))) ⋆ RestX2) m2 := by
          dsimp only [RestX, RestX2] at hm2_o0 ⊢; fperm hm2_o0
        have h2 := sep_inter_empty_split h1 hd2
        have h3 := sep_mono (fun _ h => h.1) h2
        rw [hout0Eq, hssEq] at h3; fperm h3
      refine wpRoInd_call_m hXPub ⟨ss, out0, fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅,
        hssL, hout0L, by dsimp only [Arg.val]; rw [hprivOff]; fperm hm2_xpre,
        fun pubWs m3 hpubWL hpubVal _ hm3 => ?_⟩
      dsimp only [Arg.val] at hm3; rw [hprivOff] at hm3
      rw [show (1184 : BitVec 64) = 1184#64 from rfl] at hm3
      let pubBs := bytes64 pubWs
      have hpubBsL : pubBs.length = 32 := by rw [bytes64_length, hpubWL]
      have hpubBsAt : array64 (outSharePtr + 1184#64) pubWs =
          Eq (pubBs.At (outSharePtr + 1184#64)) :=
        Curve25519.array64_eq_bytes_pred (outSharePtr + 1184#64) pubWs (by omega)
      rw [hpubBsAt, ← hssEq] at hm3
      have hpubEq : pubBs = mlkemX25519PubFromPriv (seed96.drop 64) := by
        apply Native.encodeBytes_injective; unfold Native.encodeBytes
        rw [hpubBsL, mlkemX25519PubFromPriv, X25519.encodeUCoordinate_length,
          FiatCrypto.Kit.littleEndian_bytes64, hpubVal, hvalS,
          X25519.littleEndian_encodeUCoordinate, Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
      rw [hpubEq] at hm3
      have hpd2 : ((seed96.drop 64).At (outPrivPtr + 7776#64)).inter ro.mem = ∅ := by
        have h1 := sep_inter_empty_split (P := Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)))
          (Q := region (outSharePtr + 1184#64) 32 ⋆ RestX2)
          (by dsimp only [RestX, RestX2] at hm2_rx ⊢; fperm hm2_rx) hd2
        rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
      have hm3_join : (Eq ((mlkemX25519PubFromPriv (seed96.drop 64)).At (outSharePtr + 1184#64)) ⋆
          (fun mf => RestX mf ∧ mf.inter ro.mem = ∅)) m3 := by
        have h1 : ((Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)) ⋆
            (fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅)) ⋆
            Eq ((mlkemX25519PubFromPriv (seed96.drop 64)).At (outSharePtr + 1184#64))) m3 := by
          fperm hm3
        have hrepack : ∀ mf, (Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)) ⋆
            (fun mr => RestX2 mr ∧ mr.inter ro.mem = ∅)) mf → RestX mf ∧ mf.inter ro.mem = ∅ := by
          intro mf hmf
          have h2 := sep_mono (P := Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)))
            (P' := fun mx => Eq ((seed96.drop 64).At (outPrivPtr + 7776#64)) mx ∧
              mx.inter ro.mem = ∅) (fun mx h => ⟨h, by subst h; exact hpd2⟩) hmf
          obtain ⟨hp, hd⟩ := sep_inter_empty_join h2
          exact ⟨by dsimp only [RestX, RestX2] at hp ⊢; fperm hp, hd⟩
        have h3 := sep_mono hrepack h1; fperm h3
      obtain ⟨hm3_plain, hd3⟩ := region_update_preserve_inter hm2_rx hd2
        (fun _ (h : Eq ((mlkemX25519PubFromPriv (seed96.drop 64)).At (outSharePtr + 1184#64)) _) =>
          ⟨_, hxPubL, h.symm⟩) hm3_join
      dsimp only [RestX] at hm3_plain
      have hekL : ek.length = 1184 := by
        unfold mlkem768KeyGenInternal at hkem
        split at hkem
        · cases hkem
        · cases hkp : kpkeKeyGen (seed96.take 32) with
          | none => rw [hkp] at hkem; cases hkem
          | some p =>
            rcases p with ⟨ek', dkPke'⟩
            rw [hkp] at hkem; simp only [Option.some.injEq, Prod.mk.injEq] at hkem
            rcases hkem with ⟨rfl, _⟩
            unfold kpkeKeyGen at hkp
            split at hkp
            · cases hkp
            · dsimp only at hkp
              split at hkp
              · cases hkp
              · cases hkp
                have hlenG : (sha3_512 (seed96.take 32 ++ [UInt8.ofNat mlkemK])).length = 64 := by
                  unfold sha3_512 keccakSponge; rw [List.length_take]
                  have h1 : (64 + 72 - 1) / 72 = 1 := rfl
                  rw [h1]
                  simp [keccakSqueezeAux, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl,
                    storeU64LE]
                have hbe : ∀ f : Poly, (byteEncode 12 f).length = 384 := by
                  intro f; unfold byteEncode bitsToBytes
                  rw [List.length_map, List.length_range]
                  have hlen : ∀ (l : List (List Nat)), (∀ xs ∈ l, xs.length = 12) →
                      l.flatten.length = 12 * l.length := by
                    intro l; induction l with
                    | nil => intro _; simp
                    | cons x xs ih =>
                      intro h
                      rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
                        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]; omega
                  rw [hlen _ (fun xs hxs => by
                    simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp)]
                  simp [mlkemN]
                rw [List.length_append, List.length_take, hlenG]
                unfold vecByteEncode
                simp only [mlkemK, show List.range 3 = [0, 1, 2] from rfl, List.map_cons,
                  List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                  List.length_append, hbe]; rfl
      have hshareAt := Mem.At_append_sep ek (mlkemX25519PubFromPriv (seed96.drop 64)) outSharePtr
        (by rw [hekL, hxPubL]; decide)
      rw [hekL] at hshareAt
      have hm3_fin : ((Eq (ek.At outSharePtr) ⋆
          Eq ((mlkemX25519PubFromPriv (seed96.drop 64)).At (outSharePtr + 1184#64))) ⋆
          (MlKemPrivMem outPrivPtr t rho pkHash mat s fo ⋆
            Eq ((seed96.drop 64).At (outPrivPtr + 7776#64))) ⋆
          (Eq ((seed96.take 64).At seedPtr) ⋆ Eq ((seed96.drop 64).At (seedPtr + 64#64))) ⋆ R) m3 :=
            by
        fperm hm3_plain
      rw [← hshareAt, ← hseedAt] at hm3_fin
      dsimp only [wpRoInd, vals, Arg.val]
      exact hQ t rho pkHash mat s fo m3 hPrivMatch
        (by dsimp only [X25519MlKem768PrivMem]; fperm hm3_fin) hd3

#assert_std3 bssl_x25519_mlkem768_keygen_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
