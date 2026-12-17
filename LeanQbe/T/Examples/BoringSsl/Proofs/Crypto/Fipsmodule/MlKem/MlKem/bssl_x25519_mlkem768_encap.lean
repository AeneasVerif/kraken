/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProofs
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
# Kissat-Style Proof: `bssl_x25519_mlkem768_encap`

Proves `bssl_x25519_mlkem768_encap_wp` (`<= std3`, `0` `public section`, `framecalc.check true`)
matching `bsslX25519Mlkem768EncapSpec` (RFC 10024 hybrid server encapsulation, rejecting
non-canonical ML-KEM `ek` and low-order X25519 peer points).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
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

/-! ## 1. Pure Length, Conversion, & `MlKemPubMem → region` Helpers -/

private theorem all_zero_iff_littleEndian_zero (bs : List UInt8) :
    bs.all (· == 0) = true ↔ Native.littleEndian bs = 0 := by
  induction bs with
  | nil => simp [Native.littleEndian]
  | cons b rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq, Native.littleEndian, ih]
    constructor
    · rintro ⟨rfl, h⟩; rw [h]; rfl
    · intro h
      have hlt : b.toNat < 256 := b.toBitVec.isLt
      have h1 : b.toNat = 0 ∧ Native.littleEndian rest = 0 := by omega
      exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h1.1)), h1.2⟩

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
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  rw [keccakSqueezeAux, keccakSqueezeAux, List.append_nil,
    hfl8 _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl),
    List.length_map, List.length_range]
  rfl

private theorem sha3_512_len (msg : List UInt8) : (sha3_512 msg).length = 64 := by
  unfold sha3_512 keccakSponge; rw [List.length_take]
  have h1 : (64 + 72 - 1) / 72 = 1 := rfl
  rw [h1]
  simp [keccakSqueezeAux, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, storeU64LE]

private theorem byteEncode_len (d : Nat) (f : Poly) (_hd : (256 * d) % 8 = 0) :
    (byteEncode d f).length = 32 * d := by
  unfold byteEncode bitsToBytes
  rw [List.length_map, List.length_range]
  have hfl : ∀ (l : List (List Nat)), (∀ xs ∈ l, xs.length = d) →
      l.flatten.length = d * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro h; rw [List.flatten_cons, List.length_append, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
        Nat.mul_succ, Nat.add_comm]
  rw [hfl _ (fun xs hxs => by simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; simp),
    List.length_map, List.length_range]
  have hn : mlkemN = 256 := rfl; rw [hn]; omega

private theorem sampleNTT_len {rho : List UInt8} {b0 b1 : UInt8} {p : Poly}
    (h : sampleNTT rho b0 b1 = some p) : p.length = mlkemN := by
  have hgo : ∀ (n : Nat) (l : List UInt8) (acc : List Nat) (p : Poly),
      l.length ≤ n → sampleNTTScan l acc = some p → p.length = mlkemN := by
    intro n; induction n with
    | zero =>
      intro l acc p hl hsc
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; unfold sampleNTTScan at hsc; split at hsc
      · cases hsc; simp [Nat.min_eq_left (by omega : mlkemN ≤ acc.length)]
      · cases hsc
    | succ n ih =>
      intro l acc p hl hsc
      match l with
      | a :: b :: c :: rest =>
        unfold sampleNTTScan at hsc; split at hsc
        · cases hsc; simp [Nat.min_eq_left (by omega : mlkemN ≤ acc.length)]
        · dsimp only at hsc
          let acc1 := if a.toNat + 256 * (b.toNat % 16) < mlkemQ then
            (a.toNat + 256 * (b.toNat % 16)) :: acc else acc
          change (if acc1.length ≥ mlkemN then some (acc1.take mlkemN).reverse
            else sampleNTTScan rest (if b.toNat / 16 + 16 * c.toNat < mlkemQ then
              (b.toNat / 16 + 16 * c.toNat) :: acc1 else acc1)) = some p at hsc
          by_cases hlen1 : acc1.length ≥ mlkemN
          · simp only [hlen1, ↓reduceIte, Option.some.injEq] at hsc; subst hsc
            simp [Nat.min_eq_left (by omega : mlkemN ≤ acc1.length)]
          · simp only [hlen1, ↓reduceIte] at hsc
            exact ih rest _ p (by simp at hl; omega) hsc
      | [] | [_] | [_, _] =>
        unfold sampleNTTScan at hsc; split at hsc
        · cases hsc; simp [Nat.min_eq_left (by omega : mlkemN ≤ acc.length)]
        · cases hsc
  exact hgo _ _ [] p (Nat.le_refl _) h

private theorem pubMem_to_region6208 {p : BitVec 64} {ek : List UInt8} {t : PolyVec}
    {rho pkHash : List UInt8} {mat : PolyMat} {m : Mem 64}
    (hMatch : MlKemPubMatchesEk ek t rho pkHash mat)
    (hm : MlKemPubMem p t rho pkHash mat m) :
    region p bsslMlKemPubBytes m := by
  -- Extract lengths of t[0..2], rho, pkHash, mat[0..2][0..2]
  have htL : (t.getD 0 polyZero).length = mlkemN ∧ (t.getD 1 polyZero).length = mlkemN ∧
      (t.getD 2 polyZero).length = mlkemN := by
    have hdec := hMatch.2.1
    unfold vecByteDecode12Checked at hdec
    split at hdec
    · cases hdec
    · dsimp only at hdec
      have hbl : ∀ {bs f}, byteDecode12Checked bs = some f → f.length = mlkemN := fun h => by
        unfold byteDecode12Checked at h; split at h
        · cases h
        · dsimp only at h; split at h
          · cases h; simp
          · cases h
      cases h0 : byteDecode12Checked ((ek.take mlkem768DkPkeBytes).take 384) <;> simp [h0] at hdec
      cases h1 : byteDecode12Checked (((ek.take mlkem768DkPkeBytes).drop 384).take 384) <;>
        simp [h1] at hdec
      cases h2 : byteDecode12Checked (((ek.take mlkem768DkPkeBytes).drop 768).take 384) <;>
        simp [h2] at hdec
      subst hdec; exact ⟨hbl h0, hbl h1, hbl h2⟩
  have hrhoL : rho.length = 32 := by rw [hMatch.2.2.1, List.length_drop, hMatch.1]; rfl
  have hpkhL : pkHash.length = 32 := by rw [hMatch.2.2.2.1]; exact sha3_256_len ek
  have hmatL : ∀ r < 3, ∀ c < 3, ((mat.getD r []).getD c polyZero).length = mlkemN := by
    have hexp := hMatch.2.2.2.2
    unfold expandMatrixABssl at hexp
    cases h00 : sampleNTT rho 0 0 <;> simp [h00] at hexp
    cases h01 : sampleNTT rho 0 1 <;> simp [h01] at hexp
    cases h02 : sampleNTT rho 0 2 <;> simp [h02] at hexp
    cases h10 : sampleNTT rho 1 0 <;> simp [h10] at hexp
    cases h11 : sampleNTT rho 1 1 <;> simp [h11] at hexp
    cases h12 : sampleNTT rho 1 2 <;> simp [h12] at hexp
    cases h20 : sampleNTT rho 2 0 <;> simp [h20] at hexp
    cases h21 : sampleNTT rho 2 1 <;> simp [h21] at hexp
    cases h22 : sampleNTT rho 2 2 <;> simp [h22] at hexp
    subst hexp
    intro r hr c hc
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hr3 with rfl | rfl | rfl <;> rcases hc3 with rfl | rfl | rfl <;>
      exact sampleNTT_len ‹_›
  have hsp : region p bsslMlKemPubBytes =
      (region p bsslMlKemVecBytes ⋆ region (p + 1536#64) 32 ⋆ region (p + 1568#64) 32 ⋆
        region (p + 1600#64) bsslMlKemMatBytes) := by
    dsimp only [bsslMlKemPubBytes, bsslMlKemVecBytes, bsslMlKemMatBytes]
    rw [show (6208 : Nat) = 1536 + (32 + (32 + 4608)) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc, show (1536#64 : BitVec 64) + 32#64 = 1568#64 from rfl,
      show (1568#64 : BitVec 64) + 32#64 = 1600#64 from rfl, sep_assoc]
  rw [hsp]; dsimp only [MlKemPubMem] at hm
  have hmatR : ∀ mz, MatMem (p + 1600#64) mat mz →
      region (p + 1600#64) bsslMlKemMatBytes mz := fun mz hmz => by
    dsimp only [MatMem] at hmz; rw [region_mat_split]
    have ha := sep_mono (fun _ h => vec_to_region1536 (hmatL 0 (by decide) 0 (by decide))
      (hmatL 0 (by decide) 1 (by decide)) (hmatL 0 (by decide) 2 (by decide)) h) (by fperm hmz)
    have hb := sep_mono (fun _ h => vec_to_region1536 (hmatL 1 (by decide) 0 (by decide))
      (hmatL 1 (by decide) 1 (by decide)) (hmatL 1 (by decide) 2 (by decide)) h) (by fperm ha)
    have hc := sep_mono (fun _ h => vec_to_region1536 (hmatL 2 (by decide) 0 (by decide))
      (hmatL 2 (by decide) 1 (by decide)) (hmatL 2 (by decide) 2 (by decide)) h) (by fperm hb)
    fperm hc
  have h1 := sep_mono (fun _ h => vec_to_region1536 htL.1 htL.2.1 htL.2.2 h) (by fperm hm)
  have h2 := sep_mono (fun _ (h : Eq (rho.At (p + 1536#64)) _) =>
    show region (p + 1536#64) 32 _ from ⟨rho, hrhoL, h.symm⟩) (by fperm h1)
  have h3 := sep_mono (fun _ (h : Eq (pkHash.At (p + 1568#64)) _) =>
    show region (p + 1568#64) 32 _ from ⟨pkHash, hpkhL, h.symm⟩) (by fperm h2)
  have h4 := sep_mono hmatR (by fperm h3)
  fperm h4

private theorem wpRoInd_x25519_pub_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Expr Val Cont rs}
    (hXPub : Γ.Has "X25519_public_from_private" X25519.x25519PubFromPrivSpec_wp)
    {outSharePtr entPtr : BitVec 64} {priv32 : List UInt8}
    {RestP2 : Mem 64 → Prop} {m3 : Mem 64}
    (hprivL : priv32.length = 32)
    (hm3 : (region (outSharePtr + 1088#64) 32 ⋆
      Eq (priv32.At (entPtr + 32#64)) ⋆ RestP2) m3)
    (hd3 : m3.inter ro.mem = ∅)
    (hk : ∀ m4, (Eq ((mlkemX25519PubFromPriv priv32).At (outSharePtr + 1088#64)) ⋆
      Eq (priv32.At (entPtr + 32#64)) ⋆ RestP2) m4 →
      m4.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m4) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var outSharePtr, .imm (1088 : BitVec 64), ()) } fun aOut =>
        .call (as := [i64, i64]) (bs := []) "X25519_public_from_private"
          (Arg.var aOut.1, Arg.var (entPtr + (32 : BitVec 64)), ()) fun _ => k) m3 := by
  repeat (refine mlkem_wp_let_of (fun P hp => by
    dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]; exact hp) ?_)
  let RestP : Mem 64 → Prop := Eq (priv32.At (entPtr + 32#64)) ⋆ RestP2
  have hm3_rp : (region (outSharePtr + 1088#64) 32 ⋆ RestP) m3 := by
    dsimp only [RestP]; fperm hm3
  obtain ⟨p0Bs, hm3_p0⟩ := sep_ex_l.mp (sep_mono
    (fun mx (h : region (outSharePtr + 1088#64) 32 mx) =>
      show (∃ bs : List UInt8, bs.length = 8 * 4 ∧ bs.At (outSharePtr + 1088#64) = mx) from
        let ⟨bs, hL, hEq⟩ := h; ⟨bs, hL, hEq.symm⟩) hm3_rp)
  obtain ⟨hp0L_eq, hm3_o0⟩ := sep_pure_l.mp hm3_p0
  obtain ⟨p0, hp0L, _, hp0Eq⟩ :=
    Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hp0L_eq (p := outSharePtr + 1088#64)
  obtain ⟨ss, hssL, hvalS, hssEq⟩ :=
    Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hprivL (p := entPtr + 32#64)
  have hm3_xpre : (array64 (outSharePtr + 1088#64) p0 ⋆ array64 (entPtr + 32#64) ss ⋆
      (fun mf => RestP2 mf ∧ mf.inter ro.mem = ∅)) m3 := by
    have h1 : ((Eq (p0Bs.At (outSharePtr + 1088#64)) ⋆
        Eq (priv32.At (entPtr + 32#64))) ⋆ RestP2) m3 := by
      dsimp only [RestP] at hm3_o0; fperm hm3_o0
    have h2 := sep_inter_empty_split h1 hd3
    have h3 := sep_mono (fun _ h => h.1) h2
    rw [hp0Eq, hssEq] at h3; fperm h3
  refine wpRoInd_call_m hXPub ⟨ss, p0, fun mf => RestP2 mf ∧ mf.inter ro.mem = ∅,
    hssL, hp0L,
    by dsimp only [Arg.val]
       rw [show (1088 : BitVec 64) = 1088#64 from rfl, show (32 : BitVec 64) = 32#64 from rfl]
       fperm hm3_xpre,
    fun pubWs m4 hpubWL hpubVal _ hm4 => ?_⟩
  dsimp only [Arg.val] at hm4
  rw [show (1088 : BitVec 64) = 1088#64 from rfl, show (32 : BitVec 64) = 32#64 from rfl] at hm4
  let pubBs := bytes64 pubWs
  have hpubBsL : pubBs.length = 32 := by rw [bytes64_length, hpubWL]
  have hpubBsAt : array64 (outSharePtr + 1088#64) pubWs =
      Eq (pubBs.At (outSharePtr + 1088#64)) :=
    Curve25519.array64_eq_bytes_pred (outSharePtr + 1088#64) pubWs (by omega)
  rw [hpubBsAt, ← hssEq] at hm4
  have hpubEq : pubBs = mlkemX25519PubFromPriv priv32 := by
    apply Native.encodeBytes_injective; unfold Native.encodeBytes
    rw [hpubBsL, mlkemX25519PubFromPriv, X25519.encodeUCoordinate_length,
      FiatCrypto.Kit.littleEndian_bytes64, hpubVal, hvalS,
      X25519.littleEndian_encodeUCoordinate, Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
  rw [hpubEq] at hm4
  have hpd3 : (priv32.At (entPtr + 32#64)).inter ro.mem = ∅ := by
    have h1 := sep_inter_empty_split (P := Eq (priv32.At (entPtr + 32#64)))
      (Q := region (outSharePtr + 1088#64) 32 ⋆ RestP2)
      (by dsimp only [RestP] at hm3_rp; fperm hm3_rp) hd3
    rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
  have hm4_join : (Eq ((mlkemX25519PubFromPriv priv32).At (outSharePtr + 1088#64)) ⋆
      (fun mf => RestP mf ∧ mf.inter ro.mem = ∅)) m4 := by
    have h1 : ((Eq (priv32.At (entPtr + 32#64)) ⋆
        (fun mf => RestP2 mf ∧ mf.inter ro.mem = ∅)) ⋆
        Eq ((mlkemX25519PubFromPriv priv32).At (outSharePtr + 1088#64))) m4 := by
      fperm hm4
    have hrep : ∀ mf, (Eq (priv32.At (entPtr + 32#64)) ⋆
        (fun mr => RestP2 mr ∧ mr.inter ro.mem = ∅)) mf → RestP mf ∧ mf.inter ro.mem = ∅ := by
      intro mf hmf
      have h2 := sep_inter_empty_join (sep_mono (fun _ h => ⟨h, by subst h; exact hpd3⟩) hmf)
      exact ⟨by dsimp only [RestP]; fperm h2.1, h2.2⟩
    have h2 := sep_mono hrep h1; fperm h2
  have hxPubL : (mlkemX25519PubFromPriv priv32).length = 32 := by
    unfold mlkemX25519PubFromPriv; exact X25519.encodeUCoordinate_length _
  obtain ⟨hm4_p, hd4⟩ := mlkem_region_update_inter hm3_rp hd3
    (fun _ (h : Eq ((mlkemX25519PubFromPriv priv32).At (outSharePtr + 1088#64)) _) =>
      ⟨_, hxPubL, h.symm⟩) hm4_join
  exact hk m4 (by dsimp only [RestP] at hm4_p; fperm hm4_p) hd4

/-! ## 2. Main Proof: `bssl_x25519_mlkem768_encap_wp` -/

/-- WP soundness proof for `bssl_x25519_mlkem768_encap` against `bsslX25519Mlkem768EncapSpec`. -/
public theorem bssl_x25519_mlkem768_encap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hParse : Γ.Has "bssl_mlkem768_parse_public_key" (bsslMlkem768ParsePublicKeySpec ro))
    (hX25519 : Γ.Has "X25519" X25519.x25519EcdhSpec_wp)
    (hEncap : Γ.Has "bssl_mlkem768_encap_entropy" (bsslMlkem768EncapEntropySpec ro))
    (hXPub : Γ.Has "X25519_public_from_private" X25519.x25519PubFromPrivSpec_wp)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, bsslX25519Mlkem768EncapSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_x25519_mlkem768_encap_body xs m Q X := by
  rintro ⟨outSharePtr, outSharedPtr, pubPtr, peerPtr, peerLen, entPtr, ⟨⟩⟩ m Q X hpre
  unfold bsslX25519Mlkem768EncapSpec at hpre
  unfold Func.wpRoInd bssl_x25519_mlkem768_encap_body
  dsimp only at hpre ⊢
  by_cases hbad : outSharePtr = 0#64 ∨ outSharedPtr = 0#64 ∨ pubPtr = 0#64 ∨ peerPtr = 0#64 ∨
      entPtr = 0#64 ∨ peerLen ≠ BitVec.ofNat 64 x25519MlKem768ClientShareBytes
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at hpre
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
      by_cases h2 : outSharedPtr = 0#64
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
          by_cases h4 : peerPtr = 0#64
          · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
              (fun hf => by dsimp only [Arg.val] at hf; rw [h4] at hf; cases hf)
          · refine mlkem_wp_jnz (fun ht => False.elim (h4 (by
              dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
              (fun _ => ?_)
            refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
              exact hp) ?_
            by_cases h5 : entPtr = 0#64
            · refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
                (fun hf => by dsimp only [Arg.val] at hf; rw [h5] at hf; cases hf)
            · refine mlkem_wp_jnz (fun ht => False.elim (h5 (by
                dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
                (fun _ => ?_)
              refine mlkem_wp_let_of (fun P hp => by
                dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
                exact hp) ?_
              have h6 : peerLen ≠ 1216#64 := by
                rcases hbad with h | h | h | h | h | h <;> first | exact h | contradiction
              refine mlkem_wp_jnz (fun _ => by dsimp only [wpRoInd, vals, Arg.val]; exact hpre)
                (fun hf => False.elim ((of_decide_eq_false
                  (by dsimp only [Arg.val] at hf; exact hf)) h6))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at hpre
    have hne1 : outSharePtr ≠ 0#64 := fun h => hbad (Or.inl h)
    have hne2 : outSharedPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hne3 : pubPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hne4 : peerPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hne5 : entPtr ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hlenEq : peerLen = 1216#64 :=
      Classical.byContradiction fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rcases hpre with ⟨peerShare, ent64, R, hpeerL, hent64L, hExpPre, hro, hd0, hm0, hPost⟩
    have hpeerL' : peerShare.length = 1216 := hpeerL
    -- Pass 6 arg checks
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
    refine mlkem_wp_jnz (fun ht => False.elim (hne4 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => False.elim (hne5 (by
      dsimp only [Arg.val] at ht; exact of_decide_eq_true ht)))
      (fun _ => ?_)
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    refine mlkem_wp_jnz (fun ht => by
      dsimp only [Arg.val] at ht; rw [hlenEq] at ht; cases ht) (fun _ => ?_)
    -- Split peerShare (1184 + 32), ent64 (32 + 32), outShare (1088 + 32), outShared (32 + 32)
    let peerEk := peerShare.take mlkem768EkBytes
    let peerXPub := peerShare.drop mlkem768EkBytes
    have hpekL : peerEk.length = mlkem768EkBytes := by
      dsimp only [peerEk]; rw [List.length_take, hpeerL']; rfl
    have hpxL : peerXPub.length = 32 := by
      dsimp only [peerXPub]; rw [List.length_drop, hpeerL']; rfl
    have hpeerSp : peerShare = peerEk ++ peerXPub :=
      (List.take_append_drop mlkem768EkBytes peerShare).symm
    have hpeerAt := Mem.At_append_sep peerEk peerXPub peerPtr (by rw [hpekL, hpxL]; decide)
    rw [hpekL, show BitVec.ofNat 64 mlkem768EkBytes = 1184#64 from rfl, ← hpeerSp] at hpeerAt
    have hent1L : (ent64.take 32).length = 32 := by rw [List.length_take, hent64L]; rfl
    have hent2L : (ent64.drop 32).length = 32 := by rw [List.length_drop, hent64L]
    have hentSp : ent64 = ent64.take 32 ++ ent64.drop 32 := (List.take_append_drop 32 ent64).symm
    have hentAt :=
      Mem.At_append_sep (ent64.take 32) (ent64.drop 32) entPtr (by rw [hent1L, hent2L]; decide)
    rw [hent1L, ← hentSp] at hentAt
    have hspShare : region outSharePtr x25519MlKem768ServerShareBytes =
        (region outSharePtr mlkem768CtBytes ⋆ region (outSharePtr + 1088#64) 32) := by
      dsimp only [x25519MlKem768ServerShareBytes, mlkem768CtBytes]
      rw [show (1120 : Nat) = 1088 + 32 from rfl, region_split (by decide)]
    have hspShared : region outSharedPtr x25519MlKem768SharedBytes =
        (region outSharedPtr mlkemSharedSecretBytes ⋆ region (outSharedPtr + 32#64) 32) := by
      dsimp only [x25519MlKem768SharedBytes, mlkemSharedSecretBytes]
      change region outSharedPtr (32 + 32) = _; rw [region_split (by decide)]
    rw [hpeerAt] at hm0
    -- Step 1: bssl_mlkem768_parse_public_key(scratch_pub, peer_share, 1184)
    refine wpRoInd_call_m hParse ?_
    dsimp only [bsslMlkem768ParsePublicKeySpec, vals, Arg.val]
    have hparseCond : ¬ (pubPtr = 0#64 ∨ peerPtr = 0#64 ∨
        (1184 : BitVec 64) ≠ BitVec.ofNat 64 mlkem768EkBytes) := by
      simp [hne3, hne4, mlkem768EkBytes]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hparseCond)]
    refine ⟨peerEk, region outSharePtr x25519MlKem768ServerShareBytes ⋆
        region outSharedPtr x25519MlKem768SharedBytes ⋆ Eq (peerXPub.At (peerPtr + 1184#64)) ⋆
        Eq (ent64.At entPtr) ⋆ R,
      hpekL, hro, hd0, by fperm hm0, ?_⟩
    cases hdec : vecByteDecode12Checked (peerEk.take mlkem768DkPkeBytes) with
    | none =>
      intro m1 hm1 hd1
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
        exact hp) ?_
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
      have hencNone : x25519MlKem768Encaps mlkemX25519PubFromPriv mlkemX25519Ecdh
          peerShare (ent64.take 32) (ent64.drop 32) = none := by
        unfold x25519MlKem768Encaps
        have hent2L' : (ent64.drop 32).length = x25519KeyBytes := hent2L
        simp only [hpeerL, hent2L', bne_self_eq_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        have hkemNone : mlkem768EncapsInternal peerEk (ent64.take 32) = none := by
          unfold mlkem768EncapsInternal kpkeEncrypt
          simp only [hpekL, hent1L, sha3_512_len, List.length_drop, bne_self_eq_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hdec]
        rw [show peerShare.take mlkem768EkBytes = peerEk from rfl, hkemNone]
      rw [hencNone] at hPost; dsimp only at hPost
      have hm1_re : (region outSharePtr x25519MlKem768ServerShareBytes ⋆
          region outSharedPtr x25519MlKem768SharedBytes ⋆ region pubPtr bsslMlKemPubBytes ⋆
          Eq (peerShare.At peerPtr) ⋆ Eq (ent64.At entPtr) ⋆ R) m1 := by
        have h1 : ((Eq (peerEk.At peerPtr) ⋆ Eq (peerXPub.At (peerPtr + 1184#64))) ⋆
            region outSharePtr x25519MlKem768ServerShareBytes ⋆
            region outSharedPtr x25519MlKem768SharedBytes ⋆ region pubPtr bsslMlKemPubBytes ⋆
            Eq (ent64.At entPtr) ⋆ R) m1 := by fperm hm1
        rw [← hpeerAt] at h1; fperm h1
      dsimp only [wpRoInd, vals, Arg.val]
      exact hPost m1 hm1_re hd1
    | some t =>
      obtain ⟨mat, hexpMat⟩ := hExpPre t hdec
      refine ⟨mat, hexpMat, fun m1 hm1 hd1 => ?_⟩
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
        exact hp) ?_
      refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
      have hPubMatch : MlKemPubMatchesEk peerEk t (peerEk.drop mlkem768DkPkeBytes)
          (sha3_256 peerEk) mat := ⟨hpekL, hdec, rfl, rfl, hexpMat⟩
      -- Step 2: X25519(out_shared64 + 32, ent64 + 32, peer_share + 1184)
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      rw [hspShare, hspShared, hentAt] at hm1
      let RestX : Mem 64 → Prop :=
        Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆ Eq (peerXPub.At (peerPtr + 1184#64)) ⋆
        region outSharedPtr mlkemSharedSecretBytes ⋆ region outSharePtr mlkem768CtBytes ⋆
        region (outSharePtr + 1088#64) 32 ⋆
        MlKemPubMem pubPtr t (peerEk.drop mlkem768DkPkeBytes) (sha3_256 peerEk) mat ⋆
        Eq (peerEk.At peerPtr) ⋆ Eq ((ent64.take 32).At entPtr) ⋆ R
      let RestX2 : Mem 64 → Prop :=
        region outSharedPtr mlkemSharedSecretBytes ⋆ region outSharePtr mlkem768CtBytes ⋆
        region (outSharePtr + 1088#64) 32 ⋆
        MlKemPubMem pubPtr t (peerEk.drop mlkem768DkPkeBytes) (sha3_256 peerEk) mat ⋆
        Eq (peerEk.At peerPtr) ⋆ Eq ((ent64.take 32).At entPtr) ⋆ R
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
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hent2L (p := entPtr + 32#64)
      obtain ⟨pp, hppL, hvalP, hppEq⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hpxL (p := peerPtr + 1184#64)
      have hm1_xpre : (array64 (outSharedPtr + 32#64) out0 ⋆ array64 (entPtr + 32#64) ss ⋆
          array64 (peerPtr + 1184#64) pp ⋆ (fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅)) m1 := by
        have h1 : ((Eq (out0Bs.At (outSharedPtr + 32#64)) ⋆
            Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆
            Eq (peerXPub.At (peerPtr + 1184#64))) ⋆ RestX2) m1 := by
          dsimp only [RestX, RestX2] at hm1_o0 ⊢; fperm hm1_o0
        have h2 := sep_inter_empty_split h1 hd1
        have h3 := sep_mono (fun _ h => h.1) h2
        rw [hout0Eq, hssEq, hppEq] at h3; fperm h3
      refine wpRoInd_call_m hX25519 ⟨ss, pp, out0, fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅,
        hssL, hppL, hout0L,
        by dsimp only [Arg.val]
           rw [show (32 : BitVec 64) = 32#64 from rfl, show (1184 : BitVec 64) = 1184#64 from rfl]
           fperm hm1_xpre,
        fun rc shWs m2 hshWL hshVal _ hrc hrc1 hrc0 hm2 => ?_⟩
      dsimp only [Arg.val] at hm2
      rw [show (32 : BitVec 64) = 32#64 from rfl, show (1184 : BitVec 64) = 1184#64 from rfl] at hm2
      let shBs := bytes64 shWs
      have hshBsL : shBs.length = 32 := by rw [bytes64_length, hshWL]
      have hshBsAt : array64 (outSharedPtr + 32#64) shWs = Eq (shBs.At (outSharedPtr + 32#64)) :=
        Curve25519.array64_eq_bytes_pred (outSharedPtr + 32#64) shWs (by omega)
      rw [hshBsAt, ← hssEq, ← hppEq] at hm2
      have hshEq : shBs = X25519.x25519Spec (ent64.drop 32) peerXPub := by
        apply Native.encodeBytes_injective; unfold Native.encodeBytes
        rw [hshBsL, X25519.x25519Spec_length, FiatCrypto.Kit.littleEndian_bytes64, hshVal,
          hvalS, hvalP, X25519.x25519Spec, X25519.littleEndian_encodeUCoordinate,
          Nat.mod_eq_of_lt (X25519.x25519Nat_lt _ _)]
      -- Recover m2.inter ro.mem = ∅
      have hm2_join : (Eq (shBs.At (outSharedPtr + 32#64)) ⋆
          (fun mf => RestX mf ∧ mf.inter ro.mem = ∅)) m2 := by
        have hd_ent : ((ent64.drop 32).At (entPtr + 32#64)).inter ro.mem = ∅ := by
          have h1 := sep_inter_empty_split (P := Eq ((ent64.drop 32).At (entPtr + 32#64)))
            (Q := region (outSharedPtr + 32#64) 32 ⋆ Eq (peerXPub.At (peerPtr + 1184#64)) ⋆ RestX2)
            (by dsimp only [RestX, RestX2] at hm1_rx ⊢; fperm hm1_rx) hd1
          rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
        have hd_px : (peerXPub.At (peerPtr + 1184#64)).inter ro.mem = ∅ := by
          have h1 := sep_inter_empty_split (P := Eq (peerXPub.At (peerPtr + 1184#64)))
            (Q := region (outSharedPtr + 32#64) 32 ⋆ Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆
              RestX2)
            (by dsimp only [RestX, RestX2] at hm1_rx ⊢; fperm hm1_rx) hd1
          rw [sep_iff] at h1; obtain ⟨_, _, _, _, ⟨rfl, hd⟩, _⟩ := h1; exact hd
        have h1 : (((Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆
            Eq (peerXPub.At (peerPtr + 1184#64))) ⋆ (fun mf => RestX2 mf ∧ mf.inter ro.mem = ∅)) ⋆
            Eq (shBs.At (outSharedPtr + 32#64))) m2 := by fperm hm2
        have hrep : ∀ mf, ((Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆
            Eq (peerXPub.At (peerPtr + 1184#64))) ⋆ (fun mr => RestX2 mr ∧
              mr.inter ro.mem = ∅)) mf →
            RestX mf ∧ mf.inter ro.mem = ∅ := by
          intro mf hmf
          have h2 := sep_mono
            (P := Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆ Eq (peerXPub.At (peerPtr + 1184#64)))
            (P' := fun mx => (Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆
              Eq (peerXPub.At (peerPtr + 1184#64))) mx ∧ mx.inter ro.mem = ∅)
            (fun mx h => sep_inter_empty_join (sep_mono
              (fun _ ha => ⟨ha, by subst ha; exact hd_ent⟩)
              (sep_mono_r (fun _ hb => ⟨hb, by subst hb; exact hd_px⟩) h))) hmf
          obtain ⟨hp, hd⟩ := sep_inter_empty_join h2
          exact ⟨by dsimp only [RestX, RestX2] at hp ⊢; fperm hp, hd⟩
        have h3 := sep_mono hrep h1; fperm h3
      obtain ⟨hm2_p, hd2⟩ := mlkem_region_update_inter hm1_rx hd1
        (fun _ (h : Eq (shBs.At (outSharedPtr + 32#64)) _) => ⟨_, hshBsL, h.symm⟩) hm2_join
      -- Branch on rc != 1#64
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      have hshValEq : Native.littleEndian shBs = limbsVal shWs := by
        dsimp only [shBs]; exact FiatCrypto.Kit.littleEndian_bytes64 shWs
      rcases hrc with rfl | rfl
      · -- rc = 0#64: low-order X25519 -> memzero(out_shared64, 64), return 0
        refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
        have hlim0 : limbsVal shWs = 0 := hrc0.mp rfl
        have hall0 : shBs.all (· == 0) = true :=
          (all_zero_iff_littleEndian_zero shBs).mpr (by rw [hshValEq, hlim0])
        have hecdhNone : mlkemX25519Ecdh (ent64.drop 32) peerXPub = none := by
          unfold mlkemX25519Ecdh; simp [hent2L, hpxL, ← hshEq, hall0]
        have hencNone : x25519MlKem768Encaps mlkemX25519PubFromPriv mlkemX25519Ecdh
            peerShare (ent64.take 32) (ent64.drop 32) = none := by
          unfold x25519MlKem768Encaps
          have hent2L' : (ent64.drop 32).length = x25519KeyBytes := hent2L
          simp only [hpeerL, hent2L', bne_self_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte]
          rw [show peerShare.drop mlkem768EkBytes = peerXPub from rfl, hecdhNone]
          cases mlkem768EncapsInternal (peerShare.take mlkem768EkBytes) (ent64.take 32) <;> rfl
        rw [hencNone] at hPost; dsimp only at hPost
        let RestFail : Mem 64 → Prop :=
          region outSharePtr x25519MlKem768ServerShareBytes ⋆ region pubPtr bsslMlKemPubBytes ⋆
          Eq (peerShare.At peerPtr) ⋆ Eq (ent64.At entPtr) ⋆ R
        have hm2_fail : (region outSharedPtr 64 ⋆ RestFail) m2 := by
          have h1 : (Eq (shBs.At (outSharedPtr + 32#64)) ⋆
              region outSharedPtr mlkemSharedSecretBytes ⋆
              MlKemPubMem pubPtr t (peerEk.drop mlkem768DkPkeBytes) (sha3_256 peerEk) mat ⋆
              (region outSharePtr mlkem768CtBytes ⋆ region (outSharePtr + 1088#64) 32) ⋆
              (Eq (peerEk.At peerPtr) ⋆ Eq (peerXPub.At (peerPtr + 1184#64))) ⋆
              (Eq ((ent64.take 32).At entPtr) ⋆ Eq ((ent64.drop 32).At (entPtr + 32#64))) ⋆ R) m2 :=
                by
            dsimp only [RestX] at hm2_p; fperm hm2_p
          rw [← hspShare, ← hpeerAt, ← hentAt] at h1
          have ha := sep_mono (fun _ (h : Eq (shBs.At (outSharedPtr + 32#64)) _) =>
            show region (outSharedPtr + 32#64) 32 _ from ⟨shBs, hshBsL, h.symm⟩) (by fperm h1)
          have hb := sep_mono (fun _ h => pubMem_to_region6208 hPubMatch h) (by fperm ha)
          have h2 : ((region outSharedPtr mlkemSharedSecretBytes ⋆
              region (outSharedPtr + 32#64) 32) ⋆ RestFail) m2 := by
            dsimp only [RestFail]; fperm hb
          rw [← hspShared] at h2; exact h2
        refine wpRoInd_call_m hZero ⟨fun mf => RestFail mf ∧ mf.inter ro.mem = ∅,
          sep_mono (fun _ h => h.1) (sep_inter_empty_split hm2_fail hd2), fun m3 hm3 => ?_⟩
        obtain ⟨hm3_p, hd3⟩ := region_to_At_preserve_inter hm2_fail hd2
          (by rw [List.length_replicate]; rfl :
            (List.replicate (64 : BitVec 64).toNat (0 : UInt8)).length = 64) hm3
        have hm3_reg : (region outSharedPtr x25519MlKem768SharedBytes ⋆ RestFail) m3 :=
          sep_mono (fun _
              (h : Eq ((List.replicate (64 : BitVec 64).toNat (0 : UInt8)).At outSharedPtr) _) =>
            show region outSharedPtr x25519MlKem768SharedBytes _ from
              ⟨List.replicate 64 0, List.length_replicate, h.symm⟩) hm3_p
        dsimp only [wpRoInd, vals, Arg.val]
        exact hPost m3 (by dsimp only [RestFail] at hm3_reg; fperm hm3_reg) hd3
      · -- rc = 1#64: valid X25519 -> bssl_mlkem768_encap_entropy -> X25519_public_from_private
        refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; cases ht) (fun _ => ?_)
        have hlimNe : limbsVal shWs ≠ 0 := hrc1.mp rfl
        have hallF : shBs.all (· == 0) = false := by
          cases hc : shBs.all (· == 0)
          · rfl
          · exact False.elim (hlimNe (by
              rw [← hshValEq]; exact (all_zero_iff_littleEndian_zero shBs).mp hc))
        have hecdhSome : mlkemX25519Ecdh (ent64.drop 32) peerXPub = some shBs := by
          unfold mlkemX25519Ecdh; simp [hent2L, hpxL, ← hshEq, hallF]
        -- Show mlkem768EncapsInternal peerEk (ent64.take 32) = some (ct, kemSs)
        obtain ⟨matA, hexpA, _, _⟩ := (expandMatrixA_iff_expandMatrixABssl _).2 mat hexpMat
        have hkemEx : ∃ ct kemSs, ct.length = 1088 ∧ kemSs.length = 32 ∧
            mlkem768EncapsInternal peerEk (ent64.take 32) = some (ct, kemSs) := by
          unfold mlkem768EncapsInternal kpkeEncrypt
          simp only [hpekL, hent1L, sha3_512_len, List.length_drop, bne_self_eq_false,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, hdec]
          rw [hexpA]
          refine ⟨_, _, ?_, ?_, rfl⟩
          · dsimp only [mlkemDv]
            rw [List.length_append, byteEncode_len 4 _ (by decide)]
            unfold vecByteEncode mlkemDu mlkemK
            rw [show List.range 3 = [0, 1, 2] from rfl]
            simp [byteEncode_len 10 _ (by decide)]
          · rw [List.length_take, sha3_512_len]; rfl
        obtain ⟨ct, kemSs, hctL, hkemSsL, hkemSome⟩ := hkemEx
        -- Step 3: bssl_mlkem768_encap_entropy(outSharePtr, outSharedPtr, pubPtr, entPtr)
        refine wpRoInd_call_m hEncap ?_
        dsimp only [bsslMlkem768EncapEntropySpec, vals, Arg.val]
        have hencCond : ¬ (outSharePtr = 0#64 ∨ outSharedPtr = 0#64 ∨ pubPtr = 0#64 ∨ entPtr =
          0#64) := by
          simp [hne1, hne2, hne3, hne5]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hencCond)]
        refine ⟨peerEk, ent64.take 32, ct, kemSs, t, peerEk.drop mlkem768DkPkeBytes,
          sha3_256 peerEk,
          mat, Eq (shBs.At (outSharedPtr + 32#64)) ⋆ region (outSharePtr + 1088#64) 32 ⋆
            Eq ((ent64.drop 32).At (entPtr + 32#64)) ⋆ Eq (peerXPub.At (peerPtr + 1184#64)) ⋆
            Eq (peerEk.At peerPtr) ⋆ R,
          hPubMatch, hent1L, hkemSome, hro, hd2,
          by dsimp only [RestX] at hm2_p; fperm hm2_p, fun m3 hm3 hd3 => ?_⟩
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i32]
          exact hp) ?_
        refine mlkem_wp_jnz (fun _ => ?_) (fun hf => by dsimp only [Arg.val] at hf; cases hf)
        -- Step 4: X25519_public_from_private(outSharePtr + 1088, entPtr + 32)
        let RestP2 : Mem 64 → Prop :=
          Eq (ct.At outSharePtr) ⋆ Eq (kemSs.At outSharedPtr) ⋆
            Eq (shBs.At (outSharedPtr + 32#64)) ⋆
          MlKemPubMem pubPtr t (peerEk.drop mlkem768DkPkeBytes) (sha3_256 peerEk) mat ⋆
          Eq ((ent64.take 32).At entPtr) ⋆ Eq (peerXPub.At (peerPtr + 1184#64)) ⋆
          Eq (peerEk.At peerPtr) ⋆ R
        refine wpRoInd_x25519_pub_step (RestP2 := RestP2) hXPub hent2L
          (by dsimp only [RestP2]; fperm hm3) hd3 fun m4 hm4_p hd4 => ?_
        have hxPubL : (mlkemX25519PubFromPriv (ent64.drop 32)).length = 32 := by
          unfold mlkemX25519PubFromPriv; exact X25519.encodeUCoordinate_length _
        -- Match x25519MlKem768Encaps = some (ct ++ xPub, kemSs ++ shBs)
        have hencSome : x25519MlKem768Encaps mlkemX25519PubFromPriv mlkemX25519Ecdh
            peerShare (ent64.take 32) (ent64.drop 32) =
            some (ct ++ mlkemX25519PubFromPriv (ent64.drop 32), kemSs ++ shBs) := by
          unfold x25519MlKem768Encaps
          have hent2L' : (ent64.drop 32).length = x25519KeyBytes := hent2L
          simp only [hpeerL, hent2L', bne_self_eq_false, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte]
          rw [show peerShare.take mlkem768EkBytes = peerEk from rfl,
            show peerShare.drop mlkem768EkBytes = peerXPub from rfl, hkemSome, hecdhSome]
          simp [hxPubL, hshBsL, x25519KeyBytes]
        rw [hencSome] at hPost; dsimp only at hPost
        have hshareAt := Mem.At_append_sep ct (mlkemX25519PubFromPriv (ent64.drop 32)) outSharePtr
          (by rw [hctL, hxPubL]; decide)
        rw [hctL] at hshareAt
        have hsharedAt :=
          Mem.At_append_sep kemSs shBs outSharedPtr (by rw [hkemSsL, hshBsL]; decide)
        rw [hkemSsL] at hsharedAt
        have hm4_fin : (Eq ((ct ++ mlkemX25519PubFromPriv (ent64.drop 32)).At outSharePtr) ⋆
            Eq ((kemSs ++ shBs).At outSharedPtr) ⋆ region pubPtr bsslMlKemPubBytes ⋆
            Eq (peerShare.At peerPtr) ⋆ Eq (ent64.At entPtr) ⋆ R) m4 := by
          have h1 : (MlKemPubMem pubPtr t (peerEk.drop mlkem768DkPkeBytes) (sha3_256 peerEk) mat ⋆
              (Eq (ct.At outSharePtr) ⋆
                Eq ((mlkemX25519PubFromPriv (ent64.drop 32)).At (outSharePtr + 1088#64))) ⋆
              (Eq (kemSs.At outSharedPtr) ⋆ Eq (shBs.At (outSharedPtr + 32#64))) ⋆
              (Eq (peerEk.At peerPtr) ⋆ Eq (peerXPub.At (peerPtr + 1184#64))) ⋆
              (Eq ((ent64.take 32).At entPtr) ⋆ Eq ((ent64.drop 32).At (entPtr + 32#64))) ⋆ R) m4 :=
                by
            dsimp only [RestP2] at hm4_p; fperm hm4_p
          rw [← hshareAt, ← hsharedAt, ← hpeerAt, ← hentAt] at h1
          have h2 := sep_mono (fun _ h => pubMem_to_region6208 hPubMatch h)
            (by fperm h1 :
              (MlKemPubMem pubPtr t (peerEk.drop mlkem768DkPkeBytes) (sha3_256 peerEk) mat ⋆
              (Eq ((ct ++ mlkemX25519PubFromPriv (ent64.drop 32)).At outSharePtr) ⋆
                Eq ((kemSs ++ shBs).At outSharedPtr) ⋆ Eq (peerShare.At peerPtr) ⋆
                Eq (ent64.At entPtr) ⋆ R)) m4)
          fperm h2
        dsimp only [wpRoInd, vals, Arg.val]
        exact hPost m4 hm4_fin hd4

#assert_std3 bssl_x25519_mlkem768_encap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
