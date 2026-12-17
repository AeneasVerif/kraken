/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_pkcs1_mgf1`

Proves `bssl_pkcs1_mgf1_wp` against `bsslPkcs1Mgf1Spec ro`: validates hash algorithm and pointers,
runs the RFC 8017 Appendix B.2.1 counter-mode hash loop over stack `ctx[208]`, `counter[4]`, and
`digest[64]`, scrubs `digest[64]`, and matches `Ref.RsaPss.mgf1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem mgf1_digest_len (alg : RsaHashAlg) (bs : List UInt8) :
    (rsaHashDigest alg bs).length = alg.digestLen := by
  cases alg with
  | sha256 => rfl
  | sha384 => exact LeanQbe.T.Examples.Crypto.Sha384.Spec.sha384_length bs
  | sha512 => exact LeanQbe.T.Examples.Crypto.Sha512.Spec.sha512_length bs

private theorem mgf1_alg_len_bounds (alg : RsaHashAlg) :
    32 ≤ alg.digestLen ∧ alg.digestLen ≤ 64 := by
  cases alg <;> decide

private theorem mgf1Aux_len (h : List UInt8 → List UInt8) (hLen : Nat)
    (hL : ∀ xs, (h xs).length = hLen) (seed : List UInt8) :
    ∀ n start, (mgf1Aux h seed n start).length = n * hLen
  | 0, _ => by simp [mgf1Aux]
  | n + 1, start => by
    simp only [mgf1Aux, List.length_append, hL, mgf1Aux_len h hLen hL seed n (start + 1)]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem mgf1Aux_add (h : List UInt8 → List UInt8) (seed : List UInt8) :
    ∀ a b start,
      mgf1Aux h seed (a + b) start = mgf1Aux h seed a start ++ mgf1Aux h seed b (start + a)
  | 0, b, start => by simp [mgf1Aux]
  | a + 1, b, start => by
    rw [Nat.succ_add]
    simp only [mgf1Aux, mgf1Aux_add h seed a b (start + 1), List.append_assoc,
      show start + 1 + a = start + (a + 1) by omega]

private theorem mgf1_len (h : List UInt8 → List UInt8) (hLen : Nat)
    (hL : ∀ xs, (h xs).length = hLen) (hPos : 0 < hLen) (seed : List UInt8) (maskLen : Nat) :
    (mgf1 h hLen seed maskLen).length = maskLen := by
  dsimp only [mgf1]
  by_cases hm0 : maskLen = 0
  · subst hm0; simp
  · have hcond : (hLen == 0 || maskLen == 0) = false := by
      simp [show hLen ≠ 0 by omega, hm0]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.length_take_of_le]
    rw [mgf1Aux_len h hLen hL]
    have hdiv := Nat.div_add_mod (maskLen + hLen - 1) hLen
    have hmod := Nat.mod_lt (maskLen + hLen - 1) hPos
    rw [Nat.mul_comm] at hdiv; omega

private theorem mgf1_step_full (h : List UInt8 → List UInt8) (hLen : Nat)
    (hL : ∀ xs, (h xs).length = hLen) (hPos : 0 < hLen) (seed : List UInt8)
    (maskLen c : Nat) (hle : c * hLen + hLen ≤ maskLen) :
    (mgf1 h hLen seed maskLen).take (c * hLen + hLen) =
      (mgf1 h hLen seed maskLen).take (c * hLen) ++ h (seed ++ encodeU32BE c) := by
  dsimp only [mgf1]
  have hcond : (hLen == 0 || maskLen == 0) = false := by
    simp [show hLen ≠ 0 by omega, show maskLen ≠ 0 by omega]
  rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
  let blocks := (maskLen + hLen - 1) / hLen
  have hcb : c + 1 ≤ blocks := by
    dsimp only [blocks]
    have h1 : (c + 1) * hLen ≤ maskLen + hLen - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact (Nat.le_div_iff_mul_le hPos).mpr h1
  have hsp : blocks = c + (1 + (blocks - c - 1)) := by omega
  have haux : mgf1Aux h seed blocks 0 =
      mgf1Aux h seed c 0 ++ h (seed ++ encodeU32BE c) ++
        mgf1Aux h seed (blocks - c - 1) (c + 1) := by
    conv => lhs; rw [hsp]
    rw [mgf1Aux_add, mgf1Aux_add, Nat.zero_add]
    simp only [mgf1Aux, List.append_nil, List.append_assoc]
  have hlPre : (mgf1Aux h seed c 0).length = c * hLen := mgf1Aux_len h hLen hL seed c 0
  have hlBlk : (h (seed ++ encodeU32BE c)).length = hLen := hL _
  rw [List.take_take, List.take_take, Nat.min_eq_left hle,
    Nat.min_eq_left (by omega : c * hLen ≤ maskLen), haux]
  have ht1 : (mgf1Aux h seed c 0 ++ h (seed ++ encodeU32BE c) ++
      mgf1Aux h seed (blocks - c - 1) (c + 1)).take (c * hLen + hLen) =
      mgf1Aux h seed c 0 ++ h (seed ++ encodeU32BE c) := by
    rw [← hlPre, ← hlBlk, ← List.length_append, List.take_left]
  have ht2 : (mgf1Aux h seed c 0 ++ h (seed ++ encodeU32BE c) ++
      mgf1Aux h seed (blocks - c - 1) (c + 1)).take (c * hLen) =
      mgf1Aux h seed c 0 := by
    rw [List.append_assoc, ← hlPre, List.take_left]
  rw [ht1, ht2]

private theorem mgf1_step_partial (h : List UInt8 → List UInt8) (hLen : Nat)
    (hL : ∀ xs, (h xs).length = hLen) (hPos : 0 < hLen) (seed : List UInt8)
    (maskLen c : Nat) (hlt1 : c * hLen < maskLen) (hlt2 : maskLen < c * hLen + hLen) :
    mgf1 h hLen seed maskLen =
      (mgf1 h hLen seed maskLen).take (c * hLen) ++
        (h (seed ++ encodeU32BE c)).take (maskLen - c * hLen) := by
  dsimp only [mgf1]
  have hcond : (hLen == 0 || maskLen == 0) = false := by
    simp [show hLen ≠ 0 by omega, show maskLen ≠ 0 by omega]
  rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
  let blocks := (maskLen + hLen - 1) / hLen
  have hcb : c + 1 = blocks := by
    dsimp only [blocks]
    have hlo : (c + 1) * hLen ≤ maskLen + hLen - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hhi : maskLen + hLen - 1 < (c + 2) * hLen := by rw [Nat.add_mul]; omega
    have h1 := (Nat.le_div_iff_mul_le hPos).mpr hlo
    have h2 := (Nat.div_lt_iff_lt_mul hPos).mpr hhi
    omega
  have haux : mgf1Aux h seed blocks 0 =
      mgf1Aux h seed c 0 ++ h (seed ++ encodeU32BE c) := by
    rw [← hcb, mgf1Aux_add, Nat.zero_add]; simp [mgf1Aux]
  have hlPre : (mgf1Aux h seed c 0).length = c * hLen := mgf1Aux_len h hLen hL seed c 0
  rw [List.take_take, Nat.min_eq_left (by omega : c * hLen ≤ maskLen), haux, List.take_append,
    hlPre, List.take_of_length_le (by omega : (mgf1Aux h seed c 0).length ≤ maskLen),
    ← hlPre, List.take_left]

private theorem u8_byte_shift32 (ctr : BitVec 32) (sh : Nat) :
    UInt8.ofBitVec (BitVec.setWidth 8 ((ctr >>> sh) &&& 255#32)) =
      UInt8.ofNat ((ctr.toNat / 2 ^ sh) % 256) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 8 ((ctr >>> sh) &&& 255#32)).toNat = ((ctr.toNat / 2 ^ sh) % 256) % 256
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (255#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_mod]

private theorem encodeU32BE_of_bv32 (ctr : BitVec 32) :
    [ UInt8.ofBitVec (BitVec.setWidth 8 ((ctr >>> 24) &&& 255#32))
    , UInt8.ofBitVec (BitVec.setWidth 8 ((ctr >>> 16) &&& 255#32))
    , UInt8.ofBitVec (BitVec.setWidth 8 ((ctr >>> 8) &&& 255#32))
    , UInt8.ofBitVec (BitVec.setWidth 8 (ctr &&& 255#32)) ] = encodeU32BE ctr.toNat := by
  have h0 := u8_byte_shift32 ctr 24
  have h1 := u8_byte_shift32 ctr 16
  have h2 := u8_byte_shift32 ctr 8
  have h3 := u8_byte_shift32 ctr 0
  simp only [Nat.pow_zero, Nat.div_one, BitVec.ushiftRight_zero] at h3
  rw [h0, h1, h2, h3]; rfl

private theorem mgf1_frame_extend {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (h : DigestFrameBytesReadable R p bs) : DigestFrameBytesReadable (P ⋆ R) p bs := by
  intro mr hmr
  rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, hR⟩
  obtain ⟨R', hm2⟩ := h m2 hR
  exact ⟨R' ⋆ Eq m1, by
    have h1 : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
    fperm h1⟩

private theorem mgf1_sep_subst_eq_l {P Q : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ P) m1) (h0 : Q m0) : (Q ⋆ P) m1 := by
  rcases sep_iff.mp h1 with ⟨_, mP, hu, hd, rfl, hP⟩
  exact sep_iff.mpr ⟨m0, mP, hu, hd, h0, hP⟩

private theorem mgf1_reclaim3 {ctxPtr ctrPtr digPtr : BitVec 64} {P : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (region digPtr 64 ⋆ region ctrPtr 4 ⋆ region ctxPtr 208 ⋆ P) m') :
    ∃ mD mC mOut,
      (Eq mD ⋆ region digPtr 64) m' ∧
      (Eq mC ⋆ region ctrPtr 4) mD ∧
      (Eq mOut ⋆ region ctxPtr 208) mC ∧
      P mOut := by
  rcases sep_iff.mp (by fperm hm' :
    ((region ctrPtr 4 ⋆ region ctxPtr 208 ⋆ P) ⋆ region digPtr 64) m') with
    ⟨mD, mDig, huD, hdD, hmD, hDig⟩
  rcases sep_iff.mp (by fperm hmD :
    ((region ctxPtr 208 ⋆ P) ⋆ region ctrPtr 4) mD) with
    ⟨mC, mCtr, huC, hdC, hmC, hCtr⟩
  rcases sep_iff.mp (by fperm hmC : (P ⋆ region ctxPtr 208) mC) with
    ⟨mOut, mCtx, huX, hdX, hmOut, hCtx⟩
  exact ⟨mD, mC, mOut,
    sep_iff.mpr ⟨mD, mDig, huD, hdD, rfl, hDig⟩,
    sep_iff.mpr ⟨mC, mCtr, huC, hdC, rfl, hCtr⟩,
    sep_iff.mpr ⟨mOut, mCtx, huX, hdX, rfl, hCtx⟩,
    hmOut⟩

private theorem pk4_eq_encodeU32BE {bs0 pk0 pk1 pk2 pk3 : List UInt8} (ctr : BitVec 32)
    (hl0 : bs0.length = 4)
    (h0 : pk0 = Int.toBytes 1 (BitVec.setWidth 8 ((ctr >>> 24) &&& 255#32)).toInt ++ bs0.drop 1)
    (h1 : pk1 = pk0.take 1 ++ Int.toBytes 1 (BitVec.setWidth 8 ((ctr >>> 16) &&& 255#32)).toInt ++
      pk0.drop (1 + 1))
    (h2 : pk2 = pk1.take 2 ++ Int.toBytes 1 (BitVec.setWidth 8 ((ctr >>> 8) &&& 255#32)).toInt ++
      pk1.drop (2 + 1))
    (h3 : pk3 = pk2.take 3 ++ Int.toBytes 1 (BitVec.setWidth 8 (ctr &&& 255#32)).toInt ++
      pk2.drop (3 + 1)) :
    pk3 = encodeU32BE ctr.toNat := by
  rcases bs0 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> try (simp at hl0; done)
  subst h3 h2 h1 h0
  simp only [toBytes_1_bv8, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, List.cons_append, List.nil_append]
  have hof : ∀ x : BitVec 8, UInt8.ofNat x.toNat = UInt8.ofBitVec x := fun x => by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp
  simp only [hof]
  exact encodeU32BE_of_bv32 ctr

private theorem eq_At_nil_eq_emp (p : BitVec 64) : Eq (([] : List UInt8).At p) = emp := by
  funext m; rw [← region_zero (a := p)]
  exact propext ⟨fun h => ⟨[], rfl, h.symm⟩, fun ⟨bs, h0, hm⟩ =>
    hm.symm ▸ congrArg (·.At p) (List.eq_nil_of_length_eq_zero h0).symm⟩

private theorem mgf1_full_recombine {alg : RsaHashAlg} {outPtr ctxPtr ctrPtr digPtr pos : BitVec 64}
    {seedBs : List UInt8} {outLen rem ctr : Nat} {R : Mem 64 → Prop} {m8 : Mem 64}
    (houtLe : outLen ≤ 512) (hposMul : pos.toNat = ctr * alg.digestLen)
    (hposRem : pos.toNat + rem = outLen) (hfull : alg.digestLen ≤ rem)
    (hm8 : (Eq ((rsaHashDigest alg (seedBs ++ encodeU32BE ctr)).At (outPtr + pos)) ⋆
      region ctxPtr 208 ⋆
      Eq (((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take pos.toNat).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (pos.toNat + alg.digestLen)) (rem - alg.digestLen) ⋆
      region digPtr 64 ⋆ region ctrPtr 4 ⋆ R) m8) :
    (Eq (((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take
        (pos.toNat + alg.digestLen)).At outPtr) ⋆
      region (outPtr + BitVec.ofNat 64 (pos.toNat + alg.digestLen)) (rem - alg.digestLen) ⋆
      region ctxPtr 208 ⋆ region ctrPtr 4 ⋆ region digPtr 64 ⋆ R) m8 := by
  have hAlgB := mgf1_alg_len_bounds alg
  have htLen := mgf1_len (rsaHashDigest alg) alg.digestLen (mgf1_digest_len alg) (by omega)
    seedBs outLen
  have hposOfNat : BitVec.ofNat 64 pos.toNat = pos :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos.isLt])
  have hstep : (mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take
      (pos.toNat + alg.digestLen) =
      (mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take pos.toNat ++
        rsaHashDigest alg (seedBs ++ encodeU32BE ctr) := by
    rw [hposMul]
    exact mgf1_step_full (rsaHashDigest alg) alg.digestLen (mgf1_digest_len alg)
      (by omega) seedBs outLen ctr (by omega)
  have hptL : ((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take pos.toNat).length =
      pos.toNat := List.length_take_of_le (by omega)
  have hblkL := mgf1_digest_len alg (seedBs ++ encodeU32BE ctr)
  rw [hstep, Mem.At_append_sep _ _ outPtr (by omega), hptL, hposOfNat]
  fperm hm8

private theorem mgf1_partial_recombine {alg : RsaHashAlg}
    {outPtr ctxPtr ctrPtr digPtr pos : BitVec 64}
    {seedBs : List UInt8} {outLen rem ctr : Nat} {R : Mem 64 → Prop} {m9 : Mem 64}
    (houtLe : outLen ≤ 512) (hposMul : pos.toNat = ctr * alg.digestLen)
    (hposRem : pos.toNat + rem = outLen) (hremPos : 0 < rem) (hremLt : rem < alg.digestLen)
    (hm9 : (Eq (((rsaHashDigest alg (seedBs ++ encodeU32BE ctr)).take rem).At (outPtr + pos)) ⋆
      Eq ((rsaHashDigest alg (seedBs ++ encodeU32BE ctr)).At digPtr) ⋆
      region ctxPtr 208 ⋆
      Eq (((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take pos.toNat).At outPtr) ⋆
      region (digPtr + BitVec.ofNat 64 alg.digestLen) (64 - alg.digestLen) ⋆
      region ctrPtr 4 ⋆ R) m9) :
    (region digPtr 64 ⋆
      Eq ((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).At outPtr) ⋆
      region ctxPtr 208 ⋆ region ctrPtr 4 ⋆ R) m9 := by
  have hAlgB := mgf1_alg_len_bounds alg
  have htLen := mgf1_len (rsaHashDigest alg) alg.digestLen (mgf1_digest_len alg) (by omega)
    seedBs outLen
  have hblkL := mgf1_digest_len alg (seedBs ++ encodeU32BE ctr)
  have hposOfNat : BitVec.ofNat 64 pos.toNat = pos :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos.isLt])
  have hspDig : region digPtr 64 =
      (region digPtr alg.digestLen ⋆
       region (digPtr + BitVec.ofNat 64 alg.digestLen) (64 - alg.digestLen)) := by
    have h := region_split (a := digPtr) (n1 := alg.digestLen) (n2 := 64 - alg.digestLen) (by omega)
    rwa [show alg.digestLen + (64 - alg.digestLen) = 64 by omega] at h
  have hd1 := eq_At_to_region_sep (p := digPtr) (n := alg.digestLen) hblkL (by fperm hm9)
  have hstep : mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen =
      (mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take pos.toNat ++
        (rsaHashDigest alg (seedBs ++ encodeU32BE ctr)).take rem := by
    rw [hposMul, show rem = outLen - ctr * alg.digestLen by omega]
    exact mgf1_step_partial (rsaHashDigest alg) alg.digestLen (mgf1_digest_len alg)
      (by omega) seedBs outLen ctr (by omega) (by omega)
  have hptL : ((mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen).take pos.toNat).length =
      pos.toNat := List.length_take_of_le (by omega)
  have hbtL : ((rsaHashDigest alg (seedBs ++ encodeU32BE ctr)).take rem).length = rem :=
    List.length_take_of_le (by omega)
  rw [hspDig, hstep, Mem.At_append_sep _ _ outPtr (by omega), hptL, hposOfNat]
  fperm hd1

private theorem mgf1_null_bad_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hLen : Γ.Has "bssl_rsa_hash_len" bsslRsaHashLenSpec)
    {outPtr outLen seedPtr seedLen : BitVec 64} {hashId : BitVec 32} {alg : RsaHashAlg}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) = some alg)
    (hbad : (outLen ≠ 0#64 ∧ outPtr = 0#64) ∨ (seedLen ≠ 0#64 ∧ seedPtr = 0#64))
    (hQ : Q (0#32, ()) m) :
    Func.wpRoInd ro Γ Ψ bssl_pkcs1_mgf1_body (outPtr, outLen, seedPtr, seedLen, hashId, ())
      m Q X := by
  unfold Func.wpRoInd bssl_pkcs1_mgf1_body
  have hAlgB := mgf1_alg_len_bounds alg
  have hmdNe0 : BitVec.ofNat 64 alg.digestLen ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    change alg.digestLen = 0 at this; omega
  refine rsa_wpRoInd_call_has (hint := .auto) hLen
    (fun r m1 => r.1 = BitVec.ofNat 64 alg.digestLen ∧ m = m1)
    (by dsimp only [bsslRsaHashLenSpec, vals, Arg.val]; rw [hAlg]; exact ⟨rfl, rfl⟩)
    fun ⟨mdLen, ⟨⟩⟩ m1 ⟨hmd, hm1⟩ => by
      subst hmd; cases hm1
      by_cases hbo : outLen ≠ 0#64 ∧ outPtr = 0#64
      · rcases hbo with ⟨hoNe, rfl⟩
        have hoPos : 0 < outLen.toNat := by
          have : outLen.toNat ≠ 0 := fun h => hoNe (BitVec.eq_of_toNat_eq h); omega
        sym => fsteps_nogrp
      · have hbs : seedLen ≠ 0#64 ∧ seedPtr = 0#64 := hbad.resolve_left hbo
        rcases hbs with ⟨hsNe, rfl⟩
        have hsPos : 0 < seedLen.toNat := by
          have : seedLen.toNat ≠ 0 := fun h => hsNe (BitVec.eq_of_toNat_eq h); omega
        by_cases ho0 : outLen = 0#64
        · subst ho0; sym => fsteps_nogrp
        · have hoPos : 0 < outLen.toNat := by
            have : outLen.toNat ≠ 0 := fun h => ho0 (BitVec.eq_of_toNat_eq h); omega
          have hopNe : outPtr ≠ 0#64 := fun h => hbo ⟨ho0, h⟩
          sym => fsteps_nogrp

/-- FrameCalc V2.9 WP proof for `bssl_pkcs1_mgf1`. -/
public theorem bssl_pkcs1_mgf1_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLen : Γ.Has "bssl_rsa_hash_len" bsslRsaHashLenSpec)
    (hHInit : Γ.Has "rsa_hash_init" rsaHashInitSpec)
    (hHUpd : Γ.Has "rsa_hash_update" (rsaHashUpdateSpec ro))
    (hHFin : Γ.Has "rsa_hash_final" rsaHashFinalSpec)
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslPkcs1Mgf1Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_pkcs1_mgf1_body a m Q X := by
  rintro ⟨outPtr, outLen, seedPtr, seedLen, hashId, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_pkcs1_mgf1_body
  dsimp only [bsslPkcs1Mgf1Spec] at hspec
  cases hAlg : RsaHashAlg.ofId? (UInt32.ofBitVec hashId) with
  | none =>
    rw [hAlg] at hspec; dsimp only at hspec
    refine rsa_wpRoInd_call_has (hint := .auto) hLen (fun r m1 => r.1 = 0#64 ∧ m = m1)
      (by dsimp only [bsslRsaHashLenSpec, vals, Arg.val]; rw [hAlg]; exact ⟨rfl, rfl⟩)
      fun ⟨mdLen, ⟨⟩⟩ m1 ⟨hmd, hm1⟩ => by
        subst hmd; cases hm1; sym => fsteps_nogrp
  | some alg =>
    rw [hAlg] at hspec; dsimp only at hspec
    by_cases hbad : (outLen ≠ 0#64 ∧ outPtr = 0#64) ∨ (seedLen ≠ 0#64 ∧ seedPtr = 0#64)
    · rw [ite_eq_left hbad] at hspec
      exact mgf1_null_bad_wp hLen hAlg hbad hspec
    rw [ite_eq_right hbad] at hspec
    rcases hspec with ⟨seedBs, R, hseedL, houtLe, hseedMax, hmOut, hseedRead, _, hQ⟩
    have hAlgB := mgf1_alg_len_bounds alg
    have hmdNe0 : BitVec.ofNat 64 alg.digestLen ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      change alg.digestLen = 0 at this; omega
    have hmdToNat : (BitVec.ofNat 64 alg.digestLen).toNat = alg.digestLen := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine rsa_wpRoInd_call_has (hint := .auto) hLen
      (fun r m1 => r.1 = BitVec.ofNat 64 alg.digestLen ∧ m = m1)
      (by dsimp only [bsslRsaHashLenSpec, vals, Arg.val]; rw [hAlg]; exact ⟨rfl, rfl⟩)
      fun ⟨mdLen, ⟨⟩⟩ m1 ⟨hmd, hm1⟩ => by
        subst hmd; cases hm1
        have hmaxB : rsaMaxBytes = 512 := rfl
        have houtLe512 : outLen.toNat ≤ 512 := by omega
        have hNotOut : ¬ (outLen ≠ 0#64 ∧ outPtr = 0#64) := fun h => hbad (Or.inl h)
        have hNotSeed : ¬ (seedLen ≠ 0#64 ∧ seedPtr = 0#64) := fun h => hbad (Or.inr h)
        sym => fstep; fstep; tactic =>
          -- Join 1: after (out_len > 0 && out == 0)
          refine rsa_wpRoInd_join_group (fun _ mj1 => m = mj1)
            (fun _ _ mj1 hmj1 => ?_)
            (fun J1 hJ1 => by
              by_cases ho0 : outLen = 0#64
              · subst ho0; sym => fsteps_nogrp; tactic => rfl
              · have hoPos : 0 < outLen.toNat := by
                  have : outLen.toNat ≠ 0 := fun h => ho0 (BitVec.eq_of_toNat_eq h); omega
                have hopNe : outPtr ≠ 0#64 := fun h => hNotOut ⟨ho0, h⟩
                sym => fsteps_nogrp; tactic => rfl)
          cases hmj1
          -- Join 2: after (seed_len > 0 && seed == 0)
          refine rsa_wpRoInd_join_group (fun _ mj2 => m = mj2)
            (fun _ _ mj2 hmj2 => ?_)
            (fun J2 hJ2 => by
              by_cases hs0 : seedLen = 0#64
              · subst hs0; sym => fsteps_nogrp; tactic => rfl
              · have hsPos : 0 < seedLen.toNat := by
                  have : seedLen.toNat ≠ 0 := fun h => hs0 (BitVec.eq_of_toNat_eq h); omega
                have hspNe : seedPtr ≠ 0#64 := fun h => hNotSeed ⟨hs0, h⟩
                sym => fsteps_nogrp; tactic => rfl)
          cases hmj2
          -- Allocate stack ctx[208], counter[4], digest[64] and stop at while (rem > 0)
          sym => fsteps_nogrp; tactic =>
              rename_i mDig pkDig _ hpkDigL hmDig
              have hexD : ∃ (mCtr : Mem 64) (digPtr : BitVec 64),
                  mCtr = _ ∧ digPtr = _ ∧ (Eq mCtr ⋆ bytes digPtr pkDig) mDig :=
                ⟨_, _, rfl, rfl, hmDig⟩
              rcases hexD with ⟨mCtr, digPtr, hmCtrEq, hdigEq, hmDig'⟩
              have hexC : ∃ (mCtx : Mem 64) (ctrPtr : BitVec 64) (pkCtr : List UInt8),
                  mCtx = _ ∧ ctrPtr = _ ∧ (Eq mCtx ⋆ bytes ctrPtr pkCtr) mCtr ∧
                    pkCtr.length = 4 :=
                ⟨_, _, _, rfl, rfl, by rw [hmCtrEq]; assumption, by simp [Int.toBytes_length]⟩
              rcases hexC with ⟨mCtx, ctrPtr, pkCtr, hmCtxEq, hctrEq, hmCtr', hpkCtrL⟩
              have hexX : ∃ (ctxPtr : BitVec 64) (pkCtx : List UInt8),
                  ctxPtr = _ ∧ (Eq m ⋆ bytes ctxPtr pkCtx) mCtx ∧ pkCtx.length = 208 :=
                ⟨_, _, rfl, by rw [hmCtxEq]; assumption, by omega⟩
              rcases hexX with ⟨ctxPtr, pkCtx, hctxEq, hmCtx', hpkCtxL⟩
              have hpkDig64 : pkDig.length = 64 := by omega
              have hmCtxR : (region ctxPtr 208 ⋆ Eq m) mCtx := by
                rw [bytes_eq_eq_At] at hmCtx'; exact eq_At_to_region_sep hpkCtxL (by fperm hmCtx')
              have hmCtrR : (region ctrPtr 4 ⋆ region ctxPtr 208 ⋆ Eq m) mCtr := by
                rw [bytes_eq_eq_At] at hmCtr'
                have h1 := eq_At_to_region_sep hpkCtrL (by fperm hmCtr')
                have h2 := mgf1_sep_subst_eq_l (by fperm h1) hmCtxR
                fperm h2
              have hmDigR : (region digPtr 64 ⋆ region ctrPtr 4 ⋆ region ctxPtr 208 ⋆
                  region outPtr outLen.toNat ⋆ R) mDig := by
                rw [bytes_eq_eq_At] at hmDig'
                have h1 := eq_At_to_region_sep hpkDig64 (by fperm hmDig')
                have h2 := mgf1_sep_subst_eq_l (by fperm h1) hmCtrR
                have h3 := mgf1_sep_subst_eq_l (by fperm h2 : (Eq m ⋆ _) mDig) hmOut
                fperm h3
              rw [← hdigEq, ← hctrEq, ← hctxEq]
              let target := mgf1 (rsaHashDigest alg) alg.digestLen seedBs outLen.toNat
              have htLen : target.length = outLen.toNat :=
                mgf1_len (rsaHashDigest alg) alg.digestLen (mgf1_digest_len alg)
                  (by omega) seedBs outLen.toNat
              have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
              -- Main while (rem > 0) loop
              let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun (pos, rem, ctr, ()) ml =>
                rem.toNat ≤ outLen.toNat ∧
                ctr.toNat ≤ 17 ∧
                (0 < rem.toNat → pos.toNat = ctr.toNat * alg.digestLen ∧
                  pos.toNat + rem.toNat = outLen.toNat) ∧
                (Eq ((target.take (outLen.toNat - rem.toNat)).At outPtr) ⋆
                 region (outPtr + BitVec.ofNat 64 (outLen.toNat - rem.toNat)) rem.toNat ⋆
                 region ctxPtr 208 ⋆ region ctrPtr 4 ⋆ region digPtr 64 ⋆ R) ml
              refine rsa_wpRoInd_loop_inv Inv (fun (_, rem, _, ()) _ => rem.toNat)
                (fun J hJ => hJ (0#64, outLen, 0#32, ()) mDig
                  ⟨Nat.le_refl _, by decide, fun _ => ⟨by simp, by simp⟩, by
                    simp only [Nat.sub_self, List.take_zero, BitVec.add_zero,
                      eq_At_nil_eq_emp, emp_sep]
                    fperm hmDigR⟩)
                (fun J (pos, rem, ctr, ()) ml ⟨hremLe, hctrLe, hposRel, hml⟩ ih => ?_)
              by_cases hremPos : 0 < rem.toNat
              · obtain ⟨hposMul, hposRem⟩ := hposRel hremPos
                have hctrLt17 : ctr.toNat < 17 := by
                  have h1 : ctr.toNat * 32 ≤ ctr.toNat * alg.digestLen :=
                    Nat.mul_le_mul_left _ hAlgB.1
                  omega
                have hctr1 : (ctr + (1 : BitVec 32)).toNat = ctr.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hwrEq : outLen.toNat - rem.toNat = pos.toNat := by omega
                have hposOfNat : BitVec.ofNat 64 pos.toNat = pos :=
                  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos.isLt])
                rw [hwrEq] at hml
                obtain ⟨ctrBs, hctrBsL, hmlCtr⟩ := region_to_eq_At (by fperm hml :
                  (region ctrPtr 4 ⋆ (Eq ((target.take pos.toNat).At outPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 pos.toNat) rem.toNat ⋆
                    region ctxPtr 208 ⋆ region digPtr 64 ⋆ R)) ml)
                clear hml
                dsimp only [Blocks.get]
                sym => fsteps_nogrp; tactic =>
                  rename_i _ pk0 hpk0 _ _ _ pk1 hpk1 _ _ _ pk2 hpk2 _ _ m4 pk3 hpk3 _ hm4
                  have hpk3Eq : pk3 = encodeU32BE ctr.toNat :=
                    pk4_eq_encodeU32BE ctr hctrBsL hpk0 hpk1 hpk2 hpk3
                  rw [hpk3Eq] at hm4
                  let Rctx : Mem 64 → Prop :=
                    Eq ((encodeU32BE ctr.toNat).At ctrPtr) ⋆
                    Eq ((target.take pos.toNat).At outPtr) ⋆
                    region (outPtr + BitVec.ofNat 64 pos.toNat) rem.toNat ⋆
                    region digPtr 64 ⋆ R
                  have hm4Ctx : (region ctxPtr 208 ⋆ Rctx) m4 := by
                    dsimp only [Rctx]; fperm hm4
                  -- 1. rsa_hash_init(hash_id, &ctx[0])
                  refine rsa_wpRoInd_call_has (hint := .auto) hHInit
                    (fun _ m5 => (RsaHashCtxMem alg [] ctxPtr ⋆ Rctx) m5)
                    (by
                      dsimp only [rsaHashInitSpec, vals, Arg.val, lift2]
                      rw [hAlg, hsext0, BitVec.add_zero]
                      exact ⟨Rctx, hm4Ctx, fun _ h => h⟩)
                    fun _ m5 hm5 => by
                      -- 2. rsa_hash_update(hash_id, &ctx[0], seed, seed_len)
                      sym => fsteps_nogrp; tactic =>
                        refine rsa_wpRoInd_call_has (hint := .auto) hHUpd
                          (fun _ m6 => (RsaHashCtxMem alg seedBs ctxPtr ⋆ Rctx) m6)
                          (by
                            dsimp only [rsaHashUpdateSpec, vals, Arg.val, lift2]
                            rw [hAlg, hsext0, BitVec.add_zero]; dsimp only
                            by_cases hs0 : seedLen = 0#64
                            · rw [ite_eq_left hs0]
                              have hsbNil : seedBs = [] := List.eq_nil_of_length_eq_zero
                                (by rw [hseedL, hs0]; rfl)
                              rwa [hsbNil]
                            · rw [ite_eq_right hs0]
                              have hreadR : DigestFrameBytesReadable R seedPtr seedBs :=
                                hseedRead.resolve_left hs0
                              refine ⟨[], seedBs, Rctx, hseedL, by simp; omega, hm5,
                                mgf1_frame_extend hreadR, fun _ h => by simpa using h⟩)
                          fun _ m6 hm6 => by
                            -- 3. rsa_hash_update(hash_id, &ctx[0], &counter[0], 4)
                            sym => fsteps_nogrp; tactic =>
                              refine rsa_wpRoInd_call_has (hint := .auto) hHUpd
                                (fun _ m7 => (RsaHashCtxMem alg
                                  (seedBs ++ encodeU32BE ctr.toNat) ctxPtr ⋆ Rctx) m7)
                                (by
                                  dsimp only [rsaHashUpdateSpec, vals, Arg.val, lift2]
                                  rw [hAlg, hsext0, BitVec.add_zero, BitVec.add_zero]
                                  dsimp only
                                  rw [ite_eq_right (by decide : (4 : BitVec 64) ≠ 0#64)]
                                  refine ⟨seedBs, encodeU32BE ctr.toNat, Rctx, rfl,
                                    by simp [encodeU32BE]; omega, hm6, ?_, fun _ h => h⟩
                                  intro mr hmr
                                  exact ⟨Eq ((target.take pos.toNat).At outPtr) ⋆
                                    region (outPtr + BitVec.ofNat 64 pos.toNat) rem.toNat ⋆
                                    region digPtr 64 ⋆ R,
                                    by dsimp only [Rctx] at hmr; fperm hmr⟩)
                                fun _ m7 hm7 => by
                                  -- Join after if (md_len <= rem)
                                  let blk := rsaHashDigest alg
                                    (seedBs ++ encodeU32BE ctr.toNat)
                                  have hblkL : blk.length = alg.digestLen :=
                                    mgf1_digest_len alg _
                                  have hm7CtrR : (RsaHashCtxMem alg
                                      (seedBs ++ encodeU32BE ctr.toNat) ctxPtr ⋆
                                      Eq ((target.take pos.toNat).At outPtr) ⋆
                                      region (outPtr + BitVec.ofNat 64 pos.toNat) rem.toNat ⋆
                                      region digPtr 64 ⋆ region ctrPtr 4 ⋆ R) m7 := by
                                    have h1 := eq_At_to_region_sep (p := ctrPtr)
                                      (bs := encodeU32BE ctr.toNat) (n := 4) rfl
                                      (by dsimp only [Rctx] at hm7; fperm hm7)
                                    fperm h1
                                  refine rsa_wpRoInd_join_group
                                    (fun (pos', rem', ()) mj =>
                                      rem'.toNat < rem.toNat ∧
                                      Inv (pos', rem', ctr + (1 : BitVec 32), ()) mj)
                                    (fun _ (pos', rem', ()) mj ⟨hdec, hinv'⟩ => by
                                      sym =>
                                        fsteps_nogrp
                                        tactic => exact hdec
                                        tactic => exact hinv')
                                    fun Jbranch hJbranch => by
                                      by_cases hfull : alg.digestLen ≤ rem.toNat
                                      · -- Full block: rsa_hash_final(hash_id, out + pos, &ctx[0])
                                        have hspOut : region (outPtr + BitVec.ofNat 64
                                            pos.toNat) rem.toNat =
                                            (region (outPtr + BitVec.ofNat 64 pos.toNat)
                                              alg.digestLen ⋆
                                             region (outPtr + BitVec.ofNat 64
                                               (pos.toNat + alg.digestLen))
                                               (rem.toNat - alg.digestLen)) := by
                                          have h := region_split
                                            (a := outPtr + BitVec.ofNat 64 pos.toNat)
                                            (n1 := alg.digestLen)
                                            (n2 := rem.toNat - alg.digestLen) (by omega)
                                          rw [show alg.digestLen +
                                            (rem.toNat - alg.digestLen) = rem.toNat by omega,
                                            BitVec.add_assoc, ← BitVec.ofNat_add] at h
                                          exact h
                                        rw [hspOut] at hm7CtrR
                                        let RfinF := Eq ((target.take pos.toNat).At outPtr) ⋆
                                          region (outPtr + BitVec.ofNat 64
                                            (pos.toNat + alg.digestLen))
                                            (rem.toNat - alg.digestLen) ⋆
                                          region digPtr 64 ⋆ region ctrPtr 4 ⋆ R
                                        have hule : (BitVec.ofNat 64 alg.digestLen).ule rem =
                                            true := by
                                          simp only [BitVec.ule, hmdToNat,
                                            decide_eq_true_eq]; exact hfull
                                        sym => fsteps_nogrp; tactic =>
                                          refine rsa_wpRoInd_call_has (hint := .auto) hHFin
                                            (fun _ m8 => (Eq (blk.At (outPtr + pos)) ⋆
                                              region ctxPtr 208 ⋆ RfinF) m8)
                                            (by
                                              dsimp only [rsaHashFinalSpec, vals, Arg.val, lift2]
                                              rw [hAlg, hsext0, BitVec.add_zero]
                                              refine ⟨seedBs ++ encodeU32BE ctr.toNat,
                                                RfinF, by simp [encodeU32BE]; omega,
                                                by rw [← hposOfNat]; dsimp only [RfinF]
                                                   fperm hm7CtrR,
                                                fun _ h => h⟩)
                                            fun _ m8 hm8 => by
                                              have hposNext :
                                                  (pos + BitVec.ofNat 64 alg.digestLen).toNat
                                                    = pos.toNat + alg.digestLen := by
                                                rw [BitVec.toNat_add, hmdToNat,
                                                  Nat.mod_eq_of_lt (by omega)]
                                              have hremNext :
                                                  (rem - BitVec.ofNat 64 alg.digestLen).toNat
                                                    = rem.toNat - alg.digestLen := by
                                                have hleBv : BitVec.ofNat 64 alg.digestLen ≤
                                                    rem := by
                                                  rw [BitVec.le_def, hmdToNat]; exact hfull
                                                rw [BitVec.toNat_sub_of_le hleBv, hmdToNat]
                                              have hcomb := mgf1_full_recombine houtLe512
                                                hposMul hposRem hfull
                                                (by dsimp only [RfinF, blk] at hm8; fperm hm8)
                                              sym => fsteps_nogrp; tactic =>
                                                refine ⟨by rw [hremNext]; omega,
                                                  by rw [hremNext]; omega,
                                                  by rw [hctr1]; omega,
                                                  fun _ => ⟨by rw [hposNext, hctr1,
                                                    Nat.add_mul, Nat.one_mul, hposMul],
                                                    by rw [hposNext, hremNext]; omega⟩, ?_⟩
                                                have hwr2 : outLen.toNat -
                                                    (rem - BitVec.ofNat 64
                                                      alg.digestLen).toNat =
                                                    pos.toNat + alg.digestLen := by
                                                  rw [hremNext]; omega
                                                rw [hwr2, hremNext]; exact hcomb
                                      · -- Partial tail block: hash to digest, memcpy rem bytes
                                        have hremLt : rem.toNat < alg.digestLen := by omega
                                        have hule : (BitVec.ofNat 64 alg.digestLen).ule rem =
                                            false := by
                                          simp only [BitVec.ule, hmdToNat,
                                            decide_eq_false_iff_not]; exact hfull
                                        have hspDig : region digPtr 64 =
                                            (region digPtr alg.digestLen ⋆
                                             region (digPtr + BitVec.ofNat 64 alg.digestLen)
                                               (64 - alg.digestLen)) := by
                                          have h := region_split (a := digPtr)
                                            (n1 := alg.digestLen) (n2 := 64 - alg.digestLen)
                                            (by omega)
                                          rwa [show alg.digestLen + (64 - alg.digestLen) =
                                            64 by omega] at h
                                        rw [hspDig] at hm7CtrR
                                        let RfinP :=
                                          Eq ((target.take pos.toNat).At outPtr) ⋆
                                          region (outPtr + BitVec.ofNat 64 pos.toNat)
                                            rem.toNat ⋆
                                          region (digPtr + BitVec.ofNat 64 alg.digestLen)
                                            (64 - alg.digestLen) ⋆
                                          region ctrPtr 4 ⋆ R
                                        sym => fsteps_nogrp; tactic =>
                                          refine rsa_wpRoInd_call_has (hint := .auto) hHFin
                                            (fun _ m8 => (Eq (blk.At digPtr) ⋆
                                              region ctxPtr 208 ⋆ RfinP) m8)
                                            (by
                                              dsimp only [rsaHashFinalSpec, vals, Arg.val, lift2]
                                              rw [hAlg, hsext0, BitVec.add_zero, BitVec.add_zero]
                                              refine ⟨seedBs ++ encodeU32BE ctr.toNat,
                                                RfinP, by simp [encodeU32BE]; omega,
                                                by dsimp only [RfinP]; fperm hm7CtrR,
                                                fun _ h => h⟩)
                                            fun _ m8 hm8 => by
                                              let Rcp := Eq (blk.At digPtr) ⋆
                                                region ctxPtr 208 ⋆
                                                Eq ((target.take pos.toNat).At outPtr) ⋆
                                                region (digPtr + BitVec.ofNat 64
                                                  alg.digestLen) (64 - alg.digestLen) ⋆
                                                region ctrPtr 4 ⋆ R
                                              have hblkSp : blk = blk.take rem.toNat ++
                                                  blk.drop rem.toNat :=
                                                (List.take_append_drop rem.toNat blk).symm
                                              have hbtL : (blk.take rem.toNat).length =
                                                  rem.toNat :=
                                                List.length_take_of_le (by omega)
                                              sym => fsteps_nogrp; tactic =>
                                                refine rsa_wpRoInd_call_has (hint := .auto)
                                                  hCopy
                                                  (fun _ m9 =>
                                                    (Eq ((blk.take rem.toNat).At
                                                      (outPtr + pos)) ⋆ Rcp) m9)
                                                  (by
                                                    dsimp only [bsslMemcpyU8Spec, vals,
                                                      Arg.val, lift2]
                                                    rw [hsext0, BitVec.add_zero]
                                                    right; right
                                                    refine ⟨blk.take rem.toNat, Rcp, hbtL,
                                                      by rw [← hposOfNat]; dsimp only [Rcp,
                                                        RfinP] at hm8 ⊢; fperm hm8,
                                                      Or.inl (fun mr hmr => by
                                                        have h1 : (Eq ((blk.take rem.toNat ++
                                                            blk.drop rem.toNat).At digPtr) ⋆
                                                            (region ctxPtr 208 ⋆
                                                            Eq ((target.take pos.toNat).At
                                                              outPtr) ⋆
                                                            region (digPtr + BitVec.ofNat 64
                                                              alg.digestLen)
                                                              (64 - alg.digestLen) ⋆
                                                            region ctrPtr 4 ⋆ R)) mr := by
                                                          rw [← hblkSp]; dsimp only [Rcp]
                                                            at hmr; fperm hmr
                                                        rw [Mem.At_append_sep _ _ digPtr
                                                          (by rw [← List.length_append,
                                                            ← hblkSp, hblkL]; omega)] at h1
                                                        exact ⟨_, by fperm h1⟩),
                                                      fun _ h => h⟩)
                                                  fun _ m9 hm9 => by
                                                    have hdigBack := mgf1_partial_recombine
                                                      houtLe512 hposMul hposRem hremPos
                                                      hremLt
                                                      (by dsimp only [Rcp, blk] at hm9
                                                          fperm hm9)
                                                    sym => fsteps_nogrp; tactic =>
                                                      refine ⟨by simp [hremPos],
                                                        by simp, by rw [hctr1]; omega,
                                                        fun h0 => absurd h0 (by decide), ?_⟩
                                                      simp only [show (0 : BitVec 64).toNat
                                                        = 0 from rfl, Nat.sub_zero,
                                                        ← htLen, List.take_length,
                                                        region_zero, sep_emp]
                                                      fperm hdigBack
              · -- Loop exit: rem = 0
                have hrem0 : rem.toNat = 0 := by omega
                rw [hrem0, Nat.sub_zero, ← htLen, List.take_length, region_zero, sep_emp] at hml
                dsimp only [Blocks.get]
                sym => fsteps_nogrp; tactic =>
                  let Rz := Eq (target.At outPtr) ⋆ region ctxPtr 208 ⋆ region ctrPtr 4 ⋆ R
                  refine rsa_wpRoInd_call_has (hint := .auto) hZero
                    (fun _ mEnd => (Eq ((List.replicate 64 (0 : UInt8)).At digPtr) ⋆ Rz) mEnd)
                    (by
                      dsimp only [bsslMemzeroU8Spec, vals, Arg.val, lift2]
                      rw [hsext0, BitVec.add_zero, show (64 : BitVec 64).toNat = 64 from rfl]
                      exact ⟨Rz, by dsimp only [Rz]; fperm hml, fun _ h => h⟩)
                    fun _ mEnd hmEnd => by
                      have hregD := eq_At_to_region_sep (p := digPtr)
                        (bs := List.replicate 64 (0 : UInt8)) (n := 64)
                        List.length_replicate hmEnd
                      obtain ⟨mD, mC, mOut, hD, hC, hX, hOut⟩ := mgf1_reclaim3
                        (by dsimp only [Rz] at hregD; fperm hregD)
                      rw [hdigEq] at hD; rw [hctrEq] at hC; rw [hctxEq] at hX
                      sym => fsteps_nogrp; tactic =>
                        refine ⟨mD, hD, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨mC, hC, ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨mOut, hX, ?_⟩
                            sym => fsteps_nogrp; tactic => exact hOut

#assert_std3 bssl_pkcs1_mgf1_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
