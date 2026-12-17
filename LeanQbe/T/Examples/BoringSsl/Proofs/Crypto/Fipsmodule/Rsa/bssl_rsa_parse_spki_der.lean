/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_parse_spki_der`

Proves `bssl_rsa_parse_spki_der_wp` against `bsslRsaParseSpkiDerSpec ro`: validates the outer
`SubjectPublicKeyInfo` `SEQUENCE`, `AlgorithmIdentifier` (`rsaEncryption` OID
`1.2.840.113549.1.1.1` via `bssl_ct_memeq` + DER `NULL`), and `BIT STRING` (zero unused bits,
non-empty payload), and delegates to `bssl_rsa_parse_public_key_der`, matching
`Ref.RsaPss.parseRsaSpkiDer`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem spki_list_slice_compose (bs : List UInt8) (o1 l1 o2 l2 : Nat)
    (h : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

private theorem spki_ptr_add_ne_zero (p : BitVec 64) (off len : Nat)
    (hp : p ≠ 0#64) (hof : off ≤ len) (hfit : p.toNat + len < 2 ^ 64) :
    p + BitVec.ofNat 64 off ≠ 0#64 ∧ (p + BitVec.ofNat 64 off).toNat + (len - off) < 2 ^ 64 := by
  have hpPos : 0 < p.toNat := by
    have : p.toNat ≠ 0 := fun h => hp (BitVec.eq_of_toNat_eq h); omega
  have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => ?_, by rw [hadd]; omega⟩
  have := congrArg BitVec.toNat h; rw [hadd] at this; change p.toNat + off = 0 at this; omega

private theorem spki_frame_of_spki {ro : RoState} {m m_cur : Mem 64} {R : Mem 64 → Prop}
    {mR : Mem 64} {spkiPtr : BitVec 64} {spkiBs : List UInt8} {off len : Nat}
    (hR : R mR) (hdisj : m.inter ro.mem = ∅ → m_cur.inter ro.mem = ∅)
    (hrSpki : RsaFrameBytesReadable ro m R spkiPtr spkiBs)
    (hle : off + len ≤ spkiBs.length) (hfit : spkiBs.length ≤ 2 ^ 64) :
    X509FrameBytesReadable ro m_cur (Eq mR) (spkiPtr + BitVec.ofNat 64 off)
      ((spkiBs.drop off).take len) := by
  rcases hrSpki with hram | ⟨hd, Rro, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ ram_slice (hram mR hR) hle hfit
  · exact Or.inr ⟨hdisj hd, ram_slice ⟨Rro, hro⟩ hle hfit⟩

private theorem spki_frame_extend {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hr : X509FrameBytesReadable ro m R p bs) :
    X509FrameBytesReadable ro m (P ⋆ R) p bs := by
  rcases hr with hram | hro
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨mA, mB, hu, hdj, _, hR⟩
    obtain ⟨R', hmB⟩ := hram mB hR
    exact ⟨R' ⋆ Eq mA, by
      have h1 : (Eq mA ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨mA, mB, hu, hdj, rfl, hmB⟩
      fperm h1⟩
  · exact Or.inr hro

private theorem spki_same_dom_preserves {ro : RoState} {m1 m2 : Mem 64}
    (hdom : ∀ a, a ∈ m1 ↔ a ∈ m2) :
    (m1.inter ro.mem = ∅ → m2.inter ro.mem = ∅) ∧
    (x509NullReserved ro m1 → x509NullReserved ro m2) := by
  constructor
  · intro hd; apply ExtHashMap.ext_getElem?; intro k; rw [ExtHashMap.getElem?_empty]
    cases hk : (m2.inter ro.mem)[k]? with
    | none => rfl
    | some _ =>
      have hm := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hm
      have h1 : k ∈ m1.inter ro.mem := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨(hdom k).mpr hm.1, hm.2⟩
      rw [hd] at h1; exact absurd h1 (by simp)
  · intro hn; rcases hn with h0m | h0ro
    · exact Or.inl ((hdom 0#64).mp h0m)
    · exact Or.inr h0ro

private theorem spki_after_oid_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Qinner Qorig : Post [i32]} {X : XPost}
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hPub : Γ.Has "bssl_rsa_parse_public_key_der" (bsslRsaParsePublicKeyDerSpec ro))
    {spkiPtr outPubPtr spkiCbsPtr algPtr nullPtr : BitVec 64}
    {spkiBs spkiInner algBs spki1Bs oidBs alg1Bs : List UInt8}
    {alg1Cbs spki1Cbs : CBS} {R Rbase : Mem 64 → Prop} {mO m9 : Mem 64} {doneN : Cont [i32]}
    {alg1Off spki1Off : Nat}
    (hs0 : spkiPtr ≠ 0#64) (ho0 : outPubPtr ≠ 0#64)
    (halgNe : algPtr ≠ 0#64) (hnullNe : nullPtr ≠ 0#64) (hspkiCbsNe : spkiCbsPtr ≠ 0#64)
    (hspkiFit : spkiPtr.toNat + spkiBs.length < 2 ^ 64)
    (hSome0 : derGetTlv spkiBs 0x30 = some (spkiInner, []))
    (hSome1 : derGetTlv spkiInner 0x30 = some (algBs, spki1Bs))
    (hSome2 : derGetTlv algBs 0x06 = some (oidBs, alg1Bs))
    (hoidOk : oidBs = kOidRsaEncryption)
    (halg1DataNe : alg1Cbs.data ≠ 0#64) (hspki1DataNe : spki1Cbs.data ≠ 0#64)
    (halg1Off : alg1Off + alg1Bs.length ≤ spkiBs.length)
    (hspki1Off : spki1Off + spki1Bs.length ≤ spkiBs.length)
    (halg1Cbs : alg1Cbs = CBS.mk (spkiPtr + BitVec.ofNat 64 alg1Off)
      (BitVec.ofNat 64 alg1Bs.length))
    (hspki1Cbs : spki1Cbs = CBS.mk (spkiPtr + BitVec.ofNat 64 spki1Off)
      (BitVec.ofNat 64 spki1Bs.length))
    (halg1Der : alg1Bs = (spkiBs.drop alg1Off).take alg1Bs.length)
    (hspki1Der : spki1Bs = (spkiBs.drop spki1Off).take spki1Bs.length)
    (hNull9 : x509NullReserved ro m9) (hDisj9m : m9.inter ro.mem = ∅)
    (hOutReg : region outPubPtr 528 mO)
    (hm9 : (Eq (alg1Cbs.At algPtr) ⋆ region nullPtr 16 ⋆ Eq (spki1Cbs.At spkiCbsPtr) ⋆
      Eq mO ⋆ Rbase) m9)
    (hFrameBase : ∀ (off len : Nat) (m_cur : Mem 64),
      off + len ≤ spkiBs.length → m_cur.inter ro.mem = ∅ →
      X509FrameBytesReadable ro m_cur Rbase (spkiPtr + BitVec.ofNat 64 off)
        ((spkiBs.drop off).take len))
    (hMatch : match parseRsaSpkiDer spkiBs with
      | none => ∀ m', (region outPubPtr 528 ⋆ R) m' → Qorig (0#32, ()) m'
      | some pub => ∀ m' nLimbs e nBits nLimbsCnt, nLimbs.length = rsaMaxLimbs →
          rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true →
          rsaPubKeyOfStruct nLimbs e nBits = pub →
          (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt outPubPtr ⋆ R) m' → Qorig (1#32, ()) m')
    (hDone : ∀ (rc : BitVec 32) (Pout : Mem 64 → Prop) (m_f : Mem 64),
      (Pout ⋆ region algPtr 16 ⋆ region nullPtr 16 ⋆ region spkiCbsPtr 16 ⋆ Rbase) m_f →
      (∀ mT, (Pout ⋆ R) mT → Qorig (rc, ()) mT) → doneN (rc, ()) m_f) :
    wpRoInd ro Γ Ψ Qinner X
      (.let_ { code := .trunc 32 8, args := (Arg.imm (5 : BitVec 32), ()) } fun p26 =>
       .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
         (Arg.var algPtr, Arg.var p26.1, Arg.var nullPtr, ()) fun p27 =>
       .let_ { code := .cmp .ne i32 .bool rfl,
               args := (Arg.var p27.1, Arg.imm (0 : BitVec 32), ()) } fun p28 =>
       .jnz (Arg.var p28.1)
         (.let_ { code := .add i64, args := (Arg.var nullPtr, Arg.imm (8 : BitVec 64), ()) }
            fun p29 =>
          .load i64 (Arg.var p29.1) fun ldN =>
          .let_ { code := .cmp .ne i64 .bool rfl,
                  args := (Arg.var ldN, Arg.imm (0 : BitVec 64), ()) } fun p30 =>
          .jnz (Arg.var p30.1) (.jump doneN (Arg.imm (0 : BitVec 32), ()))
            (.let_ { code := .add i64, args := (Arg.var algPtr, Arg.imm (8 : BitVec 64), ()) }
               fun p31 =>
             .load i64 (Arg.var p31.1) fun ldA =>
             .let_ { code := .cmp .ne i64 .bool rfl,
                     args := (Arg.var ldA, Arg.imm (0 : BitVec 64), ()) } fun p32 =>
             .jnz (Arg.var p32.1) (.jump doneN (Arg.imm (0 : BitVec 32), ()))
               (.stackalloc 16 8
                 (fun (bitsPtr : Val i64) (doneB : Cont [i32]) =>
                   .store (t := i64) (Arg.imm (0 : BitVec 64)) (Arg.var bitsPtr)
                     (.let_ { code := .add i64,
                              args := (Arg.var bitsPtr, Arg.imm (8 : BitVec 64), ()) } fun p33 =>
                      .store (t := i64) (Arg.imm (0 : BitVec 64)) (Arg.var p33.1)
                        (.let_ { code := .trunc 32 8, args := (Arg.imm (3 : BitVec 32), ()) }
                           fun p34 =>
                         .call (as := [i64, i8, i64]) (bs := [i32]) "bssl_der_get_tlv"
                           (Arg.var spkiCbsPtr, Arg.var p34.1, Arg.var bitsPtr, ()) fun p35 =>
                         .let_ { code := .cmp .ne i32 .bool rfl,
                                 args := (Arg.var p35.1, Arg.imm (0 : BitVec 32), ()) } fun p36 =>
                         .jnz (Arg.var p36.1)
                           (.let_ { code := .add i64,
                                    args := (Arg.var spkiCbsPtr, Arg.imm (8 : BitVec 64), ()) }
                              fun p37 =>
                            .load i64 (Arg.var p37.1) fun ldS =>
                            .let_ { code := .cmp .ne i64 .bool rfl,
                                    args := (Arg.var ldS, Arg.imm (0 : BitVec 64), ()) } fun p38 =>
                            .jnz (Arg.var p38.1) (.jump doneB (Arg.imm (0 : BitVec 32), ()))
                              (.let_ { code := .add i64,
                                       args := (Arg.var bitsPtr, Arg.imm (8 : BitVec 64), ()) }
                                 fun p39 =>
                               .load i64 (Arg.var p39.1) fun ldB =>
                               .let_ { code := .cmp .ult i64 .bool rfl,
                                       args := (Arg.var ldB, Arg.imm (2 : BitVec 64), ()) }
                                 fun p40 =>
                               .jnz (Arg.var p40.1) (.jump doneB (Arg.imm (0 : BitVec 32), ()))
                                 (.load i64 (Arg.var bitsPtr) fun ldD =>
                                  .let_ { code := .sext 32 64,
                                          args := (Arg.imm (0 : BitVec 32), ()) } fun p41 =>
                                  .let_ { code := .add i64,
                                          args := (Arg.var ldD, Arg.var p41.1, ()) } fun p42 =>
                                  .load i8 (Arg.var p42.1) fun ld0 =>
                                  .let_ { code := .zext 8 32, args := (Arg.var ld0, ()) } fun p43 =>
                                  .let_ { code := .cmp .ne i32 .bool rfl,
                                          args := (Arg.var p43.1, Arg.imm (0 : BitVec 32), ()) }
                                    fun p44 =>
                                  .jnz (Arg.var p44.1) (.jump doneB (Arg.imm (0 : BitVec 32), ()))
                                    (.load i64 (Arg.var bitsPtr) fun ldD2 =>
                                     .let_ { code := .sext 32 64,
                                             args := (Arg.imm (1 : BitVec 32), ()) } fun p45 =>
                                     .let_ { code := .add i64,
                                             args := (Arg.var ldD2, Arg.var p45.1, ()) } fun p46 =>
                                     .let_ { code := .add i64,
                                             args := (Arg.var bitsPtr,
                                               Arg.imm (8 : BitVec 64), ()) }
                                       fun p47 =>
                                     .load i64 (Arg.var p47.1) fun ldL2 =>
                                     .let_ { code := .sub i64,
                                             args := (Arg.var ldL2, Arg.imm (1 : BitVec 64), ()) }
                                       fun p48 =>
                                     .call (as := [i64, i64, i64]) (bs := [i32])
                                       "bssl_rsa_parse_public_key_der"
                                       (Arg.var p46.1, Arg.var p48.1, Arg.var outPubPtr, ())
                                       fun p49 => .jump doneB (Arg.var p49.1, ())))))
                           (.jump doneB (Arg.imm (0 : BitVec 32), ())))))
                 fun (p50 : Tup Val [i32]) => .jump doneN (Arg.var p50.1, ()))))
         (.jump doneN (Arg.imm (0 : BitVec 32), ()))) m9 := by
  have h528 : bsslRsaPubKeyBytes = 528 := rfl
  have hTag05 : UInt8.ofBitVec (Arg.var (t := i8) (BitVec.setWidth 8 (5 : BitVec 32))).val =
      0x05 := rfl
  have hTag03 : UInt8.ofBitVec (Arg.var (t := i8) (BitVec.setWidth 8 (3 : BitVec 32))).val =
      0x03 := rfl
  have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hsext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  have hfailN : ∀ m_f, parseRsaSpkiDer spkiBs = none →
      (Eq mO ⋆ region algPtr 16 ⋆ region nullPtr 16 ⋆ region spkiCbsPtr 16 ⋆ Rbase) m_f →
      doneN (0#32, ()) m_f := fun m_f hpNone hmf => by
    rw [hpNone] at hMatch
    have h1 : (region outPubPtr 528 ⋆ region algPtr 16 ⋆ region nullPtr 16 ⋆
        region spkiCbsPtr 16 ⋆ Rbase) m_f := by
      have hm1 : (Eq mO ⋆ (region algPtr 16 ⋆ region nullPtr 16 ⋆
          region spkiCbsPtr 16 ⋆ Rbase)) m_f := by fperm hmf
      rcases sep_iff.mp hm1 with ⟨_, mP, hu, hd, rfl, hP⟩
      have h2 := sep_iff.mpr ⟨mO, mP, hu, hd, hOutReg, hP⟩
      fperm h2
    exact hDone 0#32 (region outPubPtr 528) m_f h1 hMatch
  let Rnull := Eq (spki1Cbs.At spkiCbsPtr) ⋆ Eq mO ⋆ Rbase
  have hfbAlg1 : X509FrameBytesReadable ro m9 Rnull alg1Cbs.data alg1Bs := by
    have h := hFrameBase alg1Off alg1Bs.length m9 halg1Off hDisj9m
    rw [← halg1Der] at h
    have hdEq : alg1Cbs.data = spkiPtr + BitVec.ofNat 64 alg1Off := by rw [halg1Cbs]
    rw [hdEq]; exact spki_frame_extend h
  -- 1. bssl_der_get_tlv(&alg, 0x05, &null_p)
  sym => fstep; tactic =>
    refine wpRoInd_call_der_get_tlv hDer halgNe hnullNe halg1DataNe
      (by rw [halg1Cbs]; simp [Nat.mod_eq_of_lt (by omega : alg1Bs.length < 2 ^ 64)])
      (by dsimp only [Rnull]; fperm hm9) hfbAlg1
      (fun hNone => by
        rw [hTag05] at hNone
        have hpNone : parseRsaSpkiDer spkiBs = none := by
          unfold parseRsaSpkiDer
          simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, hNone]
        sym => fsteps_nogrp; tactic =>
          have h1 := cbs_At_to_region (p := algPtr) (by fperm hm9)
          have h2 := cbs_At_to_region (p := spkiCbsPtr) (by fperm h1)
          exact hfailN m9 hpNone (by fperm h2))
      (fun nullBs alg2Bs m11 hSome3 _ hSum3 _ _ hm11 hdom11 _ _ => ?_)
    rw [hTag05] at hSome3
    obtain ⟨hDisj11, hNull11fn⟩ := spki_same_dom_preserves hdom11
    have hNull11 : x509NullReserved ro m11 := hNull11fn hNull9
    have hDisj11m : m11.inter ro.mem = ∅ := hDisj11 hDisj9m
    have hfail11 : parseRsaSpkiDer spkiBs = none → doneN (0#32, ()) m11 := fun hpNone => by
      have h1 := cbs_At_to_region (p := algPtr) (by fperm hm11)
      have h2 := cbs_At_to_region (p := nullPtr) (by fperm h1)
      have h3 := cbs_At_to_region (p := spkiCbsPtr) (by dsimp only [Rnull] at h2; fperm h2)
      exact hfailN m11 hpNone (by fperm h3)
    cases hnullBs : nullBs with
    | cons nb nbs =>
      have hne0 : BitVec.ofNat 64 nullBs.length ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nullBs.length < 2 ^ 64)] at this
        rw [hnullBs] at this; simp at this
      have hpNone : parseRsaSpkiDer spkiBs = none := by
        unfold parseRsaSpkiDer
        simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, hSome3, hnullBs]
      sym => fsteps_nogrp; tactic => exact hfail11 hpNone
    | nil =>
      have hnullLen0 : BitVec.ofNat 64 nullBs.length = 0#64 := by rw [hnullBs]; rfl
      cases halg2Bs : alg2Bs with
      | cons ab abs =>
        have hne0 : BitVec.ofNat 64 alg2Bs.length ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : alg2Bs.length < 2 ^ 64)] at this
          rw [halg2Bs] at this; simp at this
        have hpNone : parseRsaSpkiDer spkiBs = none := by
          unfold parseRsaSpkiDer
          simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, hSome3, hnullBs, halg2Bs]
        sym => fsteps_nogrp; tactic => exact hfail11 hpNone
      | nil =>
        have halg2Len0 : BitVec.ofNat 64 alg2Bs.length = 0#64 := by rw [halg2Bs]; rfl
        sym =>
          fstep; fstep; fstep; fstep; fstep
          fstep; fstep; fstep; fstep; fstep
          tactic =>
          -- 2. Stack allocate CBS bits & call bssl_der_get_tlv(&spki, 0x03, &bits)
          refine wpRoInd_sa_cbs_zero hm11 fun bitsPtr m12 hm12 hDisj12 hNull12 doneB hdoneB => ?_
          obtain ⟨hNull12', hbitsNe⟩ := hNull12 hNull11
          have hDisj12m : m12.inter ro.mem = ∅ := hDisj12 hDisj11m
          have hfailB : ∀ m_f, parseRsaSpkiDer spkiBs = none →
              (Eq mO ⋆ region bitsPtr 16 ⋆ region algPtr 16 ⋆ region nullPtr 16 ⋆
                region spkiCbsPtr 16 ⋆ Rbase) m_f →
              doneB (0#32, ()) m_f := fun m_f hpNone hmf =>
            hdoneB (0#32, ()) m_f
              (Eq mO ⋆ region algPtr 16 ⋆ region nullPtr 16 ⋆ region spkiCbsPtr 16 ⋆ Rbase)
              (by fperm hmf) fun mB hmB => by
                sym => fsteps_nogrp; tactic => exact hfailN mB hpNone hmB
          let alg2Cbs : CBS := CBS.mk
            (alg1Cbs.data + BitVec.ofNat 64 (alg1Bs.length - (nullBs.length + alg2Bs.length)) +
              BitVec.ofNat 64 nullBs.length)
            (BitVec.ofNat 64 alg2Bs.length)
          let nullCbs : CBS := CBS.mk
            (alg1Cbs.data + BitVec.ofNat 64 (alg1Bs.length - (nullBs.length + alg2Bs.length)))
            (BitVec.ofNat 64 nullBs.length)
          let Rbits := Eq (alg2Cbs.At algPtr) ⋆ Eq (nullCbs.At nullPtr) ⋆ Eq mO ⋆ Rbase
          have hfbSpki1_12 : X509FrameBytesReadable ro m12 Rbits spki1Cbs.data spki1Bs := by
            have h := hFrameBase spki1Off spki1Bs.length m12 hspki1Off hDisj12m
            rw [← hspki1Der] at h
            have hdEq : spki1Cbs.data = spkiPtr + BitVec.ofNat 64 spki1Off := by rw [hspki1Cbs]
            rw [hdEq]; exact spki_frame_extend h
          sym => fstep; tactic =>
            refine wpRoInd_call_der_get_tlv hDer hspkiCbsNe hbitsNe hspki1DataNe
              (by rw [hspki1Cbs]; simp [Nat.mod_eq_of_lt (by omega : spki1Bs.length < 2 ^ 64)])
              (by dsimp only [Rbits, Rnull, alg2Cbs, nullCbs] at hm12 ⊢; fperm hm12)
              hfbSpki1_12
              (fun hNone => by
                rw [hTag03] at hNone
                have hpNone : parseRsaSpkiDer spkiBs = none := by
                  unfold parseRsaSpkiDer
                  simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false, Bool.false_eq_true,
                    ↓reduceIte, hSome3, hnullBs, halg2Bs, hNone]
                sym => fsteps_nogrp; tactic =>
                  have h1 := cbs_At_to_region (p := spkiCbsPtr)
                    (by dsimp only [Rnull] at hm12; fperm hm12)
                  have h2 := cbs_At_to_region (p := algPtr) (by fperm h1)
                  have h3 := cbs_At_to_region (p := nullPtr) (by fperm h2)
                  exact hfailB m12 hpNone (by fperm h3))
              (fun bitsBs spki2Bs m13 hSome4 _ hSum4 hBitsEq _ hm13 hdom13 _ _ => ?_)
            rw [hTag03] at hSome4
            obtain ⟨hDisj13, hNull13fn⟩ := spki_same_dom_preserves hdom13
            have hNull13 : x509NullReserved ro m13 := hNull13fn hNull12'
            have hDisj13m : m13.inter ro.mem = ∅ := hDisj13 hDisj12m
            have hfail13 : parseRsaSpkiDer spkiBs = none → doneB (0#32, ()) m13 := fun hpNone => by
              have h1 := cbs_At_to_region (p := spkiCbsPtr) (by fperm hm13)
              have h2 := cbs_At_to_region (p := bitsPtr) (by fperm h1)
              have h3 := cbs_At_to_region (p := algPtr) (by dsimp only [Rbits] at h2; fperm h2)
              have h4 := cbs_At_to_region (p := nullPtr) (by fperm h3)
              exact hfailB m13 hpNone (by fperm h4)
            cases hspki2 : spki2Bs with
            | cons s2 ss2 =>
              have hne0 : BitVec.ofNat 64 spki2Bs.length ≠ 0#64 := by
                intro h; have := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spki2Bs.length < 2 ^ 64)]
                  at this
                rw [hspki2] at this; simp at this
              have hpNone : parseRsaSpkiDer spkiBs = none := by
                unfold parseRsaSpkiDer
                simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false, Bool.false_eq_true,
                  ↓reduceIte, hSome3, hnullBs, halg2Bs, hSome4, hspki2]
              sym => fsteps_nogrp; tactic => exact hfail13 hpNone
            | nil =>
              have hspki2Len0 : BitVec.ofNat 64 spki2Bs.length = 0#64 := by rw [hspki2]; rfl
              let hdr4 := spki1Bs.length - (bitsBs.length + spki2Bs.length)
              let bitsCbs : CBS := CBS.mk (spki1Cbs.data + BitVec.ofNat 64 hdr4)
                (BitVec.ofNat 64 bitsBs.length)
              have hbitsDerEq : bitsBs = (spkiBs.drop (spki1Off + hdr4)).take bitsBs.length := by
                have h := spki_list_slice_compose spkiBs spki1Off spki1Bs.length hdr4 bitsBs.length
                  (by omega)
                rw [← hspki1Der] at h; exact hBitsEq.trans h
              by_cases hbitsLt2 : bitsBs.length < 2
              · have hult2 : (BitVec.ofNat 64 bitsBs.length).toNat < 2 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hbitsLt2
                have hpNone : parseRsaSpkiDer spkiBs = none := by
                  unfold parseRsaSpkiDer
                  simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false, Bool.false_eq_true,
                    ↓reduceIte, hSome3, hnullBs, halg2Bs, hSome4, hspki2]
                  rcases bitsBs with _ | ⟨b0, _ | ⟨_, _⟩⟩
                  · rfl
                  · by_cases hb0 : b0 = 0 <;> simp [hb0]
                  · simp at hbitsLt2; omega
                sym => fsteps_nogrp; tactic => exact hfail13 hpNone
              · have hbitsGe2 : 2 ≤ bitsBs.length := by omega
                have hbitsGe2Bv : ¬ (BitVec.ofNat 64 bitsBs.length).toNat < 2 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
                rcases hbitsCons : bitsBs with _ | ⟨unusedB, innerBs⟩
                · rw [hbitsCons] at hbitsGe2; simp at hbitsGe2
                have hinnerLen : innerBs.length + 1 = bitsBs.length := by
                  rw [hbitsCons]; simp
                have hinnerPos : 0 < innerBs.length := by omega
                have hbitsDataEq : bitsCbs.data = spkiPtr + BitVec.ofNat 64 (spki1Off + hdr4) := by
                  dsimp only [bitsCbs]; rw [hspki1Cbs, BitVec.ofNat_add, ← BitVec.add_assoc]
                have hrBits13 : BytesReadable ro m13 bitsCbs.data bitsBs := by
                  have h := hFrameBase (spki1Off + hdr4) bitsBs.length m13 (by omega) hDisj13m
                  rw [← hbitsDerEq, ← hbitsDataEq] at h
                  exact bytesReadable_of_frame
                    (by dsimp only [Rbits] at hm13; fperm hm13 : (_ ⋆ Rbase) m13) h
                have hldB0 : loadVal (roLoadMem ro.mem m13) i8 (bitsCbs.data + 0#64) =
                    some unusedB.toBitVec := by
                  have h := load_byte_of_bytesReadable (i := 0) hrBits13 (by omega) (by omega)
                  simpa [hbitsCons] using h
                sym => fsteps_nogrp; tactic =>
                  refine ⟨unusedB.toBitVec, by rwa [hsext0], ?_⟩
                  by_cases hu0 : unusedB ≠ 0
                  · have hne32 : BitVec.setWidth 32 unusedB.toBitVec ≠ 0#32 :=
                      (bv8_zext32_ne_zero _).mpr fun h => hu0 (UInt8.toBitVec_inj.mp h)
                    have hpNone : parseRsaSpkiDer spkiBs = none := by
                      unfold parseRsaSpkiDer
                      simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false,
                        Bool.false_eq_true, ↓reduceIte, hSome3, hnullBs, halg2Bs, hSome4, hspki2,
                        hbitsCons]
                      split
                      · simp [hu0] at *
                      · rfl
                    sym => fsteps_nogrp; tactic => exact hfail13 hpNone
                  · have huEq0 : unusedB = 0 := Classical.not_not.mp hu0
                    have heq32 : BitVec.setWidth 32 unusedB.toBitVec = 0#32 := by rw [huEq0]; rfl
                    have hspkiEqPub : parseRsaSpkiDer spkiBs = parseRsaPublicKeyDer innerBs := by
                      unfold parseRsaSpkiDer
                      simp only [hSome0, hSome1, hSome2, hoidOk, bne_self_eq_false,
                        Bool.false_eq_true, ↓reduceIte, hSome3, hnullBs, halg2Bs, hSome4, hspki2,
                        hbitsCons, huEq0]
                      cases hi : innerBs with
                      | nil => rw [hi] at hinnerPos; simp at hinnerPos
                      | cons _ _ => rfl
                    -- 3. Tail-call bssl_rsa_parse_public_key_der
                    let innerOff := spki1Off + hdr4 + 1
                    obtain ⟨hinnerNe, hinnerFit⟩ := spki_ptr_add_ne_zero spkiPtr innerOff
                      spkiBs.length hs0 (by omega) hspkiFit
                    have hinnerDataEq : bitsCbs.data + 1#64 = spkiPtr + BitVec.ofNat 64 innerOff :=
                      by
                        rw [hbitsDataEq, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                          BitVec.add_assoc, ← BitVec.ofNat_add]
                    have hinnerLenEq : (BitVec.ofNat 64 bitsBs.length - (1 : BitVec 64)).toNat =
                        innerBs.length := by
                      have hle1 : (1 : BitVec 64) ≤ BitVec.ofNat 64 bitsBs.length := by
                        rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        change 1 ≤ bitsBs.length; omega
                      rw [BitVec.toNat_sub_of_le hle1, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl,
                        hbitsCons]; simp
                    have hinnerDerEq : innerBs = (spkiBs.drop innerOff).take innerBs.length := by
                      have h1 := congrArg (List.drop 1) hbitsDerEq
                      rw [hbitsCons, List.drop_succ_cons, List.drop_zero, List.drop_take,
                        List.drop_drop] at h1
                      simpa [innerOff] using h1
                    let spki2Cbs : CBS := CBS.mk
                      (spki1Cbs.data + BitVec.ofNat 64 hdr4 + BitVec.ofNat 64 bitsBs.length)
                      (BitVec.ofNat 64 spki2Bs.length)
                    let Rpub := Eq (spki2Cbs.At spkiCbsPtr) ⋆ Eq (bitsCbs.At bitsPtr) ⋆
                      Eq (alg2Cbs.At algPtr) ⋆ Eq (nullCbs.At nullPtr) ⋆ Rbase
                    have hm13Out : (region outPubPtr 528 ⋆ Rpub) m13 := by
                      have h1 : (Eq mO ⋆ Rpub) m13 := by
                        dsimp only [Rpub, Rbits, spki2Cbs, bitsCbs] at hm13 ⊢; fperm hm13
                      rcases sep_iff.mp h1 with ⟨_, mP, hu, hd, rfl, hP⟩
                      exact sep_iff.mpr ⟨mO, mP, hu, hd, hOutReg, hP⟩
                    have hfbInner : RsaFrameBytesReadable ro m13 Rpub (bitsCbs.data + 1#64)
                        innerBs := by
                      have h := hFrameBase innerOff innerBs.length m13 (by omega) hDisj13m
                      rw [← hinnerDerEq, ← hinnerDataEq] at h
                      exact spki_frame_extend h
                    have hunwind : ∀ (rc : BitVec 32) (Pout : Mem 64 → Prop) (m14 : Mem 64),
                        (Pout ⋆ Rpub) m14 → (∀ mT, (Pout ⋆ R) mT → Qorig (rc, ()) mT) →
                        doneB (rc, ()) m14 := fun rc Pout m14 hm14 hQr => by
                      have h1 := cbs_At_to_region (p := spkiCbsPtr)
                        (by dsimp only [Rpub] at hm14; fperm hm14)
                      have h2 := cbs_At_to_region (p := bitsPtr) (by fperm h1)
                      have h3 := cbs_At_to_region (p := algPtr) (by fperm h2)
                      have h4 := cbs_At_to_region (p := nullPtr) (by fperm h3)
                      exact hdoneB (rc, ()) m14
                        (Pout ⋆ region algPtr 16 ⋆ region nullPtr 16 ⋆
                          region spkiCbsPtr 16 ⋆ Rbase) (by fperm h4) fun mB hmB => by
                          sym => fsteps_nogrp; tactic => exact hDone rc Pout mB hmB hQr
                    sym => fsteps_nogrp; tactic =>
                      refine rsa_wpRoInd_call_has (hint := .auto) hPub
                        (fun r m14 =>
                          match parseRsaPublicKeyDer innerBs with
                          | none => r.1 = 0#32 ∧ (region outPubPtr 528 ⋆ Rpub) m14
                          | some pub => r.1 = 1#32 ∧ ∃ nLimbs e nBits nLimbsCnt,
                              nLimbs.length = rsaMaxLimbs ∧
                              rsaPubKeyStructValid nLimbs e nBits nLimbsCnt = true ∧
                              rsaPubKeyOfStruct nLimbs e nBits = pub ∧
                              (BsslRsaPubKeyMem nLimbs e nBits nLimbsCnt outPubPtr ⋆ Rpub) m14)
                        (by
                          dsimp only [bsslRsaParsePublicKeyDerSpec, vals, Arg.val, lift2]
                          rw [hsext1, h528]
                          have hneAll : ¬ (bitsCbs.data + 1#64 = 0#64 ∨ outPubPtr = 0#64) := by
                            rw [hinnerDataEq]
                            intro h; rcases h with h | h; exact hinnerNe h; exact ho0 h
                          rw [ite_eq_right hneAll]
                          refine ⟨innerBs, Rpub, hinnerLenEq.symm, by rw [hinnerDataEq]; omega,
                            hNull13, hm13Out, hfbInner, ?_⟩
                          cases hp : parseRsaPublicKeyDer innerBs with
                          | none => exact fun _ h => ⟨rfl, h⟩
                          | some pub =>
                            exact fun m14 nL e nb nl h1 h2 h3 h4 =>
                              ⟨rfl, nL, e, nb, nl, h1, h2, h3, h4⟩)
                        fun ⟨rcP, ⟨⟩⟩ m14 hpostP => by
                          rw [hspkiEqPub] at hMatch
                          cases hp : parseRsaPublicKeyDer innerBs with
                          | none =>
                            rw [hp] at hpostP hMatch; rcases hpostP with ⟨rfl, hm14⟩
                            exact hunwind 0#32 (region outPubPtr 528) m14 hm14 hMatch
                          | some pub =>
                            rw [hp] at hpostP hMatch
                            rcases hpostP with ⟨rfl, nL, e, nb, nl, h1, h2, h3, hm14⟩
                            exact hunwind 1#32 (BsslRsaPubKeyMem nL e nb nl outPubPtr) m14 hm14
                              fun mT hmT => hMatch mT nL e nb nl h1 h2 h3 hmT

private theorem spki_dom_top_init {topPtr : BitVec 64} {v0 v1 : BitVec 64}
    {topCbs : CBS} {mO mR m1 m2 : Mem 64}
    (htopCells : (cell64 topPtr v0 ⋆ cell64 (topPtr + 8#64) v1 ⋆ Eq mO ⋆ Eq mR) m1)
    (hm2 : (cell64 topPtr topCbs.data ⋆ (cell64 (topPtr + 8#64) topCbs.len ⋆
      (Eq mO ⋆ Eq mR))) m2) :
    ∀ a, a ∈ m1 ↔ a ∈ m2 := by
  have h2c : (Eq (topCbs.At topPtr) ⋆ (Eq mO ⋆ Eq mR)) m2 := by
    rw [cbs_At_eq_sep (p := topPtr)]; fperm hm2
  have h1r : (region topPtr 16 ⋆ (Eq mO ⋆ Eq mR)) m1 := by
    have h1 := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h))
      (by fperm htopCells : (cell64 topPtr _ ⋆ _) m1)
    have h2 := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h))
      (by fperm h1 : (cell64 (topPtr + 8#64) _ ⋆ _) m1)
    have hr16 := region_split (a := topPtr) (n1 := 8) (n2 := 8) (by decide)
    rw [show (16 : Nat) = 8 + 8 from rfl, hr16]; fperm h2
  exact sep_same_dom (fun _ _ ha hb => cbs_region_same_dom ha hb)
    (fun _ _ ha hb k => by
      rcases sep_iff.mp ha with ⟨_, _, hu1, _, rfl, rfl⟩
      rcases sep_iff.mp hb with ⟨_, _, hu2, _, rfl, rfl⟩
      rw [← hu1, ← hu2]) h1r h2c

/-- FrameCalc V2.9 WP proof for `bssl_rsa_parse_spki_der`. -/
public theorem bssl_rsa_parse_spki_der_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro))
    (hEq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hPub : Γ.Has "bssl_rsa_parse_public_key_der" (bsslRsaParsePublicKeyDerSpec ro)) :
    ∀ a m Q X, bsslRsaParseSpkiDerSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_parse_spki_der_body a m Q X := by
  rintro ⟨spkiPtr, spkiLen, outPubPtr, ⟨⟩⟩ m Q X ⟨hRo, hDisj, hspec⟩
  unfold Func.wpRoInd bssl_rsa_parse_spki_der_body
  by_cases hs0 : spkiPtr = 0#64
  · subst hs0; rw [ite_eq_left (Or.inl rfl)] at hspec; sym => fsteps_nogrp
  by_cases ho0 : outPubPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec; sym => fsteps_nogrp
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hs0 h; exact ho0 h)] at hspec
  rcases hspec with ⟨spkiBs, R, hspkiL, hspkiFit, hNull, hmOut, hrSpki, hMatch⟩
  have h528 : bsslRsaPubKeyBytes = 528 := rfl
  rw [h528] at hmOut hMatch
  obtain ⟨mR, hmSplit, hR⟩ := sep_exists_split (by fperm hmOut : (R ⋆ region outPubPtr 528) m)
  obtain ⟨mO, hmSplit2, hOutReg⟩ := sep_exists_split (by fperm hmSplit :
    (region outPubPtr 528 ⋆ Eq mR) m)
  have hmEq : (Eq mO ⋆ Eq mR) m := by fperm hmSplit2
  have hTag30 : UInt8.ofBitVec (Arg.var (t := i8) (BitVec.setWidth 8 (48 : BitVec 32))).val =
      0x30 := rfl
  have hTag06 : UInt8.ofBitVec (Arg.var (t := i8) (BitVec.setWidth 8 (6 : BitVec 32))).val =
      0x06 := rfl
  have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  sym => fstep; fstep; fstep; fstep; tactic =>
    -- 1. Stack allocate CBS top, init {spkiPtr, spkiLen}, and CBS spki
    refine wpRoInd_sa_cbs_zero hmEq fun topPtr m1 hm1 hDisj1 hNull1 doneT hdoneT => ?_
    obtain ⟨hNull1', htopNe⟩ := hNull1 hNull
    obtain ⟨v0, v1, hm1c⟩ := region_to_array64 2 topPtr _ m1 (by decide) hm1
    have htopCells : (cell64 topPtr (v0[0]'(by simp [v1])) ⋆
        cell64 (topPtr + 8#64) (v0[1]'(by simp [v1])) ⋆ Eq mO ⋆ Eq mR) m1 := by
      rcases v0 with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at v1; done)
      simp only [array64, sep_emp] at hm1c; fperm hm1c
    clear hm1 hm1c
    let topCbs : CBS := ⟨spkiPtr, spkiLen⟩
    sym => fstep; fstep; fstep; tactic =>
      rename_i m2 hm2
      have hdom2 : ∀ a, a ∈ m1 ↔ a ∈ m2 := spki_dom_top_init (topCbs := topCbs) htopCells hm2
      obtain ⟨hDisj2, hNull2fn⟩ := spki_same_dom_preserves hdom2
      have hNull2 : x509NullReserved ro m2 := hNull2fn hNull1'
      have hm2c : (Eq (topCbs.At topPtr) ⋆ Eq mO ⋆ Eq mR) m2 := by
        rw [cbs_At_eq_sep (p := topPtr)]; fperm hm2
      refine wpRoInd_sa_cbs_zero hm2c fun spkiCbsPtr m3 hm3 hDisj3 hNull3 doneS hdoneS => ?_
      obtain ⟨hNull3', hspkiCbsNe⟩ := hNull3 hNull2
      have hDisj3m : m3.inter ro.mem = ∅ := hDisj3 (hDisj2 (hDisj1 hDisj))
      have hfailS : ∀ (m_f : Mem 64), parseRsaSpkiDer spkiBs = none →
          (Eq mO ⋆ Eq mR ⋆ region spkiCbsPtr 16 ⋆ region topPtr 16) m_f →
          doneS (0#32, ()) m_f := fun m_f hpNone hmf => by
        rw [hpNone] at hMatch
        exact hdoneS (0#32, ()) m_f (Eq mO ⋆ Eq mR ⋆ region topPtr 16) (by fperm hmf)
          fun mS hmS => hdoneT (0#32, ()) mS (Eq mO ⋆ Eq mR) (by fperm hmS) fun mT hmT => by
            sym => fsteps_nogrp; tactic =>
              rcases sep_iff.mp hmT with ⟨_, _, hu, hd, rfl, rfl⟩
              exact sep_iff.mpr ⟨mO, mR, hu, hd, hOutReg, hR⟩
      have hfb3 : X509FrameBytesReadable ro m3 (Eq mO ⋆ Eq mR) spkiPtr spkiBs := by
        have h := spki_frame_of_spki (off := 0) (len := spkiBs.length) hR
          (fun hd => hDisj3 (hDisj2 (hDisj1 hd))) hrSpki (by omega) (by omega)
        simp only [List.drop_zero, List.take_length, BitVec.add_zero] at h
        exact spki_frame_extend h
      sym => fstep; tactic =>
        -- 2. bssl_der_get_tlv(&top, 0x30, &spki)
        refine wpRoInd_call_der_get_tlv hDer htopNe hspkiCbsNe hs0 hspkiL (by fperm hm3) hfb3
          (fun hNone => by
            rw [hTag30] at hNone
            have hpNone : parseRsaSpkiDer spkiBs = none := by unfold parseRsaSpkiDer; rw [hNone]
            sym => fsteps_nogrp; tactic =>
              have h1 := cbs_At_to_region (p := topPtr) (by fperm hm3)
              exact hfailS m3 hpNone (by fperm h1))
          (fun spkiInner rest0 m4 hSome0 _ hSum0 hSpkiEq _ hm4 hdom4 _ _ => ?_)
        rw [hTag30] at hSome0
        obtain ⟨hDisj4, hNull4fn⟩ := spki_same_dom_preserves hdom4
        have hNull4 : x509NullReserved ro m4 := hNull4fn hNull3'
        have hDisj4m : m4.inter ro.mem = ∅ := hDisj4 hDisj3m
        cases hrest0 : rest0 with
        | cons r0 rs0 =>
          have hlenNe : BitVec.ofNat 64 rest0.length ≠ 0#64 := by
            intro h; have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest0.length < 2 ^ 64)] at this
            rw [hrest0] at this; simp at this
          have hpNone : parseRsaSpkiDer spkiBs = none := by
            unfold parseRsaSpkiDer; rw [hSome0, hrest0]
          sym => fsteps_nogrp; tactic =>
            have h1 := cbs_At_to_region (p := topPtr) (by fperm hm4)
            have h2 := cbs_At_to_region (p := spkiCbsPtr) (by fperm h1)
            exact hfailS m4 hpNone (by fperm h2)
        | nil =>
          rw [hrest0] at hSum0 hSpkiEq hm4
          let hdr0 := spkiBs.length - (spkiInner.length + 0)
          have hSpkiEq' : spkiInner = (spkiBs.drop hdr0).take spkiInner.length := by
            simpa [hdr0] using hSpkiEq
          obtain ⟨hspkiInNe, hspkiInFit⟩ := spki_ptr_add_ne_zero spkiPtr hdr0 spkiBs.length hs0
            (by omega) hspkiFit
          rw [show spkiBs.length - hdr0 = spkiInner.length by omega] at hspkiInFit
          let topCbs' : CBS := ⟨spkiPtr + BitVec.ofNat 64 hdr0 + BitVec.ofNat 64 spkiInner.length,
            0#64⟩
          let spkiCbs : CBS := ⟨spkiPtr + BitVec.ofNat 64 hdr0, BitVec.ofNat 64 spkiInner.length⟩
          sym => fstep; fstep; fstep; fstep; fstep; fstep; tactic =>
            -- 3. Stack allocate CBS alg, oid, null_p
            refine wpRoInd_sa_cbs_zero hm4 fun algPtr m5 hm5 hDisj5 hNull5 doneA hdoneA => ?_
            obtain ⟨hNull5', halgNe⟩ := hNull5 hNull4
            refine wpRoInd_sa_cbs_zero hm5 fun oidPtr m6 hm6 hDisj6 hNull6 doneO hdoneO => ?_
            obtain ⟨hNull6', hoidNe⟩ := hNull6 hNull5'
            refine wpRoInd_sa_cbs_zero hm6 fun nullPtr m7 hm7 hDisj7 hNull7 doneN hdoneN => ?_
            obtain ⟨hNull7', hnullNe⟩ := hNull7 hNull6'
            have hDisj7m : m7.inter ro.mem = ∅ := hDisj7 (hDisj6 (hDisj5 hDisj4m))
            have hfailN : ∀ (m_f : Mem 64), parseRsaSpkiDer spkiBs = none →
                (Eq mO ⋆ Eq mR ⋆ region nullPtr 16 ⋆ region oidPtr 16 ⋆
                  region algPtr 16 ⋆ region spkiCbsPtr 16 ⋆ region topPtr 16) m_f →
                doneN (0#32, ()) m_f := fun m_f hpNone hmf =>
              hdoneN (0#32, ()) m_f
                (Eq mO ⋆ Eq mR ⋆ region oidPtr 16 ⋆ region algPtr 16 ⋆
                  region spkiCbsPtr 16 ⋆ region topPtr 16) (by fperm hmf) fun mN hmN =>
                hdoneO (0#32, ()) mN
                  (Eq mO ⋆ Eq mR ⋆ region algPtr 16 ⋆ region spkiCbsPtr 16 ⋆ region topPtr 16)
                  (by fperm hmN) fun mO_ hmO_ =>
                  hdoneA (0#32, ()) mO_
                    (Eq mO ⋆ Eq mR ⋆ region spkiCbsPtr 16 ⋆ region topPtr 16)
                    (by fperm hmO_) fun mA hmA => hfailS mA hpNone (by fperm hmA)
            let Ralg := region nullPtr 16 ⋆ region oidPtr 16 ⋆ Eq (topCbs'.At topPtr) ⋆
              Eq mO ⋆ Eq mR
            have hfbSpki7 : X509FrameBytesReadable ro m7 Ralg spkiCbs.data spkiInner := by
              have h := spki_frame_of_spki (off := hdr0) (len := spkiInner.length) hR
                (fun _ => hDisj7m) hrSpki (by omega) (by omega)
              rw [← hSpkiEq'] at h
              exact spki_frame_extend h
            sym => fstep; tactic =>
              -- 4. bssl_der_get_tlv(&spki, 0x30, &alg)
              refine wpRoInd_call_der_get_tlv hDer hspkiCbsNe halgNe hspkiInNe
                (by simp [spkiCbs, Nat.mod_eq_of_lt (by omega : spkiInner.length < 2 ^ 64)])
                (by dsimp only [Ralg, topCbs', spkiCbs]; fperm hm7) hfbSpki7
                (fun hNone => by
                  rw [hTag30] at hNone
                  have hpNone : parseRsaSpkiDer spkiBs = none := by
                    unfold parseRsaSpkiDer; simp only [hSome0, hrest0, hNone]
                  sym => fsteps_nogrp; tactic =>
                    have h1 := cbs_At_to_region (p := topPtr) (by fperm hm7)
                    have h2 := cbs_At_to_region (p := spkiCbsPtr) (by fperm h1)
                    exact hfailN m7 hpNone (by fperm h2))
                (fun algBs spki1Bs m8 hSome1 _ hSum1 hAlgEq hSpki1Eq hm8 hdom8 _ _ => ?_)
              rw [hTag30] at hSome1
              obtain ⟨hDisj8, hNull8fn⟩ := spki_same_dom_preserves hdom8
              have hNull8 : x509NullReserved ro m8 := hNull8fn hNull7'
              have hDisj8m : m8.inter ro.mem = ∅ := hDisj8 hDisj7m
              let hdr1 := spkiInner.length - (algBs.length + spki1Bs.length)
              obtain ⟨halgDataNe, halgFit⟩ := spki_ptr_add_ne_zero spkiCbs.data hdr1
                spkiInner.length hspkiInNe (by omega) hspkiInFit
              obtain ⟨hspki1DataNe, _⟩ := spki_ptr_add_ne_zero spkiCbs.data
                (hdr1 + algBs.length) spkiInner.length hspkiInNe (by omega) hspkiInFit
              let spki1Cbs : CBS := ⟨spkiCbs.data + BitVec.ofNat 64 hdr1 +
                BitVec.ofNat 64 algBs.length, BitVec.ofNat 64 spki1Bs.length⟩
              let algCbs : CBS := ⟨spkiCbs.data + BitVec.ofNat 64 hdr1,
                BitVec.ofNat 64 algBs.length⟩
              have halgDerEq : algBs = (spkiBs.drop (hdr0 + hdr1)).take algBs.length := by
                have h := spki_list_slice_compose spkiBs hdr0 spkiInner.length hdr1 algBs.length
                  (by omega)
                rw [← hSpkiEq'] at h; exact hAlgEq.trans h
              have hspki1DerEq : spki1Bs =
                  (spkiBs.drop (hdr0 + (hdr1 + algBs.length))).take spki1Bs.length := by
                have h := spki_list_slice_compose spkiBs hdr0 spkiInner.length
                  (hdr1 + algBs.length) spki1Bs.length (by omega)
                rw [← hSpkiEq', List.take_of_length_le (by rw [List.length_drop]; omega)] at h
                exact hSpki1Eq.trans h
              let Roid := Eq (spki1Cbs.At spkiCbsPtr) ⋆ region nullPtr 16 ⋆
                Eq (topCbs'.At topPtr) ⋆ Eq mO ⋆ Eq mR
              have hfbAlg8 : X509FrameBytesReadable ro m8 Roid algCbs.data algBs := by
                have h := spki_frame_of_spki (off := hdr0 + hdr1) (len := algBs.length) hR
                  (fun _ => hDisj8m) hrSpki (by omega) (by omega)
                rw [← halgDerEq, BitVec.ofNat_add, ← BitVec.add_assoc] at h
                exact spki_frame_extend h
              sym => fstep; fstep; fstep; tactic =>
                -- 5. bssl_der_get_tlv(&alg, 0x06, &oid)
                refine wpRoInd_call_der_get_tlv hDer halgNe hoidNe halgDataNe
                  (by simp [algCbs, Nat.mod_eq_of_lt (by omega : algBs.length < 2 ^ 64)])
                  (by dsimp only [Roid, Ralg] at hm8 ⊢; fperm hm8) hfbAlg8
                  (fun hNone => by
                    rw [hTag06] at hNone
                    have hpNone : parseRsaSpkiDer spkiBs = none := by
                      unfold parseRsaSpkiDer; simp only [hSome0, hrest0, hSome1, hNone]
                    sym => fsteps_nogrp; tactic =>
                      have h1 := cbs_At_to_region (p := spkiCbsPtr) (by fperm hm8)
                      have h2 := cbs_At_to_region (p := algPtr) (by fperm h1)
                      have h3 := cbs_At_to_region (p := topPtr)
                        (by dsimp only [Ralg] at h2; fperm h2)
                      exact hfailN m8 hpNone (by fperm h3))
                  (fun oidBs alg1Bs m9 hSome2 _ hSum2 hOidEq hAlg1Eq hm9 hdom9 _ _ => ?_)
                rw [hTag06] at hSome2
                obtain ⟨hDisj9, hNull9fn⟩ := spki_same_dom_preserves hdom9
                have hNull9 : x509NullReserved ro m9 := hNull9fn hNull8
                have hDisj9m : m9.inter ro.mem = ∅ := hDisj9 hDisj8m
                let hdr2 := algBs.length - (oidBs.length + alg1Bs.length)
                obtain ⟨halg1DataNe, _⟩ := spki_ptr_add_ne_zero algCbs.data
                  (hdr2 + oidBs.length) algBs.length halgDataNe (by omega)
                  (by dsimp only [algCbs]; omega)
                let alg1Cbs : CBS := ⟨algCbs.data + BitVec.ofNat 64 hdr2 +
                  BitVec.ofNat 64 oidBs.length, BitVec.ofNat 64 alg1Bs.length⟩
                let oidCbs : CBS := ⟨algCbs.data + BitVec.ofNat 64 hdr2,
                  BitVec.ofNat 64 oidBs.length⟩
                have hoidDerEq : oidBs =
                    (spkiBs.drop (hdr0 + hdr1 + hdr2)).take oidBs.length := by
                  have h := spki_list_slice_compose spkiBs (hdr0 + hdr1) algBs.length hdr2
                    oidBs.length (by omega)
                  rw [← halgDerEq] at h; exact hOidEq.trans h
                have halg1DerEq : alg1Bs =
                    (spkiBs.drop (hdr0 + hdr1 + (hdr2 + oidBs.length))).take alg1Bs.length := by
                  have h := spki_list_slice_compose spkiBs (hdr0 + hdr1) algBs.length
                    (hdr2 + oidBs.length) alg1Bs.length (by omega)
                  rw [← halgDerEq, List.take_of_length_le (by rw [List.length_drop]; omega)] at h
                  exact hAlg1Eq.trans h
                have hfail9 : parseRsaSpkiDer spkiBs = none → doneN (0#32, ()) m9 := fun hpNone =>
                  by
                    have h1 := cbs_At_to_region (p := algPtr) (by fperm hm9)
                    have h2 := cbs_At_to_region (p := oidPtr) (by fperm h1)
                    have h3 := cbs_At_to_region (p := spkiCbsPtr)
                      (by dsimp only [Roid] at h2; fperm h2)
                    have h4 := cbs_At_to_region (p := topPtr) (by fperm h3)
                    exact hfailN m9 hpNone (by fperm h4)
                -- 6. Check oid.len == 9 && bssl_ct_memeq(oid.data, k_oid_rsa_encryption, 9) == 1
                by_cases hoid9 : oidBs.length ≠ 9
                · have hne9 : BitVec.ofNat 64 oidBs.length ≠ 9#64 := fun h => by
                    have := congrArg BitVec.toNat h
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oidBs.length < 2 ^ 64)]
                      at this
                    exact hoid9 this
                  have hpNone : parseRsaSpkiDer spkiBs = none := by
                    unfold parseRsaSpkiDer; simp only [hSome0, hrest0, hSome1, hSome2]
                    have hneO : oidBs ≠ kOidRsaEncryption := fun h => hoid9 (by rw [h]; rfl)
                    simp [hneO]
                  sym => fsteps_nogrp; tactic => exact hfail9 hpNone
                · have hoidEq9 : oidBs.length = 9 := Classical.not_not.mp hoid9
                  have hbv9 : BitVec.ofNat 64 oidBs.length = 9#64 := by rw [hoidEq9]
                  obtain ⟨roOidPtr, RroOid, hroOidAddr, hroOidMem⟩ := hRo.2
                  have hrOid9 : BytesReadable ro m9 oidCbs.data oidBs := by
                    have h := spki_frame_of_spki (off := hdr0 + hdr1 + hdr2) (len := oidBs.length)
                      hR (fun _ => hDisj9m) hrSpki (by omega) (by omega)
                    rw [← hoidDerEq, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc,
                      ← BitVec.add_assoc] at h
                    exact bytesReadable_of_frame (by dsimp only [Roid] at hm9; fperm hm9 :
                      (_ ⋆ Eq mR) m9) h
                  sym => fsteps_nogrp; tactic =>
                    refine rsa_wpRoInd_call_has (hint := .auto) hEq
                      (fun r m10 => r.1 = (if oidBs = kOidRsaEncryption then 1#64 else 0#64) ∧
                        m9 = m10)
                      (by
                        dsimp only [bsslCtMemeqSpec, vals, Arg.val, lift2]
                        rw [hsext0, BitVec.add_zero]
                        exact ⟨oidBs, kOidRsaEncryption, hoidEq9, rfl, hrOid9,
                          Or.inr ⟨hDisj9m, RroOid, hroOidMem⟩, ⟨rfl, rfl⟩⟩)
                      fun ⟨eqOid, ⟨⟩⟩ m10 ⟨heqOid, hm10⟩ => by
                        subst heqOid; cases hm10
                        by_cases hoidOk : oidBs = kOidRsaEncryption
                        · rw [ite_eq_left hoidOk]
                          let Rbase := Eq (oidCbs.At oidPtr) ⋆ Eq (topCbs'.At topPtr) ⋆ Eq mR
                          sym => fstep; fstep; tactic =>
                            refine spki_after_oid_wp (alg1Cbs := alg1Cbs) (spki1Cbs := spki1Cbs)
                              (Rbase := Rbase) (alg1Off := hdr0 + hdr1 + (hdr2 + oidBs.length))
                              (spki1Off := hdr0 + (hdr1 + algBs.length)) hDer hPub hs0 ho0 halgNe
                              hnullNe hspkiCbsNe hspkiFit (by rwa [hrest0] at hSome0) hSome1 hSome2
                              hoidOk
                              (by dsimp only [alg1Cbs]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                                  exact halg1DataNe)
                              (by dsimp only [spki1Cbs]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                                  exact hspki1DataNe)
                              (by omega) (by omega)
                              (by dsimp only [alg1Cbs, algCbs, spkiCbs]; congr 1
                                  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
                                    ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
                                  congr 1; congr 1; omega)
                              (by dsimp only [spki1Cbs, spkiCbs]; congr 1
                                  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
                                    ← BitVec.ofNat_add])
                              halg1DerEq hspki1DerEq hNull9 hDisj9m hOutReg
                              (by dsimp only [Rbase, Roid] at hm9 ⊢; fperm hm9)
                              (fun off len m_cur hle hd =>
                                spki_frame_extend (spki_frame_of_spki hR (fun _ => hd) hrSpki hle
                                  (by omega)))
                              hMatch (fun rc Pout m_f hmf hQr => by
                                have h1 := cbs_At_to_region (p := oidPtr)
                                  (by dsimp only [Rbase] at hmf; fperm hmf)
                                have h2 := cbs_At_to_region (p := topPtr) (by fperm h1)
                                exact hdoneN (rc, ()) m_f
                                  (Pout ⋆ Eq mR ⋆ region oidPtr 16 ⋆ region algPtr 16 ⋆
                                    region spkiCbsPtr 16 ⋆ region topPtr 16) (by fperm h2)
                                  fun _ h => hdoneO (rc, ()) _
                                    (Pout ⋆ Eq mR ⋆ region algPtr 16 ⋆ region spkiCbsPtr 16 ⋆
                                      region topPtr 16) (by fperm h) fun _ h =>
                                    hdoneA (rc, ()) _
                                      (Pout ⋆ Eq mR ⋆ region spkiCbsPtr 16 ⋆ region topPtr 16)
                                      (by fperm h) fun _ h =>
                                      hdoneS (rc, ()) _ (Pout ⋆ Eq mR ⋆ region topPtr 16)
                                        (by fperm h) fun _ h =>
                                        hdoneT (rc, ()) _ (Pout ⋆ Eq mR) (by fperm h)
                                          fun mT h => by
                                            sym => fsteps_nogrp; tactic =>
                                              exact sep_mono_r (fun _ heq => heq ▸ hR) h)
                        · rw [ite_eq_right hoidOk]
                          have hpNone : parseRsaSpkiDer spkiBs = none := by
                            unfold parseRsaSpkiDer
                            simp only [hSome0, hrest0, hSome1, hSome2]; simp [hoidOk]
                          sym => fsteps_nogrp; tactic => exact hfail9 hpNone

#assert_std3 bssl_rsa_parse_spki_der_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
