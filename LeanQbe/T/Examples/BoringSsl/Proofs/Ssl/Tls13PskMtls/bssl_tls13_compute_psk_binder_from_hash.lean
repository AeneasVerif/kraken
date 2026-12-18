/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_compute_psk_binder_from_hash`

Proves RFC 8446 §4.2.11.2 / §7.1 PSK binder derivation from a pre-computed truncated
`ClientHello` transcript hash (`early_secret -> binder_key -> finished_key -> HMAC(finished_key,
trunc_hash)`), including constant-time-safe stack secret zeroization of `early`, `bkey`, and
`fkey`, refining `Ref.PskMtls.computePskBinderFromHash`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open scoped LeanQbe.T.FC

private theorem pmKdf_computePskBinderFromHash_eq (h : Tls13Hash) (psk th : List UInt8) :
    computePskBinderFromHash (pmKdf h) psk th =
      let early := h.hkdfExtract (List.replicate h.digestLen 0) psk
      let bkey := Tls13.deriveSecret h early Tls13.labelResBinder h.emptyHash
      let fkey := Tls13.hkdfExpandLabel h bkey Tls13.labelFinished [] h.digestLen
      h.hmac fkey th := by
  dsimp only [computePskBinderFromHash, deriveBinderKey, deriveEarlySecret, pskDeriveSecret,
    pskHkdfExpandLabel, pmKdf, Tls13.deriveSecret, Tls13.hkdfExpandLabel, Tls13Hash.emptyHash]
  rw [Proofs.Ref.PskMtls.encodeHkdfLabel_eq_cbsCbb,
    Proofs.Ref.PskMtls.encodeHkdfLabel_eq_cbsCbb]
  have h1 : Ref.PskMtls.labelResBinder = Tls13.labelResBinder := by decide
  have h2 : Ref.PskMtls.labelFinished = Tls13.labelFinished := by decide
  rw [h1, h2]

private theorem region48_split_h {p : BitVec 64} (h : Tls13Hash) :
    region p 48 = (region p h.digestLen ⋆ region (p + BitVec.ofNat 64 h.digestLen)
      (48 - h.digestLen)) := by
  cases h <;> exact RegionBytes.region_split_eq (by decide) (by decide)

private theorem region48_merge_h {p : BitVec 64} {bs : List UInt8} (h : Tls13Hash)
    (hl : bs.length = h.digestLen) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (bs.At p) ⋆ region (p + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ F) m) :
    (region p 48 ⋆ F) m := by
  have h1 : (region p h.digestLen ⋆
      (region (p + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆ F)) m :=
    sep_mono (fun _ heq => ⟨bs, hl, heq.symm⟩) (by fperm hm : (Eq (bs.At p) ⋆ _) m)
  rw [region48_split_h h]
  fperm h1

private theorem sep_inter_ro_empty {ro : RoState} {P Q : Mem 64 → Prop} {m : Mem 64}
    (hP : ∀ m1, P m1 → m1.inter ro.mem = ∅) (hQ : ∀ m2, Q m2 → m2.inter ro.mem = ∅)
    (hm : (P ⋆ Q) m) : m.inter ro.mem = ∅ := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, _, hm1, hm2⟩
  refine mem_inter_empty_iff.mpr fun addr haddr => ?_
  rcases mem_union_iff.mp haddr with ha | ha
  · exact mem_inter_empty_iff.mp (hP m1 hm1) addr ha
  · exact mem_inter_empty_iff.mp (hQ m2 hm2) addr ha

private theorem sep5_inter_ro_empty {ro : RoState} {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (hA : ∀ m1, A m1 → m1.inter ro.mem = ∅) (hB : ∀ m1, B m1 → m1.inter ro.mem = ∅)
    (hC : ∀ m1, C m1 → m1.inter ro.mem = ∅) (hD : ∀ m1, D m1 → m1.inter ro.mem = ∅)
    (hE : ∀ m1, E m1 → m1.inter ro.mem = ∅)
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E) m) : m.inter ro.mem = ∅ :=
  sep_inter_ro_empty hA (fun _ h1 => sep_inter_ro_empty hB (fun _ h2 =>
    sep_inter_ro_empty hC (fun _ h3 => sep_inter_ro_empty hD hE h3) h2) h1) (by fperm hm)

private theorem bytesReadable_of_sep_m0 {ro : RoState} {m0 m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {F : Mem 64 → Prop}
    (hbr : BytesReadable ro m0 p bs) (hdisj : m.inter ro.mem = ∅)
    (hm : (Eq m0 ⋆ F) m) : BytesReadable ro m p bs := by
  rcases hbr with ⟨R, hR⟩ | ⟨_, R_ro, hroM⟩
  · left; exact ⟨R ⋆ F, by have := sep_mono (fun _ heq => heq ▸ hR) hm; fperm this⟩
  · right; exact ⟨hdisj, R_ro, hroM⟩

private theorem collapse_stack_layer {p : BitVec 64} {bs : List UInt8} {m0 m1 : Mem 64}
    {P : Mem 64 → Prop} (hl : bs.length = 48) (hP : P m0) (hm : (Eq m0 ⋆ bytes p bs) m1) :
    (region p 48 ⋆ P) m1 := by
  have h1 : (Eq m0 ⋆ region p 48) m1 :=
    sep_mono_r (fun _ h => ⟨bs, hl, h.symm⟩) hm
  have h2 := sep_mono (fun _ heq => heq ▸ hP) h1
  fperm h2

private theorem wpRoInd_stackalloc_zero48 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {m0 : Mem 64}
    {k : BitVec 64 → Cont rs → Expr Val Cont rs} {done : Tup Val rs → Expr Val Cont rs}
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem) (hdisj : m0.inter ro.mem = ∅)
    (hk : ∀ (p : BitVec 64) (m1 : Mem 64) (d : Cont rs),
      p ≠ 0#64 →
      m1.inter ro.mem = ∅ →
      (∀ mp, region p 48 mp → mp.inter ro.mem = ∅) →
      (region p 48 ⋆ Eq m0) m1 →
      (∀ r mo, (∃ mf, (Eq mf ⋆ region p 48) mo ∧ wpRoInd ro Γ Ψ Q X (done r) mf) → d r mo) →
      wpRoInd ro Γ Ψ
        (fun r mo => ∃ mf, (Eq mf ⋆ region p 48) mo ∧ Q r mf)
        (fun f cs xs => X f cs xs ⋆ region p 48)
        (k p d) m1) :
    wpRoInd ro Γ Ψ Q X
      (.stackalloc 48 1 (fun p d =>
        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var p)
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p, Arg.imm 8#64, ()) } fun a1 =>
            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a1.fst)
              (.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.imm 16#64, ()) } fun a2 =>
                .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a2.fst)
                  (.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p, Arg.imm 24#64, ()) } fun a3 =>
                    .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a3.fst)
                      (.let_ { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var p, Arg.imm 32#64, ()) } fun a4 =>
                        .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a4.fst)
                          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                                   args := (Arg.var p, Arg.imm 40#64, ()) } fun a5 =>
                            .store (t := i64) (Arg.imm (0#64 : Val i64)) (Arg.var a5.fst)
                              (k p d)))))))
        done) m0 := by
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p bs _ hbs hro m_all hm_all d hd => ?_
  have hpNz : p ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hro
  have hdisjAll : m_all.inter ro.mem = ∅ := inter_ro_empty_of_sep_bytes hdisj hm_all hro
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      rename_i m1 pk6 _ hpk6 hm1 hdisj1
      have hlen6 : pk6.length = 48 := by omega
      have hreg : (region p 48 ⋆ Eq m0) m1 := collapse_stack_layer hlen6 rfl hm1
      have hroReg := region_inter_ro_of_mem_disj hdisj1 hreg
      exact hk p m1 d hpNz hdisj1 hroReg hreg hd

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_compute_psk_binder_from_hash`. -/
public theorem bssl_tls13_compute_psk_binder_from_hash_wp (ro : RoState) (Γ : Env)
    (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hRo : Tls13PskMtlsRo ro)
    (hValid : Γ.Has "pm_valid_cipher" pmValidCipherSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hExtract : Γ.Has "bssl_hs_hkdf_extract" (bsslHsHkdfExtractSpec ro))
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hHmac : Γ.Has "pm_hmac_hash" (pmHmacHashSpec ro)) :
    ∀ a m Q X, bsslTls13ComputePskBinderFromHashSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_compute_psk_binder_from_hash_body a m Q X := by
  rintro ⟨cid, pskPtr, pskLen, thPtr, outPtr, outLenPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ComputePskBinderFromHashSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_compute_psk_binder_from_hash_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    sym =>
      fsteps; ftactic =>
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]
        cases hcid : cipherIdToCipher? cid with
        | none =>
          rw [hcid] at hPre; dsimp only at hPre
          rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
        | some c =>
          rw [hcid] at hPre; dsimp only at hPre
          rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at hPre
          have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
            rcases cipherIdToCipher?_some_cases hcid with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rw [ite_eq_left hval]
          by_cases hp : pskPtr = 0#64 <;> (try subst hp) <;>
          by_cases hl : pskLen = 0#64 <;> (try subst hl) <;>
          by_cases ht : thPtr = 0#64 <;> (try subst ht) <;>
          by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l
    clear hm_l
    sym =>
      fsteps; ftactic =>
        have hPost := hK _ (by assumption)
        refine FC.Head.head_wpRoInd_call rfl (hValid _ _ _ _ ?_)
        dsimp only [pmValidCipherSpec, vals, Arg.val]
        cases hcid : cipherIdToCipher? cid with
        | none =>
          rw [hcid] at hPost; dsimp only at hPost
          rw [ite_eq_right (cipherIdToCipher?_none_ne hcid)]; sym => fsteps
        | some c =>
          rw [hcid] at hPost; dsimp only at hPost
          have hcases := cipherIdToCipher?_some_cases hcid
          have hval : cid = 0x1301#16 ∨ cid = 0x1302#16 ∨ cid = 0x1303#16 := by
            rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          rw [ite_eq_left hval]
          by_cases hbad : pskPtr = 0#64 ∨ pskLen = 0#64 ∨ thPtr = 0#64 ∨
              outPtr = 0#64 ∨ outLenPtr = 0#64
          · rw [ite_eq_left hbad] at hPost
            rcases hbad with rfl | rfl | rfl | rfl | hbad
            · sym => fsteps
            · by_cases hp : pskPtr = 0#64 <;> (try subst hp) <;> sym => fsteps
            · by_cases hp : pskPtr = 0#64 <;> (try subst hp) <;>
              by_cases hl : pskLen = 0#64 <;> (try subst hl) <;> sym => fsteps
            · by_cases hp : pskPtr = 0#64 <;> (try subst hp) <;>
              by_cases hl : pskLen = 0#64 <;> (try subst hl) <;>
              by_cases ht : thPtr = 0#64 <;> (try subst ht) <;> sym => fsteps
            · exact absurd hbad hol
          · rw [ite_eq_right hbad] at hPost
            rcases not_or.mp hbad with ⟨hpskNz, hr1⟩
            rcases not_or.mp hr1 with ⟨hplenNz, hr2⟩
            rcases not_or.mp hr2 with ⟨hthNz, hr3⟩
            rcases not_or.mp hr3 with ⟨houtNz, _⟩
            rcases hPost with ⟨pskBs, thBs, R, hdisj, hpskL, hpskLt, hthL, hm0, hbrPsk, hbrTh, hQ⟩
            -- Step the 6 null checks and land on the `hlen` group
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep
              fstep; fstep; fstep; fstep; fstep; fstep
              ftactic =>
              -- Join invariant for `hlen` group
              refine FC.Head.wpRoInd_join_group
                (fun (xs : Tup Val [i64]) m_in => xs.fst = BitVec.ofNat 64 c.hash.digestLen ∧
                  m_in = Mem.storeInt m outLenPtr 8 (0#64).toInt) ?_ ?_
              · -- Body of `hlen` group (proven ONCE for all 3 ciphers!)
                rintro _ ⟨hlenArg, ⟨⟩⟩ m_in ⟨rfl, rfl⟩
                -- Join invariant for `empty_h` group
                refine FC.Head.wpRoInd_join_group
                  (fun (xs : Tup Val [i64]) m_in => xs.fst ≠ 0#64 ∧
                    (∃ R_eh, (Eq (c.hash.emptyHash.At xs.fst) ⋆ R_eh) ro.mem) ∧
                    m_in = Mem.storeInt m outLenPtr 8 (0#64).toInt) ?_ ?_
                · -- Body of `empty_h` group (4 stackallocs + 8 calls, ONCE for all 3 ciphers!)
                  rintro _ ⟨pEh, ⟨⟩⟩ m_in ⟨hehNz, ⟨R_eh, hroEh⟩, rfl⟩
                  let h := c.hash
                  let hlenBv : BitVec 64 := BitVec.ofNat 64 h.digestLen
                  have hdisj' : (Mem.storeInt m outLenPtr 8 (0#64).toInt).inter ro.mem = ∅ := hdisj
                  have hro_m0 : ∀ m1, Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) m1 →
                      m1.inter ro.mem = ∅ := fun _ heq => heq ▸ hdisj'
                  have hdlTo : hlenBv.toNat = h.digestLen := by cases c <;> decide
                  have hdlNz : hlenBv ≠ 0#64 := by cases c <;> decide
                  have hdlLe48 : h.digestLen ≤ 48 := by cases c <;> decide
                  have hdlLtMax : h.digestLen < maxHashMsgBytes h := by cases c <;> decide
                  have hdlLe255 : ¬ 255 * h.digestLen < h.digestLen := by cases c <;> decide
                  obtain ⟨pRb, haRb, hnzRb, R_rb, hroRb⟩ :=
                    Tls13PskMtls.roHasBytes_to_ro_sep hRo.lbl_res_binder
                      (by decide : (Tls13.labelResBinder ++ [0]).take
                        Tls13.labelResBinder.length = Tls13.labelResBinder) (by decide)
                  obtain ⟨pFin, haFin, hnzFin, R_fin, hroFin⟩ :=
                    Tls13PskMtls.roHasBytes_to_ro_sep hRo.lbl_finished
                      (by decide : (Tls13.labelFinished ++ [0]).take
                        Tls13.labelFinished.length = Tls13.labelFinished) (by decide)
                  refine wpRoInd_stackalloc_zero48 hNullRo hdisj
                    fun pZ m1 dZ _ hdisj1 hro_regZ hm1 hdZ => ?_
                  refine wpRoInd_stackalloc_zero48 hNullRo hdisj1
                    fun pE m2 dE hpENz hdisj2 hro_regE hm2 hdE => ?_
                  refine wpRoInd_stackalloc_zero48 hNullRo hdisj2
                    fun pB m3 dB hpBNz hdisj3 hro_regB hm3 hdB => ?_
                  refine wpRoInd_stackalloc_zero48 hNullRo hdisj3
                    fun pF m4 dF hpFNz hdisj4 hro_regF hm4 hdF => ?_
                  have hm4_all : (region pZ 48 ⋆ region pE 48 ⋆ region pB 48 ⋆ region pF 48 ⋆
                      Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m4 := by
                    have h2 := sep_mono_r (fun _ heq => heq ▸ hm1) hm2
                    have h3 := sep_mono_r (fun _ heq => heq ▸ h2) hm3
                    have h4 := sep_mono_r (fun _ heq => heq ▸ h3) hm4
                    fperm h4
                  -- 1. bssl_memzero_u8(&zeros[0], 48)
                  sym => fsteps; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                    dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                    refine ⟨region pE 48 ⋆ region pB 48 ⋆ region pF 48 ⋆
                      Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt), by fperm hm4_all,
                      fun m5 hm5 => ?_⟩
                    have hm5_rZ : (region pZ 48 ⋆ region pE 48 ⋆ region pB 48 ⋆ region pF 48 ⋆
                        Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m5 := by
                      have := bytes_At_to_region
                        (List.length_replicate (n := 48) (a := (0 : UInt8))) hm5
                      fperm this
                    have hdisj5 : m5.inter ro.mem = ∅ :=
                      sep5_inter_ro_empty hro_regZ hro_regE hro_regB hro_regF
                        hro_m0 hm5_rZ
                    -- 2. bssl_hs_hkdf_extract
                    sym => fsteps; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hExtract _ _ _ _ ?_)
                      dsimp only [bsslHsHkdfExtractSpec, vals, Arg.val]
                      rw [add_sext0, add_sext0, hcid]; dsimp only
                      rw [ite_eq_left ⟨by rw [hdlTo]; exact hdlLtMax, by rwa [← hpskL]⟩]
                      have hm5_sp : (region pE h.digestLen ⋆
                          region (pE + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                          Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ region pB 48 ⋆
                          region pF 48 ⋆ Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m5 := by
                        rw [region48_split_h h] at hm5; fperm hm5
                      have hbrZ : BytesReadable ro m5 pZ (List.replicate h.digestLen 0) := by
                        have htake : (List.replicate 48 (0 : UInt8)).take h.digestLen =
                            List.replicate h.digestLen 0 := by
                          rw [List.take_replicate, Nat.min_eq_left hdlLe48]
                        rw [← htake]
                        exact bytesReadable_take h.digestLen (by decide) (Or.inl ⟨_, by fperm hm5⟩)
                      have hbrPsk5 : BytesReadable ro m5 pskPtr pskBs :=
                        bytesReadable_of_sep_m0 hbrPsk hdisj5
                          (by fperm hm5 : (Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆ _) m5)
                      refine ⟨pskBs, List.replicate h.digestLen 0,
                        region (pE + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                          Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ region pB 48 ⋆
                          region pF 48 ⋆ Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt),
                        hpskL, by rw [List.length_replicate, hdlTo], by fperm hm5_sp,
                        hbrPsk5, hbrZ, fun m6 hm6 => ?_⟩
                      let earlyBs := h.hkdfExtract (List.replicate h.digestLen 0) pskBs
                      have hearlyL : earlyBs.length = h.digestLen :=
                        Tls13Hash.hkdfExtract_length h _ _
                      have hm6_rE : (region pE 48 ⋆ Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                          region pB 48 ⋆ region pF 48 ⋆
                          Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m6 := by
                        have := region48_merge_h h hearlyL (by fperm hm6); fperm this
                      have hdisj6 : m6.inter ro.mem = ∅ :=
                        sep5_inter_ro_empty hro_regE hro_regZ hro_regB hro_regF
                          hro_m0
                          (by have := bytes_At_to_region
                                (List.length_replicate (n := 48) (a := (0 : UInt8)))
                                (by fperm hm6_rE :
                                  (Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ _) m6)
                              fperm this)
                      -- 3. bssl_hs_derive_secret
                      sym => fsteps; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
                        dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]
                        rw [add_sext0, add_sext0, hcid]; dsimp only
                        rw [ite_eq_right (by intro ho; rcases ho with h1 | h1 | h1 | h1 | ⟨_, h1⟩
                                             · exact hpBNz h1
                                             · exact hpENz h1
                                             · exact hehNz h1
                                             · exact absurd h1 (by decide)
                                             · exact hnzRb h1)]
                        have hm6_spB : (region pB h.digestLen ⋆
                            region (pB + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                            Eq (earlyBs.At pE) ⋆
                            region (pE + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                            Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ region pF 48 ⋆
                            Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m6 := by
                          rw [region48_split_h h] at hm6; fperm hm6
                        refine ⟨earlyBs, Tls13.labelResBinder, h.emptyHash,
                          region (pB + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                            Eq (earlyBs.At pE) ⋆
                            region (pE + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                            Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ region pF 48 ⋆
                            Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt),
                          hdisj6, hearlyL, by decide, Tls13Hash.emptyHash_length h,
                          by fperm hm6_spB, Or.inl ⟨_, by fperm hm6⟩, Or.inr ⟨hdisj6, R_rb, hroRb⟩,
                          Or.inr ⟨hdisj6, R_eh, hroEh⟩, fun m7 hm7 => ?_⟩
                        let bkeyBs := Tls13.deriveSecret h earlyBs Tls13.labelResBinder h.emptyHash
                        have hbkeyL : bkeyBs.length = h.digestLen :=
                          Tls13.deriveSecret_length h _ _ _
                        have hm7_rE : (region pE 48 ⋆ Eq (bkeyBs.At pB) ⋆
                            region (pB + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                            Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ region pF 48 ⋆
                            Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m7 := by
                          have := region48_merge_h h hearlyL (by fperm hm7); fperm this
                        have hm7_rB : (region pB 48 ⋆ region pE 48 ⋆ region pZ 48 ⋆
                            region pF 48 ⋆ Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m7 := by
                          have h1 := region48_merge_h h hbkeyL (by fperm hm7_rE)
                          have h2 := bytes_At_to_region
                            (List.length_replicate (n := 48) (a := (0 : UInt8)))
                            (by fperm h1 : (Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ _) m7)
                          fperm h2
                        have hdisj7 : m7.inter ro.mem = ∅ :=
                          sep5_inter_ro_empty hro_regB hro_regE hro_regZ hro_regF
                            hro_m0 hm7_rB
                        -- 4. bssl_hs_expand_empty
                        sym => fsteps; ftactic =>
                          refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                          dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]
                          rw [add_sext0, add_sext0, hcid]; dsimp only
                          refine ⟨hdisj7, ?_⟩
                          rw [ite_eq_right (by intro ho
                                               rcases ho with ⟨h1, _⟩ | h1 | h1 | ⟨_, h1⟩ | h1
                                               · exact hpFNz h1
                                               · rw [hdlTo] at h1; exact hdlLe255 h1
                                               · exact absurd h1 (by decide)
                                               · exact hnzFin h1
                                               · exact hpBNz h1)]
                          rw [ite_eq_right hdlNz]
                          have hm7_spF : (region pF hlenBv.toNat ⋆
                              region (pF + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                              Eq (bkeyBs.At pB) ⋆
                              region (pB + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                              region pE 48 ⋆ Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                              Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m7 := by
                            rw [hdlTo]; rw [region48_split_h (p := pF) h] at hm7_rE; fperm hm7_rE
                          refine ⟨bkeyBs, Tls13.labelFinished,
                            region (pF + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                              Eq (bkeyBs.At pB) ⋆
                              region (pB + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                              region pE 48 ⋆ Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                              Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt),
                            hbkeyL, by decide, by fperm hm7_spF, Or.inl ⟨_, by fperm hm7_rE⟩,
                            Or.inr ⟨hdisj7, R_fin, hroFin⟩, fun m8 hm8 => ?_⟩
                          let fkeyBs :=
                            Tls13.hkdfExpandLabel h bkeyBs Tls13.labelFinished [] hlenBv.toNat
                          have hfkeyL : fkeyBs.length = h.digestLen := by
                            rw [Tls13.hkdfExpandLabel_length h _ _ _ _
                              (by rw [hdlTo]; cases c <;> decide), hdlTo]
                          have hm8_rB : (region pB 48 ⋆ Eq (fkeyBs.At pF) ⋆
                              region (pF + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                              region pE 48 ⋆ Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                              Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m8 := by
                            have := region48_merge_h h hbkeyL (by fperm hm8); fperm this
                          have hm8_rF : (region pF 48 ⋆ region pB 48 ⋆ region pE 48 ⋆
                              region pZ 48 ⋆
                              Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt)) m8 := by
                            have h1 := region48_merge_h h hfkeyL (by fperm hm8_rB)
                            have h2 := bytes_At_to_region
                              (List.length_replicate (n := 48) (a := (0 : UInt8)))
                              (by fperm h1 : (Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ _) m8)
                            fperm h2
                          have hdisj8 : m8.inter ro.mem = ∅ :=
                            sep5_inter_ro_empty hro_regF hro_regB hro_regE hro_regZ
                              hro_m0 hm8_rF
                          -- 5. pm_hmac_hash
                          sym => fsteps; ftactic =>
                            refine FC.Head.head_wpRoInd_call rfl (hHmac _ _ _ _ ?_)
                            dsimp only [pmHmacHashSpec, vals, Arg.val]
                            rw [add_sext0, hcid]; dsimp only
                            rw [ite_eq_right (by intro ho; rcases ho with h1 | h1 | h1
                                                 · exact hpFNz h1
                                                 · exact hthNz h1
                                                 · exact houtNz h1)]
                            have hbrTh8 : BytesReadable ro m8 thPtr thBs :=
                              bytesReadable_of_sep_m0 hbrTh hdisj8
                                (by fperm hm8_rB :
                                  (Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆ _) m8)
                            have hm8_out : (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆
                                R ⋆ Eq (fkeyBs.At pF) ⋆
                                region (pF + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                                region pB 48 ⋆ region pE 48 ⋆
                                Eq ((List.replicate 48 (0 : UInt8)).At pZ)) m8 := by
                              have hm0' : (region outPtr h.digestLen ⋆ cell64 outLenPtr 0#64 ⋆ R)
                                  (Mem.storeInt m outLenPtr 8 (0#64).toInt) := hm0
                              have := sep_mono (fun _ heq => heq ▸ hm0')
                                (by fperm hm8_rB :
                                  (Eq (Mem.storeInt m outLenPtr 8 (0#64).toInt) ⋆ _) m8)
                              fperm this
                            refine ⟨fkeyBs, thBs,
                              cell64 outLenPtr 0#64 ⋆ R ⋆ Eq (fkeyBs.At pF) ⋆
                                region (pF + BitVec.ofNat 64 h.digestLen) (48 - h.digestLen) ⋆
                                region pB 48 ⋆ region pE 48 ⋆
                                Eq ((List.replicate 48 (0 : UInt8)).At pZ),
                              hfkeyL, by rw [hthL, hdlTo], by rw [hthL]; exact hdlLtMax,
                              by fperm hm8_out, Or.inl ⟨_, by fperm hm8_rB⟩, hbrTh8,
                              fun m9 hm9 => ?_⟩
                            -- 6-8. memzero early, bkey, fkey + *out_len = hlen + return 1
                            have hm9_rF : (region pF 48 ⋆ region pB 48 ⋆ region pE 48 ⋆
                                Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                                Eq ((h.hmac fkeyBs thBs).At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆
                                R) m9 := by
                              have := region48_merge_h h hfkeyL (by fperm hm9); fperm this
                            sym => fsteps; ftactic =>
                              refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                              dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                              refine ⟨region pF 48 ⋆ region pB 48 ⋆
                                Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                                Eq ((h.hmac fkeyBs thBs).At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R,
                                by fperm hm9_rF, fun m10 hm10 => ?_⟩
                              sym => fsteps; ftactic =>
                                refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                                refine ⟨region pF 48 ⋆
                                  Eq ((List.replicate 48 (0 : UInt8)).At pE) ⋆
                                  Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                                  Eq ((h.hmac fkeyBs thBs).At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆ R,
                                  by fperm hm10, fun m11 hm11 => ?_⟩
                                sym => fsteps; ftactic =>
                                  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]; rw [add_sext0]
                                  refine ⟨Eq ((List.replicate 48 (0 : UInt8)).At pB) ⋆
                                    Eq ((List.replicate 48 (0 : UInt8)).At pE) ⋆
                                    Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆
                                    Eq ((h.hmac fkeyBs thBs).At outPtr) ⋆ cell64 outLenPtr 0#64 ⋆
                                    R, by fperm hm11, fun m12 hm12 => ?_⟩
                                  sym => fsteps; ftactic =>
                                    rename_i hm_st
                                    have hrF := bytes_At_to_region
                                      (List.length_replicate (n := 48) (a := (0 : UInt8)))
                                      (by fperm hm_st :
                                        (Eq ((List.replicate 48 (0 : UInt8)).At pF) ⋆ _) _)
                                    have hrB := bytes_At_to_region
                                      (List.length_replicate (n := 48) (a := (0 : UInt8)))
                                      (by fperm hrF :
                                        (Eq ((List.replicate 48 (0 : UInt8)).At pB) ⋆ _) _)
                                    have hrE := bytes_At_to_region
                                      (List.length_replicate (n := 48) (a := (0 : UInt8)))
                                      (by fperm hrB :
                                        (Eq ((List.replicate 48 (0 : UInt8)).At pE) ⋆ _) _)
                                    have hrZ := bytes_At_to_region
                                      (List.length_replicate (n := 48) (a := (0 : UInt8)))
                                      (by fperm hrE :
                                        (Eq ((List.replicate 48 (0 : UInt8)).At pZ) ⋆ _) _)
                                    obtain ⟨mfF, hmfF, hRF⟩ := pop_stack_1
                                      (by fperm hrZ :
                                        (region pF 48 ⋆ (region pB 48 ⋆ (region pE 48 ⋆
                                          (region pZ 48 ⋆ _)))) _)
                                    obtain ⟨mfB, hmfB, hRB⟩ := pop_stack_1 hRF
                                    obtain ⟨mfE, hmfE, hRE⟩ := pop_stack_1 hRB
                                    obtain ⟨mfZ, hmfZ, hRZ⟩ := pop_stack_1 hRE
                                    exact ⟨mfF, hmfF, by
                                      dsimp only [wpRoInd, vals, Arg.val]
                                      exact hdB (1#32, ()) mfF ⟨mfB, hmfB, by
                                        dsimp only [wpRoInd, vals, Arg.val]
                                        exact hdE (1#32, ()) mfB ⟨mfE, hmfE, by
                                          dsimp only [wpRoInd, vals, Arg.val]
                                          exact hdZ (1#32, ()) mfE ⟨mfZ, hmfZ, hQ mfZ (by
                                            rw [pmKdf_computePskBinderFromHash_eq]; dsimp only
                                            have hfeq : fkeyBs = Tls13.hkdfExpandLabel h bkeyBs
                                                Tls13.labelFinished [] h.digestLen := by
                                              dsimp only [fkeyBs]; rw [hdlTo]
                                            rw [← hfeq]; fperm hRZ)⟩⟩⟩⟩
                · -- Entry of `empty_h` group
                  intro J_eh hJ_eh
                  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · obtain ⟨pEh, haEh, hnzEh, R_eh, hroEh⟩ :=
                      Tls13PskMtls.roHasBytes_to_ro_sep (pfx := Tls13Hash.sha256.emptyHash)
                        hRo.empty_sha256 List.take_length
                        (by rw [Tls13Hash.emptyHash_length .sha256]; decide)
                    sym => fsteps; ftactic =>
                      exact ⟨by rw [add_sext0]; exact hnzEh,
                        ⟨R_eh, by rw [add_sext0]; exact hroEh⟩, rfl⟩
                  · obtain ⟨pEh, haEh, hnzEh, R_eh, hroEh⟩ :=
                      Tls13PskMtls.roHasBytes_to_ro_sep (pfx := Tls13Hash.sha384.emptyHash)
                        hRo.empty_sha384 List.take_length
                        (by rw [Tls13Hash.emptyHash_length .sha384]; decide)
                    sym => fsteps; ftactic =>
                      exact ⟨by rw [add_sext0]; exact hnzEh,
                        ⟨R_eh, by rw [add_sext0]; exact hroEh⟩, rfl⟩
                  · obtain ⟨pEh, haEh, hnzEh, R_eh, hroEh⟩ :=
                      Tls13PskMtls.roHasBytes_to_ro_sep (pfx := Tls13Hash.sha256.emptyHash)
                        hRo.empty_sha256 List.take_length
                        (by rw [Tls13Hash.emptyHash_length .sha256]; decide)
                    sym => fsteps; ftactic =>
                      exact ⟨by rw [add_sext0]; exact hnzEh,
                        ⟨R_eh, by rw [add_sext0]; exact hroEh⟩, rfl⟩
              · -- Entry of `hlen` group
                intro J_hl hJ_hl
                rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩

#assert_std3 bssl_tls13_compute_psk_binder_from_hash_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
