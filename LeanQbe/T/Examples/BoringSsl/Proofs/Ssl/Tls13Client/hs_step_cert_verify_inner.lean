/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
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
# WP Soundness Proof for `hs_step_cert_verify_inner`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Curve25519.Curve25519
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem wpRoInd_let {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m ↔ op.wp (fun r => wpRoInd ro Γ Ψ Q X (k r) m) := by
  rw [wpRoInd.eq_def]

private theorem wpRoInd_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Arg Val .bool} {t e : Expr Val Cont rs} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m ↔
      (c.val = true → wpRoInd ro Γ Ψ Q X t m) ∧ (c.val = false → wpRoInd ro Γ Ψ Q X e m) := by
  rw [wpRoInd.eq_def]

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1,
    lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem capture_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m_cur : Mem 64} {P : Mem 64 → Prop}
    (hP : P m_cur) (h : ∀ m1, P m1 → wpRoInd ro Γ Ψ Q X e m1) :
    wpRoInd ro Γ Ψ Q X e m_cur := h m_cur hP

private theorem loadVal_cell64_ro {ro : RoState} {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 a v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 a = some v := by
  unfold cell64 at h
  have hld := loadVal_toBytes_bits (n := 64) (a := a) (x := v.toInt) (by decide) h
  rw [BitVec.ofInt_toInt] at hld
  exact loadVal_roLoadMem_of_mem hld

private theorem cert_verify_sig_input_len {bt : BufferedTranscript} {th : List UInt8}
    {h : Tls13Hash} (hgh : bt.getHash = some th) (hmd : bt.md? = some h) :
    (certVerifySigInput true th).length = 98 + h.digestLen := by
  unfold certVerifySigInput
  have hthL : th.length = h.digestLen := by
    unfold BufferedTranscript.getHash at hgh
    cases herr : bt.err <;> simp [herr, hmd] at hgh
    rw [← hgh]; exact h.hash_length _
  have hctxL : (Crypto.CbsCbb.asciiBytes "TLS 1.3, server CertificateVerify").length = 33 := by
    decide
  simp [hthL, hctxL]; omega

private theorem cert_verify_two_stk_disj_ro {ro : RoState} {pIn pLen : BitVec 64}
    {bsIn bsLen : List UInt8} {m m_cur : Mem 64} (hdisj : m.inter ro.mem = ∅)
    (hbsInL : bsIn.length = 146) (hInRo : (bsIn.At pIn).inter ro.mem = ∅)
    (hbsLenL : bsLen.length = 8) (hLenRo : (bsLen.At pLen).inter ro.mem = ∅)
    (hreg : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m_cur) : m_cur.inter ro.mem = ∅ := by
  obtain ⟨m_in, m_rest, hu, hd, h_in, h_rest⟩ := sep_iff.mp
    (by fperm hreg : (region pIn 146 ⋆ (region pLen 8 ⋆ Eq m)) m_cur)
  obtain ⟨m_l, _, hu2, hd2, h_l, hmEq⟩ := sep_iff.mp h_rest
  rw [← hmEq] at hu2 hd2
  have h_in_d : m_in.inter ro.mem = ∅ := by
    rcases h_in with ⟨b, hl, rfl⟩; exact bytes_inter_ro_same_len hInRo (by rw [hbsInL, hl])
  have h_l_d : m_l.inter ro.mem = ∅ := by
    rcases h_l with ⟨b, hl, rfl⟩; exact bytes_inter_ro_same_len hLenRo (by rw [hbsLenL, hl])
  exact sep_inter_ro_empty h_in_d
    (sep_inter_ro_empty h_l_d hdisj (sep_iff.mpr ⟨m_l, m, hu2, hd2, rfl, rfl⟩))
    (sep_iff.mpr ⟨m_in, m_rest, hu, hd, rfl, rfl⟩)

private theorem cert_verify_pLen_init {pIn pLen : BitVec 64} {bsLen : List UInt8}
    {m ma1z ma2 : Mem 64} (hbsLenL : bsLen.length = 8)
    (hma1z : (Eq m ⋆ region pIn 146) ma1z) (hma2 : (Eq ma1z ⋆ bytes pLen bsLen) ma2) :
    let m_s := storeMem ma2 i64 pLen 0#64
    storeOk ma2 i64 pLen ∧ storeOk m_s i64 pLen ∧ storeMem m_s i64 pLen 0#64 = m_s ∧
    (cell (t := i64) pLen 0#64 ⋆ (region pIn 146 ⋆ Eq m)) m_s := by
  have hma2_sep : (cell (t := i64) pLen (BitVec.ofInt 64 (Int.ofBytes bsLen)) ⋆
      (region pIn 146 ⋆ Eq m)) ma2 := by
    have h0 : (Eq (bsLen.At pLen) ⋆ (region pIn 146 ⋆ Eq m)) ma2 := by
      obtain ⟨_, _, hu, hd, rfl, h2⟩ := sep_iff.mp hma2
      dsimp only [bytes] at h2; subst h2
      have hcomb : ((Eq m ⋆ region pIn 146) ⋆ Eq (bsLen.At pLen)) ma2 :=
        sep_iff.mpr ⟨ma1z, bsLen.At pLen, hu, hd, hma1z, rfl⟩
      fperm hcomb
    exact sep_mono (fun _ h => by
      rw [cell_i64_eq]; unfold cell64
      rw [toBytes_ofInt_ofBytes 64 8 rfl hbsLenL]; exact h) h0
  obtain ⟨m_r2, hma2_eq, hma2_R⟩ := sep_eq_rem_intro hma2_sep
  obtain ⟨hstLen0, hm_init_eq⟩ := store_cell (t := i64) 0#64 (by decide) hma2_eq
  refine ⟨hstLen0, (store_cell (t := i64) 0#64 (by decide) hm_init_eq).1, ?_,
    sep_eq_rem_elim hm_init_eq hma2_R⟩
  have h1 := (store_cell (t := i64) 0#64 (by decide) hm_init_eq).2
  obtain ⟨a1, _, hu1, _, ha1, rfl⟩ := sep_iff.mp hm_init_eq
  obtain ⟨a2, _, hu2, _, ha2, rfl⟩ := sep_iff.mp h1
  rw [cell_i64_eq] at ha1 ha2; unfold cell64 at ha1 ha2
  rw [← ha1] at hu1; rw [← ha2] at hu2
  exact hu2.symm.trans hu1

private theorem cert_verify_m2_repack {hsPtr pIn pLen : BitVec 64} {hs : SSL_HANDSHAKE}
    {h : Tls13Hash} {sigInput : List UInt8} {m m_hs_rem m2 : Mem 64}
    (hsigInL : sigInput.length = 98 + h.digestLen)
    (hregSplit : region pIn 146 = (region pIn (98 + h.digestLen) ⋆
      region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen))))
    (hm_hs_eq : (Eq (hs.At hsPtr) ⋆ Eq m_hs_rem) m)
    (hm2_exp : (Eq (hs.At hsPtr) ⋆ Eq (sigInput.At pIn) ⋆
      cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
      region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen)) ⋆
      Eq m_hs_rem) m2) :
    (region pIn 146 ⋆ cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ Eq m) m2 := by
  have h0 : ((Eq (hs.At hsPtr) ⋆ Eq m_hs_rem) ⋆
      ((Eq (sigInput.At pIn) ⋆
        region (pIn + BitVec.ofNat 64 (98 + h.digestLen)) (146 - (98 + h.digestLen))) ⋆
        cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)))) m2 := by fperm hm2_exp
  obtain ⟨m2a, m2b, hu, hd, h2a, h2b⟩ := sep_iff.mp h0
  have hm2a_eq : m2a = m := by
    obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm_hs_eq
    obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2a
    rw [← hu1, ← hu2]
  rw [hm2a_eq] at hu hd
  obtain ⟨m2in, m2l, hu2, hd2, h2in, h2l⟩ := sep_iff.mp h2b
  have hregIn : region pIn 146 m2in := by
    rw [hregSplit]; exact sep_mono (fun _ heq => ⟨sigInput, hsigInL, heq.symm⟩) h2in
  have hcomb : (Eq m ⋆ (region pIn 146 ⋆ cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)))) m2 :=
    sep_iff.mpr ⟨m, m2b, hu, hd, rfl, sep_iff.mpr ⟨m2in, m2l, hu2, hd2, hregIn, h2l⟩⟩
  fperm hcomb

private theorem cert_verify_m3_hs {ro : RoState} {hsPtr pIn pLen : BitVec 64} {hs : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {h : Tls13Hash} {R : Mem 64 → Prop}
    {m m3 : Mem 64} (hmd : bt.md? = some h)
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m)
    (hm3_reg : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m3) :
    (Eq (hs.At hsPtr) ⋆ (region pIn 146 ⋆ region pLen 8 ⋆ R)) m3 := by
  obtain ⟨m3s, _, hu, hd, h3s, rfl⟩ := sep_iff.mp
    (by fperm hm3_reg : ((region pIn 146 ⋆ region pLen 8) ⋆ Eq m) m3)
  obtain ⟨a, b, hum, hdm, ⟨_, hbm⟩, hRm⟩ := sep_iff.mp hm
  rw [hmd] at hbm
  have hcomb : ((region pIn 146 ⋆ region pLen 8) ⋆ (Eq (hs.At hsPtr) ⋆ R)) m3 :=
    sep_iff.mpr ⟨m3s, m, hu, hd, h3s, sep_iff.mpr ⟨a, b, hum, hdm, hbm, hRm⟩⟩
  fperm hcomb

private theorem cert_verify_fb4 {ro : RoState} {hsPtr inPtr pIn pLen : BitVec 64}
    {hs1 : SSL_HANDSHAKE} {msg : List UInt8} {R : Mem 64 → Prop} {m m4 : Mem 64}
    (hfb : TrFrameBytesReadable ro m R inPtr msg) :
    TrFrameBytesReadable ro m4
      (hsFieldFrame hs1 hsPtr 48 248 (region pIn 146 ⋆ region pLen 8 ⋆ R)) inPtr msg := by
  unfold hsFieldFrame
  exact trFrameBytesReadable_extend_sep (trFrameBytesReadable_extend_sep (m' := m) hfb)

/-- `hs_step_cert_verify_inner(hs, in, in_len)` checks `cert_verified ≠ 0` (`-10`), framing
(`-50`), Ed25519 `0x0807` (`-47`), 64B sig (`-51`), builds `certVerifySigInput true th`, verifies
with real RFC 8032 `ed25519VerifySpec`, wipes stack `sig_input[146]`, updates transcript, and sets
`state := 7, wait := 3`. -/
public theorem hs_step_cert_verify_inner_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNullRo : (0#64 : BitVec 64) ∈ ro.mem)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hSigIn : Γ.Has "bssl_tls13_cert_verify_sig_input" (bsslTls13CertVerifySigInputSpec ro))
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hEd : Γ.Has "bssl_ed25519_verify" (bsslEd25519VerifySpec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ xs m Q X, hsStepCertVerifyInnerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_step_cert_verify_inner_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, h4, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_step_cert_verify_inner_body
  have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
  obtain ⟨htr0, R1, hm_hs, hrepack, hfb1⟩ := hsWithTranscriptMem_to_hs hm
  have hbr : BytesReadable ro m inPtr msg :=
    frameBytesReadable_to_bytesReadable hm (trFrameBytesReadable_to_frame hfb)
  have hblenTo : (inLen - 4#64).toNat = msg.length - 4 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [← hml]; exact h4)), ← hml]; rfl
  by_cases hcv : hs.cert_verified = 0#8
  · rw [ite_eq_left hcv] at hrest
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first | (change Q (-10#32, ()) m; exact hrest) | (exfalso; rw [hcv] at *; bv_omega)
  · rw [ite_eq_right hcv] at hrest
    by_cases hlt4 : msg.length - 4 < 4
    · rw [ite_eq_left hlt4] at hrest
      sym =>
        fsteps_nogrp
        all_goals tactic =>
          first
          | (change Q (-50#32, ()) m; exact hrest)
          | (exfalso; first
            | exact hcv (Classical.byContradiction fun h => (bv8_zext32_ne_zero _).mpr h ‹_›)
            | bv_omega)
    · rw [ite_eq_right hlt4] at hrest
      have hge8 : 8 ≤ msg.length := by omega
      have hU16_4 : ∀ (xs : Tup Val [i64]) P E,
          (xs.1 = inPtr + BitVec.signExtend 64 4#32 ∧ P (hsReadU16At msg 4, ()) m) →
          Γ "hs_read_u16" [i64] [i16] xs m P E := by
        rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
        exact hU16 _ _ _ _ (by
          rw [show BitVec.signExtend 64 4#32 = BitVec.ofNat 64 4 by decide]
          exact bytesReadable_hsReadU16 (off := 4) (by omega) hmsgMax hbr hP)
      have hU16_6 : ∀ (xs : Tup Val [i64]) P E,
          (xs.1 = inPtr + BitVec.signExtend 64 6#32 ∧ P (hsReadU16At msg 6, ()) m) →
          Γ "hs_read_u16" [i64] [i16] xs m P E := by
        rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
        exact hU16 _ _ _ _ (by
          rw [show BitVec.signExtend 64 6#32 = BitVec.ofNat 64 6 by decide]
          exact bytesReadable_hsReadU16 (off := 6) (by omega) hmsgMax hbr hP)
      let sigAlg := hsReadU16At msg 4
      let sigLenBv := hsReadU16At msg 6
      have hsigLenNat : sigLenBv.toNat = hsReadU16Nat msg 6 := hsReadU16At_toNat msg 6
      have hsigLenZ : (BitVec.setWidth 64 sigLenBv).toNat = hsReadU16Nat msg 6 := by
        rw [bv16_zext64_toNat, hsigLenNat]
      have hsigLenLt : hsReadU16Nat msg 6 < 65536 := hsigLenNat ▸ sigLenBv.isLt
      have h4slTo : (4#64 + BitVec.setWidth 64 sigLenBv).toNat = 4 + hsReadU16Nat msg 6 := by
        rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, hsigLenZ,
          Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps_nogrp
        all_goals (try (tactic => exfalso; first
          | exact hcv (Classical.byContradiction fun h => (bv8_zext32_ne_zero _).mpr h ‹_›)
          | bv_omega))
        fcall! hU16_4
        fsteps_nogrp
        fcall! hU16_6
        ftactic =>
          by_cases hlenNe : 4 + hsReadU16Nat msg 6 ≠ msg.length - 4
          · rw [ite_eq_left hlenNe] at hrest
            have hbvNe : 4#64 + BitVec.setWidth 64 sigLenBv ≠ inLen - 4#64 := by
              intro h; have := congrArg BitVec.toNat h
              rw [h4slTo, hblenTo] at this; exact hlenNe this
            sym =>
              fsteps_nogrp
              all_goals tactic =>
                first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; exact hbvNe ‹_›)
          · rw [ite_eq_right hlenNe] at hrest
            have hbvEq : 4#64 + BitVec.setWidth 64 sigLenBv = inLen - 4#64 :=
              BitVec.eq_of_toNat_eq (by rw [h4slTo, hblenTo]; omega)
            by_cases halg : sigAlg ≠ 0x0807#16
            · rw [ite_eq_left halg] at hrest
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | (change Q (-47#32, ()) m; exact hrest)
                  | (exfalso; first
                     | exact ‹_ ≠ inLen - 4#64› hbvEq
                     | (dsimp only [sigAlg] at halg; exact halg (by bv_omega)))
            · rw [ite_eq_right halg] at hrest
              have halgEq : sigAlg = 0x0807#16 := Classical.byContradiction halg
              by_cases hsl64 : hsReadU16Nat msg 6 ≠ 64
              · rw [ite_eq_left hsl64] at hrest
                have hslNe64 : BitVec.setWidth 64 sigLenBv ≠ 64#64 := fun h =>
                  hsl64 (by have := congrArg BitVec.toNat h; rw [hsigLenZ] at this; exact this)
                sym =>
                  fsteps_nogrp
                  all_goals tactic =>
                    first
                    | (change Q (-51#32, ()) m; exact hrest)
                    | (exfalso; first
                       | exact ‹_ ≠ inLen - 4#64› hbvEq
                       | (rw [halgEq] at *; bv_omega)
                       | exact hslNe64 ‹_›)
              · rw [ite_eq_right hsl64] at hrest
                have hslEq64 : hsReadU16Nat msg 6 = 64 := Classical.byContradiction hsl64
                have hmsgLen72 : msg.length = 72 := by omega
                have hslBv64 : BitVec.setWidth 64 sigLenBv = 64#64 :=
                  BitVec.eq_of_toNat_eq (by rw [hsigLenZ, hslEq64]; rfl)
                have hbvEq' : 4 + BitVec.setWidth 64 (hsReadU16At msg 6) = inLen - 4 := hbvEq
                have hslBv64' : BitVec.setWidth 64 (hsReadU16At msg 6) = 64 := hslBv64
                step_ops; rw [wpRoInd_jnz]
                refine ⟨fun ht => (by rw [hbvEq'] at ht; simp at ht), fun _ => ?_⟩
                step_ops; rw [wpRoInd_jnz]
                refine ⟨fun ht => (by
                  have h1 : hsReadU16At msg 4 = 0x0807#16 := halgEq
                  rw [h1] at ht; simp at ht), fun _ => ?_⟩
                step_ops; rw [wpRoInd_jnz]
                refine ⟨fun ht => (by rw [hslBv64'] at ht; simp at ht), fun _ => ?_⟩
                -- Stackalloc 1: `sig_input[146]`
                refine ⟨⟨by decide, by decide, by decide⟩,
                  fun pIn bsIn _ hbsInL hInRo ma1 hma1 done1 hdone1 => ?_⟩
                have hInNe0 : pIn ≠ 0#64 := stackalloc_ne_null_of_nullRo hNullRo (by omega) hInRo
                have hdisj_a1 : ma1.inter ro.mem = ∅ :=
                  sep_inter_ro_empty hdisj hInRo (by simpa [bytes] using hma1)
                have hma1_at : (Eq (bsIn.At pIn) ⋆ Eq m) ma1 := by
                  dsimp only [bytes] at hma1; fperm hma1
                clear hma1
                sym =>
                  -- Zero-init `sig_input[146]` (18 × 8B + 1 × 2B = 19 stores = 37 fsteps)
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  ftactic =>
                    rename_i _ _ _ h0 _ _ _ _ _ h1 _ _ _ _ _ h2 _ _ _ _ _ h3 _ _ _ _ _ h4
                      _ _ _ _ _ h5 _ _ _ _ _ h6 _ _ _ _ _ h7 _ _ _ _ _ h8 _ _ _ _ _ h9
                      _ _ _ _ _ h10 _ _ _ _ _ h11 _ _ _ _ _ h12 _ _ _ _ _ h13 _ _ _ _ _ h14
                      _ _ _ _ _ h15 _ _ _ _ _ h16 _ _ _ _ _ h17 _ _ pk18 _ h18 hm18 _
                    apply capture_mem (P := Eq m ⋆ region pIn 146)
                    · have h := bytes_At_to_region (by omega : pk18.length = 146) hm18; fperm h
                    · intro ma1z hma1z
                      have hdisj_a1z : ma1z.inter ro.mem = ∅ := by
                        obtain ⟨_, mb, hu, hd, rfl, ⟨b, hl, rfl⟩⟩ := sep_iff.mp hma1z
                        exact sep_inter_ro_empty hdisj
                          (bytes_inter_ro_same_len hInRo (by rw [hbsInL, hl]))
                          (sep_iff.mpr ⟨m, b.At pIn, hu, hd, rfl, rfl⟩)
                      -- Stackalloc 2: `sig_input_len[1]` (8 B)
                      refine ⟨⟨by decide, by decide, by decide⟩,
                        fun pLen bsLen _ hbsLenL hLenRo ma2 hma2 done2 hdone2 => ?_⟩
                      have hdisj_a2 : ma2.inter ro.mem = ∅ :=
                        sep_inter_ro_empty hdisj_a1z hLenRo (by simpa [bytes] using hma2)
                      obtain ⟨hstLen0, hstLen0_2, hm_s_idem, hm_init⟩ :=
                        cert_verify_pLen_init hbsLenL hma1z hma2
                      let m_s := storeMem ma2 i64 pLen 0#64
                      have hm_s_sep : (Eq (hs.At hsPtr) ⋆ region pIn 146 ⋆ cell64 pLen 0#64 ⋆
                          R1) m_s := by
                        rw [cell_i64_eq] at hm_init
                        obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp hm_init
                        obtain ⟨b1, _, hub, hdb, hb1, rfl⟩ := sep_iff.mp hb
                        have hcomb : (cell64 pLen 0#64 ⋆ (region pIn 146 ⋆
                            (Eq (hs.At hsPtr) ⋆ R1))) m_s :=
                          sep_iff.mpr ⟨a, b, hu, hd, ha, sep_iff.mpr ⟨b1, m, hub, hdb, hb1, hm_hs⟩⟩
                        fperm hcomb
                      have hdisj_s : m_s.inter ro.mem = ∅ :=
                        FC.Head.storeMem_roDisj_of hdisj_a2 0#64 hstLen0
                      have hpopBoth : ∀ (rc : BitVec 32) (m_end : Mem 64),
                          (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m_end →
                          Q (rc, ()) m → done2 (rc, ()) m_end := fun rc m_end hm_end hQrc => by
                        have h1 : (region pLen 8 ⋆ (region pIn 146 ⋆ Eq m)) m_end := by
                          fperm hm_end
                        obtain ⟨mf2, hmf2, hrest2⟩ := pop_stack_1 h1
                        refine hdone2 (rc, ()) m_end ⟨mf2, hmf2, ?_⟩
                        obtain ⟨mf1, hmf1, rfl⟩ := pop_stack_1 hrest2
                        exact hdone1 (rc, ()) mf2 ⟨m, hmf1, hQrc⟩
                      refine ⟨hstLen0, ?_⟩
                      step_ops
                      rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide,
                        BitVec.add_zero]
                      refine ⟨hstLen0_2, ?_⟩
                      change wpRoInd ro Γ Ψ _ _ _ (storeMem m_s i64 pLen 0#64)
                      rw [hm_s_idem]
                      step_ops
                      cases hgh : bt.getHash with
                      | none =>
                        rw [hgh] at hrest
                        refine wpRoInd_call_m hSigIn ?_
                        dsimp only [bsslTls13CertVerifySigInputSpec, vals, Arg.val]
                        refine ⟨hs, bt, cid?, region pIn 146 ⋆ cell64 pLen 0#64 ⋆ R1,
                          hv, by fperm hm_s_sep, htr0, ?_⟩
                        rw [hgh]; dsimp only
                        sym =>
                          fsteps_nogrp
                          all_goals (try (tactic => exfalso; bv_omega))
                          ftactic =>
                            refine wpRoInd_call_m hZero ?_
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                              BitVec.add_zero]
                            refine ⟨cell64 pLen 0#64 ⋆ Eq m,
                              by rw [cell_i64_eq] at hm_init; fperm hm_init, fun m_z hm_z => ?_⟩
                            have hm_end : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m_z := by
                              have h1 := bytes_At_to_region (n := 146) (by simp) hm_z
                              have h2 := cell64_to_region_8
                                (by fperm h1 : (cell64 pLen 0#64 ⋆ (region pIn 146 ⋆ Eq m)) m_z)
                              fperm h2
                            dsimp only [wpRoInd, Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                            exact hpopBoth (-80#32) m_z hm_end hrest
                      | some th =>
                        rw [hgh] at hrest
                        rcases hrest with ⟨h, hmd, hin8Ne, hrest⟩
                        have hlenLe : 98 + h.digestLen ≤ 146 := by cases h <;> decide
                        let rTail : Mem 64 → Prop :=
                          region (pIn + BitVec.ofNat 64 (98 + h.digestLen))
                            (146 - (98 + h.digestLen))
                        have hregSplit : region pIn 146 =
                            (region pIn (98 + h.digestLen) ⋆ rTail) := by
                          have hsp := region_split (a := pIn) (n1 := 98 + h.digestLen)
                            (n2 := 146 - (98 + h.digestLen)) (by omega)
                          rwa [Nat.add_sub_of_le hlenLe] at hsp
                        let sigInput := certVerifySigInput true th
                        have hsigInL : sigInput.length = 98 + h.digestLen :=
                          cert_verify_sig_input_len hgh hmd
                        obtain ⟨m_hs_rem, hm_hs_eq, hm_hs_R⟩ := sep_eq_rem_intro hm_hs
                        have hm_s_sp : (Eq (hs.At hsPtr) ⋆ region pIn (98 + h.digestLen) ⋆
                            region pLen 8 ⋆ (rTail ⋆ Eq m_hs_rem)) m_s := by
                          rw [cell_i64_eq] at hm_init
                          have h1 := cell64_to_region_8 hm_init
                          rw [hregSplit] at h1
                          obtain ⟨a, b, hu, hd, ha, hb⟩ := sep_iff.mp h1
                          obtain ⟨b1, _, hub, hdb, hb1, rfl⟩ := sep_iff.mp hb
                          have hcomb : (region pLen 8 ⋆
                              ((region pIn (98 + h.digestLen) ⋆ rTail) ⋆
                                (Eq (hs.At hsPtr) ⋆ Eq m_hs_rem))) m_s :=
                            sep_iff.mpr ⟨a, b, hu, hd, ha,
                              sep_iff.mpr ⟨b1, m, hub, hdb, hb1, hm_hs_eq⟩⟩
                          fperm hcomb
                        refine wpRoInd_call_m hSigIn ?_
                        dsimp only [bsslTls13CertVerifySigInputSpec, vals, Arg.val]
                        refine ⟨hs, bt, cid?, region pIn 146 ⋆ cell64 pLen 0#64 ⋆ R1,
                          hv, by fperm hm_s_sep, htr0, ?_⟩
                        rw [hgh]; dsimp only
                        rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                          show (0#64 : BitVec 64) * 8 = 0#64 by decide,
                          BitVec.add_zero, BitVec.add_zero]
                        refine ⟨h, rTail ⋆ Eq m_hs_rem, hmd, hdisj_s, hm_s_sp, fun m2 hm2 => ?_⟩
                        have hm2_exp : (Eq (hs.At hsPtr) ⋆ Eq (sigInput.At pIn) ⋆
                            cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆
                            rTail ⋆ Eq m_hs_rem) m2 := by
                          rw [show decide ((1 : BitVec 32) ≠ 0#32) = true by decide] at hm2
                          fperm hm2
                        have hm2_with_m :=
                          cert_verify_m2_repack hsigInL hregSplit hm_hs_eq hm2_exp
                        have hdisj2 : m2.inter ro.mem = ∅ :=
                          cert_verify_two_stk_disj_ro hdisj hbsInL hInRo hbsLenL hLenRo (by
                            have h1 := cell64_to_region_8
                              (by fperm hm2_with_m : (cell64 pLen _ ⋆ (region pIn 146 ⋆ Eq m)) m2)
                            fperm h1)
                        have hldLen2 : loadVal (roLoadMem ro.mem m2) i64 pLen =
                            some (BitVec.ofNat 64 (98 + h.digestLen)) :=
                          loadVal_cell64_ro (by fperm hm2_exp)
                        sym =>
                          fstep; fstep
                          all_goals (try (tactic => exfalso; bv_omega))
                          fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                          ftactic =>
                            rw [wpRoInd.eq_def]; dsimp only [Arg.val]
                            rw [show BitVec.signExtend 64 (0 : BitVec 32) * 8 = 0#64 by decide,
                              BitVec.add_zero]
                            refine ⟨_, hldLen2, ?_⟩
                            step_ops
                            have hpubNe : hsPtr + 2200#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
                            have hsext8 : BitVec.signExtend 64 (8 : BitVec 32) = 8#64 := by decide
                            have hnotNullEd : ¬ (hsPtr + 2200#64 = 0#64 ∨ inPtr + 8#64 = 0#64 ∨
                                (BitVec.ofNat 64 (98 + h.digestLen) ≠ 0#64 ∧ pIn = 0#64)) := by
                              rintro (h1 | h2 | ⟨_, h3⟩)
                              · exact hpubNe h1
                              · exact hin8Ne h2
                              · exact hInNe0 h3
                            have hbrPub2 : MemBytesReadable m2 (hsPtr + 2200#64)
                                (c0ArrToByteList hs.peer_pubkey) :=
                              ⟨_, hs_focus_field (off := 2200) (n := 32) (by decide)
                                (SSL_HANDSHAKE.slice_peer_pubkey hs)
                                (by fperm hm2_exp : (Eq (hs.At hsPtr) ⋆ _) m2)⟩
                            have hbrSigIn2 : MemBytesReadable m2 pIn sigInput :=
                              ⟨_, by fperm hm2_exp⟩
                            have hbrSig64 :
                                MemBytesReadable m2 (inPtr + 8#64) ((msg.drop 8).take 64) := by
                              have hmem0 : MemBytesReadable m2 inPtr msg := by
                                obtain ⟨R_m, hm_msg⟩ := trFrameBytesReadable_to_mem hm hfb
                                obtain ⟨_, m2rest, hu, hd, rfl, _⟩ := sep_iff.mp
                                  (by fperm hm2_with_m : (Eq m ⋆ _) m2)
                                have hcomb : ((Eq (msg.At inPtr) ⋆ R_m) ⋆ Eq m2rest) m2 :=
                                  sep_iff.mpr ⟨m, m2rest, hu, hd, hm_msg, rfl⟩
                                exact ⟨R_m ⋆ Eq m2rest, by fperm hcomb⟩
                              exact memBytesReadable_slice (off := 8) (n := 64) (by omega)
                                hmsgMax hmem0
                            refine wpRoInd_call_m hEd ?_
                            dsimp only [bsslEd25519VerifySpec, vals, Arg.val]
                            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                              BitVec.add_zero, BitVec.add_zero, hsext8,
                              show (2200 : BitVec 64) = 2200#64 from rfl, ite_eq_right hnotNullEd]
                            refine ⟨c0ArrToByteList hs.peer_pubkey, sigInput, (msg.drop 8).take 64,
                              c0ArrToByteList_length _,
                              List.length_take_of_le (by rw [List.length_drop]; omega),
                              by rw [hsigInL, bv64_ofNat_toNat (by cases h <;> decide)],
                              hbrPub2, hbrSig64, fun _ => hbrSigIn2, ?_⟩
                            step_ops
                            refine wpRoInd_call_m hZero ?_
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                            rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                              BitVec.add_zero]
                            refine ⟨cell64 pLen (BitVec.ofNat 64 (98 + h.digestLen)) ⋆ Eq m,
                              by fperm hm2_with_m, fun m3 hm3 => ?_⟩
                            have hm3_reg : (region pIn 146 ⋆ region pLen 8 ⋆ Eq m) m3 := by
                              have h1 := bytes_At_to_region (n := 146) (by simp) hm3
                              have h2 := cell64_to_region_8
                                (by fperm h1 : (cell64 pLen _ ⋆ (region pIn 146 ⋆ Eq m)) m3)
                              fperm h2
                            cases hok : ed25519VerifySpec (c0ArrToByteList hs.peer_pubkey)
                                (certVerifySigInput true th) ((msg.drop 8).take 64) with
                            | true =>
                              rw [ite_eq_left rfl]
                              simp only [hok, Bool.not_true, Bool.false_eq_true,
                                ↓reduceIte] at hrest
                              rcases hrest with ⟨hmaxUpd, hQok⟩
                              have herrF : bt.err = false := by
                                unfold BufferedTranscript.getHash at hgh
                                cases he : bt.err <;> simp [he] at hgh; rfl
                              have hdisj3 : m3.inter ro.mem = ∅ :=
                                cert_verify_two_stk_disj_ro hdisj hbsInL hInRo hbsLenL hLenRo
                                  hm3_reg
                              have hm3_hs := cert_verify_m3_hs hmd hm hm3_reg
                              let hs1 := hs.set_negotiated_sig_alg 0x0807#16
                              obtain ⟨m3_rem_s, hm3_eq_s, hm3_R_s⟩ := sep_eq_rem_intro hm3_hs
                              clear hm3_hs hm3_reg hm3 hm2_exp hm2_with_m hm2 hbrPub2 hbrSigIn2
                                hbrSig64 hldLen2 hm_s_sp hm_s_sep hm_init hregSplit hSigIn hEd
                                hZero hU16 hU16_4 hU16_6 hma2 hm_hs_eq hm_hs_R hm_hs hrepack hfb1
                                hbr
                              sym =>
                                fsteps_nogrp
                                all_goals (try (tactic => exfalso; bv_omega))
                                ftactic =>
                                  refine capture_mem (P := Eq (hs1.At hsPtr) ⋆ Eq m3_rem_s)
                                    (by dsimp only [hs1]; rw [← halgEq]; fperm) fun m4 hm4_hs1 => ?_
                                  have hdisj4 : m4.inter ro.mem = ∅ :=
                                    hs_replace_disj_ro hdisj3 hm3_eq_s hm4_hs1
                                  have hm4_wt : (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆
                                      (region pIn 146 ⋆ region pLen 8 ⋆ R)) m4 := by
                                    obtain ⟨a, b, hu, hd, rfl, hR4⟩ :=
                                      sep_iff.mp (sep_eq_rem_elim hm4_hs1 hm3_R_s)
                                    exact sep_iff.mpr
                                      ⟨hs1.At hsPtr, b, hu, hd, ⟨htr0, by rw [hmd]⟩, hR4⟩
                                  have htrF4 := hsWithTranscriptMem_focus_tr hm4_wt
                                  simp only [hmd, Option.isNone_some, Bool.false_eq_true,
                                    ↓reduceIte, emp_sep] at htrF4
                                  have hfb4 := cert_verify_fb4 (hs1 := hs1) (hsPtr := hsPtr)
                                    (pIn := pIn) (pLen := pLen) (m4 := m4) hfb
                                  refine wpRoInd_call_m hTrUpd ?_
                                  dsimp only [bsslTranscriptUpdateSpec, vals, Arg.val]
                                  rw [show (48 : BitVec 64) = 48#64 from rfl]
                                  refine ⟨bt, cid?, hs1.transcript.buffer,
                                    hsFieldFrame hs1 hsPtr 48 248
                                      (region pIn 146 ⋆ region pLen 8 ⋆ R), ?_⟩
                                  rw [ite_eq_right (by simp [herrF]), hmd]
                                  refine ⟨msg, hml, hmaxUpd, hdisj4, htrF4, hfb4, fun m5 hm5 => ?_⟩
                                  have hmd1 : (bt.update msg).2.md? = some h := by
                                    unfold BufferedTranscript.update
                                    rw [ite_eq_right (by simp [herrF]), hmd]
                                  obtain ⟨hs5, _, hhs5, hm5_wt⟩ := hsWithTranscriptMem_repack_tr
                                    (bt' := (bt.update msg).2) (cid'? := cid?)
                                    (by simp only [hmd1, Option.isNone_some, Bool.false_eq_true,
                                          ↓reduceIte, emp_sep]
                                        exact hm5)
                                  obtain ⟨_, R5, hm5_hs, hrep5, _⟩ :=
                                    hsWithTranscriptMem_to_hs hm5_wt
                                  clear hm5_wt hm5
                                  sym =>
                                    fsteps_nogrp
                                    all_goals (try (tactic => exfalso; bv_omega))
                                    ftactic =>
                                      let hs6 := (hs5.set_state 7#32).set_wait 3#32
                                      have hhs6 : hs6 = { hs1 with
                                          transcript := hs6.transcript
                                          state := 7#32, wait := 3#32 } := by
                                        dsimp only [hs6]; rw [hhs5]; rfl
                                      have hfin : ∀ m6, (Eq (hs6.At hsPtr) ⋆ R5) m6 →
                                          ∃ mf2, (Eq mf2 ⋆ region pLen 8) m6 ∧
                                            done1 (1#32, ()) mf2 := fun m6 hm6 => by
                                        have hm6_wt :
                                            (HsWithTranscriptMem ro hsPtr hs6 (bt.update msg).2 cid?
                                              ⋆ (region pIn 146 ⋆ region pLen 8 ⋆ R)) m6 :=
                                          hrep5 hs6 m6 rfl hm6
                                        have hpop1 : (region pLen 8 ⋆ (region pIn 146 ⋆
                                            (HsWithTranscriptMem ro hsPtr hs6 (bt.update msg).2 cid?
                                              ⋆ R))) m6 := by fperm hm6_wt
                                        obtain ⟨mf2, hmf2, hrest2⟩ := pop_stack_1 hpop1
                                        refine ⟨mf2, hmf2, ?_⟩
                                        obtain ⟨mf1, hmf1, hm_fin⟩ := pop_stack_1 hrest2
                                        exact hdone1 (1#32, ()) mf2
                                          ⟨mf1, hmf1, hQok hs6 mf1 hhs6 hm_fin⟩
                                      dsimp only [wpRoInd, Arg.val]
                                      apply hfin; fperm
                            | false =>
                              rw [ite_eq_right (by decide)]
                              simp only [hok, Bool.not_false, ↓reduceIte] at hrest
                              step_ops; rw [wpRoInd_jnz]
                              refine ⟨fun _ => ?_, fun hf => (by cases hf)⟩
                              step_ops; dsimp only [wpRoInd, Arg.val]
                              exact hpopBoth (-51#32) m3 hm3_reg hrest

#assert_std3 hs_step_cert_verify_inner_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
