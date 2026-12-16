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
# WP Soundness Proof for `hs_extract_hrr_cookie`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem extractHrrCookieAux_ge_fuel :
    ∀ fuel1 fuel2 msg pos endPos cur,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      extractHrrCookieAux fuel1 msg pos endPos cur = extractHrrCookieAux fuel2 msg pos endPos cur
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, msg, pos, endPos, cur, h1, _ => by
    unfold extractHrrCookieAux
    rw [ite_eq_right (by omega : ¬ (pos < endPos)), ite_eq_left (by omega : pos ≥ endPos)]
  | f1 + 1, 0, msg, pos, endPos, cur, _, h2 => by
    unfold extractHrrCookieAux
    rw [ite_eq_left (by omega : pos ≥ endPos), ite_eq_right (by omega : ¬ (pos < endPos))]
  | f1 + 1, f2 + 1, msg, pos, endPos, cur, h1, h2 => by
    unfold extractHrrCookieAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]; dsimp only
      by_cases het : (hsReadU16Nat msg pos == 44) = true
      · rw [ite_eq_left het, ite_eq_left het]
        by_cases hbad : hsReadU16Nat msg (pos + 4) = 0 ∨ hsReadU16Nat msg (pos + 4) > 126
        · rw [ite_eq_left hbad, ite_eq_left hbad]
        · rw [ite_eq_right hbad, ite_eq_right hbad]
          exact extractHrrCookieAux_ge_fuel f1 f2 msg _ endPos _ (by omega) (by omega)
      · rw [ite_eq_right het, ite_eq_right het]
        exact extractHrrCookieAux_ge_fuel f1 f2 msg _ endPos cur (by omega) (by omega)

private theorem hrrCookieExtsWellFramedAux_ge_fuel :
    ∀ fuel1 fuel2 msg pos endPos seen44,
      endPos - pos ≤ fuel1 → endPos - pos ≤ fuel2 →
      hrrCookieExtsWellFramedAux fuel1 msg pos endPos seen44 =
        hrrCookieExtsWellFramedAux fuel2 msg pos endPos seen44
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, msg, pos, endPos, seen44, h1, _ => by
    unfold hrrCookieExtsWellFramedAux
    have hge : pos ≥ endPos := by omega
    rw [ite_eq_left hge]; simp [hge]
  | f1 + 1, 0, msg, pos, endPos, seen44, _, h2 => by
    unfold hrrCookieExtsWellFramedAux
    have hge : pos ≥ endPos := by omega
    rw [ite_eq_left hge]; simp [hge]
  | f1 + 1, f2 + 1, msg, pos, endPos, seen44, h1, h2 => by
    unfold hrrCookieExtsWellFramedAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      by_cases h4 : pos + 4 > endPos
      · rw [ite_eq_left h4, ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_right h4]; dsimp only
        by_cases hel : pos + 4 + hsReadU16Nat msg (pos + 2) > endPos
        · rw [ite_eq_left hel, ite_eq_left hel]
        · rw [ite_eq_right hel, ite_eq_right hel]
          by_cases het : (hsReadU16Nat msg pos == 44) = true
          · rw [ite_eq_left het, ite_eq_left het]
            by_cases hs : (seen44 || decide (hsReadU16Nat msg (pos + 2) < 2)) = true
            · rw [ite_eq_left hs, ite_eq_left hs]
            · rw [ite_eq_right hs, ite_eq_right hs]
              by_cases hc : (hsReadU16Nat msg (pos + 4) == 0 ||
                  decide (hsReadU16Nat msg (pos + 4) > 126) ||
                  decide (2 + hsReadU16Nat msg (pos + 4) ≤ hsReadU16Nat msg (pos + 2))) = true
              · rw [ite_eq_left hc, ite_eq_left hc]
                exact hrrCookieExtsWellFramedAux_ge_fuel f1 f2 msg _ endPos true
                  (by omega) (by omega)
              · rw [ite_eq_right hc, ite_eq_right hc]
          · rw [ite_eq_right het, ite_eq_right het]
            exact hrrCookieExtsWellFramedAux_ge_fuel f1 f2 msg _ endPos seen44 (by omega) (by omega)

private theorem extractHrrCookieAux_no44 :
    ∀ fuel msg pos endPos cur,
      hrrCookieExtsWellFramedAux fuel msg pos endPos true = true →
      extractHrrCookieAux fuel msg pos endPos cur = some cur
  | 0, _, pos, endPos, cur, hwf => by
    unfold hrrCookieExtsWellFramedAux at hwf
    unfold extractHrrCookieAux
    simp only [decide_eq_true_eq] at hwf
    rw [ite_eq_right (by omega : ¬ (pos < endPos))]
  | fuel + 1, msg, pos, endPos, cur, hwf => by
    unfold hrrCookieExtsWellFramedAux at hwf
    unfold extractHrrCookieAux
    by_cases hge : pos ≥ endPos
    · rw [ite_eq_left hge]
    · rw [ite_eq_right hge] at hwf ⊢
      by_cases h4 : pos + 4 > endPos
      · rw [ite_eq_left h4] at hwf; cases hwf
      · rw [ite_eq_right h4] at hwf; dsimp only at hwf ⊢
        by_cases hel : pos + 4 + hsReadU16Nat msg (pos + 2) > endPos
        · rw [ite_eq_left hel] at hwf; cases hwf
        · rw [ite_eq_right hel] at hwf
          by_cases het : (hsReadU16Nat msg pos == 44) = true
          · rw [ite_eq_left het] at hwf; simp at hwf
          · rw [ite_eq_right het] at hwf ⊢
            exact extractHrrCookieAux_no44 fuel msg _ endPos cur hwf

private theorem capture_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m_cur : Mem 64} {P : Mem 64 → Prop}
    (hP : P m_cur) (h : ∀ m1, P m1 → wpRoInd ro Γ Ψ Q X e m1) :
    wpRoInd ro Γ Ψ Q X e m_cur := h m_cur hP

/-- `hs_extract_hrr_cookie(hs, in, in_len)` extracts optional HRR `cookie` (`44`, `1..126` B)
into `hs->hrr_cookie`, `hs->hrr_cookie_len`, and `hs->hrr_had_cookie`. -/
public theorem hs_extract_hrr_cookie_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hCopy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro)) :
    ∀ xs m Q X, hsExtractHrrCookieSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_extract_hrr_cookie_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X ⟨hs, msg, R, hml, h42, hwf, hm, hfb, hQ0⟩
  unfold Func.wpRoInd hs_extract_hrr_cookie_body
  have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
  let hs0 := (hs.set_hrr_cookie_len 0#16).set_hrr_had_cookie 0#8
  obtain ⟨m_rem, hm_eq, hRm⟩ := sep_eq_rem_intro hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine capture_mem (P := Eq (hs0.At hsPtr) ⋆ Eq m_rem) (by fperm) fun m1 hm1_hs0 => ?_
      have hm1R : (Eq (hs0.At hsPtr) ⋆ R) m1 := sep_eq_rem_elim hm1_hs0 hRm
      have hfb1 : FrameBytesReadable ro m1 (Eq m_rem) inPtr msg := by
        rcases hfb with hram | ⟨hdisj, R_ro, hro⟩
        · exact Or.inl fun _ heq => heq ▸ hram m_rem hRm
        · exact Or.inr ⟨hs_replace_disj_ro hdisj hm_eq hm1_hs0, R_ro, hro⟩
      have hbr1 : BytesReadable ro m1 inPtr msg := frameBytesReadable_to_bytesReadable hm1_hs0 hfb1
      have h38 : loadVal (roLoadMem ro.mem m1) i8 (inPtr + 38#64) = some (msg.getD 38 0).toBitVec :=
        load_byte_bytesReadable (by omega) hmsgMax hbr1
      let sid := (msg.getD 38 0).toNat
      have hsidLt : sid < 256 := (msg.getD 38 0).toBitVec.isLt
      have hsidZ : (BitVec.setWidth 64 (msg.getD 38 0).toBitVec).toNat = sid := by
        rw [bv8_zext64_toNat, UInt8.toNat_toBitVec]
      have hpos0To : ((4 : BitVec 64) + 34 + 1 +
          BitVec.setWidth 64 (msg.getD 38 0).toBitVec + 3).toNat =
          42 + sid := by
        rw [BitVec.toNat_add, BitVec.toNat_add,
          show ((4 : BitVec 64) + 34 + 1).toNat = 39 by decide,
          hsidZ, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hpos0Bv : (4 : BitVec 64) + 34 + 1 + BitVec.setWidth 64 (msg.getD 38 0).toBitVec + 3 =
          BitVec.ofNat 64 (42 + sid) :=
        BitVec.eq_of_toNat_eq (by rw [hpos0To, bv64_ofNat_toNat (by omega)])
      dsimp only [extractHrrCookiePure] at hQ0
      dsimp only [hrrCookieExtsWellFramed] at hwf
      rw [ite_eq_right (by omega : ¬ (msg.length < 42))] at hQ0 hwf
      refine ⟨_, h38, ?_⟩
      by_cases hp0 : 42 + sid + 2 > msg.length
      · rw [ite_eq_left hp0] at hQ0
        have hgtT : BitVec.ult inLen (BitVec.ofNat 64 (42 + sid) + 2) = true := by
          simp [BitVec.ult, BitVec.toNat_add, bv64_ofNat_toNat (by omega : 42 + sid < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 42 + sid + 2 < 2 ^ 64), ← hml, hp0]
        sym =>
          fsteps_nogrp
          all_goals tactic =>
            first | exact hQ0 hs0 m1 rfl hm1R | (exfalso; bv_omega)
      · rw [ite_eq_right hp0] at hQ0 hwf
        have hgtF : BitVec.ult inLen (BitVec.ofNat 64 (42 + sid) + 2) = false := by
          simp [BitVec.ult, BitVec.toNat_add, bv64_ofNat_toNat (by omega : 42 + sid < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 42 + sid + 2 < 2 ^ 64), ← hml]; omega
        sym =>
          fsteps_nogrp
          all_goals (try (tactic => exfalso; bv_omega))
          ftactic =>
            refine wpRoInd_call_m hU16 ?_
            dsimp only [vals, Arg.val]
            rw [hpos0Bv]
            refine bytesReadable_hsReadU16 (off := 42 + sid) (by omega) hmsgMax hbr1 ?_
            let extsBv := hsReadU16At msg (42 + sid)
            have hextsNat : extsBv.toNat = hsReadU16Nat msg (42 + sid) :=
              hsReadU16At_toNat msg (42 + sid)
            have hextsZ : (BitVec.setWidth 64 extsBv).toNat = hsReadU16Nat msg (42 + sid) := by
              rw [bv16_zext64_toNat, hextsNat]
            have hextsLt : hsReadU16Nat msg (42 + sid) < 65536 := hextsNat ▸ extsBv.isLt
            let pos1 := 42 + sid + 2
            have hpos1Bv : BitVec.ofNat 64 (42 + sid) + 2 = BitVec.ofNat 64 pos1 := by
              rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_ofNat_add_ofNat]
            have hendBv : BitVec.ofNat 64 pos1 + BitVec.setWidth 64 extsBv =
                BitVec.ofNat 64 (pos1 + hsReadU16Nat msg (42 + sid)) :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_add, bv64_ofNat_toNat (by omega), hextsZ,
                  Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])
            by_cases hlenNe : pos1 + hsReadU16Nat msg (42 + sid) ≠ msg.length
            · have hneB : (pos1 + hsReadU16Nat msg (42 + sid) != msg.length) = true := by
                simp [hlenNe]
              rw [ite_eq_left hneB] at hQ0
              have hbvNe : BitVec.ofNat 64 (pos1 + hsReadU16Nat msg (42 + sid)) ≠ inLen := by
                intro h; have := congrArg BitVec.toNat h
                rw [bv64_ofNat_toNat (by omega), ← hml] at this; exact hlenNe this
              sym =>
                fsteps_nogrp
                all_goals tactic =>
                  first
                  | exact hQ0 hs0 m1 rfl hm1R
                  | (exfalso; have h1 : (4 : BitVec 64) + 34 + 1 +
                      BitVec.setWidth 64 (msg.getD 38 0).toBitVec + 3 + 2 +
                      BitVec.setWidth 64 extsBv ≠ inLen := by
                        rw [hpos0Bv, hpos1Bv, hendBv]; exact hbvNe
                     exact h1 ‹_›)
            · have hlenEq : pos1 + hsReadU16Nat msg (42 + sid) = msg.length :=
                Classical.byContradiction hlenNe
              have hneF : ¬ ((pos1 + hsReadU16Nat msg (42 + sid) != msg.length) = true) := by
                simp [hlenEq]
              rw [ite_eq_right hneF] at hQ0 hwf
              have hbvEq : BitVec.ofNat 64 (pos1 + hsReadU16Nat msg (42 + sid)) = inLen :=
                BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat (by omega), hlenEq, hml])
              have hbvEq' : (4 : BitVec 64) + 34 + 1 +
                  BitVec.setWidth 64 (msg.getD 38 0).toBitVec + 3 + 2 +
                  BitVec.setWidth 64 extsBv = inLen := by
                rw [hpos0Bv, hpos1Bv, hendBv]; exact hbvEq
              sym =>
                fsteps_nogrp
                all_goals (try (tactic => exfalso; exact ‹_ ≠ inLen› hbvEq'))
                ftactic =>
                  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) mc =>
                    p.toNat ≤ msg.length ∧
                    ∃ (cur : Option (List UInt8)),
                      let hsCur := match cur with
                        | none => hs0
                        | some ck =>
                          ((hs0.set_hrr_cookie
  (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                            (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
                      (Eq (hsCur.At hsPtr) ⋆ Eq m_rem) mc ∧
                      FrameBytesReadable ro mc (Eq m_rem) inPtr msg ∧
                      hrrCookieExtsWellFramedAux (msg.length - p.toNat) msg p.toNat msg.length
                        cur.isSome = true ∧
                      match extractHrrCookieAux (msg.length - p.toNat) msg p.toNat msg.length
                          cur with
                      | none =>
                        ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                          hs' = { hs0 with hrr_cookie := hs'.hrr_cookie } →
                          (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
                      | some none => ∀ m', (Eq (hs0.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
                      | some (some ck) =>
                        let hs' :=
                          ((hs0.set_hrr_cookie
  (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                            (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
                        ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
                  rw [hpos1Bv, hendBv, hbvEq]
                  refine wpRoInd_loop_inv (ts := [i64]) Inv (fun (p, ()) _ => msg.length - p.toNat)
                    (fun J hJ => ?_) (fun J (p, ()) mc hInv ih => ?_)
                  · dsimp only [wpRoInd, vals, Arg.val]
                    have hpos1To : (BitVec.ofNat 64 pos1).toNat = pos1 :=
                      bv64_ofNat_toNat (by omega)
                    have hsub : msg.length - pos1 = hsReadU16Nat msg (42 + sid) := by omega
                    refine hJ (BitVec.ofNat 64 pos1, ()) m1
                      ⟨by rw [hpos1To]; omega, none, hm1_hs0, hfb1, ?_, ?_⟩
                    · rw [hpos1To, hsub, ← hlenEq]; exact hwf
                    · rw [hpos1To, hsub, ← hlenEq]; exact hQ0
                  · rcases hInv with ⟨hpLe, cur, hmc, hfbc, hwfCur, hQ⟩
                    dsimp only [Blocks.get]
                    let hsCur := match cur with
                      | none => hs0
                      | some ck =>
                        ((hs0.set_hrr_cookie
  (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                          (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
                    have hbrc : BytesReadable ro mc inPtr msg :=
                      frameBytesReadable_to_bytesReadable hmc hfbc
                    by_cases hlt : p.toNat < msg.length
                    · obtain ⟨rem', hremEq⟩ := Nat.exists_eq_succ_of_ne_zero
                        (by omega : msg.length - p.toNat ≠ 0)
                      rw [hremEq] at hQ hwfCur
                      unfold hrrCookieExtsWellFramedAux at hwfCur
                      rw [ite_eq_right (by omega : ¬ (p.toNat ≥ msg.length))] at hwfCur
                      have h4Le : p.toNat + 4 ≤ msg.length := Classical.byContradiction fun h4 => by
                        have h4' : p.toNat + 4 > msg.length := by omega
                        rw [ite_eq_left h4'] at hwfCur; cases hwfCur
                      rw [ite_eq_right (by omega : ¬ (p.toNat + 4 > msg.length))] at hwfCur
                      dsimp only at hwfCur
                      have helLe : p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2) ≤ msg.length :=
                        Classical.byContradiction fun hel => by
                          have hel' : p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2) > msg.length :=
                            by omega
                          rw [ite_eq_left hel'] at hwfCur; cases hwfCur
                      rw [ite_eq_right (by omega : ¬ (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2) >
                        msg.length))] at hwfCur
                      unfold extractHrrCookieAux at hQ
                      rw [ite_eq_right (by omega : ¬ (p.toNat ≥ msg.length))] at hQ
                      have hofP : BitVec.ofNat 64 p.toNat = p := by simp
                      have hofP2 : BitVec.ofNat 64 (p.toNat + 2) = p + 2 := by
                        rw [BitVec.ofNat_add, hofP]; rfl
                      have hofP4 : BitVec.ofNat 64 (p.toNat + 4) = p + 4 := by
                        rw [BitVec.ofNat_add, hofP]; rfl
                      have hultT : BitVec.ult p inLen = true := by simp [BitVec.ult, ← hml, hlt]
                      dsimp only [wpRoInd, Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1,
                        lift2, liftCmp,
                        CmpOp.evalBits, CmpOp.evalBool, i16, i32, i64]
                      refine ⟨fun _ => ?_, fun hf => by
                        dsimp only [Arg.val, liftCmp, CmpOp.evalBits, CmpOp.evalBool] at hf
                        rw [hultT] at hf; cases hf⟩
                      rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                      refine wpRoInd_call_m hU16 ?_
                      dsimp only [vals, Arg.val]
                      rw [← hofP]
                      refine bytesReadable_hsReadU16 (off := p.toNat) (by omega) hmsgMax hbrc ?_
                      rw [hofP]
                      rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                      rw [wpRoInd.eq_def]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                      refine wpRoInd_call_m hU16 ?_
                      dsimp only [vals, Arg.val]
                      rw [BitVec.add_assoc, ← hofP2]
                      refine bytesReadable_hsReadU16 (off := p.toNat + 2) (by omega) hmsgMax hbrc ?_
                      let et := hsReadU16At msg p.toNat
                      let elBv := hsReadU16At msg (p.toNat + 2)
                      have hetNat : et.toNat = hsReadU16Nat msg p.toNat :=
                        hsReadU16At_toNat msg p.toNat
                      have helNat : elBv.toNat = hsReadU16Nat msg (p.toNat + 2) :=
                        hsReadU16At_toNat msg (p.toNat + 2)
                      have helZ : (BitVec.setWidth 64 elBv).toNat =
                          hsReadU16Nat msg (p.toNat + 2) := by
                        rw [bv16_zext64_toNat, helNat]
                      have hnextTo : (p + 4#64 + BitVec.setWidth 64 elBv).toNat =
                          p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2) := by
                        rw [BitVec.toNat_add, BitVec.toNat_add,
                          show (4#64 : BitVec 64).toNat = 4 from rfl,
                          Nat.mod_eq_of_lt (by omega), helZ, Nat.mod_eq_of_lt (by omega)]
                      rw [wpRoInd.eq_def]
                      dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, lift2]
                      rw [wpRoInd.eq_def]
                      dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, lift2]
                      refine wpRoInd_group1 (ts := []) (fun _ m_next =>
                          ∃ cur' : Option (List UInt8),
                            let hsCur' := match cur' with
                              | none => hs0
                              | some ck =>
                                ((hs0.set_hrr_cookie
  (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                                  (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
                            (Eq (hsCur'.At hsPtr) ⋆ Eq m_rem) m_next ∧
                            FrameBytesReadable ro m_next (Eq m_rem) inPtr msg ∧
                            hrrCookieExtsWellFramedAux rem' msg
                              (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2))
                              msg.length cur'.isSome = true ∧
                            match extractHrrCookieAux rem' msg
                                (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2))
                                msg.length cur' with
                            | none =>
                              ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
                                hs' = { hs0 with hrr_cookie := hs'.hrr_cookie } →
                                (Eq (hs'.At hsPtr) ⋆ R) m' → Q (0#32, ()) m'
                            | some none => ∀ m', (Eq (hs0.At hsPtr) ⋆ R) m' → Q (1#32, ()) m'
                            | some (some ck) =>
                              let hs' :=
                                ((hs0.set_hrr_cookie
  (c0ArrSetPrefix hs0.hrr_cookie ck)).set_hrr_cookie_len
                                  (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
                              ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → Q (1#32, ()) m') ?_ ?_
                      · intro J2 hJ2
                        by_cases het44 : et = 44#16
                        · have het44N : hsReadU16Nat msg p.toNat = 44 := by
                            rw [← hetNat, het44]; decide
                          have het44B : (hsReadU16Nat msg p.toNat == 44) = true := by simp [het44N]
                          rw [ite_eq_left het44B] at hwfCur hQ
                          have hcurNone : cur = none := by
                            cases cur with
                            | none => rfl
                            | some ck => simp at hwfCur
                          subst hcurNone
                          dsimp only [Option.isSome] at hwfCur
                          have hel2 : 2 ≤ hsReadU16Nat msg (p.toNat + 2) :=
                            Classical.byContradiction fun h2 => by
                              have h2' :
                                  (false || decide (hsReadU16Nat msg (p.toNat + 2) < 2)) = true :=
                                by
                                simp; omega
                              rw [ite_eq_left h2'] at hwfCur; cases hwfCur
                          have hcondF : ¬ ((false ||
                              decide (hsReadU16Nat msg (p.toNat + 2) < 2)) = true) := by simp; omega
                          rw [ite_eq_right hcondF] at hwfCur
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => exfalso; rw [het44] at *; bv_omega))
                            ftactic =>
                              refine wpRoInd_call_m hU16 ?_
                              dsimp only [vals, Arg.val]
                              rw [← hofP4]
                              refine bytesReadable_hsReadU16 (off := p.toNat + 4) (by omega)
                                hmsgMax hbrc ?_
                              rw [hofP4]
                              let ckBv := hsReadU16At msg (p.toNat + 4)
                              have hckNat : ckBv.toNat = hsReadU16Nat msg (p.toNat + 4) :=
                                hsReadU16At_toNat msg (p.toNat + 4)
                              have hckZ : (BitVec.setWidth 64 ckBv).toNat =
                                  hsReadU16Nat msg (p.toNat + 4) := by
                                rw [bv16_zext64_toNat, hckNat]
                              by_cases hckBad : hsReadU16Nat msg (p.toNat + 4) = 0 ∨
                                  hsReadU16Nat msg (p.toNat + 4) > 126
                              · rw [ite_eq_left hckBad] at hQ
                                have hckBadBv : (hsReadU16At msg (p.toNat + 4)).toNat = 0 ∨
                                    (hsReadU16At msg (p.toNat + 4)).toNat > 126 := by rwa [hckNat]
                                sym =>
                                  fsteps_nogrp
                                  all_goals tactic =>
                                    first
                                    | exact hQ hs0 mc rfl (sep_eq_rem_elim hmc hRm)
                                    | (exfalso; rcases hckBadBv with h0 | hgt <;> bv_omega)
                              · rw [ite_eq_right hckBad] at hQ
                                have hckPos : 0 < hsReadU16Nat msg (p.toNat + 4) := by omega
                                have hckLe126 : hsReadU16Nat msg (p.toNat + 4) ≤ 126 := by omega
                                have h2ckLe : 2 + hsReadU16Nat msg (p.toNat + 4) ≤
                                    hsReadU16Nat msg (p.toNat + 2) :=
                                  Classical.byContradiction fun hgt => by
                                    have hcF : ¬ ((hsReadU16Nat msg (p.toNat + 4) == 0 ||
                                        decide (hsReadU16Nat msg (p.toNat + 4) > 126) ||
                                        decide (2 + hsReadU16Nat msg (p.toNat + 4) ≤
                                          hsReadU16Nat msg (p.toNat + 2))) = true) := by simp; omega
                                    rw [ite_eq_right hcF] at hwfCur; cases hwfCur
                                have hcT : (hsReadU16Nat msg (p.toNat + 4) == 0 ||
                                    decide (hsReadU16Nat msg (p.toNat + 4) > 126) ||
                                    decide (2 + hsReadU16Nat msg (p.toNat + 4) ≤
                                      hsReadU16Nat msg (p.toNat + 2))) = true := by simp [h2ckLe]
                                rw [ite_eq_left hcT] at hwfCur
                                have hckPosBv : 0 < (hsReadU16At msg (p.toNat + 4)).toNat := by
                                  dsimp only [ckBv] at hckNat; omega
                                have hckLe126Bv : (hsReadU16At msg (p.toNat + 4)).toNat ≤ 126 := by
                                  dsimp only [ckBv] at hckNat; omega
                                sym =>
                                  fsteps_nogrp
                                  all_goals (try (tactic => exfalso; bv_omega))
                                  ftactic =>
                                    let ck := (msg.drop (p.toNat + 4 + 2)).take
                                      (hsReadU16Nat msg (p.toNat + 4))
                                    have hckL : ck.length = hsReadU16Nat msg (p.toNat + 4) :=
                                      List.length_take_of_le (by rw [List.length_drop]; omega)
                                    have hofP6 : BitVec.ofNat 64 (p.toNat + 4 + 2) = p + 4 + 2 := by
                                      rw [BitVec.ofNat_add, hofP4]; rfl
                                    have hfCk := hs_focus_prefix (hs := hs0) (off := 2322)
                                      (n := 126)
                                      (k := hsReadU16Nat msg (p.toNat + 4)) hckLe126 (by decide)
                                      (SSL_HANDSHAKE.slice_hrr_cookie hs0) hmc
                                    have hfbCk : FrameBytesReadable ro mc
                                        (Eq (((c0ArrToByteList hs0.hrr_cookie).drop
                                            (hsReadU16Nat msg (p.toNat + 4))).At
                                          (hsPtr + 2322#64 +
                                            BitVec.ofNat 64 (hsReadU16Nat msg (p.toNat + 4)))) ⋆
                                          hsFieldFrame hs0 hsPtr 2322 126 (Eq m_rem))
                                        (inPtr + (p + 4) + 2) ck := by
                                      rw [BitVec.add_assoc inPtr (p + 4) 2, ← hofP6]
                                      have hfb_s := frameBytesReadable_slice
                                        (off := p.toNat + 4 + 2)
                                        (n := hsReadU16Nat msg (p.toNat + 4)) (by omega)
                                        hmsgMax hfbc
                                      unfold hsFieldFrame
                                      exact frameBytesReadable_extend_sep
                                        (frameBytesReadable_extend_sep hfb_s)
                                    refine wpRoInd_call_m hCopy ?_
                                    dsimp only [bsslMemcpyU8Spec, vals, Arg.val]
                                    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                                      BitVec.add_zero]
                                    refine Or.inr (Or.inr ⟨ck, _, by rw [hckZ, hckL],
                                      by rw [hckZ]; exact hfCk, hfbCk, fun m2 hm2 => ?_⟩)
                                    let hsCk1 :=
                                      hs0.set_hrr_cookie (c0ArrSetPrefix hs0.hrr_cookie ck)
                                    have hsetCk : hs0.toBytes.take 2322 ++
                                        c0ArrToByteList (c0ArrSetPrefix hs0.hrr_cookie ck) ++
                                        hs0.toBytes.drop (2322 + 126) = hsCk1.toBytes :=
                                      SSL_HANDSHAKE.set_hrr_cookie_toBytes hs0 _
                                    have hm2_hs : (Eq (hsCk1.At hsPtr) ⋆ Eq m_rem) m2 :=
                                      hs_repack_prefix hckL hckLe126 (by decide) hsetCk hm2
                                    generalize hhsCk1Eq : hsCk1 = hsCk1v at hm2_hs
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        subst hhsCk1Eq
                                        have hckBvEq :
                                            BitVec.setWidth 16 (BitVec.setWidth 64 ckBv) =
                                            BitVec.ofNat 16 ck.length :=
                                          BitVec.eq_of_toNat_eq (by
                                            rw [BitVec.toNat_setWidth, hckZ, hckL,
                                              BitVec.toNat_ofNat])
                                        let hsCk2 := (hsCk1.set_hrr_cookie_len
                                          (BitVec.ofNat 16 ck.length)).set_hrr_had_cookie 1#8
                                        refine ⟨some ck, ?_, ?_, hwfCur, hQ⟩
                                        · change (Eq (hsCk2.At hsPtr) ⋆ Eq m_rem) _
                                          dsimp only [hsCk2]; rw [← hckBvEq]; fperm
                                        · rcases hfbc with hram | ⟨hd, R_ro, hro⟩
                                          · exact Or.inl hram
                                          · exact Or.inr ⟨hs_replace_disj_ro hd hmc
                                              (by change (Eq (hsCk2.At hsPtr) ⋆ Eq m_rem) _
                                                  dsimp only [hsCk2]; rw [← hckBvEq]; fperm),
                                              R_ro, hro⟩
                        · have hetNe44 : ¬ ((hsReadU16Nat msg p.toNat == 44) = true) := by
                            simp only [beq_iff_eq, ← hetNat]
                            intro h; exact het44 (BitVec.eq_of_toNat_eq (by simpa using h))
                          rw [ite_eq_right hetNe44] at hwfCur hQ
                          sym =>
                            fsteps_nogrp
                            all_goals tactic =>
                              first
                              | exact ⟨cur, hmc, hfbc, hwfCur, hQ⟩
                              | (exfalso; exact het44 ((bv16_zext32_eq_iff et 44#16).mp ‹_›))
                      · rintro _ ⟨⟩ m_next ⟨cur', hm_next, hfb_next, hwf_next, hQ_next⟩
                        have hwf' := hrrCookieExtsWellFramedAux_ge_fuel rem'
                          (msg.length - (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2)))
                          msg (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2)) msg.length cur'.isSome
                          (by omega) (Nat.le_refl _)
                        have hext' := extractHrrCookieAux_ge_fuel rem'
                          (msg.length - (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2)))
                          msg (p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2)) msg.length cur'
                          (by omega) (Nat.le_refl _)
                        rw [hwf'] at hwf_next; rw [hext'] at hQ_next
                        have hnextTo' : (p + 4 + BitVec.setWidth 64 elBv).toNat =
                            p.toNat + 4 + hsReadU16Nat msg (p.toNat + 2) := hnextTo
                        refine ih (p + 4 + BitVec.setWidth 64 elBv, ()) m_next
                          (by dsimp only; rw [hnextTo']; omega)
                          ⟨by rw [hnextTo']; omega, cur', hm_next, hfb_next, ?_, ?_⟩
                        · rw [hnextTo']; exact hwf_next
                        · rw [hnextTo']; exact hQ_next
                    · have hpeq : p.toNat = msg.length := by omega
                      have hrem0 : msg.length - p.toNat = 0 := by omega
                      rw [hrem0] at hQ; unfold extractHrrCookieAux at hQ
                      rw [ite_eq_right (by omega : ¬ (p.toNat < msg.length))] at hQ
                      have hQdone : Q (1#32, ()) mc := by
                        cases cur with
                        | none => exact hQ mc (sep_eq_rem_elim hmc hRm)
                        | some ck => exact hQ mc (sep_eq_rem_elim hmc hRm)
                      sym =>
                        fsteps_nogrp
                        all_goals tactic => first | exact hQdone | (exfalso; bv_omega)

#assert_std3 hs_extract_hrr_cookie_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
