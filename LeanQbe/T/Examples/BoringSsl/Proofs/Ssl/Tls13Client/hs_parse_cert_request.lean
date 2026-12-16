/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.SeenHelpers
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
# WP Soundness Proof for `hs_parse_cert_request`
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

private theorem parseCertAuthDnsAux_ge_fuel :
    ∀ f1 f2 msg cp cend, cend - cp ≤ f1 → cend - cp ≤ f2 →
      parseCertAuthDnsAux f1 msg cp cend = parseCertAuthDnsAux f2 msg cp cend
  | 0, 0, _, _, _, _, _ => rfl
  | 0, f2 + 1, msg, cp, cend, h1, _ => by
    unfold parseCertAuthDnsAux; rw [ite_eq_left (by omega : cp ≥ cend)]
  | f1 + 1, 0, msg, cp, cend, _, h2 => by
    unfold parseCertAuthDnsAux; rw [ite_eq_left (by omega : cp ≥ cend)]
  | f1 + 1, f2 + 1, msg, cp, cend, h1, h2 => by
    unfold parseCertAuthDnsAux
    by_cases hge : cp ≥ cend
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      by_cases h2 : cp + 2 > cend
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]; dsimp only
        by_cases hbad : hsReadU16Nat msg cp = 0 ∨ cp + 2 + hsReadU16Nat msg cp > cend
        · rw [ite_eq_left hbad, ite_eq_left hbad]
        · rw [ite_eq_right hbad, ite_eq_right hbad]
          exact parseCertAuthDnsAux_ge_fuel f1 f2 msg _ cend (by omega) (by omega)

private theorem parseCertRequestAux_ge_fuel :
    ∀ f1 f2 msg epos seen sigSeen, msg.length - epos ≤ f1 → msg.length - epos ≤ f2 →
      parseCertRequestAux f1 msg epos seen sigSeen =
        parseCertRequestAux f2 msg epos seen sigSeen
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, f2 + 1, msg, epos, seen, sigSeen, h1, _ => by
    unfold parseCertRequestAux
    rw [ite_eq_left (by omega : epos ≥ msg.length)]
    cases sigSeen <;> simp [show ¬ (epos < msg.length) by omega]
  | f1 + 1, 0, msg, epos, seen, sigSeen, _, h2 => by
    unfold parseCertRequestAux
    rw [ite_eq_left (by omega : epos ≥ msg.length)]
    cases sigSeen <;> simp [show ¬ (epos < msg.length) by omega]
  | f1 + 1, f2 + 1, msg, epos, seen, sigSeen, h1, h2 => by
    unfold parseCertRequestAux
    by_cases hge : epos ≥ msg.length
    · rw [ite_eq_left hge, ite_eq_left hge]
    · rw [ite_eq_right hge, ite_eq_right hge]
      by_cases h4 : epos + 4 > msg.length
      · rw [ite_eq_left h4, ite_eq_left h4]
      · rw [ite_eq_right h4, ite_eq_right h4]; dsimp only
        by_cases hel : epos + 4 + hsReadU16Nat msg (epos + 2) > msg.length
        · rw [ite_eq_left hel, ite_eq_left hel]
        · rw [ite_eq_right hel, ite_eq_right hel]
          by_cases hdup : seen.contains (hsReadU16Nat msg epos) = true
          · rw [ite_eq_left hdup, ite_eq_left hdup]
          · rw [ite_eq_right hdup, ite_eq_right hdup]
            by_cases h0d : (hsReadU16Nat msg epos == 0x000d) = true
            · rw [ite_eq_left h0d, ite_eq_left h0d]
              by_cases hel4 : hsReadU16Nat msg (epos + 2) < 4
              · rw [ite_eq_left hel4, ite_eq_left hel4]
              · rw [ite_eq_right hel4, ite_eq_right hel4]
                by_cases hsl : 2 + hsReadU16Nat msg (epos + 4) ≠ hsReadU16Nat msg (epos + 2) ∨
                    hsReadU16Nat msg (epos + 4) < 2 ∨ hsReadU16Nat msg (epos + 4) % 2 ≠ 0
                · rw [ite_eq_left hsl, ite_eq_left hsl]
                · rw [ite_eq_right hsl, ite_eq_right hsl]
                  exact parseCertRequestAux_ge_fuel f1 f2 msg _ _ true (by omega) (by omega)
            · rw [ite_eq_right h0d, ite_eq_right h0d]
              by_cases h2f : (hsReadU16Nat msg epos == 0x002f) = true
              · rw [ite_eq_left h2f, ite_eq_left h2f]
                by_cases hel4 : hsReadU16Nat msg (epos + 2) < 4
                · rw [ite_eq_left hel4, ite_eq_left hel4]
                · rw [ite_eq_right hel4, ite_eq_right hel4]
                  by_cases hcal : (2 + hsReadU16Nat msg (epos + 4) != hsReadU16Nat msg (epos + 2) ||
                      hsReadU16Nat msg (epos + 4) == 0) = true
                  · rw [ite_eq_left hcal, ite_eq_left hcal]
                  · rw [ite_eq_right hcal, ite_eq_right hcal]
                    by_cases hdns : (!parseCertAuthDnsAux (hsReadU16Nat msg (epos + 4)) msg
                        (epos + 4 + 2) (epos + 4 + 2 + hsReadU16Nat msg (epos + 4))) = true
                    · rw [ite_eq_left hdns, ite_eq_left hdns]
                    · rw [ite_eq_right hdns, ite_eq_right hdns]
                      exact parseCertRequestAux_ge_fuel f1 f2 msg _ _ sigSeen (by omega) (by omega)
              · rw [ite_eq_right h2f, ite_eq_right h2f]
                exact parseCertRequestAux_ge_fuel f1 f2 msg _ _ sigSeen (by omega) (by omega)

private def CrPostOk (ro : RoState) (hsPtr : BitVec 64) (hs1 : SSL_HANDSHAKE)
    (bt : BufferedTranscript) (cid? : Option Tls13Cipher) (msg : List UInt8)
    (R : Mem 64 → Prop) (Q : Post [i32]) : Prop :=
  if bt.err then ∀ m', (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆ R) m' → Q (-80#32, ()) m'
  else match bt.md? with
  | some h => bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
    ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
      hs' = ((hs1.set_transcript hs'.transcript).set_state 5#32).set_wait 3#32 →
      (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) m' → Q (1#32, ()) m'
  | none => if bt.bufferCap - bt.buffer.length < msg.length then
      ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64), hs' = hs1.set_transcript hs'.transcript →
        (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } none ⋆ R) m' → Q (-80#32, ()) m'
    else
      ∀ (hs' : SSL_HANDSHAKE) (m' : Mem 64),
        hs' = ((hs1.set_transcript hs'.transcript).set_state 5#32).set_wait 3#32 →
        (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 none ⋆ R) m' → Q (1#32, ()) m'

private theorem cr_seen_disj_br {ro : RoState} {pSeen inPtr : BitVec 64} {bsSeen msg : List UInt8}
    {seen : List Nat} {m mc : Mem 64}
    (hbsSeenL : bsSeen.length = 32) (hSeenRo : (bsSeen.At pSeen).inter ro.mem = ∅)
    (hdisj : m.inter ro.mem = ∅) (hbr : BytesReadable ro m inPtr msg)
    (hmc : (SeenU16Arr pSeen seen ⋆ Eq m) mc) :
    mc.inter ro.mem = ∅ ∧ BytesReadable ro mc inPtr msg := by
  have hmc_disj : mc.inter ro.mem = ∅ := by
    obtain ⟨ms, _, hu, hd, hms, rfl⟩ := sep_iff.mp hmc
    obtain ⟨b, hl, rfl⟩ := seenU16Arr_to_region hms
    exact sep_inter_ro_empty (bytes_inter_ro_same_len hSeenRo (by rw [hbsSeenL, hl])) hdisj
      (sep_iff.mpr ⟨b.At pSeen, m, hu, hd, rfl, rfl⟩)
  refine ⟨hmc_disj, ?_⟩
  rcases hbr with ⟨R_m, hm_msg⟩ | ⟨_, R_ro, hro⟩
  · obtain ⟨ms, _, hu, hd, _, rfl⟩ := sep_iff.mp hmc
    have hcomb : (Eq ms ⋆ (Eq (msg.At inPtr) ⋆ R_m)) mc :=
      sep_iff.mpr ⟨ms, m, hu, hd, rfl, hm_msg⟩
    exact Or.inl ⟨Eq ms ⋆ R_m, by fperm hcomb⟩
  · exact Or.inr ⟨hmc_disj, R_ro, hro⟩

private theorem cr_dn_loop_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]} {jE : Cont []}
    {inPtr cp0 cend : BitVec 64} {msg : List UInt8} {m2 : Mem 64} {P_ok : Prop}
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hmsgMax : msg.length < 2 ^ 64) (hcendLe : cend.toNat ≤ msg.length)
    (hmsgLe : msg.length ≤ 65542) (hcp0Le : cp0.toNat ≤ cend.toNat)
    (hbr_m2 : BytesReadable ro m2 inPtr msg)
    (hbad50 : done (-50#32, ()) m2 → done (-50#32, ()) m2)
    (hmatch : if !parseCertAuthDnsAux (cend.toNat - cp0.toNat) msg cp0.toNat cend.toNat then
        done (-50#32, ()) m2 else P_ok)
    (hjE : P_ok → jE () m2) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p45 =>
          .let_ (op2 (.cmp .ult i64) (.var p45.fst) (.var cend)) fun p46 =>
          .jnz (.var p46.fst)
            (.let_ (op2 (.add i64) (.var p45.fst) (.imm 2)) fun p47 =>
            .let_ (op2 (.cmp .ugt i64) (.var p47.fst) (.var cend)) fun p48 =>
            .jnz (.var p48.fst)
              (.let_ (op1 (.neg i32) (.imm 50)) fun pn => .jump done (.var pn.fst, ()))
              (.let_ (op2 (.add i64) (.var inPtr) (.var p45.fst)) fun pa =>
              .call (as := [i64]) (bs := [i16]) "hs_read_u16" (.var pa.fst, ()) fun pr =>
              .let_ (op1 (.zext 16 64) (.var pr.fst)) fun pz =>
              .let_ (op2 (.add i64) (.var p45.fst) (.imm 2)) fun p49 =>
              .group (sig := [[]])
                (fun _ => Blocks.cons (fun _ =>
                  .let_ (op1 (.neg i32) (.imm 50)) fun pn => .jump done (.var pn.fst, ()))
                  Blocks.nil)
                fun JsE =>
                .let_ (op2 (.cmp .eq i64) (.var pz.fst) (.imm 0)) fun p50 =>
                .jnz (.var p50.fst) (.jump JsE.fst ())
                  (.let_ (op2 (.add i64) (.var p49.fst) (.var pz.fst)) fun p51 =>
                  .let_ (op2 (.cmp .ugt i64) (.var p51.fst) (.var cend)) fun p52 =>
                  .jnz (.var p52.fst) (.jump JsE.fst ())
                    (.let_ (op2 (.add i64) (.var p49.fst) (.var pz.fst)) fun p53 =>
                      .jump Js.fst (.var p53.fst, ())))))
            (.jump jE ()))
          Blocks.nil)
        (fun Js => .jump Js.fst (.var cp0, ()))) m2 := by
  have _ := hbad50
  let InvC : Tup Val [i64] → Mem 64 → Prop := fun (cp, ()) mc' =>
    m2 = mc' ∧ cp.toNat ≤ cend.toNat ∧
    if !parseCertAuthDnsAux (cend.toNat - cp.toNat) msg cp.toNat cend.toNat then
      done (-50#32, ()) m2 else P_ok
  refine wpRoInd_loop_inv (ts := [i64]) InvC (fun (cp, ()) _ => cend.toNat - cp.toNat) ?_ ?_
  · intro JC hJC; dsimp only [wpRoInd, vals, Arg.val]
    exact hJC (cp0, ()) m2 ⟨rfl, hcp0Le, hmatch⟩
  · rintro JC ⟨cp, ⟨⟩⟩ mc' ⟨rfl, hcpLe, hmcC⟩ ihC
    simp only [Blocks.get]; step_ops; rw [wpRoInd_jnz]
    by_cases hcpLt : cp.toNat < cend.toNat
    · have hultC : BitVec.ult cp cend = true := by rw [BitVec.ult]; exact decide_eq_true hcpLt
      obtain ⟨fc, hfc⟩ : ∃ fc, cend.toNat - cp.toNat = fc + 1 :=
        ⟨cend.toNat - cp.toNat - 1, by omega⟩
      rw [hfc] at hmcC; unfold parseCertAuthDnsAux at hmcC
      rw [ite_eq_right (by omega : ¬ (cp.toNat ≥ cend.toNat))] at hmcC
      refine ⟨fun _ => ?_, fun hf => (by rw [hultC] at hf; cases hf)⟩
      have hcp2To : (cp + 2).toNat = cp.toNat + 2 := by
        rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      step_ops; rw [wpRoInd_jnz]
      by_cases hc2 : cp.toNat + 2 > cend.toNat
      · rw [ite_eq_left hc2] at hmcC; simp only [Bool.not_false, ↓reduceIte] at hmcC
        have hugtC : BitVec.ult cend (cp + 2) = true := by
          rw [BitVec.ult, hcp2To]; exact decide_eq_true hc2
        refine ⟨fun _ => ?_, fun hf => (by rw [hugtC] at hf; cases hf)⟩
        step_ops; rw [wpRoInd_jump]; exact hmcC
      · rw [ite_eq_right hc2] at hmcC
        have hugtCF : BitVec.ult cend (cp + 2) = false := by
          rw [BitVec.ult, hcp2To]; exact decide_eq_false (by omega)
        refine ⟨fun ht => (by rw [hugtCF] at ht; cases ht), fun _ => ?_⟩
        step_ops
        refine wpRoInd_call_u16 hU16 hbr_m2 (off := cp.toNat) (by omega) hmsgMax
          (by simp [Arg.val]) ?_
        let dnlBv := hsReadU16At msg cp.toNat
        have hdnlNat : dnlBv.toNat = hsReadU16Nat msg cp.toNat := hsReadU16At_toNat msg _
        have hdnlZ : (BitVec.setWidth 64 dnlBv).toNat = hsReadU16Nat msg cp.toNat := by
          rw [bv16_zext64_toNat, hdnlNat]
        have hdnlLt : hsReadU16Nat msg cp.toNat < 65536 := hdnlNat ▸ dnlBv.isLt
        by_cases hdnlBad :
            hsReadU16Nat msg cp.toNat = 0 ∨ cp.toNat + 2 + hsReadU16Nat msg cp.toNat > cend.toNat
        · rw [ite_eq_left hdnlBad] at hmcC; simp only [Bool.not_false, ↓reduceIte] at hmcC
          step_ops
          refine wpRoInd_group1_rev (ts := []) (fun () m' => m2 = m')
            (fun _ _ _ h => by
              subst h; simp only [Blocks.get]; step_ops; rw [wpRoInd_jump]; exact hmcC)
            fun jE50 hjE50 => ?_
          step_ops; rw [wpRoInd_jnz]
          rcases hdnlBad with h0 | hgt
          · have hz0 : BitVec.setWidth 64 dnlBv = 0 :=
              BitVec.eq_of_toNat_eq (by rw [hdnlZ, h0]; rfl)
            refine ⟨fun _ => by rw [wpRoInd_jump]; exact hjE50 () m2 rfl,
              fun hf => by dsimp only [dnlBv] at hz0; simp [hz0] at hf⟩
          · by_cases hz0 : BitVec.setWidth 64 dnlBv = 0
            · refine ⟨fun _ => by rw [wpRoInd_jump]; exact hjE50 () m2 rfl,
                fun hf => by dsimp only [dnlBv] at hz0; simp [hz0] at hf⟩
            · refine ⟨fun ht => by
                  dsimp only [dnlBv] at hz0; exact absurd (decide_eq_true_eq.mp ht) hz0,
                fun _ => ?_⟩
              step_ops; rw [wpRoInd_jnz]
              have hnextTo : (cp + 2 + BitVec.setWidth 64 dnlBv).toNat =
                  cp.toNat + 2 + hsReadU16Nat msg cp.toNat := by
                rw [BitVec.toNat_add, hcp2To, hdnlZ, Nat.mod_eq_of_lt (by omega)]
              have hugt2 : BitVec.ult cend (cp + 2 + BitVec.setWidth 64 dnlBv) = true := by
                rw [BitVec.ult, hnextTo]; exact decide_eq_true hgt
              refine ⟨fun _ => by rw [wpRoInd_jump]; exact hjE50 () m2 rfl,
                fun hf => by rw [hugt2] at hf; cases hf⟩
        · rw [ite_eq_right hdnlBad] at hmcC
          have hdnlOk : hsReadU16Nat msg cp.toNat ≠ 0 ∧
              cp.toNat + 2 + hsReadU16Nat msg cp.toNat ≤ cend.toNat :=
            ⟨fun h => hdnlBad (Or.inl h), Nat.le_of_not_gt fun h => hdnlBad (Or.inr h)⟩
          have hnextCpTo : (cp + 2 + BitVec.setWidth 64 dnlBv).toNat =
              cp.toNat + 2 + hsReadU16Nat msg cp.toNat := by
            rw [BitVec.toNat_add, hcp2To, hdnlZ, Nat.mod_eq_of_lt (by omega)]
          have hfcFuel := parseCertAuthDnsAux_ge_fuel fc
            (cend.toNat - (cp.toNat + 2 + hsReadU16Nat msg cp.toNat)) msg
            (cp.toNat + 2 + hsReadU16Nat msg cp.toNat) cend.toNat (by omega) (Nat.le_refl _)
          step_ops
          refine wpRoInd_group1_rev (ts := []) (fun _ _ => False) (fun _ _ _ h => h.elim)
            fun _ _ => ?_
          step_ops; rw [wpRoInd_jnz]
          have hne0 : BitVec.setWidth 64 dnlBv ≠ 0 := fun h => hdnlOk.1 (by rw [← hdnlZ, h]; rfl)
          refine ⟨fun ht => (by
              dsimp only [dnlBv] at hne0; exact absurd (decide_eq_true_eq.mp ht) hne0),
            fun _ => ?_⟩
          step_ops; rw [wpRoInd_jnz]
          have hugt2F : BitVec.ult cend (cp + 2 + BitVec.setWidth 64 dnlBv) = false := by
            rw [BitVec.ult, hnextCpTo]; exact decide_eq_false (by omega)
          refine ⟨fun ht => (by rw [hugt2F] at ht; cases ht), fun _ => ?_⟩
          step_ops; rw [wpRoInd_jump]
          refine ihC (cp + 2 + BitVec.setWidth 64 dnlBv, ()) m2
            (by dsimp only; rw [hnextCpTo]; omega) ⟨rfl, by rw [hnextCpTo]; omega, ?_⟩
          rw [hnextCpTo, ← hfcFuel]; exact hmcC
    · have hcpEq : cp.toNat = cend.toNat := by omega
      have hultCF : BitVec.ult cp cend = false := by
        rw [BitVec.ult]; exact decide_eq_false (by omega)
      rw [hcpEq, Nat.sub_self] at hmcC; unfold parseCertAuthDnsAux at hmcC
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmcC
      refine ⟨fun ht => (by rw [hultCF] at ht; cases ht), fun _ => ?_⟩
      rw [wpRoInd_jump]; exact hjE hmcC

private theorem cr_seen_wt_and_fb {ro : RoState} {hsPtr inPtr pSeen : BitVec 64}
    {hs hs1 : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {msg : List UInt8} {R : Mem 64 → Prop} {seen : List Nat} {m mc m1 : Mem 64}
    (hm : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m)
    (hmc : (SeenU16Arr pSeen seen ⋆ Eq m) mc)
    (hfb : TrFrameBytesReadable ro m R inPtr msg) :
    (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ (region pSeen 32 ⋆ R)) mc ∧
    TrFrameBytesReadable ro m1 (hsFieldFrame hs1 hsPtr 48 248 (region pSeen 32 ⋆ R))
      inPtr msg := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ms, _, hu, hd, hms, rfl⟩ := sep_iff.mp hmc
    obtain ⟨a, b, hum, hdm, ha, hb⟩ := sep_iff.mp hm
    have hcomb : (region pSeen 32 ⋆ (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R)) mc :=
      sep_iff.mpr ⟨ms, m, hu, hd, seenU16Arr_to_region hms,
        sep_iff.mpr ⟨a, b, hum, hdm, ha, hb⟩⟩
    fperm hcomb
  · unfold hsFieldFrame
    exact trFrameBytesReadable_extend_sep (trFrameBytesReadable_extend_sep (m' := m) hfb)

private theorem cr_post_ok_dispatch {ro : RoState} {hsPtr : BitVec 64} {hs1 : SSL_HANDSHAKE}
    {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {msg : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i32]}
    (htr0 : TranscriptStructMem ro (hsPtr + 48#64) bt cid? hs1.transcript.buffer
      (hs1.transcript.At (hsPtr + 48#64)))
    (hmatch : CrPostOk ro hsPtr hs1 bt cid? msg R Q) :
    if bt.err = true then
      ∀ mf, (HsWithTranscriptMem ro hsPtr hs1 bt cid? ⋆ R) mf → Q (-80#32, ()) mf
    else match bt.md? with
    | some h => bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
        ∀ hs' mf, hs' = ((hs1.set_transcript hs'.transcript).set_state 5#32).set_wait 3#32 →
          (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf
    | none => if bt.bufferCap - bt.buffer.length < msg.length then
        ∀ hs' mf, hs' = hs1.set_transcript hs'.transcript →
          (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } cid? ⋆ R) mf →
          Q (-80#32, ()) mf
      else
        ∀ hs' mf, hs' = ((hs1.set_transcript hs'.transcript).set_state 5#32).set_wait 3#32 →
          (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf := by
  dsimp only [CrPostOk] at hmatch
  by_cases herr : bt.err = true
  · rw [ite_eq_left herr] at hmatch ⊢; exact hmatch
  · rw [ite_eq_right herr] at hmatch ⊢
    cases hmd : bt.md? with
    | some h => rw [hmd] at hmatch; exact hmatch
    | none =>
      have hcidNone : cid? = none := by
        unfold TranscriptStructMem at htr0; rw [hmd] at htr0; exact htr0.2.2.1
      subst hcidNone; rw [hmd] at hmatch; exact hmatch

private theorem cr_u8_ne0_zext32 {b : UInt8} (h : b ≠ 0) :
    BitVec.setWidth 32 b.toBitVec ≠ 0#32 := fun heq => h (by
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
  have : b.toNat < 256 := b.toBitVec.isLt
  have h0 : b.toNat = 0 := by omega
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [UInt8.toNat_toBitVec]; exact h0)))

private theorem cr_cp0_cend_toNat {epos : BitVec 64} {calBv : BitVec 16} {msg : List UInt8}
    (hmsgLe : msg.length ≤ 65542) (hep4To : (epos + 4#64).toNat = epos.toNat + 4)
    (he4elLe : epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) ≤ msg.length)
    (hcalOk : 2 + hsReadU16Nat msg (epos.toNat + 4) = hsReadU16Nat msg (epos.toNat + 2))
    (hcalZ : (BitVec.setWidth 64 calBv).toNat = hsReadU16Nat msg (epos.toNat + 4)) :
    (epos + 4 + 2).toNat = epos.toNat + 4 + 2 ∧
    (epos + 4 + 2 + BitVec.setWidth 64 calBv).toNat =
      epos.toNat + 4 + 2 + hsReadU16Nat msg (epos.toNat + 4) := by
  have hcp0 : (epos + 4 + 2).toNat = epos.toNat + 4 + 2 := by
    rw [BitVec.toNat_add, show (4 : BitVec 64) = 4#64 from rfl, hep4To,
      show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hcp0, ?_⟩
  rw [BitVec.toNat_add, hcp0, hcalZ, Nat.mod_eq_of_lt (by omega)]

/-- `hs_parse_cert_request(hs, in, in_len)` validates `CertificateRequest` extensions
(`signature_algorithms` `0x000d` and `certificate_authorities` `0x002f` DN list), sets
`cert_request_seen := 1`, updates transcript, and advances `state := 5, wait := 3`. -/
public theorem hs_parse_cert_request_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro)) :
    ∀ xs m Q X, hsParseCertRequestSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ hs_parse_cert_request_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, ⟨⟩⟩ m Q X
    ⟨hs, bt, cid?, msg, R, hv, hdisj, hml, h4, hm, hfb, hrest⟩
  unfold Func.wpRoInd hs_parse_cert_request_body
  have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
  have hbr : BytesReadable ro m inPtr msg :=
    frameBytesReadable_to_bytesReadable hm (trFrameBytesReadable_to_frame hfb)
  have hblenTo : (inLen - 4#64).toNat = msg.length - 4 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [← hml]; exact h4)), ← hml]; rfl
  dsimp only [parseCertRequestPure] at hrest
  by_cases hlt7 : msg.length < 7
  · rw [ite_eq_left (Or.inl hlt7)] at hrest
    sym => fsteps_nogrp; all_goals tactic =>
      first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; bv_omega)
  · have hge7 : 7 ≤ msg.length := by omega
    have hld4 : loadVal (roLoadMem ro.mem m) i8 (inPtr + 4#64) = some (msg.getD 4 0).toBitVec :=
      load_byte_bytesReadable (off := 4) (by omega) hmsgMax hbr
    by_cases hin4 : msg.getD 4 0 ≠ 0
    · rw [ite_eq_left (Or.inr (Or.inr hin4))] at hrest
      sym =>
        fsteps_nogrp
        all_goals (try (tactic => exfalso; bv_omega))
        ftactic =>
          rw [wpRoInd_load]; dsimp only [Arg.val]
          rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide]
          refine ⟨_, hld4, ?_⟩
          have hne0 := cr_u8_ne0_zext32 hin4
          sym => fsteps_nogrp; all_goals tactic =>
            first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; exact hne0 ‹_›)
    · have hin4Eq : msg.getD 4 0 = 0 := Classical.byContradiction hin4
      let extsBv := hsReadU16At msg 5
      have hextsNat : extsBv.toNat = hsReadU16Nat msg 5 := hsReadU16At_toNat msg 5
      have hextsZ : (BitVec.setWidth 64 extsBv).toNat = hsReadU16Nat msg 5 := by
        rw [bv16_zext64_toNat, hextsNat]
      have hextsLt : hsReadU16Nat msg 5 < 65536 := hextsNat ▸ extsBv.isLt
      have h3eTo : (3#64 + BitVec.setWidth 64 extsBv).toNat = 3 + hsReadU16Nat msg 5 := by
        rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl, hextsZ,
          Nat.mod_eq_of_lt (by omega)]
      sym =>
        fsteps_nogrp
        all_goals (try (tactic => exfalso; bv_omega))
        ftactic =>
          rw [wpRoInd_load]; dsimp only [Arg.val]
          rw [show BitVec.signExtend 64 (4 : BitVec 32) = 4#64 by decide]
          refine ⟨_, hld4, ?_⟩
          rw [hin4Eq]
          sym =>
            fsteps_nogrp
            all_goals (try (tactic => exfalso; bv_omega))
            ftactic =>
              refine wpRoInd_call_u16 hU16 hbr (off := 5) (by omega) hmsgMax (by simp [Arg.val]) ?_
              by_cases hlenNe : 3 + hsReadU16Nat msg 5 ≠ msg.length - 4
              · rw [ite_eq_right (by rintro (h | h | h); exact hlt7 h; omega; exact h hin4Eq),
                  ite_eq_left (by simp [hlenNe])] at hrest
                have hbvNe : 3#64 + BitVec.setWidth 64 extsBv ≠ inLen - 4#64 := fun h =>
                  hlenNe (by have := congrArg BitVec.toNat h; rwa [h3eTo, hblenTo] at this)
                sym => fsteps_nogrp; all_goals tactic =>
                  first | (change Q (-50#32, ()) m; exact hrest) | (exfalso; exact hbvNe ‹_›)
              · rw [ite_eq_right (by rintro (h | h | h); exact hlt7 h; omega; exact h hin4Eq),
                  ite_eq_right (by simp [Classical.not_not.mp hlenNe])] at hrest
                have hlenEq : 3 + hsReadU16Nat msg 5 = msg.length - 4 :=
                  Classical.byContradiction hlenNe
                have hmsgLe : msg.length ≤ 65542 := by omega
                have hbvEq : 3#64 + BitVec.setWidth 64 extsBv = inLen - 4#64 :=
                  BitVec.eq_of_toNat_eq (by rw [h3eTo, hblenTo]; omega)
                step_ops; rw [wpRoInd_jnz]
                refine ⟨fun ht => by
                  exfalso; simp only [show (3 : BitVec 64) = 3#64 from rfl,
                    show (4 : BitVec 64) = 4#64 from rfl] at ht
                  exact (decide_eq_true_eq.mp ht) hbvEq, fun _ => ?_⟩
                refine ⟨⟨by decide, by decide, by decide⟩,
                  fun pSeen bsSeen _ hbsSeenL hSeenRo ma hma done hdone => ?_⟩
                have hpop : ∀ (rc : BitVec 32) (m_end : Mem 64) (seen : List Nat),
                    (SeenU16Arr pSeen seen ⋆ Eq m) m_end → Q (rc, ()) m → done (rc, ()) m_end :=
                  fun rc m_end seen hme hQrc => by
                    obtain ⟨mf, hmf, rfl⟩ :=
                      pop_stack_1 (sep_mono (fun _ h => seenU16Arr_to_region h) hme)
                    exact hdone (rc, ()) m_end
                      ⟨m, hmf, by dsimp only [wpRoInd, Arg.val]; exact hQrc⟩
                have hma_at : (Eq (bsSeen.At pSeen) ⋆ Eq m) ma := by
                  dsimp only [bytes] at hma; fperm hma
                sym =>
                  fstep; fstep; fstep; fstep; fstep; fstep; fstep
                  ftactic =>
                    rename_i pk4 _ hpk4 hm4
                    refine capture_mem (P := SeenU16Arr pSeen [] ⋆ Eq m)
                      (sep_mono (fun _ heq =>
                        ⟨by decide, by simp, pk4, by omega, heq.symm, fun j hj => (by simp at hj)⟩)
                        hm4) fun m0 hm0 => ?_
                    clear hma hma_at; step_ops
                    let hs1 := hs.set_cert_request_seen 1#8
                    let Inv : Tup Val [i64, i64, i8] → Mem 64 → Prop :=
                      fun (epos, nSeen, sigSeen, ()) mc =>
                        epos.toNat ≤ msg.length ∧ (sigSeen = 0#8 ∨ sigSeen = 1#8) ∧
                        ∃ seen : List Nat, nSeen = BitVec.ofNat 64 seen.length ∧
                          (SeenU16Arr pSeen seen ⋆ Eq m) mc ∧
                          match parseCertRequestAux (msg.length - epos.toNat) msg epos.toNat seen
                              (sigSeen != 0#8) with
                          | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                          | .ok () => CrPostOk ro hsPtr hs1 bt cid? msg R Q
                    refine wpRoInd_loop_inv (ts := [i64, i64, i8]) Inv
                      (fun (epos, _, _, ()) _ => msg.length - epos.toNat) ?_ ?_
                    · intro J hJ; dsimp only [wpRoInd, vals, Arg.val]
                      rw [show BitVec.setWidth 8 (0 : BitVec 32) = 0#8 by decide]
                      refine hJ (7#64, 0#64, 0#8, ()) m0
                        ⟨by rw [show (7#64 : BitVec 64).toNat = 7 from rfl]; omega, Or.inl rfl, [],
                          rfl, hm0, ?_⟩
                      rw [show (7#64 : BitVec 64).toNat = 7 from rfl,
                        show ((0#8 : BitVec 8) != 0#8) = false by decide,
                        show msg.length - 7 = hsReadU16Nat msg 5 by omega]; exact hrest
                    · rintro J ⟨epos, nSeen, sigSeen, ⟨⟩⟩ mc
                        ⟨hepLe, hsig01, seen, hnEq, hmc, hmatch⟩ ih
                      simp only [Blocks.get]
                      obtain ⟨hmc_disj, hbr_mc⟩ := cr_seen_disj_br hbsSeenL hSeenRo hdisj hbr hmc
                      by_cases hlt : epos.toNat < msg.length
                      · have hultT : BitVec.ult epos inLen = true := by
                          simp [BitVec.ult, ← hml, hlt]
                        obtain ⟨f', hf'⟩ : ∃ f', msg.length - epos.toNat = f' + 1 :=
                          ⟨msg.length - epos.toNat - 1, by omega⟩
                        rw [hf'] at hmatch; unfold parseCertRequestAux at hmatch
                        rw [ite_eq_right (by omega : ¬ (epos.toNat ≥ msg.length))] at hmatch
                        step_ops; rw [wpRoInd_jnz]
                        refine ⟨fun _ => ?_, fun hf => (by rw [hultT] at hf; cases hf)⟩
                        have hep4To : (epos + 4#64).toNat = epos.toNat + 4 := by
                          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        step_ops; rw [wpRoInd_jnz]
                        by_cases h4gt : epos.toNat + 4 > msg.length
                        · rw [ite_eq_left h4gt] at hmatch
                          have hugtT : BitVec.ult inLen (epos + 4) = true := by
                            simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hep4To, ← hml,
                              h4gt]
                          refine ⟨fun _ => ?_, fun hf => (by rw [hugtT] at hf; cases hf)⟩
                          step_ops; rw [wpRoInd_jump]; exact hpop (-50#32) mc seen hmc hmatch
                        · rw [ite_eq_right h4gt] at hmatch
                          have hugtF : BitVec.ult inLen (epos + 4) = false := by
                            simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, hep4To, ← hml]
                            omega
                          refine ⟨fun ht => (by rw [hugtF] at ht; cases ht), fun _ => ?_⟩
                          step_ops
                          refine wpRoInd_call_u16 hU16 hbr_mc (off := epos.toNat) (by omega) hmsgMax
                            (by simp [Arg.val]) ?_
                          step_ops
                          refine wpRoInd_call_u16 hU16 hbr_mc (off := epos.toNat + 2) (by omega)
                            hmsgMax (by
                              dsimp only [Arg.val]; rw [BitVec.add_assoc]
                              apply congrArg (inPtr + ·)
                              exact BitVec.eq_of_toNat_eq (by
                                rw [BitVec.toNat_add, show (2 : BitVec 64).toNat = 2 from rfl,
                                  Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])) ?_
                          let etBv := hsReadU16At msg epos.toNat
                          let elBv := hsReadU16At msg (epos.toNat + 2)
                          have hetNat : etBv.toNat = hsReadU16Nat msg epos.toNat :=
                            hsReadU16At_toNat msg _
                          have helNat : elBv.toNat = hsReadU16Nat msg (epos.toNat + 2) :=
                            hsReadU16At_toNat msg _
                          have helZ : (BitVec.setWidth 64 elBv).toNat =
                              hsReadU16Nat msg (epos.toNat + 2) := by
                            rw [bv16_zext64_toNat, helNat]
                          have helLt : hsReadU16Nat msg (epos.toNat + 2) < 65536 :=
                            helNat ▸ elBv.isLt
                          have he4elTo : ((epos + 4#64) + BitVec.setWidth 64 elBv).toNat =
                              epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) := by
                            rw [BitVec.toNat_add, hep4To, helZ, Nat.mod_eq_of_lt (by omega)]
                          step_ops; rw [wpRoInd_jnz]
                          by_cases helGt :
                              epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) > msg.length
                          · rw [ite_eq_left helGt] at hmatch
                            have hugt2 : BitVec.ult inLen
                                ((epos + 4) + BitVec.setWidth 64 elBv) = true := by
                              simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, he4elTo,
                                ← hml, helGt]
                            refine ⟨fun _ => ?_, fun hf => (by rw [hugt2] at hf; cases hf)⟩
                            step_ops; rw [wpRoInd_jump]; exact hpop (-50#32) mc seen hmc hmatch
                          · rw [ite_eq_right helGt] at hmatch
                            have hugt2F :
                                BitVec.ult inLen ((epos + 4) + BitVec.setWidth 64 elBv) = false :=
                              by simp [BitVec.ult, show (4 : BitVec 64) = 4#64 from rfl, he4elTo,
                                ← hml]; omega
                            refine ⟨fun ht => (by rw [hugt2F] at ht; cases ht), fun _ => ?_⟩
                            refine wpRoInd_seen_dup_scan hnEq hmc
                              (fun hcont => by
                                rw [hetNat] at hcont; rw [ite_eq_left hcont] at hmatch
                                exact hpop (-47#32) mc seen hmc hmatch) fun hcontF => ?_
                            rw [hetNat] at hcontF
                            simp only [hcontF, Bool.false_eq_true, ↓reduceIte] at hmatch
                            let seen' := if seen.length < 16 then
                              seen ++ [hsReadU16Nat msg epos.toNat] else seen
                            refine wpRoInd_group1_rev (ts := [i64])
                              (fun (nSeen', ()) m2 => nSeen' = BitVec.ofNat 64 seen'.length ∧
                                (SeenU16Arr pSeen seen' ⋆ Eq m) m2) ?_ ?_
                            · rintro _ ⟨nSeen', ⟨⟩⟩ m2 ⟨hn'Eq, hm2⟩
                              simp only [Blocks.get]
                              refine wpRoInd_group1_rev (ts := [i8])
                                (fun (sigSeen', ()) m3 => m2 = m3 ∧
                                  (sigSeen' = 0#8 ∨ sigSeen' = 1#8) ∧
                                  match parseCertRequestAux
                                      (msg.length - (epos.toNat + 4 +
                                        hsReadU16Nat msg (epos.toNat + 2)))
                                      msg (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2))
                                      seen' (sigSeen' != 0#8) with
                                  | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                                  | .ok () => CrPostOk ro hsPtr hs1 bt cid? msg R Q) ?_ ?_
                              · rintro _ ⟨sigSeen', ⟨⟩⟩ m3 ⟨rfl, hsig', hmatchNext⟩
                                simp only [Blocks.get]; step_ops; rw [wpRoInd_jump]
                                have hnextTo : ((epos + 4) + BitVec.setWidth 64 elBv).toNat =
                                    epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2) := by
                                  simpa [show (4 : BitVec 64) = 4#64 from rfl] using he4elTo
                                refine ih ((epos + 4) + BitVec.setWidth 64 elBv, nSeen',
                                    sigSeen', ()) m2 (by dsimp only; rw [hnextTo]; omega)
                                  ⟨by rw [hnextTo]; omega, hsig', seen', hn'Eq, hm2, ?_⟩
                                rw [hnextTo]; exact hmatchNext
                              · intro j3 hj3
                                obtain ⟨_, hbr_m2⟩ := cr_seen_disj_br hbsSeenL hSeenRo hdisj hbr hm2
                                have hnextFuel := fun ss => parseCertRequestAux_ge_fuel f'
                                  (msg.length -
                                    (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)))
                                  msg (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2)) seen' ss
                                  (by omega) (Nat.le_refl _)
                                clear hdone; step_ops; rw [wpRoInd_jnz]
                                by_cases h0d : (hsReadU16Nat msg epos.toNat == 0x000d) = true
                                · rw [ite_eq_left h0d] at hmatch
                                  have het0d : etBv = 0x000d#16 :=
                                    BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h0d)
                                  refine ⟨fun _ => ?_, fun hf => (by
                                    exfalso; dsimp only [etBv] at het0d; rw [het0d] at hf
                                    exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                                  by_cases hel4 : hsReadU16Nat msg (epos.toNat + 2) < 4
                                  · rw [ite_eq_left hel4] at hmatch
                                    clear hm hmc hbr hbr_mc hj3
                                    sym => fsteps_nogrp; all_goals tactic => first
                                      | exact hpop (-50#32) m2 seen' hm2 hmatch
                                      | (exfalso; dsimp only [elBv] at helZ; rw [← helZ] at hel4;
                                         bv_omega)
                                  · rw [ite_eq_right hel4] at hmatch
                                    let slBv := hsReadU16At msg (epos.toNat + 4)
                                    have hslNat : slBv.toNat =
                                        hsReadU16Nat msg (epos.toNat + 4) := hsReadU16At_toNat msg _
                                    have hslZ : (BitVec.setWidth 64 slBv).toNat =
                                        hsReadU16Nat msg (epos.toNat + 4) := by
                                      rw [bv16_zext64_toNat, hslNat]
                                    have hslLt : hsReadU16Nat msg (epos.toNat + 4) < 65536 :=
                                      hslNat ▸ slBv.isLt
                                    clear hm hmc hbr hbr_mc
                                    sym =>
                                      fsteps_nogrp
                                      all_goals (try (tactic =>
                                        exfalso; dsimp only [elBv] at helZ
                                        rw [← helZ] at hel4; bv_omega))
                                      ftactic =>
                                        refine wpRoInd_call_u16 hU16 hbr_m2 (off := epos.toNat + 4)
                                          (by omega) hmsgMax (by
                                            dsimp only [Arg.val]; apply congrArg (inPtr + ·)
                                            exact BitVec.eq_of_toNat_eq (by
                                              rw [show (4 : BitVec 64) = 4#64 from rfl, hep4To,
                                                bv64_ofNat_toNat (by omega)])) ?_
                                        by_cases hslBad :
                                            2 + hsReadU16Nat msg (epos.toNat + 4) ≠
                                              hsReadU16Nat msg (epos.toNat + 2) ∨
                                            hsReadU16Nat msg (epos.toNat + 4) < 2 ∨
                                            hsReadU16Nat msg (epos.toNat + 4) % 2 ≠ 0
                                        · rw [ite_eq_left hslBad] at hmatch; clear hj3
                                          sym => fsteps_nogrp; all_goals tactic => first
                                            | exact hpop (-50#32) m2 seen' hm2 hmatch
                                            | (exfalso; dsimp only [slBv, elBv] at hslZ helZ;
                                               rcases hslBad with hne | hlt2 | hodd
                                               · apply hne; rw [← hslZ, ← helZ]; bv_omega
                                               · rw [← hslZ] at hlt2; bv_omega
                                               · have hne0 : BitVec.setWidth 64
                                                     (hsReadU16At msg (epos.toNat + 4)) &&& 1 ≠ 0 :=
                                                   by rw [ne_eq, bv64_and1_eq_zero, hslZ]
                                                      exact hodd
                                                 apply absurd hne0; assumption)
                                        · rw [ite_eq_right hslBad] at hmatch
                                          have hslOk : 2 + hsReadU16Nat msg (epos.toNat + 4) =
                                              hsReadU16Nat msg (epos.toNat + 2) ∧
                                              2 ≤ hsReadU16Nat msg (epos.toNat + 4) ∧
                                              hsReadU16Nat msg (epos.toNat + 4) % 2 = 0 := by omega
                                          have hand0 : BitVec.setWidth 64
                                              (hsReadU16At msg (epos.toNat + 4)) &&& 1 = 0 :=
                                            bv64_and1_eq_zero.mpr (by
                                              dsimp only [slBv] at hslZ; rw [hslZ]
                                              exact hslOk.2.2)
                                          have hjump1 : j3 (1#8, ()) m2 := hj3 (1#8, ()) m2
                                            ⟨rfl, Or.inr rfl, by
                                              rw [show ((1#8 : BitVec 8) != 0#8) = true by decide,
                                                ← hnextFuel true]; exact hmatch⟩
                                          clear hj3
                                          sym => fsteps_nogrp; all_goals tactic => first
                                            | exact hjump1
                                            | (exfalso; apply absurd hand0; assumption)
                                            | (exfalso; dsimp only [slBv, elBv] at hslZ helZ;
                                               rw [← hslZ, ← helZ] at hslOk; bv_omega)
                                · rw [ite_eq_right h0d] at hmatch
                                  have hetNe0d : etBv ≠ 0x000d#16 := fun h => h0d (by
                                    simp only [beq_iff_eq, ← hetNat, h]; rfl)
                                  refine ⟨fun ht => (by
                                    exfalso; apply hetNe0d; dsimp only [etBv]
                                    have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                                  refine wpRoInd_group1_rev (ts := []) (fun () mE => m2 = mE ∧
                                    match parseCertRequestAux f' msg
                                        (epos.toNat + 4 + hsReadU16Nat msg (epos.toNat + 2))
                                        seen' (sigSeen != 0#8) with
                                    | .error al => Q (-BitVec.ofNat 32 al.toNat, ()) m
                                    | .ok () => CrPostOk ro hsPtr hs1 bt cid? msg R Q) ?_ ?_
                                  · rintro _ ⟨⟩ mE ⟨rfl, hmE⟩
                                    simp only [Blocks.get]; rw [wpRoInd_jump]
                                    exact hj3 (sigSeen, ()) m2
                                      ⟨rfl, hsig01, by rw [← hnextFuel]; exact hmE⟩
                                  · intro jE hjE; clear hj3; step_ops; rw [wpRoInd_jnz]
                                    by_cases h2f : (hsReadU16Nat msg epos.toNat == 0x002f) = true
                                    · rw [ite_eq_left h2f] at hmatch
                                      have het2f : etBv = 0x002f#16 :=
                                        BitVec.eq_of_toNat_eq (by rw [hetNat]; simpa using h2f)
                                      refine ⟨fun _ => ?_, fun hf => (by
                                        exfalso; dsimp only [etBv] at het2f; rw [het2f] at hf
                                        exact absurd rfl (decide_eq_false_iff_not.mp hf))⟩
                                      by_cases hel4 : hsReadU16Nat msg (epos.toNat + 2) < 4
                                      · rw [ite_eq_left hel4] at hmatch
                                        clear hm hmc hbr hbr_mc hjE
                                        sym => fsteps_nogrp; all_goals tactic => first
                                          | exact hpop (-50#32) m2 seen' hm2 hmatch
                                          | (exfalso; dsimp only [elBv] at helZ;
                                             rw [← helZ] at hel4; bv_omega)
                                      · rw [ite_eq_right hel4] at hmatch
                                        let calBv := hsReadU16At msg (epos.toNat + 4)
                                        have hcalNat : calBv.toNat =
                                            hsReadU16Nat msg (epos.toNat + 4) :=
                                          hsReadU16At_toNat msg _
                                        have hcalZ : (BitVec.setWidth 64 calBv).toNat =
                                            hsReadU16Nat msg (epos.toNat + 4) := by
                                          rw [bv16_zext64_toNat, hcalNat]
                                        have hcalLt : hsReadU16Nat msg (epos.toNat + 4) < 65536 :=
                                          hcalNat ▸ calBv.isLt
                                        clear hm hmc hbr hbr_mc
                                        sym =>
                                          fsteps_nogrp
                                          all_goals (try (tactic =>
                                            exfalso; dsimp only [elBv] at helZ
                                            rw [← helZ] at hel4; bv_omega))
                                          ftactic =>
                                            refine wpRoInd_call_u16 hU16 hbr_m2
                                              (off := epos.toNat + 4) (by omega) hmsgMax (by
                                                dsimp only [Arg.val]; apply congrArg (inPtr + ·)
                                                exact BitVec.eq_of_toNat_eq (by
                                                  rw [show (4 : BitVec 64) = 4#64 from rfl, hep4To,
                                                    bv64_ofNat_toNat (by omega)])) ?_
                                            by_cases hcalBad :
                                                (2 + hsReadU16Nat msg (epos.toNat + 4) !=
                                                  hsReadU16Nat msg (epos.toNat + 2) ||
                                                hsReadU16Nat msg (epos.toNat + 4) == 0) = true
                                            · rw [ite_eq_left hcalBad] at hmatch; clear hjE
                                              sym => fsteps_nogrp; all_goals tactic => first
                                                | exact hpop (-50#32) m2 seen' hm2 hmatch
                                                | (exfalso; dsimp only [calBv, elBv] at hcalZ helZ;
                                                   simp only [Bool.or_eq_true, bne_iff_ne,
                                                     beq_iff_eq] at hcalBad
                                                   rcases hcalBad with hne | h0
                                                   · apply hne; rw [← hcalZ, ← helZ]; bv_omega
                                                   · rw [← hcalZ] at h0; bv_omega)
                                            · rw [ite_eq_right hcalBad] at hmatch
                                              have hcalOk : 2 + hsReadU16Nat msg (epos.toNat + 4) =
                                                  hsReadU16Nat msg (epos.toNat + 2) ∧
                                                  hsReadU16Nat msg (epos.toNat + 4) ≠ 0 := by
                                                simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
                                                  not_or, Classical.not_not] at hcalBad
                                                exact hcalBad
                                              obtain ⟨hcp0To, hcendTo⟩ :=
                                                cr_cp0_cend_toNat (calBv := calBv) hmsgLe hep4To
                                                  (by omega) hcalOk.1 hcalZ
                                              sym =>
                                                fsteps_nogrp
                                                all_goals (try (tactic =>
                                                  exfalso
                                                  dsimp only [calBv, elBv] at hcalZ helZ
                                                  rw [← hcalZ, ← helZ] at hcalOk; bv_omega))
                                                ftactic =>
                                                  refine cr_dn_loop_wp hU16 hmsgMax
                                                    (by rw [hcendTo]; omega) hmsgLe
                                                    (by rw [hcp0To, hcendTo]; omega) hbr_m2 id
                                                    ?_ (fun hok => hjE () m2 ⟨rfl, hok⟩)
                                                  rw [hcp0To, hcendTo, show
                                                    (epos.toNat + 4 + 2 +
                                                      hsReadU16Nat msg (epos.toNat + 4)) -
                                                      (epos.toNat + 4 + 2) =
                                                    hsReadU16Nat msg (epos.toNat + 4) by omega]
                                                  cases hdns : parseCertAuthDnsAux
                                                      (hsReadU16Nat msg (epos.toNat + 4)) msg
                                                      (epos.toNat + 4 + 2)
                                                      (epos.toNat + 4 + 2 +
                                                        hsReadU16Nat msg (epos.toNat + 4)) <;>
                                                    simp only [hdns, Bool.not_false, Bool.not_true,
                                                      Bool.false_eq_true, ↓reduceIte] at hmatch ⊢
                                                  · exact hpop (-50#32) m2 seen' hm2 hmatch
                                                  · exact hmatch
                                    · rw [ite_eq_right h2f] at hmatch
                                      have hetNe2f : etBv ≠ 0x002f#16 := fun h => h2f (by
                                        simp only [beq_iff_eq, ← hetNat, h]; rfl)
                                      refine ⟨fun ht => (by
                                        exfalso; apply hetNe2f; dsimp only [etBv]
                                        have := decide_eq_true_eq.mp ht; bv_omega), fun _ => ?_⟩
                                      rw [wpRoInd_jump]; exact hjE () m2 ⟨rfl, hmatch⟩
                            · intro j2 hj2
                              refine wpRoInd_seen_push (etBv := etBv) hnEq hmc fun nSeen' m2 h => ?_
                              exact hj2 (nSeen', ()) m2
                                (by dsimp only [seen']; rw [← hetNat]; exact h)
                      · have hepEq : epos.toNat = msg.length := by omega
                        have hultF : BitVec.ult epos inLen = false := by
                          simp [BitVec.ult, ← hml, hepEq]
                        rw [hepEq, Nat.sub_self] at hmatch; unfold parseCertRequestAux at hmatch
                        step_ops; rw [wpRoInd_jnz]
                        refine ⟨fun ht => (by rw [hultF] at ht; cases ht), fun _ => ?_⟩
                        rcases hsig01 with rfl | rfl
                        · rw [ite_eq_left (Or.inr (by decide))] at hmatch; clear hdone
                          sym => fsteps_nogrp; all_goals tactic => first
                            | exact hpop (-50#32) mc seen hmc hmatch | (exfalso; bv_omega)
                        · rw [ite_eq_right (by rintro (h | h); omega; revert h; decide)] at hmatch
                          have hmc_wt :=
                            (cr_seen_wt_and_fb (hs1 := hs1) (m1 := mc) hm hmc hfb).1
                          obtain ⟨htr0, R_mc, hmc_hs, hrep_mc, _⟩ :=
                            hsWithTranscriptMem_to_hs hmc_wt
                          obtain ⟨m_rem_c, hmc_eq_c, hmc_R_c⟩ := sep_eq_rem_intro hmc_hs
                          clear hmc_wt hmc_hs
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => exfalso; bv_omega))
                            ftactic =>
                              refine capture_mem (P := Eq (hs1.At hsPtr) ⋆ Eq m_rem_c)
                                (by dsimp only [hs1]; fperm) fun m1 hm1_hs1 => ?_
                              have hdisj1 : m1.inter ro.mem = ∅ :=
                                hs_replace_disj_ro hmc_disj hmc_eq_c hm1_hs1
                              have hm1_wt := hrep_mc hs1 m1 rfl (sep_eq_rem_elim hm1_hs1 hmc_R_c)
                              have hfb1 :=
                                (cr_seen_wt_and_fb (hs1 := hs1) (m1 := m1) hm hmc hfb).2
                              exact wpRoInd_tr_upd_set_state_pop hTrUpd hml hdisj1 hm1_wt hfb1
                                (fun r m_out ⟨m', hm', hQ⟩ => hdone r m_out ⟨m', hm', by
                                  dsimp only [wpRoInd, Arg.val]; exact hQ⟩)
                                (cr_post_ok_dispatch htr0 hmatch)

#assert_std3 hs_parse_cert_request_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
