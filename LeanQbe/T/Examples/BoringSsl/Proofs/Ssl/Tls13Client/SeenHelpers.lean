/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Helpers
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
# Shared Extension-Dedup & Transcript-Update WP Lemmas for `EE` & `CertRequest`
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
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

local macro "step_ops" : tactic =>
  `(tactic| (repeat (rw [wpRoInd_let]; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
    lift1, lift2, liftCmp, CmpOp.evalBits, CmpOp.evalBool, i8, i16, i32, i64])))

/-- Shared `for (j = 0; j < n_seen; j++) { if (seen[j] == et) return -47; }` WP step. -/
public theorem wpRoInd_seen_dup_scan {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    {pSeen nSeen : BitVec 64} {etBv : BitVec 16} {seen : List Nat} {m mc : Mem 64}
    {eAfter : Expr Val Cont [i32]}
    (hnEq : nSeen = BitVec.ofNat 64 seen.length)
    (hmc : (SeenU16Arr pSeen seen ⋆ Eq m) mc)
    (hdup : seen.contains etBv.toNat = true → done (-47#32, ()) mc)
    (hnoDup : seen.contains etBv.toNat = false → wpRoInd ro Γ Ψ Q X eAfter mc) :
    wpRoInd ro Γ Ψ Q X
      (.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun p =>
          .let_ (op2 (.cmp .ult i64) (.var p.fst) (.var nSeen)) fun pc =>
          .jnz (.var pc.fst)
            (.let_ (op2 (.mul i64) (.var p.fst) (.imm 2)) fun pm =>
            .let_ (op2 (.add i64) (.var pSeen) (.var pm.fst)) fun pa =>
            .load i16 (.var pa.fst) fun ld =>
            .let_ (op1 (.zext 16 32) (.var ld)) fun pz1 =>
            .let_ (op1 (.zext 16 32) (.var etBv)) fun pz2 =>
            .let_ (op2 (.cmp .eq i32) (.var pz1.fst) (.var pz2.fst)) fun peq =>
            .jnz (.var peq.fst)
              (.let_ (op1 (.neg i32) (.imm 47)) fun pn => .jump done (.var pn.fst, ()))
              (.let_ (op2 (.add i64) (.var p.fst) (.imm 1)) fun pj1 =>
                .jump Js.fst (.var pj1.fst, ())))
            eAfter)
          Blocks.nil)
        (fun Js => .jump Js.fst (.imm 0, ()))) mc := by
  have hseenLe16 : seen.length ≤ 16 := by
    obtain ⟨_, _, _, _, ⟨hle, _⟩, _⟩ := sep_iff.mp hmc; exact hle
  have hnTo : nSeen.toNat = seen.length := by rw [hnEq, bv64_ofNat_toNat (by omega)]
  let InvJ : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) mc' =>
    mc = mc' ∧ ∃ hjLe : j.toNat ≤ seen.length,
    ∀ k (hk : k < j.toNat), seen[k]'(Nat.lt_of_lt_of_le hk hjLe) ≠ etBv.toNat
  refine wpRoInd_loop_inv (ts := [i64]) InvJ (fun (j, ()) _ => seen.length - j.toNat) ?_ ?_
  · intro J hJ; dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) mc ⟨rfl, Nat.zero_le _, fun k hk => (by simp at hk)⟩
  · rintro J ⟨j, ⟨⟩⟩ mc' ⟨rfl, hjLe, hne⟩ ihJ
    simp only [Blocks.get]; step_ops; rw [wpRoInd_jnz]
    by_cases hjLt : j.toNat < seen.length
    · have hjUlt : BitVec.ult j nSeen = true := by simp [BitVec.ult, hnTo, hjLt]
      refine ⟨fun _ => ?_, fun hf => by rw [hjUlt] at hf; cases hf⟩
      step_ops; rw [wpRoInd_load]; dsimp only [Arg.val]
      have hmul2 : j * 2 = BitVec.ofNat 64 (2 * j.toNat) := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)]; omega)
      rw [hmul2]
      refine ⟨_, seenU16Arr_load hjLt hmc, ?_⟩
      have hslotBd : seen[j.toNat]'hjLt < 65536 := by
        obtain ⟨_, _, _, _, ⟨_, hbd, _⟩, _⟩ := sep_iff.mp hmc
        exact hbd _ (List.getElem_mem hjLt)
      step_ops; rw [wpRoInd_jnz]
      by_cases hhit : seen[j.toNat]'hjLt = etBv.toNat
      · have hbvEqJ : BitVec.setWidth 32 (BitVec.ofNat 16 (seen[j.toNat]'hjLt)) =
            BitVec.setWidth 32 etBv := by rw [hhit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine ⟨fun _ => ?_, fun hf => by simp [hbvEqJ] at hf⟩
        step_ops; rw [wpRoInd_jump]
        exact hdup (list_contains_of_getElem hjLt hhit)
      · have hbvNeJ : BitVec.setWidth 32 (BitVec.ofNat 16 (seen[j.toNat]'hjLt)) ≠
            BitVec.setWidth 32 etBv := fun h => hhit (by
          have h1 := congrArg BitVec.toNat h
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
          have : seen[j.toNat]'hjLt < 2 ^ 16 := hslotBd
          have : etBv.toNat < 2 ^ 16 := etBv.isLt; omega)
        refine ⟨fun ht => absurd (decide_eq_true_eq.mp ht) hbvNeJ, fun _ => ?_⟩
        step_ops; rw [wpRoInd_jump]
        have hj1To : (j + 1).toNat = j.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ihJ (j + 1, ()) mc (by dsimp only; omega) ⟨rfl, by omega, fun k hk => ?_⟩
        by_cases hkj : k < j.toNat
        · exact hne k hkj
        · have hkEq : k = j.toNat := by omega
          subst hkEq; exact hhit
    · have hjEq : j.toNat = seen.length := by omega
      have hjUltF : BitVec.ult j nSeen = false := by simp [BitVec.ult, hnTo, hjEq]
      refine ⟨fun ht => (by rw [hjUltF] at ht; cases ht), fun _ => ?_⟩
      exact hnoDup (list_contains_false_of_forall_ne fun k hk => hne k (by omega))

/-- Shared `if (n_seen < 16) { seen[n_seen] = et; n_seen++; }` WP step. -/
public theorem wpRoInd_seen_push {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {j2 : Cont [i64]}
    {pSeen nSeen : BitVec 64} {etBv : BitVec 16} {seen : List Nat} {m mc : Mem 64}
    (hnEq : nSeen = BitVec.ofNat 64 seen.length)
    (hmc : (SeenU16Arr pSeen seen ⋆ Eq m) mc)
    (hj2 : ∀ (nSeen' : BitVec 64) (m2 : Mem 64),
      let seen' := if seen.length < 16 then seen ++ [etBv.toNat] else seen
      nSeen' = BitVec.ofNat 64 seen'.length ∧ (SeenU16Arr pSeen seen' ⋆ Eq m) m2 →
      j2 (nSeen', ()) m2) :
    wpRoInd ro Γ Ψ Q X
      (.let_ (op2 (.cmp .ult i64) (.var nSeen) (.imm 16)) fun pc =>
        .jnz (.var pc.fst)
          (.let_ (op2 (.mul i64) (.var nSeen) (.imm 2)) fun pm =>
          .let_ (op2 (.add i64) (.var pSeen) (.var pm.fst)) fun pa =>
          .store (t := i16) (.var etBv) (.var pa.fst)
            (.let_ (op2 (.add i64) (.var nSeen) (.imm 1)) fun pn1 =>
              .jump j2 (.var pn1.fst, ())))
          (.jump j2 (.var nSeen, ()))) mc := by
  have hseenLe16 : seen.length ≤ 16 := by
    obtain ⟨_, _, _, _, ⟨hle, _⟩, _⟩ := sep_iff.mp hmc; exact hle
  have hnTo : nSeen.toNat = seen.length := by rw [hnEq, bv64_ofNat_toNat (by omega)]
  step_ops; rw [wpRoInd_jnz]
  by_cases hlt16 : seen.length < 16
  · have hult16 : BitVec.ult nSeen 16 = true := by simp [BitVec.ult, hnTo, hlt16]
    refine ⟨fun _ => ?_, fun hf => by rw [hult16] at hf; cases hf⟩
    step_ops; rw [wpRoInd_store]; dsimp only [Arg.val]
    have hmulN : nSeen * 2 = BitVec.ofNat 64 (2 * seen.length) := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, hnTo,
        Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)]; omega)
    rw [hmulN]
    obtain ⟨hst, hm_push⟩ := seenU16Arr_push (et := etBv) hlt16 hmc
    refine ⟨hst, ?_⟩
    step_ops; rw [wpRoInd_jump]
    refine hj2 (nSeen + 1) _ ⟨?_, ?_⟩
    · simp only [ite_eq_left hlt16, List.length_append, List.length_singleton]
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_add, hnTo, show (1 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), bv64_ofNat_toNat (by omega)])
    · simp only [ite_eq_left hlt16]; exact hm_push
  · have hult16F : BitVec.ult nSeen 16 = false := by simp [BitVec.ult, hnTo]; omega
    refine ⟨fun ht => (by rw [hult16F] at ht; cases ht), fun _ => ?_⟩
    rw [wpRoInd_jump]
    refine hj2 nSeen mc ⟨by simp only [ite_eq_right hlt16]; exact hnEq,
      by simp only [ite_eq_right hlt16]; exact hmc⟩

/-- Shared post-loop `bssl_transcript_update` + `state := nextSt; wait := 3` + pop 32 B stack. -/
public theorem wpRoInd_tr_upd_set_state_pop {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {done : Cont [i32]}
    {hsPtr inPtr inLen pSeen : BitVec 64} {nextSt : BitVec 32}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {msg : List UInt8} {R : Mem 64 → Prop} {mc : Mem 64}
    (hTrUpd : Γ.Has "bssl_transcript_update" (bsslTranscriptUpdateSpec ro))
    (hml : msg.length = inLen.toNat) (hdisj : mc.inter ro.mem = ∅)
    (hmc_wt : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ (region pSeen 32 ⋆ R)) mc)
    (hfb : TrFrameBytesReadable ro mc
      (hsFieldFrame hs hsPtr 48 248 (region pSeen 32 ⋆ R)) inPtr msg)
    (hdone : ∀ (res : Tup Val [i32]) (m_out : Mem 64),
      (∃ m', (Eq m' ⋆ region pSeen 32) m_out ∧ Q res m') → done res m_out)
    (hpost : if bt.err = true then
        ∀ mf, (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) mf → Q (-80#32, ()) mf
      else match bt.md? with
      | some h => bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
          ∀ hs' mf, hs' = ((hs.set_transcript hs'.transcript).set_state nextSt).set_wait 3#32 →
            (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf
      | none => if bt.bufferCap - bt.buffer.length < msg.length then
          ∀ hs' mf, hs' = hs.set_transcript hs'.transcript →
            (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } cid? ⋆ R) mf →
            Q (-80#32, ()) mf
        else
          ∀ hs' mf, hs' = ((hs.set_transcript hs'.transcript).set_state nextSt).set_wait 3#32 →
            (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf) :
    wpRoInd ro Γ Ψ
      (fun r m_out => ∃ m', (Eq m' ⋆ region pSeen 32) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region pSeen 32) m_out)
      (.let_ (op2 (.add i64) (.var hsPtr) (.imm 48)) fun p14 =>
        .call (as := [i64, i64, i64]) (bs := [i32]) "bssl_transcript_update"
          (.var p14.fst, .var inPtr, .var inLen, ()) fun p15 =>
        .let_ (op2 (.cmp .ne i32) (.var p15.fst) (.imm 0)) fun p16 =>
        .jnz (.var p16.fst)
          (.store (t := i32) (.imm nextSt) (.var hsPtr)
            (.let_ (op2 (.add i64) (.var hsPtr) (.imm 4)) fun p4 =>
              .store (t := i32) (.imm 3) (.var p4.fst) (.jump done (.imm 1, ()))))
          (.let_ (op1 (.neg i32) (.imm 80)) fun pn => .jump done (.var pn.fst, ()))) mc := by
  step_ops
  refine wpRoInd_call_q hTrUpd _
    (by dsimp only [vals, Arg.val]; rw [show (48 : BitVec 64) = 48#64 from rfl]
        exact tr_update_stk_spec hml hdisj hmc_wt hfb nextSt hpost) ?_
  rintro ⟨rc, ⟨⟩⟩ m1 hQtr
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hQtr
    rcases hQtr with ⟨hs1, hhs1, hm1_wt, hQok⟩
    obtain ⟨_, R5, hm1_hs, hrep5, _⟩ := hsWithTranscriptMem_to_hs hm1_wt
    clear hm1_wt
    sym =>
      fsteps_nogrp
      all_goals (try (tactic => exfalso; exact hrc ‹_›))
      ftactic =>
        let hs2 := (hs1.set_state nextSt).set_wait 3#32
        have hhs2 : hs2 = ((hs.set_transcript hs2.transcript).set_state nextSt).set_wait 3#32 := by
          dsimp only [hs2]; rw [hhs1]; rfl
        have hfin : ∀ m2, (Eq (hs2.At hsPtr) ⋆ R5) m2 →
            ∃ mf, (Eq mf ⋆ region pSeen 32) m2 ∧ Q (1#32, ()) mf := fun m2 hm2 => by
          obtain ⟨mf, hmf, hm_f⟩ := pop_stack_1
            (by fperm (hrep5 hs2 m2 rfl hm2) : (region pSeen 32 ⋆
              (HsWithTranscriptMem ro hsPtr hs2 (bt.update msg).2 cid? ⋆ R)) m2)
          exact ⟨mf, hmf, hQok hs2 mf hhs2 hm_f⟩
        apply hfin; fperm
  · rw [ite_eq_right hrc] at hQtr
    rcases hQtr with ⟨mf, hmf, hQ80⟩
    have hrc0 : rc = 0#32 := Classical.byContradiction hrc
    step_ops; rw [wpRoInd_jnz]
    refine ⟨fun ht => by simp [hrc0] at ht, fun _ => ?_⟩
    step_ops; rw [wpRoInd_jump]
    exact hdone (-80#32, ()) m1 ⟨mf, hmf, hQ80⟩

#assert_std3 wpRoInd_seen_dup_scan
#assert_std3 wpRoInd_seen_push
#assert_std3 wpRoInd_tr_upd_set_state_pop

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
