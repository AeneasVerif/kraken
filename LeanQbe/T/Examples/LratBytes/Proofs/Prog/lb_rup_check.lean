/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rup_check
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.C0Rules
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
import Kraken.SeparationTactics
import Kraken.Separation
import LeanQbe.T.Logic.C0HeadStep
meta import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc

/-!
# WP Soundness Proof for `lb_rup_check` (`LratBytes.Proofs.Prog.lb_rup_check`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open LeanQbe.T.C0HeadStep
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

@[local grind hom]
private theorem hdrWords_length (c : WorkCfg) (pcur cur : BitVec 64) :
    (c.hdrWords pcur cur).length = 10 := rfl

attribute [local grind hom] length_assignBytes

@[local framecalc →]
private theorem fc_word8Array_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) (h : word8Array a xs m) :
    region a (8 * xs.length) m := word8Array_to_region hfit h

@[local framecalc →]
private theorem fc_byte1Array_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : xs.length ≤ 2 ^ 64) (m : Mem 64) (h : byte1Array a xs m) :
    region a xs.length m := byte1Array_to_region hfit h

@[local framecalc →]
private theorem fc_int4Array_to_region (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 4 * xs.length ≤ 2 ^ 64) (m : Mem 64) (h : int4Array a xs m) :
    region a (4 * xs.length) m := int4Array_to_region hfit h

/-- Values array represents `assign`, trail array holds `trail ++ tf` (length `N`),
and `te` points just after `trail`. -/
private def PState (mv : Nat) (vb tb te : BitVec 64) (assign : Assignment)
    (trail tf : List (BitVec 64)) (N : Nat) : Mem 64 → Prop := fun m =>
  te = tb + BitVec.ofNat 64 (4 * trail.length) ∧ TrailCoversAssign mv assign trail ∧
    (∀ t ∈ trail, IsValidLit mv t) ∧ trail.length + tf.length = N ∧
    (byte1Array vb (assignBytes mv assign) ⋆ int4Array tb (trail ++ tf)) m

private theorem pstate_sep {mv : Nat} {vb tb te : BitVec 64} {assign : Assignment}
    {trail tf : List (BitVec 64)} {N : Nat} {F : Mem 64 → Prop} {m : Mem 64} :
    (PState mv vb tb te assign trail tf N ⋆ F) m ↔
      te = tb + BitVec.ofNat 64 (4 * trail.length) ∧ TrailCoversAssign mv assign trail ∧
      (∀ t ∈ trail, IsValidLit mv t) ∧ trail.length + tf.length = N ∧
      ((byte1Array vb (assignBytes mv assign) ⋆ int4Array tb (trail ++ tf)) ⋆ F) m := by
  unfold PState; simp only [sep_pure_l]

private theorem backtrack_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te : BitVec 64} {mv N : Nat} {assign : Assignment} {trail tf : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {kc : Expr Val Cont rs} (htfit : 4 * N < 2 ^ 64)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m)
    (hk : ∀ m',
      (byte1Array vb (assignBytes mv Assignment.empty) ⋆ region tb (4 * N) ⋆ R) m' →
      wp Γ Q X kc m') :
    wp Γ Q X (backtrack vb tb te kc) m := by
  obtain ⟨hte, hcov, hvalid, hlen, hm0⟩ := pstate_sep.mp hm
  unfold backtrack
  refine wp_while_state (fun i => (tb + BitVec.ofNat 64 (4 * i), ()))
    (fun i => trail.length - i)
    (fun i m' => i ≤ trail.length ∧
      (byte1Array vb (clearTrailBytes (assignBytes mv assign) (trail.take i)) ⋆
        (int4Array tb (trail ++ tf) ⋆ R)) m')
    (fun J hJ => by
      wp_unfold; subst hte; rw [sep_assoc] at hm0
      simpa using hJ 0 m ⟨Nat.zero_le _, by simpa using hm0⟩)
    (fun J i m' ⟨hi, hm'⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      refine ⟨fun heq => ?_, fun hne => ?_⟩
      · obtain rfl : i = trail.length := by grind
        rw [List.take_length, clearTrailBytes_assignBytes hcov] at hm'
        have hlen' : 4 * (trail ++ tf).length = 4 * N := by simp [hlen]
        exact hk m' (by rw [← hlen']; framecalc using hm')
      · have hlt : i < trail.length := by grind
        have hv := hvalid trail[i] (List.getElem_mem hlt)
        have hld := load_int4Array (xs := trail ++ tf) (m := m') (i := i) (by simp; omega)
          (by framecalc using hm')
        rw [List.getElem_append_left hlt] at hld
        refine ⟨_, hld, ?_⟩
        rw [sext32 _ hv.1, sar63, negif,
          show (if trail[i].slt 0 = true then -trail[i] else trail[i]) =
            BitVec.ofNat 64 (bvAbs trail[i]).toNat from (ofNat_bvAbs_toNat _).symm]
        have hidx : (bvAbs trail[i]).toNat <
            (clearTrailBytes (assignBytes mv assign) (trail.take i)).length := by
          simp; have := hv.2.2.1; omega
        have ⟨ok, hm1⟩ := store_byte1Array (a := vb) (m := m')
          (R := int4Array tb (trail ++ tf) ⋆ R) 0#8 hidx (by framecalc using hm')
        rw [show (0#8).setWidth 64 = (0 : BitVec 64) from rfl,
          clearTrailBytes_take_succ _ trail hlt] at hm1
        exact ⟨ok, by rw [ptr4]; exact ih (i + 1) _ (by omega) ⟨hlt, hm1⟩⟩)

private theorem assignedLit_pstate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vb tb te lit : BitVec 64} {mv N : Nat} {assign : Assignment}
    {trail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs} (hlit : IsValidLit mv lit)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m)
    (hk : wp Γ Q X (k (bvAbs lit) (evalAssignedLit (assignByte assign (toLiteral lit).1) lit)) m) :
    wp Γ Q X (assignedLit vb lit k) m := by
  have hm' := (pstate_sep.1 hm).2.2.2.2; rw [sep_assoc] at hm'
  unfold assignedLit; wp_unfold; simp only [sar63, negif]
  have hi' : (bvAbs lit).toNat < mv + 1 := by have := hlit.2.2.1; omega
  have hld : loadVal m i8 (vb + bvAbs lit) =
      some ((assignByte assign (toLiteral lit).1).setWidth 8) := by
    have hld' := load_byte1Array (by simpa using hi') hm'
    rw [ofNat_bvAbs_toNat] at hld'
    simpa [getElem_assignBytes mv assign hi', toLiteral] using hld'
  refine ⟨_, hld, ?_⟩; rw [sext8 _ (isInt8_assignByte _ _)]; exact hk

private theorem store_assignLit_pstate {mv N : Nat} {vb tb te wlit : BitVec 64}
    {assign : Assignment} {trail tf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwlit : IsValidLit mv wlit)
    (hm : (PState mv vb tb te assign trail tf N ⋆ R) m) (hcap : 1 ≤ tf.length) :
    storeOk m i8 (vb + bvAbs wlit) ∧
    storeOk (storeMem m i8 (vb + bvAbs wlit) ((bvSignByte wlit).setWidth 8)) i32 te ∧
    ∃ tf', tf'.length + 1 = tf.length ∧
      (PState mv vb tb (te + 4) (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)
        (trail ++ [wlit]) tf' N ⋆ R)
        (storeMem (storeMem m i8 (vb + bvAbs wlit) ((bvSignByte wlit).setWidth 8)) i32 te
          (wlit.setWidth 32)) := by
  obtain ⟨hte, hcov, htv, hlen, hm0⟩ := pstate_sep.1 hm
  rcases tf with _ | ⟨t0, tf'⟩; · simp at hcap
  subst hte
  have hi : (toLiteral wlit).1 < (assignBytes mv assign).length := by
    simp [toLiteral]; have := hwlit.2.2.1; omega
  rw [sep_assoc] at hm0
  have ⟨ok1, hm1⟩ := store_byte1Array64 (bvSignByte wlit) hi hm0
  rw [assignBytes_set_insert mv assign hwlit, sep_comm_l] at hm1
  have ⟨ok2, hm2⟩ := store_int4Array64 (i := trail.length) wlit (by simp) hm1
  rw [show (trail ++ t0 :: tf').set trail.length wlit = (trail ++ [wlit]) ++ tf' by
    simp [List.set_append_right]] at hm2
  rw [show vb + bvAbs wlit = vb + BitVec.ofNat 64 (toLiteral wlit).1 by simp [toLiteral]]
  refine ⟨ok1, ok2, tf', rfl, pstate_sep.2 ⟨by grind, trailCoversAssign_insert wlit hcov,
    by grind, by simp at hlen ⊢; omega, sep_cast hm2 (by ac_rfl)⟩⟩

private theorem assignLitChecked_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {vb tb tlim te wlit idx : BitVec 64} {mv : Nat}
    {assign : Assignment} {trail tf : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {k : BitVec 64 → Expr Val Cont rs}
    (hwlit : IsValidLit mv wlit) (hidx : idx = bvAbs wlit)
    (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1)))
    (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb te assign trail tf (mv + 1) ⋆ R) m)
    (hfail : trail.length = mv + 1 → fail () m)
    (hk : ∀ m' tf', trail.length ≠ mv + 1 →
      (PState mv vb tb (te + 4) (assign.insert (toLiteral wlit).1 (toLiteral wlit).2)
        (trail ++ [wlit]) tf' (mv + 1) ⋆ R) m' → wp Γ Q X (k (te + 4)) m') :
    wp Γ Q X (assignLitChecked fail vb tlim te wlit idx k) m := by
  obtain ⟨hte, _, _, hlen, _⟩ := pstate_sep.mp hm
  unfold assignLitChecked; subst hidx htlim; wp_unfold
  refine ⟨fun _ => by grind, fun hnfull => ?_⟩
  have hne_len : trail.length ≠ mv + 1 := fun heq => hnfull (by rw [hte, heq])
  rw [show (BitVec.sshiftRight wlit 63 ||| 1) = bvSignByte wlit from rfl]
  obtain ⟨ok1, ok2, tf', _, hm'⟩ := store_assignLit_pstate hwlit hm (by omega)
  exact ⟨ok1, ok2, hk _ tf' hne_len hm'⟩

private structure Phase1St where
  i : Nat
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

private theorem rupPhase1_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {taut ph2 : Cont [i64, i64]}
    {vb tb tlim c_ptr cur0 : BitVec 64} {mv : Nat} {clits tf0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hvalid : ∀ x ∈ clits, IsValidLit mv x)
    (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1))) (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb tb Assignment.empty [] tf0 (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m)
    (hfail : ∀ m' te assign trail tf,
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 = .fail →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m' →
      fail () m')
    (htaut : ∀ m' te assign trail tf,
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 = .taut →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m' →
      taut (cur0, te, ()) m')
    (hph2 : ∀ m' te assign trail tf,
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 =
        .ok (assignBytes mv assign) trail.length →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts c_ptr clits ⋆ R)) m' →
      ph2 (cur0, te, ()) m') :
    wp Γ Q X (rupPhase1 fail taut ph2 vb tlim c_ptr tb cur0) m := by
  unfold rupPhase1
  have h32 : ∀ x ∈ clits, IsInt32 x := fun x hx => (hvalid x hx).1
  have hne0 : ∀ x ∈ clits, x ≠ 0 := fun x hx => (hvalid x hx).2.1
  refine wp_while_state (fun st : Phase1St => (c_ptr + BitVec.ofNat 64 (4 * st.i), st.te, ()))
    (fun st => clits.length - st.i)
    (fun st m' => st.i ≤ clits.length ∧
      (PState mv vb tb st.te st.assign st.trail st.tf (mv + 1) ⋆
        (ZeroTermInts c_ptr clits ⋆ R)) m' ∧
      rupPhase1Pure mv clits (List.replicate (mv + 1) 0) 0 =
        rupPhase1Pure mv (clits.drop st.i) (assignBytes mv st.assign) st.trail.length)
    (fun J hJ => by
      wp_unfold; simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ ⟨0, tb, Assignment.empty, [], tf0⟩ m
          ⟨Nat.zero_le _, by simpa using hm, by simp [assignBytes_empty]⟩)
    (fun J ⟨i, te, assign, trail, tf⟩ m' ⟨hi, hm', hpure⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      refine zeroTerm_jnz_step hi h32 hne0 (by ecancel) (fun hlt => ?_) (fun heq => ?_)
      · have hlit := hvalid clits[i] (List.getElem_mem hlt)
        rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *; rw [rupPhase1Pure] at hpure
        dsimp only at hpure; rw [assignBytes_getD assign hlit] at hpure
        refine assignedLit_pstate hlit hm' ?_; wp_unfold
        refine ⟨fun hneg => ?_, fun hnneg => ⟨fun _ => by grind, fun hnpos => ?_⟩⟩
        · simp only [hneg, ↓reduceIte] at hpure
          simpa only [ptr4] using
            ih ⟨i + 1, te, assign, trail, tf⟩ m' (by dsimp; omega) ⟨hlt, hm', hpure⟩
        · rw [show (0 : BitVec 64) - clits[i] = -clits[i] by simp]
          refine assignLitChecked_spec (isValidLit_neg hlit) (bvAbs_neg hlit).symm htlim htfit hm'
            (fun _ => by grind) (fun m'' tf' hne_len hm'' => ?_)
          simp only [hnneg, hnpos, beq_eq_false_iff_ne.mpr hne_len, Bool.false_eq_true, ↓reduceIte]
            at hpure
          rw [show (bvAbs clits[i]).toNat = (toLiteral (-clits[i])).1
              from by simp [toLiteral, bvAbs_neg hlit],
            assignBytes_set_insert mv assign (isValidLit_neg hlit)] at hpure
          wp_unfold; simpa only [ptr4] using
            ih ⟨i + 1, te + 4, _, trail ++ [-clits[i]], tf'⟩ m'' (by dsimp; omega)
              ⟨hlt, hm'', by simpa using hpure⟩
      · subst heq; rw [List.drop_length, rupPhase1Pure] at hpure
        exact hph2 m' te assign trail tf hpure hm')

private structure InnerLoopSt where
  i : Nat
  unit : BitVec 64
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

private theorem rupInner_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {fail : Cont []} {done : Cont [i64, i64]}
    {vb tb tlim als te0 : BitVec 64} {mv : Nat} {alits : List (BitVec 64)}
    {curAssign : Assignment} {curTrail curTf : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hvalid : ∀ x ∈ alits, IsValidLit mv x) (htlim : tlim = tb + BitVec.ofNat 64 (4 * (mv + 1)))
    (htfit : tb.toNat + 4 * (mv + 1) < 2 ^ 64)
    (hm : (PState mv vb tb te0 curAssign curTrail curTf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m)
    (hfail : ∀ m' te assign trail tf,
      rupInnerPure mv alits 0 (assignBytes mv curAssign) curTrail.length = none →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m' →
      fail () m')
    (hdone : ∀ m' unit te assign trail tf,
      rupInnerPure mv alits 0 (assignBytes mv curAssign) curTrail.length =
        some (unit, assignBytes mv assign, trail.length) →
      (PState mv vb tb te assign trail tf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m' →
      done (unit, te, ()) m') :
    wp Γ Q X (rupInner fail done vb tlim als te0) m := by
  unfold rupInner
  have h32 : ∀ x ∈ alits, IsInt32 x := fun x hx => (hvalid x hx).1
  have hne0 : ∀ x ∈ alits, x ≠ 0 := fun x hx => (hvalid x hx).2.1
  refine wp_while_state (fun st : InnerLoopSt =>
      (als + BitVec.ofNat 64 (4 * st.i), st.unit, st.te, ()))
    (fun st => alits.length - st.i)
    (fun st m' => st.i ≤ alits.length ∧
      (PState mv vb tb st.te st.assign st.trail st.tf (mv + 1) ⋆ (ZeroTermInts als alits ⋆ R)) m' ∧
      rupInnerPure mv alits 0 (assignBytes mv curAssign) curTrail.length =
        rupInnerPure mv (alits.drop st.i) st.unit (assignBytes mv st.assign) st.trail.length)
    (fun J hJ => by
      wp_unfold; simpa only [Nat.mul_zero, BitVec.add_zero] using
        hJ ⟨0, 0, te0, curAssign, curTrail, curTf⟩ m ⟨Nat.zero_le _, by simpa using hm, rfl⟩)
    (fun J ⟨i, unit, te, assign, trail, tf⟩ m' ⟨hi, hm', hpure⟩ ih => by
      dsimp only [Blocks.get_here] at *; wp_unfold
      refine zeroTerm_jnz_step hi h32 hne0 (by ecancel) (fun hlt => ?_) (fun heq => ?_)
      · have hlit := hvalid alits[i] (List.getElem_mem hlt)
        rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *; rw [rupInnerPure] at hpure
        dsimp only at hpure; rw [assignBytes_getD assign hlit] at hpure
        refine assignedLit_pstate hlit hm' ?_; wp_unfold
        let val := evalAssignedLit (assignByte assign (toLiteral alits[i]).1) alits[i]
        refine ⟨fun hneg => ?_, fun hnneg => ?_⟩
        · rw [show (0 : BitVec 64) - alits[i] = -alits[i] by simp]
          refine ⟨fun _ => by grind, fun hne => ?_⟩
          simp only [hneg, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte] at hpure
          simpa only [ptr4] using
            ih ⟨i + 1, unit, te, assign, trail, tf⟩ m' (by dsimp; omega) ⟨hlt, hm', hpure⟩
        · simp only [hnneg, Bool.false_eq_true, ↓reduceIte] at hpure
          let stepUnit : Option (BitVec 64 × List (BitVec 64) × Nat) :=
            if val == 0 then
              if trail.length == mv + 1 then none
              else rupInnerPure mv (alits.drop (i + 1)) alits[i]
                ((assignBytes mv assign).set (bvAbs alits[i]).toNat (bvSignByte alits[i]))
                (trail.length + 1)
            else rupInnerPure mv (alits.drop (i + 1)) alits[i] (assignBytes mv assign) trail.length
          refine wp_join0 (fun m'' => m'' = m' ∧
            rupInnerPure mv alits 0 (assignBytes mv curAssign) curTrail.length = stepUnit)
            (fun _ m'' ⟨hm'', hpure_su⟩ => by
              subst m''; wp_unfold; dsimp only [stepUnit, val] at hpure_su
              refine ⟨fun hvz => ?_, fun hnvz => ?_⟩
              · simp only [hvz, beq_self_eq_true, ↓reduceIte] at hpure_su
                refine assignLitChecked_spec hlit rfl htlim htfit hm'
                  (fun _ => by grind) (fun m'' tf' hne_len hm'' => ?_)
                simp only [beq_eq_false_iff_ne.mpr hne_len, Bool.false_eq_true, ↓reduceIte]
                  at hpure_su
                have hidx_pos : (bvAbs alits[i]).toNat = (toLiteral alits[i]).1 := rfl
                rw [hidx_pos, assignBytes_set_insert mv assign hlit] at hpure_su
                wp_unfold; simpa only [ptr4] using
                  ih ⟨i + 1, alits[i], te + 4, _, trail ++ [alits[i]], tf'⟩ m'' (by dsimp; omega)
                    ⟨hlt, hm'', by simpa using hpure_su⟩
              · have hvz_f : (val == 0) = false := beq_eq_false_iff_ne.mpr hnvz
                dsimp only [val] at hvz_f
                simp only [hvz_f, Bool.false_eq_true, ↓reduceIte] at hpure_su
                simpa only [ptr4] using
                  ih ⟨i + 1, alits[i], te, assign, trail, tf⟩ m' (by dsimp; omega)
                    ⟨hlt, hm', hpure_su⟩) ?_
          intro Jsu hJsu; wp_unfold
          refine ⟨fun htu => by have : (unit != 0) = true := bne_iff_ne.mpr htu; grind,
            fun hntu => by have : (unit != 0) = false := bne_eq_false_iff_eq.mpr hntu; grind⟩
      · subst heq; rw [List.drop_length, rupInnerPure] at hpure
        exact hdone m' unit te assign trail tf hpure hm')

private def wsRupRest (c : WorkCfg) (pcur cur0 : BitVec 64) (ptrs : List (BitVec 64))
    (poolRem : Nat) : Mem 64 → Prop :=
  word8Array c.hdr (c.hdrWords pcur cur0) ⋆
  region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
  region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ region pcur (4 * poolRem)

private theorem pstate_rupRest_to_region {c : WorkCfg} {poolUsed poolRem : Nat}
    {cur0 te : BitVec 64} {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed F : Mem 64 → Prop} {assign : Assignment} {trail tf : List (BitVec 64)} {m : Mem 64}
    (hsum : poolUsed + poolRem = c.poolInts) (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hm : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) cur0 ptrs poolRem ⋆ F))) m) :
    (region c.hdr c.activeBytes ⋆ F) m := by
  obtain ⟨_, _, _, hlen, hm0⟩ := pstate_sep.mp hm; obtain ⟨hplen, _, _⟩ := htbl
  have := c.fit_active; have hmv := c.hmv; unfold dimacsBound at hmv
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  unfold WorkCfg.activeBytes WorkCfg.vBytes WorkCfg.tBytes at *
  have hm_pu := sep_mono_mid hpu (by rw [sep_assoc]; exact hm0); unfold wsRupRest at hm_pu
  refine sep_mono (fun m' => @workCfg_regions_to_activeBytes c _ _ hsum m') ?_
  clear hm hm0; framecalc [-FC.region_open]

private structure RupState where
  idx : Nat
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

private structure RupOuterSt extends RupState where
  fuel : Nat

private structure IdoneSt where
  unit : BitVec 64
  te : BitVec 64
  assign : Assignment
  trail : List (BitVec 64)
  tf : List (BitVec 64)

/-- Canonical WP proof for `lb_rup_check` against `lbRupCheckSpec`. -/
public theorem lb_rup_check_wp (Γ : Env) :
    ∀ args m Q X, lbRupCheckSpec args m Q X → Func.wp Γ lbRupCheck args m Q X := by
  rintro _ m Q X ⟨c, id, c_ptr, prf_ptr, prfBytes, idx0, poolUsed, poolRem, clits, ptrs,
    table, PoolUsed, R, rfl, hid_cap, hprf_fit, hidx0, hvalid_c, ⟨R_c, hpu_c⟩, hm, hQ⟩
  unfold lbRupCheck Func.wp
  obtain ⟨hsum, htbl, hpu, hm_u⟩ := workState_sep.mp (sep_ac hm :
    (WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx0) ptrs table PoolUsed ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ R)) m)
  clear hm
  let pcur : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  let cur0 : BitVec 64 := prf_ptr + BitVec.ofNat 64 idx0
  have htfit : c.tb.toNat + 4 * (c.mv + 1) < 2 ^ 64 := by
    have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
    have htb : c.tRaw ≤ c.tBytes := by unfold WorkCfg.tBytes; omega
    unfold WorkCfg.activeBytes WorkCfg.tRaw at *; omega
  have htraw : c.tRaw = 4 * (c.mv + 1) := rfl
  c0_hsteps_nogrp
  simp only [WorkCfg.hdrWords, List.getElem_cons_succ, List.getElem_cons_zero,
    BitVec.reduceToNat, Nat.reduceDiv]
  refine wp_join0 (fun m' => rupCheckPure c.mv id clits table (prfBytes.drop idx0) = none ∧
    (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hnone, hreg⟩ => by c0_hstraight; grind) ?_
  intro Jfail hJfail
  let RupTail : Mem 64 → Prop :=
    wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)
  have goFail : ∀ (te : BitVec 64) (assign : Assignment) (trail tf : List (BitVec 64))
      (m' : Mem 64), rupCheckPure c.mv id clits table (prfBytes.drop idx0) = none →
      (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m' →
      Jfail () m' := fun te assign trail tf m' hnone hm' =>
    hJfail m' ⟨hnone, sep_ac (pstate_rupRest_to_region hsum htbl hpu hm')⟩
  have rupStep : ∀ {idx : Nat} {te : BitVec 64} {assign : Assignment}
      {trail tf : List (BitVec 64)} {m' : Mem 64}
      {kZero : BitVec 64 → Expr Val Cont [i64]}
      {kHint : BitVec 64 → BitVec 64 → Expr Val Cont [i64]},
      idx ≤ prfBytes.length →
      (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m' →
      (readLeb128Pure (prfBytes.drop idx) = none →
        rupCheckPure c.mv id clits table (prfBytes.drop idx0) = none) →
      (∀ bs', readLeb128Pure (prfBytes.drop idx) = some (0, bs') →
        bs' = prfBytes.drop (prfBytes.length - bs'.length) →
        prfBytes.length - bs'.length ≤ prfBytes.length →
        wp Γ Q X (kZero (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m') →
      (∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
        (((u_pred + 1) % 2 != 0) = true ∨ ¬ ((u_pred + 1) / 2 < id) ∨
          table[(u_pred + 1) / 2]? = some none) →
        rupCheckPure c.mv id clits table (prfBytes.drop idx0) = none) →
      (∀ u_pred bs' alits R_a,
        readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
        bs'.length < (prfBytes.drop idx).length →
        bs' = prfBytes.drop (prfBytes.length - bs'.length) →
        prfBytes.length - bs'.length ≤ prfBytes.length →
        (u_pred + 1) % 2 = 0 → (u_pred + 1) / 2 < id →
        table[(u_pred + 1) / 2]? = some (some alits) → (∀ x ∈ alits, IsValidLit c.mv x) →
        ∀ als, PoolUsed = (ZeroTermInts als alits ⋆ R_a) →
        wp Γ Q X (kHint als (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m') →
      wp Γ Q X
        (readLeb128 Jfail (prf_ptr + BitVec.ofNat 64 idx)
          (prf_ptr + BitVec.ofNat 64 prfBytes.length)
          fun u p2 => tqbe {
            %uz:b = ceql ⟨.var u⟩, 0
            jnz %uz, { ⟨kZero p2⟩ }, {
              %odd:l = and ⟨.var u⟩, 1
              %is_odd:b = cnel %odd, 0
              jnz %is_odd, { ⟨.jump Jfail ()⟩ }, {
                %aid:l = shr ⟨.var u⟩, 1
                %lt_id:b = cultl %aid, ⟨.var (BitVec.ofNat 64 id)⟩
                jnz %lt_id, {
                  %off:l = shl %aid, 3
                  %slot:l = add ⟨.var c.cb⟩, %off
                  %als:l = load %slot
                  %act:b = cnel %als, 0
                  jnz %act, { ⟨kHint als p2⟩ }, { ⟨.jump Jfail ()⟩ }
                }, { ⟨.jump Jfail ()⟩ } } } }) m' := by
    intro idx te assign trail tf m' kZero kHint hidx hm' hnone_leb hzero hbad hhint
    have hfa := c.fit_active; unfold WorkCfg.activeBytes at hfa
    refine readLeb128_spec hprf_fit hidx rfl rfl (by dsimp only [RupTail] at hm'; ecancel)
      (fun hnone => goFail _ _ _ _ _ (hnone_leb hnone) hm')
      (fun u bs' hleb hu hlt hbs' _ => ?_)
    have hidx'_le : prfBytes.length - bs'.length ≤ prfBytes.length := by omega
    wp_unfold
    refine bv_eq_zero_branch (by omega : u < 2 ^ 64)
      (fun hu0 => by subst hu0; exact hzero bs' hleb hbs' hidx'_le) (fun hu_ne0 => ?_)
    obtain ⟨u_pred, hu_succ⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩; subst hu_succ
    refine bv_odd_branch (u := u_pred + 1) (by omega : u_pred + 1 < 2 ^ 64)
      (fun hodd => goFail _ _ _ _ _ (hbad u_pred bs' hleb (Or.inl hodd)) hm') (fun _ => ?_)
    rw [bv_shr_one (by omega : u_pred + 1 < 2 ^ 64)]
    refine ult_branch (by omega : (u_pred + 1) / 2 < 2 ^ 64) (by omega : id < 2 ^ 64)
      (fun haid_lt => ?_)
      (fun hge => goFail _ _ _ _ _ (hbad u_pred bs' hleb (Or.inr (Or.inl hge))) hm')
    have haid_cap : (u_pred + 1) / 2 < c.cap := by omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (u_pred + 1) / 2 < 2 ^ 64)]
    obtain ⟨hplen, htlen, hrel⟩ := htbl
    have hspec_a := hrel ((u_pred + 1) / 2) haid_cap
    have hget : table[(u_pred + 1) / 2]? = some (table[(u_pred + 1) / 2]'(htlen ▸ haid_cap)) :=
      List.getElem?_eq_getElem (htlen ▸ haid_cap)
    refine ⟨_, load_word8Array (hplen ▸ haid_cap) (by
      dsimp only [RupTail] at hm'; unfold wsRupRest at hm'; ecancel), ?_⟩
    cases ht_a : table[(u_pred + 1) / 2]'(htlen ▸ haid_cap) with
    | none =>
      rw [ht_a] at hspec_a hget
      exact ⟨fun h => absurd hspec_a h,
        fun _ => goFail _ _ _ _ _ (hbad u_pred bs' hleb (Or.inr (Or.inr hget))) hm'⟩
    | some alits =>
      rw [ht_a] at hspec_a hget; obtain ⟨hne, hvalid_a, R_a, hpu_a⟩ := hspec_a
      exact ⟨fun _ => hhint u_pred bs' alits R_a hleb hlt hbs' hidx'_le (by grind) haid_lt
        hget hvalid_a _ hpu_a, fun h => absurd h hne⟩
  refine wp_join_state (fun st : RupState => (prf_ptr + BitVec.ofNat 64 st.idx, st.te, ()))
    (fun st m' => st.idx ≤ prfBytes.length ∧
      rupCheckPure c.mv id clits table (prfBytes.drop idx0) =
        consumeHintsPure id table (prfBytes.drop st.idx) ∧
      (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m')
    (fun _ ⟨idx_c, cte, assign_c, trail_c, tf_c⟩ m_c ⟨hidx_c, hpure_c, hm_c⟩ => by
      dsimp only at *
      refine wp_while_state1 (fun st : Nat × Nat => prf_ptr + BitVec.ofNat 64 st.2)
        (fun st => st.1)
        (fun st m' => (prfBytes.drop st.2).length < st.1 ∧ st.2 ≤ prfBytes.length ∧
          rupCheckPure c.mv id clits table (prfBytes.drop idx0) =
            consumeHintsAux st.1 id table (prfBytes.drop st.2) ∧
          (PState c.mv c.vb c.tb cte assign_c trail_c tf_c (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m')
        (fun Jcloop hJcloop => by
          wp_unfold; exact hJcloop ((prfBytes.drop idx_c).length + 1, idx_c) m_c
            ⟨by dsimp; omega, hidx_c, hpure_c, hm_c⟩)
        (fun Jcloop ⟨fuel, idx⟩ m' ⟨hfuel_gt, hidx, hpure, hm'⟩ ih => by
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by dsimp at hfuel_gt; omega⟩
          dsimp only [Blocks.get_here] at *
          refine rupStep hidx hm'
            (fun hnone => by rw [consumeHintsAux.eq_2, hnone] at hpure; exact hpure)
            (fun bs' hleb hbs' hidx'_le => by
              rw [consumeHintsAux.eq_2, hleb] at hpure
              have hmv_lt := c.hmv; unfold dimacsBound at hmv_lt
              refine backtrack_spec (by omega) hm' (fun m_bt hm_bt => ?_)
              have hm_bt_ws : ((word8Array c.hdr (c.hdrWords pcur cur0) ⋆
                  byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
                  region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
                  region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆
                  word8Array c.cb ptrs ⋆ PoolUsed ⋆ region pcur (4 * poolRem)) ⋆
                  (Eq (prfBytes.At prf_ptr) ⋆ R)) m_bt := by
                dsimp only [RupTail] at hm_bt; unfold wsRupRest at hm_bt
                framecalc [-FC.region_open]
              c0_hsteps
              let p2 : BitVec 64 := prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length)
              have hhdr_eq : (c.hdrWords pcur cur0).set 9 p2 = c.hdrWords pcur p2 := rfl
              simp only [BitVec.reduceToNat, Nat.reduceDiv, sep_emp] at hm; rw [hhdr_eq] at hm
              dsimp only [pcur, p2] at hm
              exact hQ 1 m (by rw [hpure]; exact ⟨rfl, hbs', hidx'_le,
                sep_ac ((workState_sep (F := Eq (prfBytes.At prf_ptr) ⋆ R)).mpr
                  ⟨hsum, htbl, hpu, sep_ac hm⟩)⟩))
            (fun u_pred bs' hleb hbad => by
              rw [consumeHintsAux.eq_2, hleb] at hpure
              rcases hbad with hodd | hge | hnone
              · simp only [hodd, ↓reduceIte] at hpure; exact hpure
              all_goals grind)
            (fun u_pred bs' alits _ hleb hlt hbs' hidx'_le heven haid hsome _ _ _ => by
              rw [consumeHintsAux.eq_2, hleb] at hpure
              have heven_b : ((u_pred + 1) % 2 != 0) = false := by simp [heven]
              simp only [heven_b, Bool.false_eq_true, ↓reduceIte, haid, hsome] at hpure
              exact ih ⟨fuel', prfBytes.length - bs'.length⟩ _ (by dsimp; omega)
                ⟨by dsimp; rw [← hbs']; omega, hidx'_le, by rwa [← hbs'], hm'⟩))) ?_
  intro Jconsume hJconsume
  refine wp_join_state (fun st : RupState => (cur0, st.te, ()))
    (fun st m' => st.idx = idx0 ∧
      rupCheckPure c.mv id clits table (prfBytes.drop idx0) =
        rupPhase2Aux ((prfBytes.drop idx0).length + 1) c.mv id table
          (assignBytes c.mv st.assign) st.trail.length (prfBytes.drop idx0) ∧
      (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆ (PoolUsed ⋆ RupTail)) m')
    (fun _ ⟨_, hte, assign0, trail0, tf0_p2⟩ m_p2 ⟨_, hpure_p2, hm_p2⟩ => by
      dsimp only at *
      refine wp_while_state (fun st : RupOuterSt =>
          (prf_ptr + BitVec.ofNat 64 st.idx, st.te, ()))
        (fun st => st.fuel)
        (fun st m' => (prfBytes.drop st.idx).length < st.fuel ∧ st.idx ≤ prfBytes.length ∧
          rupCheckPure c.mv id clits table (prfBytes.drop idx0) =
            rupPhase2Aux st.fuel c.mv id table (assignBytes c.mv st.assign) st.trail.length
              (prfBytes.drop st.idx) ∧
          (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
            (PoolUsed ⋆ RupTail)) m')
        (fun Jouter hJouter => by
          wp_unfold
          exact hJouter ⟨⟨idx0, hte, assign0, trail0, tf0_p2⟩, (prfBytes.drop idx0).length + 1⟩
            m_p2 ⟨by dsimp; omega, hidx0, hpure_p2, by simpa [cur0] using hm_p2⟩)
        (fun Jouter ⟨⟨idx, te, assign, trail, tf⟩, fuel⟩ m' ⟨hfuel_gt, hidx, hpure, hm'⟩ ih => by
          obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by dsimp at hfuel_gt; omega⟩
          dsimp only [Blocks.get_here] at *
          refine rupStep hidx hm'
            (fun hnone => by rw [rupPhase2Aux.eq_2, hnone] at hpure; exact hpure)
            (fun bs' hleb _ _ => by
              rw [rupPhase2Aux.eq_2, hleb] at hpure; exact goFail te assign trail tf m' hpure hm')
            (fun u_pred bs' hleb hbad => by
              rw [rupPhase2Aux.eq_2, hleb] at hpure; dsimp only at hpure
              rcases hbad with hodd | hge | hnone
              · simp only [hodd, ↓reduceIte] at hpure; exact hpure
              all_goals grind)
            (fun u_pred bs' alits R_a hleb hlt hbs' hidx'_le heven haid hsome hvalid_a _ hpu_a => by
              rw [rupPhase2Aux.eq_2, hleb] at hpure; dsimp only at hpure
              have heven_b : ((u_pred + 1) % 2 != 0) = false := by simp [heven]
              simp only [heven_b, Bool.false_eq_true, ↓reduceIte, haid, hsome] at hpure
              let idx' := prfBytes.length - bs'.length
              refine wp_join_state (fun st : IdoneSt => (st.unit, st.te, ()))
                (fun st m'' => rupInnerPure c.mv alits 0 (assignBytes c.mv assign) trail.length =
                    some (st.unit, assignBytes c.mv st.assign, st.trail.length) ∧
                  (PState c.mv c.vb c.tb st.te st.assign st.trail st.tf (c.mv + 1) ⋆
                    (PoolUsed ⋆ RupTail)) m'')
                (fun _ ⟨unit, t2, assign2, trail2, tf2⟩ m'' ⟨hinner_ok, hm''⟩ => by
                  dsimp only [Blocks.get_here] at *; wp_unfold; simp only [hinner_ok] at hpure
                  refine ⟨fun htu => ?_, fun hntu => ?_⟩
                  · simp only [bne_iff_ne.mpr htu, ↓reduceIte] at hpure
                    exact ih ⟨⟨idx', t2, assign2, trail2, tf2⟩, fuel'⟩ _ (by dsimp; omega)
                      ⟨by dsimp; rw [← hbs']; omega, hidx'_le, by rwa [← hbs'], hm''⟩
                  · simp only [bne_eq_false_iff_eq.mpr hntu, Bool.false_eq_true, ↓reduceIte]
                      at hpure
                    exact hJconsume ⟨idx', t2, assign2, trail2, tf2⟩ m''
                      ⟨hidx'_le, by rwa [← hbs'], hm''⟩)
                (fun Jidone hJidone => by
                  rw [hpu_a, sep_assoc] at hm'
                  refine rupInner_spec hvalid_a rfl htfit hm'
                    (fun m'' t2 assign2 trail2 tf2 hinner_none hm''_in => by
                      simp only [hinner_none] at hpure
                      rw [← sep_assoc (q := R_a), ← hpu_a] at hm''_in
                      exact goFail t2 assign2 trail2 tf2 m'' hpure hm''_in)
                    (fun m'' unit t2 assign2 trail2 tf2 hinner_ok hm''_in => by
                      rw [← sep_assoc (q := R_a), ← hpu_a] at hm''_in
                      exact hJidone ⟨unit, t2, assign2, trail2, tf2⟩ m''
                        ⟨hinner_ok, hm''_in⟩))))) ?_
  intro Jph2 hJph2
  have hmv_lt := c.hmv; unfold dimacsBound at hmv_lt
  have hm_tb : (region c.tb (4 * (c.mv + 1)) ⋆
      (byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆ (PoolUsed ⋆ RupTail))) m := by
    dsimp only [RupTail]; unfold wsRupRest; framecalc [-FC.region_open]
  obtain ⟨tf0, hm_tf0⟩ := sep_ex_l.mp
    (sep_mono (fun _ => region_to_int4Array (c.mv + 1) (by omega)) hm_tb)
  obtain ⟨htf0_len, hm_tf0⟩ := sep_pure_l.mp hm_tf0; rw [hpu_c] at hm_tf0
  refine rupPhase1_spec hvalid_c rfl htfit
    ((pstate_sep (F := ZeroTermInts c_ptr clits ⋆ (R_c ⋆ RupTail))).mpr
      ⟨by simp, trailCoversAssign_empty c.mv, by simp, by simpa using htf0_len,
        by simpa only [List.nil_append] using sep_ac hm_tf0⟩)
    (fun m' te assign trail tf h hm' => by
      rw [← sep_assoc (q := R_c), ← hpu_c] at hm'
      exact goFail te assign trail tf m' (by rw [rupCheckPure, h]) hm')
    (fun m' te assign trail tf h hm' => by
      rw [← sep_assoc (q := R_c), ← hpu_c] at hm'
      exact hJconsume ⟨idx0, te, assign, trail, tf⟩ m' ⟨hidx0, by rw [rupCheckPure, h], hm'⟩)
    (fun m' te assign trail tf h hm' => by
      rw [← sep_assoc (q := R_c), ← hpu_c] at hm'
      exact hJph2 ⟨idx0, te, assign, trail, tf⟩ m' ⟨rfl, by rw [rupCheckPure, h], hm'⟩)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
