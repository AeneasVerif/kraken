/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence.Base
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_eval_gate
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_find
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.CoreHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.EvalGateHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
public import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb

/-!
# Congruence Worklist-Merge Phase Helpers (`Proofs.Congruence.WorklistInit`)

FrameCalc V2 WP phase expressions and proofs factored out of
`kissat_congruence_worklist_merge.lean`:
1. `wl_mrg_rehashLoopExpr` / `wl_mrg_rehashLoop_wp`: post-flip gate-sequence rehash loop.
2. `wl_mrg_postFlipRehashExpr` / `wl_mrg_postFlipRehash_wp`: post-flip grow-50 / rehash-75 phase.
3. `wl_mrg_reappendExpr` / `wl_mrg_reappend_wp`: post-`eval_gate` re-watch operand scan & append.
4. `wl_mrg_bktLoopExpr` / `wl_mrg_bktLoop_wp`: occurrence-bucket linked-list traversal loop.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Src.Congruence

/-! ## 0. Small Pure Arithmetic & Frame Helpers -/

/-- `LitEquiv` is preserved under XOR with `1#32` (polarity flip). -/
public theorem wl_mrg_litEquiv_xor1 {f : CNF Nat} {a b : BitVec 32}
    (h : LitEquiv f a.toNat b.toNat) :
    LitEquiv f (a ^^^ 1#32).toNat (b ^^^ 1#32).toNat := by
  have ha : (a ^^^ 1#32).toNat = litNeg a.toNat := by
    change (a ^^^ 1#32).toNat = a.toNat ^^^ 1
    simp [BitVec.toNat_xor]
  have hb : (b ^^^ 1#32).toNat = litNeg b.toNat := by
    change (b ^^^ 1#32).toNat = b.toNat ^^^ 1
    simp [BitVec.toNat_xor]
  rw [ha, hb]
  exact LitEquiv.neg h

/-- Polarity flip `(x ^^^ 1#32)` preserves `< 2 * ub`. -/
public theorem wl_mrg_bv32_xor1_lt {x : BitVec 32} {ub : Nat}
    (hx : x.toNat < 2 * ub) : (x ^^^ 1#32).toNat < 2 * ub := by
  have hsh : (x ^^^ 1#32) >>> 1 = x >>> 1 := by
    ext i hi
    simp [BitVec.getElem_ushiftRight]
  have h1 := congrArg BitVec.toNat hsh
  simp only [BitVec.toNat_ushiftRight] at h1
  change (x ^^^ 1#32).toNat / 2 ^ 1 = x.toNat / 2 ^ 1 at h1
  omega

/-- Stripping polarity bit `&&& ~~~1#32` stays `< 2 * ub`. -/
public theorem wl_mrg_bv32_and_not1_lt {x : BitVec 32} {ub : Nat}
    (hx : x.toNat < 2 * ub) : (x &&& ~~~1#32).toNat < 2 * ub := by
  have hle : (x &&& ~~~1#32).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  omega

/-- Rehash-table index-7 write (`ht_sz <<< 1`) preserves `CongOccListsOk`. -/
public theorem wl_mrg_grow_occ_pres
    {h : FullHdr} {g_len occ_end ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz : Nat}
    {scr : List (BitVec 32)} {ht_sz2 : BitVec 64}
    (hlay : CongCtrlLayout h scr g_len ctrl_off occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hocc : CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off scr) :
    CongOccListsOk g_len occ_end ctrl_off occ_bkt bkt_off tail_off
      (scr.set (ctrl_off + 7) (BitVec.setWidth 32 ht_sz2)) := by
  have hdisj := hlay
  unfold CongCtrlLayout at hdisj
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq_lo, hqi, hiq, htb, _⟩ := hdisj
  have ho_le : occ_end ≤ ctrl_off := hocc.2.1
  refine congOccListsOk_frame hocc ?_ ?_ ?_
  · intro idx hi
    exact List.getElem?_set_ne (by omega)
  · intro b hb
    exact List.getElem?_set_ne (by omega)
  · intro b hb
    exact List.getElem?_set_ne (by omega)

/-- Updating `res_sz` and `scratch_buf` (preserving length) preserves `CongCoreState`. -/
public theorem wl_mrg_coreState_set_scr_res {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {scr' : List (BitVec 32)} {rs' : BitVec 64}
    (hc : CongCoreState F0 F_cur congEvalGateArrs h0 h vs0 vs)
    (hlen : scr'.length = h.scratch_cap.toNat) :
    CongCoreState F0 F_cur congEvalGateArrs h0 (h.set_res_sz rs') vs0
      (vs.set .scratch_buf scr') := by
  let h' := h.set_res_sz rs'
  let vs' := vs.set .scratch_buf scr'
  have hhdr : UnitHdrFrame h h' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hun : ∀ a, a ≠ .scratch_buf → vs' a = vs a := fun a ha => ArrVals.get_set_ne vs ha scr'
  have hlen' : ArrLensOk h' congEvalGateArrs vs' := fun a ha => by
    by_cases hs : a = .scratch_buf
    · subst hs
      rw [show vs'.get .scratch_buf = scr' from ArrVals.get_set_self vs .scratch_buf scr']
      exact hlen
    · rw [hun a hs]; exact hc.arr_lens a ha
  have hcore' := cg_congDenseCore_congr (h' := h') hc.core rfl rfl rfl rfl rfl
    hc.core.cur_level_zero rfl rfl hc.core.witness.inconsistent_sound
    (hun .values (by decide)) (hun .level (by decide)) (hun .reason (by decide))
    (hun .trail (by decide)) (hun .trail_pos (by decide)) (hun .frame_trail (by decide))
    (hun .arena (by decide)) (hun .watch_vec (by decide)) (hun .watch_stk (by decide))
  refine ⟨hlen', hcore', hc.hdr.trans hhdr, ?_, ?_, ?_⟩
  · rw [show vs'.arena = vs.arena from hun .arena (by decide)]; exact hc.arena_refs
  · rw [show vs'.repr = vs.repr from hun .repr (by decide)]; exact hc.repr_inv
  · rw [show vs'.glue_used = vs.glue_used from hun .glue_used (by decide)]; exact hc.glue_used23_eq

/-- Hash-table clear step without requiring unconditional `CongOccListsOk`. -/
public theorem wl_mrg_clear_step {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {P : Prop} {scrh : List (BitVec 32)} {ih : BitVec 64}
    (hlay : CongCtrlLayout h scrh g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scrh.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scrh g_len 0)
    (hzero : ∀ k, k < ih.toNat → scrh[ht_off + k]?.getD 4294967295#32 = 4294967295#32)
    (hocc : P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh)
    (hi_lt : ih.toNat < ht_sz) :
    let scrh' := scrh.set (ht_off + ih.toNat) 4294967295#32
    scrh'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scrh' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scrh' g_len 0 ∧
    (∀ k, k < ih.toNat + 1 → scrh'[ht_off + k]?.getD 4294967295#32 = 4294967295#32) ∧
    (P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scrh') := by
  intro scrh'
  rcases hlay with ⟨hc0, hc1, hc12, hgl, hgm, s0, s1, s2, s3, s6, s7, s9, ho_pos, ho_max, hpow,
    hht_pos, hcq, hqi, hit, htb, hbh, hhc, hqh, hql, hqok⟩
  have hne : ∀ idx, idx ≠ ht_off + ih.toNat → scrh'[idx]? = scrh[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hpre : ∀ idx < g_len, scrh'[idx]? = scrh[idx]? := fun idx hi => hne idx (by omega)
  have hlay_out : CongCtrlLayout h scrh' g_len co occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    ⟨hc0, hc1, hc12, hgl, hgm,
      by rw [hne co (by omega)]; exact s0,
      by rw [hne (co + 1) (by omega)]; exact s1,
      by rw [hne (co + 2) (by omega)]; exact s2,
      by rw [hne (co + 3) (by omega)]; exact s3,
      by rw [hne (co + 6) (by omega)]; exact s6,
      by rw [hne (co + 7) (by omega)]; exact s7,
      by rw [hne (co + 9) (by omega)]; exact s9,
      ho_pos, ho_max, hpow, hht_pos, hcq, hqi, hit, htb, hbh, hhc,
      by rw [hne (co + 4) (by omega)]; exact hqh,
      by rw [hne (co + 5) (by omega)]; exact hql,
      fun k hk => by
        rw [hne (co + 5) (by omega)] at hk; rw [hne (co + 4) (by omega)]
        have hmd := Nat.mod_lt ((scrh[co + 4]?.getD 0#32).toNat + k) ho_pos
        rw [hne (q_off + ((scrh[co + 4]?.getD 0#32).toNat + k) % occ_bkt) (by omega)]
        exact hqok k hk⟩
  refine ⟨by simp [scrh', hlen], hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq, fun k hk => ?_, fun hp => ?_⟩
  · by_cases hke : k = ih.toNat
    · subst hke
      rw [show scrh'[ht_off + ih.toNat]? = some 4294967295#32 from
        List.getElem?_set_self (by rw [hlen]; omega)]; rfl
    · rw [hne (ht_off + k) (by omega)]; exact hzero k (by omega)
  · have ho := hocc hp
    have ho_le : occ_end ≤ co := ho.2.1
    refine congOccListsOk_frame ho (fun idx hi => hne idx (by omega))
      (fun b hb => hne (bkt_off + b) (by omega)) (fun b hb => hne (tail_off + b) (by omega))

/-- Mode update at `ctrl_off + 10` / `ctrl_off + 11` with guarded `CongOccListsOk`. -/
public theorem wl_mrg_set_mode_pres {h : FullHdr} {F_cur : List (List Nat)}
    {cv g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end : Nat}
    {P : Prop} {scr : List (BitVec 32)} {mval : BitVec 32} (j : Nat)
    (hj : j = 10 ∨ j = 11)
    (hlay : CongCtrlLayout h scr g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hlen : scr.length = h.scratch_cap.toNat)
    (hseq : CongGateSeqOk congAndArityMax F_cur cv scr g_len 0)
    (hht : CongHtInv congAndArityMax F_cur cv scr scr g_len ht_off ht_sz)
    (hocc : P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr) :
    let scr' := scr.set (co + j) mval
    scr'.length = h.scratch_cap.toNat ∧
    CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
    CongGateSeqOk congAndArityMax F_cur cv scr' g_len 0 ∧
    CongHtInv congAndArityMax F_cur cv scr' scr' g_len ht_off ht_sz ∧
    (P → CongOccListsOk g_len occ_end co occ_bkt bkt_off tail_off scr') := by
  intro scr'
  rcases hlay with ⟨hc0, hc1, hc12, hgl, hgm, s0, s1, s2, s3, s6, s7, s9, ho_pos, ho_max, hpow,
    hht_pos, hcq, hqi, hit, htb, hbh, hhc, hqh, hql, hqok⟩
  have hj10 : j = 10 ∨ j = 11 := hj
  have hne : ∀ idx, idx ≠ co + j → scr'[idx]? = scr[idx]? :=
    fun idx hne => List.getElem?_set_ne (Ne.symm hne)
  have hpre : ∀ idx < g_len, scr'[idx]? = scr[idx]? := fun idx hi => hne idx (by omega)
  have hlay_out : CongCtrlLayout h scr' g_len co occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz :=
    ⟨hc0, hc1, hc12, hgl, hgm,
      by rw [hne co (by omega)]; exact s0,
      by rw [hne (co + 1) (by omega)]; exact s1,
      by rw [hne (co + 2) (by omega)]; exact s2,
      by rw [hne (co + 3) (by omega)]; exact s3,
      by rw [hne (co + 6) (by omega)]; exact s6,
      by rw [hne (co + 7) (by omega)]; exact s7,
      by rw [hne (co + 9) (by omega)]; exact s9,
      ho_pos, ho_max, hpow, hht_pos, hcq, hqi, hit, htb, hbh, hhc,
      by rw [hne (co + 4) (by omega)]; exact hqh,
      by rw [hne (co + 5) (by omega)]; exact hql,
      fun k hk => by
        rw [hne (co + 5) (by omega)] at hk; rw [hne (co + 4) (by omega)]
        have hmd := Nat.mod_lt ((scr[co + 4]?.getD 0#32).toNat + k) ho_pos
        rw [hne (q_off + ((scr[co + 4]?.getD 0#32).toNat + k) % occ_bkt) (by omega)]
        exact hqok k hk⟩
  refine ⟨by simp [scr', hlen], hlay_out,
    congGateSeqOk_frame_slice (fun idx _ hi => hpre idx hi) hseq,
    fun k hk => by
      rw [hne (ht_off + k) (by omega)]
      rcases hht k hk with he | ht | ⟨hg, hin⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre hg, congGateInSeq_frame hpre hin⟩),
    fun hp => by
      have ho := hocc hp
      have ho_le : occ_end ≤ co := ho.2.1
      refine congOccListsOk_frame ho (fun idx hi => hne idx (by omega))
        (fun b _ => hne (bkt_off + b) (by omega)) (fun b _ => hne (tail_off + b) (by omega))⟩

/-! ## 1. Post-Flip Rehash Gate Loop (`wl_mrg_rehashLoopExpr` / `wl_mrg_rehashLoop_wp`) -/

/-- QBE IR subexpression for the gate-sequence rehash loop inside
`kissat_congruence_worklist_merge_body`. -/
@[expose] public def wl_mrg_rehashLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr gLen tlim htOffBv htSz : V i64) (ep : V i32) (ctrlOff tkIn : V i64)
    (kExit : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun Js11 =>
    .cons (fun (p22 : Tup V [i64, i64]) =>
      .let_ ⟨.cmp .ult i64 .bool rfl, (.var p22.snd.fst, (.var gLen, ()))⟩ fun p23 =>
      .jnz (.var p23.fst)
        (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p24 =>
         .load i64 (.var p24.fst) fun ld =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p25 =>
         .jnz (.var p25.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p22.fst, (.var tlim, ()))⟩ fun p26 =>
            .jnz (.var p26.fst)
              (.let_ ⟨.add i64, (.var p22.snd.fst, (.imm 1, ()))⟩ fun p27 =>
               .let_ ⟨.mul i64, (.var p27.fst, (.imm 4, ()))⟩ fun p28 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p28.fst, ()))⟩ fun p29 =>
               .load i32 (.var p29.fst) fun ld =>
               .group (fun _Js => .cons (fun (p30 : Tup V [i32]) =>
                 .group (fun _Js => .cons (fun (p31 : Tup V [i32]) =>
                   .group (fun _Js => .cons (fun (p : Tup V [i64]) =>
                     .let_ ⟨.add i64, (.var p22.snd.fst, (.imm 2, ()))⟩ fun p32 =>
                     .let_ ⟨.zext 32 64, (.var p31.fst, ())⟩ fun p33 =>
                     .let_ ⟨.add i64, (.var p32.fst, (.var p33.fst, ()))⟩ fun p34 =>
                     .jump Js11.fst (.var p.fst, (.var p34.fst, ())))
                   .nil) fun Js =>
                   .let_ ⟨.and i32, (.var ld, (.imm 67108864, ()))⟩ fun p32 =>
                   .let_ ⟨.cmp .eq i32 .bool rfl, (.var p32.fst, (.imm 0, ()))⟩ fun p33 =>
                   .jnz (.var p33.fst)
                     (.let_ ⟨.add i64, (.var p22.fst, (.imm 1, ()))⟩ fun p34 =>
                      .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                        "kissat_congruence_eval_gate"
                        (.var hp, (.var p22.snd.fst, (.var htOffBv, (.var htSz,
                          (.var ep, (.var ctrlOff, ()))))))
                        fun p =>
                      .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
                      .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                      .jnz (.var p.fst)
                        (.ret (.imm 20, ()))
                        (.jump Js.fst (.var p34.fst, ())))
                     (.jump Js.fst (.var p22.fst, ())))
                 .nil) fun Js =>
                 .let_ ⟨.and i32, (.var ld, (.imm 134217728, ()))⟩ fun p =>
                 .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
                 .jnz (.var p.fst)
                   (.jump Js.fst (.imm 3, ()))
                   (.jump Js.fst (.var p30.fst, ())))
               .nil) fun Js =>
               .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun p =>
               .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
               .jnz (.var p.fst)
                 (.let_ ⟨.and i32, (.var ld, (.imm 67108863, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ()))
                 (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
                  .jump Js.fst (.var p.fst, ())))
              (kExit p22))
           (kExit p22))
        (kExit p22))
    .nil) fun Js =>
  .jump Js.fst (.var tkIn, (.imm 0, ()))

/-- WP lemma for `wl_mrg_rehashLoopExpr`. -/
public theorem wl_mrg_rehashLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp g_len ctrl_off tlim ht_sz tk_in : BitVec 64} {ep : BitVec 32}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kExit : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (_hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz.toNat) (hht_ub : ht_sz.toNat < 2 ^ 30)
    (hht_ge : g_len.toNat ≤ ht_off) (hht_hi : ht_off + ht_sz.toNat ≤ h0.scratch_cap.toNat)
    (_hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat)
    (hm10 : vsa.scratch_buf[ctrl_off.toNat + 10]? = some 4294967294#32)
    (hm11 : vsa.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len.toNat 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len.toNat ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz.toNat)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len.toNat ht_off ht_sz.toNat)
    (hocca : ha.inconsistent = 0#64 →
      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsa.scratch_buf)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkExit : ∀ (p22 : Tup Val [i64, i64]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      tk_in.toNat ≤ p22.fst.toNat → p22.fst.toNat ≤ tlim.toNat →
      (p22.fst = tk_in →
        hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 →
      CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz.toNat →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len.toNat ht_off ht_sz.toNat →
      (hb.inconsistent = 0#64 →
        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsb.scratch_buf) →
      EvHeap hb hp vsb R mb → wp Γ Q X (kExit p22) mb) :
    wp Γ Q X (wl_mrg_rehashLoopExpr hp h0.scratch_buf g_len tlim
      (BitVec.ofNat 64 ht_off) ht_sz ep ctrl_off tk_in kExit) ma := by
  unfold wl_mrg_rehashLoopExpr
  refine wp_loop_inv
    (fun p22 mb => ∃ hb vsb,
      p22.2.1.toNat ≤ g_len.toNat ∧
      (p22.2.1.toNat < g_len.toNat → CongGateInSeq vsb.scratch_buf g_len.toNat p22.2.1.toNat 0) ∧
      tk_in.toNat ≤ p22.1.toNat ∧ p22.1.toNat ≤ tlim.toNat ∧
      (p22.1 = tk_in → hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) ∧
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
      vsb.scratch_buf[ctrl_off.toNat + 10]? = some 4294967294#32 ∧
      vsb.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb ∧
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 ∧
      CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz.toNat ∧
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len.toNat ht_off ht_sz.toNat ∧
      (hb.inconsistent = 0#64 →
        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsb.scratch_buf) ∧
      EvHeap hb hp vsb R mb)
    (fun p22 _ => g_len.toNat - p22.2.1.toNat)
    ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨ha, vsa, Nat.zero_le _, fun hlt => .here hlt,
          Nat.le_refl _, htk_ub, fun _ => ⟨rfl, rfl⟩, rfl, rfl, hm10, hm11, hca, hclra,
          hseqa, hlaya, hhta, hocca, hma⟩
  · rintro J ⟨tk, g, ⟨⟩⟩ mb ⟨hb, vsb, hg_le_b, hin_b, htk_lo, htk_hi, htk_eq, hc4, hc8, hm10b,
      hm11b, hcb, hclrb, hseqb, hlayb, hhtb, hoccb, hmb⟩ hstep
    have hmb_sav := hmb
    dsimp only [FullHdr.At, EvHeap] at hmb
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i h_g h_inc
          have hg_lt : g.toNat < g_len.toNat := by simpa using h_g
          have hinc0 : hb.inconsistent = 0#64 := by simpa using h_inc
          have htk_lt : tk.toNat < tlim.toNat := by simpa using hc
          have hin_g := hin_b hg_lt
          have hgat_c := congGateSeqOk_at_of_inSeq hseqb hin_g
          have hgat_c' := hgat_c
          obtain ⟨lhs, mw, eff, hlhs, hmw, _, hsp_end, har_st, _, hmaxA, _, _, heff_lt, _, _⟩ :=
            hgat_c
          have hlhs_l : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
          have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
          have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
            hcb.arr_lens .scratch_buf (by decide)
          have hg1_lt : (g + 1#64).toNat = g.toNat + 1 := by bv_omega
          have hidx_lt : g.toNat + 1 < vsb.scratch_buf.length := by
            rw [hscr_len, ← hscap_eq]; omega
          clear hmb
          have hm_sc := wl_carve_scr hmb_sav
          rw [← hlhs_l] at hm_sc
          sym =>
            fsteps_nogrp
            ftactic =>
              have hld_eq : vsb.scratch_buf[g.toNat + 1] = mw :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hidx_lt]; exact hmw)
              have hld_get : vsb.scratch_buf[g.toNat + 1]?.getD 0#32 = mw := by rw [hmw]; rfl
              clear hm_sc
              refine wp_join_group
                (fun p30 m30 => m30 = mb ∧ p30.1.toNat = congGateArity mw) ?_ ?_
              · intro J30 ⟨ar32, ⟨⟩⟩ m30 ⟨hm30, har32⟩
                subst m30
                refine wp_join_group
                  (fun p31 m31 => m31 = mb ∧ p31.1.toNat = congGateStride mw) ?_ ?_
                · intro J31 ⟨st32, ⟨⟩⟩ m31 ⟨hm31, hst32⟩
                  subst m31
                  refine wp_join_group
                    (fun p m' => ∃ hc vc,
                      tk_in.toNat ≤ p.1.toNat ∧ p.1.toNat ≤ tlim.toNat ∧
                      (p.1 = tk_in → hc.trail_end = ha.trail_end ∧
                        vc.scratch_buf[ctrl_off.toNat + 5]? =
                          vsa.scratch_buf[ctrl_off.toNat + 5]?) ∧
                      vc.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                      vc.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                      vc.scratch_buf[ctrl_off.toNat + 10]? = some 4294967294#32 ∧
                      vc.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
                      CongCoreState F0 F_cur congEvalGateArrs h0 hc vs0 vc ∧
                      CongLitMarksClear hc.max_vars.toNat vc.lit_mark ∧
                      CongGateSeqOk congAndArityMax F_cur hc.cur_vars.toNat vc.scratch_buf
                        g_len.toNat 0 ∧
                      CongCtrlLayout hc vc.scratch_buf g_len.toNat ctrl_off.toNat
                        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz.toNat ∧
                      CongHtInv congAndArityMax F_cur hc.cur_vars.toNat vc.scratch_buf
                        vc.scratch_buf g_len.toNat ht_off ht_sz.toNat ∧
                      (hc.inconsistent = 0#64 →
                        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                          vc.scratch_buf) ∧
                      CongGateInSeq vc.scratch_buf g_len.toNat g.toNat 0 ∧
                      congGateStride (vc.scratch_buf[g.toNat + 1]?.getD 0#32) =
                        congGateStride mw ∧
                      EvHeap hc hp vc R m')
                    ?_ ?_
                  · intro Jp ⟨tk', ⟨⟩⟩ m' ⟨hc, vc, htk'_lo, htk'_hi, htk'_eq, hc4', hc8', hm10',
                      hm11', hcc, hclrc, hseqc, hlayc, hhtc, hoccc, hingc, hstrc, hm'⟩
                    have hgn : (g + 2 + BitVec.setWidth 64 st32).toNat =
                        g.toNat + 2 + congGateStride mw := by bv_omega
                    have hg_le' : (g + 2 + BitVec.setWidth 64 st32).toNat ≤ g_len.toNat := by
                      rw [hgn]; exact hsp_end
                    sym =>
                      fsteps_nogrp
                      · ftactic => rw [hgn]; omega
                      · ftactic =>
                          refine ⟨hc, vc, hg_le', fun hlt => ?_, htk'_lo, htk'_hi,
                            htk'_eq, hc4', hc8', hm10', hm11', hcc, hclrc, hseqc, hlayc, hhtc,
                            hoccc, hm'⟩
                          have hnxt :=
                            congGateInSeq_step_next hingc (by rw [hstrc, ← hgn]; exact hlt)
                          rwa [hstrc, ← hgn] at hnxt
                  · intro Jp hJp
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have htk1 : (tk + 1 : BitVec 64).toNat = tk.toNat + 1 := by bv_omega
                          have hht_o_eq : (BitVec.ofNat 64 ht_off).toNat = ht_off :=
                            Nat.mod_eq_of_lt (by omega)
                          refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEval
                          refine ⟨congAndArityMax, F0, F_cur, hb, vsb, vsb.scratch_buf,
                            g_len.toNat, occ_bkt, bkt_off, tail_off, inq_off, q_off, R,
                            Nat.le_refl _, hcb.arr_lens, hcb.core, hclrb, hcb.repr_inv, hht_pos,
                            hht_ub, hg_lt, by rw [hht_o_eq]; exact hht_ge,
                            by rw [hht_o_eq, ← hscap_eq]; exact hht_hi, fun _ _ => rfl, hgat_c',
                            hseqb, hin_g, by rw [hht_o_eq]; exact hhtb,
                            by rw [hht_o_eq]; exact hlayb, ?_, hmb_sav, ?_⟩
                          · intro hm_ne
                            rw [hm10b] at hm_ne
                            exact absurd rfl hm_ne.2.1
                          · intro er h' vs' m' hcfg' har' hdc' hclr' hcv' hfu' hal' htl' hmcl'
                              hexl' hdell' hd' haref' hrep' stride0 hpre' hseq' hstr' har'_le
                              hht' hlay' ⟨hfc4, hfc8, _, hfm10, hfm11, hfr'⟩ hunsat hgu' hm'
                            rw [hht_o_eq] at hht' hlay' hfr'
                            have hcc' : CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' :=
                              ⟨har', hdc', hcb.hdr.trans ⟨hcfg', hcv', hfu', hal', htl', hmcl',
                                hexl', hdell', hd'⟩, haref'.trans hcb.arena_refs, hrep',
                                hgu'.trans hcb.glue_used23_eq⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hUnsatRet h' vs' m' hcc' hclr' (hunsat (by simpa using hc))
                                    hm'
                              · ftactic =>
                                  have htk_bd : tk.toNat < tlim.toNat ∧ tlim.toNat ≤ 2 ^ 63 - 1 :=
                                    ⟨htk_lt, htlim_ub⟩
                                  have htk_ne : tk + 1 ≠ tk_in := by
                                    intro heq
                                    have h1 := congrArg BitVec.toNat heq
                                    bv_omega
                                  refine ⟨h', vs', by bv_omega, by bv_omega,
                                    fun h0eq => absurd h0eq htk_ne,
                                    hfc4.trans hc4, hfc8.trans hc8, hfm10.trans hm10b,
                                    hfm11.trans hm11b, hcc', hclr', hseq', hlay', hht',
                                    fun _ => congOccListsOk_of_ev_frame (hoccb hinc0) hlayb hseqb
                                      hin_g hpre' hstr' hfr',
                                    congGateInSeq_replace_gate hseqb hin_g hpre' hstr' hin_g,
                                    ?_, hm'⟩
                                  rw [hstr']; dsimp only [stride0]
                                  exact congrArg congGateStride hld_get
                      · ftactic =>
                          exact ⟨hb, vsb, htk_lo, htk_hi, htk_eq, hc4, hc8, hm10b, hm11b,
                            hcb, hclrb, hseqb, hlayb, hhtb, hoccb, hin_g, by rw [hld_get], hmb_sav⟩
                · intro J31 hJ31
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine ⟨rfl, ?_⟩
                        have hf : (mw &&& 134217728#32) ≠ 0#32 := by
                          rw [← hld_eq]; simpa using hc
                        exact (congGateStride_of_flag hf).symm
                    · ftactic =>
                        refine ⟨rfl, ?_⟩
                        have hnf : (mw &&& 134217728#32) = 0#32 := by
                          rw [← hld_eq]; simpa using hc
                        rw [congGateStride_eq_arity hnf, ← har32]
              · intro J30 hJ30
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rw [hld_eq]
                      refine ⟨rfl, ?_⟩
                      have ht3 : (mw >>> 28) = 3#32 := by
                        rw [← hld_eq]; simpa using hc
                      exact (congGateArity_of_eq3 ht3).symm
                  · ftactic =>
                      rw [hld_eq]
                      refine ⟨rfl, ?_⟩
                      have hnt3 : (mw >>> 28) ≠ 3#32 := by
                        rw [← hld_eq]; simpa using hc
                      exact (congGateArity_of_ne3 hnt3).symm
      · ftactic =>
          exact hkExit (tk, g, ()) hb vsb mb htk_lo htk_hi htk_eq hc4 hc8
            hcb hclrb hseqb hlayb hhtb hoccb hmb_sav
      · ftactic =>
          exact hkExit (tk, g, ()) hb vsb mb htk_lo htk_hi htk_eq hc4 hc8
            hcb hclrb hseqb hlayb hhtb hoccb hmb_sav
      · ftactic =>
          exact hkExit (tk, g, ()) hb vsb mb htk_lo htk_hi htk_eq hc4 hc8
            hcb hclrb hseqb hlayb hhtb hoccb hmb_sav

/-! ## 2. Post-Flip Grow/Rehash Check (`wl_mrg_postFlipRehashExpr` / `_wp`) -/

/-- QBE IR subexpression for the post-flip grow-50 / rehash-75 phase (`G08`..`G17`) inside
`kissat_congruence_worklist_merge_body`. -/
@[expose] public def wl_mrg_postFlipRehashExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr gLen ctrlOff tlim htOffBv htSzIn tkIn rcntIn : V i64) (ep : V i32)
    (kDone : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun _Js6 =>
    .cons (fun (p8 : Tup V [.bool]) =>
      .group (fun _Js7 =>
        .cons (fun (p9 : Tup V [.bool]) =>
          .group (fun _Js8 =>
            .cons (fun (p10 : Tup V [i64, i64, i64]) => kDone p10) .nil) fun JsG10 =>
          .group (fun _Js8 =>
            .cons (fun (_p10 : Tup V []) =>
              .let_ ⟨.cmp .ult i64 .bool rfl, (.var tkIn, (.var tlim, ()))⟩ fun p11 =>
              .jnz (.var p11.fst)
                (.group (fun _Js9 =>
                  .cons (fun (p12 : Tup V [i64, i64]) =>
                    .group (fun Js10 =>
                      .cons (fun (p13 : Tup V [i64]) =>
                        .let_ ⟨.cmp .ult i64 .bool rfl,
                          (.var p13.fst, (.var p12.fst, ()))⟩ fun p14 =>
                        .jnz (.var p14.fst)
                          (.let_ ⟨.add i64, (.var htOffBv, (.var p13.fst, ()))⟩ fun p =>
                           .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                           .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                           .store (t := i32) (.imm 4294967295) (.var p.fst)
                             (.let_ ⟨.add i64, (.var p13.fst, (.imm 1, ()))⟩ fun p =>
                              .jump Js10.fst (.var p.fst, ())))
                          (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p15 =>
                           .store (t := i64) (.imm 0) (.var p15.fst)
                             (.let_ ⟨.add i64, (.var ctrlOff, (.imm 10, ()))⟩ fun p16 =>
                              .let_ ⟨.mul i64, (.var p16.fst, (.imm 4, ()))⟩ fun p17 =>
                              .let_ ⟨.add i64, (.var scrPtr, (.var p17.fst, ()))⟩ fun p18 =>
                              .store (t := i32) (.imm 4294967294) (.var p18.fst)
                                (.let_ ⟨.add i64, (.var ctrlOff, (.imm 11, ()))⟩ fun p19 =>
                                 .let_ ⟨.mul i64, (.var p19.fst, (.imm 4, ()))⟩ fun p20 =>
                                 .let_ ⟨.add i64, (.var scrPtr, (.var p20.fst, ()))⟩ fun p21 =>
                                 .store (t := i32) (.imm 0) (.var p21.fst)
                                   (wl_mrg_rehashLoopExpr hp scrPtr gLen tlim htOffBv
                                     p12.fst ep ctrlOff tkIn
                                     (fun p22 => .jump JsG10.fst
                                       (.var p12.fst, (.var p22.fst, (.var p12.snd.fst, ())))))))))
                      .nil) fun Js =>
                    .jump Js.fst (.imm 0, ()))
                  .nil) fun Js =>
                .jnz (.var p8.fst)
                  (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p12 =>
                   .let_ ⟨.shl i64, (.var htSzIn, (.var p12.fst, ()))⟩ fun p13 =>
                   .let_ ⟨.add i64, (.var ctrlOff, (.imm 7, ()))⟩ fun p14 =>
                   .let_ ⟨.mul i64, (.var p14.fst, (.imm 4, ()))⟩ fun p15 =>
                   .let_ ⟨.add i64, (.var scrPtr, (.var p15.fst, ()))⟩ fun p16 =>
                   .let_ ⟨.trunc 64 32, (.var p13.fst, ())⟩ fun p17 =>
                   .store (.var p17.fst) (.var p16.fst)
                     (.jump Js.fst (.var p13.fst, (.var rcntIn, ()))))
                  (.let_ ⟨.add i64, (.var rcntIn, (.imm 1, ()))⟩ fun p12 =>
                   .jump Js.fst (.var htSzIn, (.var p12.fst, ()))))
                (.jump JsG10.fst (.var htSzIn, (.var tkIn, (.var rcntIn, ())))))
            .nil) fun Js8 =>
          .jnz (.var p8.fst)
            (.jump Js8.fst ())
            (.jnz (.var p9.fst)
              (.jump Js8.fst ())
              (.jump JsG10.fst (.var htSzIn, (.var tkIn, (.var rcntIn, ()))))))
        .nil) fun Js =>
      .jnz (.var p8.fst)
        (.jump Js.fst (.imm false, ()))
        (.let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p9 =>
         .load i64 (.var p9.fst) fun ld =>
         .let_ ⟨.mul i64, (.var ld, (.imm 4, ()))⟩ fun p10 =>
         .let_ ⟨.mul i64, (.var htSzIn, (.imm 3, ()))⟩ fun p11 =>
         .let_ ⟨.cmp .uge i64 .bool rfl, (.var p10.fst, (.var p11.fst, ()))⟩ fun p12 =>
         .jnz (.var p12.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var rcntIn, (.imm 4, ()))⟩ fun p =>
            .jnz (.var p.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ())))
           (.jump Js.fst (.imm false, ()))))
    .nil) fun Js =>
  .let_ ⟨.add i64, (.var hp, (.imm 1144, ()))⟩ fun p8 =>
  .load i64 (.var p8.fst) fun ld =>
  .let_ ⟨.mul i64, (.var ld, (.imm 2, ()))⟩ fun p9 =>
  .let_ ⟨.cmp .uge i64 .bool rfl, (.var p9.fst, (.var htSzIn, ()))⟩ fun p10 =>
  .jnz (.var p10.fst)
    (.let_ ⟨.cmp .ult i64 .bool rfl, (.var htSzIn, (.imm 8388608, ()))⟩ fun p11 =>
     .jnz (.var p11.fst)
       (.let_ ⟨.sext 32 64, (.imm 1, ())⟩ fun p12 =>
        .let_ ⟨.shl i64, (.var htSzIn, (.var p12.fst, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var htOffBv, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var hp, (.imm 928, ()))⟩ fun p13 =>
        .load i64 (.var p13.fst) fun ld =>
        .let_ ⟨.cmp .ule i64 .bool rfl, (.var p.fst, (.var ld, ()))⟩ fun p =>
        .jnz (.var p.fst) (.jump Js.fst (.imm true, ())) (.jump Js.fst (.imm false, ())))
       (.jump Js.fst (.imm false, ())))
    (.jump Js.fst (.imm false, ()))

/-- WP lemma for `wl_mrg_postFlipRehashExpr`. -/
public theorem wl_mrg_postFlipRehash_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off occ_end : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp g_len ctrl_off tlim ht_sz_in tk_in rcnt_in : BitVec 64} {ep : BitVec 32}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kDone : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (_hg_pos : 0 < g_len.toNat) (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz_in.toNat) (hht_ub : ht_sz_in.toNat < 2 ^ 30)
    (hht_ge : g_len.toNat ≤ ht_off) (hht_hi : ht_off + ht_sz_in.toNat ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat + 1)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len.toNat 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len.toNat ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_in.toNat)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len.toNat ht_off ht_sz_in.toNat)
    (hocca : ha.inconsistent = 0#64 ∧ tk_in.toNat < tlim.toNat →
      CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsa.scratch_buf)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkDone : ∀ (p10 : Tup Val [i64, i64, i64]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      0 < p10.fst.toNat → p10.fst.toNat < 2 ^ 30 →
      ht_off + p10.fst.toNat ≤ h0.scratch_cap.toNat →
      tk_in.toNat ≤ p10.snd.fst.toNat → p10.snd.fst.toNat ≤ tlim.toNat + 1 →
      (p10.snd.fst = tk_in →
        hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 →
      CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off p10.fst.toNat →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len.toNat ht_off p10.fst.toNat →
      (hb.inconsistent = 0#64 ∧ p10.snd.fst.toNat < tlim.toNat →
        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsb.scratch_buf) →
      EvHeap hb hp vsb R mb → wp Γ Q X (kDone p10) mb) :
    wp Γ Q X (wl_mrg_postFlipRehashExpr hp h0.scratch_buf g_len ctrl_off tlim
      (BitVec.ofNat 64 ht_off) ht_sz_in tk_in rcnt_in ep kDone) ma := by
  have hscr_ptr : h0.scratch_buf = ha.scratch_buf := (wl_scr_congr hca.hdr.1).symm
  have hscap_eq : h0.scratch_cap = ha.scratch_cap := (wl_scap_congr hca.hdr.1).symm
  have hsc_lt : ha.scratch_cap.toNat < dimacsBound := hca.core.caps.scratch_cap_lt
  have hsc_lt_n : ha.scratch_cap.toNat < 2 ^ 30 := by unfold dimacsBound at hsc_lt; omega
  have hscr_len : vsa.scratch_buf.length = ha.scratch_cap.toNat :=
    hca.arr_lens .scratch_buf (by decide)
  have hctrl_a := wl_ctrl_eqs hsc_lt hscr_len hlaya
  unfold wl_mrg_postFlipRehashExpr
  -- Outer join `_Js6` computing `grow_50` (`p8.fst : Bool`)
  refine wp_join_group
    (fun (p8 : Tup Val [.bool]) m => ma = m ∧
      (p8.fst = true → ht_sz_in.toNat < 8388608 ∧
        ht_off + (ht_sz_in <<< 1#64).toNat ≤ ha.scratch_cap.toNat))
    ?_ ?_
  · rintro _Js6 ⟨p8, ⟨⟩⟩ _ ⟨rfl, hp8⟩
    -- Next join `_Js7` computing `rehash_75` (`p9.fst : Bool`)
    refine wp_join_group (fun (_p9 : Tup Val [.bool]) m => ma = m) ?_ ?_
    · rintro _Js7 ⟨p9, ⟨⟩⟩ _ rfl
      -- Next join `JsG10` (`kDone p10`)
      refine wp_join_group
        (fun (p10 : Tup Val [i64, i64, i64]) mb =>
          ∃ hb vsb,
            0 < p10.fst.toNat ∧ p10.fst.toNat < 2 ^ 30 ∧
            ht_off + p10.fst.toNat ≤ h0.scratch_cap.toNat ∧
            tk_in.toNat ≤ p10.snd.fst.toNat ∧ p10.snd.fst.toNat ≤ tlim.toNat + 1 ∧
            (p10.snd.fst = tk_in →
              hb.trail_end = ha.trail_end ∧
              vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) ∧
            vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
            vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
            CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb ∧
            CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
            CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len.toNat 0 ∧
            CongCtrlLayout hb vsb.scratch_buf g_len.toNat ctrl_off.toNat
              occ_bkt bkt_off tail_off inq_off q_off ht_off p10.fst.toNat ∧
            CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
              vsb.scratch_buf g_len.toNat ht_off p10.fst.toNat ∧
            (hb.inconsistent = 0#64 ∧ p10.snd.fst.toNat < tlim.toNat →
              CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                vsb.scratch_buf) ∧
            EvHeap hb hp vsb R mb)
        ?_ ?_
      · rintro _Js8 p10 mb ⟨hb, vsb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
          h15⟩
        exact hkDone p10 hb vsb mb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      · intro JsG10 hG10
        -- Next join `Js8` (rehash entry)
        refine wp_join_group (fun (_p10 : Tup Val []) m => ma = m) ?_ ?_
        · rintro _Js8 ⟨⟩ _ rfl
          sym =>
            fsteps_nogrp
            · ftactic =>
                have htk_lt : tk_in.toNat < tlim.toNat := by simpa using hc
                -- Inner join `_Js9` computing `(new_ht_sz, new_rcnt)`
                refine wp_join_group
                  (fun (p12 : Tup Val [i64, i64]) mb =>
                    ∃ vsb,
                      0 < p12.fst.toNat ∧ p12.fst.toNat < 2 ^ 30 ∧
                      ht_off + p12.fst.toNat ≤ ha.scratch_cap.toNat ∧
                      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                      vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? ∧
                      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                      CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsb ∧
                      CongLitMarksClear ha.max_vars.toNat vsb.lit_mark ∧
                      CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat
                        vsb.scratch_buf g_len.toNat 0 ∧
                      CongCtrlLayout ha vsb.scratch_buf g_len.toNat ctrl_off.toNat
                        occ_bkt bkt_off tail_off inq_off q_off ht_off p12.fst.toNat ∧
                      (ha.inconsistent = 0#64 →
                        CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                          vsb.scratch_buf) ∧
                      EvHeap ha hp vsb R mb)
                  ?_ ?_
                · rintro _Js9 ⟨ht_sz_n, rcnt_n, ⟨⟩⟩ mb ⟨vsb, hhtn_pos, hhtn_ub, hhtn_hi,
                    hc4b, hc5b, hc8b, hcb, hclrb, hseqb, hlayb, hoccb, hmb⟩
                  have hscr_lenb : vsb.scratch_buf.length = ha.scratch_cap.toNat :=
                    hcb.arr_lens .scratch_buf (by decide)
                  have hmb_c := wl_carve_scr hmb
                  -- Clear loop `Js10`
                  refine wp_loop_inv
                    (fun (p13 : Tup Val [i64]) mh =>
                      ∃ scrh,
                        p13.fst.toNat ≤ ht_sz_n.toNat ∧
                        scrh.length = ha.scratch_cap.toNat ∧
                        scrh[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                        scrh[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? ∧
                        scrh[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                        CongCtrlLayout ha scrh g_len.toNat ctrl_off.toNat
                          occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_n.toNat ∧
                        CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat scrh g_len.toNat 0 ∧
                        (∀ k, k < p13.fst.toNat →
                          scrh[ht_off + k]?.getD 4294967295#32 = 4294967295#32) ∧
                        (ha.inconsistent = 0#64 →
                          CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off
                            tail_off scrh) ∧
                        (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf scrh ⋆
                          (ArrSet ha (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsb ⋆ R)) mh)
                    (fun p13 _ => ht_sz_n.toNat - p13.fst.toNat)
                    ?_ ?_
                  · intro Js10 hJ10
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨vsb.scratch_buf, Nat.zero_le _, hscr_lenb, hc4b, hc5b, hc8b,
                          hlayb, hseqb, fun _ hk => by simp at hk, hoccb, hmb_c⟩
                  · rintro Js10 ⟨ih, ⟨⟩⟩ mh ⟨scrh, hih_le, hlenh, hc4h, hc5h, hc8h, hlayh, hseqh,
                      hzeroh, hocch, hmh⟩ hstep10
                    have hlayh_c := hlayh
                    rcases hlayh_c with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                      hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hih_lt : ih.toNat < ht_sz_n.toNat := by simpa using hc
                          have hih1 : (ih + 1).toNat = ih.toNat + 1 := by bv_omega
                          omega
                      · ftactic =>
                          rename_i pk pk_h _ hm'
                          have hih_lt : ih.toNat < ht_sz_n.toNat := by simpa using hc
                          have hstep_c := wl_mrg_clear_step hlayh hlenh hseqh hzeroh hocch hih_lt
                          have hih1 : (ih + 1).toNat = ih.toNat + 1 := by bv_omega
                          have hpk_eq : pk = scrh.set (ht_off + ih.toNat) 4294967295#32 := by
                            simpa [hctrl_a.2.1, Nat.add_comm] using pk_h
                          refine ⟨scrh.set (ht_off + ih.toNat) 4294967295#32,
                            by omega, hstep_c.1, ?_, ?_, ?_, hstep_c.2.1, hstep_c.2.2.1,
                            by rw [hih1]; exact hstep_c.2.2.2.1, hstep_c.2.2.2.2, ?_⟩
                          · rw [List.getElem?_set_ne (by omega)]; exact hc4h
                          · rw [List.getElem?_set_ne (by omega)]; exact hc5h
                          · rw [List.getElem?_set_ne (by omega)]; exact hc8h
                          · rw [hpk_eq] at hm'; framecalc using hm'
                      · ftactic =>
                          rename_i pk1 pk1_h _ _ m'2 pk2 pk2_h _ hm'
                          dsimp only at hih_le hzeroh
                          have hih_eq : ih.toNat = ht_sz_n.toNat := by
                            have : ¬ ih.toNat < ht_sz_n.toNat := by simpa using hc
                            omega
                          have hht_clr : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat
                              scrh scrh g_len.toNat ht_off ht_sz_n.toNat :=
                            congHtInv_clear fun k hk => by
                              have hzk := hzeroh k (by omega)
                              have hkl : ht_off + k < scrh.length := by omega
                              rw [List.getElem?_eq_getElem hkl, Option.getD_some] at hzk
                              rw [List.getElem?_eq_getElem hkl, hzk]
                          have hm10_s := wl_mrg_set_mode_pres 10 (Or.inl rfl)
                            hlayh hlenh hseqh hht_clr hocch
                            (mval := 4294967294#32)
                          have hm11_s := wl_mrg_set_mode_pres 11 (Or.inr rfl)
                            hm10_s.2.1 hm10_s.1 hm10_s.2.2.1 hm10_s.2.2.2.1 hm10_s.2.2.2.2
                            (mval := 0#32)
                          let scr_m := (scrh.set (ctrl_off.toNat + 10) 4294967294#32).set
                            (ctrl_off.toNat + 11) 0#32
                          have hpk2_eq : pk2 = scr_m := by
                            rw [pk2_h, pk1_h]
                          have hmh_pack : EvHeap (ha.set_res_sz 0#64) hp
                              (vsb.set .scratch_buf scr_m) R m'2 := by
                            apply wl_pack_set_scr (rs' := 0#64)
                            rw [hpk2_eq] at hm'
                            framecalc using hm'
                          have hc_m := wl_mrg_coreState_set_scr_res (rs' := 0#64) hcb hm11_s.1
                          have hclr_m : CongLitMarksClear (ha.set_res_sz 0#64).max_vars.toNat
                              (vsb.set .scratch_buf scr_m).lit_mark := by
                            rw [show (vsb.set .scratch_buf scr_m).lit_mark = vsb.lit_mark from
                              ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsb
                                (by decide) scr_m]
                            exact hclrb
                          have hsb_m : (vsb.set .scratch_buf scr_m).scratch_buf = scr_m :=
                            ArrVals.get_set_self vsb .scratch_buf scr_m
                          have hm10_v : (vsb.set .scratch_buf scr_m).scratch_buf[
                              ctrl_off.toNat + 10]? = some 4294967294#32 := by
                            rw [hsb_m]; dsimp only [scr_m]
                            rw [List.getElem?_set_ne (by omega),
                              List.getElem?_set_self (by omega)]
                          have hm11_v : (vsb.set .scratch_buf scr_m).scratch_buf[
                              ctrl_off.toNat + 11]? = some 0#32 := by
                            rw [hsb_m]; dsimp only [scr_m]
                            exact List.getElem?_set_self (by simp [hlenh]; omega)
                          have hlay_m : CongCtrlLayout (ha.set_res_sz 0#64)
                              (vsb.set .scratch_buf scr_m).scratch_buf g_len.toNat
                              ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off ht_off
                              ht_sz_n.toNat := by
                            rw [hsb_m]; cases ha; exact hm11_s.2.1
                          have hseq_m : CongGateSeqOk congAndArityMax F_cur
                              (ha.set_res_sz 0#64).cur_vars.toNat
                              (vsb.set .scratch_buf scr_m).scratch_buf g_len.toNat 0 := by
                            rw [hsb_m]; exact hm11_s.2.2.1
                          have hht_m : CongHtInv congAndArityMax F_cur
                              (ha.set_res_sz 0#64).cur_vars.toNat
                              (vsb.set .scratch_buf scr_m).scratch_buf
                              (vsb.set .scratch_buf scr_m).scratch_buf
                              g_len.toNat ht_off ht_sz_n.toNat := by
                            rw [hsb_m]; exact hm11_s.2.2.2.1
                          have hocc_m : (ha.set_res_sz 0#64).inconsistent = 0#64 →
                              CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt
                                bkt_off tail_off (vsb.set .scratch_buf scr_m).scratch_buf := by
                            rw [hsb_m]; exact hm11_s.2.2.2.2
                          have hc4_m : (vsb.set .scratch_buf scr_m).scratch_buf[
                              ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? := by
                            rw [hsb_m]; dsimp only [scr_m]
                            rw [List.getElem?_set_ne (by omega),
                              List.getElem?_set_ne (by omega)]; exact hc4h
                          have hc5_m : (vsb.set .scratch_buf scr_m).scratch_buf[
                              ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? := by
                            rw [hsb_m]; dsimp only [scr_m]
                            rw [List.getElem?_set_ne (by omega),
                              List.getElem?_set_ne (by omega)]; exact hc5h
                          have hc8_m : (vsb.set .scratch_buf scr_m).scratch_buf[
                              ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? := by
                            rw [hsb_m]; dsimp only [scr_m]
                            rw [List.getElem?_set_ne (by omega),
                              List.getElem?_set_ne (by omega)]; exact hc8h
                          refine wl_mrg_rehashLoop_wp Γ hEval _hg_pos hg_le hhtn_pos hhtn_ub
                            hht_ge (by rw [hscap_eq]; exact hhtn_hi) hctrl_lt htlim_ub
                            (by omega) hm10_v hm11_v hc_m hclr_m hseq_m hlay_m hht_m hocc_m
                            hmh_pack hUnsatRet ?_
                          intro p22 hc_h vsc mc htk_lo htk_hi htk_eq hc4c hc8c hcc hclrc
                            hseqc hlayc hhtc hoccc hmc
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨hc_h, vsc, hhtn_pos, hhtn_ub,
                                by rw [hscap_eq]; exact hhtn_hi, htk_lo, by omega,
                                fun h => ⟨(htk_eq h).1, (htk_eq h).2.trans hc5_m⟩,
                                hc4c.trans hc4_m, hc8c.trans hc8_m,
                                hcc, hclrc, hseqc, hlayc, hhtc,
                                fun ⟨hi, _⟩ => hoccc hi, hmc⟩
                · intro Js9 hJ9
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hpre := hp8 (by simpa using hc)
                        have hctrl7_eq : (ctrl_off + 7#64).toNat = ctrl_off.toNat + 7 :=
                          hctrl_a.1 7 (by decide)
                        have hctrl7_lt : (ctrl_off + 7#64).toNat < vsa.scratch_buf.length := by
                          rw [hctrl7_eq, hscr_len]
                          have := hlaya.2.2.1; omega
                        have hma_c := wl_carve_scr hma
                        clear hma
                        rw [hscr_ptr]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i m'1 pk pk_h _ hm'
                            have hg := wl_do_grow_ctrl hlaya hscr_len hpre
                            have hocc_g : ha.inconsistent = 0#64 →
                                CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off
                                  tail_off
                                  (vsa.scratch_buf.set (ctrl_off.toNat + 7)
                                    (BitVec.setWidth 32 (ht_sz_in <<< 1#64))) := fun hi =>
                              wl_mrg_grow_occ_pres hlaya (hocca ⟨hi, htk_lt⟩)
                            let scr_g := vsa.scratch_buf.set (ctrl_off.toNat + 7)
                              (BitVec.setWidth 32 (ht_sz_in <<< 1#64))
                            have hpk_eq : pk = scr_g := by
                              rw [pk_h]; dsimp only [scr_g]; congr 1
                            have hres_self : ha.set_res_sz ha.res_sz = ha := by cases ha; rfl
                            have hma_p : EvHeap ha hp (vsa.set .scratch_buf scr_g) R m'1 := by
                              have hp : EvHeap (ha.set_res_sz ha.res_sz) hp
                                  (vsa.set .scratch_buf scr_g) R m'1 := by
                                apply wl_pack_set_scr (rs' := ha.res_sz)
                                rw [hres_self]; rw [hpk_eq] at hm'; framecalc using hm'
                              rwa [hres_self] at hp
                            have hc_g : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0
                                (vsa.set .scratch_buf scr_g) := by
                              have hcg := wl_mrg_coreState_set_scr_res (rs' := ha.res_sz) hca
                                hg.2.2.2.1
                              rwa [hres_self] at hcg
                            have hsb_g : (vsa.set .scratch_buf scr_g).scratch_buf = scr_g :=
                              ArrVals.get_set_self vsa .scratch_buf scr_g
                            have hseq_g : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat
                                scr_g g_len.toNat 0 :=
                              congGateSeqOk_frame_slice (fun idx _ hi =>
                                List.getElem?_set_ne (by omega)) hseqa
                            refine ⟨vsa.set .scratch_buf scr_g,
                              hg.1, hg.2.1, hg.2.2.1,
                              by rw [hsb_g]; exact List.getElem?_set_ne (by omega),
                              by rw [hsb_g]; exact List.getElem?_set_ne (by omega),
                              by rw [hsb_g]; exact List.getElem?_set_ne (by omega),
                              hc_g,
                              by rw [show (vsa.set .scratch_buf scr_g).lit_mark = vsa.lit_mark from
                                  ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsa
                                    (by decide) scr_g]; exact hclra,
                              hsb_g ▸ hseq_g,
                              by rw [hsb_g]; exact hg.2.2.2.2,
                              hsb_g ▸ hocc_g, hma_p⟩
                    · ftactic =>
                        exact ⟨vsa, hht_pos, hht_ub, by rw [← hscap_eq]; exact hht_hi,
                          rfl, rfl, rfl, hca, hclra, hseqa, hlaya,
                          fun hi => hocca ⟨hi, htk_lt⟩, hma⟩
            · ftactic =>
                exact ⟨ha, vsa, hht_pos, hht_ub, hht_hi, Nat.le_refl _, htk_ub,
                  fun _ => ⟨rfl, rfl⟩, rfl, rfl, hca, hclra, hseqa, hlaya, hhta, hocca, hma⟩
        · intro Js8 hJ8
          sym =>
            fsteps_nogrp
            · ftactic => rfl
            · ftactic => rfl
            · ftactic =>
                exact ⟨ha, vsa, hht_pos, hht_ub, hht_hi, Nat.le_refl _, htk_ub,
                  fun _ => ⟨rfl, rfl⟩, rfl, rfl, hca, hclra, hseqa, hlaya, hhta, hocca, hma⟩
    · intro Js7 hJ7
      have hma_d := hma
      dsimp only [FullHdr.At, EvHeap] at hma_d
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => rfl
        · ftactic => rfl
  · intro Js6 hJ6
    have hma_d := hma
    dsimp only [FullHdr.At, EvHeap] at hma_d
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i _ h_sz
          have hsz_lt : ht_sz_in.toNat < 8388608 := by simpa using h_sz
          have hsh : (ht_sz_in <<< 1#64).toNat = 2 * ht_sz_in.toNat :=
            wl_bv64_shl1_lt (by omega)
          have hle_n : ht_off + (ht_sz_in <<< 1#64).toNat ≤ ha.scratch_cap.toNat := by
            rw [hsh]; exact hc
          exact ⟨rfl, fun _ => ⟨hsz_lt, hle_n⟩⟩
      · ftactic => exact ⟨rfl, fun h => by cases h⟩
      · ftactic => exact ⟨rfl, fun h => by cases h⟩
      · ftactic => exact ⟨rfl, fun h => by cases h⟩

/-! ## 3. Post-`eval_gate` Re-Watch Scan & Re-Append (`wl_mrg_reappendExpr` / `_wp`) -/

/-- QBE IR subexpression for re-watching and re-appending a gate node after `eval_gate` inside
`kissat_congruence_worklist_merge_body`'s bucket traversal loop. -/
@[expose] public def wl_mrg_reappendExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr valPtr g64 bktOff64 tailOff64 : V i64) (occBkt32 nd32 r32 : V i32)
    (kDone : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var g64, (.imm 1, ()))⟩ fun p =>
  .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
  .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
  .load i32 (.var p.fst) fun ld =>
  .let_ ⟨.lshr i32, (.var ld, (.imm 28, ()))⟩ fun tg2 =>
  .group (fun _Js6 =>
    .cons (fun (p54 : Tup V [i32]) =>
      .group (fun _Js7 =>
        .cons (fun (p : Tup V [i32]) =>
          .group (fun _Js8 =>
            .cons (fun (p8 : Tup V [i32, .bool, i32]) =>
              .group (fun _Js9 =>
                .cons (fun (_p : Tup V []) => kDone) .nil) fun Js =>
              .jnz (.var p8.snd.fst)
                (.let_ ⟨.zext 32 64, (.var p8.fst, ())⟩ fun p =>
                 .let_ ⟨.add i64, (.var valPtr, (.var p.fst, ()))⟩ fun p =>
                 .load i8 (.var p.fst) fun ld =>
                 .let_ ⟨.trunc 32 8, (.imm 0, ())⟩ fun p =>
                 .let_ ⟨.sext 8 32, (.var ld, ())⟩ fun p55 =>
                 .let_ ⟨.sext 8 32, (.var p.fst, ())⟩ fun p =>
                 .let_ ⟨.cmp .eq i32 .bool rfl, (.var p55.fst, (.var p.fst, ()))⟩ fun p =>
                 .jnz (.var p.fst)
                   (.let_ ⟨.zext 32 64, (.var nd32, ())⟩ fun p =>
                    .let_ ⟨.add i64, (.var p.fst, (.imm 1, ()))⟩ fun p =>
                    .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                    .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                    .store (.var p8.fst) (.var p.fst)
                      (.let_ ⟨.sub i32, (.var occBkt32, (.imm 1, ()))⟩ fun p =>
                       .let_ ⟨.and i32, (.var p8.fst, (.var p.fst, ()))⟩ fun p =>
                       .let_ ⟨.zext 32 64, (.var nd32, ())⟩ fun p56 =>
                       .let_ ⟨.add i64, (.var p56.fst, (.imm 2, ()))⟩ fun p57 =>
                       .let_ ⟨.mul i64, (.var p57.fst, (.imm 4, ()))⟩ fun p58 =>
                       .let_ ⟨.add i64, (.var scrPtr, (.var p58.fst, ()))⟩ fun p59 =>
                       .store (t := i32) (.imm 4294967295) (.var p59.fst)
                         (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p60 =>
                          .let_ ⟨.add i64, (.var tailOff64, (.var p60.fst, ()))⟩ fun p61 =>
                          .let_ ⟨.mul i64, (.var p61.fst, (.imm 4, ()))⟩ fun p62 =>
                          .let_ ⟨.add i64, (.var scrPtr, (.var p62.fst, ()))⟩ fun p63 =>
                          .load i32 (.var p63.fst) fun ld =>
                          .group (fun _Js9 =>
                            .cons (fun (_p64 : Tup V []) =>
                              .let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
                              .let_ ⟨.add i64, (.var tailOff64, (.var p.fst, ()))⟩ fun p =>
                              .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                              .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                              .store (.var nd32) (.var p.fst) (.jump Js.fst ()))
                            .nil) fun Js =>
                          .let_ ⟨.cmp .eq i32 .bool rfl,
                            (.var ld, (.imm 4294967295, ()))⟩ fun p64 =>
                          .jnz (.var p64.fst)
                            (.let_ ⟨.zext 32 64, (.var p.fst, ())⟩ fun p =>
                             .let_ ⟨.add i64, (.var bktOff64, (.var p.fst, ()))⟩ fun p =>
                             .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                             .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                             .store (.var nd32) (.var p.fst) (.jump Js.fst ()))
                            (.let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p =>
                             .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
                             .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                             .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                             .store (.var nd32) (.var p.fst) (.jump Js.fst ())))))
                   (.jump Js.fst ()))
                (.jump Js.fst ()))
            .nil) fun Js =>
          .group (fun Js8 =>
            .cons (fun (p55 : Tup V [i32]) =>
              .let_ ⟨.cmp .ult i32 .bool rfl, (.var p55.fst, (.var p.fst, ()))⟩ fun p =>
              .jnz (.var p.fst)
                (.let_ ⟨.add i64, (.var g64, (.imm 2, ()))⟩ fun p =>
                 .let_ ⟨.zext 32 64, (.var p55.fst, ())⟩ fun p56 =>
                 .let_ ⟨.add i64, (.var p.fst, (.var p56.fst, ()))⟩ fun p =>
                 .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
                 .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
                 .load i32 (.var p.fst) fun ld =>
                 .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.imm 4294967295, ()))⟩ fun p =>
                 .jnz (.var p.fst)
                   (.jump Js.fst (.var p54.fst, (.imm false, (.var p55.fst, ()))))
                   (.let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.var p54.fst, ()))⟩ fun p =>
                    .jnz (.var p.fst)
                      (.jump Js.fst (.var p54.fst, (.imm true, (.var p55.fst, ()))))
                      (.group (fun _Jn =>
                         .cons (fun (_ : Tup V []) =>
                           .let_ ⟨.add i32, (.var p55.fst, (.imm 1, ()))⟩ fun p =>
                           .jump Js8.fst (.var p.fst, ())) .nil) fun Jn =>
                       .let_ ⟨.cmp .ne i32 .bool rfl, (.var tg2.fst, (.imm 1, ()))⟩ fun p =>
                       .jnz (.var p.fst)
                         (.let_ ⟨.xor i32, (.var p54.fst, (.imm 1, ()))⟩ fun p =>
                          .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld, (.var p.fst, ()))⟩ fun p =>
                          .jnz (.var p.fst)
                            (.let_ ⟨.xor i32, (.var p54.fst, (.imm 1, ()))⟩ fun p =>
                             .jump Js.fst (.var p.fst, (.imm true, (.var p55.fst, ()))))
                            (.jump Jn.fst ()))
                         (.jump Jn.fst ()))))
                (.jump Js.fst (.var p54.fst, (.imm false, (.var p55.fst, ())))))
            .nil) fun Js =>
          .jump Js.fst (.imm 0, ()))
        .nil) fun Js =>
      .let_ ⟨.cmp .eq i32 .bool rfl, (.var tg2.fst, (.imm 3, ()))⟩ fun p =>
      .jnz (.var p.fst)
        (.let_ ⟨.and i32, (.var ld, (.imm 67108863, ()))⟩ fun p =>
         .jump Js.fst (.var p.fst, ()))
        (.let_ ⟨.and i32, (.var ld, (.imm 255, ()))⟩ fun p =>
         .jump Js.fst (.var p.fst, ())))
    .nil) fun Js =>
  .let_ ⟨.cmp .eq i32 .bool rfl, (.var tg2.fst, (.imm 1, ()))⟩ fun p =>
  .jnz (.var p.fst)
    (.let_ ⟨.not i32, (.imm 1, ())⟩ fun p =>
     .let_ ⟨.and i32, (.var r32, (.var p.fst, ()))⟩ fun p =>
     .jump Js.fst (.var p.fst, ()))
    (.jump Js.fst (.var r32, ()))

/-- WP lemma for `wl_mrg_reappendExpr`. -/
public theorem wl_mrg_reappend_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ctrl_off g64 : BitVec 64} {nd32 nxt32 r32 : BitVec 32} {rest : List Nat}
    {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kDone : Expr Val Cont [i64]}
    (hg_le : g_len ≤ ctrl_off.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (hr_lt : r32.toNat < 2 * ha.cur_vars.toNat)
    (hg_in : CongGateInSeq vsa.scratch_buf g_len g64.toNat 0)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len ht_off ht_sz)
    (hbkt : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsa.scratch_buf nd32 (nd32.toNat :: rest))
    (hnxt : nxt32 = vsa.scratch_buf[nd32.toNat + 2]?.getD 4294967295#32)
    (hma : EvHeap ha hp vsa R ma)
    (hkDone : ∀ (vsb : ArrVals) (mb : Mem 64),
      vsb.scratch_buf.length = ha.scratch_cap.toNat →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      vsb.scratch_buf[ctrl_off.toNat + 10]? = vsa.scratch_buf[ctrl_off.toNat + 10]? →
      vsb.scratch_buf[ctrl_off.toNat + 11]? = vsa.scratch_buf[ctrl_off.toNat + 11]? →
      (∀ a, a ≠ .scratch_buf → vsb.get a = vsa.get a) →
      ArrLensOk ha congEvalGateArrs vsb →
      CongDenseCore F0 F_cur ha vsb →
      CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf g_len 0 →
      CongCtrlLayout ha vsb.scratch_buf g_len ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz →
      CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len ht_off ht_sz →
      WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vsb.scratch_buf nxt32 rest →
      EvHeap ha hp vsb R mb → wp Γ Q X kDone mb) :
    wp Γ Q X (wl_mrg_reappendExpr h0.scratch_buf h0.values g64
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) nd32 r32 kDone) ma := by
  have hscr_ptr : h0.scratch_buf = ha.scratch_buf := (wl_scr_congr hca.hdr.1).symm
  have hval_ptr : h0.values = ha.values := (wl_vals_congr hca.hdr.1).symm
  have hscap_eq : h0.scratch_cap = ha.scratch_cap := (wl_scap_congr hca.hdr.1).symm
  have hsc_lt : ha.scratch_cap.toNat < dimacsBound := hca.core.caps.scratch_cap_lt
  have hsc_lt_n : ha.scratch_cap.toNat < 2 ^ 30 := by unfold dimacsBound at hsc_lt; omega
  have hscr_len : vsa.scratch_buf.length = ha.scratch_cap.toNat :=
    hca.arr_lens .scratch_buf (by decide)
  have hval_len : vsa.values.length = 2 * ha.max_vars.toNat := hca.arr_lens .values (by decide)
  have hcv_le : ha.cur_vars.toNat ≤ ha.max_vars.toNat := hca.core.bounds.cur_vars_le
  have hctrl_a := wl_ctrl_eqs hsc_lt hscr_len hlaya
  have hlay_u := hlaya
  rcases hlay_u with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho_pos, ho_max, hpow,
    _, hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  unfold congOccBktMax at ho_max
  have hgat := congGateSeqOk_at_of_inSeq hseqa hg_in
  obtain ⟨lhs, mw, eff, hlhs, hmw, _, hsp_end, har_st, _, _, _, _, _, _, _⟩ := hgat
  have hu_off : CongOccNodeOff g_len occ_end nd32.toNat := hbkt.2.2.2.2.1 nd32.toNat (by simp)
  have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbkt.2.1
  have hma_sav := hma
  have hma_c := wl_carve_scr_vals_trl hma
  clear hma
  rw [hscr_ptr, hval_ptr]
  unfold wl_mrg_reappendExpr
  have hg1_lt : g64.toNat + 1 < vsa.scratch_buf.length := by omega
  have hg1_eq : (g64 + 1#64).toNat = g64.toNat + 1 := by
    have : g64.toNat < 2 ^ 30 := by omega
    bv_omega
  sym =>
    fsteps_nogrp
    ftactic =>
      have hld_get : vsa.scratch_buf[g64.toNat + 1] = mw := by
        have := hmw
        rw [List.getElem?_eq_getElem hg1_lt] at this
        exact Option.some.inj this
      -- Join `_Js6`: `p54` = `nraw` (`r32 &&& ~~~1#32` or `r32`)
      refine wp_join_group
        (fun (p54 : Tup Val [i32]) m => ma = m ∧ p54.fst.toNat < 2 * ha.cur_vars.toNat)
        ?_ ?_
      · rintro _Js6 ⟨nraw0, ⟨⟩⟩ _ ⟨rfl, hnraw0_lt⟩
        -- Join `_Js7`: `p` = `ar`
        refine wp_join_group
          (fun (p : Tup Val [i32]) m => ma = m ∧ g64.toNat + 2 + p.fst.toNat ≤ g_len)
          ?_ ?_
        · rintro _Js7 ⟨ar, ⟨⟩⟩ _ ⟨rfl, har_le⟩
          -- Join `_Js8`: `(nraw, found, k)`
          refine wp_join_group
            (fun (p8 : Tup Val [i32, .bool, i32]) m =>
              ma = m ∧ p8.fst.toNat < 2 * ha.cur_vars.toNat) ?_ ?_
          · rintro _Js8 ⟨nraw, found, _k, ⟨⟩⟩ _ ⟨rfl, hnraw_lt⟩
            -- Join `_Js9`: `kDone`
            refine wp_join_group
              (fun (_p : Tup Val []) mb =>
                ∃ vsb,
                  vsb.scratch_buf.length = ha.scratch_cap.toNat ∧
                  vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                  vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? ∧
                  vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                  vsb.scratch_buf[ctrl_off.toNat + 10]? = vsa.scratch_buf[ctrl_off.toNat + 10]? ∧
                  vsb.scratch_buf[ctrl_off.toNat + 11]? = vsa.scratch_buf[ctrl_off.toNat + 11]? ∧
                  (∀ a, a ≠ .scratch_buf → vsb.get a = vsa.get a) ∧
                  ArrLensOk ha congEvalGateArrs vsb ∧
                  CongDenseCore F0 F_cur ha vsb ∧
                  CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf g_len 0 ∧
                  CongCtrlLayout ha vsb.scratch_buf g_len ctrl_off.toNat
                    occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
                  CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf
                    vsb.scratch_buf g_len ht_off ht_sz ∧
                  WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                    vsb.scratch_buf nxt32 rest ∧
                  EvHeap ha hp vsb R mb)
              ?_ ?_
            · rintro _Js9 ⟨⟩ mb ⟨vsb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
              exact hkDone vsb mb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
            · intro Js9 hJ9
              have hskip : ∀ mb, ma = mb →
                  ∃ vsb,
                    vsb.scratch_buf.length = ha.scratch_cap.toNat ∧
                    vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
                    vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]? ∧
                    vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
                    vsb.scratch_buf[ctrl_off.toNat + 10]? = vsa.scratch_buf[ctrl_off.toNat + 10]? ∧
                    vsb.scratch_buf[ctrl_off.toNat + 11]? = vsa.scratch_buf[ctrl_off.toNat + 11]? ∧
                    (∀ a, a ≠ .scratch_buf → vsb.get a = vsa.get a) ∧
                    ArrLensOk ha congEvalGateArrs vsb ∧
                    CongDenseCore F0 F_cur ha vsb ∧
                    CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf g_len 0 ∧
                    CongCtrlLayout ha vsb.scratch_buf g_len ctrl_off.toNat
                      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
                    CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsb.scratch_buf
                      vsb.scratch_buf g_len ht_off ht_sz ∧
                    WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                      vsb.scratch_buf nxt32 rest ∧
                    EvHeap ha hp vsb R mb := fun _ hmeq => by
                subst hmeq
                refine ⟨vsa, hscr_len, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, hca.arr_lens,
                  hca.core, hseqa, hlaya, hhta, ?_, hma_sav⟩
                rw [hnxt]; exact wlMergeBktOk_step_skip hbkt
              have hval_lt : nraw.toNat < vsa.values.length := by dsimp only at hnraw_lt; omega
              have hu1_lt : nd32.toNat + 1 < vsa.scratch_buf.length := by
                have := hu_off.2.1; omega
              have hu2_lt : nd32.toNat + 2 < vsa.scratch_buf.length := by
                have := hu_off.2.1; omega
              let bdst32 := nraw &&& (BitVec.ofNat 32 occ_bkt - 1#32)
              have hbdst_eq : bdst32.toNat = nraw.toNat % occ_bkt :=
                cong_and_sub1_u32_eq_mod hpow nraw
              have hbdst_and : nraw.toNat &&& (occ_bkt - 1) = bdst32.toNat := by
                have hob_nat : (BitVec.ofNat 32 occ_bkt).toNat = occ_bkt := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                dsimp only [bdst32]
                rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  rw [hob_nat]; exact ho_pos)), hob_nat]; rfl
              have hbdst_lt : bdst32.toNat < occ_bkt := by
                rw [hbdst_eq]; exact Nat.mod_lt _ ho_pos
              have htl_lt : tail_off + bdst32.toNat < vsa.scratch_buf.length := by omega
              sym =>
                fsteps_nogrp
                · ftactic =>
                    rename_i pk1 pk1_h _ _ m'2 pk2 pk2_h _ hm'
                    let scr1 := vsa.scratch_buf.set (nd32.toNat + 1) nraw
                    let scr2_n := scr1.set (nd32.toNat + 2) 4294967295#32
                    have hpk1 : pk1 = scr1 := by simpa using pk1_h
                    have hpk2 : pk2 = scr2_n := by simpa [hpk1] using pk2_h
                    have hlen1 : scr1.length = ha.scratch_cap.toNat := by simp [scr1, hscr_len]
                    have hne1 : ∀ idx, idx ≠ nd32.toNat + 1 → scr1[idx]? = vsa.scratch_buf[idx]? :=
                      fun idx h => List.getElem?_set_ne (Ne.symm h)
                    have hpre1 : ∀ idx < g_len, scr1[idx]? = vsa.scratch_buf[idx]? :=
                      fun idx hi => hne1 idx (by have := hu_off.1; omega)
                    have hlay1 : CongCtrlLayout ha scr1 g_len ctrl_off.toNat occ_bkt bkt_off
                        tail_off inq_off q_off ht_off ht_sz :=
                      wl_ctrl_same_of_agree hlaya (by simp [scr1])
                        (fun idx hidx => hne1 idx (by have := hu_off.2.1; omega))
                    have hseq1 : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat
                        scr1 g_len 0 :=
                      congGateSeqOk_frame_slice (fun idx _ hi => hpre1 idx hi) hseqa
                    have hht1 : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat
                        scr1 scr1 g_len ht_off ht_sz := fun k hk => by
                      rw [hne1 (ht_off + k) (by have := hu_off.2.1; omega)]
                      rcases hhta k hk with he | ht | ⟨hg, hin⟩
                      · exact Or.inl he
                      · exact Or.inr (Or.inl ht)
                      · exact Or.inr (Or.inr ⟨congGateAt_frame hpre1 hg,
                          congGateInSeq_frame hpre1 hin⟩)
                    have hbkt1 : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                        scr1 (BitVec.ofNat 32 nd32.toNat) (nd32.toNat :: rest) := by
                      rw [BitVec.ofNat_toNat]
                      exact wlMergeBktOk_set_nlit hu_off (by omega) (by omega) hbkt
                    have hnxt1 : nxt32 = scr1[nd32.toNat + 2]?.getD 4294967295#32 := by
                      rw [hne1 (nd32.toNat + 2) (by omega)]; exact hnxt
                    have hre := wlMergeBktOk_reappend hsc_lt hlay1 hlen1 hseq1 hht1 hbkt1
                      hbdst_lt hnxt1
                    let pt := scr1[tail_off + bdst32.toNat]?.getD 4294967295#32
                    let scr_mid :=
                      if pt = 4294967295#32 then
                        scr2_n.set (bkt_off + bdst32.toNat) nd32
                      else
                        scr2_n.set (pt.toNat + 2) nd32
                    let scr_fin := scr_mid.set (tail_off + bdst32.toNat) nd32
                    have htl_lt_2 : tail_off + bdst32.toNat < scr2_n.length := by
                      simp [scr2_n, hlen1]; omega
                    have hpt_get : scr2_n[tail_off + bdst32.toNat]'htl_lt_2 = pt := by
                      dsimp only [scr2_n, pt]
                      have hne : (scr1.set (nd32.toNat + 2) 4294967295#32)[
                          tail_off + bdst32.toNat]? = scr1[tail_off + bdst32.toNat]? :=
                        List.getElem?_set_ne (by have := hu_off.2.1; omega)
                      rw [List.getElem?_eq_getElem htl_lt_2] at hne
                      rw [← hne, Option.getD_some]
                    have hmid_len : scr_mid.length = ha.scratch_cap.toNat := by
                      dsimp only [scr_mid]; split <;> simp [scr2_n, hlen1]
                    -- Inner join `_Js9_in`
                    refine wp_join_group
                      (fun (_p64 : Tup Val []) m_in =>
                        (Eq (ha.At hp) ⋆ array (t := i32) ha.scratch_buf scr_mid ⋆
                          array (t := i8) ha.values vsa.values ⋆
                          array (t := i32) ha.trail vsa.trail ⋆
                          (ArrSet ha (congEvalGateArrs.filter
                            (· ∉ [.scratch_buf, .values, .trail])) vsa ⋆ R)) m_in)
                      ?_ ?_
                    · rintro _Js9_in ⟨⟩ m_in hm_in
                      have htl_lt_m : tail_off + bdst32.toNat < scr_mid.length := by omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i m_f pkf pkf_h _ hm_f
                          have hpkf : pkf = scr_fin := by
                            simpa [hctrl_a.2.2.2.2.1, hbdst_and] using pkf_h
                          have hfin_eq : scr_fin =
                              (if pt = 0xFFFFFFFF#32 then
                                scr2_n.set (bkt_off + bdst32.toNat) (BitVec.ofNat 32 nd32.toNat)
                              else
                                scr2_n.set (pt.toNat + 2) (BitVec.ofNat 32 nd32.toNat)).set
                                (tail_off + bdst32.toNat) (BitVec.ofNat 32 nd32.toNat) := by
                            simp only [scr_fin, scr_mid, BitVec.ofNat_toNat]; rfl
                          have hpack : EvHeap ha hp (vsa.set .scratch_buf scr_fin) R m_f := by
                            apply wl_pack_scr_vals_trl
                            rw [hpkf] at hm_f; framecalc using hm_f
                          have hres_self : ha.set_res_sz ha.res_sz = ha := by cases ha; rfl
                          have hc_f : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0
                              (vsa.set .scratch_buf scr_fin) := by
                            have := wl_mrg_coreState_set_scr_res (rs' := ha.res_sz) hca
                              (hfin_eq ▸ hre.2.1)
                            rwa [hres_self] at this
                          have hsb_f : (vsa.set .scratch_buf scr_fin).scratch_buf = scr_fin :=
                            ArrVals.get_set_self vsa .scratch_buf scr_fin
                          have hne_ctrl : ∀ j, j ≤ 11 →
                              scr_fin[ctrl_off.toNat + j]? = vsa.scratch_buf[ctrl_off.toNat + j]? :=
                            fun j hj => by
                              dsimp only [scr_fin, scr_mid, scr2_n, scr1]
                              rw [List.getElem?_set_ne (by omega)]
                              split
                              · rw [List.getElem?_set_ne (by omega),
                                  List.getElem?_set_ne (by have := hu_off.2.1; omega),
                                  List.getElem?_set_ne (by have := hu_off.2.1; omega)]
                              · rename_i hpt_ne
                                have hpo : CongOccNodeOff g_len occ_end pt.toNat := hre.1 hpt_ne
                                rw [List.getElem?_set_ne (by have := hpo.2.1; omega),
                                  List.getElem?_set_ne (by have := hu_off.2.1; omega),
                                  List.getElem?_set_ne (by have := hu_off.2.1; omega)]
                          exact ⟨vsa.set .scratch_buf scr_fin,
                            by rw [hsb_f, hfin_eq]; exact hre.2.1,
                            by rw [hsb_f]; exact hne_ctrl 4 (by decide),
                            by rw [hsb_f]; exact hne_ctrl 5 (by decide),
                            by rw [hsb_f]; exact hne_ctrl 8 (by decide),
                            by rw [hsb_f]; exact hne_ctrl 10 (by decide),
                            by rw [hsb_f]; exact hne_ctrl 11 (by decide),
                            fun a ha_ne => ArrVals.get_set_ne vsa ha_ne scr_fin,
                            hc_f.arr_lens, hc_f.core,
                            by rw [hsb_f, hfin_eq]; exact hre.2.2.2.1,
                            by rw [hsb_f, hfin_eq]; exact hre.2.2.1,
                            by rw [hsb_f, hfin_eq]; exact hre.2.2.2.2.1,
                            by rw [hsb_f, hfin_eq]; exact hre.2.2.2.2.2,
                            hpack⟩
                    · intro Js_in hJ_in
                      have hbkt_lt_2 : bkt_off + bdst32.toNat < scr2_n.length := by
                        simp [scr2_n, hlen1]; omega
                      rw [hpk2] at hm'
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            rename_i pkm pkm_h _ hm_m
                            have hpt_t : pt = 4294967295#32 := by
                              rw [← hpt_get]
                              simpa [scr2_n, scr1, hbdst_and] using hc
                            have hpkm : pkm = scr_mid := by
                              dsimp only [scr_mid]; simp only [hpt_t, ↓reduceIte]
                              simpa [hctrl_a.2.2.2.1, hbdst_and] using pkm_h
                            rw [hpkm] at hm_m; framecalc using hm_m
                        · ftactic =>
                            have hpt_f : pt ≠ 4294967295#32 := by
                              rw [← hpt_get]
                              simpa [scr2_n, scr1, hbdst_and] using hc
                            have hpo : CongOccNodeOff g_len occ_end pt.toNat := hre.1 hpt_f
                            have hpt2_lt : pt.toNat + 2 < scr2_n.length := by
                              have := hpo.2.1; simp [scr2_n, hlen1]; omega
                            have hld_is_pt : scr2_n[tail_off + (nraw.toNat &&& occ_bkt - 1)]'(by
                                rw [hbdst_and]; exact htl_lt_2) = pt := by
                              simpa [hbdst_and] using hpt_get
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                rename_i pkm pkm_h _ hm_m
                                have hpkm : pkm = scr_mid := by
                                  dsimp only [scr_mid]; simp only [hpt_f, ↓reduceIte]
                                  simpa [scr2_n, scr1, hbdst_and, hpt_get] using pkm_h
                                rw [hpkm] at hm_m; framecalc using hm_m
                · ftactic => exact hskip _ rfl
                · ftactic => exact hskip _ rfl
          · intro Js8_j hJ8_j
            -- Scan loop `Js8`
            refine wp_loop_inv
              (fun (p55 : Tup Val [i32]) m => ma = m ∧ p55.fst.toNat ≤ ar.toNat)
              (fun p55 _ => ar.toNat - p55.fst.toNat)
              ?_ ?_
            · intro Js8_l hJ8_l
              sym =>
                fsteps_nogrp
                ftactic => exact ⟨rfl, Nat.zero_le _⟩
            · rintro Js8_l ⟨k, ⟨⟩⟩ _ ⟨rfl, hk_le⟩ hstep8
              dsimp only at har_le
              have har_ub : ar.toNat < 2 ^ 30 := by rw [hscap_eq] at hctrl_lt; omega
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, hnraw0_lt⟩
                · ftactic => exact ⟨rfl, hnraw0_lt⟩
                · ftactic =>
                    rename_i h_k _
                    have hk_lt : k.toNat < ar.toNat := by simpa using h_k
                    have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                    have hxor_lt : (nraw0 ^^^ 1#32).toNat < 2 * ha.cur_vars.toNat := by
                      dsimp only at hnraw0_lt
                      rw [cg_bv32_xor1_eq_litNeg, litNeg_eq]; split <;> omega
                    refine wp_join0 (fun m => ma = m)
                      (fun _ _ hmeq => by
                        subst hmeq
                        sym =>
                          fsteps_nogrp
                          · ftactic => omega
                          · ftactic => exact ⟨rfl, by omega⟩)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact ⟨rfl, hxor_lt⟩
                          · ftactic => rfl
                          · ftactic => rfl)
                · ftactic => exact ⟨rfl, hnraw0_lt⟩
        · intro Js7 hJ7
          sym =>
            fsteps_nogrp
            · ftactic =>
                have htag3 : mw >>> 28#32 = 3#32 := by simpa [hld_get] using hc
                have har3 := congGateArity_of_eq3 htag3
                exact ⟨rfl, by
                  have hmw_and : (vsa.scratch_buf[g64.toNat + 1] &&& 67108863).toNat =
                      congGateArity mw := by rw [hld_get]; exact har3.symm
                  omega⟩
            · ftactic =>
                have htagn3 : mw >>> 28#32 ≠ 3#32 := by simpa [hld_get] using hc
                have harn3 := congGateArity_of_ne3 htagn3
                exact ⟨rfl, by
                  have hmw_and : (vsa.scratch_buf[g64.toNat + 1] &&& 255).toNat =
                      congGateArity mw := by rw [hld_get]; exact harn3.symm
                  omega⟩
      · intro Js6 hJ6
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, wl_mrg_bv32_and_not1_lt hr_lt⟩
          · ftactic => exact ⟨rfl, hr_lt⟩

/-! ## 4. Occurrence Bucket Traversal Helpers & Loop (`wl_mrg_bktLoopExpr` / `_wp`) -/

/-- QBE IR subexpression for re-appending a stale bucket node (`ld2 ≠ litP32`) inside
`wl_mrg_bktLoopExpr`. -/
@[expose] public def wl_mrg_bktStaleExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr bktOff64 tailOff64 : V i64) (bkt32 nd32 : V i32)
    (kNext : Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.zext 32 64, (.var nd32, ())⟩ fun p =>
  .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
  .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
  .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
  .store (t := i32) (.imm 4294967295) (.var p.fst)
    (.let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
     .let_ ⟨.add i64, (.var tailOff64, (.var p.fst, ()))⟩ fun p =>
     .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
     .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
     .load i32 (.var p.fst) fun ld3 =>
     .group (fun _Js6 =>
       .cons (fun (_p : Tup V []) =>
         .let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
         .let_ ⟨.add i64, (.var tailOff64, (.var p.fst, ()))⟩ fun p =>
         .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
         .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
         .store (.var nd32) (.var p.fst) kNext)
       .nil) fun Js =>
     .let_ ⟨.cmp .eq i32 .bool rfl, (.var ld3, (.imm 4294967295, ()))⟩ fun p =>
     .jnz (.var p.fst)
       (.let_ ⟨.zext 32 64, (.var bkt32, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var bktOff64, (.var p.fst, ()))⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
        .store (.var nd32) (.var p.fst) (.jump Js.fst ()))
       (.let_ ⟨.zext 32 64, (.var ld3, ())⟩ fun p =>
        .let_ ⟨.add i64, (.var p.fst, (.imm 2, ()))⟩ fun p =>
        .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
        .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
        .store (.var nd32) (.var p.fst) (.jump Js.fst ())))

/-- WP lemma for `wl_mrg_bktStaleExpr`. -/
public theorem wl_mrg_bktStale_wp (Γ : Env)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals}
    {hp ctrl_off : BitVec 64} {bkt32 nd nxt32 : BitVec 32} {rest : List Nat}
    {mb : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kNext : Expr Val Cont [i64]}
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (hbkt_lt : bkt32.toNat < occ_bkt)
    (hcb : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb)
    (hclrb : CongLitMarksClear hb.max_vars.toNat vsb.lit_mark)
    (hseqb : CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len 0)
    (hlayb : CongCtrlLayout hb vsb.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hhtb : CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
      vsb.scratch_buf g_len ht_off ht_sz)
    (hbktb : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsb.scratch_buf nd (nd.toNat :: rest))
    (hnxt_eq : nxt32 = vsb.scratch_buf[nd.toNat + 2]?.getD 4294967295#32)
    (hmb : EvHeap hb hp vsb R mb)
    (hkNext : ∀ (vsc : ArrVals) (mc : Mem 64),
      vsc.scratch_buf[ctrl_off.toNat + 4]? = vsb.scratch_buf[ctrl_off.toNat + 4]? →
      vsc.scratch_buf[ctrl_off.toNat + 5]? = vsb.scratch_buf[ctrl_off.toNat + 5]? →
      vsc.scratch_buf[ctrl_off.toNat + 8]? = vsb.scratch_buf[ctrl_off.toNat + 8]? →
      vsc.scratch_buf[ctrl_off.toNat + 10]? = vsb.scratch_buf[ctrl_off.toNat + 10]? →
      vsc.scratch_buf[ctrl_off.toNat + 11]? = vsb.scratch_buf[ctrl_off.toNat + 11]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsc →
      CongLitMarksClear hb.max_vars.toNat vsc.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsc.scratch_buf g_len 0 →
      CongCtrlLayout hb vsc.scratch_buf g_len ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsc.scratch_buf
        vsc.scratch_buf g_len ht_off ht_sz →
      WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vsc.scratch_buf nxt32 rest →
      EvHeap hb hp vsc R mc → wp Γ Q X kNext mc) :
    wp Γ Q X (wl_mrg_bktStaleExpr h0.scratch_buf (BitVec.ofNat 64 bkt_off)
      (BitVec.ofNat 64 tail_off) bkt32 nd kNext) mb := by
  have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
  have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
  have hctrl_lt_b : ctrl_off.toNat < hb.scratch_cap.toNat := by rw [← hscap_eq]; exact hctrl_lt
  have hsc_lt : hb.scratch_cap.toNat < dimacsBound := hcb.core.caps.scratch_cap_lt
  have hsc_lt_n : hb.scratch_cap.toNat < 2 ^ 30 := by unfold dimacsBound at hsc_lt; omega
  have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
    hcb.arr_lens .scratch_buf (by decide)
  have hctrl_b := wl_ctrl_eqs hsc_lt hscr_len hlayb
  have hlayb_u := hlayb
  rcases hlayb_u with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho_pos, ho_max, hpow,
    _, hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  have hu_off : CongOccNodeOff g_len occ_end nd.toNat := hbktb.2.2.2.2.1 nd.toNat (by simp)
  have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbktb.2.1
  have hu2_lt : nd.toNat + 2 < vsb.scratch_buf.length := by have := hu_off.2.1; omega
  have hre := wlMergeBktOk_reappend hsc_lt hlayb hscr_len hseqb hhtb
    (by rw [BitVec.ofNat_toNat]; exact hbktb) hbkt_lt hnxt_eq
  let scr1 := vsb.scratch_buf.set (nd.toNat + 2) 4294967295#32
  let pt := vsb.scratch_buf[tail_off + bkt32.toNat]?.getD 4294967295#32
  let scr_mid :=
    if pt = 4294967295#32 then scr1.set (bkt_off + bkt32.toNat) nd else scr1.set (pt.toNat + 2) nd
  let scr_fin := scr_mid.set (tail_off + bkt32.toNat) nd
  have htl_lt_1 : tail_off + bkt32.toNat < scr1.length := by simp [scr1, hscr_len]; omega
  have hpt_get : scr1[tail_off + bkt32.toNat]'htl_lt_1 = pt := by
    dsimp only [scr1, pt]
    have hne : (vsb.scratch_buf.set (nd.toNat + 2) 4294967295#32)[tail_off + bkt32.toNat]? =
        vsb.scratch_buf[tail_off + bkt32.toNat]? :=
      List.getElem?_set_ne (by have := hu_off.2.1; omega)
    rw [List.getElem?_eq_getElem htl_lt_1] at hne
    rw [← hne, Option.getD_some]
  have hmid_len : scr_mid.length = hb.scratch_cap.toNat := by
    dsimp only [scr_mid]; split <;> simp [scr1, hscr_len]
  have hmb_c := wl_carve_scr hmb
  clear hmb
  rw [hscr_ptr]
  unfold wl_mrg_bktStaleExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i pk1 pk1_h _ hm1
      have hpk1 : pk1 = scr1 := by simpa using pk1_h
      refine wp_join_group
        (fun (_p : Tup Val []) m_in =>
          (Eq (hb.At hp) ⋆ array (t := i32) hb.scratch_buf scr_mid ⋆
            (ArrSet hb (congEvalGateArrs.filter (· ≠ .scratch_buf)) vsb ⋆ R)) m_in)
        ?_ ?_
      · rintro _Js6 ⟨⟩ m_in hm_in
        have htl_lt_m : tail_off + bkt32.toNat < scr_mid.length := by omega
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m_f pkf pkf_h _ hm_f
            have hpkf : pkf = scr_fin := by simpa [hctrl_b.2.2.2.2.1] using pkf_h
            have hfin_eq : scr_fin =
                (if pt = 0xFFFFFFFF#32 then
                  scr1.set (bkt_off + bkt32.toNat) (BitVec.ofNat 32 nd.toNat)
                else
                  scr1.set (pt.toNat + 2) (BitVec.ofNat 32 nd.toNat)).set
                  (tail_off + bkt32.toNat) (BitVec.ofNat 32 nd.toNat) := by
              simp only [scr_fin, scr_mid, BitVec.ofNat_toNat]; rfl
            have hres_self : hb.set_res_sz hb.res_sz = hb := by cases hb; rfl
            have hpack : EvHeap hb hp (vsb.set .scratch_buf scr_fin) R m_f := by
              have hp : EvHeap (hb.set_res_sz hb.res_sz) hp
                  (vsb.set .scratch_buf scr_fin) R m_f := by
                apply wl_pack_set_scr (rs' := hb.res_sz)
                rw [hres_self]; rw [hpkf] at hm_f; framecalc using hm_f
              rwa [hres_self] at hp
            have hcb_f : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0
                (vsb.set .scratch_buf scr_fin) := by
              have := wl_mrg_coreState_set_scr_res (rs' := hb.res_sz) hcb (hfin_eq ▸ hre.2.1)
              rwa [hres_self] at this
            have hsb_f : (vsb.set .scratch_buf scr_fin).scratch_buf = scr_fin :=
              ArrVals.get_set_self vsb .scratch_buf scr_fin
            have hne_ctrl : ∀ j, j ≤ 11 →
                scr_fin[ctrl_off.toNat + j]? = vsb.scratch_buf[ctrl_off.toNat + j]? :=
              fun j hj => by
                dsimp only [scr_fin, scr_mid, scr1]
                rw [List.getElem?_set_ne (by omega)]
                split
                · rw [List.getElem?_set_ne (by omega),
                    List.getElem?_set_ne (by have := hu_off.2.1; omega)]
                · rename_i hpt_ne
                  have hpo : CongOccNodeOff g_len occ_end pt.toNat := hre.1 hpt_ne
                  rw [List.getElem?_set_ne (by have := hpo.2.1; omega),
                    List.getElem?_set_ne (by have := hu_off.2.1; omega)]
            exact hkNext (vsb.set .scratch_buf scr_fin) m_f
              (by rw [hsb_f]; exact hne_ctrl 4 (by decide))
              (by rw [hsb_f]; exact hne_ctrl 5 (by decide))
              (by rw [hsb_f]; exact hne_ctrl 8 (by decide))
              (by rw [hsb_f]; exact hne_ctrl 10 (by decide))
              (by rw [hsb_f]; exact hne_ctrl 11 (by decide))
              hcb_f
              (by rw [show (vsb.set .scratch_buf scr_fin).lit_mark = vsb.lit_mark from
                  ArrVals.get_set_ne (a := .scratch_buf) (b := .lit_mark) vsb (by decide) scr_fin]
                  exact hclrb)
              (by rw [hsb_f, hfin_eq]; exact hre.2.2.2.1)
              (by rw [hsb_f, hfin_eq]; exact hre.2.2.1)
              (by rw [hsb_f, hfin_eq]; exact hre.2.2.2.2.1)
              (by rw [hsb_f, hfin_eq]; exact hre.2.2.2.2.2)
              hpack
      · intro Js_in hJ_in
        have hbkt_lt_1 : bkt_off + bkt32.toNat < scr1.length := by simp [scr1, hscr_len]; omega
        rw [hpk1] at hm1
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i pkm pkm_h _ hm_m
              have hpt_t : pt = 4294967295#32 := by
                rw [← hpt_get]
                simpa [scr1, hctrl_b.2.2.2.2.1] using hc
              have hpkm : pkm = scr_mid := by
                dsimp only [scr_mid]; simp only [hpt_t, ↓reduceIte]
                simpa [hctrl_b.2.2.2.1] using pkm_h
              rw [hpkm] at hm_m; framecalc using hm_m
          · ftactic =>
              have hpt_f : pt ≠ 4294967295#32 := by
                rw [← hpt_get]
                simpa [scr1, hctrl_b.2.2.2.2.1] using hc
              have hpo : CongOccNodeOff g_len occ_end pt.toNat := hre.1 hpt_f
              have hpt2_lt : pt.toNat + 2 < scr1.length := by
                have := hpo.2.1; simp [scr1, hscr_len]; omega
              have hld_is_pt : scr1[tail_off + bkt32.toNat]'htl_lt_1 = pt := hpt_get
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i pkm pkm_h _ hm_m
                  have hpkm : pkm = scr_mid := by
                    dsimp only [scr_mid]; simp only [hpt_f, ↓reduceIte]
                    simpa [scr1, hctrl_b.2.2.2.2.1, hpt_get] using pkm_h
                  rw [hpkm] at hm_m; framecalc using hm_m

/-- QBE IR subexpression for `eval_gate` + optional reappend inside `wl_mrg_bktLoopExpr`. -/
@[expose] public def wl_mrg_bktEvalExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr valPtr g64 htOffBv htSz ctrlOff bktOff64 tailOff64 : V i64)
    (occBkt32 nd32 r32 ep : V i32) (isUnit : V .bool) (tk : V i64)
    (kNext : V i64 → Expr V L [i64]) : Expr V L [i64] :=
  .let_ ⟨.add i64, (.var tk, (.imm 2, ()))⟩ fun p51 =>
  .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
    "kissat_congruence_eval_gate"
    (.var hp, (.var g64, (.var htOffBv, (.var htSz, (.var ep, (.var ctrlOff, ()))))))
    fun p =>
  .let_ ⟨.and i64, (.var p.fst, (.imm 2, ()))⟩ fun p52 =>
  .let_ ⟨.cmp .ne i64 .bool rfl, (.var p52.fst, (.imm 0, ()))⟩ fun p53 =>
  .jnz (.var p53.fst)
    (.ret (.imm 20, ()))
    (.group (fun _Js6 =>
       .cons (fun (_p : Tup V []) => kNext p51.fst) .nil) fun Js =>
     .let_ ⟨.and i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
     .let_ ⟨.cmp .ne i64 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
     .jnz (.var p.fst)
       (.jnz (.var isUnit)
          (.jump Js.fst ())
          (wl_mrg_reappendExpr scrPtr valPtr g64 bktOff64 tailOff64
            occBkt32 nd32 r32 (.jump Js.fst ())))
       (.jump Js.fst ()))

/-- WP lemma for `wl_mrg_bktEvalExpr`. -/
public theorem wl_mrg_bktEval_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 hb : FullHdr} {vs0 vsb : ArrVals}
    {hp ctrl_off tk : BitVec 64} {g32 nd nxt32 r32 ep : BitVec 32} {is_unit : Bool}
    {rest : List Nat} {mb : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kNext : Val i64 → Expr Val Cont [i64]}
    (hg_le : g_len ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz) (hht_ub : ht_sz < 2 ^ 30)
    (hht_ge : g_len ≤ ht_off) (hht_hi : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (hr_lt : r32.toNat < 2 * hb.cur_vars.toNat)
    (hg_lt : g32.toNat < g_len)
    (hg_in : CongGateInSeq vsb.scratch_buf g_len g32.toNat 0)
    (hmode : let mode := vsb.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vsb.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
        dst.toNat < 2 * hb.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat)
    (hcb : CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb)
    (hclrb : CongLitMarksClear hb.max_vars.toNat vsb.lit_mark)
    (hseqb : CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len 0)
    (hlayb : CongCtrlLayout hb vsb.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hhtb : CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
      vsb.scratch_buf g_len ht_off ht_sz)
    (hbktb : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsb.scratch_buf nd (nd.toNat :: rest))
    (hnxt_eq : nxt32 = vsb.scratch_buf[nd.toNat + 2]?.getD 4294967295#32)
    (hmb : EvHeap hb hp vsb R mb)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkNext : ∀ (hc_e : FullHdr) (vs_j : ArrVals) (m_j : Mem 64),
      vs_j.scratch_buf[ctrl_off.toNat + 4]? = vsb.scratch_buf[ctrl_off.toNat + 4]? →
      vs_j.scratch_buf[ctrl_off.toNat + 8]? = vsb.scratch_buf[ctrl_off.toNat + 8]? →
      vs_j.scratch_buf[ctrl_off.toNat + 10]? = vsb.scratch_buf[ctrl_off.toNat + 10]? →
      vs_j.scratch_buf[ctrl_off.toNat + 11]? = vsb.scratch_buf[ctrl_off.toNat + 11]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hc_e vs0 vs_j →
      CongLitMarksClear hc_e.max_vars.toNat vs_j.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hc_e.cur_vars.toNat vs_j.scratch_buf g_len 0 →
      CongCtrlLayout hc_e vs_j.scratch_buf g_len ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz →
      CongHtInv congAndArityMax F_cur hc_e.cur_vars.toNat vs_j.scratch_buf
        vs_j.scratch_buf g_len ht_off ht_sz →
      WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs_j.scratch_buf nxt32 rest →
      EvHeap hc_e hp vs_j R m_j → wp Γ Q X (kNext (tk + 2#64)) m_j) :
    wp Γ Q X (wl_mrg_bktEvalExpr hp h0.scratch_buf h0.values (BitVec.setWidth 64 g32)
      (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 ht_sz) ctrl_off
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 32 occ_bkt) nd r32 ep is_unit tk kNext) mb := by
  have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
  have hctrl_lt_b : ctrl_off.toNat < hb.scratch_cap.toNat := by rw [← hscap_eq]; exact hctrl_lt
  have hsc_lt : hb.scratch_cap.toNat < dimacsBound := hcb.core.caps.scratch_cap_lt
  have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
    hcb.arr_lens .scratch_buf (by decide)
  have hctrl_b := wl_ctrl_eqs hsc_lt hscr_len hlayb
  have hlayb_u := hlayb
  rcases hlayb_u with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hcq, hqi, hit, htb, hbh, hhc, _, _, _⟩
  have hu_off : CongOccNodeOff g_len occ_end nd.toNat := hbktb.2.2.2.2.1 nd.toNat (by simp)
  have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbktb.2.1
  have hgat := congGateSeqOk_at_of_inSeq hseqb hg_in
  have hgat_end : g32.toNat + 2 + congGateStride (vsb.scratch_buf[g32.toNat + 1]?.getD 0#32) ≤
      g_len := congGateAt_end_le hgat
  have hgev_eq : (BitVec.setWidth 64 g32).toNat = g32.toNat := wl_zext32_toNat g32
  have hht_o_eq : (BitVec.ofNat 64 ht_off).toNat = ht_off := hctrl_b.2.1
  have hht_s_eq : (BitVec.ofNat 64 ht_sz).toNat = ht_sz := hctrl_b.2.2.1
  unfold wl_mrg_bktEvalExpr
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEval
      refine ⟨congAndArityMax, F0, F_cur, hb, vsb, vsb.scratch_buf,
        g_len, occ_bkt, bkt_off, tail_off, inq_off, q_off, R,
        Nat.le_refl _, hcb.arr_lens, hcb.core, hclrb, hcb.repr_inv,
        by rw [hht_s_eq]; exact hht_pos,
        by rw [hht_s_eq]; exact hht_ub,
        by rw [hgev_eq]; exact hg_lt,
        by rw [hht_o_eq]; exact hht_ge,
        by rw [hht_o_eq, hht_s_eq, ← hscap_eq]; exact hht_hi,
        fun _ _ => rfl,
        by rw [hgev_eq]; exact hgat,
        hseqb,
        by rw [hgev_eq]; exact hg_in,
        by rw [hht_o_eq, hht_s_eq]; exact hhtb,
        by rw [hht_o_eq, hht_s_eq]; exact hlayb,
        hmode, hmb, ?_⟩
      intro er hc_e vsc mc hcfg' har' hdc' hclr' hcv' hfu' hal' htl' hmcl' hexl'
        hdell' hd' haref' hrep' stride0 hpre' hseq' hstr' har'_le hht' hlay'
        ⟨hfc4, hfc8, _, hfm10, hfm11, hfr'⟩ hunsat hgu' hm'
      have hhdr' : UnitHdrFrame hb hc_e :=
        ⟨hcfg', hcv', hfu', hal', htl', hmcl', hexl', hdell', hd'⟩
      have hcc : CongCoreState F0 F_cur congEvalGateArrs h0 hc_e vs0 vsc :=
        ⟨har', hdc', hcb.hdr.trans hhdr', haref'.trans hcb.arena_refs, hrep',
          hgu'.trans hcb.glue_used23_eq⟩
      rw [hht_o_eq, hht_s_eq] at hht' hlay'
      rw [hht_o_eq] at hfr'
      have hpre_g : ∀ idx < g_len,
          (idx < g32.toNat ∨
            g32.toNat + 2 + congGateStride (vsb.scratch_buf[g32.toNat + 1]?.getD 0#32) ≤ idx) →
          vsc.scratch_buf[idx]? = vsb.scratch_buf[idx]? := by
        intro idx hi hdis
        have := hpre' idx hi (by rw [hgev_eq]; exact hdis)
        exact this
      have hstr_g : congGateStride (vsc.scratch_buf[g32.toNat + 1]?.getD 0#32) =
          congGateStride (vsb.scratch_buf[g32.toNat + 1]?.getD 0#32) := by
        have hstr0 : stride0 = congGateStride (vsb.scratch_buf[g32.toNat + 1]?.getD 0#32) := by
          dsimp only [stride0]; rw [hgev_eq]
        simpa [hgev_eq, hstr0] using hstr'
      have hfr_g : ∀ idx < hb.scratch_cap.toNat, idx < ht_off →
          (idx < g32.toNat ∨
            g32.toNat + 2 + congGateStride (vsb.scratch_buf[g32.toNat + 1]?.getD 0#32) ≤ idx) →
          idx ≠ ctrl_off.toNat + 5 →
          ¬ (q_off ≤ idx ∧ idx < q_off + occ_bkt) →
          ¬ (inq_off ≤ idx ∧ idx < inq_off + congInqWords hb.cur_vars.toNat) →
          vsc.scratch_buf[idx]? = vsb.scratch_buf[idx]? := by
        intro idx hi1 hi2 hdis h5 hq hinq
        exact hfr' idx hi1 hi2 (by rw [hgev_eq]; exact hdis) h5 hq hinq
      have hbkt_c : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsc.scratch_buf nd (nd.toNat :: rest) :=
        wlMergeBktOk_of_ev_frame hbktb hlayb hseqb hg_in hpre_g hstr_g hfr_g
      have hnxt_c : nxt32 = vsc.scratch_buf[nd.toNat + 2]?.getD 4294967295#32 := by
        have hke := hfr_g (nd.toNat + 2) (by have := hu_off.2.1; omega)
          (by have := hu_off.2.1; omega)
          (Or.inr (by have := hu_off.1; omega))
          (by have := hu_off.2.1; omega)
          (by have := hu_off.2.1; omega)
          (by have := hu_off.2.1; omega)
        rw [hke]; exact hnxt_eq
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hUnsatRet hc_e vsc mc hcc hclr' (hunsat (by simpa using hc)) hm'
        · ftactic =>
            refine wp_join_group
              (fun (_p : Tup Val []) m_j =>
                ∃ vs_j,
                  vs_j.scratch_buf[ctrl_off.toNat + 4]? = vsb.scratch_buf[ctrl_off.toNat + 4]? ∧
                  vs_j.scratch_buf[ctrl_off.toNat + 8]? = vsb.scratch_buf[ctrl_off.toNat + 8]? ∧
                  vs_j.scratch_buf[ctrl_off.toNat + 10]? = vsb.scratch_buf[ctrl_off.toNat + 10]? ∧
                  vs_j.scratch_buf[ctrl_off.toNat + 11]? = vsb.scratch_buf[ctrl_off.toNat + 11]? ∧
                  CongCoreState F0 F_cur congEvalGateArrs h0 hc_e vs0 vs_j ∧
                  CongLitMarksClear hc_e.max_vars.toNat vs_j.lit_mark ∧
                  CongGateSeqOk congAndArityMax F_cur hc_e.cur_vars.toNat vs_j.scratch_buf g_len 0 ∧
                  CongCtrlLayout hc_e vs_j.scratch_buf g_len ctrl_off.toNat
                    occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
                  CongHtInv congAndArityMax F_cur hc_e.cur_vars.toNat vs_j.scratch_buf
                    vs_j.scratch_buf g_len ht_off ht_sz ∧
                  WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                    vs_j.scratch_buf nxt32 rest ∧
                  EvHeap hc_e hp vs_j R m_j)
              ?_ ?_
            · rintro _Js6 ⟨⟩ m_j ⟨vs_j, hj4, hj8, hj10, hj11, hcj, hclrj, hseqj,
                hlayj, hhtj, hbktj, hmj⟩
              exact hkNext hc_e vs_j m_j hj4 hj8 hj10 hj11 hcj hclrj hseqj hlayj hhtj hbktj hmj
            · intro Js_j hJ_j
              have hskip_e : ∀ m_j, mc = m_j →
                  ∃ vs_j,
                    vs_j.scratch_buf[ctrl_off.toNat + 4]? = vsb.scratch_buf[ctrl_off.toNat + 4]? ∧
                    vs_j.scratch_buf[ctrl_off.toNat + 8]? = vsb.scratch_buf[ctrl_off.toNat + 8]? ∧
                    vs_j.scratch_buf[ctrl_off.toNat + 10]? = vsb.scratch_buf[ctrl_off.toNat + 10]? ∧
                    vs_j.scratch_buf[ctrl_off.toNat + 11]? = vsb.scratch_buf[ctrl_off.toNat + 11]? ∧
                    CongCoreState F0 F_cur congEvalGateArrs h0 hc_e vs0 vs_j ∧
                    CongLitMarksClear hc_e.max_vars.toNat vs_j.lit_mark ∧
                    CongGateSeqOk congAndArityMax F_cur hc_e.cur_vars.toNat vs_j.scratch_buf
                      g_len 0 ∧
                    CongCtrlLayout hc_e vs_j.scratch_buf g_len ctrl_off.toNat
                      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
                    CongHtInv congAndArityMax F_cur hc_e.cur_vars.toNat vs_j.scratch_buf
                      vs_j.scratch_buf g_len ht_off ht_sz ∧
                    WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                      vs_j.scratch_buf nxt32 rest ∧
                    EvHeap hc_e hp vs_j R m_j := fun _ hmeq => by
                subst hmeq
                exact ⟨vsc, hfc4, hfc8, hfm10, hfm11, hcc, hclr', hseq', hlay', hht',
                  hnxt_c ▸ wlMergeBktOk_step_skip hbkt_c, hm'⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact hskip_e _ rfl
                · ftactic =>
                    have hr_lt_e : r32.toNat < 2 * hc_e.cur_vars.toNat := by
                      rw [hcv']; exact hr_lt
                    have hg_in_c : CongGateInSeq vsc.scratch_buf g_len
                        (BitVec.setWidth 64 g32).toNat 0 := by
                      rw [hgev_eq]
                      exact congGateInSeq_replace_gate hseqb hg_in hpre_g hstr_g hg_in
                    refine wl_mrg_reappend_wp Γ hg_le hctrl_lt hr_lt_e hg_in_c hcc
                      hclr' hseq' hlay' hht' hbkt_c hnxt_c hm' ?_
                    intro vsd md _ hd4 _ hd8 hd10 hd11 hne_d hlen_d hcore_d hseq_d
                      hlay_d hht_d hbkt_d hmd
                    have hcd : CongCoreState F0 F_cur congEvalGateArrs h0 hc_e vs0 vsd :=
                      ⟨hlen_d, hcore_d, hcc.hdr,
                        by rw [show vsd.arena = vsc.arena from hne_d .arena (by decide)]
                           exact hcc.arena_refs,
                        by rw [show vsd.repr = vsc.repr from hne_d .repr (by decide)]
                           exact hcc.repr_inv,
                        by rw [show vsd.glue_used = vsc.glue_used from hne_d .glue_used (by decide)]
                           exact hcc.glue_used23_eq⟩
                    have hclrd : CongLitMarksClear hc_e.max_vars.toNat vsd.lit_mark := by
                      rw [show vsd.lit_mark = vsc.lit_mark from hne_d .lit_mark (by decide)]
                      exact hclr'
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨vsd, hd4.trans hfc4, hd8.trans hfc8, hd10.trans hfm10,
                          hd11.trans hfm11, hcd, hclrd, hseq_d, hlay_d, hht_d, hbkt_d, hmd⟩
                · ftactic => exact hskip_e _ rfl

/-- QBE IR subexpression for the `while (nd != -1 && !h->inconsistent && ticks < tlim)` bucket
traversal loop (`G21`) inside `kissat_congruence_worklist_merge_body`. -/
@[expose] public def wl_mrg_bktLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp scrPtr valPtr ctrlOff tlim htOffBv htSz tkIn bktOff64 tailOff64 : V i64)
    (occBkt32 bkt32 litP32 r32 ep bktHead : V i32) (isUnit : V .bool)
    (kExit : Tup V [i64, i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (fun Js =>
    .cons (fun (p28 : Tup V [i64, i32]) =>
      .group (fun _Js5 =>
        .cons (fun (_p : Tup V []) => kExit p28) .nil) fun Js5 =>
      .let_ ⟨.cmp .ne i32 .bool rfl, (.var p28.snd.fst, (.imm 4294967295, ()))⟩ fun p29 =>
      .jnz (.var p29.fst)
        (.let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p30 =>
         .load i64 (.var p30.fst) fun ld =>
         .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p31 =>
         .jnz (.var p31.fst)
           (.let_ ⟨.cmp .ult i64 .bool rfl, (.var p28.fst, (.var tlim, ()))⟩ fun p32 =>
            .jnz (.var p32.fst)
              (.let_ ⟨.zext 32 64, (.var p28.snd.fst, ())⟩ fun p33 =>
               .let_ ⟨.mul i64, (.var p33.fst, (.imm 4, ()))⟩ fun p34 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p34.fst, ()))⟩ fun p35 =>
               .load i32 (.var p35.fst) fun ld =>
               .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun p36 =>
               .let_ ⟨.zext 32 64, (.var p28.snd.fst, ())⟩ fun p37 =>
               .let_ ⟨.add i64, (.var p37.fst, (.imm 2, ()))⟩ fun p38 =>
               .let_ ⟨.mul i64, (.var p38.fst, (.imm 4, ()))⟩ fun p39 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p39.fst, ()))⟩ fun p40 =>
               .load i32 (.var p40.fst) fun ld =>
               .let_ ⟨.add i64, (.var p36.fst, (.imm 1, ()))⟩ fun p41 =>
               .let_ ⟨.mul i64, (.var p41.fst, (.imm 4, ()))⟩ fun p42 =>
               .let_ ⟨.add i64, (.var scrPtr, (.var p42.fst, ()))⟩ fun p43 =>
               .load i32 (.var p43.fst) fun ld1 =>
               .let_ ⟨.and i32, (.var ld1, (.imm 67108864, ()))⟩ fun p44 =>
               .let_ ⟨.cmp .ne i32 .bool rfl, (.var p44.fst, (.imm 0, ()))⟩ fun p45 =>
               .jnz (.var p45.fst)
                 (.jump Js.fst (.var p28.fst, (.var ld, ())))
                 (.let_ ⟨.zext 32 64, (.var p28.snd.fst, ())⟩ fun p46 =>
                  .let_ ⟨.add i64, (.var p46.fst, (.imm 1, ()))⟩ fun p47 =>
                  .let_ ⟨.mul i64, (.var p47.fst, (.imm 4, ()))⟩ fun p48 =>
                  .let_ ⟨.add i64, (.var scrPtr, (.var p48.fst, ()))⟩ fun p49 =>
                  .load i32 (.var p49.fst) fun ld2 =>
                  .let_ ⟨.cmp .ne i32 .bool rfl, (.var ld2, (.var litP32, ()))⟩ fun p50 =>
                  .jnz (.var p50.fst)
                    (wl_mrg_bktStaleExpr scrPtr bktOff64 tailOff64 bkt32 p28.snd.fst
                      (.jump Js.fst (.var p28.fst, (.var ld, ()))))
                    (wl_mrg_bktEvalExpr hp scrPtr valPtr p36.fst htOffBv htSz ctrlOff
                      bktOff64 tailOff64 occBkt32 p28.snd.fst r32 ep isUnit p28.fst
                      (fun p51 => .jump Js.fst (.var p51, (.var ld, ()))))))
              (.jump Js5.fst ()))
           (.jump Js5.fst ()))
        (.jump Js5.fst ()))
    .nil) fun Js =>
  .jump Js.fst (.var tkIn, (.var bktHead, ()))

/-- WP lemma for `wl_mrg_bktLoopExpr`. -/
public theorem wl_mrg_bktLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz occ_end g_len : Nat}
    {h0 ha : FullHdr} {vs0 vsa : ArrVals}
    {hp ctrl_off tlim tk_in : BitVec 64}
    {bkt32 litP32 r32 ep bkt_head : BitVec 32} {is_unit : Bool}
    {rem : List Nat} {ma : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kExit : Tup Val [i64, i32] → Expr Val Cont [i64]}
    (_hg_pos : 0 < g_len) (hg_le : g_len ≤ ctrl_off.toNat)
    (hht_pos : 0 < ht_sz) (hht_ub : ht_sz < 2 ^ 30)
    (hht_ge : g_len ≤ ht_off) (hht_hi : ht_off + ht_sz ≤ h0.scratch_cap.toNat)
    (hctrl_lt : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_ub : tlim.toNat ≤ 2 ^ 63 - 1) (htk_ub : tk_in.toNat ≤ tlim.toNat + 1)
    (hbkt_lt : bkt32.toNat < occ_bkt) (hr_lt : r32.toNat < 2 * ha.cur_vars.toNat)
    (hmode : let mode := vsa.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
      let dst := vsa.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
        dst.toNat < 2 * ha.cur_vars.toNat ∧
        LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat)
    (hca : CongCoreState F0 F_cur congEvalGateArrs h0 ha vs0 vsa)
    (hclra : CongLitMarksClear ha.max_vars.toNat vsa.lit_mark)
    (hseqa : CongGateSeqOk congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf g_len 0)
    (hlaya : CongCtrlLayout ha vsa.scratch_buf g_len ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz)
    (hhta : CongHtInv congAndArityMax F_cur ha.cur_vars.toNat vsa.scratch_buf
      vsa.scratch_buf g_len ht_off ht_sz)
    (hbkt : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
      vsa.scratch_buf bkt_head rem)
    (hma : EvHeap ha hp vsa R ma)
    (hUnsatRet : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      CongCoreState F0 F_cur congEvalGateArrs h0 h' vs0 vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      F0.Unsat → EvHeap h' hp vs' R m' → Q (20#64, ()) m')
    (hkExit : ∀ (p28 : Tup Val [i64, i32]) (hb : FullHdr) (vsb : ArrVals) (mb : Mem 64),
      tk_in.toNat ≤ p28.fst.toNat → p28.fst.toNat ≤ tlim.toNat + 1 →
      (p28.fst = tk_in →
        hb.trail_end = ha.trail_end ∧
        vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) →
      vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? →
      vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? →
      vsb.scratch_buf[ctrl_off.toNat + 10]? = vsa.scratch_buf[ctrl_off.toNat + 10]? →
      vsb.scratch_buf[ctrl_off.toNat + 11]? = vsa.scratch_buf[ctrl_off.toNat + 11]? →
      CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb →
      CongLitMarksClear hb.max_vars.toNat vsb.lit_mark →
      CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len 0 →
      CongCtrlLayout hb vsb.scratch_buf g_len ctrl_off.toNat
        occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz →
      CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
        vsb.scratch_buf g_len ht_off ht_sz →
      (p28.snd.fst = 4294967295#32 →
        CongOccListsOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off vsb.scratch_buf) →
      (p28.snd.fst ≠ 4294967295#32 → hb.inconsistent ≠ 0#64 ∨ tlim.toNat ≤ p28.fst.toNat) →
      EvHeap hb hp vsb R mb → wp Γ Q X (kExit p28) mb) :
    wp Γ Q X (wl_mrg_bktLoopExpr hp h0.scratch_buf h0.values ctrl_off tlim
      (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 ht_sz) tk_in
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 tail_off) (BitVec.ofNat 32 occ_bkt)
      bkt32 litP32 r32 ep bkt_head is_unit kExit) ma := by
  unfold wl_mrg_bktLoopExpr
  refine wp_loop_ghost (Ghost := List Nat)
    (fun (rem_b : List Nat) (p28 : Tup Val [i64, i32]) (mb : Mem 64) =>
      ∃ hb vsb,
        tk_in.toNat ≤ p28.fst.toNat ∧ p28.fst.toNat ≤ tlim.toNat + 1 ∧
        (p28.fst = tk_in →
          hb.trail_end = ha.trail_end ∧
          vsb.scratch_buf[ctrl_off.toNat + 5]? = vsa.scratch_buf[ctrl_off.toNat + 5]?) ∧
        vsb.scratch_buf[ctrl_off.toNat + 4]? = vsa.scratch_buf[ctrl_off.toNat + 4]? ∧
        vsb.scratch_buf[ctrl_off.toNat + 8]? = vsa.scratch_buf[ctrl_off.toNat + 8]? ∧
        vsb.scratch_buf[ctrl_off.toNat + 10]? = vsa.scratch_buf[ctrl_off.toNat + 10]? ∧
        vsb.scratch_buf[ctrl_off.toNat + 11]? = vsa.scratch_buf[ctrl_off.toNat + 11]? ∧
        CongCoreState F0 F_cur congEvalGateArrs h0 hb vs0 vsb ∧
        CongLitMarksClear hb.max_vars.toNat vsb.lit_mark ∧
        CongGateSeqOk congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf g_len 0 ∧
        CongCtrlLayout hb vsb.scratch_buf g_len ctrl_off.toNat
          occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz ∧
        CongHtInv congAndArityMax F_cur hb.cur_vars.toNat vsb.scratch_buf
          vsb.scratch_buf g_len ht_off ht_sz ∧
        WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
          vsb.scratch_buf p28.snd.fst rem_b ∧
        EvHeap hb hp vsb R mb)
    (fun rem_b _ _ => rem_b.length)
    ?_ ?_
  · intro J hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rem, ha, vsa, Nat.le_refl _, htk_ub, fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl,
          hca, hclra, hseqa, hlaya, hhta, hbkt, hma⟩
  · rintro J rem_b ⟨tk, nd, ⟨⟩⟩ mb ⟨hb, vsb, htk_lo, htk_hi, htk_eq, hc4, hc8, hc10, hc11,
      hcb, hclrb, hseqb, hlayb, hhtb, hbktb, hmb⟩ hstep
    dsimp only at htk_lo htk_hi htk_eq hbktb
    refine wp_join_group
      (fun (_ : Tup Val []) m => mb = m ∧
        (nd = 4294967295#32 ∨ hb.inconsistent ≠ 0#64 ∨ tlim.toNat ≤ tk.toNat))
      ?_ ?_
    · rintro _Js5 ⟨⟩ _ ⟨rfl, hex⟩
      exact hkExit (tk, nd, ()) hb vsb mb htk_lo htk_hi htk_eq hc4 hc8 hc10 hc11
        hcb hclrb hseqb hlayb hhtb
        (fun _ => wlMergeBktOk_to_lists hbktb)
        (fun h => hex.resolve_left h) hmb
    · intro Js5 hJ5
      have hmb_sav := hmb
      dsimp only [FullHdr.At, EvHeap] at hmb
      sym =>
        fsteps_nogrp
        · ftactic =>
            rename_i h_nd h_inc
            have hnd_ne : nd ≠ 4294967295#32 := by simpa using h_nd
            have htk_lt : tk.toNat < tlim.toNat := by simpa using hc
            have hscr_ptr : h0.scratch_buf = hb.scratch_buf := (wl_scr_congr hcb.hdr.1).symm
            have hscap_eq : h0.scratch_cap = hb.scratch_cap := (wl_scap_congr hcb.hdr.1).symm
            have hctrl_lt_b : ctrl_off.toNat < hb.scratch_cap.toNat := by
              rw [← hscap_eq]; exact hctrl_lt
            have hsc_lt : hb.scratch_cap.toNat < dimacsBound := hcb.core.caps.scratch_cap_lt
            have hsc_lt_n : hb.scratch_cap.toNat < 2 ^ 30 := by unfold dimacsBound at hsc_lt; omega
            have hscr_len : vsb.scratch_buf.length = hb.scratch_cap.toNat :=
              hcb.arr_lens .scratch_buf (by decide)
            have hctrl_ub : ctrl_off.toNat < 2 ^ 32 - 1 := by omega
            obtain ⟨rest, hrem_eq, hu_off, _, _, _⟩ := wlMergeBktOk_pop_head hctrl_ub hbktb hnd_ne
            have ho_le_ctrl : occ_end ≤ ctrl_off.toNat := hbktb.2.1
            have hbktb_c : WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                vsb.scratch_buf nd (nd.toNat :: rest) := hrem_eq ▸ hbktb
            obtain ⟨hg_lt, hg_in⟩ := hbktb.2.2.2.1 nd.toNat hu_off
            have hgat := congGateSeqOk_at_of_inSeq hseqb hg_in
            have hgat_end := congGateAt_end_le hgat
            have hu0_lt : nd.toNat < vsb.scratch_buf.length := by have := hu_off.2.1; omega
            have hu1_lt : nd.toNat + 1 < vsb.scratch_buf.length := by have := hu_off.2.1; omega
            have hu2_lt : nd.toNat + 2 < vsb.scratch_buf.length := by have := hu_off.2.1; omega
            let g32 := vsb.scratch_buf[nd.toNat]'hu0_lt
            have hg32_eq : g32 = vsb.scratch_buf[nd.toNat]?.getD 0#32 := by
              dsimp only [g32]; rw [List.getElem?_eq_getElem hu0_lt, Option.getD_some]
            have hg32_lt : g32.toNat < g_len := by rw [hg32_eq]; exact hg_lt
            have hg1_lt : g32.toNat + 1 < vsb.scratch_buf.length := by rw [hg32_eq]; omega
            let nxt32 := vsb.scratch_buf[nd.toNat + 2]'hu2_lt
            have hnxt_eq : nxt32 = vsb.scratch_buf[nd.toNat + 2]?.getD 4294967295#32 := by
              dsimp only [nxt32]; rw [List.getElem?_eq_getElem hu2_lt, Option.getD_some]
            have hmb_c := wl_carve_scr hmb_sav
            clear hmb
            rw [hscr_ptr]
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine ⟨rest, ⟨hb, vsb, htk_lo, htk_hi, htk_eq, hc4, hc8, hc10, hc11,
                    hcb, hclrb, hseqb, hlayb, hhtb, ?_, hmb_sav⟩, by rw [hrem_eq]; simp⟩
                  change WlMergeBktOk g_len occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
                    vsb.scratch_buf nxt32 rest
                  rw [hnxt_eq]; exact wlMergeBktOk_step_skip hbktb_c
              · ftactic =>
                  rw [← hscr_ptr]
                  refine wl_mrg_bktStale_wp Γ hctrl_lt hbkt_lt hcb hclrb hseqb hlayb hhtb
                    hbktb_c hnxt_eq hmb_sav ?_
                  intro vsc mc h4 h5 h8 h10 h11 hcc hclrc hseqc hlayc hhtc hbktc hmc
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨rest, ⟨hb, vsc, htk_lo, htk_hi,
                        fun h => ⟨(htk_eq h).1, h5.trans (htk_eq h).2⟩,
                        h4.trans hc4, h8.trans hc8, h10.trans hc10, h11.trans hc11,
                        hcc, hclrc, hseqc, hlayc, hhtc, hbktc, hmc⟩, by rw [hrem_eq]; simp⟩
              · ftactic =>
                  have hcv_eq : hb.cur_vars = ha.cur_vars :=
                    hcb.hdr.cur_vars.trans hca.hdr.cur_vars.symm
                  have hr_lt_b : r32.toNat < 2 * hb.cur_vars.toNat := by rw [hcv_eq]; exact hr_lt
                  have hmode_b :
                      let mode := vsb.scratch_buf[ctrl_off.toNat + 10]?.getD 0#32
                      let dst := vsb.scratch_buf[ctrl_off.toNat + 11]?.getD 0#32
                      mode ≠ 4294967295#32 ∧ mode ≠ 4294967294#32 ∧ mode ≠ 4294967293#32 →
                        dst.toNat < 2 * hb.cur_vars.toNat ∧
                        LitEquiv (cnfOfClauses F_cur) mode.toNat dst.toNat := by
                    rw [hc10, hc11, hcv_eq]; exact hmode
                  have htk2_nat : (tk + 2#64).toNat = tk.toNat + 2 := by bv_omega
                  have htk2_ne : tk + 2#64 ≠ tk_in := fun heq => by
                    have := congrArg BitVec.toNat heq; omega
                  rw [← hscr_ptr]
                  refine wl_mrg_bktEval_wp Γ hEval hg_le hht_pos hht_ub hht_ge hht_hi hctrl_lt
                    hr_lt_b hg32_lt
                    (by change CongGateInSeq vsb.scratch_buf g_len g32.toNat 0
                        rw [hg32_eq]; exact hg_in)
                    hmode_b hcb hclrb hseqb hlayb hhtb
                    hbktb_c hnxt_eq hmb_sav hUnsatRet ?_
                  intro hc_e vs_j m_j hj4 hj8 hj10 hj11 hcj hclrj hseqj hlayj hhtj hbktj hmj
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨rest, ⟨hc_e, vs_j, by omega, by omega,
                        fun h => False.elim (htk2_ne h),
                        hj4.trans hc4, hj8.trans hc8, hj10.trans hc10, hj11.trans hc11,
                        hcj, hclrj, hseqj, hlayj, hhtj, hbktj, hmj⟩, by rw [hrem_eq]; simp⟩
        · ftactic =>
            have htk_ge : tlim.toNat ≤ tk.toNat := by
              have : ¬ tk.toNat < tlim.toNat := by simpa using hc
              omega
            exact ⟨rfl, Or.inr (Or.inr htk_ge)⟩
        · ftactic =>
            have hinc_ne : hb.inconsistent ≠ 0#64 := by simpa using hc
            exact ⟨rfl, Or.inr (Or.inl hinc_ne)⟩
        · ftactic =>
            have hnd_eq : nd = 4294967295#32 := by simpa using hc
            exact ⟨rfl, Or.inl hnd_eq⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
