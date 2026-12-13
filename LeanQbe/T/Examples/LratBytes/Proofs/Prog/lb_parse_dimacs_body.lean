/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_body
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# WP Soundness Proof for `lb_parse_dimacs_body` (`LratBytes.Proofs.Prog.lb_parse_dimacs_body`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

attribute [local framecalc] int4Array_nil

private theorem parseBodyPure_zero (mv poolRem : Nat)
    (revClauses : List (List (BitVec 64))) (bs : List UInt8) :
    parseBodyPure mv 0 poolRem revClauses bs =
      if (skipWsComments bs).isEmpty then some (revClauses.reverse, poolRem) else none := rfl

private theorem parseBodyPure_succ (mv k poolRem : Nat)
    (revClauses : List (List (BitVec 64))) (bs : List UInt8) :
    parseBodyPure mv (k + 1) poolRem revClauses bs =
      (parseClausePure (bs.length + 1) mv poolRem [] bs).bind fun (clits, poolRem', bs') =>
        parseBodyPure mv k poolRem' (clits :: revClauses) bs' := rfl

private theorem initClauseTable_nil {cap : Nat} (hcap : 1 ≤ cap) :
    initClauseTable cap [] = List.replicate cap none := by
  unfold initClauseTable; cases cap with | zero => wnf_omega | succ k => simp [List.replicate_succ]

private theorem initClauseTable_set {cap : Nat} {clauses : List (List (BitVec 64))}
    (clits : List (BitVec 64)) (h : clauses.length + 1 < cap) :
    (initClauseTable cap clauses).set (clauses.length + 1) (some clits) =
      initClauseTable cap (clauses ++ [clits]) := by
  unfold initClauseTable
  have hpre : (none :: clauses.map some).length = clauses.length + 1 := by simp
  rw [List.cons_append]
  change ((none :: clauses.map some) ++ List.replicate (cap - (clauses.length + 1)) none).set
    (clauses.length + 1) (some clits) = _
  rw [List.set_append_right _ _ (by wnf_omega), hpre, Nat.sub_self]
  obtain ⟨d, hd⟩ : ∃ d, cap - (clauses.length + 1) = d + 1 :=
    ⟨cap - (clauses.length + 2), by wnf_omega⟩
  rw [hd, List.replicate_succ, List.set_cons_zero]
  simp only [List.map_append, List.map_singleton, List.cons_append, List.append_assoc,
    List.nil_append, List.length_append, List.length_singleton]
  rw [show cap - (clauses.length + 1 + 1) = d by wnf_omega]

private theorem tableRel_set {mv cap cid : Nat} {ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed : Mem 64 → Prop}
    {pcur : BitVec 64} {clits : List (BitVec 64)} (htr : TableRel mv cap ptrs table PoolUsed)
    (_hcid : cid < cap) (hpcur : pcur ≠ 0) (hclits : ∀ x ∈ clits, IsValidLit mv x) :
    TableRel mv cap (ptrs.set cid pcur) (table.set cid (some clits))
      (PoolUsed ⋆ ZeroTermInts pcur clits) :=
  tableRel_set_some hpcur hclits ⟨PoolUsed, by sep_perm⟩ (TableRel.frame_right _ htr)

private theorem body_clause_finish {c : WorkCfg} {cnf_ptr cur0 : BitVec 64} {cnfBytes : List UInt8}
    {cidNat poolUsed rem : Nat} {ptrs acc : List (BitVec 64)}
    {revClauses : List (List (BitVec 64))} {PoolUsed R : Mem 64 → Prop} {m : Mem 64}
    (hcid_lt : cidNat < c.cap) (hrev : revClauses.length = cidNat - 1) (hcid1 : 1 ≤ cidNat)
    (hrem_pos : 0 < rem) (hpsum : poolUsed + (acc.length + 1) + (rem - 1) = c.poolInts)
    (htr : TableRel c.mv c.cap ptrs (initClauseTable c.cap revClauses.reverse) PoolUsed)
    (hpu : ∀ f, PoolUsed f → region c.pbase (4 * poolUsed) f)
    (hacc_val : ∀ x ∈ acc, IsValidLit c.mv x)
    (hm : (Eq (cnfBytes.At cnf_ptr) ⋆
      (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
        int4Array (c.pbase + BitVec.ofNat 64 (4 * poolUsed)) acc.reverse ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed) + BitVec.ofNat 64 (4 * acc.length))
          (4 * rem)) ⋆ R) m) :
    let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
    let wcur := pcur + BitVec.ofNat 64 (4 * acc.length)
    let poolUsed' := poolUsed + (acc.length + 1)
    storeOk m i32 wcur ∧
    storeOk (storeMem m i32 wcur 0#32) i64 (c.cb + BitVec.ofNat 64 (8 * cidNat)) ∧
    TableRel c.mv c.cap (ptrs.set cidNat pcur)
      (initClauseTable c.cap (acc.reverse :: revClauses).reverse)
      (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) ∧
    (∀ f, (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) f → region c.pbase (4 * poolUsed') f) ∧
    (Eq (cnfBytes.At cnf_ptr) ⋆
      (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆
        wsFixed c (ptrs.set cidNat pcur) (PoolUsed ⋆ ZeroTermInts pcur acc.reverse) ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed')) (4 * (rem - 1))) ⋆ R)
      (storeMem (storeMem m i32 wcur 0#32) i64 (c.cb + BitVec.ofNat 64 (8 * cidNat)) pcur) := by
  intro pcur wcur poolUsed'
  obtain ⟨ok_z, hpu', hm_z⟩ := wsFixed_finish_clause hrem_pos hpsum hpu hm
  obtain ⟨ok_slot, hm_slot⟩ := store_word8Array (m := storeMem m i32 wcur 0#32) pcur
    (by rw [htr.1]; exact hcid_lt)
    (by unfold wsFixed at hm_z; framecalc using hm_z [-FC.region_open])
  refine ⟨ok_z, ok_slot, ?_, hpu', by unfold wsFixed; fperm [bytes] hm_slot⟩
  have hcid_eq_len : cidNat = revClauses.reverse.length + 1 := by
    rw [List.length_reverse, hrev]; wnf_omega
  rw [List.reverse_cons,
    ← initClauseTable_set acc.reverse (by rw [List.length_reverse, hrev]; wnf_omega),
    ← hcid_eq_len]
  exact tableRel_set htr hcid_lt (c.pcur_ne_zero (by wnf_omega))
    (fun x hx => hacc_val x (List.mem_reverse.mp hx))

private structure BodyClSt where
  (cidNat idx poolUsed poolRem : Nat)
  (revClauses : List (List (BitVec 64))) (ptrs : List (BitVec 64)) (PoolUsed : Mem 64 → Prop)

private structure BodyLitSt where
  (lidx rem : Nat) (acc : List (BitVec 64))

/-- Canonical WP proof for `lb_parse_dimacs_body` against `lbParseDimacsBodySpec`. -/
public theorem lb_parse_dimacs_body_wp (Γ : Env) :
    ∀ args m Q X, lbParseDimacsBodySpec args m Q X → Func.wp Γ lbParseDimacsBody args m Q X := by
  rintro _ m Q X ⟨c, cnf_ptr, cnfBytes, idx0, R, rfl, hcnf, hidx0, hm, hpost⟩
  unfold lbParseDimacsBody Func.wp
  obtain ⟨_, htr0, _, hm_u⟩ := workState_sep.mp (by fperm hm :
    (WorkState c 0 c.poolInts (cnf_ptr + BitVec.ofNat 64 idx0)
      (List.replicate c.cap 0) (List.replicate c.cap none) emp ⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ R)) m)
  simp only [Nat.mul_zero, BitVec.add_zero] at hm_u
  let cur0 := cnf_ptr + BitVec.ofNat 64 idx0
  have hm_hdr : (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆
      (wsFixed c (List.replicate c.cap 0) emp ⋆ region c.pbase (4 * c.poolInts) ⋆
        Eq (cnfBytes.At cnf_ptr) ⋆ R)) m := by
    unfold wsFixed; dsimp only [cur0]; fperm hm_u
  clear hm hm_u
  rw [wp_load]; refine ⟨_, loadl_hdr 0 (by decide) hm_hdr (by simp), ?_⟩
  refine wp_ws_hdr_load 1 (BitVec.ofNat 64 c.nc) (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 6 c.cb (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 7 c.plim (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 8 c.pbase (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 9 cur0 (by decide) rfl rfl hm_hdr ?_
  refine wp_join0 (fun m' => parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) = none ∧
    (Eq (cnfBytes.At cnf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hnone, hm'⟩ => by
      dsimp only [Blocks.get_here]; rw [wp_ret]; dsimp only [vals, Arg.val]
      apply hpost; rw [hnone]; exact ⟨rfl, hm'⟩) ?_
  intro Jfail hJfail
  have hmv64 : c.mv < 2 ^ 64 := Nat.lt_trans c.hmv (by decide : dimacsBound < 2 ^ 64)
  have hnc64 : c.nc < 2 ^ 64 := Nat.lt_trans c.hnc (by decide : dimacsBound < 2 ^ 64)
  have hnc1_64 : c.nc + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add_right c.hnc 1) (by decide : dimacsBound + 1 < 2 ^ 64)
  have hnc_cap := c.hnc_cap
  have hfit_active := c.fit_active; unfold WorkCfg.activeBytes at hfit_active
  have hcnb64 : cnfBytes.length < 2 ^ 64 := by wnf_omega
  refine wp_while_state (fun st : BodyClSt => (BitVec.ofNat 64 st.cidNat,
      cnf_ptr + BitVec.ofNat 64 st.idx, c.pbase + BitVec.ofNat 64 (4 * st.poolUsed), ()))
    (fun st => c.nc + 1 - st.cidNat)
    (fun st m_cl => 1 ≤ st.cidNat ∧ st.cidNat ≤ c.nc + 1 ∧
      st.revClauses.length = st.cidNat - 1 ∧ st.idx ≤ cnfBytes.length ∧
      st.poolUsed + st.poolRem = c.poolInts ∧
      parseBodyPure c.mv (c.nc + 1 - st.cidNat) st.poolRem st.revClauses
        (cnfBytes.drop st.idx) = parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) ∧
      TableRel c.mv c.cap st.ptrs (initClauseTable c.cap st.revClauses.reverse) st.PoolUsed ∧
      (∀ f, st.PoolUsed f → region c.pbase (4 * st.poolUsed) f) ∧
      (Eq (cnfBytes.At cnf_ptr) ⋆
        (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆ wsFixed c st.ptrs st.PoolUsed ⋆
          region (c.pbase + BitVec.ofNat 64 (4 * st.poolUsed)) (4 * st.poolRem)) ⋆ R) m_cl)
    (fun Jcl hJcl => by
      rw [wp_jump]; dsimp only [vals, Arg.val]
      simpa only [show BitVec.ofNat 64 1 = (1 : BitVec 64) from rfl,
        Nat.mul_zero, BitVec.add_zero] using hJcl
        ⟨1, idx0, 0, c.poolInts, [], List.replicate c.cap 0, emp⟩ m
        ⟨Nat.le_refl _, by dsimp only; wnf_omega, rfl, hidx0, Nat.zero_add _,
          by dsimp only; rw [Nat.add_sub_cancel],
          by simpa [initClauseTable_nil (by wnf_omega : 1 ≤ c.cap)] using htr0,
          fun f hf => by simpa [region_zero] using hf,
          by dsimp only; simp only [Nat.mul_zero, BitVec.add_zero]; fperm hm_hdr⟩)
    fun Jcl ⟨cidNat, idx, poolUsed, poolRem, revClauses, ptrs, PoolUsed⟩ m_cl hcl_st ih_cl => by
      obtain ⟨hcid1, hcid2, hrev_len, hidx, hpsum, hbody_inv, htr, hpu, hm_cl⟩ := hcl_st
      dsimp only at hcid1 hcid2 hrev_len hidx hpsum hbody_inv htr hpu hm_cl
      dsimp only [Blocks.get_here]
      have hcid64 : cidNat < 2 ^ 64 := Nat.lt_of_le_of_lt hcid2 hnc1_64
      refine wp_cultl_nat_jnz rfl rfl hnc64 hcid64 (fun hdone => ?_) fun hndone => ?_
      · obtain rfl : cidNat = c.nc + 1 := by wnf_omega
        simp only [Nat.sub_self] at hbody_inv
        refine skipWsCommentsQbe_spec hcnf hidx (by framecalc using hm_cl) fun j _ hj hsw => ?_
        refine wp_ceql_jnz
          (fun heof => by
            have hj_eq : j = cnfBytes.length :=
              (cursor_eof_branch (base := cnf_ptr) hj hcnb64 id (fun _ => True.intro)).1 heof
            subst hj_eq
            have hbody_ok : parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) =
                some (revClauses.reverse, poolRem) := by
              rw [← hbody_inv, parseBodyPure_zero, ← hsw, List.drop_length]; rfl
            let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
            obtain ⟨ok_p64, hm_done⟩ := store_word8Array (i := 8) pcur
              (by rw [hdrWords_length]; decide)
              (by dsimp only [pcur]; fperm hm_cl :
                (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆
                  (wsFixed c ptrs PoolUsed ⋆ region pcur (4 * poolRem) ⋆
                    Eq (cnfBytes.At cnf_ptr) ⋆ R)) m_cl)
            rw [show (c.hdrWords c.pbase cur0).set 8 pcur = c.hdrWords pcur cur0 from rfl]
              at hm_done
            have hws_done : (WorkState c poolUsed poolRem cur0 ptrs
                (initClauseTable c.cap revClauses.reverse) PoolUsed ⋆
                (Eq (cnfBytes.At cnf_ptr) ⋆ R)) (storeMem m_cl i64 (c.hdr + 64) pcur) :=
              workState_sep.mpr ⟨hpsum, htr, hpu,
                by unfold wsFixed at hm_done; dsimp only [pcur] at hm_done ⊢; fperm hm_done⟩
            rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok_p64, ?_⟩
            rw [wp_ret]; dsimp only [vals, Arg.val]; apply hpost; rw [hbody_ok]
            exact ⟨rfl, by rw [List.length_reverse, hrev_len]; wnf_omega, by wnf_omega,
              ptrs, PoolUsed,
              by rw [show c.poolInts - poolRem = poolUsed by wnf_omega]; fperm hws_done⟩)
          (fun hneof => by
            have hj_lt : j < cnfBytes.length :=
              (cursor_eof_branch (base := cnf_ptr) hj hcnb64 (fun _ => True.intro) id).2 hneof
            have hbody_none :
                parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) = none := by
              rw [← hbody_inv, parseBodyPure_zero, ← hsw, List.drop_eq_getElem_cons hj_lt]; rfl
            rw [wp_jump]; exact hJfail m_cl ⟨hbody_none,
              wsFixed_fail_collapse c (pcur0 := c.pbase) (cur0 := cur0) (acc := [])
                htr.1 (by simp only [List.length_nil]; wnf_omega) hpu
                (by simp only [List.reverse_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero,
                      int4Array_nil, sep_emp]; fperm hm_cl)⟩)
      · rw [show c.nc + 1 - cidNat = (c.nc - cidNat) + 1 by wnf_omega] at hbody_inv
        let pcur := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
        refine wp_while_state (fun st : BodyLitSt => (cnf_ptr + BitVec.ofNat 64 st.lidx,
            pcur + BitVec.ofNat 64 (4 * st.acc.length), ()))
          (fun st => cnfBytes.length - st.lidx)
          (fun st m_lit => idx ≤ st.lidx ∧ st.lidx ≤ cnfBytes.length ∧
            poolUsed + st.acc.length + st.rem = c.poolInts ∧
            st.acc.length + st.rem = poolRem ∧ (∀ x ∈ st.acc, IsValidLit c.mv x) ∧
            parseClausePure ((cnfBytes.drop st.lidx).length + 1) c.mv st.rem st.acc
              (cnfBytes.drop st.lidx) =
              parseClausePure ((cnfBytes.drop idx).length + 1) c.mv poolRem []
                (cnfBytes.drop idx) ∧
            (Eq (cnfBytes.At cnf_ptr) ⋆
              (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆ wsFixed c ptrs PoolUsed ⋆
                int4Array pcur st.acc.reverse ⋆
                region (pcur + BitVec.ofNat 64 (4 * st.acc.length)) (4 * st.rem)) ⋆ R) m_lit)
          (fun Jlit hJlit => by
            rw [wp_jump]; dsimp only [vals, Arg.val]
            have h1 := hJlit ⟨idx, poolRem, []⟩ m_cl
              ⟨Nat.le_refl _, hidx, by simp only [List.length_nil, Nat.add_zero]; exact hpsum,
                Nat.zero_add _, (fun _ h => nomatch h), rfl,
                by simp only [List.reverse_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero,
                     int4Array_nil, sep_emp]; fperm hm_cl⟩
            simpa only [List.length_nil, Nat.mul_zero, BitVec.add_zero] using h1)
          fun Jlit ⟨lidx, rem, acc⟩ m_lit ⟨hlidx1, hlidx2, hlsum, _, hacc_val, hcl_inv, hm_lit⟩
              ih_lit => by
            dsimp only at hlidx1 hlidx2 hlsum hacc_val hcl_inv hm_lit; dsimp only [Blocks.get_here]
            have hfail_lit : ∀ m',
                parseClausePure ((cnfBytes.drop lidx).length + 1) c.mv rem acc
                  (cnfBytes.drop lidx) = none →
                (Eq (cnfBytes.At cnf_ptr) ⋆ (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆
                  wsFixed c ptrs PoolUsed ⋆ int4Array pcur acc.reverse ⋆
                  region (pcur + BitVec.ofNat 64 (4 * acc.length)) (4 * rem)) ⋆ R) m' →
                Jfail () m' := fun m' hcl_none hm' =>
              hJfail m' ⟨by rw [← hbody_inv, parseBodyPure_succ, ← hcl_inv, hcl_none]; rfl,
                wsFixed_fail_collapse c htr.1 hlsum hpu hm'⟩
            refine skipWsCommentsQbe_spec hcnf hlidx2 (by framecalc using hm_lit)
              fun idx1 hidx1_lo hidx1 hsw1 => ?_
            refine wp_ceql_jnz
              (fun heof => by
                have hi1_eq : idx1 = cnfBytes.length :=
                  (cursor_eof_branch (base := cnf_ptr) hidx1 hcnb64 id (fun _ => True.intro)).1 heof
                subst hi1_eq; rw [wp_jump]
                exact hfail_lit m_lit
                  (by rw [parseClausePure_succ_eq, ← hsw1, List.drop_length]) hm_lit)
              fun hneof => ?_
            have hlt1 : idx1 < cnfBytes.length :=
              (cursor_eof_branch (base := cnf_ptr) hidx1 hcnb64 (fun _ => True.intro) id).2 hneof
            have hd1 := List.drop_eq_getElem_cons hlt1
            have hsw1' : skipWsComments (cnfBytes.drop lidx) =
                cnfBytes[idx1] :: cnfBytes.drop (idx1 + 1) := by rw [← hsw1, hd1]
            have hfull_iff : pcur + BitVec.ofNat 64 (4 * acc.length) = c.plim ↔ rem = 0 := by
              dsimp only [pcur]; rw [ptr_add_ofNat,
                show 4 * poolUsed + 4 * acc.length = 4 * (c.poolInts - rem) by wnf_omega]
              exact c.pcur_eq_plim_iff (by wnf_omega)
            refine wp_ceql_jnz
              (fun hfull => by
                have hrem0 := hfull_iff.mp hfull; rw [wp_jump]; refine hfail_lit m_lit ?_ hm_lit
                by_cases hb45 : cnfBytes[idx1] = 45
                · rw [parseClausePure_succ_45 (by rwa [hb45] at hsw1'), hrem0]; rfl
                · rw [parseClausePure_succ_pos hsw1' hb45, hrem0]; rfl)
              fun hnfull => ?_
            have hrem_pos : 0 < rem := Nat.pos_of_ne_zero fun h0 => hnfull (hfull_iff.mpr h0)
            have hrem_b : (rem == 0) = false := beq_false_of_ne (Nat.ne_of_gt hrem_pos)
            have hpush : ∀ (lit : BitVec 64) {idx2 : Nat},
                idx2 ≤ cnfBytes.length → lidx < idx2 → IsValidLit c.mv lit →
                parseClausePure ((cnfBytes.drop idx2).length + 1) c.mv (rem - 1)
                  (lit :: acc) (cnfBytes.drop idx2) =
                  parseClausePure ((cnfBytes.drop idx).length + 1) c.mv poolRem []
                    (cnfBytes.drop idx) →
                wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var lit, ())) fun v32 =>
                  .store (.var v32.1) (.var (pcur + BitVec.ofNat 64 (4 * acc.length)))
                    (.let_ (Op.mk (.add i64)
                      (.var (pcur + BitVec.ofNat 64 (4 * acc.length)), .imm 4, ())) fun w2 =>
                      .jump Jlit (.var (cnf_ptr + BitVec.ofNat 64 idx2), .var w2.1, ()))) m_lit :=
              fun lit idx2 hidx2 _ hlit_val hinv' => by
                obtain ⟨ok_sw, hm_sw⟩ := wsFixed_push_lit lit hrem_pos (by wnf_omega) hm_lit
                apply wp_let_cast; dsimp only [OpCode.wp, Arg.val]
                rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok_sw, ?_⟩
                apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
                rw [wp_jump]; dsimp only [vals, Arg.val]
                simpa only [List.length_cons, ptr4] using
                  ih_lit ⟨idx2, rem - 1, lit :: acc⟩ _ (by dsimp only; wnf_omega)
                    ⟨by dsimp only; wnf_omega, hidx2, by simp only [List.length_cons]; wnf_omega,
                      by simp only [List.length_cons]; wnf_omega,
                      fun x hx => (List.mem_cons.mp hx).elim (· ▸ hlit_val) (hacc_val x),
                      hinv', hm_sw⟩
            rw [wp_load]
            refine ⟨_, loadu8_At hlt1 (Nat.le_of_lt hcnb64) (by framecalc using hm_lit), ?_⟩
            apply wp_let_cast; dsimp only [OpCode.wp, Arg.val]; rw [setWidth64_ofNat8]
            refine wp_ceql_jnz (fun h45 => ?_) fun hn45 => ?_
            · have hb45 : cnfBytes[idx1] = 45 := bv64_u8_eq.mp h45
              have hsw45 : skipWsComments (cnfBytes.drop lidx) =
                  45 :: cnfBytes.drop (idx1 + 1) := by rwa [hb45] at hsw1'
              apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [ptr_step_1]
              refine readDimacsNat_spec hcnf hlt1 (by framecalc using hm_lit)
                (fun hnone => hfail_lit m_lit
                  (by rw [parseClausePure_succ_45 hsw45, hrem_b, hnone]; rfl) hm_lit)
                fun v idx2 rest' hp_v hv_lt hidx2_gt hidx2 hd2 => ?_
              have hv64 : v < 2 ^ 64 := Nat.lt_trans hv_lt (by decide : dimacsBound < 2 ^ 64)
              refine wp_ceql_jnz
                (fun hvz => by
                  have hv0 : v = 0 := (bv_eq_zero_iff hv64).mp hvz; rw [wp_jump]
                  exact hfail_lit m_lit
                    (by rw [parseClausePure_succ_45 hsw45, hrem_b, hp_v, hv0]; rfl) hm_lit)
                fun hnvz_bv => ?_
              have hnvz : v ≠ 0 := fun h => hnvz_bv ((bv_eq_zero_iff hv64).mpr h)
              refine wp_cultl_nat_jnz rfl rfl hmv64 hv64
                (fun hmv_v => by
                  rw [wp_jump]; exact hfail_lit m_lit
                    (by rw [parseClausePure_succ_45 hsw45, hp_v]
                        simp only [hrem_b, hmv_v, decide_true, Bool.or_true,
                          Bool.false_eq_true, ↓reduceIte]) hm_lit)
                fun hnvbig => ?_
              apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
              rw [show (0 : BitVec 64) - BitVec.ofNat 64 v = -BitVec.ofNat 64 v by simp]
              exact hpush (-BitVec.ofNat 64 v) hidx2
                (Nat.lt_of_le_of_lt hidx1_lo (Nat.lt_trans (Nat.lt_succ_self _) hidx2_gt))
                (isValidLit_neg (isValidLit_ofNat (by wnf_omega) (by wnf_omega) c.hmv)) (by
                  rw [← hcl_inv, parseClausePure_succ_45 hsw45, hp_v]
                  simp only [hrem_b, beq_eq_false_iff_ne.mpr hnvz, Bool.false_eq_true,
                    Bool.false_or, decide_eq_false_iff_not.mpr hnvbig, ↓reduceIte, ← hd2]
                  exact parseClausePure_fuel_irrel
                    (by simp only [List.length_drop]; wnf_omega)
                    (by simp only [List.length_drop]; wnf_omega))
            · have hb_ne45 : cnfBytes[idx1] ≠ 45 := fun h => hn45 (bv64_u8_eq.mpr h)
              refine readDimacsNat_spec hcnf hidx1 (by framecalc using hm_lit)
                (fun hnone => hfail_lit m_lit
                  (by rw [parseClausePure_succ_pos hsw1' hb_ne45, hrem_b, ← hd1, hnone]; rfl)
                  hm_lit)
                fun v idx2 rest' hp_v hv_lt hidx2_gt hidx2 hd2 => ?_
              have hv64 : v < 2 ^ 64 := Nat.lt_trans hv_lt (by decide : dimacsBound < 2 ^ 64)
              have hp_v' : parseNat (cnfBytes[idx1] :: cnfBytes.drop (idx1 + 1)) =
                  some (v, rest') := by rwa [← hd1]
              refine wp_ceql_jnz (fun hvz => ?_) fun hnvz_bv => ?_
              · have hv0 : v = 0 := (bv_eq_zero_iff hv64).mp hvz; subst hv0
                have hcl_ok : parseClausePure ((cnfBytes.drop idx).length + 1) c.mv poolRem []
                    (cnfBytes.drop idx) = some (acc.reverse, rem - 1, cnfBytes.drop idx2) := by
                  rw [← hcl_inv, parseClausePure_succ_pos hsw1' hb_ne45, hp_v', hrem_b, hd2]; rfl
                obtain ⟨ok_z, ok_slot, htr', hpu', hm_slot⟩ :=
                  body_clause_finish (cidNat := cidNat) (by wnf_omega) hrev_len hcid1 hrem_pos
                    (by wnf_omega) htr hpu hacc_val hm_lit
                have hwcur_step : pcur + BitVec.ofNat 64 (4 * acc.length) + 4 =
                    c.pbase + BitVec.ofNat 64 (4 * (poolUsed + (acc.length + 1))) := by
                  dsimp only [pcur]; rw [ptr4, ptr_add_ofNat]; congr 2; wnf_omega
                have hoff_eq : BitVec.ofNat 64 cidNat <<< (BitVec.toNat (3 : BitVec 64) % 64) =
                    BitVec.ofNat 64 (8 * cidNat) := by
                  change BitVec.ofNat 64 cidNat <<< (3 : Nat) = _
                  rw [bv_shl_ofNat hcid64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
                rw [wp_store]; dsimp only [Arg.val]; refine ⟨ok_z, ?_⟩
                iterate 3 (apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2])
                rw [hoff_eq, wp_store]; dsimp only [Arg.val]; refine ⟨ok_slot, ?_⟩
                apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]
                rw [wp_jump]; dsimp only [vals, Arg.val]
                rw [show BitVec.ofNat 64 cidNat + 1 = BitVec.ofNat 64 (cidNat + 1) from
                  bv_add_ofNat cidNat 1, hwcur_step]
                refine ih_cl ⟨cidNat + 1, idx2, poolUsed + (acc.length + 1), rem - 1,
                    acc.reverse :: revClauses, ptrs.set cidNat pcur,
                    PoolUsed ⋆ ZeroTermInts pcur acc.reverse⟩ _ (by dsimp only; wnf_omega)
                  ⟨by dsimp only; wnf_omega, by dsimp only; wnf_omega,
                    by dsimp only; rw [List.length_cons, hrev_len]; wnf_omega,
                    hidx2, by dsimp only; wnf_omega, ?_, htr', hpu', hm_slot⟩
                rw [show c.nc + 1 - (cidNat + 1) = c.nc - cidNat by wnf_omega,
                  ← hbody_inv, parseBodyPure_succ, hcl_ok]; rfl
              · have hnvz : v ≠ 0 := fun h => hnvz_bv ((bv_eq_zero_iff hv64).mpr h)
                refine wp_cultl_nat_jnz rfl rfl hmv64 hv64
                  (fun hmv_v => by
                    rw [wp_jump]; exact hfail_lit m_lit
                      (by rw [parseClausePure_succ_pos hsw1' hb_ne45, hp_v']
                          simp only [hrem_b, beq_eq_false_iff_ne.mpr hnvz, Bool.false_eq_true,
                            ↓reduceIte, hmv_v]) hm_lit)
                  fun hnvbig => ?_
                exact hpush (BitVec.ofNat 64 v) hidx2 (Nat.lt_of_le_of_lt hidx1_lo hidx2_gt)
                  (isValidLit_ofNat (by wnf_omega) (by wnf_omega) c.hmv) (by
                    rw [← hcl_inv, parseClausePure_succ_pos hsw1' hb_ne45, hp_v']
                    simp only [hrem_b, beq_eq_false_iff_ne.mpr hnvz, Bool.false_eq_true,
                      hnvbig, ↓reduceIte, ← hd2]
                    exact parseClausePure_fuel_irrel
                      (by simp only [List.length_drop]; wnf_omega)
                      (by simp only [List.length_drop]; wnf_omega))

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
