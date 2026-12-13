/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_read_add_lits
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rup_check
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_check_prf
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# WP Soundness Proof for `lb_check_prf` (`LratBytes.Proofs.Prog.lb_check_prf`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.LratBytes

private structure CheckRecSt where
  idx : Nat
  poolUsed : Nat
  poolRem : Nat
  ptrs : List (BitVec 64)
  table : List (Option (List (BitVec 64)))
  PoolUsed : Mem 64 → Prop

private structure DelLoopSt where
  didx : Nat
  dptrs : List (BitVec 64)
  dtable : List (Option (List (BitVec 64)))

/-- Canonical WP proof for `lb_check_prf` against `lbCheckPrfSpec`. -/
public theorem lb_check_prf_wp (Γ : Env)
    (hReadAddLits : Γ.Has "lb_read_add_lits" lbReadAddLitsSpec)
    (hRupCheck : Γ.Has "lb_rup_check" lbRupCheckSpec) :
    ∀ args m Q X, lbCheckPrfSpec args m Q X → Func.wp Γ lbCheckPrf args m Q X := by
  rintro _ m0 Q X ⟨c, prf_ptr, prfBytes, poolUsed0, poolRem0, ptrs0, table0, PoolUsed0, R,
    rfl, hprf_fit, hm0, hQ⟩
  unfold lbCheckPrf Func.wp
  have hcap_bound : c.cap < 2 ^ 64 := by have := c.hfit; wnf_omega
  have hnc_bound : c.nc < 2 ^ 64 := Nat.lt_trans c.hnc (by decide : dimacsBound < 2 ^ 64)
  obtain ⟨_, _, _, hm0_u⟩ :=
    (workState_sep (F := Eq (prfBytes.At prf_ptr) ⋆ R)).mp (by fperm hm0)
  have hm0_hdr : (word8Array c.hdr
      (c.hdrWords (c.pbase + BitVec.ofNat 64 (4 * poolUsed0)) prf_ptr) ⋆
      (byte1Array c.vb (assignBytes c.mv Assignment.empty) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆
        word8Array c.cb ptrs0 ⋆ PoolUsed0 ⋆
        region (c.pbase + BitVec.ofNat 64 (4 * poolUsed0)) (4 * poolRem0) ⋆
        (Eq (prfBytes.At prf_ptr) ⋆ R))) m0 := by fperm hm0_u
  clear hm0_u
  refine wp_ws_hdr_load 1 (BitVec.ofNat 64 c.nc) (by decide) rfl rfl hm0_hdr ?_
  refine wp_ws_hdr_load 2 (BitVec.ofNat 64 c.cap) (by decide) rfl rfl hm0_hdr ?_
  refine wp_ws_hdr_load 6 c.cb (by decide) rfl rfl hm0_hdr ?_
  clear hm0_hdr
  iterate 2 (apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2])
  refine wp_join0 (fun m' =>
    checkPrfPure c.mv c.nc poolRem0 table0 prfBytes = false ∧
    (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hfalse, hm'⟩ => by
      dsimp only [Blocks.get_here]; rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ 0 m' (by simp [hfalse]) hm') ?_
  intro Jfail hJfail
  refine wp_while_state0 (fun st : CheckRecSt => prfBytes.length - st.idx)
    (fun st m => st.idx ≤ prfBytes.length ∧
      checkPrfPure c.mv c.nc poolRem0 table0 prfBytes =
        checkPrfAux ((prfBytes.drop st.idx).length + 1) c.mv c.nc st.poolRem st.table
          (prfBytes.drop st.idx) ∧
      (Eq (prfBytes.At prf_ptr) ⋆
        WorkState c st.poolUsed st.poolRem (prf_ptr + BitVec.ofNat 64 st.idx)
          st.ptrs st.table st.PoolUsed ⋆ R) m)
    (fun Jrec hJrec => by
      rw [wp_jump]; exact hJrec ⟨0, poolUsed0, poolRem0, ptrs0, table0, PoolUsed0⟩ m0
        ⟨Nat.zero_le _, rfl, by simpa using hm0⟩)
    fun Jrec ⟨idx, poolUsed, poolRem, ptrs, table, PoolUsed⟩ m hst ih => by
      obtain ⟨hidx, hpure, hm⟩ := hst
      dsimp only at hidx hpure hm; dsimp only [Blocks.get_here]
      have hlen_cap : table.length = c.cap := (workState_tableRel hm).2.1
      rw [wp_load]; refine ⟨_, load_ws_cur (F := Eq (prfBytes.At prf_ptr) ⋆ R) (by fperm hm), ?_⟩
      have hm_prf : (Eq (prfBytes.At prf_ptr) ⋆ (WorkState c poolUsed poolRem
          (prf_ptr + BitVec.ofNat 64 idx) ptrs table PoolUsed ⋆ R)) m := by fperm hm
      refine wp_cursor_loadu8 hprf_fit hidx hm_prf
        (fun hidx_end _ => by
          subst hidx_end; rw [wp_jump]
          exact hJfail m ⟨by rw [hpure, List.drop_length]; rfl, workState_collapse hm⟩)
        fun hidx_lt hdrop_idx => ?_
      apply wp_let_binary; dsimp only [OpCode.wp, Arg.val, lift2]; rw [ptr_step_1]
      refine wp_ceql_jnz (fun h97 => ?_) fun hn97 => ?_
      · dsimp only [Arg.val] at h97
        have htag97 : (prfBytes[idx] == 97) = true := beq_iff_eq.mpr (bv64_u8_eq.mp h97)
        have hpure_a : checkPrfPure c.mv c.nc poolRem0 table0 prfBytes =
            match readLeb128Pure (prfBytes.drop (idx + 1)) with
            | none => false
            | some (uid, bs2) =>
              if uid % 2 != 0 then false
              else
                let id := uid / 2
                if !(c.nc < id) || !(id < c.cap) then false
                else match table[id]? with
                | some none =>
                  match readAddLitsPure c.mv poolRem bs2 with
                  | none => false
                  | some (clits, poolRem', bs3) =>
                    match clauseCheckPure c.mv id clits table bs3 with
                    | none => false
                    | some bs4 =>
                      if clits.isEmpty then true
                      else checkPrfAux (prfBytes.drop idx).length c.mv c.nc poolRem'
                        (table.set id (some clits)) bs4
                | _ => false := by
          rw [hpure, hdrop_idx]; dsimp only [checkPrfAux]
          simp only [htag97, hlen_cap, ↓reduceIte, ← hdrop_idx]; rfl
        refine readLeb128_spec hprf_fit hidx_lt rfl rfl hm_prf
          (fun hleb_none => hJfail m ⟨by rw [hpure_a, hleb_none], workState_collapse hm⟩)
          fun uid bs2 hleb_uid huid_lt _ hbs2_drop hidx2_gt => ?_
        have huid64 : uid < 2 ^ 64 := Nat.lt_trans huid_lt (by decide : 2 ^ 28 < 2 ^ 64)
        have hid64 : uid / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) huid64
        rw [hleb_uid] at hpure_a; rw [eq_comm] at hbs2_drop
        let idx2 := prfBytes.length - bs2.length
        have hidx2_le : idx2 ≤ prfBytes.length := Nat.sub_le _ _
        have hev_iff : (BitVec.ofNat 64 uid &&& (1 : BitVec 64)) = 0 ↔ uid % 2 = 0 := by
          rw [bv_and_one huid64,
            bv_eq_zero_iff (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        refine wp_cnel_jnz
          (fun hne => by
            have hodd : (uid % 2 != 0) = true := bne_iff_ne.mpr fun h => hne (hev_iff.mpr h)
            rw [wp_jump]
            exact hJfail m ⟨by simp only [hodd, ↓reduceIte] at hpure_a; exact hpure_a,
              workState_collapse hm⟩)
          fun heq => ?_
        have heven' : (uid % 2 != 0) = false := bne_eq_false_iff_eq.mpr (hev_iff.mp heq)
        simp only [heven', Bool.false_eq_true, ↓reduceIte] at hpure_a
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        rw [show BitVec.ofNat 64 uid >>> (BitVec.toNat (1 : BitVec 64) % 64) =
          BitVec.ofNat 64 (uid / 2) from bv_shr_one huid64]
        refine wp_cultl_nat_jnz rfl rfl hnc_bound hid64 (fun hnc_lt_id => ?_)
          (fun hid_le_nc => by
            rw [wp_jump]
            exact hJfail m ⟨by simp only [hid_le_nc, decide_false, Bool.not_false,
              Bool.true_or, ↓reduceIte] at hpure_a; exact hpure_a, workState_collapse hm⟩)
        refine wp_cultl_nat_jnz rfl rfl hid64 hcap_bound (fun hid_lt_cap => ?_)
          (fun hid_ge_cap => by
            rw [wp_jump]
            exact hJfail m ⟨by simp only [hid_ge_cap, decide_false, Bool.not_false,
              Bool.or_true, ↓reduceIte] at hpure_a; exact hpure_a, workState_collapse hm⟩)
        simp only [hnc_lt_id, hid_lt_cap, decide_true, Bool.not_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hpure_a
        have hsh_id : BitVec.ofNat 64 (uid / 2) <<< (BitVec.toNat (3 : BitVec 64) % 64) =
            BitVec.ofNat 64 (8 * (uid / 2)) := by
          change BitVec.ofNat 64 (uid / 2) <<< (3 : Nat) = _
          rw [bv_shl_ofNat hid64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
        obtain ⟨v_cb, hload_cb, hcb_nz, hcb_z⟩ := ws_cb_lookup hid_lt_cap hm
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [hsh_id]
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
        rw [wp_load]; refine ⟨_, hload_cb, ?_⟩
        refine wp_cnel_jnz
          (fun hnz => by
            obtain ⟨_, hsome_u⟩ := hcb_nz hnz; rw [wp_jump]
            exact hJfail m ⟨by rw [hsome_u] at hpure_a; exact hpure_a, workState_collapse hm⟩)
          fun hz => ?_
        rw [hcb_z hz] at hpure_a; dsimp only at hpure_a
        obtain ⟨hok_cur2, hm_cur2⟩ := store_ws_cur
          (F := Eq (prfBytes.At prf_ptr) ⋆ R)
          (cur' := prf_ptr + BitVec.ofNat 64 idx2) (by fperm hm)
        rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok_cur2, ?_⟩
        rw [wp_load]; refine ⟨_, load_ws_pcur hm_cur2, ?_⟩
        let c_ptr := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
        refine wp_call_ret1 _ _ _
          (hReadAddLits _ _ _ _ ⟨c, prf_ptr, prfBytes, idx2, poolUsed, poolRem, ptrs, table,
            PoolUsed, R, rfl, hprf_fit, hidx2_le, by fperm hm_cur2, fun r m1 hr => hr⟩) ?_
        rintro lstat m1 hread_res; rw [hbs2_drop] at hread_res
        cases hread_eq : readAddLitsPure c.mv poolRem bs2 with
        | none =>
          rw [hread_eq] at hread_res hpure_a; obtain ⟨rfl, hm1_reg⟩ := hread_res
          exact wp_cnel_jnz (fun h => absurd rfl h) fun _ => by
            rw [wp_jump]; exact hJfail m1 ⟨hpure_a, hm1_reg⟩
        | some val3 =>
          rcases val3 with ⟨clits, poolRem', bs3⟩
          rw [hread_eq] at hread_res hpure_a; dsimp only at hpure_a
          obtain ⟨hlstat, hbs3_drop, hidx3_le, _, hc_ptr_nz, hclits_v, hm1⟩ := hread_res
          rw [eq_comm] at hbs3_drop
          let idx3 := prfBytes.length - bs3.length
          have hlstat_nz : lstat ≠ 0 := by rw [hlstat]; split <;> decide
          refine wp_cnel_jnz (fun _ => ?_) (fun h => absurd h hlstat_nz)
          let PoolUsed1 := PoolUsed ⋆ ZeroTermInts c_ptr clits
          refine wp_call_ret1 _ _ _
            (hRupCheck _ _ _ _ ⟨c, uid / 2, c_ptr, prf_ptr, prfBytes, idx3,
              poolUsed + (clits.length + 1), poolRem', clits, ptrs, table, PoolUsed1, R,
              rfl, hid_lt_cap, hprf_fit, hidx3_le, hclits_v, ⟨PoolUsed, by sep_perm⟩, hm1,
              fun r m2 hr => hr⟩) ?_
          rintro rok m2 hrup_res; rw [hbs3_drop] at hrup_res
          cases hrup_eq : clauseCheckPure c.mv (uid / 2) clits table bs3 with
          | none =>
            rw [hrup_eq] at hrup_res hpure_a; obtain ⟨rfl, hm2_reg⟩ := hrup_res
            exact wp_cnel_jnz (fun h => absurd rfl h) fun _ => by
              rw [wp_jump]; exact hJfail m2 ⟨hpure_a, hm2_reg⟩
          | some bs4 =>
            rw [hrup_eq] at hrup_res hpure_a
            obtain ⟨rfl, hbs4_drop, hidx4_le, hm2⟩ := hrup_res
            let idx4 := prfBytes.length - bs4.length
            have hlstat2_iff : (lstat = (2 : BitVec 64)) ↔ clits.isEmpty = true := by
              rw [hlstat]; cases clits.isEmpty <;> decide
            refine wp_cnel_jnz (fun _ => ?_) (fun h => by cases h)
            refine wp_ceql_jnz
              (fun h2 => by
                simp only [hlstat2_iff.mp h2, ↓reduceIte] at hpure_a
                rw [wp_ret]; dsimp only [vals, Arg.val]
                exact hQ 1 m2 (by simp [hpure_a]) (workState_collapse hm2))
              fun hn2 => ?_
            have hnemp' : clits.isEmpty = false := by
              cases hb : clits.isEmpty
              · rfl
              · exact absurd (hlstat2_iff.mpr hb) hn2
            simp only [hnemp', Bool.false_eq_true, ↓reduceIte] at hpure_a
            have htr_new := tableRel_set_some (id := uid / 2) hc_ptr_nz hclits_v
              ⟨PoolUsed, by sep_perm⟩ (workState_tableRel hm2)
            obtain ⟨hok_cb, hm3⟩ := workState_store_cb hid_lt_cap htr_new hm2
            rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok_cb, ?_⟩
            rw [wp_jump]
            have hbs3_lt := readAddLitsPure_lt hread_eq
            have hbs4_lt := clauseCheckPure_lt hrup_eq
            have hidx4_gt : idx < idx4 := by dsimp only [idx4, idx2] at hidx2_gt ⊢; wnf_omega
            refine ih ⟨idx4, poolUsed + (clits.length + 1), poolRem', ptrs.set (uid / 2) c_ptr,
                table.set (uid / 2) (some clits), PoolUsed1⟩ _
              (by dsimp only; wnf_omega) ⟨hidx4_le, ?_, hm3⟩
            rw [hpure_a, show prfBytes.drop idx4 = bs4 from hbs4_drop.symm]
            exact checkPrfAux_fuel_irrel (by rw [List.length_drop]; wnf_omega) (by wnf_omega)
      · dsimp only [Arg.val] at hn97
        have htag_not97 : (prfBytes[idx] == 97) = false :=
          beq_false_of_ne fun h => hn97 (bv64_u8_eq.mpr h)
        refine wp_ceql_jnz (fun h100 => ?_) fun hn100 => ?_
        · dsimp only [Arg.val] at h100
          have htag100 : (prfBytes[idx] == 100) = true := beq_iff_eq.mpr (bv64_u8_eq.mp h100)
          have hpure_d : checkPrfPure c.mv c.nc poolRem0 table0 prfBytes =
              match delLoopAux ((prfBytes.drop (idx + 1)).length + 1) c.cap table
                  (prfBytes.drop (idx + 1)) with
              | none => false
              | some (table', bs2) =>
                checkPrfAux (prfBytes.drop idx).length c.mv c.nc poolRem table' bs2 := by
            rw [hpure, hdrop_idx]; dsimp only [checkPrfAux]
            simp only [htag_not97, htag100, hlen_cap, Bool.false_eq_true, ↓reduceIte,
              ← hdrop_idx]; rfl
          refine wp_while_state1
            (fun st : DelLoopSt => prf_ptr + BitVec.ofNat 64 st.didx)
            (fun st : DelLoopSt => prfBytes.length - st.didx)
            (fun st dm => idx + 1 ≤ st.didx ∧ st.didx ≤ prfBytes.length ∧
              delLoopAux ((prfBytes.drop (idx + 1)).length + 1) c.cap table
                (prfBytes.drop (idx + 1)) =
                delLoopAux ((prfBytes.drop st.didx).length + 1) c.cap st.dtable
                  (prfBytes.drop st.didx) ∧
              (Eq (prfBytes.At prf_ptr) ⋆
                WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx)
                  st.dptrs st.dtable PoolUsed ⋆ R) dm)
            (fun Jdel hJdel => by
              rw [wp_jump]; dsimp only [vals, Arg.val]
              exact hJdel ⟨idx + 1, ptrs, table⟩ m ⟨Nat.le_refl _, hidx_lt, rfl, hm⟩)
            fun Jdel ⟨didx, dptrs, dtable⟩ dm ⟨hdidx_lo, hdidx_hi, hdel_eq, hdm⟩ ih_del => by
              dsimp only at hdidx_lo hdidx_hi hdel_eq hdm; dsimp only [Blocks.get_here]
              have hdm_prf : (Eq (prfBytes.At prf_ptr) ⋆
                  (WorkState c poolUsed poolRem (prf_ptr + BitVec.ofNat 64 idx)
                    dptrs dtable PoolUsed ⋆ R)) dm := by fperm hdm
              have hfail_del : delLoopAux ((prfBytes.drop didx).length + 1) c.cap dtable
                  (prfBytes.drop didx) = none → Jfail () dm :=
                fun hdn => hJfail dm ⟨by rw [hpure_d, hdel_eq, hdn], workState_collapse hdm⟩
              refine readLeb128_spec hprf_fit hdidx_hi rfl rfl hdm_prf
                (fun hleb_none => hfail_del (by dsimp only [delLoopAux]; rw [hleb_none]))
                fun u bs_d hleb_u hu_lt hlt_d hbsd_drop _ => ?_
              have hu64 : u < 2 ^ 64 := Nat.lt_trans hu_lt (by decide : 2 ^ 28 < 2 ^ 64)
              have hdid64 : u / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu64
              rw [eq_comm] at hbsd_drop
              let didx2 := prfBytes.length - bs_d.length
              have hdidx2_le : didx2 ≤ prfBytes.length := Nat.sub_le _ _
              refine wp_ceql_jnz
                (fun huz => by
                  have hu0 : u = 0 := (bv_eq_zero_iff hu64).mp huz; subst hu0
                  obtain ⟨hok_dcur, hdm_cur⟩ := store_ws_cur
                    (F := Eq (prfBytes.At prf_ptr) ⋆ R)
                    (cur' := prf_ptr + BitVec.ofNat 64 didx2) (by fperm hdm)
                  rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok_dcur, ?_⟩
                  rw [wp_jump]
                  have hdel_done : delLoopAux ((prfBytes.drop (idx + 1)).length + 1) c.cap table
                      (prfBytes.drop (idx + 1)) = some (dtable, bs_d) := by
                    rw [hdel_eq]; dsimp only [delLoopAux]; rw [hleb_u]; rfl
                  refine ih ⟨didx2, poolUsed, poolRem, dptrs, dtable, PoolUsed⟩ _
                    (by rw [List.length_drop] at hlt_d; dsimp only [didx2]; wnf_omega)
                    ⟨hdidx2_le, ?_, by fperm hdm_cur⟩
                  rw [hpure_d, hdel_done, show prfBytes.drop didx2 = bs_d from hbsd_drop]
                  rw [List.length_drop] at hlt_d
                  exact checkPrfAux_fuel_irrel (by rw [List.length_drop]; wnf_omega)
                    (by rw [← hbsd_drop, List.length_drop]; wnf_omega))
                fun hnuz => ?_
              have hu_ne0 : u ≠ 0 := fun h => hnuz ((bv_eq_zero_iff hu64).mpr h)
              rcases Nat.exists_eq_succ_of_ne_zero hu_ne0 with ⟨u1, rfl⟩
              have hev_iff : (BitVec.ofNat 64 (u1 + 1) &&& (1 : BitVec 64)) = 0 ↔
                  (u1 + 1) % 2 = 0 := by
                rw [bv_and_one hu64,
                  bv_eq_zero_iff (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              refine wp_cnel_jnz
                (fun hne => by
                  have ho : ((u1 + 1) % 2 != 0) = true :=
                    bne_iff_ne.mpr fun h => hne (hev_iff.mpr h)
                  rw [wp_jump]
                  exact hfail_del (by
                    dsimp only [delLoopAux]; rw [hleb_u]; simp only [ho, ↓reduceIte]))
                fun heq => ?_
              have hdeven' : ((u1 + 1) % 2 != 0) = false :=
                bne_eq_false_iff_eq.mpr (hev_iff.mp heq)
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [show BitVec.ofNat 64 (u1 + 1) >>> (BitVec.toNat (1 : BitVec 64) % 64) =
                BitVec.ofNat 64 ((u1 + 1) / 2) from bv_shr_one hu64]
              refine wp_ceql_jnz
                (fun hdz => by
                  have hdid0 : (u1 + 1) / 2 = 0 := (bv_eq_zero_iff hdid64).mp hdz
                  rw [wp_jump]
                  exact hfail_del (by
                    dsimp only [delLoopAux]; rw [hleb_u]
                    simp only [hdeven', hdid0, beq_self_eq_true, Bool.true_or,
                      Bool.false_eq_true, ↓reduceIte]))
                fun hndz => ?_
              have hdid_nz : ((u1 + 1) / 2 == 0) = false :=
                beq_false_of_ne fun h => hndz ((bv_eq_zero_iff hdid64).mpr h)
              refine wp_cultl_nat_jnz rfl rfl hdid64 hcap_bound (fun hdid_lt_cap => ?_)
                (fun hdid_ge_cap => by
                  rw [wp_jump]
                  exact hfail_del (by
                    dsimp only [delLoopAux]; rw [hleb_u]
                    simp only [hdeven', hdid_nz, hdid_ge_cap, decide_false, Bool.not_false,
                      Bool.or_true, Bool.false_eq_true, ↓reduceIte]))
              have hsh_did :
                  BitVec.ofNat 64 ((u1 + 1) / 2) <<< (BitVec.toNat (3 : BitVec 64) % 64) =
                    BitVec.ofNat 64 (8 * ((u1 + 1) / 2)) := by
                change BitVec.ofNat 64 ((u1 + 1) / 2) <<< (3 : Nat) = _
                rw [bv_shl_ofNat hdid64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
              obtain ⟨v_cb, hload_cb, hcb_nz, hcb_z⟩ := ws_cb_lookup hdid_lt_cap hdm
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]; rw [hsh_did]
              rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
              rw [wp_load]; refine ⟨_, hload_cb, ?_⟩
              refine wp_cnel_jnz
                (fun hnz => by
                  obtain ⟨dlits, hdget_eq⟩ := hcb_nz hnz
                  have hdtr_new := tableRel_set_none (did := (u1 + 1) / 2) (workState_tableRel hdm)
                  obtain ⟨hok_dcb, hdm2⟩ := workState_store_cb hdid_lt_cap hdtr_new hdm
                  rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok_dcb, ?_⟩
                  rw [wp_jump]; dsimp only [vals, Arg.val]
                  rw [List.length_drop] at hlt_d
                  refine ih_del ⟨didx2, dptrs.set ((u1 + 1) / 2) 0,
                      dtable.set ((u1 + 1) / 2) none⟩ _
                    (by dsimp only [didx2]; wnf_omega)
                    ⟨by dsimp only [didx2]; wnf_omega, hdidx2_le, ?_, hdm2⟩
                  conv =>
                    lhs; rw [hdel_eq]; dsimp only [delLoopAux]; rw [hleb_u]
                    simp only [hdeven', hdid_nz, hdid_lt_cap, decide_true, Bool.not_true,
                      Bool.false_or, Bool.false_eq_true, ↓reduceIte, hdget_eq]
                  rw [show prfBytes.drop didx2 = bs_d from hbsd_drop]
                  exact delLoopAux_fuel_irrel (by rwa [List.length_drop]) (by wnf_omega))
                (fun hz => by
                  rw [wp_jump]
                  exact hfail_del (by
                    dsimp only [delLoopAux]; rw [hleb_u]
                    simp only [hdeven', hdid_nz, hdid_lt_cap, decide_true, Bool.not_true,
                      Bool.false_or, Bool.false_eq_true, ↓reduceIte, hcb_z hz]))
        · dsimp only [Arg.val] at hn100
          have htag_not100 : (prfBytes[idx] == 100) = false :=
            beq_false_of_ne fun h => hn100 (bv64_u8_eq.mpr h)
          rw [wp_jump]
          exact hJfail m ⟨by
            rw [hpure, hdrop_idx]; dsimp only [checkPrfAux]
            simp only [htag_not97, htag_not100, Bool.false_eq_true, ↓reduceIte],
            workState_collapse hm⟩

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
