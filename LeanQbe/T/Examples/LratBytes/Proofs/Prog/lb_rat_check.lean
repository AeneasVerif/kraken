/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- c0-scc: lb_rat_exhaustive lb_rat_check

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.PropState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors

/-!
# WP Soundness Proofs for `lb_rat_exhaustive` & `lb_rat_check`
(`LratBytes.Proofs.Prog.lb_rat_check`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Internal.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.LratBytes

/-! ## 1. `lb_rat_exhaustive_wp` -/

private theorem ratExhaustiveAux_step {cap k : Nat} {negPivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8} (hk : k < cap) :
    ratExhaustiveAux cap negPivot table bs k =
      match table[k]? with
      | some (some alits) =>
        if clauseContainsPure negPivot alits then
          if hintHasNegPure (2 * k + 1) bs then ratExhaustiveAux cap negPivot table bs (k + 1)
          else false
        else ratExhaustiveAux cap negPivot table bs (k + 1)
      | _ => ratExhaustiveAux cap negPivot table bs (k + 1) := by
  rw [ratExhaustiveAux]; simp only [hk, ↓reduceDIte]; rfl

private theorem ratExhaustiveAux_done {cap : Nat} {negPivot : BitVec 64}
    {table : List (Option (List (BitVec 64)))} {bs : List UInt8} :
    ratExhaustiveAux cap negPivot table bs cap = true := by
  rw [ratExhaustiveAux]; dsimp only
  split
  · exact absurd ‹_› (Nat.lt_irrefl cap)
  · rfl

/-- Canonical WP proof for `lb_rat_exhaustive` against `lbRatExhaustiveSpec`. -/
public theorem lb_rat_exhaustive_wp (Γ : Env) :
    ∀ args m Q X, lbRatExhaustiveSpec args m Q X → Func.wp Γ lbRatExhaustive args m Q X := by
  rintro _ m Q X ⟨c, idx_rs, neg_pivot, prf_ptr, pcur, cur, prfBytes, ptrs, table,
    PoolUsed, R, rfl, hprf_fit, hidx_rs, _hnp0, htbl, hm, hQ⟩
  unfold lbRatExhaustive Func.wp
  obtain ⟨hplen, htlen, hrel⟩ := htbl
  have hcap61 : c.cap < 2 ^ 61 := by
    have := c.fit_active; unfold WorkCfg.activeBytes at this; wnf_omega
  have hcap64 : c.cap < 2 ^ 64 := Nat.lt_trans hcap61 (by decide : 2 ^ 61 < 2 ^ 64)
  have hm_hdr : (word8Array c.hdr (c.hdrWords pcur cur) ⋆
      (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆ R)) m := by fperm hm
  refine wp_ws_hdr_load 2 (BitVec.ofNat 64 c.cap) (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 6 c.cb (by decide) rfl rfl hm_hdr ?_
  clear hm_hdr
  refine wp_join0 (fun m' => m' = m ∧
      ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) = false)
    (fun _ m' ⟨rfl, hf⟩ => by
      dsimp only [Blocks.get_here]; frecipe wpRet; exact hQ 0 (by fsimp [lbCond, hf])) ?_
  intro Jfail hJfail
  have hc_pos : 1 ≤ c.cap := by have := c.hnc_cap; wnf_omega
  refine wp_while_state (fun k => (BitVec.ofNat 64 k, ())) (fun k => c.cap - k)
    (fun k m' => 1 ≤ k ∧ k ≤ c.cap ∧ m' = m ∧
      ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
        ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) k)
    (fun J hJ => by frecipe wpJump; exact hJ 1 m ⟨Nat.le_refl _, hc_pos, rfl, rfl⟩)
    fun J k m' ⟨hk1, hkcap, hm_eq, hexh⟩ ih => by
      subst m'; dsimp only [Blocks.get_here]
      have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hkcap hcap64
      refine wp_cultl_nat_jnz rfl rfl hk64 hcap64 (fun hklt => ?_) fun hnklt => ?_
      · have hld_cb := load_word8Array (a := c.cb) (xs := ptrs) (m := m) (hplen ▸ hklt)
          (R := Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆ PoolUsed ⋆ R)
          (by fperm hm)
        refine wp_idx8_load hk64 hld_cb ?_
        rw [ratExhaustiveAux_step hklt] at hexh
        have hri := hrel k hklt
        cases htk : table[k]'(htlen ▸ hklt) <;> rw [htk] at hri
        · have hexh' : ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
              ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1) := by
            rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk] at hexh; exact hexh
          refine wp_cnel_jnz (fun h => absurd hri h) fun _ => ?_
          frecipe wpLetB; frecipe wpJump
          rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from bv_add_ofNat k 1]
          exact ih (k + 1) m (by wnf_omega) ⟨by wnf_omega, hklt, rfl, hexh'⟩
        · rename_i alits
          rw [List.getElem?_eq_getElem (htlen ▸ hklt), htk] at hexh; dsimp only at hexh
          obtain ⟨hpt_nz, hal_val, R_k, hpu_eq⟩ := hri
          refine wp_cnel_jnz (fun _ => ?_) (fun h => absurd h hpt_nz)
          refine wp_join0 (fun m' => m' = m ∧
              ratExhaustivePure c.cap neg_pivot table (prfBytes.drop idx_rs) =
                ratExhaustiveAux c.cap neg_pivot table (prfBytes.drop idx_rs) (k + 1))
            (fun _ m'' ⟨hm_eq'', hnext⟩ => by
              subst m''; dsimp only [Blocks.get_here]
              frecipe wpLetB; frecipe wpJump
              rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from bv_add_ofNat k 1]
              exact ih (k + 1) m (by wnf_omega) ⟨by wnf_omega, hklt, rfl, hnext⟩) ?_
          intro Jnext hJnext
          refine wp_join0 (fun m' => m' = m ∧ clauseContainsPure neg_pivot alits = true)
            (fun _ m'' ⟨hm_eq'', hcc⟩ => by
              subst m''; dsimp only [Blocks.get_here]
              have h2k1_64 : 2 * k + 1 < 2 ^ 64 := by wnf_omega
              have hsh : BitVec.ofNat 64 k <<< (BitVec.toNat (1 : BitVec 64) % 64) + 1 =
                  BitVec.ofNat 64 (2 * k + 1) := by
                change BitVec.ofNat 64 k <<< (1 : Nat) + 1 = _
                apply BitVec.eq_of_toNat_eq; wnf_omega
              fsimp [lbCond, hcc] at hexh
              frecipe wpLetB; frecipe wpLetB; rw [hsh]
              refine wp_while_state (fun hidx => (prf_ptr + BitVec.ofNat 64 hidx, ()))
                (fun hidx => prfBytes.length - hidx)
                (fun hidx m' => hidx ≤ prfBytes.length ∧ m' = m ∧
                  hintHasNegPure (2 * k + 1) (prfBytes.drop idx_rs) =
                    hintHasNegPure (2 * k + 1) (prfBytes.drop hidx))
                (fun J hJ => by frecipe wpJump; exact hJ idx_rs m ⟨hidx_rs, rfl, rfl⟩)
                fun J hidx m' ⟨hle, hm_e, hh⟩ ihh => by
                  subst m'; dsimp only [Blocks.get_here]
                  refine readLeb128_spec hprf_fit hle rfl rfl (by fperm hm)
                    (fun hnone => hJfail m ⟨rfl, by
                      rw [hh, hintHasNegPure_of_read_none hnone] at hexh; exact hexh⟩)
                    fun u bs' hleb hu28 hlt_leb hdrop _ => ?_
                  rw [List.length_drop] at hlt_leb
                  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu28 (by decide : 2 ^ 28 < 2 ^ 64)
                  have hu_eq_iff : BitVec.ofNat 64 u = BitVec.ofNat 64 (2 * k + 1) ↔
                      u = 2 * k + 1 :=
                    ⟨fun heq => by
                      have ht := congrArg BitVec.toNat heq
                      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu64,
                        Nat.mod_eq_of_lt h2k1_64] using ht,
                     fun h => h ▸ rfl⟩
                  refine wp_ceql_jnz
                    (fun huz => by
                      have hu0 : u = 0 := (bv_eq_zero_iff hu64).mp huz
                      subst hu0; rw [wp_jump]
                      exact hJfail m ⟨rfl, by
                        rw [hintHasNegPure_of_read_zero hleb] at hh; simpa [hh] using hexh⟩)
                    fun hnuz => ?_
                  have hu0 : u ≠ 0 := fun h => hnuz ((bv_eq_zero_iff hu64).mpr h)
                  refine wp_ceql_jnz
                    (fun hhit => by
                      obtain rfl := hu_eq_iff.mp hhit; rw [wp_jump]
                      exact hJnext m ⟨rfl, by
                        rw [hintHasNegPure_head hleb hu0] at hh; simpa [hh] using hexh⟩)
                    (fun hmiss => by
                      have hne : u ≠ 2 * k + 1 := fun heq => hmiss (hu_eq_iff.mpr heq)
                      have hh' := hh.trans (hintHasNegPure_step hleb hu0 hne)
                      rw [hdrop] at hh'; frecipe wpJump
                      exact ihh (prfBytes.length - bs'.length) m (by wnf_omega)
                        ⟨Nat.sub_le _ _, rfl, hh'⟩)) ?_
          intro Jfind hJfind
          have hm_al : (ZeroTermInts (ptrs[k]'(hplen ▸ hklt)) alits ⋆
              (Eq (prfBytes.At prf_ptr) ⋆ word8Array c.hdr (c.hdrWords pcur cur) ⋆
                word8Array c.cb ptrs ⋆ R_k ⋆ R)) m := by rw [hpu_eq] at hm; fperm hm
          have h32 : ∀ x ∈ alits, IsInt32 x := fun x hx => (hal_val x hx).1
          have hne0 : ∀ x ∈ alits, x ≠ 0 := fun x hx => (hal_val x hx).2.1
          refine wp_while_state
            (fun i => (ptrs[k]'(hplen ▸ hklt) + BitVec.ofNat 64 (4 * i), ()))
            (fun i => alits.length - i)
            (fun i m' => i ≤ alits.length ∧ m' = m ∧
              clauseContainsPure neg_pivot alits = clauseContainsPure neg_pivot (alits.drop i))
            (fun J hJ => by
              frecipe wpJump
              simpa only [Nat.mul_zero, BitVec.add_zero] using hJ 0 m ⟨Nat.zero_le _, rfl, rfl⟩)
            fun J i m' ⟨hi, hm_e, hcc⟩ ihl => by
              subst m'; dsimp only [Blocks.get_here]
              refine wp_zeroTerm_jnz hi h32 hne0 hm_al (fun hlt => ?_) fun heq => ?_
              · have hlit := hal_val alits[i] (List.getElem_mem hlt)
                rw [List.drop_eq_getElem_cons hlt, clauseContainsPure] at hcc
                frecipe wpLetC; rw [sext32 _ hlit.1]
                refine wp_ceql_jnz
                  (fun heq_np => by
                    dsimp only [Arg.val] at heq_np; rw [wp_jump]
                    exact hJfind m ⟨rfl, by simpa [heq_np] using hcc⟩)
                  (fun hne_np => by
                    dsimp only [Arg.val] at hne_np
                    fsimp [lbCond, beq_eq_false_iff_ne.mpr hne_np] at hcc
                    frecipe wpLetB; rw [ptr4]; frecipe wpJump
                    exact ihl (i + 1) m (by wnf_omega) ⟨hlt, rfl, hcc⟩)
              · subst heq; rw [List.drop_length, clauseContainsPure] at hcc; rw [wp_jump]
                exact hJnext m ⟨rfl, by simpa [hcc] using hexh⟩
      · obtain rfl : k = c.cap := by wnf_omega
        rw [ratExhaustiveAux_done] at hexh; frecipe wpRet; exact hQ 1 (by rw [hexh]; rfl)

/-! ## 2. `lb_rat_check_wp` -/

private structure RatLoopSt where (idx fuel : Nat)
private structure RatSubSt where
  (idx : Nat) (te : BitVec 64) (assign : Assignment) (extTrail tf : List (BitVec 64)) (fuel : Nat)
private structure RatRextSt where
  (i : Nat) (te : BitVec 64) (assign : Assignment) (extTrail tf : List (BitVec 64))
private structure SubIdoneSt where
  (unit te : BitVec 64) (assign : Assignment) (extTrail tf : List (BitVec 64))

private theorem ratLoopStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Jfail : Cont []} {c : WorkCfg} {prf_ptr pcur cur0 te : BitVec 64} {poolRem idx : Nat}
    {prfBytes : List UInt8} {assign : Assignment} {trail tf ptrs : List (BitVec 64)}
    {table : List (Option (List (BitVec 64)))} {PoolUsed R : Mem 64 → Prop} {m' : Mem 64}
    {kZero : BitVec 64 → Expr Val Cont rs} {kEven : BitVec 64 → Expr Val Cont rs}
    {kOdd : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hprf_fit : prf_ptr.toNat + prfBytes.length < 2 ^ 64) (hcap64 : c.cap < 2 ^ 64)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed) (hidx : idx ≤ prfBytes.length)
    (hm' : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)))) m')
    (hfail_leb : readLeb128Pure (prfBytes.drop idx) = none → Jfail () m')
    (hzero : ∀ bs', readLeb128Pure (prfBytes.drop idx) = some (0, bs') →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      wp Γ Q X (kZero (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m')
    (hfail_even : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (u_pred + 1) % 2 = 0 →
      (¬ ((u_pred + 1) / 2 < c.cap) ∨ table[(u_pred + 1) / 2]? = some none) → Jfail () m')
    (heven_ok : ∀ u_pred bs' alits,
      readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      bs'.length < (prfBytes.drop idx).length →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      (u_pred + 1) % 2 = 0 → (u_pred + 1) / 2 < c.cap →
      table[(u_pred + 1) / 2]? = some (some alits) →
      wp Γ Q X (kEven (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m')
    (hfail_odd : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (u_pred + 1) % 2 = 1 →
      (¬ ((u_pred + 1) / 2 < c.cap) ∨ table[(u_pred + 1) / 2]? = some none) → Jfail () m')
    (hodd_ok : ∀ u_pred bs' dlits R_d,
      readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      bs'.length < (prfBytes.drop idx).length →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      (u_pred + 1) % 2 = 1 → (u_pred + 1) / 2 < c.cap →
      table[(u_pred + 1) / 2]? = some (some dlits) → (∀ x ∈ dlits, IsValidLit c.mv x) →
      ∀ dls, PoolUsed = (ZeroTermInts dls dlits ⋆ R_d) →
      wp Γ Q X (kOdd dls (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m') :
    wp Γ Q X
      (readLeb128 Jfail (prf_ptr + BitVec.ofNat 64 idx)
        (prf_ptr + BitVec.ofNat 64 prfBytes.length)
        fun u p2 => tqbe {
          %uz:b = ceql ⟨.var u⟩, 0
          jnz %uz, { ⟨kZero p2⟩ }, {
            %odd:l = and ⟨.var u⟩, 1
            %is_even:b = ceql %odd, 0
            jnz %is_even, {
              %aid:l = shr ⟨.var u⟩, 1
              %lt_cap:b = cultl %aid, ⟨.var (BitVec.ofNat 64 c.cap)⟩
              jnz %lt_cap, {
                %off:l = shl %aid, 3
                %slot:l = add ⟨.var c.cb⟩, %off
                %als:l = load %slot
                %act:b = cnel %als, 0
                jnz %act, { ⟨kEven p2⟩ }, { ⟨.jump Jfail ()⟩ }
              }, { ⟨.jump Jfail ()⟩ }
            }, {
              %rid:l = shr ⟨.var u⟩, 1
              %rlt:b = cultl %rid, ⟨.var (BitVec.ofNat 64 c.cap)⟩
              jnz %rlt, {
                %roff:l = shl %rid, 3
                %rslot:l = add ⟨.var c.cb⟩, %roff
                %dls:l = load %rslot
                %ract:b = cnel %dls, 0
                jnz %ract, { ⟨kOdd dls p2⟩ }, { ⟨.jump Jfail ()⟩ }
              }, { ⟨.jump Jfail ()⟩ } } } }) m' := by
  refine readLeb128_spec hprf_fit hidx rfl rfl (pstate_wsRupRest_prf hm') hfail_leb
    fun u bs' hleb hu hlt hbs' _ => ?_
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
  have hidx'_le : prfBytes.length - bs'.length ≤ prfBytes.length := Nat.sub_le _ _
  refine wp_ceql_jnz
    (fun huz => by
      have hu0 : u = 0 := (bv_eq_zero_iff hu64).mp huz
      subst hu0; exact hzero bs' hleb hbs' hidx'_le)
    fun hnuz => ?_
  have hu_ne0 : u ≠ 0 := fun h => hnuz ((bv_eq_zero_iff hu64).mpr h)
  rcases Nat.exists_eq_succ_of_ne_zero hu_ne0 with ⟨u_pred, rfl⟩
  have heven_iff := bv_and1_eq_zero_iff hu64
  frecipe wpLetB
  refine wp_ceql_jnz
    (fun heq =>
      let heven := heven_iff.mp heq
      wp_cb_lookup_wsRupRest hu64 (Nat.le_refl _) hcap64 htbl hm'
        (fun hb => by rw [wp_jump]; exact hfail_even u_pred bs' hleb heven hb)
        (fun alits _ _ haid hget _ _ =>
          heven_ok u_pred bs' alits hleb hlt hbs' hidx'_le heven haid hget))
    (fun hne =>
      let hodd := (Nat.mod_two_eq_zero_or_one (u_pred + 1)).resolve_left
        fun h => hne (heven_iff.mpr h)
      wp_cb_lookup_wsRupRest hu64 (Nat.le_refl _) hcap64 htbl hm'
        (fun hb => by rw [wp_jump]; exact hfail_odd u_pred bs' hleb hodd hb)
        (fun dlits R_d dls hrid hget hval hpu_d =>
          hodd_ok u_pred bs' dlits R_d hleb hlt hbs' hidx'_le hodd hrid hget hval dls hpu_d))

/-- Canonical WP proof for `lb_rat_check` against `lbRatCheckSpec`. -/
public theorem lb_rat_check_wp (Γ : Env)
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbRatCheckSpec args m Q X → Func.wp Γ lbRatCheck args m Q X := by
  rintro _ m Q X ⟨c, idx_rs, poolUsed, poolRem, pivot, te_base, prf_ptr, cur0, prfBytes,
    baseAssign, baseTrail, tf0, ptrs, table, PoolUsed, R, rfl, hprf_fit, hidx_rs, hpiv_v, hsum,
    htbl, hpu, hm, hQ⟩
  unfold lbRatCheck Func.wp
  let pcur : BitVec 64 := c.pbase + BitVec.ofNat 64 (4 * poolUsed)
  have hcap64 : c.cap < 2 ^ 64 := by
    have := c.fit_active; unfold WorkCfg.activeBytes at this; wnf_omega
  have htfit := c.tb_fit
  have ht64 : 4 * (c.mv + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htfit
  have hm_ps := pstate_spec_to_wsRupRest hm
  have hteb : te_base = c.tb + BitVec.ofNat 64 (4 * baseTrail.length) := (pstate_sep.mp hm_ps).1
  have hbase_cov : TrailCoversAssign c.mv baseAssign baseTrail := (pstate_sep.mp hm_ps).2.1
  have hm_hdr : (word8Array c.hdr (c.hdrWords pcur cur0) ⋆
      (Eq (prfBytes.At prf_ptr) ⋆
        PState c.mv c.vb c.tb te_base baseAssign baseTrail tf0 (c.mv + 1) ⋆
        region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
        region c.tlim (c.tBytes - c.tRaw) ⋆ word8Array c.cb ptrs ⋆ PoolUsed ⋆
        region pcur (4 * poolRem) ⋆ R)) m := by dsimp only [pcur]; fperm hm
  clear hm
  refine wp_ws_hdr_load 2 (BitVec.ofNat 64 c.cap) (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 3 c.vb (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 4 c.tb (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 5 c.tlim (by decide) rfl rfl hm_hdr ?_
  refine wp_ws_hdr_load 6 c.cb (by decide) rfl rfl hm_hdr ?_
  clear hm_hdr
  frecipe wpLetB; frecipe wpLetB
  let RatTail : Mem 64 → Prop :=
    wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)
  refine wp_join0 (fun m' =>
      ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
        (prfBytes.drop idx_rs) = none ∧
      (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hnone, hreg⟩ => by
      dsimp only [Blocks.get_here]; frecipe wpRet
      exact hQ 0 m' (by rw [hnone]; exact ⟨rfl, hreg⟩)) ?_
  intro Jfail hJfail
  have goFail : ∀ {te : BitVec 64} {assign : Assignment} {trail tf : List (BitVec 64)}
      {m' : Mem 64},
      ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
        (prfBytes.drop idx_rs) = none →
      (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆ RatTail)) m' →
      Jfail () m' := fun hnone hm' =>
    hJfail _ ⟨hnone, by have hreg := pstate_rupRest_to_region hsum htbl hpu hm'; fperm hreg⟩
  refine wp_while_state (fun st : RatLoopSt => (prf_ptr + BitVec.ofNat 64 st.idx, ()))
    (fun st => st.fuel)
    (fun st m' => ∃ tf, (prfBytes.drop st.idx).length < st.fuel ∧ st.idx ≤ prfBytes.length ∧
      ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
        (prfBytes.drop idx_rs) =
      ratLoopAux st.fuel c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
        (prfBytes.drop idx_rs) (prfBytes.drop st.idx) ∧
      (PState c.mv c.vb c.tb te_base baseAssign baseTrail tf (c.mv + 1) ⋆
        (PoolUsed ⋆ RatTail)) m')
    (fun Jrl hJrl => by
      frecipe wpJump
      exact hJrl ⟨idx_rs, (prfBytes.drop idx_rs).length + 1⟩ m
        ⟨tf0, Nat.lt_succ_self _, hidx_rs, rfl, hm_ps⟩)
    fun Jrl ⟨idx, fuel⟩ m' ⟨tf, hfuel_gt, hidx, hpure, hm'⟩ ih => by
      dsimp only at hfuel_gt hidx hpure; dsimp only [Blocks.get_here]
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by wnf_omega⟩
      rw [show (0 : BitVec 64) - pivot = -pivot by simp]
      dsimp only [ratLoopAux] at hpure
      refine ratLoopStep hprf_fit hcap64 htbl hidx hm'
        (fun hnone => goFail (by rw [hnone] at hpure; exact hpure) hm')
        (fun bs' hleb hbs' hidx'_le => by
          rw [hleb] at hpure
          exact wp_call_ratExhaustive_finish hRatExh hprf_fit hidx_rs hpiv_v ht64 hsum htbl hpu hm'
            (fun hex_t m_out hm_out =>
              hQ 1 m_out (by fsimp [lbCond, hex_t] at hpure; rw [hpure]
                             exact ⟨rfl, hbs', hidx'_le, hm_out⟩))
            (fun hex_f => goFail (by fsimp [lbCond, hex_f] at hpure; exact hpure) hm'))
        (fun u_pred bs' hleb heven hbad => by
          rw [hleb] at hpure; fsimp [lbCond, beq_iff_eq.mpr heven] at hpure
          rcases hbad with hge | hnone
          · exact goFail (by fsimp [lbCond, hge] at hpure; exact hpure) hm'
          · exact goFail (by simp only [hnone, ite_self] at hpure; exact hpure) hm')
        (fun u_pred bs' _ hleb _ hbs' hidx'_le heven haid hget => by
          rw [hleb] at hpure; simp only [beq_iff_eq.mpr heven, ↓reduceIte, haid, hget] at hpure
          frecipe wpJump
          exact ih ⟨prfBytes.length - bs'.length, fuel'⟩ m' (by dsimp only; wnf_omega)
            ⟨tf, by dsimp only; rw [← hbs']; wnf_omega, hidx'_le, by rwa [← hbs'], hm'⟩)
        (fun u_pred bs' hleb hodd hbad => by
          rw [hleb] at hpure
          have hev_b : ((u_pred + 1) % 2 == 0) = false := beq_false_of_ne (by rw [hodd]; decide)
          fsimp [lbCond, hev_b] at hpure
          rcases hbad with hge | hnone
          · exact goFail (by fsimp [lbCond, hge] at hpure; exact hpure) hm'
          · exact goFail (by simp only [hnone, ite_self] at hpure; exact hpure) hm')
        (fun u_pred bs' dlits R_d hleb _ hbs' hidx'_le hodd hrid hget hval_d dls hpu_d => by
          rw [hleb] at hpure
          have hev_b : ((u_pred + 1) % 2 == 0) = false := beq_false_of_ne (by rw [hodd]; decide)
          fsimp [lbCond, hev_b, hrid, hget] at hpure
          let idx1 := prfBytes.length - bs'.length
          refine wp_while_state (fun st : RatSubSt =>
              (prf_ptr + BitVec.ofNat 64 st.idx, st.te, ()))
            (fun st => st.fuel)
            (fun st m_w => CleanExt c.mv baseAssign st.assign st.extTrail ∧
              (prfBytes.drop st.idx).length < st.fuel ∧ (prfBytes.drop st.idx).length < fuel' ∧
              st.idx ≤ prfBytes.length ∧
              ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
                  (prfBytes.drop idx_rs) =
                (match ratSubRupAux st.fuel c.mv c.cap table (assignBytes c.mv st.assign)
                    (baseTrail ++ st.extTrail).length (prfBytes.drop st.idx) with
                | none => none
                | some bs'' =>
                  ratLoopAux fuel' c.mv c.cap pivot table (assignBytes c.mv baseAssign)
                    baseTrail.length (prfBytes.drop idx_rs) bs'') ∧
              (PState c.mv c.vb c.tb st.te st.assign (baseTrail ++ st.extTrail) st.tf
                (c.mv + 1) ⋆ (PoolUsed ⋆ RatTail)) m_w)
            (fun Jsub hJsub => by
              have hm'_d : (PState c.mv c.vb c.tb te_base baseAssign baseTrail tf (c.mv + 1) ⋆
                  (ZeroTermInts dls dlits ⋆ (R_d ⋆ RatTail))) m' := by
                rw [hpu_d] at hm'; fperm hm'
              have h32 : ∀ x ∈ dlits, IsInt32 x := fun x hx => (hval_d x hx).1
              have hne0 : ∀ x ∈ dlits, x ≠ 0 := fun x hx => (hval_d x hx).2.1
              refine wp_while_state (fun st : RatRextSt =>
                  (dls + BitVec.ofNat 64 (4 * st.i), st.te, ()))
                (fun st => dlits.length - st.i)
                (fun st m_r => st.i ≤ dlits.length ∧
                  CleanExt c.mv baseAssign st.assign st.extTrail ∧
                  (PState c.mv c.vb c.tb st.te st.assign (baseTrail ++ st.extTrail) st.tf
                    (c.mv + 1) ⋆ (ZeroTermInts dls dlits ⋆ (R_d ⋆ RatTail))) m_r ∧
                  ratExtendPure c.mv (-pivot) dlits (assignBytes c.mv baseAssign)
                      baseTrail.length =
                    ratExtendPure c.mv (-pivot) (dlits.drop st.i) (assignBytes c.mv st.assign)
                      (baseTrail ++ st.extTrail).length)
                (fun Jrext hJrext => by
                  frecipe wpJump
                  simpa only [Nat.mul_zero, BitVec.add_zero] using
                    hJrext ⟨0, te_base, baseAssign, [], tf⟩ m'
                      ⟨Nat.zero_le _, cleanExt_refl _ _, by simpa using hm'_d, by simp⟩)
                fun Jrext ⟨i, te_r, assign_r, extTrail_r, tf_r⟩ m_r
                    ⟨hi_r, hclean_r, hm_r, hext_pure⟩ ihr => by
                  dsimp only at hi_r hclean_r hm_r hext_pure; dsimp only [Blocks.get_here]
                  refine wp_zeroTerm_jnz hi_r h32 hne0 (by framecalc using hm_r)
                    (fun hlt => ?_) fun heq => ?_
                  · have hlit := hval_d dlits[i] (List.getElem_mem hlt)
                    rw [List.drop_eq_getElem_cons hlt] at hext_pure
                    dsimp only [ratExtendPure] at hext_pure
                    frecipe wpLetC; rw [sext32 _ hlit.1]
                    frecipe wpLetB; rw [ptr4]
                    refine wp_ceql_jnz
                      (fun heq_np => by
                        dsimp only [Arg.val] at heq_np; fsimp [lbCond, heq_np] at hext_pure
                        frecipe wpJump
                        exact ihr ⟨i + 1, te_r, assign_r, extTrail_r, tf_r⟩ m_r
                          (by dsimp only; wnf_omega) ⟨hlt, hclean_r, hm_r, hext_pure⟩)
                      fun hne_np => ?_
                    dsimp only [Arg.val] at hne_np
                    fsimp [lbCond, beq_false_of_ne hne_np, assignBytes_getD assign_r hlit]
                      at hext_pure
                    refine assignedLit_pstate hlit hm_r (wp_csltl_jnz (fun hneg => ?_)
                      fun hnneg => ?_)
                    · dsimp only [Arg.val] at hneg; fsimp [lbCond, hneg] at hext_pure
                      frecipe wpJump
                      exact ihr ⟨i + 1, te_r, assign_r, extTrail_r, tf_r⟩ m_r
                        (by dsimp only; wnf_omega) ⟨hlt, hclean_r, hm_r, hext_pure⟩
                    · dsimp only [Arg.val] at hnneg
                      refine wp_csltl_jnz
                        (fun hpos => by
                          dsimp only [Arg.val] at hpos
                          fsimp [lbCond, hnneg, hpos] at hext_pure; rw [hext_pure] at hpure
                          refine partialBacktrack_spec ht64 hteb hbase_cov hclean_r hm_r
                            fun m_bt hm_bt => ?_
                          frecipe wpJump
                          exact ih ⟨idx1, fuel'⟩ m_bt (by dsimp only; wnf_omega)
                            ⟨extTrail_r ++ tf_r,
                              by dsimp only [idx1]; rw [← hbs']; wnf_omega, hidx'_le,
                              by rwa [← hbs'], by rw [hpu_d]; fperm hm_bt⟩)
                        fun hnpos => ?_
                      dsimp only [Arg.val] at hnpos
                      frecipe wpLetB; rw [show (0 : BitVec 64) - dlits[i] = -dlits[i] by simp]
                      have hcases := evalAssignedLit_cases assign_r hlit
                      have hun : assign_r.get? (toLiteral (-dlits[i])).1 = none := by
                        simpa [toLiteral_neg hlit] using (hcases.2.2 ⟨hnneg, hnpos⟩).1
                      have hclean_r' := cleanExt_insert hclean_r (isValidLit_neg hlit) hun
                      refine assignLitChecked_spec (isValidLit_neg hlit) (bvAbs_neg hlit).symm
                        rfl htfit hm_r (fun hfull => ?_) fun m_r' tf_r' hne_len hm_r' => ?_
                      · fsimp [lbCond, hnneg, hnpos, beq_iff_eq.mpr hfull] at hext_pure
                        rw [hext_pure] at hpure
                        exact goFail hpure (by rw [hpu_d]; fperm hm_r)
                      · fsimp [lbCond, hnneg, hnpos, beq_eq_false_iff_ne.mpr hne_len] at hext_pure
                        rw [show (bvAbs dlits[i]).toNat = (toLiteral (-dlits[i])).1 by
                              simp [toLiteral, bvAbs_neg hlit],
                            assignBytes_set_insert c.mv assign_r (isValidLit_neg hlit)]
                          at hext_pure
                        frecipe wpJump
                        exact ihr ⟨i + 1, te_r + 4,
                            assign_r.insert (toLiteral (-dlits[i])).1 (toLiteral (-dlits[i])).2,
                            extTrail_r ++ [-dlits[i]], tf_r'⟩ m_r'
                          (by dsimp only; wnf_omega)
                          ⟨hlt, hclean_r', by rwa [List.append_assoc] at hm_r', by
                            simpa only [List.length_append, List.length_singleton, Nat.add_assoc]
                              using hext_pure⟩
                  · subst heq; rw [List.drop_length] at hext_pure
                    dsimp only [ratExtendPure] at hext_pure; rw [hext_pure] at hpure
                    frecipe wpJump
                    refine hJsub ⟨idx1, te_r, assign_r, extTrail_r, tf_r, bs'.length + 1⟩ m_r ?_
                    have hpure_fin :
                        ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign)
                          baseTrail.length (prfBytes.drop idx_rs) =
                        match ratSubRupAux (bs'.length + 1) c.mv c.cap table
                            (assignBytes c.mv assign_r) (baseTrail ++ extTrail_r).length
                            (prfBytes.drop idx1) with
                        | none => none
                        | some bs'' => ratLoopAux fuel' c.mv c.cap pivot table
                            (assignBytes c.mv baseAssign) baseTrail.length
                            (prfBytes.drop idx_rs) bs'' := by
                      dsimp only [idx1]; rw [← hbs']; exact hpure
                    exact ⟨hclean_r, by dsimp only [idx1]; rw [← hbs']; wnf_omega,
                      by dsimp only [idx1]; rw [← hbs']; wnf_omega, hidx'_le, hpure_fin,
                      by rw [hpu_d]; fperm hm_r⟩)
            fun Jsub ⟨sidx, ste, sassign, sextTrail, stf, sfuel⟩ m_w
                ⟨hclean_w, hfuel_w, hlt_fuel, hidx_w, hpure_w, hm_w⟩ ihs => by
              dsimp only at hclean_w hfuel_w hlt_fuel hidx_w hpure_w hm_w
              dsimp only [Blocks.get_here]
              obtain ⟨sfuel', rfl⟩ : ∃ sfuel', sfuel = sfuel' + 1 := ⟨sfuel - 1, by wnf_omega⟩
              rw [ratSubRupAux_succ] at hpure_w
              refine rupHintStep (Nat.le_refl _) hprf_fit htbl hidx_w hm_w
                (fun hnone => goFail (by rw [hnone] at hpure_w; exact hpure_w) hm_w)
                (fun _ hleb _ _ => by
                  rw [wp_jump]; exact goFail (by rw [hleb] at hpure_w; exact hpure_w) hm_w)
                (fun u_pred' _ hleb hodd => by
                  rw [wp_jump]; rw [hleb] at hpure_w
                  fsimp [lbCond, bne_iff_ne.mpr hodd] at hpure_w
                  exact goFail hpure_w hm_w)
                (fun u_pred' _ hleb hev hbad => by
                  rw [hleb] at hpure_w; fsimp [lbCond, bne_eq_false_iff_eq.mpr hev] at hpure_w
                  rcases hbad with hge' | hnone'
                  · exact goFail (by fsimp [lbCond, hge'] at hpure_w; exact hpure_w) hm_w
                  · exact goFail (by simp only [hnone', ite_self] at hpure_w; exact hpure_w) hm_w)
                (fun u_pred' bs'' alits R_a hleb _ hbs'' hidx''_le heven' haid hsome
                    hval_a _ hpu_a => by
                  rw [hleb] at hpure_w
                  fsimp [lbCond, bne_eq_false_iff_eq.mpr heven', haid, hsome] at hpure_w
                  let sidx' := prfBytes.length - bs''.length
                  refine wp_join_state (fun st : SubIdoneSt => (st.unit, st.te, ()))
                    (fun st m_i => CleanExt c.mv baseAssign st.assign st.extTrail ∧
                      rupInnerPure c.mv alits 0 (assignBytes c.mv sassign)
                          (baseTrail ++ sextTrail).length =
                        some (st.unit, assignBytes c.mv st.assign,
                          (baseTrail ++ st.extTrail).length) ∧
                      (PState c.mv c.vb c.tb st.te st.assign (baseTrail ++ st.extTrail) st.tf
                        (c.mv + 1) ⋆ (PoolUsed ⋆ RatTail)) m_i)
                    (fun _ ⟨unit, t2, assign2, extTrail2, tf2⟩ m_i
                        ⟨hclean2, hinner_ok, hm_i⟩ => by
                      dsimp only [Blocks.get_here] at hclean2 hinner_ok hm_i ⊢
                      simp only [hinner_ok] at hpure_w
                      refine wp_cnel_jnz
                        (fun hunz => by
                          dsimp only [Arg.val] at hunz
                          fsimp [lbCond, bne_iff_ne.mpr hunz] at hpure_w
                          frecipe wpJump
                          exact ihs ⟨sidx', t2, assign2, extTrail2, tf2, sfuel'⟩ m_i
                            (by dsimp only; wnf_omega)
                            ⟨hclean2, by dsimp only [sidx']; rw [← hbs'']; wnf_omega,
                              by dsimp only [sidx']; rw [← hbs'']; wnf_omega, hidx''_le,
                              by dsimp only [sidx']; rw [← hbs'']; exact hpure_w, hm_i⟩)
                        (fun huz => by
                          dsimp only [Arg.val] at huz
                          fsimp [lbCond, bne_eq_false_iff_eq.mpr huz] at hpure_w
                          refine partialBacktrack_spec ht64 hteb hbase_cov hclean2 hm_i
                            fun m_bt hm_bt => ?_
                          frecipe wpJump
                          exact ih ⟨sidx', fuel'⟩ m_bt (by dsimp only; wnf_omega)
                            ⟨extTrail2 ++ tf2,
                              by dsimp only [sidx']; rw [← hbs'']; wnf_omega, hidx''_le,
                              by dsimp only [sidx']; rw [← hbs'']; exact hpure_w, hm_bt⟩))
                    (fun Jsidone hJsidone =>
                      rupInner_ext_spec (R := R_a ⋆ RatTail) hval_a rfl htfit hclean_w
                        (by rw [hpu_a] at hm_w; fperm hm_w)
                        (fun m_i t2 assign2 extTrail2 tf2 _ hinner_none hm_in => by
                          simp only [hinner_none] at hpure_w
                          exact goFail hpure_w (by rw [hpu_a]; fperm hm_in))
                        (fun m_i unit t2 assign2 extTrail2 tf2 hclean2 hinner_ok hm_in =>
                          hJsidone ⟨unit, t2, assign2, extTrail2, tf2⟩ m_i
                            ⟨hclean2, hinner_ok, by rw [hpu_a]; fperm hm_in⟩))))

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
