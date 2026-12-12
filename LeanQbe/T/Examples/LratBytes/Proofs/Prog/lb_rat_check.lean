/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_check
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_rat_exhaustive
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.PropState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import Kraken.Separation
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `lb_rat_check` (`LratBytes.Proofs.Prog.lb_rat_check`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Std.Tactic.BVDecide.LRAT.Internal
open LeanQbe.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

private theorem ratSubRupAux_succ (fuel mv cap : Nat)
    (table : List (Option (List (BitVec 64)))) (vals : List (BitVec 64))
    (trailLen : Nat) (bs : List UInt8) :
    ratSubRupAux (fuel + 1) mv cap table vals trailLen bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, _) => none
      | some (u, bs') =>
        if u % 2 != 0 then none
        else if u / 2 < cap then
          match table[u / 2]? with
          | some (some alits) =>
            match rupInnerPure mv alits 0 vals trailLen with
            | none => none
            | some (unit, vals', trailLen') =>
              if unit != 0 then ratSubRupAux fuel mv cap table vals' trailLen' bs'
              else some bs'
          | _ => none
        else none := rfl

private theorem ratLoopAux_succ (fuel mv cap : Nat) (pivot : BitVec 64)
    (table : List (Option (List (BitVec 64)))) (baseVals : List (BitVec 64))
    (btl : Nat) (bsStart bs : List UInt8) :
    ratLoopAux (fuel + 1) mv cap pivot table baseVals btl bsStart bs =
      match readLeb128Pure bs with
      | none => none
      | some (0, bs') =>
        if ratExhaustivePure cap (-pivot) table bsStart then some bs' else none
      | some (u, bs') =>
        if u % 2 == 0 then
          if u / 2 < cap then
            match table[u / 2]? with
            | some (some _) => ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs'
            | _ => none
          else none
        else if u / 2 < cap then
          match table[u / 2]? with
          | some (some dlits) =>
            match ratExtendPure mv (-pivot) dlits baseVals btl with
            | .fail => none
            | .taut => ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs'
            | .ok extVals extLen =>
              match ratSubRupAux (bs'.length + 1) mv cap table extVals extLen bs' with
              | none => none
              | some bs'' => ratLoopAux fuel mv cap pivot table baseVals btl bsStart bs''
          | _ => none
        else none := rfl

private theorem ratExtendPure_nil (mv : Nat) (negPivot : BitVec 64)
    (vals : List (BitVec 64)) (trailLen : Nat) :
    ratExtendPure mv negPivot [] vals trailLen = .ok vals trailLen := rfl

private theorem ratExtendPure_cons (mv : Nat) (negPivot lit : BitVec 64)
    (lits vals : List (BitVec 64)) (trailLen : Nat) :
    ratExtendPure mv negPivot (lit :: lits) vals trailLen =
      if lit == negPivot then ratExtendPure mv negPivot lits vals trailLen
      else
        let idx := (bvAbs lit).toNat
        let val := evalAssignedLit (vals.getD idx 0) lit
        if val.slt 0 then ratExtendPure mv negPivot lits vals trailLen
        else if (0 : BitVec 64).slt val then .taut
        else if trailLen == mv + 1 then .fail
        else ratExtendPure mv negPivot lits (vals.set idx (bvSignByte (-lit))) (trailLen + 1) :=
  rfl

private structure RatLoopSt where
  idx : Nat
  fuel : Nat

private structure RatSubSt where
  idx : Nat
  te : BitVec 64
  assign : Assignment
  extTrail : List (BitVec 64)
  tf : List (BitVec 64)
  fuel : Nat

private structure RatRextSt where
  i : Nat
  te : BitVec 64
  assign : Assignment
  extTrail : List (BitVec 64)
  tf : List (BitVec 64)

private structure SubIdoneSt where
  unit : BitVec 64
  te : BitVec 64
  assign : Assignment
  extTrail : List (BitVec 64)
  tf : List (BitVec 64)

private theorem subRupStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Jfail : Cont []} {c : WorkCfg} {prf_ptr pcur cur0 te : BitVec 64} {poolRem idx : Nat}
    {prfBytes : List UInt8} {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed R : Mem 64 → Prop} {m' : Mem 64}
    {kHint : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hprf_fit : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hcap64 : c.cap < 2 ^ 64)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hidx : idx ≤ prfBytes.length)
    (hm' : (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆
      (wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)))) m')
    (hfail_leb : readLeb128Pure (prfBytes.drop idx) = none → Jfail () m')
    (hfail_zero : ∀ bs', readLeb128Pure (prfBytes.drop idx) = some (0, bs') → Jfail () m')
    (hfail_bad : ∀ u_pred bs', readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      (((u_pred + 1) % 2 != 0) = true ∨ ¬ ((u_pred + 1) / 2 < c.cap) ∨
        table[(u_pred + 1) / 2]? = some none) → Jfail () m')
    (hhint : ∀ u_pred bs' alits R_a,
      readLeb128Pure (prfBytes.drop idx) = some (u_pred + 1, bs') →
      bs'.length < (prfBytes.drop idx).length →
      bs' = prfBytes.drop (prfBytes.length - bs'.length) →
      prfBytes.length - bs'.length ≤ prfBytes.length →
      (u_pred + 1) % 2 = 0 → (u_pred + 1) / 2 < c.cap →
      table[(u_pred + 1) / 2]? = some (some alits) → (∀ x ∈ alits, IsValidLit c.mv x) →
      ∀ hals, PoolUsed = (ZeroTermInts hals alits ⋆ R_a) →
      wp Γ Q X (kHint hals (prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))) m') :
    wp Γ Q X
      (readLeb128 Jfail (prf_ptr + BitVec.ofNat 64 idx)
        (prf_ptr + BitVec.ofNat 64 prfBytes.length)
        fun hu hp2 => tqbe {
          %huz:b = ceql ⟨.var hu⟩, 0
          jnz %huz, { ⟨.jump Jfail ()⟩ }, {
            %hodd:l = and ⟨.var hu⟩, 1
            %his_odd:b = cnel %hodd, 0
            jnz %his_odd, { ⟨.jump Jfail ()⟩ }, {
              %haid:l = shr ⟨.var hu⟩, 1
              %hlt:b = cultl %haid, ⟨.var (BitVec.ofNat 64 c.cap)⟩
              jnz %hlt, {
                %hoff:l = shl %haid, 3
                %hslot:l = add ⟨.var c.cb⟩, %hoff
                %hals:l = load %hslot
                %hact:b = cnel %hals, 0
                jnz %hact, { ⟨kHint hals hp2⟩ }, { ⟨.jump Jfail ()⟩ }
              }, { ⟨.jump Jfail ()⟩ } } } }) m' := by
  refine readLeb128_spec hprf_fit hidx rfl rfl (pstate_wsRupRest_prf hm')
    hfail_leb (fun u bs' hleb hu hlt hbs' _ => ?_)
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
  have hidx'_le : prfBytes.length - bs'.length ≤ prfBytes.length := Nat.sub_le _ _
  wp_unfold
  refine bv_eq_zero_branch hu64
    (fun hu0 => by subst hu0; exact hfail_zero bs' hleb) (fun hu_ne0 => ?_)
  rcases Nat.exists_eq_succ_of_ne_zero hu_ne0 with ⟨u_pred, rfl⟩
  have haid64 : (u_pred + 1) / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu64
  refine bv_odd_branch (u := u_pred + 1) hu64
    (fun hodd => hfail_bad u_pred bs' hleb (Or.inl hodd)) (fun heven => ?_)
  rw [bv_shr_one hu64]
  refine ult_branch haid64 hcap64
    (fun haid_lt => ?_)
    (fun hge => hfail_bad u_pred bs' hleb (Or.inr (Or.inl hge)))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haid64]
  obtain ⟨hplen, htlen, hrel⟩ := htbl
  have hspec_a := hrel ((u_pred + 1) / 2) haid_lt
  have hget : table[(u_pred + 1) / 2]? = some (table[(u_pred + 1) / 2]'(htlen ▸ haid_lt)) :=
    List.getElem?_eq_getElem (htlen ▸ haid_lt)
  refine ⟨_, load_cb_wsRupRest (hplen ▸ haid_lt) hm', ?_⟩
  cases ht_a : table[(u_pred + 1) / 2]'(htlen ▸ haid_lt) with
  | none =>
    rw [ht_a] at hspec_a hget
    exact ⟨fun h => absurd hspec_a h, fun _ => hfail_bad u_pred bs' hleb (Or.inr (Or.inr hget))⟩
  | some alits =>
    rw [ht_a] at hspec_a hget; obtain ⟨hne, hvalid_a, R_a, hpu_a⟩ := hspec_a
    exact ⟨fun _ => hhint u_pred bs' alits R_a hleb hlt hbs' hidx'_le
      (bne_eq_false_iff_eq.mp heven) haid_lt hget hvalid_a _ hpu_a, fun h => absurd h hne⟩

private theorem ratLoopStep {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {Jfail : Cont []} {c : WorkCfg} {prf_ptr pcur cur0 te : BitVec 64} {poolRem idx : Nat}
    {prfBytes : List UInt8} {assign : Assignment} {trail tf : List (BitVec 64)}
    {ptrs : List (BitVec 64)} {table : List (Option (List (BitVec 64)))}
    {PoolUsed R : Mem 64 → Prop} {m' : Mem 64}
    {kZero : BitVec 64 → Expr Val Cont rs}
    {kEven : BitVec 64 → Expr Val Cont rs}
    {kOdd : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hprf_fit : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hcap64 : c.cap < 2 ^ 64)
    (htbl : TableRel c.mv c.cap ptrs table PoolUsed)
    (hidx : idx ≤ prfBytes.length)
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
  refine readLeb128_spec hprf_fit hidx rfl rfl (pstate_wsRupRest_prf hm')
    hfail_leb (fun u bs' hleb hu hlt hbs' _ => ?_)
  have hu64 : u < 2 ^ 64 := Nat.lt_trans hu (by decide : 2 ^ 28 < 2 ^ 64)
  have hidx'_le : prfBytes.length - bs'.length ≤ prfBytes.length := Nat.sub_le _ _
  wp_unfold
  refine bv_eq_zero_branch hu64
    (fun hu0 => by subst hu0; exact hzero bs' hleb hbs' hidx'_le) (fun hu_ne0 => ?_)
  rcases Nat.exists_eq_succ_of_ne_zero hu_ne0 with ⟨u_pred, rfl⟩
  have haid64 : (u_pred + 1) / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hu64
  have heven_iff : (BitVec.ofNat 64 (u_pred + 1) &&& (1 : BitVec 64)) = 0 ↔
      (u_pred + 1) % 2 = 0 := by
    rw [bv_and_one hu64, bv_eq_zero_iff (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  refine ⟨fun heqv => ?_, fun hnev => ?_⟩
  · have heven : (u_pred + 1) % 2 = 0 := heven_iff.mp heqv
    rw [bv_shr_one hu64]
    refine ult_branch haid64 hcap64
      (fun haid_lt => ?_) (fun hge => hfail_even u_pred bs' hleb heven (Or.inl hge))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haid64]
    obtain ⟨hplen, htlen, hrel⟩ := htbl
    have hspec_a := hrel ((u_pred + 1) / 2) haid_lt
    have hget : table[(u_pred + 1) / 2]? = some (table[(u_pred + 1) / 2]'(htlen ▸ haid_lt)) :=
      List.getElem?_eq_getElem (htlen ▸ haid_lt)
    refine ⟨_, load_cb_wsRupRest (hplen ▸ haid_lt) hm', ?_⟩
    cases ht_a : table[(u_pred + 1) / 2]'(htlen ▸ haid_lt) with
    | none =>
      rw [ht_a] at hspec_a hget
      exact ⟨fun h => absurd hspec_a h,
        fun _ => hfail_even u_pred bs' hleb heven (Or.inr hget)⟩
    | some alits =>
      rw [ht_a] at hspec_a hget
      exact ⟨fun _ => heven_ok u_pred bs' alits hleb hlt hbs' hidx'_le heven haid_lt hget,
        fun h => absurd h hspec_a.1⟩
  · have hodd : (u_pred + 1) % 2 = 1 :=
      (Nat.mod_two_eq_zero_or_one (u_pred + 1)).resolve_left fun h => hnev (heven_iff.mpr h)
    rw [bv_shr_one hu64]
    refine ult_branch haid64 hcap64
      (fun hrid_lt => ?_) (fun hge => hfail_odd u_pred bs' hleb hodd (Or.inl hge))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt haid64]
    obtain ⟨hplen, htlen, hrel⟩ := htbl
    have hspec_d := hrel ((u_pred + 1) / 2) hrid_lt
    have hget : table[(u_pred + 1) / 2]? = some (table[(u_pred + 1) / 2]'(htlen ▸ hrid_lt)) :=
      List.getElem?_eq_getElem (htlen ▸ hrid_lt)
    refine ⟨_, load_cb_wsRupRest (hplen ▸ hrid_lt) hm', ?_⟩
    cases ht_d : table[(u_pred + 1) / 2]'(htlen ▸ hrid_lt) with
    | none =>
      rw [ht_d] at hspec_d hget
      exact ⟨fun h => absurd hspec_d h,
        fun _ => hfail_odd u_pred bs' hleb hodd (Or.inr hget)⟩
    | some dlits =>
      rw [ht_d] at hspec_d hget; obtain ⟨hne, hvalid_d, R_d, hpu_d⟩ := hspec_d
      exact ⟨fun _ => hodd_ok u_pred bs' dlits R_d hleb hlt hbs' hidx'_le hodd hrid_lt hget
        hvalid_d _ hpu_d, fun h => absurd h hne⟩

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
  have hm_ps := pstate_spec_to_wsRupRest hm
  clear hm
  have hc16 := loadl_hdr_wsRupRest 2 (by decide) hm_ps
  have hc24 := loadl_hdr_wsRupRest 3 (by decide) hm_ps
  have hc32 := loadl_hdr_wsRupRest 4 (by decide) hm_ps
  have hc40 := loadl_hdr_wsRupRest 5 (by decide) hm_ps
  have hc48 := loadl_hdr_wsRupRest 6 (by decide) hm_ps
  simp only [WorkCfg.hdrWords, List.getElem_cons_succ, List.getElem_cons_zero]
    at hc16 hc24 hc32 hc40 hc48
  have hcap64 : c.cap < 2 ^ 64 := by
    have := c.fit_active; unfold WorkCfg.activeBytes at this; omega
  have htfit : c.tb.toNat + 4 * (c.mv + 1) < 2 ^ 64 := by
    have := c.fit_active; have := c.toNat_vb; have := c.toNat_tb
    have htb : c.tRaw ≤ c.tBytes := by unfold WorkCfg.tBytes; omega
    unfold WorkCfg.activeBytes WorkCfg.tRaw at *; omega
  have ht64 : 4 * (c.mv + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) htfit
  have hteb : te_base = c.tb + BitVec.ofNat 64 (4 * baseTrail.length) := (pstate_sep.mp hm_ps).1
  have hbase_cov : TrailCoversAssign c.mv baseAssign baseTrail := (pstate_sep.mp hm_ps).2.1
  wp_unfold
  refine ⟨_, hc16, _, hc24, _, hc32, _, hc40, _, hc48, ?_⟩
  let RatTail : Mem 64 → Prop :=
    wsRupRest c pcur cur0 ptrs poolRem ⋆ (Eq (prfBytes.At prf_ptr) ⋆ R)
  refine wp_join0 (fun m' =>
      ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
        (prfBytes.drop idx_rs) = none ∧
      (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ R) m')
    (fun _ m' ⟨hnone, hreg⟩ => by
      wp_unfold; exact hQ 0 m' (by rw [hnone]; exact ⟨rfl, hreg⟩)) ?_
  intro Jfail hJfail
  have goFail : ∀ {te : BitVec 64} {assign : Assignment} {trail tf : List (BitVec 64)}
      {m' : Mem 64},
      ratCheckPure c.mv c.cap pivot table (assignBytes c.mv baseAssign) baseTrail.length
        (prfBytes.drop idx_rs) = none →
      (PState c.mv c.vb c.tb te assign trail tf (c.mv + 1) ⋆ (PoolUsed ⋆ RatTail)) m' →
      Jfail () m' := fun hnone hm' =>
    hJfail _
      ⟨hnone, by have hreg := pstate_rupRest_to_region hsum htbl hpu hm'; framecalc using hreg⟩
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
      wp_unfold
      exact hJrl ⟨idx_rs, (prfBytes.drop idx_rs).length + 1⟩ m
        ⟨tf0, Nat.lt_succ_self _, hidx_rs, rfl, hm_ps⟩)
    (fun Jrl ⟨idx, fuel⟩ m' ⟨tf, hfuel_gt, hidx, hpure, hm'⟩ ih => by
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by dsimp at hfuel_gt; omega⟩
      dsimp only [Blocks.get_here] at *
      rw [show (0 : BitVec 64) - pivot = -pivot by simp]
      refine ratLoopStep hprf_fit hcap64 htbl hidx hm'
        (fun hnone => goFail (by rw [ratLoopAux_succ, hnone] at hpure; exact hpure) hm')
        (fun bs' hleb hbs' hidx'_le => by
          rw [ratLoopAux_succ, hleb] at hpure
          have hnp_nz : (-pivot) ≠ 0 := (isValidLit_neg hpiv_v).2.1
          obtain ⟨R_exh, hm_ex, hback⟩ := pstate_wsRupRest_to_exh hm'
          refine wp_call_ret1 _ _
            (fun r m1 =>
              r = (if ratExhaustivePure c.cap (-pivot) table (prfBytes.drop idx_rs)
                then (1 : BitVec 64) else 0) ∧ m1 = m') ?_ ?_
          · exact hRatExh _ _ _ _ ⟨c, idx_rs, -pivot, prf_ptr, pcur, cur0, prfBytes, ptrs, table,
              PoolUsed, R_exh, rfl, hprf_fit, hidx_rs, hnp_nz, htbl, hm_ex,
              fun r hr => ⟨hr, rfl⟩⟩
          rintro exok m_ex ⟨rfl, rfl⟩
          have hex_nz_iff :
              (if ratExhaustivePure c.cap (-pivot) table (prfBytes.drop idx_rs) = true
                then (1 : BitVec 64) else 0) ≠ 0 ↔
              ratExhaustivePure c.cap (-pivot) table (prfBytes.drop idx_rs) = true := by
            cases ratExhaustivePure c.cap (-pivot) table (prfBytes.drop idx_rs) <;> decide
          wp_unfold
          refine ⟨fun hnz => ?_, fun hz => ?_⟩
          · simp only [hex_nz_iff.mp hnz, ↓reduceIte] at hpure
            refine backtrack_spec ht64 (hback _ hm_ex) (fun m_bt hm_bt => ?_)
            have hstore := store_ws_cur
              (cur' := prf_ptr + BitVec.ofNat 64 (prfBytes.length - bs'.length))
              (backtrack_wsRupRest_to_ws hsum htbl hpu hm_bt)
            wp_unfold
            refine ⟨hstore.1, ?_⟩
            exact hQ 1 _ (by
              rw [hpure]; exact ⟨rfl, hbs', hidx'_le, by have hs := hstore.2; framecalc using hs⟩)
          · have hexh_f :
                ratExhaustivePure c.cap (-pivot) table (prfBytes.drop idx_rs) = false := by
              cases hb : ratExhaustivePure c.cap (-pivot) table (prfBytes.drop idx_rs)
              · rfl
              · simp [hb] at hz
            simp only [hexh_f, Bool.false_eq_true, ↓reduceIte] at hpure
            exact goFail hpure hm')
        (fun u_pred bs' hleb heven hbad => by
          rw [ratLoopAux_succ, hleb] at hpure
          simp only [beq_iff_eq.mpr heven, ↓reduceIte] at hpure
          rcases hbad with hge | hnone
          · exact goFail (by simp only [hge, ↓reduceIte] at hpure; exact hpure) hm'
          · exact goFail (by simp only [hnone, ite_self] at hpure; exact hpure) hm')
        (fun u_pred bs' alits hleb hlt hbs' hidx'_le heven haid hget => by
          rw [ratLoopAux_succ, hleb] at hpure
          simp only [beq_iff_eq.mpr heven, ↓reduceIte, haid, hget] at hpure
          exact ih ⟨prfBytes.length - bs'.length, fuel'⟩ m' (by dsimp; omega)
            ⟨tf, by dsimp; rw [← hbs']; omega, hidx'_le, by rwa [← hbs'], hm'⟩)
        (fun u_pred bs' hleb hodd hbad => by
          rw [ratLoopAux_succ, hleb] at hpure
          have hev_b : ((u_pred + 1) % 2 == 0) = false :=
            beq_false_of_ne (by rw [hodd]; decide)
          simp only [hev_b, Bool.false_eq_true, ↓reduceIte] at hpure
          rcases hbad with hge | hnone
          · exact goFail (by simp only [hge, ↓reduceIte] at hpure; exact hpure) hm'
          · exact goFail (by simp only [hnone, ite_self] at hpure; exact hpure) hm')
        (fun u_pred bs' dlits R_d hleb hlt hbs' hidx'_le hodd hrid hget hval_d dls hpu_d => by
          rw [ratLoopAux_succ, hleb] at hpure
          have hev_b : ((u_pred + 1) % 2 == 0) = false :=
            beq_false_of_ne (by rw [hodd]; decide)
          simp only [hev_b, Bool.false_eq_true, ↓reduceIte, hrid, hget] at hpure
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
              rw [hpu_d, sep_assoc] at hm'
              have h32 : ∀ x ∈ dlits, IsInt32 x := fun x hx => (hval_d x hx).1
              have hne0 : ∀ x ∈ dlits, x ≠ 0 := fun x hx => (hval_d x hx).2.1
              refine wp_while_state (fun st : RatRextSt =>
                  (dls + BitVec.ofNat 64 (4 * st.i), st.te, ()))
                (fun st => dlits.length - st.i)
                (fun st m_r => st.i ≤ dlits.length ∧
                  CleanExt c.mv baseAssign st.assign st.extTrail ∧
                  (PState c.mv c.vb c.tb st.te st.assign (baseTrail ++ st.extTrail) st.tf
                    (c.mv + 1) ⋆ (ZeroTermInts dls dlits ⋆ (R_d ⋆ RatTail))) m_r ∧
                  ratExtendPure c.mv (-pivot) dlits (assignBytes c.mv baseAssign) baseTrail.length =
                    ratExtendPure c.mv (-pivot) (dlits.drop st.i) (assignBytes c.mv st.assign)
                      (baseTrail ++ st.extTrail).length)
                (fun Jrext hJrext => by
                  wp_unfold; simpa only [Nat.mul_zero, BitVec.add_zero] using
                    hJrext ⟨0, te_base, baseAssign, [], tf⟩ m'
                      ⟨Nat.zero_le _, cleanExt_refl _ _, by simpa using hm', by simp⟩)
                (fun Jrext ⟨i, te_r, assign_r, extTrail_r, tf_r⟩ m_r
                    ⟨hi_r, hclean_r, hm_r, hext_pure⟩ ihr => by
                  dsimp only [Blocks.get_here] at *; wp_unfold
                  refine zeroTerm_jnz_step hi_r h32 hne0 (by framecalc using hm_r)
                    (fun hlt => ?_) (fun heq => ?_)
                  · have hlit := hval_d dlits[i] (List.getElem_mem hlt)
                    rw [sext32 _ hlit.1, List.drop_eq_getElem_cons hlt] at *
                    rw [ratExtendPure_cons] at hext_pure
                    dsimp only at hext_pure
                    refine ⟨fun hnp => ?_, fun hnne => ?_⟩
                    · simp only [hnp, beq_self_eq_true, ↓reduceIte] at hext_pure
                      simpa only [ptr4] using
                        ihr ⟨i + 1, te_r, assign_r, extTrail_r, tf_r⟩ m_r (by dsimp; omega)
                          ⟨hlt, hclean_r, hm_r, hext_pure⟩
                    · simp only [beq_false_of_ne hnne, Bool.false_eq_true, ↓reduceIte,
                        assignBytes_getD assign_r hlit] at hext_pure
                      refine assignedLit_pstate hlit hm_r ?_; wp_unfold
                      refine ⟨fun hneg => ?_, fun hnneg => ?_⟩
                      · simp only [hneg, ↓reduceIte] at hext_pure
                        simpa only [ptr4] using
                          ihr ⟨i + 1, te_r, assign_r, extTrail_r, tf_r⟩ m_r (by dsimp; omega)
                            ⟨hlt, hclean_r, hm_r, hext_pure⟩
                      · refine ⟨fun hpos => ?_, fun hnpos => ?_⟩
                        · simp only [hnneg, hpos, Bool.false_eq_true, ↓reduceIte] at hext_pure
                          rw [hext_pure] at hpure
                          refine partialBacktrack_spec ht64 hteb hbase_cov hclean_r hm_r
                            (fun m_bt hm_bt => ?_)
                          rw [← sep_assoc (q := R_d), ← hpu_d] at hm_bt
                          exact ih ⟨idx1, fuel'⟩ m_bt (by dsimp; omega)
                            ⟨extTrail_r ++ tf_r, by dsimp [idx1]; rw [← hbs']; omega, hidx'_le,
                              by rwa [← hbs'], hm_bt⟩
                        · rw [show (0 : BitVec 64) - dlits[i] = -dlits[i] by simp]
                          have hcases := evalAssignedLit_cases assign_r hlit
                          have hun : assign_r.get? (toLiteral (-dlits[i])).1 = none := by
                            simpa [toLiteral_neg hlit] using (hcases.2.2 ⟨hnneg, hnpos⟩).1
                          have hclean_r' := cleanExt_insert hclean_r (isValidLit_neg hlit) hun
                          refine assignLitChecked_spec (isValidLit_neg hlit)
                            (bvAbs_neg hlit).symm rfl htfit hm_r (fun hfull => ?_)
                            (fun m_r' tf_r' hne_len hm_r' => ?_)
                          · simp only [hnneg, hnpos, beq_iff_eq.mpr hfull, Bool.false_eq_true,
                              ↓reduceIte] at hext_pure
                            rw [hext_pure] at hpure
                            rw [← sep_assoc (q := R_d), ← hpu_d] at hm_r
                            exact goFail hpure hm_r
                          · simp only [hnneg, hnpos, beq_eq_false_iff_ne.mpr hne_len,
                              Bool.false_eq_true, ↓reduceIte] at hext_pure
                            rw [show (bvAbs dlits[i]).toNat = (toLiteral (-dlits[i])).1 by
                                  simp [toLiteral, bvAbs_neg hlit],
                              assignBytes_set_insert c.mv assign_r
                                (isValidLit_neg hlit)] at hext_pure
                            wp_unfold
                            simpa only [ptr4] using
                              ihr ⟨i + 1, te_r + 4,
                                  assign_r.insert (toLiteral (-dlits[i])).1
                                    (toLiteral (-dlits[i])).2,
                                  extTrail_r ++ [-dlits[i]], tf_r'⟩ m_r'
                                (by dsimp; omega) ⟨hlt, hclean_r',
                                  by simpa [List.append_assoc] using hm_r',
                                  by simpa [List.length_append, Nat.add_assoc] using hext_pure⟩
                  · subst heq; rw [List.drop_length, ratExtendPure_nil] at hext_pure
                    rw [hext_pure] at hpure
                    rw [← sep_assoc (q := R_d), ← hpu_d] at hm_r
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
                    exact ⟨hclean_r, by dsimp [idx1]; rw [← hbs']; omega,
                      by dsimp [idx1]; rw [← hbs']; omega, hidx'_le, hpure_fin, hm_r⟩))
            (fun Jsub ⟨sidx, ste, sassign, sextTrail, stf, sfuel⟩ m_w
                ⟨hclean_w, hfuel_w, hlt_fuel, hidx_w, hpure_w, hm_w⟩ ihs => by
              obtain ⟨sfuel', rfl⟩ : ∃ sfuel', sfuel = sfuel' + 1 :=
                ⟨sfuel - 1, by dsimp at hfuel_w; omega⟩
              dsimp only [Blocks.get_here] at *
              refine subRupStep hprf_fit hcap64 htbl hidx_w hm_w
                (fun hnone => goFail (by
                  rw [ratSubRupAux_succ, hnone] at hpure_w; exact hpure_w) hm_w)
                (fun bs'' hleb => goFail (by
                  rw [ratSubRupAux_succ, hleb] at hpure_w; exact hpure_w) hm_w)
                (fun u_pred' bs'' hleb hbad => by
                  rw [ratSubRupAux_succ, hleb] at hpure_w
                  rcases hbad with hodd' | hge' | hnone'
                  · exact goFail (by simp only [hodd', ↓reduceIte] at hpure_w; exact hpure_w) hm_w
                  · exact goFail (by
                      by_cases ho : ((u_pred' + 1) % 2 != 0) = true <;>
                        simp only [ho, hge', Bool.false_eq_true, ↓reduceIte] at hpure_w <;>
                        exact hpure_w) hm_w
                  · exact goFail (by
                      by_cases ho : ((u_pred' + 1) % 2 != 0) = true <;>
                        by_cases hc : (u_pred' + 1) / 2 < c.cap <;>
                        simp only [ho, hc, hnone', Bool.false_eq_true, ↓reduceIte] at hpure_w <;>
                        exact hpure_w) hm_w)
                (fun u_pred' bs'' alits R_a hleb hlt' hbs'' hidx''_le heven' haid hsome
                    hval_a hals hpu_a => by
                  rw [ratSubRupAux_succ, hleb] at hpure_w
                  simp only [bne_eq_false_iff_eq.mpr heven', Bool.false_eq_true, ↓reduceIte,
                    haid, hsome] at hpure_w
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
                      dsimp only [Blocks.get_here] at *; wp_unfold
                      simp only [hinner_ok] at hpure_w
                      refine ⟨fun htu => ?_, fun hntu => ?_⟩
                      · simp only [bne_iff_ne.mpr htu, ↓reduceIte] at hpure_w
                        exact ihs ⟨sidx', t2, assign2, extTrail2, tf2, sfuel'⟩ m_i
                          (by dsimp; omega) ⟨hclean2, by dsimp [sidx']; rw [← hbs'']; omega,
                            by dsimp [sidx']; rw [← hbs'']; omega, hidx''_le,
                            by dsimp [sidx']; rw [← hbs'']; exact hpure_w, hm_i⟩
                      · simp only [bne_eq_false_iff_eq.mpr hntu, Bool.false_eq_true, ↓reduceIte]
                          at hpure_w
                        refine partialBacktrack_spec ht64 hteb hbase_cov hclean2 hm_i
                          (fun m_bt hm_bt => ?_)
                        exact ih ⟨sidx', fuel'⟩ m_bt (by dsimp; omega)
                          ⟨extTrail2 ++ tf2, by dsimp [sidx']; rw [← hbs'']; omega,
                            hidx''_le, by dsimp [sidx']; rw [← hbs'']; exact hpure_w, hm_bt⟩)
                    (fun Jsidone hJsidone => by
                      rw [hpu_a, sep_assoc] at hm_w
                      refine rupInner_ext_spec hval_a rfl htfit hclean_w hm_w
                        (fun m_i t2 assign2 extTrail2 tf2 _ hinner_none hm_in => by
                          simp only [hinner_none] at hpure_w
                          rw [← sep_assoc (q := R_a), ← hpu_a] at hm_in
                          exact goFail hpure_w hm_in)
                        (fun m_i unit t2 assign2 extTrail2 tf2 hclean2 hinner_ok hm_in => by
                          rw [← sep_assoc (q := R_a), ← hpu_a] at hm_in
                          exact hJsidone ⟨unit, t2, assign2, extTrail2, tf2⟩ m_i
                            ⟨hclean2, hinner_ok, hm_in⟩))))))

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
