/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_gates
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers2
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Pass-1 & Pass-2 Step Proofs for `kissat_congruence_extract_gates`
(`Proofs.Congruence.ExtractGatesSteps`)

Small-footprint FrameCalc proofs (`0` `FullMem`, `0` `Proof.*`) for Pass 1 and Pass 2:
1. Shared `work_stk2` / `red_refs` stores and `h->res_sz` `extract_and_clause` wrapper.
2. `eg_pass1_collect_wp`, `eg_pass1_narrow_wp`, `eg_pass1_wp`: Pass-1 clause loop.
3. `eg_pass2_collect_wp`, `eg_pass2_wp`: Pass-2 deferred wide-clause AND loop.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Shared Heap Helpers (`work_stk2`, `red_refs`, `h->res_sz` + `extract_and`) -/

private theorem eg_clht_congr {h : FullHdr} {vs vs' : ArrVals} {ht_off ht_sz : Nat}
    (hht : CongClHtInv h vs ht_off ht_sz) (har : vs'.arena = vs.arena)
    (hscr : ∀ idx, ht_off ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) :
    CongClHtInv h vs' ht_off ht_sz := by
  intro h64; obtain ⟨hbd, hpow, ⟨e, he, hemp⟩, hrefs⟩ := hht h64
  refine ⟨hbd, hpow, ⟨e, he, by rwa [hscr (ht_off + e) (by omega)]⟩,
    fun idx hidx => by dsimp only; rw [hscr (ht_off + idx) (by omega), har]; exact hrefs idx hidx⟩

private theorem eg_hdr_set_res_sz_twice (h : FullHdr) (a b : BitVec 64) :
    (h.set_res_sz a).set_res_sz b = h.set_res_sz b := by
  cases h; rfl

private theorem eg_arrset_rest_set_ws2 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .work_stk2 ws2) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_arrset_rest_set_rr (h : FullHdr) (vs : ArrVals) (rr : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .red_refs rr) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eg_scan_set_ws2 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    eg_scan_mem h (vs.set .work_stk2 ws2) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem
  rw [eg_arrset_rest_set_ws2]
  rfl

private theorem eg_scan_set_rr (h : FullHdr) (vs : ArrVals) (rr : List (BitVec 32)) :
    eg_scan_mem h (vs.set .red_refs rr) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆
      array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.red_refs rr ⋆
      array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem
  rw [eg_arrset_rest_set_rr]
  rfl

@[expose] public def egWs2SetExpr {V : Ty → Type} {L : List Ty → Type}
    (base : V i64) (usz l : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.zext 32 64) (.var usz) fun u64 =>
  egL2 (.mul i64) (.var u64) (.imm (4 : BitVec 64)) fun uoff =>
  egL2 (.add i64) (.var base) (.var uoff) fun bptr =>
  .store (t := i32) (.var l) (.var bptr) k

public theorem eg_ws2_set_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz : BitVec 64} {usz l : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hu_lt : (usz.setWidth 64).toNat < vs.work_stk2.length)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ ws2' m', ws2'.length = 2 * h.max_vars.toNat → ws2' = vs.work_stk2.set usz.toNat l →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2') ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (egWs2SetExpr h.work_stk2 usz l k) m := by
  have hmx := inv.bounds.max_vars_lt; unfold dimacsBound at hmx
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat :=
    inv.arr_lens .work_stk2 (by decide)
  have hu_n : (usz.setWidth 64).toNat = usz.toNat := Dense.bv32_setWidth64_toNat usz
  have hu_lt_raw : (usz.setWidth 64 * 4#64).toNat / 4 < vs.work_stk2.length := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      hu_n, Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
    rwa [← hu_n]
  have hm_w : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
      (vs.set .work_stk2 vs.work_stk2) ⋆ R) m := by
    rwa [show vs.set .work_stk2 vs.work_stk2 = vs by cases vs; rfl]
  rw [eg_mem_eq_scan, eg_scan_set_ws2] at hm_w
  clear hm
  unfold egWs2SetExpr; dsimp only [egL1, egL2]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_pk pk1 pk1_h _ hm_pk
      have hlen_pk1 : pk1.length = 2 * h.max_vars.toNat := by
        rw [pk1_h, List.length_set, hws2l]
      have hset_eq : pk1 = vs.work_stk2.set usz.toNat l := by
        simpa only [hu_n] using pk1_h
      have hm_pk' : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
          (vs.set .work_stk2 pk1) ⋆ R) m_pk := by
        rw [eg_mem_eq_scan, eg_scan_set_ws2]
        simpa only [sep_assoc, pk1_h] using hm_pk
      exact hk pk1 m_pk hlen_pk1 hset_eq hm_pk'

@[expose] public def egRrSetExpr {V : Ty → Type} {L : List Ty → Type}
    (rr wn p : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  egL2 (.mul i64) (.var wn) (.imm (4 : BitVec 64)) fun woff =>
  egL2 (.add i64) (.var rr) (.var woff) fun rptr =>
  egL1 (.trunc 64 32) (.var p) fun p32 =>
  .store (t := i32) (.var p32) (.var rptr) k

public theorem eg_rr_set_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz wn p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hwn_lt : wn.toNat < h.red_cap.toNat)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ rr' m', rr'.length = h.red_cap.toNat →
      rr' = vs.red_refs.set wn.toNat (p.setWidth 32) →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .red_refs rr') ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (egRrSetExpr h.red_refs wn p k) m := by
  have hrc := inv.caps.red_cap_lt; unfold dimacsBound at hrc
  have hrrl : vs.red_refs.length = h.red_cap.toNat := inv.arr_lens .red_refs (by decide)
  have hwn_raw : (wn * 4#64).toNat / 4 < vs.red_refs.length := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]; omega
  have hm_r : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
      (vs.set .red_refs vs.red_refs) ⋆ R) m := by
    rwa [show vs.set .red_refs vs.red_refs = vs by cases vs; rfl]
  rw [eg_mem_eq_scan, eg_scan_set_rr] at hm_r
  clear hm
  unfold egRrSetExpr; dsimp only [egL1, egL2]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m_pk pk1 pk1_h _ hm_pk
      have hlen_pk1 : pk1.length = h.red_cap.toNat := by rw [pk1_h, List.length_set, hrrl]
      have hset_eq : pk1 = vs.red_refs.set wn.toNat (p.setWidth 32) := by
        rw [pk1_h, BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
      have hm_pk' : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
          (vs.set .red_refs pk1) ⋆ R) m_pk := by
        rw [eg_mem_eq_scan, eg_scan_set_rr]
        simpa only [sep_assoc, pk1_h] using hm_pk
      exact hk pk1 m_pk hlen_pk1 hset_eq hm_pk'

@[expose] public def egCallExtAndHdrExpr {V : Ty → Type} {L : List Ty → Type}
    (hp tk gl g_cap tick_lim : V i64) (usz : V i32)
    (k : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  egL2 (.add i64) (.var hp) (.imm (1144 : BitVec 64)) fun prs =>
  .store (t := i64) (.var tk) (.var prs) (
  .call (as := [i64, i32, i64, i64, i64]) (bs := [i64])
    "kissat_congruence_extract_and_clause"
    (.var hp, (.var usz, (.var gl, (.var g_cap, (.var tick_lim, ()))))) fun (ret, ()) =>
  egL2 (.add i64) (.var hp) (.imm (1144 : BitVec 64)) fun prs' =>
  .load i64 (.var prs') fun rsz' =>
  k (ret, (rsz', ())))

public theorem eg_call_extAnd_hdr_wp {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    {maxA : Nat} {hp rsz tk g_len g_cap tick_lim : BitVec 64} {usz : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hmaxA : maxA ≤ congAndArityMax) (inv : EgInv F0 F_cur h vs)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hlt : ∀ j < usz.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hdiff : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat)))
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ (ret rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EgInv F0 F_cur h vs' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      vs'.red_refs = vs.red_refs →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ret, (rsz', ()))) m') :
    wp Γ Q X (egCallExtAndHdrExpr hp tk g_len g_cap tick_lim usz k) m := by
  unfold egCallExtAndHdrExpr; dsimp only [egL2]
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1
      have hm1' : (Eq ((h.set_res_sz tk).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m1 := by
        dsimp only [FullHdr.At] at hm1 ⊢
        rw [eg_hdr_set_res_sz_twice] at hm1
        exact sep_cast hm1 (by ac_rfl)
      clear hm hm1
      refine eg_call_extractAnd hExtAnd hmaxA inv husz3 husz_maxA husz_cv hg_le hg_cap hseq
        hlt hdiff hent hm1' fun ret rsz' vs' m2 inv' ha' hv' hwv' hws' hws1' hws2' hrr' hlo hhi
        hpre hpost hseq' hm2 => ?_
      dsimp only
      sym =>
        fsteps_nogrp
        ftactic =>
          exact hk ret rsz' vs' m2 inv' ha' hv' hwv' hws' hws1' hws2' hrr' hlo hhi hpre hpost
            hseq' hm2

/-! ## 2. Pass-1 Literal Collection (`eg_pass1_collect_wp`) -/

@[expose] public def egPass1CollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar base nbc vals cv : V i64) (p : V i64) (sz : V i32)
    (k : Tup V [i32, i32, i32, i32, .bool, i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, i32, .bool, i32]]) (fun (_B1, ()) => .cons k .nil)
    fun (B1, ()) =>
  .group (sig := [[i32, i32, i32, i32, i32]]) (fun (L1, ()) =>
    .cons (fun (usz, (mx, (mn, (neg_p, (kk, ()))))) =>
      egCmp32 .ult (.var kk) (.var sz) fun ck => .jnz (.var ck) (
        egL2 (.add i64) (.var p) (.imm (3 : BitVec 64)) fun p3 =>
        egL1 (.zext 32 64) (.var kk) fun k64 =>
        egL2 (.add i64) (.var p3) (.var k64) fun pk =>
        egLd32Idx ar pk fun l => egLd8 vals l fun lv =>
        egSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump B1 (.var usz, (.var mx, (.var mn, (.var neg_p,
            (.imm (true : Bool), (.var kk, ()))))))) (
        .group (sig := [[i32, i32, i32, i32, .bool]])
          (fun (_Jl, ()) => .cons (fun (u', (mx', (mn', (np', (_sat', ()))))) =>
            egL2 (.add i32) (.var kk) (.imm (1 : BitVec 32)) fun kk1 =>
            .jump L1 (.var u', (.var mx', (.var mn', (.var np', (.var kk1, ())))))) .nil)
          fun (Jl, ()) =>
        egSgn0 .eq lv fun hz => .jnz (.var hz) (
          egCmp32 .uge (.var usz) (.imm (1000001 : BitVec 32)) fun u1m =>
          .jnz (.var u1m) (.jump B1 (.var usz, (.var mx, (.var mn, (.var neg_p,
            (.imm (true : Bool), (.var kk, ()))))))) (
          egL1 (.zext 32 64) (.var usz) fun u64 =>
          egCmp64 .uge (.var u64) (.var cv) fun ucv =>
          .jnz (.var ucv) (.jump B1 (.var usz, (.var mx, (.var mn, (.var neg_p,
            (.imm (true : Bool), (.var kk, ()))))))) (
          egWs2SetExpr base usz l (
          egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
          egL1 (.zext 32 64) (.var l) fun l64 =>
          egLd32Idx nbc l64 fun cn =>
          .group (sig := [[i32]]) (fun (_Jmx, ()) => .cons (fun (mx', ()) =>
            .group (sig := [[i32]]) (fun (_Jmn, ()) => .cons (fun (mn', ()) =>
              .group (sig := [[i32]]) (fun (_Jnp, ()) => .cons (fun (np', ()) =>
                .jump Jl (.var u1, (.var mx', (.var mn', (.var np',
                  (.imm (false : Bool), ())))))) .nil) fun (Jnp, ()) =>
              egL2 (.and i32) (.var l) (.imm (1 : BitVec 32)) fun b1 =>
              egCmp32 .ne (.var b1) (.imm (0 : BitVec 32)) fun hb1 => .jnz (.var hb1)
                (egL2 (.xor i32) (.var neg_p) (.imm (1 : BitVec 32)) fun np1 =>
                  .jump Jnp (.var np1, ()))
                (.jump Jnp (.var neg_p, ()))) .nil) fun (Jmn, ()) =>
            egCmp32 .ult (.var cn) (.var mn) fun clt => .jnz (.var clt)
              (.jump Jmn (.var cn, ())) (.jump Jmn (.var mn, ()))) .nil) fun (Jmx, ()) =>
          egCmp32 .ugt (.var cn) (.var mx) fun cgt => .jnz (.var cgt)
            (.jump Jmx (.var cn, ())) (.jump Jmx (.var mx, ()))))))
        (.jump Jl (.var usz, (.var mx, (.var mn, (.var neg_p,
          (.imm (false : Bool), ()))))))))
      (.jump B1 (.var usz, (.var mx, (.var mn, (.var neg_p,
        (.imm (false : Bool), (.var kk, ())))))))) .nil) fun (L1, ()) =>
  .jump L1 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), ())))))

public theorem eg_pass1_collect_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz p : BitVec 64} {sz_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i32, i32, i32, i32, .bool, i32] → Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs.arena.length)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hk : ∀ usz mx mn neg_p sat kk ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (sat = false → egNegPBit ws2' usz neg_p ∧ egCollectDone F_cur h.cur_vars.toNat usz ws2') →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2') ⋆ R) m' →
      wp Γ Q X (k (usz, (mx, (mn, (neg_p, (sat, (kk, ()))))))) m') :
    wp Γ Q X (egPass1CollectExpr h.arena h.work_stk2 h.work_stk1 h.values
      h.cur_vars p sz_bv k) mp := by
  have hac := inv.bounds.arena_cap_lt; have hmx := inv.bounds.max_vars_lt
  unfold dimacsBound at hac hmx
  have hale := inv.bounds.arena_len_le; have hcv_le := inv.bounds.cur_vars_le
  have harl : vs.arena.length = h.arena_cap.toNat := inv.arr_lens .arena (by decide)
  have hvalsl : vs.values.length = 2 * h.max_vars.toNat := inv.arr_lens .values (by decide)
  have hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk1 (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  unfold egPass1CollectExpr
  dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx, egLd8, egSgn0]
  refine wp_loop_break_group (brkTs := [i32, i32, i32, i32, .bool, i32])
    (lpTs := [i32, i32, i32, i32, i32])
    (fun (usz, _, _, neg_p, sat, _, ()) mb => ∃ ws2 : List (BitVec 32),
      ws2.length = 2 * h.max_vars.toNat ∧
      (sat = false → egNegPBit ws2 usz neg_p ∧ egCollectDone F_cur h.cur_vars.toNat usz ws2) ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mb)
    (fun rem (usz, _, _, neg_p, kk, ()) mk => ∃ ws2 : List (BitVec 32),
      rem = sz_bv.toNat - kk.toNat ∧ egNegPBit ws2 usz neg_p ∧
      egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
        p.toNat sz_bv.toNat usz kk ws2 ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mk) ?_ ?_ ?_
  · rintro _ ⟨usz, mx, mn, neg_p, sat, kk, ⟨⟩⟩ mb ⟨ws2, hws2_l, hnsat, hmb⟩
    rw [Blocks.get_here]
    exact hk usz mx mn neg_p sat kk ws2 mb hws2_l hnsat hmb
  · rintro B1 L1 rem1 ⟨usz, mx, mn, neg_p, kk, ⟨⟩⟩ mk hB1 hL1
      ⟨ws2, rfl, hneg_u, ⟨hws2_l, hkk_le, hu_max, hu_k, hu_cv, hlt_u,
        ⟨idxs, hid_len, hid_nd, hid_lt, hws2_map, hcov_k⟩⟩, hmk⟩
    rw [Blocks.get_here]; dsimp only
    let vsb := vs.set .work_stk2 ws2
    have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 inv hws2_l
    have hmk_s : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vsb ⋆ R) mk :=
      hmk
    rw [eg_mem_eq_scan, eg_scan_set_ws2] at hmk_s
    clear hmk
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hkk_lt : kk.toNat < sz_bv.toNat := by bv_omega
          have hkk1_n : (kk + 1#32).toNat = kk.toNat + 1 := by bv_omega
          have hp3k_n : (p + 3#64 + kk.setWidth 64).toNat = p.toNat + 3 + kk.toNat :=
            eg_bv64_add_zext32 (k := 3) (by omega)
          have hp3k_arr : (p + 3#64 + kk.setWidth 64).toNat < vs.arena.length := by omega
          have h4_p3k : ((p + 3#64 + kk.setWidth 64) * 4#64).toNat / 4 =
              p.toNat + 3 + kk.toNat := by
            rw [BitVec.toNat_mul, hp3k_n, show (4#64 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          let lk := vs.arena[((p + 3#64 + kk.setWidth 64) * 4#64).toNat / 4]'(by
            rw [h4_p3k]; omega)
          obtain ⟨hlk_eq_0, hlk_lt, hlk_v, hdom_lk⟩ :=
            eg_arena_lit_ok inv hp_ref hng hsz_eq hbd_sz hkk_lt hp3k_n hp3k_arr
          have hlk_eq : lk = vs.arena[p.toNat + 3 + kk.toNat]'(by omega) := by
            have hc1 : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
              eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
            rw [hc1]; exact hlk_eq_0
          have hlk_v' : (lk.setWidth 64).toNat < vs.values.length := by
            have hc1 : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
              eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
            rw [hc1]; exact hlk_v
          have hlk_n : lk.toNat < 2 * h.cur_vars.toNat := by
            have hc1 : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
              eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
            rw [hc1]; exact hlk_lt
          have h4_sym : (p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
              p.toNat + 3 + kk.toNat := by
            rw [Nat.mod_eq_of_lt (by omega), show (4 % 2 ^ 64 : Nat) = 4 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
          have hlk_sym : vs.arena[(p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
              by rw [h4_sym, ← hp3k_n]; exact hp3k_arr) = lk := by
            have := eg_list_getElem_congr h4_sym (by rw [h4_sym, ← hp3k_n]; exact hp3k_arr)
              (by rw [← hp3k_n]; exact hp3k_arr)
            rw [← hlk_eq] at this; exact this
          have hval_idx : (lk.setWidth 64).toNat =
              (vs.arena[(p.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'(
                by rw [h4_sym, ← hp3k_n]; exact hp3k_arr)).toNat := by
            rw [hlk_sym, Dense.bv32_setWidth64_toNat]
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ⟨ws2, hws2_l, (fun hf => by cases hf), by
                  rw [eg_mem_eq_scan, eg_scan_set_ws2]; exact hmk_s⟩
            · ftactic =>
                refine wp_join_group (ts := [i32, i32, i32, i32, .bool])
                  (fun (u', _, _, np', _, ()) mc' => ∃ ws2' : List (BitVec 32),
                    egNegPBit ws2' u' np' ∧
                    egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
                      p.toNat sz_bv.toNat u' (kk + 1#32) ws2' ∧
                    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                      (vs.set .work_stk2 ws2') ⋆ R) mc')
                  (fun _ ⟨u', mx', mn', np', _, ⟨⟩⟩ mc' ⟨ws2', hneg', hbase', hmc'⟩ => by
                    rw [Blocks.get_here]
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [show (kk + 1 : BitVec 32) = kk + 1#32 from rfl]
                        exact hL1 (sz_bv.toNat - (kk + 1#32).toNat)
                          (u', mx', mn', np', kk + 1#32, ()) mc' (by rw [hkk1_n]; omega)
                          ⟨ws2', rfl, hneg', hbase', hmc'⟩) ?_
                intro Jl hJl
                have hmk_arr : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                    vsb ⋆ R) mk := by
                  rw [eg_mem_eq_scan, eg_scan_set_ws2]; exact hmk_s
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact ⟨ws2, hws2_l, (fun hf => by cases hf), hmk_arr⟩
                  · ftactic =>
                      exact ⟨ws2, hws2_l, (fun hf => by cases hf), hmk_arr⟩
                  · ftactic =>
                      have hu_ltm : usz.toNat < 1000001 := by bv_omega
                      have hu_lt_cv : usz.toNat < h.cur_vars.toNat := by
                        have hnot : ¬ h.cur_vars.toNat ≤ usz.toNat % 2 ^ 64 := by assumption
                        rw [Nat.mod_eq_of_lt (by omega)] at hnot; omega
                      have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 := by bv_omega
                      have hu_ws2 : usz.toNat < ws2.length := by omega
                      have hu_ws2_64 : (usz.setWidth 64).toNat < vsb.work_stk2.length := by
                        change (usz.setWidth 64).toNat < ws2.length
                        rw [Dense.bv32_setWidth64_toNat]; exact hu_ws2
                      have hlk_ws1 : (lk.setWidth 64).toNat < vsb.work_stk1.length := by
                        change (lk.setWidth 64).toNat < vs.work_stk1.length
                        rw [Dense.bv32_setWidth64_toNat, hws1l]; omega
                      clear hmk_s
                      refine eg_ws2_set_wp hinvb hu_ws2_64 hmk_arr fun ws2' m_st hws2'_l
                          hset_eq hm2' => ?_
                      have hws2'_eq : ws2' = ws2.set usz.toNat lk := hset_eq
                      have hm2'' : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
                          (vs.set .work_stk2 ws2') ⋆ R) m_st := by
                        rwa [show vsb.set .work_stk2 ws2' = vs.set .work_stk2 ws2' by
                          cases vs; rfl] at hm2'
                      have hstep := eg_collect_append_ok hu_ws2 (by omega) hlk_eq hlk_n
                        hlt_u hid_len hid_nd hid_lt hws2_map hcov_k
                      have hneg_st := eg_collect_negp_step (lk := lk) hu_ws2 hneg_u
                      have hm2_s := hm2''
                      rw [eg_mem_eq_scan, eg_scan_set_ws2] at hm2_s
                      clear hm2'
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          clear hm2_s
                          refine wp_join_group (ts := [i32]) (fun (_, ()) mmx => mmx = m_st)
                            (fun _ ⟨mx', ⟨⟩⟩ mmx hmmx => by
                              rw [hmmx, Blocks.get_here]
                              refine wp_join_group (ts := [i32]) (fun (_, ()) mmn => mmn = m_st)
                                (fun _ ⟨mn', ⟨⟩⟩ mmn hmmn => by
                                  rw [hmmn, Blocks.get_here]
                                  refine wp_join_group (ts := [i32])
                                    (fun (np', ()) mnp => mnp = m_st ∧
                                      egNegPBit ws2' (usz + 1#32) np')
                                    (fun _ ⟨np', ⟨⟩⟩ mnp ⟨hmnp, hnp'⟩ => by
                                      rw [hmnp, Blocks.get_here]
                                      refine hJl (usz + 1#32, mx', mn', np', false, ()) m_st
                                        ⟨ws2', hnp', ⟨hws2'_l, by omega, by omega, by omega,
                                          by omega, by rw [hu1_n, hws2'_eq]; exact hstep.1,
                                          by rw [hu1_n, hkk1_n, hws2'_eq]; exact hstep.2⟩,
                                         hm2''⟩)
                                    fun Jnp hJnp => by
                                      dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hne0 : (lk &&& 1#32) ≠ 0#32 := by
                                              rw [← hlk_sym]; exact (by assumption)
                                            refine ⟨rfl, ?_⟩
                                            dsimp only [egNegPBit]
                                            rw [hu1_n, hws2'_eq]
                                            simpa [bne_iff_ne.mpr hne0] using hneg_st
                                        · ftactic =>
                                            have heq0 : (lk &&& 1#32) = 0#32 := by
                                              rw [← hlk_sym]; exact (by assumption)
                                            refine ⟨rfl, ?_⟩
                                            dsimp only [egNegPBit]
                                            rw [hu1_n, hws2'_eq]
                                            simpa [heq0] using hneg_st)
                                fun Jmn hJmn => by
                                  dsimp only
                                  sym => fsteps_nogrp <;> (ftactic => exact rfl))
                            fun Jmx hJmx => by
                              dsimp only
                              sym => fsteps_nogrp <;> (ftactic => exact rfl)
                  · ftactic =>
                      have hnsgt' := eg_vals_nsgt hlk_v' hval_idx.symm (by assumption)
                      have hne0 := eg_vals_ne0 hlk_v' hval_idx.symm (by assumption)
                      have hc_lk : lk = vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr :=
                        eg_list_getElem_congr (by rw [h4_p3k, hp3k_n]) _ hp3k_arr
                      have hdom_lk' : vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 0#8 ∨
                          vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 1#8 ∨
                          vs.values[(lk.setWidth 64).toNat]?.getD 0#8 = 0xFF#8 := by
                        rw [hc_lk]; exact hdom_lk
                      exact ⟨ws2, hneg_u,
                        ⟨hws2_l, by omega, hu_max, by omega, hu_cv, hlt_u,
                          ⟨idxs, hid_len, hid_nd, (fun q hq => by have := hid_lt q hq; omega),
                           hws2_map, by
                             rw [hkk1_n]
                             exact eg_collect_false_ok (by omega) hlk_eq hdom_lk' hnsgt' hne0
                               hcov_k⟩⟩,
                        hmk_arr⟩
      · ftactic =>
          have hkk_e : kk.toNat = sz_bv.toNat := by bv_omega
          obtain ⟨hdiff_u, hent_u⟩ := eg_clause_collect_done inv hp_ref hng hsz_eq hbd_sz
            (by omega) hid_len hid_nd (hkk_e ▸ hid_lt) hws2_map (hkk_e ▸ hcov_k)
          exact ⟨ws2, hws2_l, fun _ => ⟨hneg_u, hu_max, hu_cv, hlt_u, hdiff_u, hent_u⟩, by
            rw [eg_mem_eq_scan, eg_scan_set_ws2]; exact hmk_s⟩
  · intro _ L1 _ hL1
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hL1 sz_bv.toNat (0#32, 0#32, 0xFFFFFFFF#32, 0#32, 0#32, ()) mp
          ⟨vs.work_stk2, rfl, rfl, eg_collect_init hws2l, by
            rwa [show vs.set .work_stk2 vs.work_stk2 = vs by cases vs; rfl]⟩

/-! ## 3. Pass-1 Narrow Helper & Full Pass-1 Loop (`eg_pass1_narrow_wp`, `eg_pass1_wp`) -/

@[expose] public def egPass1NarrowExpr {V : Ty → Type} {L : List Ty → Type}
    (hp base g_cap tick_lim ht_off ht_sz gl1 tk' wn : V i64)
    (usz mx mn neg_p : V i32) (Jw : L [i64, i64, i64]) : Expr V L [i64] :=
  egL2 (.sub i32) (.var usz) (.imm (1 : BitVec 32)) fun arity =>
  .group (sig := [[i64, i64]]) (fun (_Jn, ()) => .cons (fun (gl', (tk'', ())) =>
    .group (sig := [[i64, i64]]) (fun (_Jxk, ()) => .cons (fun (gl'', (tk''', ())) =>
      .jump Jw (.var gl'', (.var tk''', (.var wn, ())))) .nil) fun (Jxk, ()) =>
    .group (sig := [[]]) (fun (_Jek, ()) => .cons (fun () =>
      .group (sig := [[i64, i64]]) (fun (_Jx4, ()) => .cons (fun (gl'', (tk''', ())) =>
        .jump Jxk (.var gl'', (.var tk''', ()))) .nil) fun (Jx4, ()) =>
      egCmp32 .uge (.var usz) (.imm (4 : BitVec 32)) fun c4 => .jnz (.var c4) (
        egCmp32 .ule (.var usz) (.imm (5 : BitVec 32)) fun c5 => .jnz (.var c5) (
          egL1 (.zext 32 64) (.var usz) fun u64 =>
          egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun up1 =>
          egL1 (.zext 32 64) (.var up1) fun up64 =>
          egL2 (.mul i64) (.var u64) (.var up64) fun szn =>
          egL2 (.add i64) (.var gl') (.var szn) fun gnx =>
          egCmp64 .ule (.var gnx) (.var g_cap) fun cg => .jnz (.var cg) (
            egL1 (.zext 32 64) (.var usz) fun uk64 =>
            egL1 (.zext 32 64) (.var neg_p) fun np64 =>
            egL1 (.sext 32 64) (.imm (32 : BitVec 32)) fun s32 =>
            egL2 (.shl i64) (.var np64) (.var s32) fun npsh =>
            egL2 (.or i64) (.var uk64) (.var npsh) fun k_neg =>
            .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
              "kissat_congruence_extract_xor_k"
              (.var hp, (.var k_neg, (.var gl', (.var g_cap, (.var ht_off,
                (.var ht_sz, ())))))) fun (ret, ()) =>
            egL2 (.add i64) (.var tk'') (.imm (8 : BitVec 64)) fun tk8 =>
            .jump Jx4 (.var ret, (.var tk8, ())))
          (.jump Jx4 (.var gl', (.var tk'', ()))))
        (.jump Jx4 (.var gl', (.var tk'', ()))))
      (.jump Jx4 (.var gl', (.var tk'', ())))) .nil) fun (Jek, ()) =>
    egCmp32 .eq (.var usz) (.imm (3 : BitVec 32)) fun c3 => .jnz (.var c3) (
      egL2 (.add i64) (.var gl') (.imm (12 : BitVec 64)) fun g12 =>
      egCmp64 .ule (.var g12) (.var g_cap) fun cg3 => .jnz (.var cg3) (
        egL1 (.sext 32 64) (.imm (0 : BitVec 32)) fun z0 =>
        egLd32Idx base z0 fun l0 =>
        egL1 (.zext 32 64) (.var l0) fun l0_64 =>
        egL1 (.sext 32 64) (.imm (1 : BitVec 32)) fun z1 =>
        egLd32Idx base z1 fun l1 =>
        egL1 (.zext 32 64) (.var l1) fun l1_64 =>
        egL1 (.sext 32 64) (.imm (32 : BitVec 32)) fun s32 =>
        egL2 (.shl i64) (.var l1_64) (.var s32) fun l1sh =>
        egL2 (.or i64) (.var l0_64) (.var l1sh) fun ab =>
        egL1 (.sext 32 64) (.imm (2 : BitVec 32)) fun z2 =>
        egLd32Idx base z2 fun l2 =>
        egL1 (.sext 32 64) (.imm (32 : BitVec 32)) fun s32' =>
        egL2 (.shl i64) (.var g_cap) (.var s32') fun gcsh =>
        egL2 (.or i64) (.var gl') (.var gcsh) fun gcap_p =>
        .call (as := [i64, i64, i32, i64, i64, i64]) (bs := [i64])
          "kissat_congruence_try_xor_ite"
          (.var hp, (.var ab, (.var l2, (.var gcap_p, (.var ht_off,
            (.var ht_sz, ())))))) fun (ret, ()) =>
        egL2 (.add i64) (.var tk'') (.imm (4 : BitVec 64)) fun tk4 =>
        .jump Jxk (.var ret, (.var tk4, ())))
      (.jump Jek ())) (.jump Jek ())) .nil) fun (Jn, ()) =>
  egCmp32 .ugt (.var mn) (.imm (0 : BitVec 32)) fun cmn => .jnz (.var cmn) (
    egCmp32 .uge (.var mx) (.var arity) fun cmx => .jnz (.var cmx) (
      egCallExtAndHdrExpr hp tk' gl1 g_cap tick_lim usz fun (ret, (rsz', ())) =>
      .jump Jn (.var ret, (.var rsz', ())))
    (.jump Jn (.var gl1, (.var tk', ()))))
  (.jump Jn (.var gl1, (.var tk', ())))

public theorem eg_pass1_narrow_wp {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec)
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {hp rsz g_start g_cap tick_lim ht_sz gl1 tk' wn : BitVec 64}
    {usz mx mn neg_p : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost} {Jw : Cont [i64, i64, i64]}
    (inv : EgInv F0 F_cur h vs)
    (hu3 : 3 ≤ usz.toNat) (hu65 : usz.toNat ≤ 65) (hucv : usz.toNat ≤ h.cur_vars.toNat)
    (hneg : egNegPBit vs.work_stk2 usz neg_p)
    (hdone : egCollectDone F_cur h.cur_vars.toNat usz vs.work_stk2)
    (hgl_lo : g_start.toNat ≤ gl1.toNat) (hgl_hi : gl1.toNat ≤ g_cap.toNat)
    (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hht : CongClHtInv h vs g_cap.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs.scratch_buf gl1.toNat 0)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hJw : ∀ gl'' tk'' rsz'' vs'' m'',
      EgInv F0 F_cur h vs'' →
      vs''.arena = vs.arena → vs''.values = vs.values →
      vs''.watch_vec = vs.watch_vec → vs''.watch_stk = vs.watch_stk →
      vs''.work_stk1 = vs.work_stk1 → vs''.red_refs = vs.red_refs →
      g_start.toNat ≤ gl''.toNat → gl''.toNat ≤ g_cap.toNat →
      CongClHtInv h vs'' g_cap.toNat ht_sz.toNat →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 →
      (Eq ((h.set_res_sz rsz'').At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) m'' →
      Jw (gl'', (tk'', (wn, ()))) m'') :
    wp Γ Q X (egPass1NarrowExpr hp h.work_stk2 g_cap tick_lim g_cap ht_sz
      gl1 tk' wn usz mx mn neg_p Jw) mp := by
  have hmx := inv.bounds.max_vars_lt; have hsc := inv.caps.scratch_cap_lt
  unfold dimacsBound at hmx hsc
  have hcv_le := inv.bounds.cur_vars_le
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  obtain ⟨_, _, hlt_u, hdiff_u, hent_u⟩ := hdone
  unfold egPass1NarrowExpr; dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx]
  refine wp_join_group (ts := [i64, i64])
    (fun (gl', (tk'', ())) mg => ∃ vs' : ArrVals, ∃ rsz' : BitVec 64,
      EgInv F0 F_cur h vs' ∧ vs'.arena = vs.arena ∧ vs'.values = vs.values ∧
      vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧
      vs'.work_stk1 = vs.work_stk1 ∧ vs'.work_stk2 = vs.work_stk2 ∧
      vs'.red_refs = vs.red_refs ∧
      g_start.toNat ≤ gl'.toNat ∧ gl'.toNat ≤ g_cap.toNat ∧
      CongClHtInv h vs' g_cap.toNat ht_sz.toNat ∧
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs'.scratch_buf gl'.toNat 0 ∧
      (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) mg) ?_ ?_
  · rintro _ ⟨gl', tk'', ⟨⟩⟩ mg ⟨vs', rsz', inv', ha', hv', hwv', hws', hws1', hws2', hrr',
        hlo', hhi', hht', hseq', hmg⟩
    rw [Blocks.get_here]; dsimp only
    have hlt_u' : ∀ j < usz.toNat, (vs'.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
      simpa only [hws2'] using hlt_u
    have hdiff_u' : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
        (vs'.work_stk2[j]?.getD 0#32).toNat / 2 ≠ (vs'.work_stk2[j2]?.getD 0#32).toNat / 2 := by
      simpa only [hws2'] using hdiff_u
    have hneg' : egNegPBit vs'.work_stk2 usz neg_p := by simpa only [hws2'] using hneg
    have hent_u' : (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range usz.toNat).map fun j => (vs'.work_stk2[j]?.getD 0#32).toNat)) := by
      simpa only [hws2'] using hent_u
    refine wp_join_group (ts := [i64, i64])
      (fun (gl'', (tk''', ())) mj => ∃ vs'' : ArrVals, ∃ rsz'' : BitVec 64,
        EgInv F0 F_cur h vs'' ∧ vs''.arena = vs.arena ∧ vs''.values = vs.values ∧
        vs''.watch_vec = vs.watch_vec ∧ vs''.watch_stk = vs.watch_stk ∧
        vs''.work_stk1 = vs.work_stk1 ∧ vs''.red_refs = vs.red_refs ∧
        g_start.toNat ≤ gl''.toNat ∧ gl''.toNat ≤ g_cap.toNat ∧
        CongClHtInv h vs'' g_cap.toNat ht_sz.toNat ∧
        CongGateSeqOk 64 F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 ∧
        (Eq ((h.set_res_sz rsz'').At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) mj)
      (fun _ ⟨gl'', tk''', ⟨⟩⟩ mj ⟨vs'', rsz'', inv'', ha'', hv'', hwv'', hws'', hws1'', hrr'',
          hlo'', hhi'', hht'', hseq'', hmj⟩ => by
        rw [Blocks.get_here]; dsimp only
        exact hJw gl'' tk''' rsz'' vs'' mj inv'' ha'' hv'' hwv'' hws'' hws1'' hrr'' hlo'' hhi''
          hht'' hseq'' hmj) ?_
    intro Jxk hJxk
    have hjxk_same : Jxk (gl', (tk'', ())) mg :=
      hJxk (gl', (tk'', ())) mg ⟨vs', rsz', inv', ha', hv', hwv', hws', hws1', hrr', hlo', hhi',
        hht', hseq', hmg⟩
    refine wp_join_group (ts := []) (fun () mk => mk = mg) ?_ ?_
    · rintro _ ⟨⟩ mk hmk; rw [hmk, Blocks.get_here]; dsimp only
      refine wp_join_group (ts := [i64, i64])
        (fun (gl'', (tk''', ())) mj => ∃ vs'' : ArrVals, ∃ rsz'' : BitVec 64,
          EgInv F0 F_cur h vs'' ∧ vs''.arena = vs.arena ∧ vs''.values = vs.values ∧
          vs''.watch_vec = vs.watch_vec ∧ vs''.watch_stk = vs.watch_stk ∧
          vs''.work_stk1 = vs.work_stk1 ∧ vs''.red_refs = vs.red_refs ∧
          g_start.toNat ≤ gl''.toNat ∧ gl''.toNat ≤ g_cap.toNat ∧
          CongClHtInv h vs'' g_cap.toNat ht_sz.toNat ∧
          CongGateSeqOk 64 F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 ∧
          (Eq ((h.set_res_sz rsz'').At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) mj)
        (fun _ ⟨gl'', tk''', ⟨⟩⟩ mj h => by
          rw [Blocks.get_here]; dsimp only; exact hJxk (gl'', (tk''', ())) mj h) ?_
      intro Jx4 hJx4
      have hjx4_same : Jx4 (gl', (tk'', ())) mg :=
        hJx4 (gl', (tk'', ())) mg ⟨vs', rsz', inv', ha', hv', hwv', hws', hws1', hrr', hlo', hhi',
          hht', hseq', hmg⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hu4 : 4 ≤ usz.toNat := by bv_omega
            have hu5 : usz.toNat ≤ 5 := by bv_omega
            have hgl' : gl'.toNat ≤ g_cap.toNat := hhi'
            dsimp only
            refine eg_call_extractXorK hExtractXorK inv' hu4 hu5 hucv hgl' hgcap (Nat.le_refl _)
              hht' hseq' hlt_u' hneg' hent_u' hmg
              fun ret vs'' m'' inv'' ha'' hv'' hwv'' hws'' hws1'' _hws2'' hrr'' hlo_r hhi_r
                _hpre _hpost hht'' hseq'' hm'' => ?_
            dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJx4 (ret, (tk'' + 8#64, ())) m'' ⟨vs'', rsz', inv'', ha''.trans ha',
                  hv''.trans hv', hwv''.trans hwv', hws''.trans hws', hws1''.trans hws1',
                  hrr''.trans hrr', Nat.le_trans hlo' hlo_r, hhi_r, hht'', hseq'', hm''⟩
        · ftactic => exact hjx4_same
        · ftactic => exact hjx4_same
        · ftactic => exact hjx4_same
    · intro Jek hJek
      have hws2l' : vs'.work_stk2.length = 2 * h.max_vars.toNat :=
        inv'.arr_lens .work_stk2 (by decide)
      have hws2_m : (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs
          (vs'.set .work_stk2 vs'.work_stk2) ⋆ R) mg := by
        rwa [show vs'.set .work_stk2 vs'.work_stk2 = vs' by cases vs'; rfl]
      rw [eg_mem_eq_scan, eg_scan_set_ws2] at hws2_m
      clear hmg
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hu3_eq : usz.toNat = 3 := by bv_omega
            have hgl12 : gl'.toNat + 12 ≤ g_cap.toNat := by bv_omega
            have hcv3 : 3 ≤ h.cur_vars.toNat := by omega
            have h0_lt : 0 < vs'.work_stk2.length := by rw [hws2l']; omega
            have h1_lt : 1 < vs'.work_stk2.length := by rw [hws2l']; omega
            have h2_lt : 2 < vs'.work_stk2.length := by rw [hws2l']; omega
            let a := vs'.work_stk2[0 / 4]'(by rw [hws2l']; omega)
            let b := vs'.work_stk2[4 / 4]'(by rw [hws2l']; omega)
            let cl := vs'.work_stk2[8 / 4]'(by rw [hws2l']; omega)
            have ha0 : a = vs'.work_stk2[0]'h0_lt := rfl
            have hb1 : b = vs'.work_stk2[1]'h1_lt := rfl
            have hc2 : cl = vs'.work_stk2[2]'h2_lt := rfl
            have ha_lt : a.toNat < 2 * h.cur_vars.toNat := by
              have h := hlt_u' 0 (by omega)
              rwa [List.getElem?_eq_getElem h0_lt, Option.getD_some, ← ha0] at h
            have hb_lt : b.toNat < 2 * h.cur_vars.toNat := by
              have h := hlt_u' 1 (by omega)
              rwa [List.getElem?_eq_getElem h1_lt, Option.getD_some, ← hb1] at h
            have hc_lt : cl.toNat < 2 * h.cur_vars.toNat := by
              have h := hlt_u' 2 (by omega)
              rwa [List.getElem?_eq_getElem h2_lt, Option.getD_some, ← hc2] at h
            have hab : a.toNat / 2 ≠ b.toNat / 2 := by
              have h := hdiff_u' 0 (by omega) 1 (by omega) (by decide)
              rwa [List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem h1_lt,
                Option.getD_some, Option.getD_some, ← ha0, ← hb1] at h
            have hac : a.toNat / 2 ≠ cl.toNat / 2 := by
              have h := hdiff_u' 0 (by omega) 2 (by omega) (by decide)
              rwa [List.getElem?_eq_getElem h0_lt, List.getElem?_eq_getElem h2_lt,
                Option.getD_some, Option.getD_some, ← ha0, ← hc2] at h
            have hbc : b.toNat / 2 ≠ cl.toNat / 2 := by
              have h := hdiff_u' 1 (by omega) 2 (by omega) (by decide)
              rwa [List.getElem?_eq_getElem h1_lt, List.getElem?_eq_getElem h2_lt,
                Option.getD_some, Option.getD_some, ← hb1, ← hc2] at h
            have hent3 : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])
                := by
              have hr : ((List.range usz.toNat).map fun j => (vs'.work_stk2[j]?.getD 0#32).toNat) =
                  [a.toNat, b.toNat, cl.toNat] := by
                rw [hu3_eq]
                simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append,
                  List.map_cons, List.map_nil, List.getElem?_eq_getElem h0_lt,
                  List.getElem?_eq_getElem h1_lt, List.getElem?_eq_getElem h2_lt,
                  Option.getD_some, ← ha0, ← hb1, ← hc2]
                rfl
              rwa [← hr]
            have hmg_arr : (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R)
                mg := by
              rw [show vs' = vs'.set .work_stk2 vs'.work_stk2 by cases vs'; rfl,
                eg_mem_eq_scan, eg_scan_set_ws2]
              exact hws2_m
            clear hws2_m
            dsimp only
            refine eg_call_tryXorIte hTryXorIte inv' ha_lt hb_lt hc_lt hab hac hbc hent3
              (by omega) hgcap (Nat.le_refl _) hht' hseq' hmg_arr
              fun ret vs'' m'' inv'' ha'' hv'' hwv'' hws'' hws1'' _hws2'' hrr'' _htr''
                hlo_r hhi_r _hpre _hpost hht'' hseq'' hm'' => ?_
            dsimp only
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJxk (ret, (tk'' + 4#64, ())) m'' ⟨vs'', rsz', inv'', ha''.trans ha',
                  hv''.trans hv', hwv''.trans hwv', hws''.trans hws', hws1''.trans hws1',
                  hrr''.trans hrr', Nat.le_trans hlo' hlo_r, hhi_r, hht'', hseq'', hm''⟩
        · ftactic => exact rfl
        · ftactic => exact rfl
  · intro Jn hJn
    have hjn_same : Jn (gl1, (tk', ())) mp :=
      hJn (gl1, (tk', ())) mp ⟨vs, rsz, inv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hgl_lo, hgl_hi,
        hht, hseq, hm⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hdiff_lit : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
              (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat :=
            fun j hj j2 hj2 hne heq => hdiff_u j hj j2 hj2 hne (by rw [heq])
          refine eg_call_extAnd_hdr_wp hExtAnd (maxA := 64) (by decide) inv hu3 (by omega) hucv
            hgl_hi hgcap hseq hlt_u hdiff_lit hent_u hm
            fun ret rsz' vs' m' inv' ha' hv' hwv' hws' hws1' hws2' hrr' hlo hhi _hpre hpost
              hseq' hm' => ?_
          exact hJn (ret, (rsz', ())) m' ⟨vs', rsz', inv', ha', hv', hwv', hws', hws1', hws2',
            hrr', Nat.le_trans hgl_lo hlo, hhi, eg_clht_congr hht ha' hpost, hseq', hm'⟩
      · ftactic => exact hjn_same
      · ftactic => exact hjn_same

@[expose] public def egPass1Expr {V : Ty → Type} {L : List Ty → Type}
    (hp g_start g_cap tick_lim ht_sz ar nbc base rr vals cv rcap tk0 : V i64)
    (k : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64, i64]]) (fun (L1, ()) => .cons (fun (p, (gl, (tk, (wn, ())))) =>
    .group (sig := [[]]) (fun (_J1ex, ()) =>
      .cons (fun () => k (gl, (tk, (wn, ())))) .nil) fun (J1ex, ()) =>
    egL2 (.add i64) (.var hp) (.imm (48 : BitVec 64)) fun pal =>
    .load i64 (.var pal) fun alen =>
    egCmp64 .ult (.var p) (.var alen) fun cp => .jnz (.var cp) (
      egL2 (.add i64) (.var gl) (.imm (4 : BitVec 64)) fun g4 =>
      egCmp64 .ule (.var g4) (.var g_cap) fun cg => .jnz (.var cg) (
        egCmp64 .ult (.var tk) (.var tick_lim) fun ct => .jnz (.var ct) (
          egLd32Idx ar p fun hdr =>
          egL2 (.add i64) (.var p) (.imm (2 : BitVec 64)) fun p2 =>
          egLd32Idx ar p2 fun sz =>
          egL1 (.trunc 64 32) (.var p) fun p32 =>
          .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, (.var p32, ()))
            fun (np32, ()) =>
          egL1 (.zext 32 64) (.var np32) fun np =>
          egL2 (.add i64) (.var tk) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64, i64, i64]]) (fun (_J1s, ()) =>
            .cons (fun (gl', (tk', (wn', ()))) =>
              .jump L1 (.var np, (.var gl', (.var tk', (.var wn', ()))))) .nil) fun (J1s, ()) =>
          egL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          egL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          egCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            egCmp32 .uge (.var sz) (.imm (3 : BitVec 32)) fun cs => .jnz (.var cs) (
              egPass1CollectExpr ar base nbc vals cv p sz
                fun (usz, (mx, (mn, (neg_p, (sat, (_kk, ())))))) =>
              .group (sig := [[i64, i64, i64]]) (fun (_Jw, ()) =>
                .cons (fun (gl', (tk', (wn', ()))) =>
                  .jump J1s (.var gl', (.var tk', (.var wn', ())))) .nil) fun (Jw, ()) =>
              .group (sig := [[]]) (fun (_Jelse, ()) => .cons (fun () =>
                .group (sig := [[i64]]) (fun (_Jwn, ()) => .cons (fun (wn', ()) =>
                  .jump Jw (.var gl, (.var tk1, (.var wn', ())))) .nil) fun (Jwn, ()) =>
                .jnz (.var sat) (.jump Jwn (.var wn, ())) (
                  egCmp32 .uge (.var usz) (.imm (66 : BitVec 32)) fun u66 => .jnz (.var u66) (
                    egCmp32 .ule (.var usz) (.imm (1000001 : BitVec 32)) fun umx =>
                    .jnz (.var umx) (
                      egL1 (.zext 32 64) (.var usz) fun u64 =>
                      egCmp64 .ule (.var u64) (.var cv) fun ucv => .jnz (.var ucv) (
                        egL2 (.sub i32) (.var usz) (.imm (1 : BitVec 32)) fun arity =>
                        .group (sig := [[i64]]) (fun (_Jwn2, ()) => .cons (fun (wn', ()) =>
                          .jump Jwn (.var wn', ())) .nil) fun (Jwn2, ()) =>
                        egCmp32 .ugt (.var mn) (.imm (0 : BitVec 32)) fun cmn => .jnz (.var cmn) (
                          egCmp32 .uge (.var mx) (.var arity) fun cmx => .jnz (.var cmx) (
                            egCmp64 .ult (.var wn) (.var rcap) fun cwn => .jnz (.var cwn) (
                              egRrSetExpr rr wn p (
                              egL2 (.add i64) (.var wn) (.imm (1 : BitVec 64)) fun wn1 =>
                              .jump Jwn2 (.var wn1, ())))
                            (.jump Jwn2 (.var wn, ())))
                          (.jump Jwn2 (.var wn, ())))
                        (.jump Jwn2 (.var wn, ())))
                      (.jump Jwn (.var wn, ())))
                    (.jump Jwn (.var wn, ())))
                  (.jump Jwn (.var wn, ())))) .nil) fun (Jelse, ()) =>
              .jnz (.var sat) (.jump Jelse ()) (
                egCmp32 .uge (.var usz) (.imm (3 : BitVec 32)) fun u3 => .jnz (.var u3) (
                  egCmp32 .ule (.var usz) (.imm (65 : BitVec 32)) fun u65 => .jnz (.var u65) (
                    egL1 (.zext 32 64) (.var usz) fun u64 =>
                    egCmp64 .ule (.var u64) (.var cv) fun ucv => .jnz (.var ucv) (
                      egPass1NarrowExpr hp base g_cap tick_lim g_cap ht_sz gl tk1 wn usz mx mn
                        neg_p Jw)
                    (.jump Jelse ()))
                  (.jump Jelse ()))
                (.jump Jelse ())))
            (.jump J1s (.var gl, (.var tk1, (.var wn, ())))))
          (.jump J1s (.var gl, (.var tk1, (.var wn, ())))))
        (.jump J1ex ()))
      (.jump J1ex ()))
    (.jump J1ex ())) .nil) fun (L1, ()) =>
  .jump L1 (.imm (0 : BitVec 64), (.var g_start, (.var tk0, (.imm (0 : BitVec 64), ()))))

public theorem eg_pass1_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    (hTryXorIte : Γ.Has "kissat_congruence_try_xor_ite" congTryXorIteSpec)
    (hExtractXorK : Γ.Has "kissat_congruence_extract_xor_k" congExtractXorKSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs1 vs0 : ArrVals}
    {hp rsz g_start g_cap tick_lim ht_sz tk0 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (inv0 : EgInv F0 F_cur h vs0)
    (ha0 : vs0.arena = vs1.arena) (hv0 : vs0.values = vs1.values)
    (hwv0 : vs0.watch_vec = vs1.watch_vec) (hws0 : vs0.watch_stk = vs1.watch_stk)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hht0 : CongClHtInv h vs0 g_cap.toNat ht_sz.toNat)
    (hseq0 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0)
    (hm0 : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp)
    (hk : ∀ gl1 tk1 wn rsz1 vs' m',
      EgInv F0 F_cur h vs' →
      vs'.arena = vs1.arena → vs'.values = vs1.values →
      vs'.watch_vec = vs1.watch_vec → vs'.watch_stk = vs1.watch_stk →
      g_start.toNat ≤ gl1.toNat → gl1.toNat ≤ g_cap.toNat → wn.toNat ≤ h.red_cap.toNat →
      (∀ idx < wn.toNat,
        (vs'.red_refs[idx]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs'.scratch_buf gl1.toNat 0 →
      (Eq ((h.set_res_sz rsz1).At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (gl1, (tk1, (wn, ())))) m') :
    wp Γ Q X (egPass1Expr hp g_start g_cap tick_lim ht_sz h.arena h.work_stk1 h.work_stk2
      h.red_refs h.values h.cur_vars h.red_cap tk0 k) mp := by
  have h0_mem : 0 = h.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
    rw [← ha0]; exact eg_arena0_mem inv0.arena_inv
  unfold egPass1Expr
  dsimp only [egL1, egL2, egCmp32, egCmp64, egLd32Idx]
  refine wp_loop_inv (ts := [i64, i64, i64, i64])
    (fun (p1, gl1, _, wn, ()) mp1 =>
      ∃ rsz1 : BitVec 64, egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R p1 gl1 wn rsz1 mp1)
    (fun (p1, _, _, _, ()) _ => h.arena_len.toNat - p1.toNat) ?_ ?_
  · intro J1 hJ1
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rsz, vs0, inv0, ha0, hv0, hwv0, hws0,
          Nat.zero_le _, h0_mem, Nat.le_refl _, hgs, Nat.zero_le _,
          (fun _ h => absurd h (Nat.not_lt_zero _)), hht0, hseq0, hm0⟩
  · rintro J1 ⟨p1, gl1, tk1, wn, ⟨⟩⟩ mp1
      ⟨rsz1, vp, invp, hap, hvp, hwvp, hwsp, hp1_le, hp1_mem, hgl1_lo, hgl1_hi, hwn_le, hrr_p,
        hht_p, hseq_p, hmp1⟩ ih1
    rw [Blocks.get_here]; dsimp only
    have hac := invp.bounds.arena_cap_lt; have hale := invp.bounds.arena_len_le
    have hrc := invp.caps.red_cap_lt
    unfold dimacsBound at hac hrc
    have harl : vp.arena.length = h.arena_cap.toNat := invp.arr_lens .arena (by decide)
    have hrrl : vp.red_refs.length = h.red_cap.toNat := invp.arr_lens .red_refs (by decide)
    have hws2l : vp.work_stk2.length = 2 * h.max_vars.toNat := invp.arr_lens .work_stk2 (by decide)
    refine wp_join_group (ts := []) (fun () m => m = mp1) ?_ ?_
    · rintro _ ⟨⟩ m hm; rw [hm, Blocks.get_here]
      exact hk gl1 tk1 wn rsz1 vp mp1 invp hap hvp hwvp hwsp hgl1_lo hgl1_hi hwn_le hrr_p
        hseq_p hmp1
    · intro J1ex hJ1ex
      have hp1_m := hmp1
      rw [eg_mem_eq_scan] at hp1_m
      unfold eg_scan_mem at hp1_m
      clear hmp1
      have hdone_same : J1ex () mp1 := hJ1ex () mp1 rfl
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp1_lt : p1.toNat < h.arena_len.toNat := by assumption
            have hp1_ref_s1 := hp1_mem.resolve_left (by omega)
            have hp1_ref : p1.toNat ∈ arenaClauseRefs vp.arena h.arena_len.toNat := by
              rwa [hap]
            have hp1_wf := invp.arena_inv.refs_wf p1.toNat hp1_ref
            have hp1_arr : p1.toNat < vp.arena.length := by omega
            have h4_p1 : (p1 * 4#64).toNat / 4 = p1.toNat := idx_mul4_div4 (by omega)
            have hp1_4_arr : (p1 * 4#64).toNat / 4 < vp.arena.length := by
              rw [h4_p1]; exact hp1_arr
            have hp12_n : (p1 + 2#64).toNat = p1.toNat + 2 := by bv_omega
            have hp12_arr : (p1 + 2#64).toNat < vp.arena.length := by omega
            have h4_p2 : ((p1 + 2#64) * 4#64).toNat / 4 = (p1 + 2#64).toNat :=
              idx_mul4_div4 (by omega)
            have hp12_4_arr : ((p1 + 2#64) * 4#64).toNat / 4 < vp.arena.length := by
              rw [h4_p2]; exact hp12_arr
            obtain ⟨hp1_tr, hnp1_le, hnp1_mem, hp1_np1⟩ :=
              eg_arena_next_ok invp hp1_lt (by rwa [hap])
            let np1 := (BitVec.ofNat 32 (arenaNextOff vp.arena h.arena_len.toNat
              (p1.setWidth 32).toNat)).setWidth 64
            have hnp1_n := eg_arena_np_toNat (ar := vp.arena) hp1_wf.1 (by omega) hp1_tr
            have hnp1_le' : np1.toNat ≤ h.arena_len.toNat := hnp1_le
            have hnp1_mem' : np1.toNat = h.arena_len.toNat ∨
                np1.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
              rw [← hap]; exact hnp1_mem
            have hp1_lt_np : p1.toNat < np1.toNat := hp1_np1
            sym =>
              fsteps_nogrp
              ftactic =>
                dsimp only
                have hp1_m_arr : (Eq ((h.set_res_sz rsz1).At hp) ⋆ ArrSet h congExtractGatesArrs
                    vp ⋆ R) mp1 := by
                  rw [eg_mem_eq_scan]; unfold eg_scan_mem; exact hp1_m
                clear hp1_m
                refine eg_call_arenaNext hNext invp hp1_m_arr ?_
                dsimp only
                sym =>
                  fsteps_nogrp
                  ftactic =>
                refine wp_join_group (ts := [i64, i64, i64])
                  (fun (gl', (tk', (wn', ()))) mj => ∃ rszj : BitVec 64,
                    egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 gl' wn' rszj mj) ?_ ?_
                · rintro _ ⟨gl', tk', wn', ⟨⟩⟩ mj ⟨rszj, hinvj⟩
                  rw [Blocks.get_here]; dsimp only
                  exact ih1 (np1, (gl', (tk', (wn', ())))) mj
                    (Nat.sub_lt_sub_left hp1_lt hp1_lt_np) ⟨rszj, hinvj⟩
                · intro J1s hJ1s
                  have hj1s_same : J1s (gl1, (tk1 + 1#64, (wn, ()))) mp1 :=
                    hJ1s (gl1, (tk1 + 1#64, (wn, ()))) mp1
                      ⟨rsz1, vp, invp, hap, hvp, hwvp, hwsp, hnp1_le', hnp1_mem', hgl1_lo, hgl1_hi,
                        hwn_le, hrr_p, hht_p, hseq_p, hp1_m_arr⟩
                  have hm_nx_c := hp1_m_arr
                  clear hp1_m_arr
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hng_s : (vp.arena[(p1 * 4#64).toNat / 4]'hp1_4_arr &&&
                            (524288#32 ||| 4194304#32)) = 0#32 := by assumption
                        have hng_raw : (vp.arena[p1.toNat]'hp1_arr &&& 0x00480000#32) = 0#32 := by
                          rw [← eg_list_getElem_congr h4_p1 hp1_4_arr hp1_arr]
                          simpa only [show (524288#32 ||| 4194304#32 : BitVec 32) =
                            0x00480000#32 from rfl] using hng_s
                        obtain ⟨hng, hsz_eq, hbd_sz⟩ :=
                          eg_clause_hdr_ok invp hp1_ref hp1_arr hp12_n hp12_arr hng_raw
                        have hsz_get : vp.arena[((p1 + 2#64) * 4#64).toNat / 4]'hp12_4_arr =
                            vp.arena[(p1 + 2#64).toNat]'hp12_arr :=
                          eg_list_getElem_congr h4_p2 hp12_4_arr hp12_arr
                        refine eg_pass1_collect_wp invp hp1_ref hng
                          (by rw [hsz_get]; exact hsz_eq) (by rw [hsz_get]; exact hbd_sz) hm_nx_c
                          fun usz mx mn neg_p sat _kk ws2 m_b hws2_l hnsat hmb => ?_
                        let vsb := vp.set .work_stk2 ws2
                        have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 invp hws2_l
                        have hht_b : CongClHtInv h vsb g_cap.toNat ht_sz.toNat := by
                          intro h64; exact hht_p h64
                        dsimp only
                        refine wp_join_group (ts := [i64, i64, i64])
                          (fun (gl', (tk', (wn', ()))) mj => ∃ rszj : BitVec 64,
                            egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 gl' wn' rszj mj)
                          (fun _ ⟨gl', tk', wn', ⟨⟩⟩ mj h => by
                            rw [Blocks.get_here]; dsimp only
                            exact hJ1s (gl', (tk', (wn', ()))) mj h) ?_
                        intro Jw hJw
                        have hjw_same : Jw (gl1, (tk1 + 1#64, (wn, ()))) m_b :=
                          hJw (gl1, (tk1 + 1#64, (wn, ()))) m_b
                            ⟨rsz1, vsb, hinvb, hap, hvp, hwvp, hwsp, hnp1_le', hnp1_mem', hgl1_lo,
                              hgl1_hi, hwn_le, hrr_p, hht_b, hseq_p, hmb⟩
                        refine wp_join_group (ts := []) (fun () me => me = m_b) ?_ ?_
                        · rintro _ ⟨⟩ me hme; rw [hme, Blocks.get_here]; dsimp only
                          refine wp_join_group (ts := [i64])
                            (fun (wn', ()) mw => ∃ rszw : BitVec 64,
                              egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 gl1 wn'
                                rszw mw)
                            (fun _ ⟨wn', ⟨⟩⟩ mw h => by
                              rw [Blocks.get_here]; dsimp only
                              exact hJw (gl1, (tk1 + 1#64, (wn', ()))) mw h) ?_
                          intro Jwn hJwn
                          have hjwn_same : Jwn (wn, ()) m_b :=
                            hJwn (wn, ()) m_b ⟨rsz1, vsb, hinvb, hap, hvp, hwvp, hwsp, hnp1_le',
                              hnp1_mem', hgl1_lo, hgl1_hi, hwn_le, hrr_p, hht_b, hseq_p, hmb⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hjwn_same
                            · ftactic =>
                                refine wp_join_group (ts := [i64])
                                  (fun (wn', ()) mw => ∃ rszw : BitVec 64,
                                    egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 gl1
                                      wn' rszw mw)
                                  (fun _ ⟨wn', ⟨⟩⟩ mw h => by
                                    rw [Blocks.get_here]; dsimp only; exact hJwn (wn', ()) mw h) ?_
                                intro Jwn2 hJwn2
                                have hjwn2_same : Jwn2 (wn, ()) m_b :=
                                  hJwn2 (wn, ()) m_b ⟨rsz1, vsb, hinvb, hap, hvp, hwvp, hwsp,
                                    hnp1_le', hnp1_mem', hgl1_lo, hgl1_hi, hwn_le, hrr_p, hht_b,
                                    hseq_p, hmb⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hwn_lt : wn.toNat < h.red_cap.toNat := by assumption
                                      refine eg_rr_set_wp hinvb hwn_lt hmb
                                        fun rr' m_rr hrr_len hrr_eq hm_rr => ?_
                                      dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have hwn1 : (wn + 1#64).toNat = wn.toNat + 1 :=
                                            eg_bv64_add1_lt (by omega)
                                          have hrrl_b : vsb.red_refs.length = h.red_cap.toNat :=
                                            hinvb.arr_lens .red_refs (by decide)
                                          have hrr_step : ∀ idx < (wn + 1#64).toNat,
                                              (rr'[idx]?.getD 0#32).toNat ∈
                                                arenaClauseRefs vs1.arena h.arena_len.toNat := by
                                            rw [hwn1, hrr_eq]
                                            exact eg_rr_push_ok (by rw [hrrl_b]; exact hwn_lt)
                                              hp1_tr hp1_ref_s1 hrr_p
                                          exact hJwn2 (wn + 1#64, ()) m_rr ⟨rsz1,
                                            vsb.set .red_refs rr', egInv_with_rr hinvb hrr_len,
                                            hap, hvp, hwvp, hwsp, hnp1_le', hnp1_mem', hgl1_lo,
                                            hgl1_hi, by omega, hrr_step, (fun h64 => hht_b h64),
                                            hseq_p, hm_rr⟩
                                  · ftactic => exact hjwn2_same
                                  · ftactic => exact hjwn2_same
                                  · ftactic => exact hjwn2_same
                            · ftactic => exact hjwn_same
                            · ftactic => exact hjwn_same
                            · ftactic => exact hjwn_same
                        · intro Jelse hJelse
                          have hjelse_same : Jelse () m_b := hJelse () m_b rfl
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hjelse_same
                            · ftactic =>
                                have hsat_f : sat = false := by assumption
                                have hu3 : 3 ≤ usz.toNat := by bv_omega
                                have hu65 : usz.toNat ≤ 65 := by bv_omega
                                have hucv_mod : usz.toNat % 2 ^ 64 ≤ h.cur_vars.toNat := by
                                  assumption
                                have hucv : usz.toNat ≤ h.cur_vars.toNat := by
                                  have hmx := invp.bounds.max_vars_lt; unfold dimacsBound at hmx
                                  rwa [Nat.mod_eq_of_lt (by omega)] at hucv_mod
                                obtain ⟨hneg_u, hdone_u⟩ := hnsat hsat_f
                                exact eg_pass1_narrow_wp hExtAnd hTryXorIte hExtractXorK hinvb hu3
                                  hu65 hucv hneg_u hdone_u hgl1_lo hgl1_hi hgcap hht_b hseq_p hmb
                                  fun gl'' tk'' rsz'' vs'' m'' inv'' ha'' hv'' hwv'' hws'' _hws1''
                                    hrr'' hlo'' hhi'' hht'' hseq'' hm'' =>
                                  hJw (gl'', (tk'', (wn, ()))) m'' ⟨rsz'', vs'', inv'',
                                    ha''.trans hap, hv''.trans hvp, hwv''.trans hwvp,
                                    hws''.trans hwsp, hnp1_le', hnp1_mem', hlo'', hhi'', hwn_le,
                                    (fun idx hidx => by rw [hrr'']; exact hrr_p idx hidx),
                                    hht'', hseq'', hm''⟩
                            · ftactic => exact hjelse_same
                            · ftactic => exact hjelse_same
                            · ftactic => exact hjelse_same
                    · ftactic => exact hj1s_same
                    · ftactic => exact hj1s_same
        · ftactic => exact hdone_same
        · ftactic => exact hdone_same
        · ftactic => exact hdone_same

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
