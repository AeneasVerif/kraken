/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_header
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_parse_dimacs_body
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lb_check_prf
public import LeanQbe.T.Examples.LratBytes.Spec.Prog.lrat_check_bytes
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import LeanQbe.T.Logic.FrameCalc.Std.SliceCarve

/-!
# WP Soundness Proof for `lrat_check_bytes` (`LratBytes.Proofs.Prog.lrat_check_bytes`)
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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.LratBytes LeanQbe.T.FC.SliceCarve

private theorem replicate_succ_append {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (x :: ·) ih

private theorem replicate_zero_set {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  have hd := List.drop_eq_getElem_cons hi
  rw [hd, List.set_append_right _ _ (by simp [List.length_replicate]),
    List.length_replicate, Nat.sub_self, List.set_cons_zero,
    replicate_succ_append, List.append_assoc, List.singleton_append]

private theorem tableRel_init (mv cap : Nat) :
    TableRel mv cap (List.replicate cap 0) (List.replicate cap none) emp :=
  ⟨by simp, by simp, fun _ _ => by simp⟩

private noncomputable def regB1 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = n ∧ byte1Array a xs m

private noncomputable def regW8 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = n ∧ word8Array a xs m

@[local framecalc ←] private theorem regB1_of (a : BitVec 64) (n : Nat)
    (hf : FC.Later (n ≤ 2 ^ 64)) (m : Mem 64) (h : region a n m) : regB1 a n m :=
  region_to_byte1Array n hf h

@[local framecalc ←] private theorem regW8_of (a : BitVec 64) (n : Nat)
    (hf : FC.Later (8 * n ≤ 2 ^ 64)) (m : Mem 64) (h : region a (8 * n) m) : regW8 a n m :=
  region_to_word8Array n hf h

@[local framecalc →] private theorem regB1_open (a : BitVec 64) (n : Nat) (m : Mem 64)
    (h : regB1 a n m) : ∃ xs : List (BitVec 64), xs.length = n ∧ byte1Array a xs m := h

@[local framecalc →] private theorem regW8_open (a : BitVec 64) (n : Nat) (m : Mem 64)
    (h : regW8 a n m) : ∃ xs : List (BitVec 64), xs.length = n ∧ word8Array a xs m := h

private noncomputable def wsMid (c : WorkCfg) : Mem 64 → Prop :=
  region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
  region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆ region c.pbase (4 * c.poolInts)

private noncomputable def wsTailRest (c : WorkCfg) (work_len : Nat)
    (RRest : Mem 64 → Prop) : Mem 64 → Prop :=
  wsMid c ⋆ region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes) ⋆ RRest

private theorem split_work80 {p : BitVec 64} {n : Nat} {A B R : Mem 64 → Prop} {m : Mem 64}
    (hn : 80 ≤ n) (hf : p.toNat + n < 2 ^ 64) (hm : ((A ⋆ B ⋆ region p n) ⋆ R) m) :
    (A ⋆ region p 80 ⋆ (region (p + 80) (n - 80) ⋆ B ⋆ R)) m := by
  have hm' := hm
  rw [← regionSeq_eq_region (a := p) (rs := [(p, 80), (p + 80, n - 80)]) ⟨rfl, rfl, trivial⟩
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; wnf_omega)
    (by wnf_omega)] at hm'
  dsimp only [regionSeq] at hm'; fperm hm'

private theorem collapse_work {p : BitVec 64} (k : Nat) {n : Nat} {A B R : Mem 64 → Prop}
    {m : Mem 64} (hk : k ≤ n) (hf : p.toNat + n < 2 ^ 64)
    (hm : (A ⋆ region p k ⋆ (region (p + BitVec.ofNat 64 k) (n - k) ⋆ B ⋆ R)) m) :
    ((A ⋆ B ⋆ region p n) ⋆ R) m := by
  rw [← regionSeq_eq_region (a := p) (rs := [(p, k), (p + BitVec.ofNat 64 k, n - k)])
    ⟨rfl, rfl, trivial⟩
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; wnf_omega)
    (by wnf_omega)]
  dsimp only [regionSeq]; fperm hm

private theorem collapse_swap {p : BitVec 64} (k : Nat) {n : Nat} {A B R : Mem 64 → Prop}
    {m : Mem 64} (hk : k ≤ n) (hf : p.toNat + n < 2 ^ 64)
    (hm : (B ⋆ region p k ⋆ (region (p + BitVec.ofNat 64 k) (n - k) ⋆ A ⋆ R)) m) :
    ((A ⋆ B ⋆ region p n) ⋆ R) m := collapse_work k hk hf (by fperm hm)

private theorem split_workspace (c : WorkCfg) (work_len : Nat)
    (hlen : c.activeBytes ≤ work_len) (hwfit : c.hdr.toNat + work_len < 2 ^ 64)
    {Hdr RRest : Mem 64 → Prop} {m : Mem 64}
    (hm : (Hdr ⋆ region (c.hdr + 80) (work_len - 80) ⋆ RRest) m) :
    ∃ (vs0 cs0 : List (BitVec 64)), vs0.length = c.mv + 1 ∧ cs0.length = c.cap ∧
      (byte1Array c.vb vs0 ⋆ (word8Array c.cb cs0 ⋆
        (Hdr ⋆ wsTailRest c work_len RRest))) m := by
  have hfit := c.fit_active; have hmv := c.hmv
  unfold dimacsBound at hmv; unfold WorkCfg.activeBytes at hfit hlen
  have hvb_le : c.mv + 1 ≤ c.vBytes := by unfold WorkCfg.vBytes; wnf_omega
  have htb_le : c.tRaw ≤ c.tBytes := by unfold WorkCfg.tBytes WorkCfg.tRaw; wnf_omega
  let rs : List (BitVec 64 × Nat) :=
    [(c.vb, c.mv + 1), (c.vb + BitVec.ofNat 64 (c.mv + 1), c.vBytes - (c.mv + 1)),
     (c.tb, c.tRaw), (c.tlim, c.tBytes - c.tRaw), (c.cb, 8 * c.cap), (c.pbase, 4 * c.poolInts),
     (c.hdr + BitVec.ofNat 64 c.activeBytes, work_len - c.activeBytes)]
  have hsum : (rs.map Prod.snd).sum = work_len - 80 := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold WorkCfg.activeBytes; wnf_omega
  have hcon : Contig c.vb rs := by
    dsimp only [rs, Contig]; refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, ?_, trivial⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hvb_le]; rfl
    · unfold WorkCfg.tlim WorkCfg.cb
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' htb_le]
    · rw [WorkCfg.pbase, WorkCfg.cb, WorkCfg.tb, WorkCfg.vb,
        show (80 : BitVec 64) = BitVec.ofNat 64 80 from rfl]
      repeat rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; unfold WorkCfg.activeBytes; wnf_omega
  have hrs : (Hdr ⋆ region c.vb (work_len - 80) ⋆ RRest) m := hm
  rw [← regionSeq_eq_region hcon hsum (by wnf_omega)] at hrs; dsimp only [rs, regionSeq] at hrs
  have hregs : (regB1 c.vb (c.mv + 1) ⋆ regW8 c.cb c.cap ⋆ Hdr ⋆ wsMid c ⋆
      region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes) ⋆ RRest) m := by
    unfold wsMid; framecalc using hrs [-FC.region_open]
  unfold wsTailRest; framecalc using hregs [-FC.region_open]

private theorem tailZ_to_workState (c : WorkCfg) (work_len : Nat)
    {cnf_ptr prf_ptr cur0 : BitVec 64} {cnfBytes prfBytes : List UInt8}
    {R_mem : Mem 64 → Prop} {m_pre : Mem 64}
    (hm_pre : (Eq ((c.toWsState c.pbase cur0).At c.hdr) ⋆
      (byte1Array c.vb (List.replicate (c.mv + 1) 0) ⋆
        (word8Array c.cb (List.replicate c.cap 0) ⋆
          wsTailRest c work_len
            (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem)))) m_pre) :
    (Eq (cnfBytes.At cnf_ptr) ⋆
      WorkState c 0 c.poolInts cur0
        (List.replicate c.cap 0) (List.replicate c.cap none) emp ⋆
      (region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes) ⋆
        Eq (prfBytes.At prf_ptr) ⋆ R_mem)) m_pre := by
  unfold wsTailRest wsMid at hm_pre
  rw [← word8Array_hdrWords_eq_At, ← assignBytes_empty c.mv,
    show c.pbase = c.pbase + BitVec.ofNat 64 (4 * 0) from (BitVec.add_zero c.pbase).symm] at hm_pre
  have hw : (WorkState c 0 c.poolInts cur0
      (List.replicate c.cap 0) (List.replicate c.cap none) emp ⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆
        (region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes) ⋆
          Eq (prfBytes.At prf_ptr) ⋆ R_mem))) m_pre :=
    workState_sep.mpr ⟨Nat.zero_add _, tableRel_init c.mv c.cap,
      fun _ hf => by simpa [region_zero] using hf, by fperm hm_pre⟩
  fperm hw

private theorem runLratCheckBytes_of_header {cnfBytes prfBytes bodyRest : List UInt8}
    {work_len mv nc : Nat} (h128 : ¬ (work_len < 128))
    (hhdr : parseHeader cnfBytes = some (mv, nc, bodyRest)) :
    runLratCheckBytes cnfBytes prfBytes work_len =
      let v_bytes := ((mv + 8) / 8) * 8; let t_raw := 4 * (mv + 1)
      let t_bytes := ((t_raw + 7) / 8) * 8; let fixed := 80 + v_bytes + t_bytes
      if work_len < fixed then false
      else
        let rem := work_len - fixed; let c_half := rem / 16
        let want := nc + prfBytes.length % 268435456 + 32
        let cap := if c_half < want then c_half else want
        if cap ≤ nc then false
        else
          match parseBodyPure mv nc ((rem - 8 * cap) / 4) [] bodyRest with
          | none => false
          | some (clauses, pool_ints') =>
            checkPrfPure mv nc pool_ints' (initClauseTable cap clauses) prfBytes := by
  unfold runLratCheckBytes; simp only [h128, ↓reduceIte, hhdr]; rfl

/-- Canonical WP proof for `lrat_check_bytes` against `lratCheckBytesExactSpec`. -/
public theorem lrat_check_bytes_wp (Γ : Env)
    (hParseHeader : Γ.Has "lb_parse_dimacs_header" lbParseDimacsHeaderSpec)
    (hParseBody : Γ.Has "lb_parse_dimacs_body" lbParseDimacsBodySpec)
    (hCheckPrf : Γ.Has "lb_check_prf" lbCheckPrfSpec) :
    ∀ args m Q X, lratCheckBytesExactSpec args m Q X → Func.wp Γ lratCheckBytes args m Q X := by
  rintro _ m0 Q X ⟨cnf_ptr, prf_ptr, work_ptr, cnfBytes, prfBytes, work_len, R_mem,
    rfl, hcnf_fit, hprf_fit, hwork_fit, hm0, hQ⟩
  unfold lratCheckBytes Func.wp; dsimp only
  have hw64 : work_len < 2 ^ 64 := by wnf_omega
  refine wp_cultl_nat_jnz (nb := 128) rfl rfl hw64 (by decide)
    (fun hlt128 => by
      rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ 0 m0 (by simp [runLratCheckBytes_lt128 hlt128]) hm0)
    fun hnot_lt128 => ?_
  let R80 := region (work_ptr + 80) (work_len - 80) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem
  have hm0_hdr := split_work80 (by wnf_omega) hwork_fit hm0
  iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2])
  refine wp_call_ret1 _ _ _
    (hParseHeader _ _ _ _ ⟨cnf_ptr, work_ptr, cnfBytes, R80, rfl, hcnf_fit, by wnf_omega,
      hm0_hdr, fun r m1 hr => hr⟩) ?_
  rintro hok m1 hhdr_res
  cases hhdr_eq : parseHeader cnfBytes with
  | none =>
    rw [hhdr_eq] at hhdr_res; obtain ⟨rfl, hm1_reg⟩ := hhdr_res
    exact wp_cnel_jnz (fun h => absurd rfl h) fun _ => by
      rw [wp_ret]; dsimp only [vals, Arg.val]
      exact hQ 0 m1 (by simp [runLratCheckBytes_hdr_none hnot_lt128 hhdr_eq])
        (collapse_work 80 (by wnf_omega) hwork_fit hm1_reg)
  | some val_hdr =>
    rcases val_hdr with ⟨mv, nc, bodyRest⟩; rw [hhdr_eq] at hhdr_res
    obtain ⟨rfl, hmv, hnc, hbody_drop, hbody_le, w2, w3, w4, w5, w6, w7, w8, hm1⟩ := hhdr_res
    refine wp_cnel_jnz (fun _ => ?_) (fun h => by cases h)
    let idx0 := cnfBytes.length - bodyRest.length; let cur0 := cnf_ptr + BitVec.ofNat 64 idx0
    let hdrInit : WsState :=
      ⟨BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6, w7, w8, cur0⟩
    have hm1_focus : (word8Array work_ptr hdrInit.toWords ⋆ (Eq (cnfBytes.At cnf_ptr) ⋆ R80)) m1 :=
      by fperm hm1
    have hreg80 : (Eq (cnfBytes.At cnf_ptr) ⋆ region work_ptr 80 ⋆ R80) m1 := by
      have hrw : ∀ f, word8Array work_ptr hdrInit.toWords f → region work_ptr 80 f := fun _ h => by
        simpa [WsState.toWords] using word8Array_to_region (by simp [WsState.toWords]) h
      sep_frame hm1_focus using [hrw]
    have hcollapse_init := collapse_work 80 (by wnf_omega) hwork_fit hreg80
    have hld_mv : loadVal m1 i64 work_ptr = some (BitVec.ofNat 64 mv) := by
      have h := load_word8Array (xs := hdrInit.toWords) (i := 0) (Nat.zero_lt_succ 9) hm1_focus
      dsimp only [hdrInit, WsState.toWords, List.getElem_cons_zero] at h
      simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
    have hld_nc : loadVal m1 i64 (work_ptr + 8) = some (BitVec.ofNat 64 nc) :=
      load_word8Array (xs := hdrInit.toWords) (i := 1)
        (Nat.succ_lt_succ (Nat.zero_lt_succ 8)) hm1_focus
    rw [wp_load]; refine ⟨_, hld_mv, ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
    rw [wp_load]; refine ⟨_, hld_nc, ?_⟩
    have hmv_lt : mv < 2 ^ 28 := hmv; have hnc_lt : nc < 2 ^ 28 := hnc
    let v_bytes := ((mv + 8) / 8) * 8; let t_raw := 4 * (mv + 1)
    let t_bytes := ((t_raw + 7) / 8) * 8; let fixed := 80 + v_bytes + t_bytes
    have hfix64 : fixed < 2 ^ 64 := Nat.lt_trans
      (by dsimp only [fixed, v_bytes, t_bytes, t_raw]; wnf_omega : fixed < 2 ^ 32) (by decide)
    have htraw_bv : (BitVec.ofNat 64 mv + 1) <<< (OfNat.ofNat 2 : Nat) =
        BitVec.ofNat 64 t_raw := by
      change (BitVec.ofNat 64 mv + BitVec.ofNat 64 1) <<< (2 : Nat) = _
      rw [bv_add_ofNat mv 1, bv_shl_ofNat (by wnf_omega) (by decide), Nat.shiftLeft_eq]
      dsimp only [t_raw]; congr 1; wnf_omega
    have hvbytes_bv : (BitVec.ofNat 64 mv + (8 : BitVec 64) &&& (-8 : BitVec 64)) =
        BitVec.ofNat 64 v_bytes := by
      have hadd : BitVec.ofNat 64 mv + (8 : BitVec 64) = BitVec.ofNat 64 (mv + 8) :=
        bv_add_ofNat mv 8
      rw [hadd, show (-8 : BitVec 64) = -(BitVec.ofNat 64 (2 ^ 3)) from rfl,
        bv_align_pow2 (by decide) (by wnf_omega)]
    have htbytes_bv : (BitVec.ofNat 64 t_raw + (7 : BitVec 64) &&& (-8 : BitVec 64)) =
        BitVec.ofNat 64 t_bytes := by
      have hadd : BitVec.ofNat 64 t_raw + (7 : BitVec 64) = BitVec.ofNat 64 (t_raw + 7) :=
        bv_add_ofNat t_raw 7
      rw [hadd, show (-8 : BitVec 64) = -(BitVec.ofNat 64 (2 ^ 3)) from rfl,
        bv_align_pow2 (by decide) (by dsimp only [t_raw]; wnf_omega)]
    have hfixed_bv : (80 : BitVec 64) + (BitVec.ofNat 64 v_bytes + BitVec.ofNat 64 t_bytes) =
        BitVec.ofNat 64 fixed := by
      rw [show (80 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
        bv_add_ofNat v_bytes t_bytes, bv_add_ofNat 80 (v_bytes + t_bytes)]
      dsimp only [fixed]; congr 1; wnf_omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hc := ‹work_len % 2 ^ 64 < _›
          rw [htraw_bv, hvbytes_bv, htbytes_bv] at hc; simp only [BitVec.toNat_ofNat] at hc
          have hlt_fixed : work_len < fixed := by
            dsimp only [fixed, v_bytes, t_bytes, t_raw] at *; wnf_omega
          rw [runLratCheckBytes_of_header hnot_lt128 hhdr_eq]; dsimp only
          dsimp only [fixed, v_bytes, t_bytes, t_raw] at hlt_fixed
          simp only [hlt_fixed, ↓reduceIte]; rfl
      · ftactic => exact hcollapse_init
      · ftactic =>
          rw [htraw_bv, hvbytes_bv, htbytes_bv, hfixed_bv] at *
          have hc := ‹¬ work_len % 2 ^ 64 < _›; simp only [BitVec.toNat_ofNat] at hc
          have hnot_lt_fixed : ¬ work_len < fixed := by
            dsimp only [fixed, v_bytes, t_bytes, t_raw] at *; wnf_omega
          let rem := work_len - fixed; let c_half := rem / 16
          let p_cap := prfBytes.length % 268435456; let want := nc + p_cap + 32
          let cap := if c_half < want then c_half else want
          rw [bv_sub_ofNat (Nat.le_of_not_lt hnot_lt_fixed) hw64,
            show (BitVec.ofNat 64 prfBytes.length &&& (268435455 : BitVec 64)) =
                BitVec.ofNat 64 p_cap by
              rw [show (268435455 : BitVec 64) = BitVec.ofNat 64 (2 ^ 28 - 1) from rfl,
                bv_and_pow2_sub_one (k := 28) (by wnf_omega)],
            show (BitVec.ofNat 64 rem) >>> (OfNat.ofNat 4 : Nat) = BitVec.ofNat 64 c_half by
              change (BitVec.ofNat 64 rem) >>> (4 : Nat) = BitVec.ofNat 64 c_half
              rw [bv_shr_ofNat (by dsimp only [rem]; wnf_omega) (by decide),
                Nat.shiftRight_eq_div_pow],
            bv_add_ofNat nc p_cap,
            show BitVec.ofNat 64 (nc + p_cap) + (32 : BitVec 64) = BitVec.ofNat 64 want from
              bv_add_ofNat (nc + p_cap) 32]
          refine wp_join_group (fun (cap_v, ()) m' => cap_v = BitVec.ofNat 64 cap ∧ m' = m1) ?_
            (fun Jgot_cap hJgot_cap => by
              have hch64 : c_half < 2 ^ 64 := by dsimp only [c_half, rem]; wnf_omega
              have hwt64 : want < 2 ^ 64 := by dsimp only [want, p_cap]; wnf_omega
              exact wp_cultl_nat_jnz rfl rfl hch64 hwt64
                (fun hlt => by rw [wp_jump]; exact hJgot_cap _ _ ⟨by simp [cap, hlt], rfl⟩)
                (fun hnlt => by rw [wp_jump]; exact hJgot_cap _ _ ⟨by simp [cap, hnlt], rfl⟩))
          rintro _ ⟨cap_v, ⟨⟩⟩ m_cap ⟨rfl, hm_cap_eq⟩
          subst m_cap; dsimp only [Blocks.get_here]
          have hcap_le_chalf : cap ≤ c_half := by dsimp only [cap]; split <;> wnf_omega
          have hcap_lt64 : cap < 2 ^ 64 := by dsimp only [c_half, rem] at hcap_le_chalf; wnf_omega
          have hnc_lt64 : nc < 2 ^ 64 := Nat.lt_trans hnc_lt (by decide : 2 ^ 28 < 2 ^ 64)
          refine wp_culel_nat_jnz rfl rfl hcap_lt64 hnc_lt64
            (fun hcap_le_nc => by
              rw [wp_ret]; dsimp only [vals, Arg.val]; refine hQ 0 m1 ?_ hcollapse_init
              rw [runLratCheckBytes_of_header hnot_lt128 hhdr_eq]; dsimp only
              dsimp only [cap, c_half, want, p_cap, rem, fixed, v_bytes, t_bytes, t_raw]
                at hnot_lt_fixed hcap_le_nc
              simp only [hnot_lt_fixed, hcap_le_nc, ↓reduceIte]; rfl)
            fun hnot_cap_le_nc => ?_
          have hnc_cap : nc < cap := by wnf_omega
          let cb_bytes := 8 * cap; let pool_rem := rem - cb_bytes; let pool_ints := pool_rem / 4
          have hcb_le_rem : cb_bytes ≤ rem := by dsimp only [cb_bytes, c_half] at *; wnf_omega
          have hact_le : 80 + v_bytes + t_bytes + 8 * cap + 4 * pool_ints ≤ work_len := by
            dsimp only [pool_ints, pool_rem, cb_bytes, rem]; wnf_omega
          have hrem64 : rem < 2 ^ 64 := by dsimp only [rem]; wnf_omega
          have hcb_shl : BitVec.ofNat 64 cap <<< 3 = BitVec.ofNat 64 cb_bytes := by
            change BitVec.ofNat 64 cap <<< (3 : Nat) = _
            rw [bv_shl_ofNat hcap_lt64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
          have hpool_and : (BitVec.ofNat 64 rem - BitVec.ofNat 64 cb_bytes) &&& (-4 : BitVec 64) =
              BitVec.ofNat 64 (4 * pool_ints) := by
            rw [bv_sub_ofNat hcb_le_rem hrem64,
              show (-4 : BitVec 64) = -(BitVec.ofNat 64 (2 ^ 2)) from rfl,
              bv_align_pow2 (by decide) (by dsimp only [cb_bytes]; wnf_omega)]
            congr 1; dsimp only [pool_ints, pool_rem]; wnf_omega
          have hrun_body : runLratCheckBytes cnfBytes prfBytes work_len =
              match parseBodyPure mv nc pool_ints [] (cnfBytes.drop idx0) with
              | none => false
              | some (clauses, pool_ints') =>
                checkPrfPure mv nc pool_ints' (initClauseTable cap clauses) prfBytes := by
            rw [runLratCheckBytes_of_header hnot_lt128 hhdr_eq]
            conv => lhs; rw [hbody_drop]
            dsimp only [idx0, pool_ints, pool_rem, cb_bytes, cap, c_half, want, p_cap, rem, fixed,
              v_bytes, t_bytes, t_raw] at hnot_lt_fixed hnot_cap_le_nc ⊢
            simp only [hnot_lt_fixed, hnot_cap_le_nc, ↓reduceIte]
          clear hrem64 hfix64 hcb_le_rem hcap_le_chalf hm0 hm0_hdr hm1 hcollapse_init hnot_lt128
            hnot_lt_fixed hnot_cap_le_nc hbody_drop
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hcb_shl] at *; rw [hpool_and]
              obtain ⟨c, hc_hdr, hc_mv, hc_nc, hc_cap, hc_pool, hc_act_le⟩ :
                  ∃ c : WorkCfg, c.hdr = work_ptr ∧ c.mv = mv ∧ c.nc = nc ∧
                    c.cap = cap ∧ c.poolInts = pool_ints ∧ c.activeBytes ≤ work_len :=
                ⟨{ hdr := work_ptr, mv := mv, nc := nc, cap := cap, poolInts := pool_ints,
                   hmv := hmv, hnc := hnc, hnc_cap := hnc_cap,
                   hfit := by dsimp only [v_bytes, t_bytes, t_raw] at hact_le; wnf_omega },
                 rfl, rfl, rfl, rfl, rfl, hact_le⟩
              subst hc_hdr
              have hvb_eq : c.hdr + 80 = c.vb := rfl
              have htb_eq : c.vb + BitVec.ofNat 64 v_bytes = c.tb := by
                dsimp only [WorkCfg.tb, WorkCfg.vBytes, v_bytes]; rw [hc_mv]
              have htlim_eq : c.tb + BitVec.ofNat 64 t_raw = c.tlim := by
                dsimp only [WorkCfg.tlim, WorkCfg.tRaw, t_raw]; rw [hc_mv]
              have hcb_eq : c.tb + BitVec.ofNat 64 t_bytes = c.cb := by
                dsimp only [WorkCfg.cb, WorkCfg.tBytes, WorkCfg.tRaw, t_bytes, t_raw]; rw [hc_mv]
              have hpbase_eq : c.cb + BitVec.ofNat 64 cb_bytes = c.pbase := by
                dsimp only [WorkCfg.pbase, cb_bytes]; rw [hc_cap]
              have hplim_eq : c.pbase + BitVec.ofNat 64 (4 * pool_ints) = c.plim := by
                dsimp only [WorkCfg.plim]; rw [hc_pool]
              rw [hvb_eq, htb_eq, htlim_eq, hcb_eq, hpbase_eq, hplim_eq]
              rw [← hc_mv, ← hc_nc, ← hc_cap, ← hc_pool] at hrun_body
              try rw [← hc_cap]
              try rw [← hc_mv]
              rw [← hc_cap] at hcap_lt64
              have hm1_ws_in :
                  (word8Array c.hdr hdrInit.toWords ⋆ region (c.hdr + 80) (work_len - 80) ⋆
                    (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem)) m1 := by
                dsimp only [R80] at hm1_focus; fperm hm1_focus
              clear hm1_focus
              obtain ⟨vs0, cs0, hvs0, hcs0, hm1_split⟩ :=
                split_workspace c work_len hc_act_le hwork_fit hm1_ws_in
              clear hm1_ws_in
              let Rest0 := wsTailRest c work_len
                (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem)
              refine wp_join0 (fun m_zv => (word8Array c.cb cs0 ⋆
                  (byte1Array c.vb (List.replicate (c.mv + 1) 0) ⋆
                    (word8Array c.hdr hdrInit.toWords ⋆ Rest0))) m_zv) ?_ ?_
              · intro _ m_zv hm_zv
                refine wp_join0 (fun m_zcb => (word8Array c.hdr hdrInit.toWords ⋆
                    (byte1Array c.vb (List.replicate (c.mv + 1) 0) ⋆
                      (word8Array c.cb (List.replicate c.cap 0) ⋆ Rest0))) m_zcb) ?_ ?_
                · intro _ m_zcb hm_s0
                  dsimp only [Blocks.get_here]
                  have hhdr_init : hdrInit =
                      ⟨BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, w2, w3, w4, w5,
                        w6, w7, w8, cur0⟩ := by dsimp only [hdrInit]; rw [hc_mv, hc_nc]
                  rw [hhdr_init, word8Array_wsState_eq_At] at hm_s0
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let RBody := region (c.hdr + BitVec.ofNat 64 c.activeBytes)
                        (work_len - c.activeBytes) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem
                      rename_i m_pre hm_pre
                      have hm_ws0 := tailZ_to_workState c work_len hm_pre
                      refine wp_call_ret1 _ _ _
                        (hParseBody _ _ _ _ ⟨c, cnf_ptr, cnfBytes, idx0, RBody, rfl, hcnf_fit,
                          Nat.sub_le _ _, hm_ws0, fun r m_b hr => hr⟩) ?_
                      rintro bok m_b hbody_res
                      cases hbody_eq :
                          parseBodyPure c.mv c.nc c.poolInts [] (cnfBytes.drop idx0) with
                      | none =>
                        rw [hbody_eq] at hbody_res hrun_body; obtain ⟨rfl, hm_b_reg⟩ := hbody_res
                        exact wp_cnel_jnz (fun h => absurd rfl h) fun _ => by
                          rw [wp_ret]; dsimp only [vals, Arg.val]
                          exact hQ 0 m_b (by rw [hrun_body]; rfl)
                            (collapse_work c.activeBytes hc_act_le hwork_fit hm_b_reg)
                      | some val_b =>
                        rcases val_b with ⟨clauses, poolRem'⟩
                        rw [hbody_eq] at hbody_res hrun_body
                        obtain ⟨rfl, _, _, ptrs, PoolUsed, hm_b⟩ := hbody_res
                        refine wp_cnel_jnz (fun _ => ?_) (fun h => by cases h)
                        obtain ⟨hok72, hm_b2⟩ := store_ws_cur
                          (F := Eq (cnfBytes.At cnf_ptr) ⋆ RBody) (cur' := prf_ptr) (by fperm hm_b)
                        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                        rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok72, ?_⟩
                        let RPrf := region (c.hdr + BitVec.ofNat 64 c.activeBytes)
                          (work_len - c.activeBytes) ⋆ Eq (cnfBytes.At cnf_ptr) ⋆ R_mem
                        have hm_prf_ws : (Eq (prfBytes.At prf_ptr) ⋆
                            WorkState c (c.poolInts - poolRem') poolRem' prf_ptr ptrs
                              (initClauseTable c.cap clauses) PoolUsed ⋆ RPrf)
                            (storeMem m_b i64 (c.hdr + 72) prf_ptr) := by
                          dsimp only [RBody, RPrf] at hm_b2 ⊢; fperm hm_b2
                        refine wp_call_ret1 _ _
                          (fun r m_fin =>
                            r = (if checkPrfPure c.mv c.nc poolRem'
                              (initClauseTable c.cap clauses) prfBytes = true then 1 else 0) ∧
                            (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ RPrf) m_fin)
                          (hCheckPrf _ _ _ _ ⟨c, prf_ptr, prfBytes, c.poolInts - poolRem', poolRem',
                            ptrs, initClauseTable c.cap clauses, PoolUsed, RPrf, rfl, hprf_fit,
                            hm_prf_ws, fun r m_fin hr hm_fin => ⟨hr, hm_fin⟩⟩) ?_
                        rintro pok m_fin ⟨hpok, hm_fin⟩
                        rw [wp_ret]; dsimp only [vals, Arg.val]
                        exact hQ pok m_fin (by rw [hpok, hrun_body])
                          (collapse_swap c.activeBytes hc_act_le hwork_fit hm_fin)
                · intro Jzcb_done hJzcb_done
                  dsimp only [Blocks.get_here]
                  refine wp_while_state1 (fun j => BitVec.ofNat 64 j) (fun j => c.cap - j)
                    (fun j m => j ≤ c.cap ∧
                      (word8Array c.cb (List.replicate j 0 ++ cs0.drop j) ⋆
                        (byte1Array c.vb (List.replicate (c.mv + 1) 0) ⋆
                          (word8Array c.hdr hdrInit.toWords ⋆ Rest0))) m)
                    (fun J hJ => by
                      rw [wp_jump]; dsimp only [vals, Arg.val]; exact hJ 0 _ ⟨Nat.zero_le _, hm_zv⟩)
                    fun J j m ⟨hj_le, hm_j⟩ ih_zcb => by
                      dsimp only [Blocks.get_here]
                      have hjl64 : j < 2 ^ 64 := Nat.lt_of_le_of_lt hj_le hcap_lt64
                      refine wp_cultl_nat_jnz rfl rfl hjl64 hcap_lt64 (fun hj_lt => ?_)
                        fun hj_ge => ?_
                      · obtain ⟨hok_j, hm_j''⟩ := store_word8Array (i := j) 0
                          (by rw [List.length_append, List.length_replicate, List.length_drop, hcs0]
                              wnf_omega) hm_j
                        rw [replicate_zero_set (hcs0 ▸ hj_lt)] at hm_j''
                        have hsh_j : BitVec.ofNat 64 j <<< (BitVec.toNat (3 : BitVec 64) % 64) =
                            BitVec.ofNat 64 (8 * j) := by
                          change BitVec.ofNat 64 j <<< (3 : Nat) = _
                          rw [bv_shl_ofNat hjl64 (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
                        iterate 2 (rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2])
                        rw [hsh_j, wp_store]; dsimp only [Arg.val]; refine ⟨hok_j, ?_⟩
                        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                        rw [wp_jump]; dsimp only [vals, Arg.val]
                        rw [show BitVec.ofNat 64 j + (1 : BitVec 64) = BitVec.ofNat 64 (j + 1) from
                          bv_add_ofNat j 1]
                        exact ih_zcb (j + 1) _ (by wnf_omega) ⟨hj_lt, hm_j''⟩
                      · obtain rfl : j = c.cap := by wnf_omega
                        rw [List.drop_of_length_le (by wnf_omega), List.append_nil] at hm_j
                        rw [wp_jump]; exact hJzcb_done _ (by fperm hm_j)
              · intro Jzv_done hJzv_done
                have hmv64 : c.mv < 2 ^ 64 :=
                  Nat.lt_trans c.hmv (by decide : dimacsBound < 2 ^ 64)
                have hmv1_64 : c.mv + 1 < 2 ^ 64 :=
                  Nat.lt_trans (Nat.add_lt_add_right c.hmv 1)
                    (by decide : dimacsBound + 1 < 2 ^ 64)
                refine wp_while_state1 (fun i => BitVec.ofNat 64 i) (fun i => (c.mv + 1) - i)
                  (fun i m => i ≤ c.mv + 1 ∧
                    (byte1Array c.vb (List.replicate i 0 ++ vs0.drop i) ⋆
                      (word8Array c.cb cs0 ⋆ (word8Array c.hdr hdrInit.toWords ⋆ Rest0))) m)
                  (fun J hJ => by
                    rw [wp_jump]; dsimp only [vals, Arg.val]
                    exact hJ 0 _ ⟨Nat.zero_le _, hm1_split⟩)
                  fun J i m ⟨hi_le, hm_i⟩ ih_zv => by
                    dsimp only [Blocks.get_here]
                    have hil64 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi_le hmv1_64
                    refine wp_culel_nat_jnz rfl rfl hil64 hmv64 (fun hi_le_mv => ?_)
                      fun hi_gt_mv => ?_
                    · have hi_lt_c : i < c.mv + 1 := Nat.lt_succ_of_le hi_le_mv
                      obtain ⟨hok_i, hm_i'⟩ := store_byte1Array (i := i) 0#8
                        (by rw [List.length_append, List.length_replicate, List.length_drop, hvs0]
                            wnf_omega) hm_i
                      rw [show (0#8).setWidth 64 = (0 : BitVec 64) from rfl,
                        replicate_zero_set (hvs0 ▸ hi_lt_c)] at hm_i'
                      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                      rw [wp_store]; dsimp only [Arg.val]; refine ⟨hok_i, ?_⟩
                      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift2]
                      rw [wp_jump]; dsimp only [vals, Arg.val]
                      rw [show BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) from
                        bv_add_ofNat i 1]
                      exact ih_zv (i + 1) _ (by wnf_omega) ⟨hi_lt_c, hm_i'⟩
                    · obtain rfl : i = c.mv + 1 := by wnf_omega
                      rw [List.drop_of_length_le (by wnf_omega), List.append_nil] at hm_i
                      rw [wp_jump]; exact hJzv_done _ (by fperm hm_i)

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
