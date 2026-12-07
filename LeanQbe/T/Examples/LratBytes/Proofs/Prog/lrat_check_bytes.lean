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
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.C0Rules
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WsAccessors
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
meta import LeanQbe.T.Logic.ProofKit
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# WP Soundness Proof for `lrat_check_bytes` (`LratBytes.Proofs.Prog.lrat_check_bytes`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes.Proofs.Prog

open Std Std.ExtHashMap Std.Sat
open Kraken.Bedrock2.Test
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes

@[local framecalc norm] private theorem fc_word8Array_eq_array64
    (a : BitVec 64) (xs : List (BitVec 64)) :
    word8Array a xs = array64 a xs :=
  (array64_eq_word8Array a xs).symm

@[local c0_store] private theorem c0_store_byte1Array_off {a off : BitVec 64} (v : BitVec 8)
    {vs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hi : off.toNat < vs.length) (hm : (byte1Array a vs ⋆ F) m) :
    storeOk m i8 (a + off) ∧
      (byte1Array a (vs.set off.toNat (v.setWidth 64)) ⋆ F) (storeMem m i8 (a + off) v) := by
  have hmem : a + BitVec.ofNat 64 off.toNat = a + off := by congr 1; c0_bv_omega
  simpa [hmem] using store_byte1Array (i := off.toNat) v hi hm

private theorem replicate_zero_set {xs : List (BitVec 64)} {i : Nat} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  apply List.ext_getElem; · simp; omega
  · grind

private theorem tableRel_init (mv cap : Nat) :
    TableRel mv cap (List.replicate cap 0) (List.replicate cap none) emp :=
  ⟨by simp, by simp, fun _ _ => by simp⟩

private def regB1 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
  ∃ xs : List (BitVec 64), xs.length = n ∧ byte1Array a xs m

private def regW8 (a : BitVec 64) (n : Nat) (m : Mem 64) : Prop :=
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

private def regionSeq : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp | (a, n) :: rs => region a n ⋆ regionSeq rs

private def Contig (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True | (b, n) :: rs => b = a ∧ Contig (b + BitVec.ofNat 64 n) rs

private theorem region_to_regionSeq (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hc : Contig a rs) (hf : (rs.map Prod.snd).sum ≤ 2 ^ 64)
    {m : Mem 64} (hm : region a (rs.map Prod.snd).sum m) : regionSeq rs m := by
  induction rs generalizing a m with
  | nil => exact FC.region_len0 a 0 rfl m hm
  | cons p rs ih =>
    rcases hc with ⟨rfl, hc'⟩
    have hm' : region p.1 (p.2 + (rs.map Prod.snd).sum) m := by simpa using hm
    rw [← region_merge_eq rfl (by simpa using hf)] at hm'
    exact sep_mono_r (fun _ => ih _ hc'
      (by simp only [List.map_cons, List.sum_cons] at hf; omega)) hm'

private theorem regionSeq_to_region (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hc : Contig a rs) (hf : (rs.map Prod.snd).sum ≤ 2 ^ 64)
    {m : Mem 64} (hm : regionSeq rs m) : region a (rs.map Prod.snd).sum m := by
  induction rs generalizing a m with
  | nil => exact FC.region_zero_of_emp a 0 rfl m hm
  | cons p rs ih =>
    rcases hc with ⟨rfl, hc'⟩
    have h12 : (region p.1 p.2 ⋆ region (p.1 + BitVec.ofNat 64 p.2) (rs.map Prod.snd).sum) m :=
      sep_mono_r (fun _ => ih _ hc' (by simp only [List.map_cons, List.sum_cons] at hf; omega)) hm
    rw [region_merge_eq rfl (by simpa using hf)] at h12; simpa using h12

private abbrev wsMid (c : WorkCfg) : Mem 64 → Prop :=
  region (c.vb + BitVec.ofNat 64 (c.mv + 1)) (c.vBytes - (c.mv + 1)) ⋆
  region c.tb c.tRaw ⋆ region c.tlim (c.tBytes - c.tRaw) ⋆ region c.pbase (4 * c.poolInts)

private theorem split_work80 {p : BitVec 64} {n : Nat} {A B R : Mem 64 → Prop} {m : Mem 64}
    (hn : 80 ≤ n) (hf : p.toNat + n < 2 ^ 64) (hm : ((A ⋆ B ⋆ region p n) ⋆ R) m) :
    (A ⋆ region p 80 ⋆ (region (p + 80) (n - 80) ⋆ B ⋆ R)) m := by
  have h : ((A ⋆ B ⋆ regionSeq [(p, 80), (p + 80, n - 80)]) ⋆ R) m :=
    sep_mono (fun _ => sep_mono_r (fun _ g => region_to_regionSeq p
      [(p, 80), (p + 80, n - 80)] ⟨rfl, rfl, trivial⟩ (by simp; omega)
      (by simpa [Nat.add_sub_cancel' hn] using g))) hm
  dsimp only [regionSeq] at h; framecalc using h

private theorem collapse_work {p : BitVec 64} (k : Nat) {n : Nat} {A B R : Mem 64 → Prop}
    {m : Mem 64} (hk : k ≤ n) (hf : p.toNat + n < 2 ^ 64)
    (hm : (A ⋆ region p k ⋆ (region (p + BitVec.ofNat 64 k) (n - k) ⋆ B ⋆ R)) m) :
    ((A ⋆ B ⋆ region p n) ⋆ R) m := by
  have h : (A ⋆ B ⋆ regionSeq [(p, k), (p + BitVec.ofNat 64 k, n - k)] ⋆ R) m := by
    dsimp only [regionSeq]; framecalc using hm
  exact sep_mono (fun _ => sep_mono_r (fun _ g => by
    simpa [Nat.add_sub_cancel' hk] using regionSeq_to_region p
      [(p, k), (p + BitVec.ofNat 64 k, n - k)] ⟨rfl, rfl, trivial⟩ (by simp; omega) g)) h

private theorem collapse_swap {p : BitVec 64} (k : Nat) {n : Nat} {A B R : Mem 64 → Prop}
    {m : Mem 64} (hk : k ≤ n) (hf : p.toNat + n < 2 ^ 64)
    (hm : (B ⋆ region p k ⋆ (region (p + BitVec.ofNat 64 k) (n - k) ⋆ A ⋆ R)) m) :
    ((A ⋆ B ⋆ region p n) ⋆ R) m := collapse_work k hk hf (by framecalc using hm)

private theorem split_workspace (c : WorkCfg) (work_len : Nat)
    (hlen : c.activeBytes ≤ work_len) (hwfit : c.hdr.toNat + work_len < 2 ^ 64)
    {R_rest : Mem 64 → Prop} {hdrInit : List (BitVec 64)} {m : Mem 64}
    (hm : (word8Array c.hdr hdrInit ⋆ region (c.hdr + 80) (work_len - 80) ⋆ R_rest) m) :
    ∃ (vs0 cs0 : List (BitVec 64)), vs0.length = c.mv + 1 ∧ cs0.length = c.cap ∧
      (byte1Array c.vb vs0 ⋆ (word8Array c.cb cs0 ⋆ (word8Array c.hdr hdrInit ⋆
        (wsMid c ⋆ region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes) ⋆
          R_rest)))) m := by
  have hfit := c.fit_active; have hmv := c.hmv
  unfold dimacsBound at hmv; unfold WorkCfg.activeBytes at hfit hlen
  have hvb_le : c.mv + 1 ≤ c.vBytes := by unfold WorkCfg.vBytes; omega
  have htb_le : c.tRaw ≤ c.tBytes := by unfold WorkCfg.tBytes WorkCfg.tRaw; omega
  let rs : List (BitVec 64 × Nat) :=
    [(c.vb, c.mv + 1), (c.vb + BitVec.ofNat 64 (c.mv + 1), c.vBytes - (c.mv + 1)),
     (c.tb, c.tRaw), (c.tlim, c.tBytes - c.tRaw), (c.cb, 8 * c.cap), (c.pbase, 4 * c.poolInts),
     (c.hdr + BitVec.ofNat 64 c.activeBytes, work_len - c.activeBytes)]
  have hsum : (rs.map Prod.snd).sum = work_len - 80 := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold WorkCfg.activeBytes; omega
  have hcon : Contig c.vb rs := by
    dsimp only [rs, Contig]; refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, ?_, trivial⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hvb_le]; rfl
    · unfold WorkCfg.tlim WorkCfg.cb
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' htb_le]
    · rw [WorkCfg.pbase, WorkCfg.cb, WorkCfg.tb, WorkCfg.vb,
        show (80 : BitVec 64) = BitVec.ofNat 64 80 from rfl]
      repeat rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; unfold WorkCfg.activeBytes; omega
  have hrs : (word8Array c.hdr hdrInit ⋆ regionSeq rs ⋆ R_rest) m := sep_mono (fun _ => sep_mono_r
    (fun _ h => region_to_regionSeq c.vb rs hcon (hsum ▸ (by omega)) (hsum ▸ h))) hm
  dsimp only [rs, regionSeq] at hrs
  have hregs : (regB1 c.vb (c.mv + 1) ⋆ regW8 c.cb c.cap ⋆ word8Array c.hdr hdrInit ⋆ wsMid c ⋆
      region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes) ⋆ R_rest) m := by
    dsimp only [wsMid]; framecalc using hrs
  dsimp only [wsMid]; framecalc using hregs

private theorem runLratCheckBytes_of_header {cnfBytes prfBytes bodyRest : List UInt8}
    {work_len mv nc : Nat} (h128 : ¬ (work_len < 128))
    (hhdr : parseHeader cnfBytes = some (mv, nc, bodyRest)) :
    runLratCheckBytes cnfBytes prfBytes work_len =
      let v_bytes := ((mv + 8) / 8) * 8
      let t_raw := 4 * (mv + 1)
      let t_bytes := ((t_raw + 7) / 8) * 8
      let fixed := 80 + v_bytes + t_bytes
      if work_len < fixed then false
      else
        let rem := work_len - fixed
        let c_half := rem / 16
        let p_cap := prfBytes.length % 268435456
        let want := nc + p_cap + 32
        let cap := if c_half < want then c_half else want
        if cap ≤ nc then false
        else
          let cb_bytes := 8 * cap
          let pool_rem := rem - cb_bytes
          let pool_ints := pool_rem / 4
          match parseBodyPure mv nc pool_ints [] bodyRest with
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
  unfold lratCheckBytes Func.wp
  c0_hstraight; c0_hsplit
  · have hlt128 : work_len < 128 := by c0_bv_omega
    c0_hstraight; exact hQ 0 m0 (by simp [runLratCheckBytes_lt128 hlt128]) hm0
  · have hnot_lt128 : ¬ work_len < 128 := by c0_bv_omega
    c0_hstraight
    let R80 := region (work_ptr + 80) (work_len - 80) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem
    have hm0_hdr := split_work80 (by omega) hwork_fit hm0
    refine wp_call_ret1 _ _ _
      (hParseHeader _ _ _ _ ⟨cnf_ptr, work_ptr, cnfBytes, R80, rfl, hcnf_fit, by omega, hm0_hdr,
        fun r m1 hr => hr⟩) ?_
    rintro hok m1 hhdr_res; c0_hstraight
    cases hhdr_eq : parseHeader cnfBytes with
    | none =>
      rw [hhdr_eq] at hhdr_res; obtain ⟨rfl, hm1_reg⟩ := hhdr_res
      c0_hstep; c0_hstraight
      exact hQ 0 m1 (by simp [runLratCheckBytes_hdr_none hnot_lt128 hhdr_eq])
        (collapse_work 80 (by omega) hwork_fit hm1_reg)
    | some val_hdr =>
      rcases val_hdr with ⟨mv, nc, bodyRest⟩
      rw [hhdr_eq] at hhdr_res
      obtain ⟨rfl, hmv, hnc, hbody_drop, hbody_le, w2, w3, w4, w5, w6, w7, w8, hm1⟩ := hhdr_res
      c0_hstep
      let idx0 := cnfBytes.length - bodyRest.length
      let cur0 := cnf_ptr + BitVec.ofNat 64 idx0
      let hdrInit : List (BitVec 64) :=
        [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, w2, w3, w4, w5, w6, w7, w8, cur0]
      have hm1_focus : (word8Array work_ptr hdrInit ⋆ (Eq (cnfBytes.At cnf_ptr) ⋆ R80)) m1 := by
        dsimp only [hdrInit, cur0, idx0]; exact sep_l_pull2 hm1
      have hcollapse_init := collapse_work 80 (by omega) hwork_fit
        (sep_l_push2 (sep_mono (fun _ h => by
          simpa [hdrInit] using word8Array_to_region (by simp [hdrInit]) h) hm1_focus))
      dsimp only [hdrInit] at hm1_focus
      refine FC.Head.head_wp_load rfl (c0_load_word8Array_zero hm1_focus (by simp)) ?_
      c0_hstraight
      refine FC.Head.head_wp_load rfl
        (c0_load_word8Array_off hm1_focus (off := 8) (by decide) (by simp)) ?_
      c0_hstraight
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, BitVec.reduceToNat, Nat.reduceDiv]
      have hmv_lt : mv < 2 ^ 28 := hmv; have hnc_lt : nc < 2 ^ 28 := hnc
      let v_bytes := ((mv + 8) / 8) * 8; let t_raw := 4 * (mv + 1)
      let t_bytes := ((t_raw + 7) / 8) * 8; let fixed := 80 + v_bytes + t_bytes
      have hfix64 : fixed < 2 ^ 64 := by dsimp [fixed, v_bytes, t_bytes, t_raw]; omega
      rw [show (BitVec.ofNat 64 mv + 1) <<< (OfNat.ofNat 2 : Nat) = BitVec.ofNat 64 t_raw by
          c0_bv_omega,
        show (BitVec.ofNat 64 mv + (8 : BitVec 64) &&& (-8 : BitVec 64)) =
            BitVec.ofNat 64 v_bytes by
          rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_add_ofNat mv 8,
            show (-8#64 : BitVec 64) = -(BitVec.ofNat 64 (2 ^ 3)) from rfl,
            bv_align_pow2 (by decide) (by omega)],
        show (BitVec.ofNat 64 t_raw + (7 : BitVec 64) &&& (-8 : BitVec 64)) =
            BitVec.ofNat 64 t_bytes by
          rw [show (7 : BitVec 64) = BitVec.ofNat 64 7 from rfl, bv_add_ofNat t_raw 7,
            show (-8 : BitVec 64) = -(BitVec.ofNat 64 (2 ^ 3)) from rfl,
            bv_align_pow2 (by decide) (by dsimp [t_raw]; omega)],
        show (80 : BitVec 64) + (BitVec.ofNat 64 v_bytes + BitVec.ofNat 64 t_bytes) =
            BitVec.ofNat 64 fixed by c0_bv_omega]
      c0_hsplit
      · have hlt_fixed : work_len < fixed := by c0_bv_omega
        c0_hstraight; refine hQ 0 m1 ?_ hcollapse_init
        rw [runLratCheckBytes_of_header hnot_lt128 hhdr_eq]; dsimp only
        dsimp only [fixed, v_bytes, t_bytes, t_raw] at hlt_fixed
        simp only [hlt_fixed, ↓reduceIte]; rfl
      · have hnot_lt_fixed : ¬ work_len < fixed := by c0_bv_omega
        c0_hstraight
        let rem := work_len - fixed; let c_half := rem / 16
        let p_cap := prfBytes.length % 268435456; let want := nc + p_cap + 32
        let cap := if c_half < want then c_half else want
        rw [bv_sub_ofNat (by omega) (by omega),
          show (BitVec.ofNat 64 prfBytes.length &&& (268435455 : BitVec 64)) =
              BitVec.ofNat 64 p_cap by
            rw [show (268435455 : BitVec 64) = BitVec.ofNat 64 (2 ^ 28 - 1) from rfl,
              bv_and_pow2_sub_one (k := 28) (by omega)],
          show (BitVec.ofNat 64 rem) >>> (4 : Nat) = BitVec.ofNat 64 c_half by
            rw [bv_shr_ofNat (by omega) (by decide), Nat.shiftRight_eq_div_pow],
          bv_add_ofNat nc p_cap,
          show BitVec.ofNat 64 (nc + p_cap) + (32 : BitVec 64) = BitVec.ofNat 64 want from
            bv_add_ofNat (nc + p_cap) 32]
        refine wp_join_group (fun (cap_v, ()) m' => cap_v = BitVec.ofNat 64 cap ∧ m' = m1) ?_ ?_
        · rintro _ ⟨cap_v, ⟨⟩⟩ m_cap ⟨rfl, hm_cap_eq⟩
          subst m_cap; c0_hstraight
          have hcap_le_chalf : cap ≤ c_half := by dsimp [cap]; split <;> omega
          have hcap_lt64 : cap < 2 ^ 64 := by dsimp [c_half, rem] at hcap_le_chalf; omega
          c0_hsplit
          · have hcap_le_nc : cap ≤ nc := by
              rwa [Nat.mod_eq_of_lt hcap_lt64, Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64)] at hc
            c0_hstraight; refine hQ 0 m1 ?_ hcollapse_init
            rw [runLratCheckBytes_of_header hnot_lt128 hhdr_eq]; dsimp only
            dsimp only [cap, c_half, want, p_cap, rem, fixed, v_bytes, t_bytes,
              t_raw] at hnot_lt_fixed hcap_le_nc
            simp only [hnot_lt_fixed, hcap_le_nc, ↓reduceIte]; rfl
          · have hnot_cap_le_nc : ¬ cap ≤ nc := by
              rwa [Nat.mod_eq_of_lt hcap_lt64, Nat.mod_eq_of_lt (by omega : nc < 2 ^ 64)] at hc
            have hnc_cap : nc < cap := by omega
            c0_hstraight
            let cb_bytes := 8 * cap; let pool_rem := rem - cb_bytes; let pool_ints := pool_rem / 4
            have hcb_le_rem : cb_bytes ≤ rem := by dsimp [cb_bytes, c_half] at *; omega
            have hact_le : 80 + v_bytes + t_bytes + 8 * cap + 4 * pool_ints ≤ work_len := by
              dsimp [pool_ints, pool_rem, cb_bytes, rem]; omega
            let c : WorkCfg := {
              hdr := work_ptr, mv := mv, nc := nc, cap := cap, poolInts := pool_ints,
              hmv := hmv, hnc := hnc, hnc_cap := hnc_cap,
              hfit := by dsimp [v_bytes, t_bytes, t_raw] at hact_le; omega
            }
            have hc_act_le : c.activeBytes ≤ work_len := hact_le
            rw [show BitVec.ofNat 64 cap <<< 3 = BitVec.ofNat 64 cb_bytes by
                rw [bv_shl_ofNat (by omega) (by decide)]
                congr 1; dsimp [cb_bytes]; simp [Nat.shiftLeft_eq]; omega,
              show (BitVec.ofNat 64 rem - BitVec.ofNat 64 cb_bytes) &&& (-4 : BitVec 64) =
                  BitVec.ofNat 64 (4 * pool_ints) by
                rw [bv_sub_ofNat hcb_le_rem (by omega),
                  show (-4 : BitVec 64) = -(BitVec.ofNat 64 (2 ^ 2)) from rfl,
                  bv_align_pow2 (by decide) (by omega)]; congr 1; dsimp [pool_ints]; omega]
            clear hfix64 hcb_le_rem hcap_le_chalf hc hm0 hm0_hdr hm1_focus
              hcollapse_init hmv_lt hnc_lt
            have hm1_ws_in : (word8Array c.hdr hdrInit ⋆ region (c.hdr + 80) (work_len - 80) ⋆
                (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem)) m1 := by
              clear hnot_lt_fixed hnot_cap_le_nc hbody_le hbody_drop
              dsimp only [c, R80, hdrInit, cur0, idx0] at hm1 ⊢; framecalc using hm1
            obtain ⟨vs0, cs0, hvs0, hcs0, hm1_split⟩ :=
              split_workspace c work_len hc_act_le hwork_fit hm1_ws_in
            let RTail := region (c.hdr + BitVec.ofNat 64 c.activeBytes) (work_len - c.activeBytes)
            let RRest := Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem
            let Rest0 := wsMid c ⋆ RTail ⋆ RRest
            let RestZcb := byte1Array c.vb (List.replicate (c.mv + 1) 0) ⋆
              (word8Array c.hdr hdrInit ⋆ Rest0)
            let RestZv := word8Array c.cb cs0 ⋆ (word8Array c.hdr hdrInit ⋆ Rest0)
            refine wp_join0 (fun m_zv => (word8Array c.cb cs0 ⋆ RestZcb) m_zv) ?_ ?_
            · intro _ m_zv hm_zv
              let TailZ := byte1Array c.vb (List.replicate (c.mv + 1) 0) ⋆
                (word8Array c.cb (List.replicate c.cap 0) ⋆ Rest0)
              refine wp_join0 (fun m_zcb => (word8Array work_ptr hdrInit ⋆ TailZ) m_zcb) ?_ ?_
              · intro _ m_zcb hm_s0
                dsimp only [hdrInit] at hm_s0
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i m_hdr hm_hdr
                    let RBody := RTail ⋆ Eq (prfBytes.At prf_ptr) ⋆ R_mem
                    have hm_ws0 : (Eq (cnfBytes.At cnf_ptr) ⋆
                        WorkState c 0 c.poolInts cur0
                          (List.replicate c.cap 0) (List.replicate c.cap none) emp ⋆
                        RBody) m_hdr := by
                      have hhdr_list : c.hdrWords c.pbase cur0 =
                          [BitVec.ofNat 64 mv, BitVec.ofNat 64 nc, BitVec.ofNat 64 cap,
                            work_ptr + 80#64, work_ptr + 80#64 + BitVec.ofNat 64 v_bytes,
                            work_ptr + 80#64 + BitVec.ofNat 64 v_bytes + BitVec.ofNat 64 t_raw,
                            work_ptr + 80#64 + BitVec.ofNat 64 v_bytes + BitVec.ofNat 64 t_bytes,
                            work_ptr + 80#64 + BitVec.ofNat 64 v_bytes + BitVec.ofNat 64 t_bytes +
                              BitVec.ofNat 64 cb_bytes + BitVec.ofNat 64 (4 * pool_ints),
                            work_ptr + 80#64 + BitVec.ofNat 64 v_bytes + BitVec.ofNat 64 t_bytes +
                              BitVec.ofNat 64 cb_bytes,
                            cur0] := by
                        dsimp only [WorkCfg.hdrWords, WorkCfg.vb, WorkCfg.tb, WorkCfg.tlim,
                          WorkCfg.cb, WorkCfg.pbase, WorkCfg.plim, WorkCfg.vBytes, WorkCfg.tBytes,
                          WorkCfg.tRaw, c, v_bytes, t_bytes, t_raw, cb_bytes, pool_ints]
                        simp only [List.cons.injEq, and_true, true_and]
                        repeat (first | apply And.intro | exact True.intro | bv_omega)
                      have hm_tmp : (word8Array c.hdr (c.hdrWords c.pbase cur0) ⋆ TailZ) m_hdr := by
                        rw [hhdr_list]; exact hm_hdr
                      dsimp only [TailZ, Rest0, wsMid, RRest] at hm_tmp
                      rw [← assignBytes_empty c.mv,
                        show c.pbase = c.pbase + BitVec.ofNat 64 (4 * 0)
                          from (BitVec.add_zero c.pbase).symm] at hm_tmp
                      exact sep_l_push2 (workState_sep.mpr
                        ⟨Nat.zero_add _, tableRel_init c.mv c.cap,
                          fun _ hf => by simpa [region_zero] using hf,
                          by clear hnot_lt_fixed hnot_cap_le_nc hbody_drop hbody_le
                             dsimp only [RBody]; framecalc using hm_tmp⟩)
                    refine wp_call_ret1 _ _ _ (hParseBody _ _ _ _ ⟨c, cnf_ptr, cnfBytes,
                        idx0, RBody, rfl, hcnf_fit, by dsimp [idx0]; omega, hm_ws0,
                        fun r m_b hr => hr⟩) ?_
                    rintro bok m_b hbody_res; c0_hstraight
                    cases hbody_eq : parseBodyPure c.mv c.nc c.poolInts []
                        (cnfBytes.drop idx0) with
                    | none =>
                      rw [hbody_eq] at hbody_res; obtain ⟨rfl, hm_b_reg⟩ := hbody_res
                      c0_hstep; c0_hstraight
                      have hbody_eq' : parseBodyPure mv nc pool_ints [] bodyRest = none := by
                        dsimp only [c, idx0] at hbody_eq; rwa [← hbody_drop] at hbody_eq
                      refine hQ 0 m_b ?_
                        (collapse_work c.activeBytes hc_act_le hwork_fit hm_b_reg)
                      rw [runLratCheckBytes_of_header hnot_lt128 hhdr_eq]; dsimp only
                      dsimp only [pool_ints, pool_rem, cb_bytes, cap, c_half, want, p_cap, rem,
                        fixed, v_bytes, t_bytes, t_raw] at hnot_lt_fixed hnot_cap_le_nc hbody_eq'
                      simp only [hnot_lt_fixed, hnot_cap_le_nc, hbody_eq', ↓reduceIte]; rfl
                    | some val_b =>
                      rcases val_b with ⟨clauses, poolRem'⟩
                      rw [hbody_eq] at hbody_res
                      obtain ⟨rfl, _, _, ptrs, PoolUsed, hm_b⟩ := hbody_res
                      c0_hstep; c0_hstraight
                      obtain ⟨hok72, hm_b2⟩ := c0_store_ws_72 (cur' := prf_ptr) (sep_l_pull2 hm_b)
                      refine ⟨hok72, ?_⟩
                      let RPrf := RTail ⋆ Eq (cnfBytes.At cnf_ptr) ⋆ R_mem
                      have hm_prf_ws : (Eq (prfBytes.At prf_ptr) ⋆
                          WorkState c (c.poolInts - poolRem') poolRem' prf_ptr
                            ptrs (initClauseTable c.cap clauses) PoolUsed ⋆ RPrf)
                          (storeMem m_b i64 (c.hdr + 72) prf_ptr) := by
                        dsimp only [RBody, RPrf] at hm_b2 ⊢; framecalc using hm_b2
                      refine wp_call_ret1 _ _ (fun r m_fin =>
                          r = (if checkPrfPure c.mv c.nc poolRem'
                            (initClauseTable c.cap clauses) prfBytes = true then 1 else 0) ∧
                          (Eq (prfBytes.At prf_ptr) ⋆ region c.hdr c.activeBytes ⋆ RPrf) m_fin)
                        (hCheckPrf _ _ _ _ ⟨c, prf_ptr, prfBytes, c.poolInts - poolRem', poolRem',
                          ptrs, initClauseTable c.cap clauses, PoolUsed, RPrf, rfl, hprf_fit,
                          hm_prf_ws, fun r m_fin hr hm_fin => ⟨hr, hm_fin⟩⟩) ?_
                      rintro pok m_fin ⟨hpok, hm_fin⟩; c0_hstraight
                      have hbody_eq' : parseBodyPure mv nc pool_ints [] bodyRest =
                          some (clauses, poolRem') := by
                        dsimp only [c, idx0] at hbody_eq; rwa [← hbody_drop] at hbody_eq
                      refine hQ pok m_fin ?_
                        (collapse_swap c.activeBytes hc_act_le hwork_fit hm_fin)
                      rw [hpok, runLratCheckBytes_of_header hnot_lt128 hhdr_eq]; dsimp only
                      dsimp only [c, pool_ints, pool_rem, cb_bytes, cap, c_half, want, p_cap, rem,
                        fixed, v_bytes, t_bytes, t_raw] at hnot_lt_fixed hnot_cap_le_nc hbody_eq' ⊢
                      simp only [hnot_lt_fixed, hnot_cap_le_nc, hbody_eq', ↓reduceIte]
              · intro Jzcb_done hJzcb_done
                refine wp_while_state1 (fun j => BitVec.ofNat 64 j) (fun j => c.cap - j)
                  (fun j m => j ≤ c.cap ∧
                    (word8Array c.cb (List.replicate j 0 ++ cs0.drop j) ⋆ RestZcb) m)
                  (fun J hJ => by c0_hstraight; exact hJ 0 _ ⟨Nat.zero_le _, by simpa using hm_zv⟩)
                  (fun J j m ⟨hj_le, hm_j⟩ ih_zcb => by
                    c0_hstraight; have hjl64 : j < 2 ^ 64 := by dsimp [c] at hj_le; omega
                    c0_hsplit
                    · have hj_lt : j < c.cap := by c0_bv_omega
                      obtain ⟨hok_j, hm_j''⟩ := store_word8Array (i := j) 0
                        (by simp [hcs0]; omega) (hm_j : (word8Array c.cb _ ⋆ RestZcb) m)
                      rw [replicate_zero_set (hcs0 ▸ hj_lt)] at hm_j''
                      c0_hstraight; rw [wp_store]
                      rw [show work_ptr + (80 : BitVec 64) + BitVec.ofNat 64 v_bytes +
                            BitVec.ofNat 64 t_bytes = c.cb from rfl,
                        show c.cb + BitVec.ofNat 64 j <<< (OfNat.ofNat 3 : Nat) =
                            c.cb + BitVec.ofNat 64 (8 * j) from by congr 1; c0_bv_omega]
                      refine ⟨hok_j, ?_⟩; c0_hstraight; dsimp only
                      rw [show BitVec.ofNat 64 j + (1 : BitVec 64) = BitVec.ofNat 64 (j + 1) from
                        by c0_bv_omega]
                      exact ih_zcb (j + 1) _ (by omega) ⟨by omega, hm_j''⟩
                    · have hj_eq : j = c.cap := by
                        dsimp only [c] at hj_le hcap_lt64 ⊢; c0_bv_omega [hj_le, hjl64, hcap_lt64]
                      subst hj_eq; rw [List.drop_of_length_le (by omega), List.append_nil] at hm_j
                      c0_hstraight
                      exact hJzcb_done _ (by
                        dsimp only [TailZ, RestZcb, Rest0, wsMid, RTail, RRest, c] at hm_j ⊢
                        framecalc using hm_j))
            · intro Jzv_done hJzv_done
              refine wp_while_state1 (fun i => BitVec.ofNat 64 i) (fun i => (c.mv + 1) - i)
                (fun i m => i ≤ c.mv + 1 ∧
                  (byte1Array c.vb (List.replicate i 0 ++ vs0.drop i) ⋆ RestZv) m)
                (fun J hJ => by c0_hstraight; exact hJ 0 _ ⟨Nat.zero_le _, by
                  simpa [RestZv, Rest0, RTail, RRest] using hm1_split⟩)
                (fun J i m ⟨hi_le, hm_i⟩ ih_zv => by
                  c0_hstraight; have hil64 : i < 2 ^ 64 := by dsimp [c] at hi_le; omega
                  c0_hsplit
                  · have hi_le_mv : i ≤ c.mv := by c0_bv_omega [hil64, c.hmv]
                    obtain ⟨hok_i, hm_i'⟩ := store_byte1Array (i := i) 0#8
                      (by simp [hvs0]; omega) hm_i
                    rw [show (0#8).setWidth 64 = (0 : BitVec 64) from rfl,
                      replicate_zero_set (hvs0 ▸ (by omega : i < c.mv + 1))] at hm_i'
                    c0_hstraight; rw [wp_store]
                    rw [show work_ptr + (80 : BitVec 64) = c.vb from rfl]
                    refine ⟨hok_i, ?_⟩; c0_hstraight; dsimp only
                    rw [show BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) from
                      bv_add_ofNat i 1]
                    exact ih_zv (i + 1) _ (by omega) ⟨by omega, hm_i'⟩
                  · have hi_eq : i = c.mv + 1 := by
                      dsimp only [c] at hi_le ⊢; c0_bv_omega [hi_le, hil64, hmv]
                    subst hi_eq; rw [List.drop_of_length_le (by omega), List.append_nil] at hm_i
                    c0_hstraight
                    exact hJzv_done _ (by
                      dsimp only [RestZv, RestZcb, Rest0, wsMid, RTail, RRest] at hm_i ⊢
                      framecalc using hm_i))
        · intro Jgot_cap hJgot_cap; c0_hstraight; c0_hsplit
          · exact hJgot_cap _ _ ⟨by simp [cap, show c_half < want by
              rwa [Nat.mod_eq_of_lt (by dsimp [c_half, rem]; omega : c_half < 2 ^ 64),
                Nat.mod_eq_of_lt (by dsimp [want, p_cap]; omega : want < 2 ^ 64)] at hc], rfl⟩
          · exact hJgot_cap _ _ ⟨by simp [cap, show ¬ c_half < want by
              rwa [Nat.mod_eq_of_lt (by dsimp [c_half, rem]; omega : c_half < 2 ^ 64),
                Nat.mod_eq_of_lt (by dsimp [want, p_cap]; omega : want < 2 ^ 64)] at hc], rfl⟩

end LeanQbe.T.Examples.LratBytes.Proofs.Prog
