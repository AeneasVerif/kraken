module

public import LeanQbe.T.Examples.Kissat.PlainSearchLemmas
public import LeanQbe.T.Examples.Kissat.PlainMinLemmas
public import LeanQbe.T.Examples.Kissat.PlainHeurLemmas
public import LeanQbe.T.Examples.Kissat.PlainPropLemmas
public import LeanQbe.T.Examples.Kissat.PlainAnalyzeLemmas
public import LeanQbe.T.Examples.Kissat.PlainIngestLemmas
public import LeanQbe.T.Examples.Kissat.PlainReduceLemmas
import LeanQbe.T.Examples.Kissat.DimacsLemmas
import LeanQbe.T.Examples.Kissat.PlainStepTactics
import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge
meta import Lean.Elab.Tactic
meta import LeanQbe.T.Examples.Kissat.PlainHeurLemmas1
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# Kissat `D-Plain` Top-Level `kissat_solve_bytes` Verification & Non-Vacuity Helpers (`Stage 3`)

Proves:
1. `plain_solve_core_wp`: parametric `(Γ : Env)` `Func.wp` proof of `kissat_solve_bytes_body`
   against `plainSolveBytesCoreSpec` (general soundness `0 | 10 | 20`, read-only CNF input,
   restored workspace `region`, plus deterministic unit-clause `UnitUnsatTrace`/`UnitSatTrace`
   witness clauses).
2. `plain_solve_bytes_wp`: headline parametric soundness against `plainSolveBytesSpec`.
3. Concrete UNSAT (`20#64`) and SAT (`10#64`) non-vacuity specs and `wlen = 2048` payload bridges.
4. Closed 59-function `Env.ofTable` assembly (`plainEnv_sound`, `plainEnv_noExit`,
   `plainEnv_moduleOk`, `plain_solve_bytes_correct`, `plain_unsat_nonvacuous`,
   `plain_sat_nonvacuous`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Plain

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.FC.Ext
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open Kraken.Bedrock2.Test

local syntax (name := tacOm) "om" : tactic
@[local tactic tacOm]
private meta def elabOm : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunOmega
@[local tactic LeanQbe.T.C0Step.tacticC0_bound]
private meta def elabBound : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunBound
local syntax (name := tacPLets) "p_lets" : tactic
@[local tactic tacPLets]
private meta def elabPLets : Lean.Elab.Tactic.Tactic := fun _ => PlainHeurTactics.phRunPureLets
local macro "p_load" h:term : tactic => `(tactic| (p_lets; refine wp_load_step $h ?_))
local macro "p_store" h:term " => " hm:ident : tactic =>
  `(tactic| (p_lets; refine wp_store_step $h fun $hm => ?_))

/-! ## 1. Pure DIMACS, bit-vector, and `PlainState` helpers -/

private theorem parseClauses_vars_pos {mv : Nat} :
    ∀ {n : Nat} {acc : CNF Nat} {bs : List UInt8} {cnf : CNF Nat},
      CnfVarsPos acc → parseClauses mv n acc bs = some cnf → CnfVarsPos cnf
  | 0, acc, bs, cnf, hacc, h => by
    rw [Dimacs.parseClauses.eq_1] at h
    cases hsw : skipWsComments bs with
    | nil => rw [hsw] at h; cases Option.some.inj h; exact hacc
    | cons _ _ => rw [hsw] at h; cases h
  | n + 1, acc, bs, cnf, hacc, h => by
    rw [Dimacs.parseClauses.eq_2] at h
    cases hpc : parseClause mv bs with
    | none => rw [hpc] at h; cases h
    | some p =>
      rcases p with ⟨cl, rest⟩
      rw [hpc] at h
      exact parseClauses_vars_pos
        (cnfVarsPos_add hacc (parseClauseAux_vars_pos (by simp) hpc)) h

private theorem parseDimacs_vars_pos {bs : List UInt8} {cnf : CNF Nat}
    (h : parseDimacs bs = some cnf) : CnfVarsPos cnf := by
  unfold parseDimacs at h
  cases hh : parseHeader bs with
  | none => rw [hh] at h; cases h
  | some p =>
    rcases p with ⟨mv, nc, rest⟩
    rw [hh] at h
    exact parseClauses_vars_pos (by intro _ hc; simp at hc) h

private theorem bv64_ugt_max_sub_false {p : BitVec 64} {n : Nat}
    (hfit : p.toNat + n < 2 ^ 64) :
    ((0xFFFFFFFFFFFFFFFF#64 - p).ult (BitVec.ofNat 64 n)) = false := by
  have hp := p.isLt
  have hmax : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := rfl
  have hsub : 0xFFFFFFFFFFFFFFFF#64 - p = BitVec.ofNat 64 (2 ^ 64 - 1 - p.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, hmax, bv64_ofNat_toNat (by om)]
    om
  rw [hsub, bv_ult_eq (by om) (by om)]
  simp only [decide_eq_false_iff_not]; om

private theorem bv64_and7_eq_ofNat (p : BitVec 64) :
    p &&& 7 = BitVec.ofNat 64 (p.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  have h := BitVec.toNat_and p 7
  have h7 : (7 : BitVec 64).toNat = 7 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod p.toNat 3] at h
  rw [h, bv64_ofNat_toNat (by om)]

/-! ## 2. Parametric `Func.wp` proofs for `kissat_solve_bytes` -/

private theorem plain_hdr_eq {cnfBytes : List UInt8} {mv nc mv' nc' : Nat}
    {rest0 rest : List UInt8}
    (hhdr0 : parseHeader cnfBytes = some (mv', nc', rest0))
    (hhdr : parseHeader cnfBytes = some (mv, nc, rest)) :
    mv = mv' ∧ nc = nc' ∧ rest = rest0 := by
  rw [hhdr0] at hhdr
  rcases Prod.mk.inj (Option.some.inj hhdr) with ⟨rfl, hnc_rest⟩
  rcases Prod.mk.inj hnc_rest with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

private def PlainSatFast (mv nc : Nat) (cnfBytes : List UInt8) (fuel : BitVec 64)
    (j0 : Nat) (st : PlainState) : Prop :=
  ∀ vals' te',
    te' < fuel.toNat →
    UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop j0) nc vals' te' →
    (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
    runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true →
    st.vals = vals' ∧ st.trail_end = te' ∧ st.propagated = te' ∧
    mv ≤ te' ∧ 0 < st.fuel.toNat

private def PlainLoopPost (cnf : CNF Nat) (cnf_ptr work_ptr : BitVec 64) (wlen : Nat)
    (fuel : BitVec 64) (cnfBytes : List UInt8) (j0 mv nc : Nat) (R : Mem 64 → Prop)
    (res_v : BitVec 64) (mb : Mem 64) : Prop :=
  (res_v = 0#64 ∨ res_v = 10#64 ∨ res_v = 20#64) ∧
  (res_v = 20#64 → cnf.Unsat) ∧
  (res_v = 10#64 → ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) ∧
  (∀ vals' te',
    te' < fuel.toNat →
    UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop j0) nc vals' te' →
    (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
    runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true →
    res_v = 10#64) ∧
  (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) mb

private theorem plain_loop_post_to_Q {cnf : CNF Nat} {cnf_ptr work_ptr : BitVec 64}
    {wlen : Nat} {fuel : BitVec 64} {cnfBytes rest0 : List UInt8} {j0 mv nc : Nat}
    {R : Mem 64 → Prop} {Q : Post [i64]}
    (hparse : parseDimacs cnfBytes = some cnf)
    (hhdr0 : parseHeader cnfBytes = some (mv, nc, rest0))
    (hdrop0 : cnfBytes.drop j0 = rest0)
    (hnot_unsat : ¬ UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop j0) nc)
    (hQ : ∀ r m',
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
      (∀ mv nc i0, 0 < fuel.toNat → plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen →
        i0 ≤ cnfBytes.length → parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc → r = 20#64) →
      (∀ mv nc i0 vals' te', te' < fuel.toNat →
        plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen → i0 ≤ cnfBytes.length →
        parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop i0) nc vals' te' →
        (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
        runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → r = 10#64) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m')
    {res_v : BitVec 64} {mb : Mem 64}
    (hp : PlainLoopPost cnf cnf_ptr work_ptr wlen fuel cnfBytes j0 mv nc R res_v mb) :
    Q (res_v, ()) mb :=
  hQ res_v mb hp.1 (fun h20 => ⟨cnf, hparse, hp.2.1 h20⟩) (fun h10 => ⟨cnf, hparse, hp.2.2.1 h10⟩)
    (fun _ _ _ _ _ _ hhdr hut => by
      obtain ⟨rfl, rfl, hrest⟩ := plain_hdr_eq hhdr0 hhdr
      exact absurd (by rwa [hdrop0, ← hrest]) hnot_unsat)
    (fun _ _ _ vals' te' hte _ _ hhdr hst hnz hcm => by
      obtain ⟨rfl, rfl, hrest⟩ := plain_hdr_eq hhdr0 hhdr
      exact hp.2.2.2.1 vals' te' hte (by rwa [hdrop0, ← hrest]) hnz hcm)
    hp.2.2.2.2

private theorem plain_loop_post_abort {cnf : CNF Nat} {cnf_ptr work_ptr : BitVec 64}
    {wlen : Nat} {fuel : BitVec 64} {cnfBytes : List UInt8} {j0 mv nc : Nat}
    {R : Mem 64 → Prop} {mb : Mem 64}
    (hsf : ∀ vals' te', te' < fuel.toNat →
      UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop j0) nc vals' te' →
      (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
      runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → False)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) mb) :
    PlainLoopPost cnf cnf_ptr work_ptr wlen fuel cnfBytes j0 mv nc R 0#64 mb :=
  ⟨Or.inl rfl, (fun h => by cases h), (fun h => by cases h),
    fun vals' te' hte hst hnz hcm => (hsf vals' te' hte hst hnz hcm).elim, hm⟩

private theorem plain_loop_post_unsat {cnf : CNF Nat} {cnf_ptr work_ptr : BitVec 64}
    {wlen : Nat} {fuel : BitVec 64} {cnfBytes : List UInt8} {j0 mv nc : Nat}
    {R : Mem 64 → Prop} {mb : Mem 64}
    (huns : cnf.Unsat)
    (hsf : ∀ vals' te', te' < fuel.toNat →
      UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop j0) nc vals' te' →
      (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
      runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → False)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) mb) :
    PlainLoopPost cnf cnf_ptr work_ptr wlen fuel cnfBytes j0 mv nc R 20#64 mb :=
  ⟨Or.inr (Or.inr rfl), fun _ => huns, (fun h => by cases h),
    fun vals' te' hte hst hnz hcm => (hsf vals' te' hte hst hnz hcm).elim, hm⟩

private theorem plain_merge_reg {cnf_ptr work_ptr hdr_addr : BitVec 64}
    {cnfBytes : List UInt8} {pNat availNat wlen : Nat} {R : Mem 64 → Prop}
    (hwfit_sub : pNat + availNat ≤ 2 ^ 64)
    (hpad : pNat + availNat = wlen) (hhdr : hdr_addr = work_ptr + BitVec.ofNat 64 pNat)
    {m' : Mem 64}
    (hm' : (bytes cnf_ptr cnfBytes ⋆ region hdr_addr availNat ⋆ (region work_ptr pNat ⋆ R)) m') :
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' := by
  subst hdr_addr hpad
  have hm1 : ((region work_ptr pNat ⋆ region (work_ptr + BitVec.ofNat 64 pNat) availNat) ⋆
      bytes cnf_ptr cnfBytes ⋆ R) m' := by fperm hm'
  sep_frame hm1 using [fun m (f : (region work_ptr pNat ⋆
    region (work_ptr + BitVec.ofNat 64 pNat) availNat) m) => pad_region_merge hwfit_sub f]

private theorem plain_merge_arena {cnf_ptr work_ptr hdr_addr : BitVec 64}
    {cnfBytes : List UInt8} {pNat availNat wlen : Nat} {R : Mem 64 → Prop}
    (hwfit_sub : pNat + availNat ≤ 2 ^ 64)
    (hpad : pNat + availNat = wlen) (hhdr : hdr_addr = work_ptr + BitVec.ofNat 64 pNat)
    (c : PlainCfg) (st : PlainState) (m' : Mem 64)
    (hch : c.hdr = hdr_addr) (hca : c.avail = availNat) (hlen : st.LengthsOk c)
    (hm' : (bytes cnf_ptr cnfBytes ⋆ PlainMem c st ⋆ (region work_ptr pNat ⋆ R)) m') :
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' := by
  apply plain_merge_reg hwfit_sub hpad hhdr
  rw [← hch, ← hca]
  sep_frame hm' using [fun m (f : PlainMem c st m) => PlainArenaInv.to_region ⟨hlen, f⟩]

private theorem plain_check_model_post {cnf : CNF Nat} {cnf_ptr work_ptr : BitVec 64}
    {wlen : Nat} {fuel : BitVec 64} {cnfBytes : List UInt8} {j0 mv nc : Nat}
    {R : Mem 64 → Prop} {valsBytes : List UInt8} {ok res_v : BitVec 64} {m7 m8 : Mem 64}
    (hparse : parseDimacs cnfBytes = some cnf)
    (hok : ok = if runKissatCheckModel cnfBytes valsBytes mv then 1#64 else 0#64)
    (hrv : res_v = (if ok = (1 : BitVec 64) then 10#64 else 0#64)) (hm8 : m8 = m7)
    (hfalse : runKissatCheckModel cnfBytes valsBytes mv = false → ∀ vals' te',
      te' < fuel.toNat →
      UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop j0) nc vals' te' →
      (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
      runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → False)
    (hm7_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m7) :
    PlainLoopPost cnf cnf_ptr work_ptr wlen fuel cnfBytes j0 mv nc R res_v m8 := by
  subst hm8 hrv
  cases hrun : runKissatCheckModel cnfBytes valsBytes mv with
  | false =>
    rw [hrun] at hok; simp at hok; subst hok
    exact plain_loop_post_abort (hfalse hrun) hm7_reg
  | true =>
    rw [hrun] at hok; simp at hok; subst hok
    obtain ⟨cnf', _, hparse', _, hnu, hsat⟩ := runKissatCheckModel_sound hrun
    rw [hparse] at hparse'; cases Option.some.inj hparse'
    exact ⟨Or.inr (Or.inl rfl), (fun h => by cases h), fun _ => ⟨hnu, hsat⟩,
      fun _ _ _ _ _ _ => rfl, hm7_reg⟩

private theorem plain_sat_s2 {c : PlainCfg} {s0 s1 s2 : PlainState}
    {cnf : CNF Nat} {cnfBytes : List UInt8} {fuel pr0 : BitVec 64} {j0 : Nat}
    {vals2 : List (BitVec 8)} {te2 prop2 : Nat} {wvec2 : List (BitVec 32)}
    {fuel2 oom2 : BitVec 64}
    (hvs2 : s2.vals = vals2) (htes2 : s2.trail_end = te2)
    (hprs2 : s2.propagated = prop2) (hfus2 : s2.fuel = fuel2)
    (hvals0 : s0.vals = List.replicate (2 * c.mv) 0#8)
    (hwvec0 : s0.wvec = List.replicate (4 * c.mv) 0#32)
    (hsat_tr : ∀ vals' te', UnitSatTrace c.mv s0.vals 0 (cnfBytes.drop j0) c.nc vals' te' →
      1#64 = 1#64 ∧ s1.vals = vals' ∧ s1.trail_end = te' ∧ s1.propagated = 0 ∧
      s1.arena_len = 0 ∧ s1.wvec = s0.wvec)
    (hfu1 : s1.fuel = s0.fuel) (hfu0 : s0.fuel = fuel) (hoom1 : s1.oom = 0#64)
    (hcore2 : PlainCoreInv c (shiftDownCnf cnf) s2)
    (hpr0_empty : s1.oom = 0#64 → (∀ l < 2 * c.mv, watchSize s1 l = 0) →
      s1.trail_end - s1.propagated ≤ s1.fuel.toNat →
      pr0 = 0#64 ∧ vals2 = s1.vals ∧ te2 = s1.trail_end ∧ prop2 = s1.trail_end ∧
      wvec2 = s1.wvec ∧ oom2 = 0#64 ∧
      fuel2.toNat = s1.fuel.toNat - (s1.trail_end - s1.propagated)) :
    ∀ vals' te', te' < fuel.toNat →
      UnitSatTrace c.mv (List.replicate (2 * c.mv) 0#8) 0 (cnfBytes.drop j0) c.nc vals' te' →
      (∀ v < c.mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
      runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) c.mv = true →
      pr0 = 0#64 ∧ s2.vals = vals' ∧ s2.trail_end = te' ∧ s2.propagated = te' ∧
      c.mv ≤ te' ∧ 0 < s2.fuel.toNat := by
  intro vals' te' hte hst hnz _
  obtain ⟨_, hvs, htes, hprs, _, hwvs⟩ := hsat_tr vals' te' (by rwa [hvals0])
  have hws0 : ∀ l < 2 * c.mv, watchSize s1 l = 0 := by
    intro l hl; unfold watchSize; rw [hwvs, hwvec0, List.getElem?_replicate]
    simp [show 2 * l + 1 < 4 * c.mv by om]
  have hres := hpr0_empty hoom1 hws0 (by rw [htes, hprs, hfu1, hfu0]; om)
  have hmv_le : c.mv ≤ te' := by
    have hle := hcore2.mv_le_te (fun v hv => by rw [hvs2, hres.2.1, hvs]; exact hnz v hv)
    rwa [htes2, hres.2.2.1, htes] at hle
  refine ⟨hres.1, by rw [hvs2, hres.2.1, hvs], by rw [htes2, hres.2.2.1, htes],
    by rw [hprs2, hres.2.2.2.1, htes], hmv_le, ?_⟩
  have hfeq := hres.2.2.2.2.2.2
  rw [hfus2, hfeq, htes, hprs, hfu1, hfu0]; om

private theorem plain_sf_s3 {c : PlainCfg} {st s3 : PlainState} {cnfBytes : List UInt8}
    {fuel pr : BitVec 64} {j0 : Nat}
    (hsf : PlainSatFast c.mv c.nc cnfBytes fuel j0 st)
    (hpr_noop : st.propagated = st.trail_end → pr = 0#64 ∧ s3 = st) :
    ∀ vals' te', te' < fuel.toNat →
      UnitSatTrace c.mv (List.replicate (2 * c.mv) 0#8) 0 (cnfBytes.drop j0) c.nc vals' te' →
      (∀ v < c.mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
      runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) c.mv = true →
      pr = 0#64 ∧ s3 = st ∧ st.vals = vals' ∧ st.trail_end = te' ∧
      c.mv ≤ te' ∧ 0 < st.fuel.toNat := by
  intro vals' te' hte hst hnz hcm
  obtain ⟨hvs, htes, hprs, hmv_le, hfpos_st⟩ := hsf vals' te' hte hst hnz hcm
  obtain ⟨hpr0', heq⟩ := hpr_noop (by om)
  exact ⟨hpr0', heq, hvs, htes, hmv_le, hfpos_st⟩

private abbrev PlainSatFastContra (mv nc : Nat) (cnfBytes : List UInt8) (fuel : BitVec 64)
    (j0 : Nat) : Prop :=
  ∀ vals' te', te' < fuel.toNat →
    UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop j0) nc vals' te' →
    (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
    runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → False

private theorem plain_init_fail {cnf_ptr work_ptr : BitVec 64} {wlen availNat : Nat}
    {fuel : BitVec 64} {cnfBytes : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hav_lt : availNat < 2 ^ 64) (hwav : wlen ≤ availNat + 7)
    (hQ : ∀ r m',
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
      (∀ mv nc i0, 0 < fuel.toNat → plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen →
        i0 ≤ cnfBytes.length → parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc → r = 20#64) →
      (∀ mv nc i0 vals' te', te' < fuel.toNat →
        plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen → i0 ≤ cnfBytes.length →
        parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop i0) nc vals' te' →
        (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
        runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → r = 10#64) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m')
    (hfail : ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
      (BitVec.ofNat 64 availNat).toNat < plainFixedBytes mv + nc * 40 + 136)
    (hm'_r : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m') : Q (0#64, ()) m' :=
  hQ 0#64 m' (Or.inl rfl) (fun h => by cases h) (fun h => by cases h)
    (fun mv nc i0 _ hsz _ hhdr _ => by
      have hlt := hfail mv nc (cnfBytes.drop i0) hhdr; rw [bv64_ofNat_toNat hav_lt] at hlt; om)
    (fun mv nc i0 _ _ _ hsz _ hhdr _ _ _ => by
      have hlt := hfail mv nc (cnfBytes.drop i0) hhdr; rw [bv64_ofNat_toNat hav_lt] at hlt; om)
    hm'_r

private theorem plain_parse_fail {c : PlainCfg} {s0 s1 : PlainState} {cnf_ptr work_ptr : BitVec 64}
    {wlen j0 : Nat} {fuel pst : BitVec 64} {cnfBytes rest0 : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hhdr0 : parseHeader cnfBytes = some (c.mv, c.nc, rest0)) (hdrop0 : cnfBytes.drop j0 = rest0)
    (hvals0 : s0.vals = List.replicate (2 * c.mv) 0#8) (hp0 : pst = 0#64)
    (hsat_tr : ∀ vals' te', UnitSatTrace c.mv s0.vals 0 (cnfBytes.drop j0) c.nc vals' te' →
      pst = 1#64 ∧ s1.vals = vals' ∧ s1.trail_end = te' ∧ s1.propagated = 0 ∧
      s1.arena_len = 0 ∧ s1.wvec = s0.wvec)
    (huns_tr : UnitUnsatTrace c.mv s0.vals (cnfBytes.drop j0) c.nc → pst = 20#64)
    (hQ : ∀ r m',
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
      (∀ mv nc i0, 0 < fuel.toNat → plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen →
        i0 ≤ cnfBytes.length → parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc → r = 20#64) →
      (∀ mv nc i0 vals' te', te' < fuel.toNat →
        plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen → i0 ≤ cnfBytes.length →
        parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop i0) nc vals' te' →
        (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
        runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → r = 10#64) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m')
    (hm'_r : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m') : Q (0#64, ()) m' :=
  hQ 0#64 m' (Or.inl rfl) (fun h => by cases h) (fun h => by cases h)
    (fun _ _ _ _ _ _ hhdr hut => by
      obtain ⟨rfl, rfl, hrest⟩ := plain_hdr_eq hhdr0 hhdr
      have h20 := huns_tr (by rw [hvals0, hdrop0, ← hrest]; exact hut); rw [hp0] at h20; cases h20)
    (fun _ _ _ vals' te' _ _ _ hhdr hst _ _ => by
      obtain ⟨rfl, rfl, hrest⟩ := plain_hdr_eq hhdr0 hhdr
      have h1 := (hsat_tr vals' te' (by rw [hvals0, hdrop0, ← hrest]; exact hst)).1
      rw [hp0] at h1; cases h1) hm'_r

private theorem plain_parse_unsat {c : PlainCfg} {s0 s1 : PlainState} {cnf_ptr work_ptr : BitVec 64}
    {wlen j0 : Nat} {fuel pst : BitVec 64} {cnfBytes rest0 : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [i64]} {m' : Mem 64}
    (hhdr0 : parseHeader cnfBytes = some (c.mv, c.nc, rest0)) (hdrop0 : cnfBytes.drop j0 = rest0)
    (hvals0 : s0.vals = List.replicate (2 * c.mv) 0#8) (hp20 : pst = 20#64)
    (hpst20 : pst = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat)
    (hsat_tr : ∀ vals' te', UnitSatTrace c.mv s0.vals 0 (cnfBytes.drop j0) c.nc vals' te' →
      pst = 1#64 ∧ s1.vals = vals' ∧ s1.trail_end = te' ∧ s1.propagated = 0 ∧
      s1.arena_len = 0 ∧ s1.wvec = s0.wvec)
    (hQ : ∀ r m',
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
      (∀ mv nc i0, 0 < fuel.toNat → plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen →
        i0 ≤ cnfBytes.length → parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitUnsatTrace mv (List.replicate (2 * mv) 0#8) (cnfBytes.drop i0) nc → r = 20#64) →
      (∀ mv nc i0 vals' te', te' < fuel.toNat →
        plainFixedBytes mv + nc * 40 + 136 + 8 ≤ wlen → i0 ≤ cnfBytes.length →
        parseHeader cnfBytes = some (mv, nc, cnfBytes.drop i0) →
        UnitSatTrace mv (List.replicate (2 * mv) 0#8) 0 (cnfBytes.drop i0) nc vals' te' →
        (∀ v < mv, vals'[2 * v]?.getD 0#8 ≠ 0#8) →
        runKissatCheckModel cnfBytes (vals'.map UInt8.ofBitVec) mv = true → r = 10#64) →
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m')
    (hm'_r : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m') : Q (20#64, ()) m' :=
  hQ 20#64 m' (Or.inr (Or.inr rfl)) (fun _ => hpst20 hp20) (fun h => by cases h)
    (fun _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ vals' te' _ _ _ hhdr hst _ _ => by
      obtain ⟨rfl, rfl, hrest⟩ := plain_hdr_eq hhdr0 hhdr
      have h1 := (hsat_tr vals' te' (by rw [hvals0, hdrop0, ← hrest]; exact hst)).1
      rw [hp20] at h1; cases h1) hm'_r

private theorem plain_cm_spec {c : PlainCfg} {st : PlainState} {cnf_ptr work_ptr : BitVec 64}
    {pNat : Nat} {cnfBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hmv_bd : c.mv < dimacsBound) (hlen : st.LengthsOk c)
    (hm : (bytes cnf_ptr cnfBytes ⋆ PlainMem c st ⋆ (region work_ptr pNat ⋆ R)) m)
    (hpost : ∀ ok mv' nc' cur' val' m7,
      ok = (if runKissatCheckModel cnfBytes (st.vals.map UInt8.ofBitVec) c.mv
            then 1#64 else 0#64) →
      (bytes cnf_ptr cnfBytes ⋆ dimacsState c.hdr mv' nc' cur' val' ⋆
        bytes c.pVals (st.vals.map UInt8.ofBitVec) ⋆
          (PlainCheckRest c st ⋆ (region work_ptr pNat ⋆ R))) m7 →
      Q (ok, ()) m7) :
    kissatCheckModelExactSpec
      (cnf_ptr, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, c.hdr, c.pVals,
        BitVec.ofNat 64 c.mv, ()) m Q X :=
  ⟨BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, st.d_cur, st.d_val,
    cnfBytes, st.vals.map UInt8.ofBitVec, c.mv, PlainCheckRest c st ⋆ (region work_ptr pNat ⋆ R),
    rfl, rfl, hcfit, by unfold dimacsBound at hmv_bd; om, by simp [hlen.vals_len],
    by simp [hlen.vals_len]; unfold dimacsBound at hmv_bd; om,
    by simpa [sep_assoc] using plainMem_to_checkModel hlen hm, hpost⟩

private theorem plain_cm_reg {cnf_ptr work_ptr hdr_addr : BitVec 64}
    {cnfBytes : List UInt8} {pNat availNat wlen : Nat} {R : Mem 64 → Prop}
    (hwfit_sub : pNat + availNat ≤ 2 ^ 64)
    (hpad : pNat + availNat = wlen) (hhdr : hdr_addr = work_ptr + BitVec.ofNat 64 pNat)
    (c : PlainCfg) (st : PlainState) {mv' nc' cur' val' : BitVec 64} {m' : Mem 64}
    (hch : c.hdr = hdr_addr) (hca : c.avail = availNat) (hlen : st.LengthsOk c)
    (hm' : (bytes cnf_ptr cnfBytes ⋆ dimacsState c.hdr mv' nc' cur' val' ⋆
      bytes c.pVals (st.vals.map UInt8.ofBitVec) ⋆ (PlainCheckRest c st ⋆
        (region work_ptr pNat ⋆ R))) m') :
    (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' :=
  plain_merge_reg hwfit_sub hpad hhdr (by
    rw [← hch, ← hca]; exact checkModel_post_to_region hlen hm')

private theorem plain_bv64_eq0_iff {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n = (0 : BitVec 64) ↔ n = 0 := by
  constructor
  · intro h; have ht := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat hn] at ht
  · intro h; rw [h]; rfl

private theorem plain_bv64_pos_sub1 {v : BitVec 64} (hne : v ≠ 0#64) :
    0 < v.toNat ∧ (v - 1).toNat = v.toNat - 1 := by
  have hpos : 0 < v.toNat :=
    Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
  refine ⟨hpos, ?_⟩
  rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]; om

private theorem plain_cm_jc_arms {ok : BitVec 64} {m7 : Mem 64} {Jc : Cont [i64]}
    (hJc : ∀ (xs : Tup Val [i64]) (m8 : Mem 64),
      (match xs with
        | (rv, ()) => rv = (if ok = (1 : BitVec 64) then 10#64 else 0#64) ∧ m8 = m7) →
      Jc xs m8) :
    (ok = (1 : BitVec 64) → Jc (10#64, ()) m7) ∧
    (ok ≠ (1 : BitVec 64) → Jc (0#64, ()) m7) :=
  ⟨fun h1 => hJc (10#64, ()) m7 ⟨by simp only [h1, ↓reduceIte], rfl⟩,
   fun hn => hJc (0#64, ()) m7 ⟨by simp only [hn, ↓reduceIte], rfl⟩⟩

private theorem plain_wp_jnz_false {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (he : wp Γ Q X e m) : wp Γ Q X (.jnz (.var false) t e) m := by
  rw [wp_jnz]; exact ⟨(fun h => by cases h), fun _ => he⟩

private theorem plain_wp_jnz_true {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t e : Expr Val Cont rs} (ht : wp Γ Q X t m) : wp Γ Q X (.jnz (.var true) t e) m := by
  rw [wp_jnz]; exact ⟨fun _ => ht, fun h => by cases h⟩

local macro "p_cm_arms" hJc:ident : tactic => `(tactic| (
  p_lets; fbranch h1 hn
  · p_lets; exact (plain_cm_jc_arms $hJc).1 h1
  · p_lets; exact (plain_cm_jc_arms $hJc).2 hn))

private theorem plain_solve_core_wp (Γ : Env)
    (hInit : ∀ a m Q X, plainInitStateSpec a m Q X →
      Γ "plain_init_state" [i64, i64, i64, i64, i64] [.bool] a m Q X)
    (hParse : ∀ a m Q X, plainParseBodySpec a m Q X → Γ "plain_parse_body" [i64, i64] [i64] a m Q X)
    (hProp : ∀ a m Q X, plainPropagateSpec a m Q X → Γ "plain_propagate" [i64] [i64] a m Q X)
    (hLucky : ∀ a m Q X, plainLuckySpec a m Q X → Γ "plain_lucky" [i64] [i64] a m Q X)
    (hAnalyze : ∀ a m Q X, plainAnalyzeSpec a m Q X → Γ "plain_analyze" [i64] [i64] a m Q X)
    (hSwitch : ∀ a m Q X, plainSwitchModeSpec a m Q X → Γ "plain_switch_mode" [i64] [] a m Q X)
    (hReduce : ∀ a m Q X, plainReduceSpec a m Q X → Γ "plain_reduce" [i64, .bool] [i64] a m Q X)
    (hRephase : ∀ a m Q X, plainRephaseSpec a m Q X → Γ "plain_rephase" [i64] [] a m Q X)
    (hRestart : ∀ a m Q X, plainRestartDueSpec a m Q X → Γ "plain_restart_due" [i64] [i64] a m Q X)
    (hBt : ∀ a m Q X, plainBacktrackSpec a m Q X → Γ "plain_backtrack" [i64, i64] [] a m Q X)
    (hDecide : ∀ a m Q X, plainDecideSpec a m Q X → Γ "plain_decide" [i64] [i64] a m Q X)
    (hCheck : ∀ a m Q X, kissatCheckModelExactSpec a m Q X →
      Γ "kissat_check_model" [i64, i64, i64, i64, i64] [i64] a m Q X) :
    ∀ args m Q X, plainSolveBytesCoreSpec args m Q X →
      Func.wp Γ kissat_solve_bytes_body args m Q X := by
  rintro ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, ⟨⟩⟩ m Q X
    ⟨cnfBytes, wlen, R, rfl, rfl, hcfit, hwfit, hm, hQ⟩
  p_lets; fbranch hf0 hfne
  · have hfz : fuel.toNat = 0 := by rw [hf0]; rfl
    p_lets; exact hQ 0#64 m (Or.inl rfl) (fun h => by cases h) (fun h => by cases h)
      (fun _ _ _ hpos => by om) (fun _ _ _ _ _ hlt => by om) hm
  have hfpos : 0 < fuel.toNat :=
    Nat.pos_of_ne_zero fun h0 => hfne (BitVec.eq_of_toNat_eq (by simpa using h0))
  p_lets; rw [wp_jnz]; simp only [Arg.val,
    show ~~~(0 : BitVec 64) = 0xFFFFFFFFFFFFFFFF#64 from rfl, bv64_ugt_max_sub_false hcfit]
  refine ⟨(fun h => by cases h), fun _ => ?_⟩
  p_lets; rw [wp_jnz]; simp only [Arg.val,
    show ~~~(0 : BitVec 64) = 0xFFFFFFFFFFFFFFFF#64 from rfl, bv64_ugt_max_sub_false hwfit]
  refine ⟨(fun h => by cases h), fun _ => ?_⟩
  let pNat : Nat := plainAlignPad work_ptr
  have hp_lt8 : pNat < 8 := plainAlignPad_lt8 work_ptr
  p_lets
  refine wp_join_group
    (fun ((pad_v, ()) : Tup Val [i64]) m2 => pad_v = BitVec.ofNat 64 pNat ∧ m2 = m)
    (fun _ ⟨pad_v, ⟨⟩⟩ m2 ⟨hpad_v, hm2⟩ => by
      subst hpad_v m2; p_lets; fbranch hw_small_bv hw_ok_bv
      · rw [show (768 : BitVec 64) = BitVec.ofNat 64 768 from rfl, bv_add_ofNat,
          bv64_ofNat_toNat (by om), bv64_ofNat_toNat (by om)] at hw_small_bv
        p_lets; exact hQ 0#64 m (Or.inl rfl) (fun h => by cases h) (fun h => by cases h)
          (fun mv nc _ _ hsz _ _ _ => by unfold plainFixedBytes at hsz; om)
          (fun mv nc _ _ _ _ hsz _ _ _ _ => by unfold plainFixedBytes at hsz; om) hm
      · rw [show (768 : BitVec 64) = BitVec.ofNat 64 768 from rfl, bv_add_ofNat,
          bv64_ofNat_toNat (by om), bv64_ofNat_toNat (by om)] at hw_ok_bv
        let hdr_addr : BitVec 64 := work_ptr + BitVec.ofNat 64 pNat
        let availNat : Nat := wlen - pNat
        have hav_eq : BitVec.ofNat 64 wlen - BitVec.ofNat 64 pNat =
            BitVec.ofNat 64 availNat := plain_bv64_sub_pad (by om) (by om)
        p_lets; rw [hav_eq]
        have hhdr_fit : hdr_addr.toNat + availNat < 2 ^ 64 := by
          rw [bv_add_ofNat_toNat (by om)]; om
        have hsplit : (bytes cnf_ptr cnfBytes ⋆
            region hdr_addr availNat ⋆ (region work_ptr pNat ⋆ R)) m := by
          have h1 : (region work_ptr wlen ⋆ (bytes cnf_ptr cnfBytes ⋆ R)) m := by fperm hm
          rw [← region_merge_eq (a := work_ptr) (n1 := pNat) (n2 := availNat) (n := wlen)
            (by om) (by om)] at h1; fperm h1
        have hmerge_arena := plain_merge_arena (pNat := pNat) (availNat := availNat) (wlen := wlen)
          (R := R) (cnf_ptr := cnf_ptr) (work_ptr := work_ptr) (hdr_addr := hdr_addr)
          (cnfBytes := cnfBytes) (by om) (by om) rfl
        have hcm_reg := plain_cm_reg (pNat := pNat) (availNat := availNat) (wlen := wlen)
          (R := R) (cnf_ptr := cnf_ptr) (work_ptr := work_ptr) (hdr_addr := hdr_addr)
          (cnfBytes := cnfBytes) (by om) (by om) rfl
        p_lets; c0_hcall hInit
        refine ⟨cnfBytes, region work_ptr pNat ⋆ R, rfl, hcfit,
          by simpa [hdr_addr, bv64_ofNat_toNat (by om : availNat < 2 ^ 64)] using hhdr_fit,
          by rw [bv64_ofNat_toNat (by om)]; om,
          by simpa [bv64_ofNat_toNat (by om : availNat < 2 ^ 64)] using hsplit, ?_, ?_⟩
        · intro m' hm' hfail
          apply plain_wp_jnz_false; p_lets
          exact plain_init_fail (by om) (by om) hQ hfail
            (plain_merge_reg (pNat := pNat) (availNat := availNat) (wlen := wlen)
              (by om) (by om) rfl
              (by simpa [bv64_ofNat_toNat (by om : availNat < 2 ^ 64)] using hm'))
        · intro c s0 j0 rest0 m0 hch hca0 hhdr0 hj0 hdrop0 hinv0 hdcur0
            hal0 _ hte0 hpr0 hcl0 hfu0 _ hprob0 _ _ hoom0 hvals0 hwvec0 _ _ hm0
          have hca : c.avail = availNat := by rw [hca0, bv64_ofNat_toNat (by om)]
          have hmv_bd := c.hmv; unfold dimacsBound at hmv_bd
          apply plain_wp_jnz_true; p_lets; rw [← hch]
          -- 6. plain_parse_body
          c0_hcall hParse
          refine ⟨c, s0, cnf_ptr, cnfBytes, j0, region work_ptr pNat ⋆ R,
            rfl, rfl, hcfit, hj0, by rwa [hdrop0], hdcur0, hcl0, hte0, hpr0, hal0,
            hoom0, hprob0, hinv0, hm0, ?_⟩
          intro pst s1 m1 hlen1 hpst_dom hfu1 hoom1 _ _ hpst20 hpst1 hsat_tr huns_tr hm1
          p_lets; fbranch hp0 hpne0
          · p_lets; exact plain_parse_fail hhdr0 hdrop0 hvals0 hp0 hsat_tr huns_tr hQ
              (hmerge_arena c s1 m1 hch hca hlen1 hm1)
          p_lets; fbranch hp20 hpne20
          · p_lets; exact plain_parse_unsat hhdr0 hdrop0 hvals0 hp20 hpst20 hsat_tr hQ
              (hmerge_arena c s1 m1 hch hca hlen1 hm1)
          have hpst_eq1 : pst = 1#64 := by
            rcases hpst_dom with rfl | rfl | rfl <;>
              first | exact absurd rfl hpne0 | rfl | exact absurd rfl hpne20
          obtain ⟨cnf, hparse, hinv1, hcl1⟩ := hpst1 hpst_eq1
          have hcnf_pos : CnfVarsPos cnf := parseDimacs_vars_pos hparse
          have hnot_unsat_trace :
              ¬ UnitUnsatTrace c.mv (List.replicate (2 * c.mv) 0#8) (cnfBytes.drop j0) c.nc :=
            fun hut => by have h20 := huns_tr (by rwa [hvals0]); rw [hpst_eq1] at h20; cases h20
          let htoQ {res_v mb} := plain_loop_post_to_Q
            hparse hhdr0 hdrop0 hnot_unsat_trace hQ (res_v := res_v) (mb := mb)
          -- 7. Initial plain_propagate(h)
          have hm1_a : (PlainMem c s1 ⋆
              (bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R)) m1 := by fperm hm1
          p_lets; c0_hcall hProp
          refine ⟨c, shiftDownCnf cnf, s1, bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R,
            rfl, hinv1.core, hm1_a, ?_⟩
          intro pr0 vals2 lvl2 rsns2 trl2 tp2 te2 prop2 unfl2 wvec2 arena2 wstk2 wlen2 wu2
            fuel2 ctype2 cref2 c0_2 c1_2 oom2 heur2 m2 s2 hcore2 _ _ _ _ _ _ hpr0_dom _ hpr0_1
            hpr0_empty _ hm2
          have hinv2 : PlainInv c (shiftDownCnf cnf) s2 := ⟨hcore2, hinv1.marks⟩
          have hm2_b : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s2 ⋆
              (region work_ptr pNat ⋆ R)) m2 := by fperm hm2
          have hsat_s2 := plain_sat_s2 rfl rfl rfl rfl hvals0 hwvec0
            (fun vals' te' hst => by
              have := hsat_tr vals' te' hst
              exact ⟨rfl, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩)
            hfu1 hfu0 hoom1 hcore2 hpr0_empty
          p_lets; fbranch hpr0_2 hpr0_ne2
          · p_lets; exact htoQ (plain_loop_post_abort (fun vals' te' hte hst hnz hcm => by
              have h0 := (hsat_s2 vals' te' hte hst hnz hcm).1; rw [hpr0_2] at h0; cases h0)
              (hmerge_arena c s2 m2 hch hca hcore2.lengths hm2_b))
          p_lets; fbranch hpr0_1eq hpr0_ne1
          · obtain ⟨_, _, hconfl⟩ := hpr0_1 hpr0_1eq
            have huns := shiftDownCnf_unsat hcnf_pos
              (level0_unsat_of_prop_conflict hcore2 hcl1 hconfl)
            p_lets; exact htoQ (plain_loop_post_unsat huns (fun vals' te' hte hst hnz hcm => by
              have h0 := (hsat_s2 vals' te' hte hst hnz hcm).1; rw [hpr0_1eq] at h0; cases h0)
              (hmerge_arena c s2 m2 hch hca hcore2.lengths hm2_b))
          let SatFast := PlainSatFast c.mv c.nc cnfBytes fuel j0
          have hsf2 : SatFast s2 := fun vals' te' hte hst hnz hcm =>
            (hsat_s2 vals' te' hte hst hnz hcm).2
          -- 8. Optional plain_lucky(h) block before the main loop
          p_lets
          refine wp_join_group
            (fun () m_pre => ∃ s_pre : PlainState,
              PlainInv c (shiftDownCnf cnf) s_pre ∧ SatFast s_pre ∧
              (bytes cnf_ptr cnfBytes ⋆ PlainMem c s_pre ⋆
                (region work_ptr pNat ⋆ R)) m_pre)
            (fun _ ⟨⟩ m_pre ⟨s_pre, hinv_pre, hsf_pre, hm_pre⟩ => by
              -- 9. Main CDCL while (true) loop, variant = st.fuel.toNat
              p_lets
              refine wp_loop_break_group
                (fun ((res_v, ()) : Tup Val [i64]) mb =>
                  PlainLoopPost cnf cnf_ptr work_ptr wlen fuel cnfBytes j0 c.mv c.nc R res_v mb)
                (fun rem () ml => ∃ st : PlainState,
                  rem = st.fuel.toNat ∧ PlainInv c (shiftDownCnf cnf) st ∧ SatFast st ∧
                  (bytes cnf_ptr cnfBytes ⋆ PlainMem c st ⋆ (region work_ptr pNat ⋆ R)) ml) ?_ ?_ ?_
              · rintro _ ⟨res_v, ⟨⟩⟩ mb hp; p_lets; exact htoQ hp
              · rintro B L rem ⟨⟩ ml hB ih ⟨st, rfl, hst_inv, hsf, hml⟩
                c0_hstep <;> first | cases ‹true = false› | p_lets
                have hml_a : (PlainMem c st ⋆
                    (bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R)) ml := by fperm hml
                -- pr = plain_propagate(h)
                c0_hcall hProp
                refine ⟨c, shiftDownCnf cnf, st,
                  bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R,
                  rfl, hst_inv.core, hml_a, ?_⟩
                intro pr vals3 lvl3 rsns3 trl3 tp3 te3 prop3 unfl3 wvec3 arena3 wstk3 wlen3 wu3
                  fuel3 ctype3 cref3 c0_3 c1_3 oom3 heur3 m3 s3 hcore3 _ hfu3_le _ _ _ _ hpr_dom _
                  hpr1 _ hpr_noop hm3
                have hs3_inv : PlainInv c (shiftDownCnf cnf) s3 := ⟨hcore3, hst_inv.marks⟩
                have hm3_b : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s3 ⋆
                    (region work_ptr pNat ⋆ R)) m3 := by fperm hm3
                have hsf_s3 := plain_sf_s3 hsf hpr_noop
                -- if (pr == 2ULL) { res = 0ULL; break; }
                p_lets; fbranch hpr2 hpr_ne2
                · p_lets
                  exact hB (0#64, ()) m3 (plain_loop_post_abort (fun vals' te' hte hst hnz hcm => by
                      have h0 := (hsf_s3 vals' te' hte hst hnz hcm).1; rw [hpr2] at h0; cases h0)
                    (hmerge_arena c s3 m3 hch hca hcore3.lengths hm3_b))
                -- if (pr == 1ULL) { ... } else { ... }
                p_lets
                refine wp_join_group
                  (fun ((_res, ()) : Tup Val [i64]) m_next => ∃ s_next : PlainState,
                    s_next.fuel.toNat < st.fuel.toNat ∧ PlainInv c (shiftDownCnf cnf) s_next ∧
                    SatFast s_next ∧ (bytes cnf_ptr cnfBytes ⋆ PlainMem c s_next ⋆
                      (region work_ptr pNat ⋆ R)) m_next)
                  (fun _ ⟨_res, ⟨⟩⟩ m_next ⟨s_next, hlt_next, hinv_next, hsf_next, hm_next⟩ => by
                    p_lets; exact ih s_next.fuel.toNat () m_next hlt_next
                      ⟨s_next, rfl, hinv_next, hsf_next, hm_next⟩)
                  (fun J2 hJ2 => by
                    p_lets; fbranch hpr1_eq hpr_ne1
                    · obtain ⟨hfuel_lt, _, hconfl⟩ := hpr1 hpr1_eq
                      have hsf_false : PlainSatFastContra c.mv c.nc cnfBytes fuel j0 :=
                        fun vals' te' hte hst hnz hcm => by
                          have h0 := (hsf_s3 vals' te' hte hst hnz hcm).1
                          rw [hpr1_eq] at h0; cases h0
                      p_load (load_arena_cur_level hm3)
                      have hcl_lt : s3.cur_level < 2 ^ 64 := by
                        have := hcore3.cur_level_le; have := hcore3.lengths.trail_end_le; om
                      p_lets; fbranch hcl0_bv hcl_ne0
                      · have hcl0 : s3.cur_level = 0 := (plain_bv64_eq0_iff hcl_lt).mp hcl0_bv
                        p_lets
                        exact hB (20#64, ()) m3 (plain_loop_post_unsat (shiftDownCnf_unsat hcnf_pos
                          (level0_unsat_of_prop_conflict hcore3 hcl0 hconfl))
                          hsf_false (hmerge_arena c s3 m3 hch hca hcore3.lengths hm3_b))
                      · p_lets; c0_hcall hAnalyze
                        refine ⟨c, shiftDownCnf cnf, s3,
                          bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R,
                          rfl, hs3_inv, analyze_confl_of_prop hconfl, hm3, ?_⟩
                        intro ast vals4 lvl4 rsns4 trl4 tp4 te4 prop4 cl4 fuel4 tc4 tl4 mrk4 tmp4
                          wvec4 arena4 alen4 wstk4 wlen4 wu4 ag4 fred4 ni4 nr4 nb4 unfl4 ctype4
                          cref4 c0_4 c1_4 oom4 mstk4 mclr4 mcl4 mcf4 heur4 m4 s4 hlen4 _ hfu4_le _
                          hast20 hast1 hm4
                        have hm4_b : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s4 ⋆
                            (region work_ptr pNat ⋆ R)) m4 := by fperm hm4
                        p_lets; fbranch ha20 hna20
                        · p_lets
                          exact hB (20#64, ()) m4 (plain_loop_post_unsat
                            (shiftDownCnf_unsat hcnf_pos (hast20 ha20)) hsf_false
                            (hmerge_arena c s4 m4 hch hca hlen4 hm4_b))
                        · have habort := hB (0#64, ()) m4 (plain_loop_post_abort hsf_false
                            (hmerge_arena c s4 m4 hch hca hlen4 hm4_b))
                          p_lets; fbranch hne1 heq1
                          · p_lets; exact habort
                          · p_load (load_arena_oom hm4); p_lets; fbranch hoom_nz hoom_z
                            · p_lets; exact habort
                            · p_lets
                              exact hJ2 _ m4 ⟨s4, by dsimp only [s4, s3] at hfu4_le ⊢; om,
                                (hast1 heq1).1, fun vals' te' hte hst hnz hcm =>
                                  (hsf_false vals' te' hte hst hnz hcm).elim, hm4_b⟩
                    · -- pr == 0: check fuel, decrement, branch on trail_end < mv
                      p_load (load_arena_fuel hm3); p_lets; fbranch hf3_0 hf3_ne
                      · p_lets
                        exact hB (0#64, ()) m3 (plain_loop_post_abort
                          (fun vals' te' hte hst hnz hcm => by
                            obtain ⟨_, heq, _, _, _, hfpos_st⟩ :=
                              hsf_s3 vals' te' hte hst hnz hcm
                            have hfz3 : s3.fuel.toNat = 0 := by rw [hf3_0]; rfl
                            rw [heq] at hfz3; om)
                          (hmerge_arena c s3 m3 hch hca hcore3.lengths hm3_b))
                      · obtain ⟨hf3_pos, hf3_sub⟩ := plain_bv64_pos_sub1 hf3_ne
                        p_load (load_arena_fuel hm3)
                        p_store (store_arena_fuel (s3.fuel - 1) hm3) => hmf
                        let s3' : PlainState := { s3 with fuel := s3.fuel - 1 }
                        have hs3'_inv : PlainInv c (shiftDownCnf cnf) s3' :=
                          plainInv_with_fuel hs3_inv (s3.fuel - 1)
                        have hf3'_lt : s3'.fuel.toNat < st.fuel.toNat := by
                          dsimp only [s3']; rw [hf3_sub]; dsimp only [s3] at hf3_pos ⊢; om
                        p_load (load_arena_trail_end hmf); p_load (load_arena_mv hmf)
                        have hte_le := hcore3.lengths.trail_end_le
                        p_lets; fbranch hte_lt hte_ge
                        · -- trail_end < mv: contradicts SatFast
                          rw [bv64_ofNat_toNat (by om), bv64_ofNat_toNat (by om)] at hte_lt
                          have hsf_false : PlainSatFastContra c.mv c.nc cnfBytes fuel j0 :=
                            fun vals' te' hte hst hnz hcm => by
                              obtain ⟨_, heq, _, htes, hmv_le, _⟩ :=
                                hsf_s3 vals' te' hte hst hnz hcm
                              rw [heq, htes] at hte_lt; om
                          let hsf_e {s : PlainState} : SatFast s :=
                            fun vals' te' hte hst hnz hcm =>
                              (hsf_false vals' te' hte hst hnz hcm).elim
                          p_lets; c0_hcall hSwitch
                          refine ⟨c, s3', bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R,
                            rfl, hs3'_inv.core.lengths, hmf, ?_⟩
                          intro heur4 m4 hok4 hm4
                          let s4 : PlainState := { s3' with heur := heur4 }
                          have hs4_inv : PlainInv c (shiftDownCnf cnf) s4 := hs3'_inv.with_heur hok4
                          p_lets
                          refine wp_join_group (fun xs m => J2 xs m)
                            (fun _ ⟨_, ⟨⟩⟩ _ h => by p_lets; exact h) (fun Jred hJred =>
                            wp_join_group (fun () m4' => m4' = m4) (fun _ () m4' hm4' => by
                              subst m4'; p_lets; refine wp_join_group (fun xs m => Jred xs m)
                                (fun _ ⟨_, ⟨⟩⟩ _ h => by p_lets; exact h) (fun Jrep0 hJrep0 =>
                                wp_join_group (fun () m4'' => m4'' = m4) (fun _ () m4'' hm4'' => by
                                  subst m4''; p_lets; refine wp_join_group (fun xs m => Jrep0 xs m)
                                    (fun _ ⟨_, ⟨⟩⟩ _ h => by p_lets; exact h) (fun Jrd hJrd => by
                                      p_lets; c0_hcall hRestart
                                      refine ⟨c, s4, bytes cnf_ptr cnfBytes ⋆
                                        region work_ptr pNat ⋆ R,
                                        rfl, hs4_inv.core.lengths, hm4, ?_⟩
                                      intro rdue heur5 m5 hok5 _ hm5
                                      let s5 : PlainState := { s4 with heur := heur5 }
                                      have hs5_inv := hs4_inv.with_heur hok5
                                      p_lets; fbranch hrd_nz hrd_z
                                      · p_load (load_arena_restarts hm5)
                                        p_store (store_arena_restarts (heur5.restarts + 1#64) hm5)
                                          => hm5'
                                        let h5' := { heur5 with restarts := heur5.restarts + 1#64 }
                                        let s5' : PlainState := { s5 with heur := h5' }
                                        have hs5'_inv : PlainInv c (shiftDownCnf cnf) s5' :=
                                          hs5_inv.with_heur { hok5 with }
                                        p_lets; c0_hcall hBt
                                        refine ⟨c, s5', bytes cnf_ptr cnfBytes ⋆
                                          region work_ptr pNat ⋆ R, rfl, hs5'_inv.core.lengths,
                                          hs5'_inv.core.trail_lits_lt, hm5', ?_⟩
                                        intro _ _ _ _ _ _ m6 s6 _ _ _ _ _ hcf hm6
                                        p_lets
                                        exact hJrd _ m6 (hJrep0 _ m6 (hJred _ m6 (hJ2 _ m6 ⟨s6,
                                          hf3'_lt,
                                          ⟨(hcf (shiftDownCnf cnf) hs5'_inv.core
                                            (Nat.zero_le _)).1, hs5'_inv.marks⟩,
                                          hsf_e, by fperm hm6⟩)))
                                      · p_lets; c0_hcall hDecide
                                        refine ⟨c, shiftDownCnf cnf, s5, bytes cnf_ptr cnfBytes ⋆
                                          region work_ptr pNat ⋆ R, rfl, hs5_inv, hm5, ?_⟩
                                        intro _ _ _ _ _ _ _ _ _ _ m6 s6 hs6_inv _ _ _ _ hm6
                                        have hm6_b : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s6 ⋆
                                            (region work_ptr pNat ⋆ R)) m6 := by fperm hm6
                                        p_lets; fbranch hdec0 hdec_nz
                                        · p_load (load_arena_values hm6); p_load (load_arena_mv hm6)
                                          p_lets; c0_hcall hCheck
                                          exact plain_cm_spec hcfit c.hmv hs6_inv.core.lengths hm6_b
                                            fun ok _ _ _ _ m7 hok hm7 =>
                                            let hm7_reg := hcm_reg c s6 hch hca hs6_inv.core.lengths
                                              (by simpa [sep_assoc] using hm7)
                                            wp_join_group (fun ((rv, ()) : Tup Val [i64]) m8 =>
                                              rv = (if ok = (1 : BitVec 64) then 10#64 else 0#64) ∧
                                              m8 = m7)
                                              (fun _ ⟨rv, ⟨⟩⟩ m8 ⟨hrv, hm8⟩ => by
                                                p_lets
                                                exact hB (rv, ()) m8 (plain_check_model_post hparse
                                                  hok hrv hm8 (fun _ => hsf_false) hm7_reg))
                                              fun Jc hJc => by p_cm_arms hJc
                                        · p_lets
                                          exact hJrd _ m6 (hJrep0 _ m6 (hJred _ m6 (hJ2 _ m6
                                            ⟨s6, hf3'_lt, hs6_inv, hsf_e, hm6_b⟩)))))
                                (fun Jrep hJrep => by
                                  p_load (load_arena_stable hm4); p_lets; fbranch hst0 hst_nz
                                  · p_load (load_arena_conflicts hm4)
                                    p_load (load_arena_rephase_limit hm4)
                                    p_lets; fbranch hge_rl hlt_rl
                                    · p_lets; c0_hcall hRephase
                                      refine ⟨c, shiftDownCnf cnf, s4, bytes cnf_ptr cnfBytes ⋆
                                        region work_ptr pNat ⋆ R, rfl, hs4_inv, hm4, ?_⟩
                                      intro _ _ _ _ _ _ m5 s5 hs5_inv hm5; p_lets
                                      exact hJrep0 _ m5 (hJred _ m5 (hJ2 _ m5
                                        ⟨s5, hf3'_lt, hs5_inv, hsf_e, by fperm hm5⟩))
                                    · p_lets; exact hJrep () m4 rfl
                                  · p_lets; exact hJrep () m4 rfl)))
                            (fun JredE hJredE => by
                              p_load (load_arena_num_redundant hm4); p_lets; fbranch hnr_nz hnr0
                              · p_load (load_arena_conflicts hm4)
                                p_load (load_arena_reduce_limit hm4)
                                p_lets; fbranch hge_red hlt_red
                                · p_lets; c0_hcall hReduce
                                  refine ⟨c, shiftDownCnf cnf, s4, bytes cnf_ptr cnfBytes ⋆
                                    region work_ptr pNat ⋆ R, rfl, hs4_inv.core, hm4, ?_⟩
                                  intro _ _ _ _ _ _ _ _ _ fuel5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                                    m5 s5 hlen5 _ hfu5_le _ hrr20 hrr1 _ hm5
                                  have hm5_b : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s5 ⋆
                                      (region work_ptr pNat ⋆ R)) m5 := by fperm hm5
                                  p_lets; fbranch h20 hne20
                                  · p_lets
                                    exact hB (20#64, ()) m5 (plain_loop_post_unsat
                                      (shiftDownCnf_unsat hcnf_pos (hrr20 h20)) hsf_false
                                      (hmerge_arena c s5 m5 hch hca hlen5 hm5_b))
                                  · p_lets; fbranch hne1 h1
                                    · p_lets
                                      exact hB (0#64, ()) m5 (plain_loop_post_abort hsf_false
                                        (hmerge_arena c s5 m5 hch hca hlen5 hm5_b))
                                    · p_lets
                                      exact hJred _ m5 (hJ2 _ m5 ⟨s5, by
                                        dsimp [s5, s4] at hfu5_le ⊢; om,
                                        ⟨(hrr1 h1).1, hs4_inv.marks⟩, hsf_e, hm5_b⟩)
                                · p_lets; exact hJredE () m4 rfl
                              · p_lets; exact hJredE () m4 rfl))
                        · -- trail_end >= mv: kissat_check_model (UnitSatTrace lands here)
                          p_load (load_arena_values hmf); p_load (load_arena_mv hmf)
                          p_lets; c0_hcall hCheck
                          exact plain_cm_spec hcfit c.hmv hs3'_inv.core.lengths (by fperm hmf)
                            fun ok _ _ _ _ m7 hok hm7 =>
                            let hm7_reg := hcm_reg c s3' hch hca hs3'_inv.core.lengths
                              (by simpa [sep_assoc] using hm7)
                            wp_join_group (fun ((rv, ()) : Tup Val [i64]) m8 =>
                              rv = (if ok = (1 : BitVec 64) then 10#64 else 0#64) ∧ m8 = m7)
                              (fun _ ⟨rv, ⟨⟩⟩ m8 ⟨hrv, hm8⟩ => by
                                p_lets
                                exact hB (rv, ()) m8 (plain_check_model_post hparse hok hrv hm8
                                  (fun hrun vals' te' hte hst hnz hcm => by
                                    obtain ⟨_, heq, hvs, _, _, _⟩ :=
                                      hsf_s3 vals' te' hte hst hnz hcm
                                    have hvs3 : s3'.vals = vals' := by dsimp [s3']; rw [heq, hvs]
                                    rw [hvs3, hcm] at hrun; cases hrun) hm7_reg))
                              fun Jc hJc => by p_cm_arms hJc)
              · intro B L _ hL; p_lets
                exact hL s_pre.fuel.toNat () m_pre ⟨s_pre, rfl, hinv_pre, hsf_pre, hm_pre⟩)
            (fun Jpre hJpre => by
              p_load (load_arena_trail_end hm2); p_load (load_arena_mv hm2)
              have hte_le := hcore2.lengths.trail_end_le
              p_lets; fbranch hte_lt hte_ge
              · rw [bv64_ofNat_toNat (by om), bv64_ofNat_toNat (by om)] at hte_lt
                p_load (load_arena_fuel hm2); p_lets; fbranch hfu_nz hfu_z
                · have hsf_false : PlainSatFastContra c.mv c.nc cnfBytes fuel j0 :=
                    fun vals' te' hte hst hnz hcm => by
                      obtain ⟨_, htes, _, hmv_le, _⟩ := hsf2 vals' te' hte hst hnz hcm; om
                  p_lets; c0_hcall hLucky
                  refine ⟨c, shiftDownCnf cnf, s2,
                    bytes cnf_ptr cnfBytes ⋆ region work_ptr pNat ⋆ R, rfl, hinv2, hm2, ?_⟩
                  intro lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    m3 s3 hlen3 hlr_dom hlr20 hlr10 hlr0 hm3
                  have hm3_b : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s3 ⋆
                      (region work_ptr pNat ⋆ R)) m3 := by fperm hm3
                  p_lets; fbranch h20 hne20
                  · p_lets
                    exact htoQ (plain_loop_post_unsat (shiftDownCnf_unsat hcnf_pos (hlr20 h20))
                      hsf_false (hmerge_arena c s3 m3 hch hca hlen3 hm3_b))
                  · have habort := htoQ (plain_loop_post_abort hsf_false
                      (hmerge_arena c s3 m3 hch hca hlen3 hm3_b))
                    p_lets; fbranch heq2 hne2
                    · p_lets; exact habort
                    · p_load (load_arena_oom hm3); p_lets; fbranch hoom_nz hoom_z
                      · p_lets; exact habort
                      · p_lets; fbranch h10 hne10
                        · have hs3_inv := hlr10 h10
                          p_load (load_arena_values hm3); p_load (load_arena_mv hm3)
                          p_lets; c0_hcall hCheck
                          exact plain_cm_spec hcfit c.hmv hs3_inv.core.lengths hm3_b
                            fun ok _ _ _ _ m4 hok hm4 =>
                            let hm4_reg := hcm_reg c s3 hch hca hs3_inv.core.lengths
                              (by simpa [sep_assoc] using hm4)
                            wp_join_group (fun ((rv, ()) : Tup Val [i64]) m5 =>
                              rv = (if ok = (1 : BitVec 64) then 10#64 else 0#64) ∧ m5 = m4)
                              (fun _ ⟨rv, ⟨⟩⟩ m5 ⟨hrv, hm5⟩ => by
                                p_lets
                                exact htoQ (plain_check_model_post hparse hok hrv hm5
                                  (fun _ => hsf_false) hm4_reg))
                              fun Jc hJc => by p_cm_arms hJc
                        · have hlr_eq0 : lr = 0#64 := by
                            rcases hlr_dom with rfl | rfl | rfl | rfl <;> first
                              | rfl | exact absurd rfl hne2
                              | exact absurd rfl hne10 | exact absurd rfl hne20
                          p_lets
                          exact hJpre () m3 ⟨s3, hlr0 hlr_eq0, fun vals' te' hte hst hnz hcm =>
                            (hsf_false vals' te' hte hst hnz hcm).elim, hm3_b⟩
                · p_lets; exact hJpre () m2 ⟨s2, hinv2, hsf2, hm2_b⟩
              · p_lets; exact hJpre () m2 ⟨s2, hinv2, hsf2, hm2_b⟩))
    (fun Jp hJp => by
      p_lets; fbranch hm0_bv hmne_bv
      · rw [bv64_and7_eq_ofNat work_ptr, plain_bv64_eq0_iff (by om)] at hm0_bv
        p_lets; exact hJp (0#64, ()) m ⟨by simp [pNat, plainAlignPad, hm0_bv], rfl⟩
      · have hmne : work_ptr.toNat % 8 ≠ 0 := fun h =>
          hmne_bv (by rw [bv64_and7_eq_ofNat work_ptr]; exact (plain_bv64_eq0_iff (by om)).mpr h)
        p_lets; rw [bv64_and7_eq_ofNat work_ptr]
        have hsub : (8 : BitVec 64) - BitVec.ofNat 64 (work_ptr.toNat % 8) =
            BitVec.ofNat 64 (8 - work_ptr.toNat % 8) :=
          bv_sub_ofNat (a := 8) (b := work_ptr.toNat % 8) (by om) (by decide)
        exact hJp _ m ⟨by rw [hsub]; simp [pNat, plainAlignPad, hmne], rfl⟩)

public section

theorem plain_solve_bytes_wp (Γ : Env)
    (hInit : ∀ args m Q X, plainInitStateSpec args m Q X →
      Γ "plain_init_state" [i64, i64, i64, i64, i64] [.bool] args m Q X)
    (hParse : ∀ args m Q X, plainParseBodySpec args m Q X →
      Γ "plain_parse_body" [i64, i64] [i64] args m Q X)
    (hProp : ∀ args m Q X, plainPropagateSpec args m Q X →
      Γ "plain_propagate" [i64] [i64] args m Q X)
    (hLucky : ∀ args m Q X, plainLuckySpec args m Q X →
      Γ "plain_lucky" [i64] [i64] args m Q X)
    (hAnalyze : ∀ args m Q X, plainAnalyzeSpec args m Q X →
      Γ "plain_analyze" [i64] [i64] args m Q X)
    (hSwitch : ∀ args m Q X, plainSwitchModeSpec args m Q X →
      Γ "plain_switch_mode" [i64] [] args m Q X)
    (hReduce : ∀ args m Q X, plainReduceSpec args m Q X →
      Γ "plain_reduce" [i64, .bool] [i64] args m Q X)
    (hRephase : ∀ args m Q X, plainRephaseSpec args m Q X →
      Γ "plain_rephase" [i64] [] args m Q X)
    (hRestart : ∀ args m Q X, plainRestartDueSpec args m Q X →
      Γ "plain_restart_due" [i64] [i64] args m Q X)
    (hBt : ∀ args m Q X, plainBacktrackSpec args m Q X →
      Γ "plain_backtrack" [i64, i64] [] args m Q X)
    (hDecide : ∀ args m Q X, plainDecideSpec args m Q X →
      Γ "plain_decide" [i64] [i64] args m Q X)
    (hCheck : ∀ args m Q X, kissatCheckModelExactSpec args m Q X →
      Γ "kissat_check_model" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, plainSolveBytesSpec args m Q X →
      Func.wp Γ kissat_solve_bytes_body args m Q X :=
  fun args m Q X h =>
    plain_solve_core_wp Γ hInit hParse hProp hLucky hAnalyze hSwitch hReduce hRephase hRestart hBt
      hDecide hCheck args m Q X (plainSolveBytesCoreSpec_of_spec h)

/-! ## 3. Concrete UNSAT (`20#64`) and SAT (`10#64`) non-vacuity helpers (`wlen = 2048`) -/

/-- Concrete UNSAT DIMACS input (`p cnf 1 2\n1 0\n-1 0\n`, 19 bytes). -/
@[expose] def plainNvUnsatBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 50, 10, 49, 32, 48, 10, 45, 49, 32, 48, 10]

/-- Parsed `Std.Sat.CNF Nat` for `plainNvUnsatBytes`. -/
@[expose] def plainNvUnsatCnf : CNF Nat :=
  (CNF.empty.add (CNF.Clause.ofLiterals [(1, true)])).add (CNF.Clause.ofLiterals [(1, false)])

theorem parseDimacs_plainUnsat : parseDimacs plainNvUnsatBytes = some plainNvUnsatCnf :=
  rfl

/-- Concrete SAT DIMACS input (`p cnf 1 1\n1 0\n`, 14 bytes). -/
@[expose] def plainNvSatBytes : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 49, 10, 49, 32, 48, 10]

/-- Parsed `Std.Sat.CNF Nat` for `plainNvSatBytes`. -/
@[expose] def plainNvSatCnf : CNF Nat :=
  CNF.empty.add (CNF.Clause.ofLiterals [(1, true)])

theorem parseDimacs_plainSat : parseDimacs plainNvSatBytes = some plainNvSatCnf :=
  rfl

private theorem plainNvUnsat_header :
    parseHeader plainNvUnsatBytes = some (1, 2, plainNvUnsatBytes.drop 9) := by
  decide

private theorem plainNvUnsat_trace :
    UnitUnsatTrace 1 (List.replicate 2 0#8) (plainNvUnsatBytes.drop 9) 2 := by
  have hcl1 : parseClause 1 (plainNvUnsatBytes.drop 9) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral 0], plainNvUnsatBytes.drop 13) := rfl
  have hcl2 : parseClause 1 (plainNvUnsatBytes.drop 13) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral 1], [10]) := rfl
  have hrest : ∃ cnf, parseClauses 1 0 CNF.empty [10] = some cnf := ⟨CNF.empty, rfl⟩
  exact UnitUnsatTrace.step (l := 0) (by decide) hcl1 (by decide)
    (UnitUnsatTrace.conflict (l := 1) (by decide) hcl2 (by decide) hrest)

private theorem plainNvSat_header :
    parseHeader plainNvSatBytes = some (1, 1, plainNvSatBytes.drop 9) := by
  decide

private theorem plainNvSat_trace :
    UnitSatTrace 1 (List.replicate 2 0#8) 0 (plainNvSatBytes.drop 9) 1 [1#8, 0xFF#8] 1 := by
  have hcl1 : parseClause 1 (plainNvSatBytes.drop 9) =
      some (CNF.Clause.ofLiterals [kissatLitToDimacsLiteral 0], [10]) := rfl
  have hdone : UnitSatTrace 1 [1#8, 0xFF#8] 1 [10] 0 [1#8, 0xFF#8] 1 :=
    UnitSatTrace.done (by decide)
  exact UnitSatTrace.step (l := 0) (by decide) hcl1 (by decide) (by simpa using hdone)

private theorem plainNvSat_checkModel :
    runKissatCheckModel plainNvSatBytes ([1#8, 0xFF#8].map UInt8.ofBitVec) 1 = true := by
  decide

/-- Concrete UNSAT witness contract (`plainNvUnsatBytes`, `work_len = 2048`, `fuel = 16`). -/
@[expose] def plainUnsatWitnessSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      cnf_len = BitVec.ofNat 64 plainNvUnsatBytes.length ∧
      work_len = 2048#64 ∧
      fuel = 16#64 ∧
      cnf_ptr.toNat + plainNvUnsatBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + 2048 < 2 ^ 64 ∧
      (bytes cnf_ptr plainNvUnsatBytes ⋆ region work_ptr 2048 ⋆ R) m ∧
      ∀ m', plainNvUnsatCnf.Unsat →
        (bytes cnf_ptr plainNvUnsatBytes ⋆ region work_ptr 2048 ⋆ R) m' →
        Q (20#64, ()) m'

private theorem plainCoreSpec_of_unsat
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : plainUnsatWitnessSpec args m Q X) :
    plainSolveBytesCoreSpec args m Q X := by
  obtain ⟨R, hcl, hwl, hfu, hcfit, hwfit, hm, hQ⟩ := h
  refine ⟨plainNvUnsatBytes, 2048, R, hcl, hwl, hcfit, hwfit, hm,
    fun r m' _ hu _ huns_w _ hm' => ?_⟩
  have hr20 : r = 20#64 :=
    huns_w 1 2 9 (by rw [hfu]; decide)
      (by unfold plainFixedBytes valsBytes markBytes u32VarBytes plainMinDepthOf; decide)
      (by decide) plainNvUnsat_header plainNvUnsat_trace
  subst hr20
  obtain ⟨cnf, hparse, huns⟩ := hu rfl
  rw [parseDimacs_plainUnsat] at hparse
  cases Option.some.inj hparse
  exact hQ m' huns hm'

/-- Concrete SAT witness contract (`plainNvSatBytes`, `work_len = 2048`, `fuel = 16`). -/
@[expose] def plainSatWitnessSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q _ =>
    ∃ R : Mem 64 → Prop,
      cnf_len = BitVec.ofNat 64 plainNvSatBytes.length ∧
      work_len = 2048#64 ∧
      fuel = 16#64 ∧
      cnf_ptr.toNat + plainNvSatBytes.length < 2 ^ 64 ∧
      work_ptr.toNat + 2048 < 2 ^ 64 ∧
      (bytes cnf_ptr plainNvSatBytes ⋆ region work_ptr 2048 ⋆ R) m ∧
      ∀ m', ¬ plainNvSatCnf.Unsat → (∃ α, plainNvSatCnf.Sat α) →
        (bytes cnf_ptr plainNvSatBytes ⋆ region work_ptr 2048 ⋆ R) m' →
        Q (10#64, ()) m'

private theorem plainCoreSpec_of_sat
    {args : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : plainSatWitnessSpec args m Q X) :
    plainSolveBytesCoreSpec args m Q X := by
  obtain ⟨R, hcl, hwl, hfu, hcfit, hwfit, hm, hQ⟩ := h
  refine ⟨plainNvSatBytes, 2048, R, hcl, hwl, hcfit, hwfit, hm,
    fun r m' _ _ hs _ hsat_w hm' => ?_⟩
  have hr10 : r = 10#64 :=
    hsat_w 1 1 9 [1#8, 0xFF#8] 1 (by rw [hfu]; decide)
      (by unfold plainFixedBytes valsBytes markBytes u32VarBytes plainMinDepthOf; decide)
      (by decide) plainNvSat_header plainNvSat_trace
      (fun v hv => by rw [show v = 0 by om]; decide)
      plainNvSat_checkModel
  subst hr10
  obtain ⟨cnf, hparse, hnu, hsat⟩ := hs rfl
  rw [parseDimacs_plainSat] at hparse
  cases Option.some.inj hparse
  exact hQ m' hnu hsat hm'

abbrev plainNvCnfPtr : BitVec 64 := 0x1000#64
abbrev plainNvWorkPtr (cnfBytes : List UInt8) : BitVec 64 :=
  plainNvCnfPtr + BitVec.ofNat 64 cnfBytes.length

@[expose] def plainPayload (cnfBytes : List UInt8) : List UInt8 :=
  cnfBytes ++ List.replicate 2048 0

theorem plainPayload_length (cnfBytes : List UInt8) :
    (plainPayload cnfBytes).length = cnfBytes.length + 2048 := by
  simp only [plainPayload, List.length_append, List.length_replicate]

theorem plainPayload_sep (cnfBytes : List UInt8) (hcb : cnfBytes.length ≤ 4096) :
    (bytes plainNvCnfPtr cnfBytes ⋆ region (plainNvWorkPtr cnfBytes) 2048)
      ((plainPayload cnfBytes).At plainNvCnfPtr) := by
  have h2048 : (List.replicate 2048 (0 : UInt8)).length = 2048 := List.length_replicate
  have h1 := Mem.At_append_sep cnfBytes (List.replicate 2048 0) plainNvCnfPtr
    (by simp only [h2048]; om)
  have h0 : (Eq ((cnfBytes ++ List.replicate 2048 0).At plainNvCnfPtr))
      ((plainPayload cnfBytes).At plainNvCnfPtr) := rfl
  rw [h1] at h0
  exact sep_mono_r (fun _ hfW => ⟨List.replicate 2048 0, h2048, hfW.symm⟩) h0

/-! ## 4. Closed 59-function `Env.ofTable` assembly, `ModuleOk`, and non-vacuity -/

private theorem plainFns_nodup : (plainFns.map Fn.name).Nodup := by
  have hchk := plain_acyclic
  simp only [plainModule, Module.checkAcyclic, Bool.and_eq_true] at hchk
  exact (List.nodup_append.mp (Module.namesNodup_of_checkNamesNodup hchk.1)).1

private theorem plainSpecTable_nodup (mainSpec : Spec [i64, i64, i64, i64, i64] [i64]) :
    ((plainSpecTable mainSpec).map SpecEntry.name).Nodup := by
  have h : (plainSpecTable mainSpec).map SpecEntry.name = plainFns.map Fn.name := rfl
  rw [h]
  exact plainFns_nodup

private theorem mkPlainEnv_row {mainSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    (e : SpecEntry)
    (he : e ∈ plainSpecTable mainSpec := by
      simp only [plainSpecTable, List.mem_cons, true_or, or_true])
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → mkPlainEnv mainSpec e.name e.as e.rs xs m Q X :=
  fun xs m Q X h => Env.ofTable_of_mem he (plainSpecTable_nodup mainSpec) (hno xs m Q X h)

private theorem allFns_of_forall {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h _ List.mem_cons_self, allFns_of_forall fun f hf => h f (List.mem_cons_of_mem _ hf)⟩

/-- Row-by-row `TableImpl` for all 59 functions in `plainFns` (`dimacs_fns ++ plain1_fns ++
plain2_fns`) against `plainSpecTable mainSpec` (zero N-way `rcases`). -/
private theorem mkPlainEnv_tableImpl
    (mainSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hweaken : ∀ args m Q X, mainSpec args m Q X → plainSolveBytesCoreSpec args m Q X) :
    TableImpl (mkPlainEnv mainSpec) plainFns (plainSpecTable mainSpec) := by
  let Γ := mkPlainEnv mainSpec
  let hWs := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_is_ws", [i64], [.bool], kissatIsWsSpec, true⟩
  let hDig := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_is_digit", [i64], [.bool], kissatIsDigitSpec, true⟩
  let hSwc := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_skip_ws_comments", [i64, i64], [i64], kissatSkipWsCommentsSpec, true⟩
  let hWs1 := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_skip_ws1", [i64, i64], [.bool], kissatSkipWs1Spec, true⟩
  let hNat := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_read_nat", [i64, i64], [.bool], kissatReadNatSpec, true⟩
  let hHdr := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩
  let hLit := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_next_lit", [i64, i64], [i64], kissatNextLitSpec, true⟩
  let hCheck := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64], kissatCheckModelExactSpec, true⟩
  let hIsqrt := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_isqrt", [i64], [i64], plainIsqrtSpec, true⟩
  let hIlog := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_ilog10", [i64], [i64], plainIlog10Spec, true⟩
  let hAN := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_arena_next", [i64, i32], [i32], plainArenaNextSpec, true⟩
  let hAlloc := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_alloc_cl", [i64, i32, i32, .bool], [i64], plainAllocClSpec, true⟩
  let hDefrag := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_wstack_defrag", [i64], [], plainWstackDefragSpec, true⟩
  let hWP := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_watch_push", [i64, i32, i32, i32, i32], [.bool], plainWatchPushSpec, true⟩
  let hHUp := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_heap_up", [i64, i32], [], plainHeapUpSpec, true⟩
  let hHDown := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_heap_down", [i64, i32], [], plainHeapDownSpec, true⟩
  let hHPush := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_heap_push", [i64, i32], [], plainHeapPushSpec, true⟩
  let hHPop := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_heap_pop", [i64], [i64], plainHeapPopSpec, true⟩
  let hRescale := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_rescale", [i64], [], plainRescaleSpec, true⟩
  let hBump := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_bump_var", [i64, i32], [], plainBumpVarSpec, true⟩
  let hDecay := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_bump_decay", [i64], [], plainBumpDecaySpec, true⟩
  let hQmtf := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_queue_mtf", [i64, i32], [], plainQueueMtfSpec, true⟩
  let hTickRel := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_tick_rel", [i64], [], plainTickRelSpec, true⟩
  let hEma := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_ema_update", [i64, i64], [], plainEmaUpdateSpec, true⟩
  let hAssign := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_assign", [i64, i32, i32], [], plainAssignSpec, true⟩
  let hBt := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_backtrack", [i64, i64], [], plainBacktrackSpec, true⟩
  let hAddCl := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_add_clause", [i64, i32, i32, .bool], [i64], plainAddClauseSpec, true⟩
  let hZero := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_zero_tables", [i64], [], plainZeroTablesSpec, true⟩
  let hInit := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_init_state", [i64, i64, i64, i64, i64], [.bool], plainInitStateSpec, true⟩
  let hSkip := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_skip_cl", [i64, i64], [.bool], plainSkipClSpec, true⟩
  let hIngest := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_ingest_cl", [i64, i64], [i64], plainIngestClSpec, true⟩
  let hParse := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_parse_body", [i64, i64], [i64], plainParseBodySpec, true⟩
  let hFind := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_find_repl", [i64, i64], [i64], plainFindReplSpec, true⟩
  let hPropLit := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_prop_lit", [i64, i32], [.bool], plainPropLitSpec, true⟩
  let hProp := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_propagate", [i64], [i64], plainPropagateSpec, true⟩
  let hRecomp := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_recompute_tiers", [i64], [], plainRecomputeTiersSpec, true⟩
  let hMarkRsn := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_mark_reasons", [i64, .bool], [], plainMarkReasonsSpec, true⟩
  let hRedLess := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_red_less", [i64, i32, i32], [.bool], plainRedLessSpec, true⟩
  let hSortReds := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_sort_reds", [i64, i64], [], plainSortRedsSpec, true⟩
  let hLitRank := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_lit_rank", [i64, i64, i32], [i64], plainLitRankSpec, true⟩
  let hSweep := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_sweep", [i64], [i64], plainSweepSpec, true⟩
  let hRed := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_reduce", [i64, .bool], [i64], plainReduceSpec, true⟩
  let hAnaLit := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_analyze_lit", [i64, i32, i32], [.bool], plainAnalyzeLitSpec, true⟩
  let hAnaRsn := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_analyze_rsn", [i64, i32, i32], [.bool], plainAnalyzeRsnSpec, true⟩
  let hClrMrks := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_clear_marks", [i64, i64], [], plainClearMarksSpec, true⟩
  let hMinMark := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_min_mark", [i64, i32, i8], [], plainMinMarkSpec, true⟩
  let hMinLit := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_min_lit", [i64, i32], [.bool], plainMinLitSpec, true⟩
  let hTmpLess := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_tmp_less", [i64, i64, i32, i32], [.bool], plainTmpLessSpec, true⟩
  let hSortTmp := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_sort_tmp", [i64], [], plainSortTmpSpec, true⟩
  let hShrkBlk := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_shrink_blk", [i64, i64, i64, i32, i64], [], plainShrinkBlkSpec, true⟩
  let hMinShrk := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_min_shrink", [i64], [], plainMinShrinkSpec, true⟩
  let hAnalyze := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_analyze", [i64], [i64], plainAnalyzeSpec, true⟩
  let hDecide := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_decide", [i64], [i64], plainDecideSpec, true⟩
  let hRephase := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_rephase", [i64], [], plainRephaseSpec, true⟩
  let hSwitch := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_switch_mode", [i64], [], plainSwitchModeSpec, true⟩
  let hRestart := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_restart_due", [i64], [i64], plainRestartDueSpec, true⟩
  let hLScan := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_lucky_scan", [i64, .bool, .bool], [i64], plainLuckyScanSpec, true⟩
  let hLucky := mkPlainEnv_row (mainSpec := mainSpec)
    ⟨"plain_lucky", [i64], [i64], plainLuckySpec, true⟩
  exact
    ⟨ .of (kissat_is_ws_wp Γ), .of (kissat_is_digit_wp Γ)
    , .of (kissat_skip_ws_comments_wp Γ hWs), .of (kissat_skip_ws1_wp Γ hWs)
    , .of (kissat_read_nat_wp Γ hDig hWs), .of (kissat_parse_header_wp Γ hSwc hWs1 hNat)
    , .of (kissat_next_lit_wp Γ hSwc hNat), .of (kissat_check_model_exact_wp Γ hHdr hLit hSwc)
    , .of (plain_isqrt_wp Γ), .of (plain_ilog10_wp Γ), .of (plain_arena_next_wp Γ)
    , .of (plain_alloc_cl_wp Γ), .of (plain_wstack_defrag_wp Γ)
    , .of (plain_watch_push_wp Γ hDefrag), .of (plain_heap_up_wp Γ)
    , .of (plain_heap_down_wp Γ), .of (plain_heap_push_wp Γ hHUp)
    , .of (plain_heap_pop_wp Γ hHDown), .of (plain_rescale_wp Γ)
    , .of (plain_bump_var_wp Γ hHUp hRescale), .of (plain_bump_decay_wp Γ hRescale)
    , .of (plain_queue_mtf_wp Γ), .of (plain_tick_rel_wp Γ), .of (plain_ema_update_wp Γ)
    , .of (plain_assign_wp Γ), .of (plain_backtrack_wp Γ hHPush)
    , .of (plain_add_clause_wp Γ hAlloc hWP), .of (plain_zero_tables_wp Γ)
    , .of (plain_init_state_wp Γ hHdr hZero), .of (plain_skip_cl_wp Γ hLit)
    , .of (plain_ingest_cl_wp Γ hLit hAssign hAddCl)
    , .of (plain_parse_body_wp Γ hSkip hIngest hSwc), .of (plain_find_repl_wp Γ)
    , .of (plain_prop_lit_wp Γ hFind hWP hAssign), .of (plain_propagate_wp Γ hPropLit)
    , .of (plain_recompute_tiers_wp Γ), .of (plain_mark_reasons_wp Γ)
    , .of (plain_red_less_wp Γ), .of (plain_sort_reds_wp Γ hRedLess)
    , .of (plain_lit_rank_wp Γ)
    , .of (plain_sweep_wp Γ hAN hDefrag hWP hAssign hLitRank)
    , .of (plain_reduce_wp Γ hIsqrt hBt hProp hRecomp hMarkRsn hAN hSortReds hIlog hSweep)
    , .of (plain_analyze_lit_wp Γ), .of (plain_analyze_rsn_wp Γ hAnaLit)
    , .of (plain_clear_marks_wp Γ), .of (plain_min_mark_wp Γ)
    , .of (plain_min_lit_wp Γ hMinMark), .of (plain_tmp_less_wp Γ)
    , .of (plain_sort_tmp_wp Γ hTmpLess), .of (plain_shrink_blk_wp Γ hMinLit hMinMark)
    , .of (plain_min_shrink_wp Γ hSortTmp hMinMark hMinLit hShrkBlk)
    , .of (plain_analyze_wp Γ hAnaLit hAnaRsn hClrMrks hBump hQmtf hDecay hMinShrk hTickRel
        hEma hBt hAssign hDefrag hRed hAddCl)
    , .of (plain_decide_wp Γ hHPop hAssign), .of (plain_rephase_wp Γ hBt hIlog)
    , .of (plain_switch_mode_wp Γ hHDown hIlog), .of (plain_restart_due_wp Γ)
    , .of (plain_lucky_scan_wp Γ hBt hAssign hProp hAnalyze), .of (plain_lucky_wp Γ hAN hBt hAssign
        hProp hLScan)
    , .of (fun args m Q X h =>
        plain_solve_core_wp Γ hInit hParse hProp hLucky hAnalyze hSwitch hRed hRephase hRestart
          hBt hDecide hCheck args m Q X (hweaken args m Q X h))
    , trivial ⟩

private theorem mkPlainEnv_sound
    (mainSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hweaken : ∀ args m Q X, mainSpec args m Q X → plainSolveBytesCoreSpec args m Q X) :
    ∀ f ∈ plainFns, ∀ args m Q X,
      mkPlainEnv mainSpec f.name f.as f.rs args m Q X →
      Func.wp (mkPlainEnv mainSpec) f.body args m Q X :=
  Env.ofTable_sound plainFns_nodup (mkPlainEnv_tableImpl mainSpec hweaken)

theorem mkPlainEnv_noExit (mainSpec : Spec [i64, i64, i64, i64, i64] [i64]) :
    ∀ f as bs xs m Q X X',
      mkPlainEnv mainSpec f as bs xs m Q X →
      mkPlainEnv mainSpec f as bs xs m Q X' :=
  Env.ofTable_noExit (plainSpecTable_noExit mainSpec)

private theorem mkPlainEnv_moduleOk
    (mainSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hweaken : ∀ args m Q X, mainSpec args m Q X → plainSolveBytesCoreSpec args m Q X) :
    ModuleOk (mkPlainEnv mainSpec) plainModule :=
  Env.ofTable_moduleOk plain_acyclic (allFns_of_forall plainFns_wf)
    (mkPlainEnv_tableImpl mainSpec hweaken)

theorem mkPlainEnv_solve_bytes (mainSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hno : ∀ xs m Q X, mainSpec xs m Q X → mainSpec xs m Q (fun _ _ _ _ => False)) :
    ∀ xs m Q X, mainSpec xs m Q X →
      mkPlainEnv mainSpec "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  fun xs m Q X h =>
    Env.ofTable_of_mem
      (e := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64], mainSpec, true⟩)
      (by simp [plainSpecTable]) (plainSpecTable_nodup mainSpec) (hno xs m Q X h)

/-- Headline: every function in `plainFns` satisfies its contract in `plainEnv`. -/
theorem plainEnv_sound :
    ∀ f ∈ plainFns, ∀ args m Q X,
      plainEnv f.name f.as f.rs args m Q X →
      Func.wp plainEnv f.body args m Q X :=
  mkPlainEnv_sound plainSolveBytesSpec (fun _ _ _ _ => plainSolveBytesCoreSpec_of_spec)

/-- Every row in `plainEnv` ignores exit continuations (`fnSpec_noExit_of_legalSigAll`). -/
theorem plainEnv_noExit :
    ∀ f as bs xs m Q X X',
      plainEnv f as bs xs m Q X → plainEnv f as bs xs m Q X' :=
  mkPlainEnv_noExit plainSolveBytesSpec

/-- Headline: full 59-function `ModuleOk` for `plainModule` under `plainEnv`. -/
theorem plainEnv_moduleOk : ModuleOk plainEnv plainModule :=
  mkPlainEnv_moduleOk plainSolveBytesSpec (fun _ _ _ _ => plainSolveBytesCoreSpec_of_spec)

/-- Headline source-level correctness of `kissat_solve_bytes` under `plainEnv`: returns
`r ∈ {0, 10, 20}`, keeps `[cnf_ptr, cnf_ptr + cnf_len)` read-only, restores
`region work_ptr work_len`, and certifies UNSAT (`20`) and SAT (`10`). -/
theorem plain_solve_bytes_correct
    {cnf_ptr work_ptr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost}
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (hm : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m) :
    Func.wp plainEnv kissat_solve_bytes_body
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
        (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m') X :=
  plainEnv_sound kissat_solve_bytes (by simp [plainFns, plain2_fns]) _ m _ X
    (mkPlainEnv_solve_bytes plainSolveBytesSpec (fun _ _ _ _ h => h) _ m _ X
      ⟨cnfBytes, wlen, R, rfl, rfl, hcfit, hwfit, hm,
        fun _ _ hdom hu hs hm' => ⟨hdom, hu, hs, hm'⟩⟩)

/-- Closed 59-function environment for concrete UNSAT non-vacuity (`20#64`). -/
@[expose] def plainUnsatEnv : Env := mkPlainEnv plainUnsatWitnessSpec

theorem plainUnsatEnv_sound :
    ∀ f ∈ plainFns, ∀ args m Q X,
      plainUnsatEnv f.name f.as f.rs args m Q X → Func.wp plainUnsatEnv f.body args m Q X :=
  mkPlainEnv_sound plainUnsatWitnessSpec (fun _ _ _ _ => plainCoreSpec_of_unsat)

theorem plainUnsatEnv_noExit :
    ∀ f as bs xs m Q X X',
      plainUnsatEnv f as bs xs m Q X → plainUnsatEnv f as bs xs m Q X' :=
  mkPlainEnv_noExit plainUnsatWitnessSpec

theorem plainUnsatEnv_moduleOk : ModuleOk plainUnsatEnv plainModule :=
  mkPlainEnv_moduleOk plainUnsatWitnessSpec (fun _ _ _ _ => plainCoreSpec_of_unsat)

/-- Headline source-level UNSAT non-vacuity: `kissat_solve_bytes` returns `20#64` and proves
`plainNvUnsatCnf.Unsat` on `plainNvUnsatBytes` with `work_len = 2048` and `fuel = 16`. -/
theorem plain_unsat_nonvacuous :
    let m0 : Mem 64 := (plainPayload plainNvUnsatBytes).At plainNvCnfPtr
    Func.wp plainUnsatEnv kissat_solve_bytes_body
      (plainNvCnfPtr, BitVec.ofNat 64 plainNvUnsatBytes.length,
        plainNvWorkPtr plainNvUnsatBytes, 2048#64, 16#64, ()) m0
      (fun rs _ => rs = (20#64, ()) ∧ plainNvUnsatCnf.Unsat) (fun _ _ _ _ => False) := by
  apply plainUnsatEnv_sound kissat_solve_bytes (by simp [plainFns, plain2_fns])
  exact mkPlainEnv_solve_bytes plainUnsatWitnessSpec (fun _ _ _ _ h => h) _ _ _ _
    ⟨emp, rfl, rfl, rfl, by decide, by decide,
      by rw [sep_emp]; exact plainPayload_sep plainNvUnsatBytes (by decide),
      fun _ hu _ => ⟨rfl, hu⟩⟩

/-- Closed 59-function environment for concrete SAT non-vacuity (`10#64`). -/
@[expose] def plainSatEnv : Env := mkPlainEnv plainSatWitnessSpec

theorem plainSatEnv_sound :
    ∀ f ∈ plainFns, ∀ args m Q X,
      plainSatEnv f.name f.as f.rs args m Q X → Func.wp plainSatEnv f.body args m Q X :=
  mkPlainEnv_sound plainSatWitnessSpec (fun _ _ _ _ => plainCoreSpec_of_sat)

theorem plainSatEnv_noExit :
    ∀ f as bs xs m Q X X',
      plainSatEnv f as bs xs m Q X → plainSatEnv f as bs xs m Q X' :=
  mkPlainEnv_noExit plainSatWitnessSpec

theorem plainSatEnv_moduleOk : ModuleOk plainSatEnv plainModule :=
  mkPlainEnv_moduleOk plainSatWitnessSpec (fun _ _ _ _ => plainCoreSpec_of_sat)

/-- Headline source-level SAT non-vacuity: `kissat_solve_bytes` returns `10#64` and proves
`¬ plainNvSatCnf.Unsat ∧ ∃ α, plainNvSatCnf.Sat α` on `plainNvSatBytes`
(`work_len = 2048`, `fuel = 16`). -/
theorem plain_sat_nonvacuous :
    let m0 : Mem 64 := (plainPayload plainNvSatBytes).At plainNvCnfPtr
    Func.wp plainSatEnv kissat_solve_bytes_body
      (plainNvCnfPtr, BitVec.ofNat 64 plainNvSatBytes.length,
        plainNvWorkPtr plainNvSatBytes, 2048#64, 16#64, ()) m0
      (fun rs _ => rs = (10#64, ()) ∧ ¬ plainNvSatCnf.Unsat ∧ ∃ α, plainNvSatCnf.Sat α)
      (fun _ _ _ _ => False) := by
  apply plainSatEnv_sound kissat_solve_bytes (by simp [plainFns, plain2_fns])
  exact mkPlainEnv_solve_bytes plainSatWitnessSpec (fun _ _ _ _ h => h) _ _ _ _
    ⟨emp, rfl, rfl, rfl, by decide, by decide,
      by rw [sep_emp]; exact plainPayload_sep plainNvSatBytes (by decide),
      fun _ hnu hsat _ => ⟨rfl, hnu, hsat⟩⟩

end
end LeanQbe.T.Examples.Kissat.Plain
