/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.DetEnv
import LeanQbe.T.Examples.Vibesat.DetReloc.DetWasmStages
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.ModelSound
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Vibesat Post-Init WP & Closed `vibesatDetModuleOk` (`Vibesat.DetReloc.DetWasmWP`)

Proves:
- `vibesat_solve_bytes_wasm_det_wp`: placement-aware WP for `vibesat_solve_bytes_wasm`
  establishing `detVibesatSolveBytesWasmSpec ρ₁` (`(vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen`)
- `vibesatDetModuleOk`: closed `ModuleOk (vibesatDetEnv topoMod ρ₁) (vibesatLinkedMod topoMod)`
  covering the Wasm guest + all `472` Vibesat host functions.

Zero `Kissat.Proof.*` imports, zero `Amd64`/`Arm64` imports (`module`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std Std.Internal.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Proofs.Dimacs
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Src.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Link.Common

/-! ## 1. Post-Init WP Proofs (`vibesat_solve_bytes_wasm`) -/

private theorem det_coreWitness_congr_arrs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals}
    (hva : vs'.values = vs.values) (hlv : vs'.level = vs.level)
    (hrs : vs'.reason = vs.reason) (htr : vs'.trail = vs.trail)
    (htp : vs'.trail_pos = vs.trail_pos) (hft : vs'.frame_trail = vs.frame_trail)
    (hwv : vs'.watch_vec = vs.watch_vec) (har : vs'.arena = vs.arena)
    (hws : vs'.watch_stk = vs.watch_stk) (hw : Spec.Dense.CoreWitnessInv F0 F_cur h vs) :
    Spec.Dense.CoreWitnessInv F0 F_cur h vs' :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    arena := by change Spec.Dense.ArenaClausesInv _ _ _ _; rw [har]; exact hw.arena
    watches := by
      change Spec.Dense.ModeWatchesInv _ _ _ _ _ _ _ _
      rw [har, hwv, hws]; exact hw.watches
    cur_level_le := hw.cur_level_le, trail_lits_lt := htr ▸ hw.trail_lits_lt
    trail_vars_nodup := htr ▸ hw.trail_vars_nodup, vals_domain := hva ▸ hw.vals_domain
    vals_neg_iff := hva ▸ hw.vals_neg_iff
    trail_vals_true := hva ▸ htr ▸ hw.trail_vals_true
    vals_pos_on_trail := hva ▸ hlv ▸ htr ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva ▸ hlv ▸ hw.vals_lvl_le
    dec_earliest := htr ▸ hlv ▸ hrs ▸ hw.dec_earliest
    levels_inhabited := htr ▸ hlv ▸ hw.levels_inhabited
    vals_level0_sound := hva ▸ hlv ▸ hw.vals_level0_sound
    trail_pos_inv := htr ▸ htp ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva ▸ hlv ▸ hrs ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft ▸ hw.frame_trail_lt, frame_trail_mono := hft ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft ▸ htr ▸ hlv ▸ hw.frame_trail_before_lt
    reason_inv := hva ▸ hrs ▸ htr ▸ hlv ▸ har ▸ hw.reason_inv
    reason_lit_mem := htr ▸ hrs ▸ har ▸ hw.reason_lit_mem
    srch_ok := har ▸ hw.srch_ok }

private theorem vibesatWasmAfterInit_det_wp {Γ : Env} {ρ₁ : Placement}
    (hParseBody : Γ.Has "kissat_parse_dimacs_body" (detParseDimacsBodySpec ρ₁))
    (hPrep : Γ.Has "vibesat_preprocess_m6" (detVibesatPreprocessSpec ρ₁))
    (hSearch : Γ.Has "vibesat_search_m6" (detSearchSpec ρ₁))
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detVibesatCheckModelSpec ρ₁))
    {cnf_ptr work_ptr fuel vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {j : Nat} {rest : List UInt8} {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hInCnf : InRIn ρ₁ cnf_ptr cnfBytes.length)
    (hAll0 : AllDataArrsInRData ρ₁ h0) (hSwp0 : SwpSchedInRData ρ₁ h0)
    (hwp_base : work_ptr = ρ₁.base 1) (hwlen_eq : wlen = 3456 + ρ₁.size 2)
    (hcarve : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hpad0 : alignPad work_ptr = 0)
    (hvm_ok : vmCtx ≠ 0#64 → memBase = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3)
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w64 : work_ptr.toNat + wlen < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hcap0 : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hne0 : work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes ≠
      0#64)
    (hm60 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext0)
    (hb0 : SearchHdrBounds h0) (hmd0 : h0.min_depth.toNat ≤ 1000)
    (hl0 : ArrLensOk h0 ArrayFieldTag.all vs0)
    (hsp0 : SearchSparseInv (Ref.shiftDownCnf CNF.empty) h0 vs0)
    (hph0 : Ref.parseHeader cnfBytes = some (h0.d.mv.toNat, h0.d.nc.toNat, rest))
    (hj : j ≤ cnfBytes.length) (hdrop : cnfBytes.drop j = rest)
    (hcv0 : h0.cur_vars = h0.d.mv) (hdcur0 : h0.d.cur = cnf_ptr + BitVec.ofNat 64 j)
    (halen0 : h0.arena_len = 0#64) (hte0 : h0.trail_end = 0#64)
    (hpr0 : h0.propagated = 0#64) (hlvl0 : h0.cur_level = 0#64)
    (hoom0 : h0.oom = 0#64) (hinc0 : h0.inconsistent = 0#64) (hprob0 : h0.probing = 0#64)
    (hvals0 : vs0.values = List.replicate (2 * h0.max_vars.toNat) 0#8)
    (hwvec0 : vs0.watch_vec = List.replicate (4 * h0.max_vars.toNat) 0#32)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm' : (bytes cnf_ptr cnfBytes ⋆
      Eq (h0.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext0 ⋆
      ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R) m')
    (hk : ∀ r' memLen' m'',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r' = 20#64) →
      (r' = 10#64 →
        (∃ cnf α, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        ∃ vp mv_w : BitVec 64,
          loadVal m'' i64 (work_ptr + 2368#64) = some vp ∧
          loadVal m'' i64 (work_ptr + 2304#64) = some mv_w ∧
          3456 ≤ (vp - work_ptr).toNat ∧
          (vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m'' →
      Q (r', ()) m'')
    {eAI : Expr Val Cont [i64]}
    (heAI : eAI = .let_ (Op.mk (.cmp .eq i64 .bool rfl)
        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
          BitVec.ofNat 64 fullM6ExtBytes), Arg.imm 0, ())) fun p19 =>
      .jnz (Arg.var p19.fst) (.ret (Arg.imm 0, ()))
        (.call (as := [i64, i64]) (bs := [i64]) "kissat_parse_dimacs_body"
          (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
            BitVec.ofNat 64 fullM6ExtBytes),
            Arg.var (cnf_ptr + BitVec.ofNat 64 cnfBytes.length), ()) fun p20 =>
          .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var p20.fst, Arg.imm 1, ())) fun p21 =>
            .jnz (Arg.var p21.fst) (.ret (Arg.var p20.fst, ()))
              (.load i64 (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                BitVec.ofNat 64 fullM6ExtBytes)) fun ld =>
                .call (as := [i64, i64]) (bs := [i64]) "vibesat_preprocess_m6"
                  (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                    BitVec.ofNat 64 fullM6ExtBytes), Arg.var vmCtx, ()) fun p22 =>
                  .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                    (Arg.var p22.fst, Arg.imm 20, ())) fun p23 =>
                    .jnz (Arg.var p23.fst) (.ret (Arg.imm 20, ()))
                      (.group (sig := [[i64]])
                        (fun _ => .cons (fun p24 =>
                          .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                            (Arg.var p24.fst, Arg.imm 10, ())) fun p25 =>
                            .jnz (Arg.var p25.fst)
                              (.call (as := [i64]) (bs := []) "kissat_extend"
                                (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                  BitVec.ofNat 64 fullM6ExtBytes), ()) fun _ =>
                                .store (t := i64) (Arg.var ld)
                                  (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                    BitVec.ofNat 64 fullM6ExtBytes))
                                  (.let_ (op2 (.add i64)
                                    (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                      BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 768)) fun p27 =>
                                    .load i64 (Arg.var p27.fst) fun ld1 =>
                                      .let_ (op2 (.sub i64) (Arg.var ld1) (Arg.var ld)) fun p28 =>
                                        .let_ (op2 (.add i64)
                                          (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                            BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 784))
                                          fun p29 =>
                                          .store (t := i64) (Arg.var p28.fst) (Arg.var p29.fst)
                                            (.let_ (op2 (.add i64)
                                              (Arg.var (work_ptr +
                                                BitVec.ofNat 64 (alignPad work_ptr) +
                                                BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 64))
                                              fun p33 =>
                                              .load i64 (Arg.var p33.fst) fun ld2 =>
                                                .call (as := [i64, i64, i64, i64, i64])
                                                  (bs := [i64]) "kissat_check_model"
                                                  (Arg.var cnf_ptr,
                                                    Arg.var (cnf_ptr +
                                                      BitVec.ofNat 64 cnfBytes.length),
                                                    Arg.var (work_ptr +
                                                      BitVec.ofNat 64 (alignPad work_ptr) +
                                                      BitVec.ofNat 64 fullM6ExtBytes),
                                                    Arg.var ld2, Arg.var ld, ()) fun p =>
                                                  .group (sig := [[i64]])
                                                    (fun _ => Blocks.cons (fun p =>
                                                      .ret (Arg.var p.fst, ())) .nil)
                                                    (fun Js =>
                                                      .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                        (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                                        .jnz (Arg.var p.fst)
                                                          (.jump Js.fst (Arg.imm 10, ()))
                                                          (.jump Js.fst (Arg.imm 0, ()))))))
                              (.ret (Arg.var p24.fst, ()))) .nil)
                        fun Js =>
                          .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                            (Arg.var p22.fst, Arg.imm 10, ())) fun p24 =>
                            .jnz (Arg.var p24.fst) (.jump Js.fst (Arg.imm 10, ()))
                              (.group (sig := [[i64]])
                                (fun _ => .cons (fun p => .jump Js.fst (Arg.var p.fst, ())) .nil)
                                fun Js1 =>
                                  .let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                    (Arg.var p22.fst, Arg.imm 0, ())) fun p25 =>
                                    .jnz (Arg.var p25.fst)
                                      (.let_ (op2 (.add i64)
                                        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                          BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 944)) fun p27 =>
                                        .store (t := i64) (Arg.imm 0) (Arg.var p27.fst)
                                          (.call (as := [i64]) (bs := [i64]) "vibesat_search_m6"
                                            (Arg.var (work_ptr +
                                              BitVec.ofNat 64 (alignPad work_ptr) +
                                              BitVec.ofNat 64 fullM6ExtBytes), ()) fun p =>
                                            .jump Js1.fst (Arg.var p.fst, ())))
                                      (.jump Js1.fst (Arg.imm 0, ()))))))) :
    wp Γ Q X eAI m' := by
  subst heAI
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hk_done : (∀ r' memLen' m'',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r' = 20#64) →
      (r' = 10#64 →
        (∃ cnf α, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        ∃ vp mv_w : BitVec 64,
          loadVal m'' i64 (work_ptr + 2368#64) = some vp ∧
          loadVal m'' i64 (work_ptr + 2304#64) = some mv_w ∧
          3456 ≤ (vp - work_ptr).toNat ∧
          (vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m'' →
      Q (r', ()) m'') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  c0_hstraight
  refine wp_jnz_false ?_ ?_
  · simp only [Arg.val]; exact decide_eq_false hne0
  have hm_pb := prepAll_carve
    (hp := hp)
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R)
    (h := h0) (vs := vs0) (m := m') (by framecalc using hm')
  obtain ⟨F_cur, hw_sp⟩ := hsp0
  have hsub : Spec.Parse.parseArrs ⊆ Spec.Search.preprocessArrs := by decide
  have hpnd : Spec.Parse.parseArrs.Nodup := by decide
  have hprepnd : preprocessArrs.Nodup := by decide
  let R_pb : Mem 64 → Prop :=
    ArrSet h0 (preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs0 ⋆
      ArrSet h0 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen memCap R
  have hm_pb0 : (Eq (h0.At hp) ⋆ ArrSet h0 preprocessArrs vs0 ⋆
      array64 (hp - 2304#64) ext0 ⋆ bytes cnf_ptr cnfBytes ⋆
      ArrSet h0 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R) m' := by
    dsimp only [SearchPrepMem] at hm_pb
    exact sep_cast hm_pb (by ac_rfl)
  rw [ArrSet.carve Spec.Parse.parseArrs hsub hprepnd hpnd] at hm_pb0
  have hm_pb_in : (bytes cnf_ptr cnfBytes ⋆ Spec.Parse.ParseM6Mem hp h0 ext0 vs0 ⋆ R_pb) m' := by
    dsimp only [Spec.Parse.ParseM6Mem, R_pb]
    exact sep_cast hm_pb0 (by ac_rfl)
  have hpb : Spec.Parse.ParseHdrBounds h0 :=
    { dense := hb0.dense, mv_lt := hb0.mv_lt, mv_le_max := by have := hb0.bva_sum; omega
      nc_lt := hb0.nc_lt, delayed_cap_lt := hb0.delayed_cap_lt
      extend_cap_lt := hb0.extend_cap_lt, extend_len_le := hw_sp.extend_len_le
      tmp_len_le := hb0.tmp_len_le }
  have hpsp : Spec.Parse.ParseSparseInv (shiftDownCnf CNF.empty) h0 vs0 := ⟨F_cur,
    { witness := hw_sp.witness, watch_ok := hw_sp.watch_ok, cur_level_zero := hlvl0
      marks_clear := hw_sp.marks_clear, arena_nodup := hw_sp.arena_nodup
      last_learned := hw_sp.last_learned, first_red_ok := hw_sp.first_red_ok
      extend_len_le := hw_sp.extend_len_le
      dense_zero := hw_sp.dense_zero }⟩
  have hpre : Spec.Parse.ParseBodyPre hp (cnf_ptr + BitVec.ofNat 64 cnfBytes.length) cnf_ptr
      cnfBytes j h0 ext0 vs0 :=
    { m6 := hm60, bounds := hpb, lens := arrLensOk_subset (by decide) hl0
      cend_eq := rfl, cnf_fit := hfit_cnf, i0_le := hj, header_ok := hdrop ▸ hph0
      cur_vars_eq := hcv0, d_cur_eq := hdcur0, cur_level_zero := hlvl0, trail_end_zero := hte0
      propagated_zero := hpr0, arena_len_zero := halen0, oom_zero := hoom0, probing_zero := hprob0
      inconsistent_zero := hinc0, values_zero := hvals0, wvec_zero := hwvec0, sparse := hpsp }
  c0_hcall hParseBody
  refine ⟨cnf_ptr, cnfBytes, j, h0, ext0, vs0, R_pb, hInCnf, hAll0, hpre, hm_pb_in, ?_⟩
  intro pb h1_raw ext1 vs1_raw m1 hpst hm1_raw
  let vs1 := ArrVals.ofFn fun a => if a ∈ Spec.Parse.parseArrs then vs1_raw a else vs0 a
  have heq_p_in : ∀ a ∈ Spec.Parse.parseArrs, vs1 a = vs1_raw a := fun _ ha =>
    arrVals_merge_eq_left ha
  have heq_p_out : ∀ a ∉ Spec.Parse.parseArrs, vs1 a = vs0 a := fun _ ha =>
    arrVals_merge_eq_right ha
  have hcomp1 : CompactCfgCompat h0 h1_raw := .of_cfgEq hpst.cfg
  have hm1_prep : (SearchPrepMem hp h1_raw ext1 vs1 ⋆
      ArrSet h0 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs0 ⋆
      (bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen memCap R)) m1 := by
    dsimp only [Spec.Parse.ParseM6Mem, R_pb] at hm1_raw
    dsimp only [SearchPrepMem]
    have hs_in : ArrSet h1_raw Spec.Parse.parseArrs vs1_raw =
        ArrSet h1_raw Spec.Parse.parseArrs vs1 :=
      ArrSet.congr_vals fun a ha => (heq_p_in a ha).symm
    have hs_out : ArrSet h0 (preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs0 =
        ArrSet h1_raw (preprocessArrs.filter (· ∉ Spec.Parse.parseArrs)) vs1 := by
      rw [ArrSet.congr_hdr hpst.cfg]
      refine ArrSet.congr_vals fun a ha => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (heq_p_out a ha.2).symm
    rw [hs_in, hs_out] at hm1_raw
    rw [ArrSet.carve Spec.Parse.parseArrs hsub hprepnd hpnd, hcomp1.swpSchedRegion_eq]
    framecalc using hm1_raw
  have hl1_prep : ArrLensOk h1_raw preprocessArrs vs1 := by
    intro a ha
    by_cases hp_m : a ∈ Spec.Parse.parseArrs
    · rw [heq_p_in a hp_m]; exact hpst.lens a hp_m
    · rw [heq_p_out a hp_m, expectedArrLen_congr_hdr hpst.cfg a]
      exact hl0 a (ArrayFieldTag.mem_all a)
  obtain ⟨heq_in1, hl1', hm1_all⟩ := prepAll_merge
    (hp := hp) (ext' := ext1) (m' := m1) hcomp1 hl0 hl1_prep hm1_prep
  rw [hcomp1.swpSchedRegion_eq] at hm1_all
  have hmv_cfg : h1_raw.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hpst.cfg
  have hb1 : SearchHdrBounds h1_raw :=
    { dense := hpst.bounds.dense, tmp_len_le := hpst.bounds.tmp_len_le
      min_clr_len_le := by rw [hpst.min_clr_len, hmv_cfg]; exact hb0.min_clr_len_le
      mv_lt := by
        rw [show h1_raw.d.mv = h0.d.mv from congrArg FullHdrCfg.mv hpst.cfg]
        exact hb0.mv_lt
      nc_lt := by
        rw [show h1_raw.d.nc = h0.d.nc from congrArg FullHdrCfg.nc hpst.cfg]
        exact hb0.nc_lt
      bva_sum := by
        rw [show h1_raw.d.mv = h0.d.mv from congrArg FullHdrCfg.mv hpst.cfg,
          show h1_raw.bva_cap = h0.bva_cap from congrArg FullHdrCfg.bva_cap hpst.cfg, hmv_cfg]
        exact hb0.bva_sum
      delayed_cap_lt := by
        rw [show h1_raw.delayed_cap = h0.delayed_cap from congrArg FullHdrCfg.delayed_cap hpst.cfg]
        exact hb0.delayed_cap_lt
      red_cap_lt := by
        rw [show h1_raw.red_cap = h0.red_cap from congrArg FullHdrCfg.red_cap hpst.cfg]
        exact hb0.red_cap_lt
      extend_cap_lt := hpst.bounds.extend_cap_lt
      scratch_cap_lt := by
        rw [show h1_raw.scratch_cap = h0.scratch_cap from congrArg FullHdrCfg.scratch_cap hpst.cfg]
        exact hb0.scratch_cap_lt }
  have hunit_force : vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen →
      pb = 20#64 := by
    rintro ⟨mv, nc, i0, _, _, _, _, hi0, hph_u, hu⟩
    have heq := Option.some.inj ((hdrop ▸ hph0).symm.trans hph_u)
    have hmv_eq : h0.d.mv.toNat = mv := congrArg Prod.fst heq
    have hnc_eq : h0.d.nc.toNat = nc := congrArg (fun x => x.2.1) heq
    have hrest_eq : cnfBytes.drop j = cnfBytes.drop i0 := congrArg (fun x => x.2.2) heq
    have htake : vs0.values.take (2 * h0.d.mv.toNat) =
        List.replicate (2 * h0.d.mv.toNat) 0#8 := by
      rw [hvals0, List.take_replicate]; congr 1; have hsum := hb0.bva_sum; omega
    apply hpst.unit_trace
    rw [htake, hmv_eq, hnc_eq, hrest_eq]
    exact hu
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpb' : pb = 0#64 ∨ pb = 10#64 ∨ pb = 20#64 := by
          rcases hpst.ret_cases with rfl | rfl | rfl
          · exact .inl rfl
          · exact absurd rfl (by assumption)
          · exact .inr (.inr rfl)
        have hm_opt := restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
          (m := m1) (R := wasmOptFrame vmCtx memBase memLen memCap R)
          hwlen hfit_w hmd0 hpst.m6 hcomp1 hb1 hl1'
          (fun mb hmb => hreg mb (by framecalc using hmb))
          (by framecalc using hm1_all)
        refine hk_done.1 pb memLen m1 (Nat.le_refl _) hpb' hpst.r20_unsat hunit_force
          (fun h10 => by
            exfalso
            rcases hpst.ret_cases with rfl | rfl | rfl
            · cases h10
            · exact absurd rfl (by assumption)
            · cases h10)
          (wasmMemInv_unpack hcap0 (by framecalc using hm_opt))
    · ftactic =>
        have heq1 : pb = 1#64 := by assumption
        have hno_unit : vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False :=
          fun huf => by
            have h20 := hunit_force huf; rw [heq1] at h20; exact absurd h20 (by decide)
        have hk_nu : (∀ r' memLen' m'',
            memLen.toNat ≤ memLen'.toNat →
            (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
            (r' = 20#64 → ∃ cnf, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
            (r' = 10#64 →
              (∃ cnf α, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
              ∃ vp mv_w : BitVec 64,
                loadVal m'' i64 (work_ptr + 2368#64) = some vp ∧
                loadVal m'' i64 (work_ptr + 2304#64) = some mv_w ∧
                3456 ≤ (vp - work_ptr).toNat ∧
                (vp - work_ptr).toNat + 2 * mv_w.toNat ≤ wlen) →
            WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
              (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m'' →
            Q (r', ()) m'') ∧ True :=
          ⟨fun r' memLen' m'' hml' hr' h20' h10' hm'' =>
            hk_done.1 r' memLen' m'' hml' hr' h20' (fun huf => False.elim (hno_unit huf))
              h10' hm'', trivial⟩
        obtain ⟨cnf, hparse, hsp1, hlvl1⟩ := hpst.r1_inv heq1
        have hsp1_patch : SearchSparseInv (shiftDownCnf cnf) h1_raw vs1 := by
          obtain ⟨Fc, hcw⟩ := hsp1
          have hmk : vs1.mark = vs1_raw.mark := heq_p_in .mark (by decide)
          have hlm : vs1.lit_mark = vs1_raw.lit_mark := heq_p_in .lit_mark (by decide)
          have har : vs1.arena = vs1_raw.arena := heq_p_in .arena (by decide)
          have hll : vs1.last_learned = vs1_raw.last_learned := heq_p_in .last_learned (by decide)
          have hwv : vs1.watch_vec = vs1_raw.watch_vec := heq_p_in .watch_vec (by decide)
          have hws : vs1.watch_stk = vs1_raw.watch_stk := heq_p_in .watch_stk (by decide)
          have hgu : vs1.glue_used = vs1_raw.glue_used := heq_p_in .glue_used (by decide)
          exact ⟨Fc,
            { witness := det_coreWitness_congr_arrs
                (heq_p_in .values (by decide)) (heq_p_in .level (by decide))
                (heq_p_in .reason (by decide)) (heq_p_in .trail (by decide))
                (heq_p_in .trail_pos (by decide)) (heq_p_in .frame_trail (by decide))
                hwv har hws hcw.witness
              watch_ok := LeanQbe.T.Examples.Kissat.Proofs.Dense.denseWatchLargeOk_congr
                hcw.watch_ok rfl rfl rfl rfl har hwv hws
              frame_dec_ok := searchFrameDecOk_of_zero hlvl1 _
              marks_clear := ⟨hmk ▸ hcw.marks_clear.1, hlm ▸ hcw.marks_clear.2⟩
              arena_nodup := har ▸ hcw.arena_nodup
              last_learned := har ▸ hll ▸ hcw.last_learned
              first_red_ok := har ▸ hcw.first_red_ok
              extend_len_le := hcw.extend_len_le
              dense_zero := hcw.dense_zero
              swp_sched_len_le := by
                rw [hgu, hpst.glue_used23_eq, hmv_cfg]
                exact hw_sp.swp_sched_len_le }⟩
        have hsp1' := searchSparseInv_congr_prep heq_in1 hsp1_patch
        have hmv_eq : h1_raw.d.mv = h0.d.mv := congrArg FullHdrCfg.mv hpst.cfg
        exact vibesatWasmPostParse_det_wp hPrep hSearch hExtend hCheck hAll0 hSwp0
          hwp_base hwlen_eq hcarve hpad0 hvm_ok hfit_cnf hfit_w64 hfit_w hwlen hmd0 hb0 hparse
          hmv_eq hcap0 hpst.m6 hcomp1 hb1 hl1' hsp1' hlvl1 hreg (by framecalc using hm1_all)
          hk_nu.1 rfl

private theorem vibesat_solve_bytes_wasm_det_wp (Γ : Env) (ρ₁ : Placement)
    (hInit : Γ.Has "kissat_init_workspace" (detInitWorkspaceSpec ρ₁))
    (hParseBody : Γ.Has "kissat_parse_dimacs_body" (detParseDimacsBodySpec ρ₁))
    (hPrep : Γ.Has "vibesat_preprocess_m6" (detVibesatPreprocessSpec ρ₁))
    (hSearch : Γ.Has "vibesat_search_m6" (detSearchSpec ρ₁))
    (hExtend : Γ.Has "kissat_extend" (detExtendSpec ρ₁))
    (hCheck : Γ.Has "kissat_check_model" (detVibesatCheckModelSpec ρ₁)) :
    ∀ xs m Q X, detVibesatSolveBytesWasmSpec ρ₁ xs m Q X →
      Func.wp Γ vibesat_solve_bytes_wasm_body xs m Q X := by
  rintro ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, vmCtx, ⟨⟩⟩ m Q X
    ⟨cnfBytes, wlen, memBase, memLen, memCap, R, hV, hInCnf, hwp_base, hwlen_eq, hcarve,
      hvm_cases, ⟨rfl, rfl, hfit_cnf, hfit_w⟩, hm_raw, hk⟩
  obtain ⟨hcap0, hm0⟩ := wasmMemInv_pack hm_raw
  dsimp only [solveBytesMem] at hm0
  have hpad0 : alignPad work_ptr = 0 := by
    have ha := hV.aligned 1 (by decide)
    change 2 ^ vibesatRelocCfg.alignLog2 1 ∣ (ρ₁.base 1).toNat at ha
    have ha6 : vibesatRelocCfg.alignLog2 1 = 6 := rfl
    rw [ha6, ← hwp_base] at ha
    change 64 ∣ work_ptr.toNat at ha
    unfold alignPad; omega
  have hvm_ok : vmCtx ≠ 0#64 → memBase = ρ₁.base 3 ∧ memCap.toNat ≤ ρ₁.size 3 := fun hne => by
    rcases hvm_cases with rfl | ⟨_, hmb, hmc⟩
    · exact absurd rfl hne
    · exact ⟨hmb, hmc⟩
  have hret0 : (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False) →
      Q (0#64, ()) m := fun hno =>
    hk 0#64 memLen m (Nat.le_refl _)
      ⟨.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => False.elim (hno h)⟩
      (fun h => absurd h (by decide))
      (wasmMemInv_unpack hcap0 (by dsimp only [solveBytesMem]; framecalc using hm0))
  have hwlen : wlen ≤ 2 ^ 64 := by omega
  have hw_lt : wlen < 2 ^ 64 := by omega
  have hc_lt : cnfBytes.length < 2 ^ 64 := by omega
  unfold Func.wp vibesat_solve_bytes_wasm_body
  c0_hstraight
  refine wp_jnz_iff (fuel = 0#64) (by simp [Arg.val, beq_iff_eq]) ?_ ?_
  · intro hfl0; c0_hstraight
    exact hret0 (fun ⟨_, _, _, _, _, hf, _⟩ => by rw [hfl0] at hf; simp at hf)
  intro _; c0_hstraight
  refine wp_jnz_iff (cnf_ptr = 0#64) (by simp [Arg.val, beq_iff_eq]) ?_ ?_
  · intro hc0; c0_hstraight
    exact hret0 (fun ⟨_, _, _, hc, _⟩ => hc hc0)
  intro _; c0_hstraight
  refine wp_jnz_iff (work_ptr = 0#64) (by simp [Arg.val, beq_iff_eq]) ?_ ?_
  · intro hw0; c0_hstraight
    exact hret0 (fun ⟨_, _, _, _, hw, _⟩ => hw hw0)
  intro _; c0_hstraight
  refine wp_jnz_false ?_ ?_
  · exact bv64_ugt_sub_allOnes_false cnf_ptr (BitVec.ofNat 64 cnfBytes.length)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]; exact hfit_cnf)
  c0_hstraight
  refine wp_jnz_false ?_ ?_
  · exact bv64_ugt_sub_allOnes_false work_ptr (BitVec.ofNat 64 wlen)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; exact hfit_w)
  c0_hstraight
  refine wp_jnz_iff (wlen < alignPad work_ptr + 3456) ?_ ?_ ?_
  · dsimp only [Arg.val]
    rw [align_pad_bv_eq work_ptr]
    change decide (BitVec.ofNat 64 wlen < BitVec.ofNat 64 (alignPad work_ptr) + 3456#64) = true ↔ _
    rw [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt,
      Nat.mod_eq_of_lt (by omega : alignPad work_ptr < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 3456 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  · intro hlt; c0_hstraight
    exact hret0 (fun ⟨mv, _, _, _, _, _, ⟨hneed, _⟩, _⟩ => by
      have hfx := fullFixedBytes_ge_1472 mv; have : fullM6ExtBytes = 2304 := rfl; omega)
  intro hge
  have hfit_w' : alignPad work_ptr ≤ wlen := by omega
  c0_hstraight
  rw [align_pad_bv_eq work_ptr]
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)
  have hwb_eq : work_base = ρ₁.base 1 := by
    dsimp only [work_base]; rw [hpad0, hwp_base]; simp
  have hav_eq : avail.toNat = wlen - alignPad work_ptr := by
    have hle : BitVec.ofNat 64 (alignPad work_ptr) ≤ BitVec.ofNat 64 wlen := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    change (BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)).toNat = _
    rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwb_fit : work_base.toNat + avail.toNat < 2 ^ 64 := by
    have hwb : work_base.toNat = work_ptr.toNat + alignPad work_ptr := by
      change (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  have hm_split : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆
      (region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen memCap R)) m := by
    have hsp := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (by omega)
    have heq : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := by omega
    rw [heq] at hsp; rw [hsp, ← hav_eq] at hm0; dsimp only [work_base]; framecalc using hm0
  c0_hcall hInit
  refine ⟨cnfBytes, region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R,
    by change ρ₁.base 2 = work_base + 3456#64; rw [hwb_eq, hcarve],
    by rw [hav_eq, hpad0, hwlen_eq]; omega,
    rfl, hfit_cnf, hwb_fit, hm_split, ?_, ?_⟩
  · intro m' hm' hfail
    c0_hstraight
    refine wp_jnz_true rfl ?_
    c0_hstraight
    have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
        wasmOptFrame vmCtx memBase memLen memCap R) m' := by
      have hr1 : ((region work_ptr (alignPad work_ptr) ⋆ region work_base avail.toNat) ⋆
          (bytes cnf_ptr cnfBytes ⋆ wasmOptFrame vmCtx memBase memLen memCap R)) m' := by
        framecalc using hm'
      rw [hav_eq] at hr1; dsimp only [work_base] at hr1
      rw [region_merge_eq (by omega) hwlen] at hr1; framecalc using hr1
    refine hk 0#64 memLen m' (Nat.le_refl _)
      ⟨.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        by
          rintro ⟨mv, nc, i0, _, _, _, ⟨hfit, hnc⟩, _, hhdr, _⟩
          exfalso
          have hpad_raw : (8 - work_ptr.toNat % 8) % 8 = 0 := hpad0
          rw [hpad_raw] at hfit
          rw [hav_eq, hpad0] at hfail
          rcases hfail with hsmall | hshort
          · have := fullFixedBytes_ge_1472 mv
            have : fullM6ExtBytes = 2304 := rfl
            omega
          · have hs : fullInitAvailInsufficient (wlen - 0 - 2304) mv nc :=
              hshort mv nc (cnfBytes.drop i0) hhdr
            have : fullM6ExtBytes = 2304 := rfl
            exact Proofs.Search.not_fullInitAvailInsufficient_of_le (by omega) hnc hs⟩
      (fun h => absurd h (by decide))
      (wasmMemInv_unpack hcap0 (by dsimp only [solveBytesMem]; framecalc using hm_reg))
  · intro h0 ext0 a j rest m' hav3456 hext0 hsOk hm'
    have hcarve_hdr : ρ₁.base 2 = (work_base + 2304#64) + 1152#64 := by
      rw [hwb_eq, hcarve]; bv_omega
    have hav_hdr : avail.toNat - 2304 ≤ 1152 + ρ₁.size 2 := by
      rw [hav_eq, hpad0, hwlen_eq]; omega
    rw [hav_eq] at hav3456 hsOk hm' hav_hdr
    have hAll0 : AllDataArrsInRData ρ₁ h0 :=
      AllDataArrsInRData_of_initStateHdrOk hcarve_hdr hav_hdr hsOk
    have hSwp0 : SwpSchedInRData ρ₁ h0 :=
      SwpSchedInRData_of_initStateHdrOk hcarve_hdr hav_hdr hsOk
    let hp := work_base + BitVec.ofNat 64 fullM6ExtBytes
    let vs0 := vibesatInitVsOfDynArrs h0 a
    let mx0 := h0.max_vars.toNat
    let used0 := Spec.Internal.fullFixedBytes mx0 + 4 * h0.arena_cap.toNat + 4 * h0.wcap.toNat +
      12 * h0.delayed_cap.toNat + 4 * h0.red_cap.toNat + 4 * h0.extend_cap.toNat +
      4 * h0.scratch_cap.toNat
    let Pad : Mem 64 → Prop :=
      Spec.Internal.initPadBytes h0 ⋆ Spec.Internal.initPadU32A h0 ⋆
        Spec.Internal.initPadU32B h0 ⋆ Spec.Internal.initPadU32C h0 ⋆
        region (h0.scratch_buf + BitVec.ofNat 64 (4 * h0.scratch_cap.toNat))
          (((wlen - alignPad work_ptr) - 2304) - used0)
    have hhp_ne : hp ≠ 0#64 := by
      have hp_to : hp.toNat = work_ptr.toNat + 2304 := by
        dsimp only [hp]; rw [hwb_eq, ← hwp_base]
        change (work_ptr + 2304#64).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      intro hz; rw [hz] at hp_to; simp at hp_to
    have hm60 : M6Geom hp ext0 :=
      { cfg := by
          dsimp only [hp]; change 2304 ≤ (work_base + 2304#64).toNat
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, hwb_eq, ← hwp_base]; omega
        len := hext0 }
    have hh := hsOk.header_eq
    have hpt := hsOk.ptrs_eq
    have hcv_eq : h0.cur_vars = h0.d.mv := by rw [← hh]; cases h0; rfl
    have hal_eq : h0.arena_len = 0#64 := by rw [← hh]; rfl
    have hwl_eq : h0.wlen = 1#64 := by rw [← hh]; rfl
    have hte_eq : h0.trail_end = 0#64 := by rw [← hh]; rfl
    have hpr_eq : h0.propagated = 0#64 := by rw [← hh]; rfl
    have hcl : h0.cur_level = 0#64 := by rw [← hh]; rfl
    have hoom : h0.oom = 0#64 := by rw [← hh]; rfl
    have hinc : h0.inconsistent = 0#64 := by rw [← hh]; rfl
    have hprob : h0.probing = 0#64 := by rw [← hh]; rfl
    have htmp_eq : h0.tmp_len = 0#64 := by rw [← hh]; rfl
    have hmclr_eq : h0.min_clr_len = 0#64 := by rw [← hh]; rfl
    have hmd_eq : h0.min_depth.toNat = Spec.Internal.fullMinDepthOf h0.max_vars.toNat := by
      have := Proofs.Internal.fullMinDepthOf_le h0.max_vars.toNat
      have hmx := hsOk.max_vars_lt; unfold Ref.dimacsBound at hmx
      rw [← hpt]; dsimp only [Spec.Internal.initPtrsUpd]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmd_le : h0.min_depth.toNat ≤ 1000 := by
      rw [hmd_eq]; exact Proofs.Internal.fullMinDepthOf_le _
    have hsb0 : SearchHdrBounds h0 :=
      { dense :=
          { max_vars_lt := hsOk.max_vars_lt, arena_cap_lt := hsOk.arena_cap_lt
            wcap_lt := hsOk.wcap_lt, cur_vars_le := by rw [hcv_eq, hsOk.max_vars_eq]; omega
            arena_len_le := by rw [hal_eq]; simp
            wlen_le := by rw [hwl_eq]; exact hsOk.wcap_pos
            trail_end_le := by rw [hte_eq]; simp
            propagated_le := by rw [hpr_eq]; simp }
        tmp_len_le := by rw [htmp_eq]; simp
        min_clr_len_le := by rw [hmclr_eq]; simp
        mv_lt := hsOk.mv_lt, nc_lt := hsOk.nc_lt
        bva_sum := by
          have hbva : h0.bva_cap = h0.max_vars - h0.d.mv := by rw [← hh]; rfl
          have hle : h0.d.mv.toNat ≤ h0.max_vars.toNat := by rw [hsOk.max_vars_eq]; omega
          rw [hbva, BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; omega
        delayed_cap_lt := hsOk.delayed_cap_lt, red_cap_lt := hsOk.red_cap_lt
        extend_cap_lt := hsOk.extend_cap_lt, scratch_cap_lt := hsOk.scratch_cap_lt }
    have hlen0 : ArrLensOk h0 ArrayFieldTag.all vs0 := fun t _ => by
      rcases a.ok with ⟨htrl, htpos, htmp, hmclr, hshrk, hws, hws1, hws2, har, hwc, hdel,
        hred, hext, hsbuf⟩
      change (Spec.ArrVals.get vs0 t).length = Spec.Dense.expectedArrLen h0 t
      cases t <;>
        (dsimp only [Spec.ArrVals.get, ArrayFieldTag.elemTy, Val, Spec.Dense.expectedArrLen,
          vs0, vibesatInitVsOfDynArrs]
         try rw [hmd_eq]
         try rw [List.length_replicate]
         try rw [List.length_map, List.length_range]
         all_goals first
           | rfl | exact htrl | exact htpos | exact htmp | exact hmclr | exact hshrk
           | exact hws | exact hws1 | exact hws2 | exact har | exact hwc | exact hdel
           | exact hred | exact hext | exact hsbuf)
    have hswp_eq : swpSchedRegion h0 =
        region (h0.last_learned + 64#64) (Spec.Internal.u32FullBytes mx0) := by
      unfold swpSchedRegion swpSchedBytes Spec.Internal.u32FullBytes
      have h1 : h0.arena = (Spec.Internal.initPtrsUpd h0 hp mx0).arena :=
        congrArg FullHdr.arena hpt.symm
      have h2 : h0.last_learned = (Spec.Internal.initPtrsUpd h0 hp mx0).last_learned :=
        congrArg FullHdr.last_learned hpt.symm
      have har_eq : h0.arena =
          h0.last_learned + 64#64 +
            BitVec.ofNat 64 (((4 * (h0.max_vars.toNat + 1) + 7) / 8) * 8) := by
        rw [h1, h2]; rfl
      rw [har_eq, BitVec.add_sub_cancel]
    have hreg : ∀ m_body,
        (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
          ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
        region work_base (wlen - alignPad work_ptr) m_body := by
      intro m_body hbdy
      have hg : Proofs.Internal.InitGeom h0 hp ((wlen - alignPad work_ptr) - 2304) :=
        { mx_lt := hsOk.max_vars_lt, ac_lt := hsOk.arena_cap_lt, wc_lt := hsOk.wcap_lt
          dc_lt := hsOk.delayed_cap_lt, rc_lt := hsOk.red_cap_lt, ec_lt := hsOk.extend_cap_lt
          sc_lt := hsOk.scratch_cap_lt, avail_ge := hsOk.avail_ge, hp_fit := hsOk.hp_fit
          hsize := hsOk.hsize, ptrs_eq := hsOk.ptrs_eq, watch_stk_eq := hsOk.watch_stk_eq
          delayed_eq := hsOk.delayed_eq, red_refs_eq := hsOk.red_refs_eq
          extend_stk_eq := hsOk.extend_stk_eq, scratch_buf_eq := hsOk.scratch_buf_eq }
      have hbdy0 : (region hp 1152 ⋆ region (hp - 2304#64) 2304 ⋆
          ArrRegionSet h0 ArrayFieldTag.all ⋆
            Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304)) m_body := by
        dsimp only [Spec.Internal.initPad, Pad] at hbdy ⊢
        rw [hswp_eq] at hbdy
        framecalc using hbdy
      have hbdy1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
          (ArrRegionSet h0 ArrayFieldTag.all ⋆
            Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304))) m_body := by
        have hwb : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
        rw [← hwb]; framecalc using hbdy0
      have hm1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
          region (hp + 1152#64) (((wlen - alignPad work_ptr) - 2304) - 1152)) m_body :=
        sep_mono_r (fun _ hx => Proofs.Internal.initArrsRegionsMem_to_region hg
          (vibesat_init_regs_to_init_regs hmd_eq hx)) hbdy1
      have hsum1 : (wlen - alignPad work_ptr) - 2304 =
          1152 + (((wlen - alignPad work_ptr) - 2304) - 1152) := by omega
      have hsp_hp : region hp ((wlen - alignPad work_ptr) - 2304) =
          (region hp 1152 ⋆ region (hp + 1152#64)
            (((wlen - alignPad work_ptr) - 2304) - 1152)) := by
        have hsp := region_split (a := hp) (n1 := 1152)
          (n2 := ((wlen - alignPad work_ptr) - 2304) - 1152) (by omega)
        rwa [← hsum1] at hsp
      have hsum2 : (wlen - alignPad work_ptr) = 2304 + ((wlen - alignPad work_ptr) - 2304) := by
        omega
      have hsp_wb : region work_base (wlen - alignPad work_ptr) =
          (region work_base 2304 ⋆ region hp ((wlen - alignPad work_ptr) - 2304)) := by
        have hsp := region_split (a := work_base) (n1 := 2304)
          (n2 := (wlen - alignPad work_ptr) - 2304) (by omega)
        rwa [← hsum2] at hsp
      rw [hsp_wb, hsp_hp]; framecalc using hm1
    have hm_out : (bytes cnf_ptr cnfBytes ⋆ Eq (h0.At hp) ⋆ array64 (hp - 2304#64) ext0 ⋆
        ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
        region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen memCap R) m' := by
      have hwb_sub : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
      rw [hwb_sub]
      have hm1' : (Spec.Internal.initStateArrsMem h0 ((wlen - alignPad work_ptr) - 2304) a ⋆
          (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
            (region work_ptr (alignPad work_ptr) ⋆
              wasmOptFrame vmCtx memBase memLen memCap R))) m' := by
        dsimp only [work_base, hp] at *; framecalc using hm'
      have hm2' : ((ArrSet h0 ArrayFieldTag.all vs0 ⋆
            Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304)) ⋆
          (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
            (region work_ptr (alignPad work_ptr) ⋆
              wasmOptFrame vmCtx memBase memLen memCap R))) m' :=
        sep_mono (fun _ hx => vibesat_init_arrs_to_arrSet a hx) hm1'
      dsimp only [Spec.Internal.initPad] at hm2'
      dsimp only [Pad]; rw [hswp_eq]
      framecalc using hm2'
    dsimp only [hp, work_base] at hhp_ne hm60 hm_out hreg ⊢
    exact vibesatWasmAfterInit_det_wp hParseBody hPrep hSearch hExtend hCheck hInCnf hAll0 hSwp0
      hwp_base hwlen_eq hcarve hpad0 hvm_ok hfit_cnf hfit_w hfit_w' hwlen hcap0 hhp_ne hm60 hsb0
      hmd_le hlen0 (vibesat_init_sparse_inv_empty hsOk a) hsOk.parse_ok hsOk.j_le hsOk.drop_eq
      hcv_eq hsOk.d_cur_eq hal_eq hte_eq hpr_eq hcl hoom hinc hprob rfl rfl hreg
      (by framecalc using hm_out)
      (fun r' memLen' m'' hml' hr' h20' huf' h10' hm'' =>
        hk r' memLen' m'' hml' ⟨hr', h20', fun h10 => (h10' h10).1, huf'⟩
          (fun h10 => (h10' h10).2) (by dsimp only [solveBytesMem]; exact hm''))
      rfl

/-! ## 2. Closed `ModuleOk (vibesatDetEnv topoMod ρ₁) (vibesatLinkedMod topoMod)` -/

private theorem mem_of_env_ofTable' :
    ∀ {tbl : List SpecEntry}, (tbl.map SpecEntry.name).Nodup →
      ∀ {e : SpecEntry}, e ∈ tbl →
      ∀ {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost},
      Env.ofTable tbl e.name e.as e.rs xs m Q X → e.eff xs m Q X
  | [], _, _, h, _, _, _, _, _ => nomatch h
  | e' :: es, hnd, e, he, xs, m, Q, X, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · exact (Env.ofTable_cons_self _ _ _ _ _ _).mp h
    · have hne : e'.name ≠ e.name := fun h' => hnd.1 (h' ▸ List.mem_map_of_mem hmem)
      exact mem_of_env_ofTable' hnd.2 hmem ((Env.ofTable_cons_ne hne _ _ _ _).mp h)

private theorem env_ofTable_transfer' {tbl₁ tbl₂ : List SpecEntry}
    (hnd₁ : (tbl₁.map SpecEntry.name).Nodup) (hnd₂ : (tbl₂.map SpecEntry.name).Nodup)
    {e : SpecEntry} (h1 : e ∈ tbl₁) (h2 : e ∈ tbl₂)
    {f : Sym} {as bs : List Ty} (hf : e.name = f) (ha : e.as = as) (hb : e.rs = bs)
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl₁ f as bs xs m Q X) : Env.ofTable tbl₂ f as bs xs m Q X := by
  subst hf; subst ha; subst hb
  exact Env.ofTable_of_mem h2 hnd₂ (mem_of_env_ofTable' hnd₁ h1 h)

private theorem sig_of_mem_sigs_eq' :
    ∀ {fs : List Fn} {es : List SpecEntry},
      es.map SpecEntry.sig = fs.map Fn.sig →
      ∀ {f as bs}, (f, as, bs) ∈ fs.map Fn.sig →
      ∃ e ∈ es, e.name = f ∧ e.as = as ∧ e.rs = bs
  | [], [], _, _, _, _, h => nomatch h
  | _ :: _, e :: es, hsig, f, as, bs, hmem => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig] at hsig
    rw [List.map_cons] at hmem
    rcases List.mem_cons.mp hmem with h1 | h2
    · have hp : (f, as, bs) = (e.name, e.as, e.rs) := h1.trans hsig.1.symm
      cases hp
      exact ⟨e, .head _, rfl, rfl, rfl⟩
    · obtain ⟨e', he', hn, ha, hr⟩ := sig_of_mem_sigs_eq' hsig.2 h2
      exact ⟨e', .tail _ he', hn, ha, hr⟩
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h

private theorem mem_vibesatHostTable_of_leaf {e : SpecEntry}
    (h : e ∈ Kissat.Proofs.Full.fullLeafSpecs) : e ∈ vibesatHostTable := by
  simp only [vibesatHostTable, vibesatHostSpecs, List.mem_append, h, true_or]

private theorem env_full_agree_vibesat_leaf_ex :
    ∀ {f as bs}, (f, as, bs) ∈ kissat40Fns.map Fn.sig →
      ∀ xs m P E, fullEnv f as bs xs m P E ↔ vibesatHostEnv f as bs xs m P E := by
  intro f as bs hmem xs m P E
  have heq : Kissat.Proofs.Full.fullLeafFns = kissat40Fns := by
    simp only [Kissat.Proofs.Full.fullLeafFns, Kissat.Proofs.FullLeaf.prePropLeafFns,
      Kissat.Proofs.FullLeaf.postPropLeafFns, kissat40Fns, List.append_assoc]
  have hmem_leaf : (f, as, bs) ∈ Kissat.Proofs.Full.fullLeafFns.map Fn.sig := by
    rwa [heq]
  have hsig_leaf : Kissat.Proofs.Full.fullLeafSpecs.map SpecEntry.sig =
      Kissat.Proofs.Full.fullLeafFns.map Fn.sig :=
    Kissat.Proofs.Full.fullLeafSpecs_sigs
  obtain ⟨e, he_leaf, hnm, has, hrs⟩ := sig_of_mem_sigs_eq' hsig_leaf hmem_leaf
  have he_full : e ∈ Kissat.Proofs.Full.fullSpecs := by
    rw [Kissat.Proofs.Full.fullSpecs]; exact List.mem_append_left _ he_leaf
  have he_host : e ∈ vibesatHostTable :=
    mem_vibesatHostTable_of_leaf he_leaf
  exact
    ⟨fun hf => env_ofTable_transfer' Kissat.Proofs.Full.fullSpecs_nodup vibesatHostTable_nodup
        he_full he_host hnm has hrs hf,
     fun hv => env_ofTable_transfer' vibesatHostTable_nodup Kissat.Proofs.Full.fullSpecs_nodup
        he_host he_full hnm has hrs hv⟩

mutual
private theorem callsOk_filter_of_exprCallsNone' {bad : List Sym} {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed exits → exprCallsNone bad e = true →
    e.callsOk (allowed.filter fun se => !(bad.any (· == se.1))) exits
  | .let_ _ k, hc, hn => callsOk_filter_of_exprCallsNone' (k (Tup.units _)) hc hn
  | .roAddr _ k, hc, hn | .fnAddr _ k, hc, hn | .load _ _ k, hc, hn =>
      callsOk_filter_of_exprCallsNone' (k ()) hc hn
  | .store _ _ k, hc, hn => callsOk_filter_of_exprCallsNone' k hc hn
  | .call f (as := as) (bs := bs) _ k _, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨List.mem_filter.mpr ⟨hc.1, hn.1⟩,
        callsOk_filter_of_exprCallsNone' (k (Tup.units bs)) hc.2 hn.2⟩
  | .callTable tbl (as := as) (bs := bs) _ _ k, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true, List.all_eq_true] at hn
      exact ⟨fun f hf => List.mem_filter.mpr ⟨hc.1 f hf, hn.1 f hf⟩,
        callsOk_filter_of_exprCallsNone' (k (Tup.units bs)) hc.2 hn.2⟩
  | .callInd _ (bs := bs) _ k, hc, hn =>
      callsOk_filter_of_exprCallsNone' (k (Tup.units bs)) hc hn
  | .stackalloc _ _ (ts := ts) body k, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨callsOk_filter_of_exprCallsNone' (body () ()) hc.1 hn.1,
        callsOk_filter_of_exprCallsNone' (k (Tup.units ts)) hc.2 hn.2⟩
  | .jnz _ t e, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨callsOk_filter_of_exprCallsNone' t hc.1 hn.1,
        callsOk_filter_of_exprCallsNone' e hc.2 hn.2⟩
  | .jump _ _, hc, _ | .ret _, hc, _ | .exit _ _, hc, _ | .hlt, hc, _ => hc
  | .group (sig := sig) bodies k, hc, hn => by
      simp only [exprCallsNone, Bool.and_eq_true] at hn
      exact ⟨blocks_callsOk_filter_of_none' (bodies (Tup.units sig)) hc.1 hn.1,
        callsOk_filter_of_exprCallsNone' (k (Tup.units sig)) hc.2 hn.2⟩

private theorem blocks_callsOk_filter_of_none' {bad : List Sym} {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed exits → blocksCallsNone bad bs = true →
    bs.callsOk (allowed.filter fun se => !(bad.any (· == se.1))) exits
  | _, .nil, _, _ => trivial
  | _, .cons b bs, hc, hn => by
      simp only [blocksCallsNone, Bool.and_eq_true] at hn
      exact ⟨callsOk_filter_of_exprCallsNone' (b (Tup.units _)) hc.1 hn.1,
        blocks_callsOk_filter_of_none' bs hc.2 hn.2⟩
end

private abbrev fnCheckModel : Fn := Kissat.Src.Dimacs.fns[7]

private theorem fnCheckModel_name : fnCheckModel.name = "kissat_check_model" := by
  t_kernel_rfl

private theorem fnCheckModel_mem_k40 : fnCheckModel ∈ kissat40Fns := by
  change Kissat.Src.Dimacs.fns[7] ∈ kissat40Fns
  unfold kissat40Fns
  simp [List.getElem_mem]

private theorem kissat40Fns_sub_host {fn : Fn} (h : fn ∈ kissat40Fns) :
    fn ∈ vibesatHostFns := by
  rw [vibesatHostFns_split]; exact List.mem_append_left _ h

private theorem vibesatDetNames_sub_host_check :
    (vibesatDetNames.all fun s => (vibesatHostFns.map Fn.name).any (· == s)) = true := by
  t_kernel_rfl

private theorem vibesatDetNames_sub_host {s : Sym} (h : s ∈ vibesatDetNames) :
    s ∈ vibesatHostFns.map Fn.name := by
  have ha := List.all_eq_true.mp vibesatDetNames_sub_host_check s h
  simp only [List.any_eq_true, beq_iff_eq] at ha
  obtain ⟨y, hy, rfl⟩ := ha
  exact hy

private theorem k40_not_vibesatDet_other :
    (kissat40Fns.all fun fn =>
      !(vibesatDetNames.any (· == fn.name)) ||
        fn.name == "kissat_check_model" ||
        vibesatKissat7Names.any (· == fn.name)) = true := by
  t_kernel_rfl

private theorem k40_not_overridden12_other :
    (kissat40Fns.all fun fn =>
      !(overridden12Names.any (· == fn.name)) ||
        fn.name == "kissat_check_model" ||
        vibesatKissat7Names.any (· == fn.name)) = true := by
  t_kernel_rfl

private theorem tail_not_vibesatDet_other :
    (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all fun fn =>
      !(vibesatDetNames.any (· == fn.name)) ||
        fn.name == "vibesat_preprocess_m6" ||
        fn.name == "vibesat_search_m6" ||
        fn.name == "vibesat_solve_bytes_wasm" ||
        fn.name == "vibesat_solve_bytes") = true := by
  t_kernel_rfl

private theorem tail_sig_check :
    (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all fun fn =>
      (fn.name != "vibesat_solve_bytes" ||
        (fn.as == [i64, i64, i64, i64, i64] && fn.rs == [i64])) &&
      (fn.name != "vibesat_preprocess_m6" ||
        (fn.as == [i64, i64] && fn.rs == [i64])) &&
      (fn.name != "vibesat_search_m6" ||
        (fn.as == [i64] && fn.rs == [i64]))) = true := by
  t_kernel_rfl

private theorem kissat40_callsOk_none_check :
    (kissat40Fns.all fun fn =>
      exprCallsNone
        ["kissat_check_model", "kissat_preprocess", "kissat_search",
          "kissat_solve_bytes_seeded", "kissat_solve_bytes",
          "vibesat_preprocess_m6", "vibesat_search_m6",
          "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"]
        (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) = true := by
  t_kernel_rfl

private theorem tail_det_calls_none :
    (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all fun fn =>
      fn.name == "vibesat_solve_bytes_wasm" ||
      fn.name == "vibesat_solve_bytes" ||
      exprCallsNone vibesatDetNames
        (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) = true := by
  t_kernel_rfl

/-- Closed `ModuleOk (vibesatDetEnv topoMod ρ₁) (vibesatLinkedMod topoMod)`. -/
public theorem vibesatDetModuleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0)
    {topoMod : Module} (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hnd : ((topoMod.fns ++ vibesatHostFns).map Fn.name).Nodup) (ρ₁ : Placement) :
    ModuleOk (vibesatDetEnv topoMod ρ₁) (vibesatLinkedMod topoMod) := by
  have hFullOk := vibesatFullModuleOk hv haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry hnd
  have hKissatOk := kissatDetModuleOk ρ₁
  have hnd_full := vibesatLinkedMod_namesNodup hnd
  have hnd_app := List.nodup_append.mp (by rwa [List.map_append] at hnd)
  refine ⟨hnd_full, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf_fn, hcalls_fn, hwp_full⟩ := hFullOk.fnsOk pre fn post hsplit
  refine ⟨hwf_fn, hcalls_fn, fun xs m Q X hspec => ?_⟩
  change topoMod.fns ++ vibesatHostFns = pre ++ fn :: post at hsplit
  rcases list_eq_append_split hsplit with ⟨b', hg_eq, _⟩ | ⟨a', rfl, hh_eq⟩
  · have hfn_g : fn ∈ topoMod.fns := hg_eq ▸ by simp
    have hpre_no_det : ∀ s ∈ pre.map Fn.sig, s.1 ∉ vibesatDetNames := by
      intro s hs hdet
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
      have hg_g : g ∈ topoMod.fns := by rw [← hg_eq]; exact List.mem_append_left _ hg
      exact hnd_app.2.2 g.name (List.mem_map_of_mem hg_g) g.name
        (vibesatDetNames_sub_host hdet) rfl
    have hspec_full : vibesatFullEnv topoMod fn.name fn.as fn.rs xs m Q X := by
      have hnot : fn.name ∉ vibesatDetNames := fun hdet =>
        hnd_app.2.2 fn.name (List.mem_map_of_mem hfn_g) fn.name
          (vibesatDetNames_sub_host hdet) rfl
      exact (vibesatDetEnv_old hnot).mp hspec
    have hcalls' : (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
        (pre.map Fn.sig) [] := by
      dsimp only [Fn.callsOk] at hcalls_fn
      simp only [vibesatLinkedMod, List.map_nil, List.append_nil] at hcalls_fn
      exact hcalls_fn
    exact wp_env_agree_of_callsOk
      (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls' (fun g as bs hg xs' m' Q' X' hf => (vibesatDetEnv_old (hpre_no_det _ hg)).mpr hf) m
      (hwp_full xs m Q X hspec_full)
  · have hh_eq' := hh_eq
    rw [vibesatHostFns_split] at hh_eq'
    rcases list_eq_append_split hh_eq' with ⟨b', hk_eq, _⟩ | ⟨_, rfl, htail_eq⟩
    · have hfn_k40 : fn ∈ kissat40Fns := hk_eq ▸ by simp
      by_cases hcm : fn.name = "kissat_check_model"
      · have hfnd_v := (List.nodup_append.mp hnd_full).1
        obtain rfl := fn_eq_of_mem_nodup hfnd_v
          (by
            change fn ∈ (vibesatLinkedMod topoMod).fns
            exact List.mem_append_right _ (hh_eq ▸ by simp))
          (kissat40Fns_sub_vibesat fnCheckModel_mem_k40)
          (hcm.trans fnCheckModel_name.symm)
        have hspec_cm : detVibesatCheckModelSpec ρ₁ xs m Q X := by
          have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "kissat_check_model" fnCheckModel.as
              fnCheckModel.rs xs m Q X := by
            have hnot7 : "kissat_check_model" ∉ vibesatKissat7Names := by decide
            rw [vibesatDetEnv, fnCheckModel_name, Env.override_neg hnot7,
              Env.override_pos (by decide : "kissat_check_model" ∈ _)] at hspec
            exact hspec
          exact ofTable_extract (e := ⟨"kissat_check_model", [i64, i64, i64, i64, i64], [i64],
            detVibesatCheckModelSpec ρ₁, true⟩)
            (by simp [vibesatDetSpecs]) (vibesatDetSpecs_nodup ρ₁) rfl
            (by unfold detVibesatCheckModelSpec; xfree) h1
        have hHas : ∀ nm {as bs : List Ty} (S : Spec as bs),
            (nm = "kissat_parse_header" ∨ nm = "kissat_next_lit" ∨
              nm = "kissat_skip_ws_comments") →
            vibesatHostEnv.Has nm S → (vibesatDetEnv topoMod ρ₁).Has nm S := by
          intro nm as bs S hnm hHas xs' m' Q' X' hs'
          have hnot : nm ∉ vibesatDetNames := by
            rcases hnm with rfl | rfl | rfl <;> decide
          exact (vibesatDetEnv_old hnot).mpr
            (vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _ (hHas xs' m' Q' X' hs'))
        exact detVibesatCheckModel_wp (vibesatDetEnv topoMod ρ₁) ρ₁
          (hHas "kissat_parse_header" kissatParseHeaderSpec (.inl rfl) (fun xs' m' Q' X' hs =>
            Env.ofTable_of_mem (e := ⟨"kissat_parse_header", [i64, i64, i64], [.bool],
              kissatParseHeaderSpec, true⟩)
              (mem_vibesatHostTable_of_leaf (by
                simp [Kissat.Proofs.Full.fullLeafSpecs,
                  Kissat.Proofs.FullLeaf.prePropLeafSpecs, Spec.Dimacs.specs]))
              vibesatHostTable_nodup hs))
          (hHas "kissat_next_lit" kissatNextLitSpec (.inr (.inl rfl)) (fun xs' m' Q' X' hs =>
            Env.ofTable_of_mem (e := ⟨"kissat_next_lit", [i64, i64], [i64],
              kissatNextLitSpec, true⟩)
              (mem_vibesatHostTable_of_leaf (by
                simp [Kissat.Proofs.Full.fullLeafSpecs,
                  Kissat.Proofs.FullLeaf.prePropLeafSpecs, Spec.Dimacs.specs]))
              vibesatHostTable_nodup hs))
          (hHas "kissat_skip_ws_comments" kissatSkipWsCommentsSpec (.inr (.inr rfl))
            (fun xs' m' Q' X' hs =>
              Env.ofTable_of_mem (e := ⟨"kissat_skip_ws_comments", [i64, i64], [i64],
                kissatSkipWsCommentsSpec, true⟩)
                (mem_vibesatHostTable_of_leaf (by
                  simp [Kissat.Proofs.Full.fullLeafSpecs,
                    Kissat.Proofs.FullLeaf.prePropLeafSpecs, Spec.Dimacs.specs]))
                vibesatHostTable_nodup hs))
          xs m Q X hspec_cm
      · have hksplit :
            kissatModule.fns = a' ++ fn :: (b' ++ Kissat.Src.Search.fns) := by
          change kissatFns = _
          have heq : kissatFns = kissat40Fns ++ Kissat.Src.Search.fns := by
            simp only [kissatFns, kissat40Fns, List.append_assoc]
          rw [heq, ← hk_eq, List.append_assoc]
          rfl
        obtain ⟨_, hcalls_k, hwp_k⟩ :=
          hKissatOk.fnsOk a' fn (b' ++ Kissat.Src.Search.fns) hksplit
        have hk_no : exprCallsNone
            ["kissat_check_model", "kissat_preprocess", "kissat_search",
              "kissat_solve_bytes_seeded", "kissat_solve_bytes",
              "vibesat_preprocess_m6", "vibesat_search_m6",
              "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"]
            (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) = true :=
          List.all_eq_true.mp kissat40_callsOk_none_check fn hfn_k40
        have hkpre_sub : ∀ s ∈ a'.map Fn.sig, s ∈ kissat40Fns.map Fn.sig := by
          intro s hs
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
          have hg40 : g ∈ kissat40Fns := by rw [← hk_eq]; exact List.mem_append_left _ hg
          exact List.mem_map_of_mem hg40
        have hcalls_40 :
            (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
              ((kissat40Fns.map Fn.sig).filter fun se =>
                !(["kissat_check_model", "kissat_preprocess", "kissat_search",
                  "kissat_solve_bytes_seeded", "kissat_solve_bytes",
                  "vibesat_preprocess_m6", "vibesat_search_m6",
                  "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"].any
                    (· == se.1))) [] :=
          callsOk_filter_of_exprCallsNone' _
            (Fn.callsOk_mono (fun s hs => by
              simp only [Kissat.Src.Full.kissatModule, List.map_nil, List.append_nil] at hs
              exact hkpre_sub s hs) hcalls_k) hk_no
        have hspec_k : detEnv ρ₁ fn.name fn.as fn.rs xs m Q X := by
          by_cases h7 : fn.name ∈ vibesatKissat7Names
          · rw [vibesatDetEnv, Env.override_pos h7] at hspec; exact hspec
          · have hnot : fn.name ∉ vibesatDetNames := fun hm => by
              have hchk := List.all_eq_true.mp k40_not_vibesatDet_other fn hfn_k40
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hchk
              rcases hchk with (hnb | h_cm) | ⟨w, hw, heq⟩
              · exact Bool.false_ne_true
                  (hnb.symm.trans (List.any_eq_true.mpr ⟨fn.name, hm, by simp⟩))
              · exact hcm h_cm
              · exact h7 (heq ▸ hw)
            have hf_v : vibesatFullEnv topoMod fn.name fn.as fn.rs xs m Q X :=
              (vibesatDetEnv_old hnot).mp hspec
            have hhost_v : vibesatHostEnv fn.name fn.as fn.rs xs m Q X := by
              rcases hf_v with hg | hh
              · exact absurd rfl
                  (hnd_app.2.2 fn.name (ofModule_name_mem hext hg) fn.name
                    (List.mem_map_of_mem (kissat40Fns_sub_host hfn_k40)))
              · exact hh
            have hfull_v : fullEnv fn.name fn.as fn.rs xs m Q X :=
              (env_full_agree_vibesat_leaf_ex (List.mem_map_of_mem hfn_k40) xs m Q X).mpr hhost_v
            have hnot12 : fn.name ∉ overridden12Names := fun hm => by
              have hchk := List.all_eq_true.mp k40_not_overridden12_other fn hfn_k40
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hchk
              rcases hchk with (hnb | h_cm) | ⟨w, hw, heq⟩
              · exact Bool.false_ne_true
                  (hnb.symm.trans (List.any_eq_true.mpr ⟨fn.name, hm, by simp⟩))
              · exact hcm h_cm
              · exact h7 (heq ▸ hw)
            exact (detEnv_eq_fullEnv_of_not_mem hnot12).mpr hfull_v
        refine wp_env_agree_of_callsOk
          (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
          hcalls_40 ?_ m (hwp_k xs m Q X hspec_k)
        intro g as bs hg xs' m' Q' X' hdk
        have hg_flt := List.mem_filter.mp hg
        have hg_k : (g, as, bs) ∈ kissat40Fns.map Fn.sig := hg_flt.1
        have hg_nb : g ∉
            ["kissat_check_model", "kissat_preprocess", "kissat_search",
              "kissat_solve_bytes_seeded", "kissat_solve_bytes",
              "vibesat_preprocess_m6", "vibesat_search_m6",
              "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"] := by
          intro hm
          have ha : (["kissat_check_model", "kissat_preprocess", "kissat_search",
              "kissat_solve_bytes_seeded", "kissat_solve_bytes",
              "vibesat_preprocess_m6", "vibesat_search_m6",
              "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"].any
                (· == g)) = true :=
            List.any_eq_true.mpr ⟨g, hm, beq_self_eq_true g⟩
          rw [ha] at hg_flt; cases hg_flt.2
        by_cases h7 : g ∈ vibesatKissat7Names
        · rw [vibesatDetEnv, Env.override_pos h7]; exact hdk
        · have hnot12 : g ∉ overridden12Names := fun hm => by
            simp only [overridden12Names, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h | h | h | h | h | h | h | h | h | h
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact hg_nb (by simp [h])
            · exact hg_nb (by simp [h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact hg_nb (by simp [h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact hg_nb (by simp [h])
            · exact hg_nb (by simp [h])
          have hnot_v : g ∉ vibesatDetNames := fun hm => by
            simp only [vibesatDetNames, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h | h | h | h | h | h | h | h | h | h
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact hg_nb (by simp [h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact h7 (by simp [vibesatKissat7Names, h])
            · exact hg_nb (by simp [h])
            · exact hg_nb (by simp [h])
            · exact hg_nb (by simp [h])
            · exact hg_nb (by simp [h])
          rw [vibesatDetEnv_old hnot_v]
          have hf_eq := (detEnv_eq_fullEnv_of_not_mem hnot12).mp hdk
          have hhost := (env_full_agree_vibesat_leaf_ex hg_k xs' m' Q' X').mp hf_eq
          exact vibesatHostEnv_le_full topoMod g as bs xs' m' Q' X' hhost
    · have hfn_tail : fn ∈ (XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns :=
        htail_eq ▸ by simp
      by_cases hwasm : fn.name = "vibesat_solve_bytes_wasm"
      · obtain rfl : fn = fnVibesatSolveBytesWasm := by
          have hfnd_v := (List.nodup_append.mp hnd_full).1
          exact fn_eq_of_mem_nodup hfnd_v
            (by change fn ∈ (vibesatLinkedMod topoMod).fns
                exact List.mem_append_right _ (hh_eq ▸ by simp))
            (by change fnVibesatSolveBytesWasm ∈ (vibesatLinkedMod topoMod).fns
                refine List.mem_append_right _ ?_
                rw [vibesatHostFns_eq]
                exact List.mem_append_right _
                  (by simp [fnVibesatSolveBytesWasm, List.getElem_mem]))
            hwasm
        have hfnw_nm : fnVibesatSolveBytesWasm.name = "vibesat_solve_bytes_wasm" := rfl
        have hspec_w : detVibesatSolveBytesWasmSpec ρ₁ xs m Q X := by
          have h1 : Env.ofTable (vibesatDetSpecs ρ₁) "vibesat_solve_bytes_wasm"
              fnVibesatSolveBytesWasm.as fnVibesatSolveBytesWasm.rs xs m Q X := by
            have hnot7 : "vibesat_solve_bytes_wasm" ∉ vibesatKissat7Names := by decide
            rw [vibesatDetEnv, hfnw_nm, Env.override_neg hnot7,
              Env.override_pos (by decide : "vibesat_solve_bytes_wasm" ∈ _)] at hspec
            exact hspec
          exact ofTable_extract (e := ⟨"vibesat_solve_bytes_wasm",
            [i64, i64, i64, i64, i64, i64], [i64], detVibesatSolveBytesWasmSpec ρ₁, true⟩)
            (by simp [vibesatDetSpecs]) (vibesatDetSpecs_nodup ρ₁) rfl
            (by unfold detVibesatSolveBytesWasmSpec; xfree) h1
        exact vibesat_solve_bytes_wasm_det_wp (vibesatDetEnv topoMod ρ₁) ρ₁
          (vibesatDetEnv_has_kissat7 (by decide) (detEnv_has_init_workspace ρ₁))
          (vibesatDetEnv_has_kissat7 (by decide) (detEnv_has_parse_dimacs_body ρ₁))
          (vibesatDetEnv_has_preprocess topoMod ρ₁)
          (vibesatDetEnv_has_search topoMod ρ₁)
          (vibesatDetEnv_has_kissat7 (by decide) (detEnv_has_extend ρ₁))
          (vibesatDetEnv_has_check_model topoMod ρ₁)
          xs m Q X hspec_w
      · have hsigs_t := List.all_eq_true.mp tail_sig_check fn hfn_tail
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hsigs_t
        by_cases hsb : fn.name = "vibesat_solve_bytes"
        · obtain ⟨has_sb, hrs_sb⟩ := Or.resolve_left hsigs_t.1.1 (fun hn => hn hsb)
          rcases fn with ⟨fnm, fas, frs, fbody⟩
          dsimp only at hsb has_sb hrs_sb
          subst hsb; subst has_sb; subst hrs_sb
          have hnot7 : "vibesat_solve_bytes" ∉ vibesatKissat7Names := by decide
          rw [vibesatDetEnv, Env.override_neg hnot7,
            Env.override_pos (by decide : "vibesat_solve_bytes" ∈ _)] at hspec
          have hfl := ofTable_extract (e := ⟨"vibesat_solve_bytes", [i64, i64, i64, i64, i64],
            [i64], detVibesatSolveBytesGuardSpec, true⟩)
            (by simp [vibesatDetSpecs]) (vibesatDetSpecs_nodup ρ₁) rfl
            (by unfold detVibesatSolveBytesGuardSpec; xfree) hspec
          cases hfl
        · have hnone : exprCallsNone vibesatDetNames
              (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)) = true := by
            have hall := List.all_eq_true.mp tail_det_calls_none fn hfn_tail
            simp only [Bool.or_eq_true, beq_iff_eq] at hall
            rcases hall with (h_w | h_s) | h_ok
            · exact absurd h_w hwasm
            · exact absurd h_s hsb
            · exact h_ok
          have hcalls' := callsOk_filter_of_exprCallsNone' (bad := vibesatDetNames)
            (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))
            (by
              dsimp only [Fn.callsOk] at hcalls_fn
              simp only [vibesatLinkedMod, List.map_nil, List.append_nil] at hcalls_fn
              exact hcalls_fn)
            hnone
          have hspec_full : vibesatFullEnv topoMod fn.name fn.as fn.rs xs m Q X := by
            by_cases hpp : fn.name = "vibesat_preprocess_m6"
            · obtain ⟨has_pp, hrs_pp⟩ := Or.resolve_left hsigs_t.1.2 (fun hn => hn hpp)
              rcases fn with ⟨fnm, fas, frs, fbody⟩
              dsimp only at hpp has_pp hrs_pp
              subst hpp; subst has_pp; subst hrs_pp
              have hnot7 : "vibesat_preprocess_m6" ∉ vibesatKissat7Names := by decide
              rw [vibesatDetEnv, Env.override_neg hnot7,
                Env.override_pos (by decide : "vibesat_preprocess_m6" ∈ _)] at hspec
              have hpr := ofTable_extract (e := ⟨"vibesat_preprocess_m6", [i64, i64], [i64],
                detVibesatPreprocessSpec ρ₁, true⟩)
                (by simp [vibesatDetSpecs]) (vibesatDetSpecs_nodup ρ₁) rfl
                (by unfold detVibesatPreprocessSpec; xfree) hspec
              have hpr' := detVibesatPreprocessSpec_le ρ₁ xs m Q X hpr
              refine vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _ ?_
              exact Env.ofTable_of_mem (e := ⟨"vibesat_preprocess_m6", [i64, i64], [i64],
                vibesatPreprocessSpec, true⟩)
                (List.mem_append_left _ (List.mem_append_right _
                  (by simp [Vibesat.Spec.Search.specs])))
                vibesatHostTable_nodup hpr'
            · by_cases hsr : fn.name = "vibesat_search_m6"
              · obtain ⟨has_sr, hrs_sr⟩ := Or.resolve_left hsigs_t.2 (fun hn => hn hsr)
                rcases fn with ⟨fnm, fas, frs, fbody⟩
                dsimp only at hsr has_sr hrs_sr
                subst hsr; subst has_sr; subst hrs_sr
                have hnot7 : "vibesat_search_m6" ∉ vibesatKissat7Names := by decide
                rw [vibesatDetEnv, Env.override_neg hnot7,
                  Env.override_pos (by decide : "vibesat_search_m6" ∈ _)] at hspec
                have hsr_d := ofTable_extract (e := ⟨"vibesat_search_m6", [i64], [i64],
                  detSearchSpec ρ₁, true⟩)
                  (by simp [vibesatDetSpecs]) (vibesatDetSpecs_nodup ρ₁) rfl
                  (by unfold detSearchSpec; xfree) hspec
                have hsr' : searchSpec xs m Q X := by
                  rcases hsr_d with ⟨F0, h, ext, vs, R, _, _, hm6, hb, hl, hsp, hcl, hm, hQ⟩
                  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩
                refine vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _ ?_
                exact Env.ofTable_of_mem (e := ⟨"vibesat_search_m6", [i64], [i64],
                  searchSpec, true⟩)
                  (List.mem_append_left _ (List.mem_append_right _
                    (by simp [Vibesat.Spec.Search.specs])))
                  vibesatHostTable_nodup hsr'
              · have hnot : fn.name ∉ vibesatDetNames := fun hm => by
                  have hchk := List.all_eq_true.mp tail_not_vibesatDet_other fn hfn_tail
                  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
                  rcases hchk with (((hnb | h_pp) | h_sr) | h_w) | h_s
                  · exact Bool.false_ne_true
                      (hnb.symm.trans (List.any_eq_true.mpr ⟨fn.name, hm, by simp⟩))
                  · exact hpp h_pp
                  · exact hsr h_sr
                  · exact hwasm h_w
                  · exact hsb h_s
                exact (vibesatDetEnv_old hnot).mp hspec
          refine wp_env_agree_of_callsOk
            (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
            hcalls' (fun g as bs hg _ _ _ _ => by
              have hg_out : g ∉ vibesatDetNames := fun hm => by
                have := (List.mem_filter.mp hg).2
                simp only [Bool.not_eq_true'] at this
                exact Bool.false_ne_true
                  (this.symm.trans (List.any_eq_true.mpr ⟨g, hm, by simp⟩))
              exact (vibesatDetEnv_old hg_out).mpr)
            m (hwp_full xs m Q X hspec_full)

end LeanQbe.T.Examples.Vibesat.DetReloc
