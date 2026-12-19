/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.DetReloc.DetEnv
import LeanQbe.T.Examples.Vibesat.DetReloc.DetWasmStages
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

/-!
# Vibesat Post-Init WP & Closed `vibesatDetModuleOk` (`Vibesat.DetReloc.DetWasmWP`)

Proves `vibesat_solve_bytes_wasm_det_wp` and `vibesatDetModuleOk`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.DetReloc

open Std Std.Internal.Sat Std.ExtHashMap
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

/-! ## 0. Pure Arithmetic & BitVec Helpers -/

private theorem alignPad_eq_zero_of_dvd64 {a : BitVec 64} (h : 64 ∣ a.toNat) : alignPad a = 0 := by
  have h8 : a.toNat % 8 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (by decide : 8 ∣ 64) h)
  dsimp only [alignPad]; rw [h8]

private theorem bv64_ult_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hle : b ≤ a) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = false := by
  dsimp only [BitVec.ult]
  rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.not_lt.mpr hle

private theorem wp_let_eq0_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ht : x = 0#64 → wp Γ Q X e₁ m) (hf : x ≠ 0#64 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool rfl) (.var x, .imm 0, ())) fun p =>
      .jnz (.var p.fst) e₁ e₂) m := by
  change ((x == 0#64) = true → wp Γ Q X e₁ m) ∧ ((x == 0#64) = false → wp Γ Q X e₂ m)
  exact jnz_iff (x = 0#64) beq_iff_eq ht hf

private theorem wp_let_ne1_jnz {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : BitVec 64} {e₁ e₂ : Expr Val Cont rs}
    (ht : x ≠ 1#64 → wp Γ Q X e₁ m) (hf : x = 1#64 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne i64 .bool rfl) (.var x, .imm 1, ())) fun p =>
      .jnz (.var p.fst) e₁ e₂) m := by
  change ((x != 1#64) = true → wp Γ Q X e₁ m) ∧ ((x != 1#64) = false → wp Γ Q X e₂ m)
  exact jnz_iff (x ≠ 1#64) bne_iff_ne ht (fun h => hf (Classical.not_not.mp h))

private theorem wp_let_add_sub_add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b c d e f : BitVec 64}
    {k : Tup Val [i64] → Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ()) (c - d, ()) (e + f, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var a, .var b, ())) fun p1 =>
      .let_ (Op.mk (.sub i64) (.var c, .var d, ())) fun p2 =>
        .let_ (Op.mk (.add i64) (.var e, .var f, ())) fun p3 => k p1 p2 p3) m :=
  h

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
    arena := har ▸ hw.arena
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
  refine wp_let_eq0_jnz (fun h => absurd h hne0) fun _ => ?_
  have hm_pb := prepAll_carve
    (hp := hp)
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R)
    (h := h0) (vs := vs0) (m := m') (by dsimp only [hp]; fperm hm')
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
    dsimp only [SearchPrepMem] at hm_pb; fperm hm_pb
  rw [ArrSet.carve Spec.Parse.parseArrs hsub hprepnd hpnd] at hm_pb0
  have hm_pb_in : (bytes cnf_ptr cnfBytes ⋆ Spec.Parse.ParseM6Mem hp h0 ext0 vs0 ⋆ R_pb) m' := by
    dsimp only [Spec.Parse.ParseM6Mem, R_pb]; fperm hm_pb0
  have hmv_le : h0.d.mv.toNat ≤ h0.max_vars.toNat := hb0.bva_sum ▸ Nat.le_add_right _ _
  have hpb : Spec.Parse.ParseHdrBounds h0 :=
    { dense := hb0.dense, mv_lt := hb0.mv_lt, mv_le_max := hmv_le
      nc_lt := hb0.nc_lt, delayed_cap_lt := hb0.delayed_cap_lt
      extend_cap_lt := hb0.extend_cap_lt, extend_len_le := hw_sp.extend_len_le
      tmp_len_le := hb0.tmp_len_le }
  have hpsp : Spec.Parse.ParseSparseInv (shiftDownCnf CNF.empty) h0 vs0 := ⟨F_cur,
    { witness := hw_sp.witness, watch_ok := hw_sp.watch_ok, cur_level_zero := hlvl0
      marks_clear := hw_sp.marks_clear, arena_nodup := hw_sp.arena_nodup
      last_learned := hw_sp.last_learned, first_red_ok := hw_sp.first_red_ok
      extend_len_le := hw_sp.extend_len_le, dense_zero := hw_sp.dense_zero }⟩
  have hpre : Spec.Parse.ParseBodyPre hp (cnf_ptr + BitVec.ofNat 64 cnfBytes.length) cnf_ptr
      cnfBytes j h0 ext0 vs0 :=
    { m6 := hm60, bounds := hpb, lens := arrLensOk_subset (by decide) hl0
      cend_eq := rfl, cnf_fit := hfit_cnf, i0_le := hj, header_ok := hdrop ▸ hph0
      cur_vars_eq := hcv0, d_cur_eq := hdcur0, cur_level_zero := hlvl0, trail_end_zero := hte0
      propagated_zero := hpr0, arena_len_zero := halen0, oom_zero := hoom0, probing_zero := hprob0
      inconsistent_zero := hinc0, values_zero := hvals0, wvec_zero := hwvec0, sparse := hpsp }
  refine ⟨_, _, hParseBody _ _ _ _
    ⟨cnf_ptr, cnfBytes, j, h0, ext0, vs0, R_pb, hInCnf, hAll0, hpre, hm_pb_in, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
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
    fperm hm1_raw
  have hl1_prep : ArrLensOk h1_raw preprocessArrs vs1 := by
    intro a _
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
        rw [show h1_raw.d.mv = h0.d.mv from congrArg FullHdrCfg.mv hpst.cfg]; exact hb0.mv_lt
      nc_lt := by
        rw [show h1_raw.d.nc = h0.d.nc from congrArg FullHdrCfg.nc hpst.cfg]; exact hb0.nc_lt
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
  have hunit_force : vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → pb = 20#64 := by
    rintro ⟨mv, nc, i0, _, _, _, _, _, hph_u, hu⟩
    have heq := Option.some.inj ((hdrop ▸ hph0).symm.trans hph_u)
    have hmv_eq : h0.d.mv.toNat = mv := congrArg Prod.fst heq
    have hnc_eq : h0.d.nc.toNat = nc := congrArg (fun x => x.2.1) heq
    have hrest_eq : cnfBytes.drop j = cnfBytes.drop i0 := congrArg (fun x => x.2.2) heq
    have htake : vs0.values.take (2 * h0.d.mv.toNat) = List.replicate (2 * h0.d.mv.toNat) 0#8 := by
      rw [hvals0, List.take_replicate, Nat.min_eq_left (Nat.mul_le_mul_left 2 hmv_le)]
    apply hpst.unit_trace
    rw [htake, hmv_eq, hnc_eq, hrest_eq]
    exact hu
  refine wp_let_ne1_jnz (fun hne1 => ?_) (fun heq1 => ?_)
  · have hpb' : pb = 0#64 ∨ pb = 10#64 ∨ pb = 20#64 := by
      rcases hpst.ret_cases with rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd rfl hne1
      · exact .inr (.inr rfl)
    have hm_opt := restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
      (m := m1) (R := wasmOptFrame vmCtx memBase memLen memCap R)
      hwlen hfit_w hmd0 hpst.m6 hcomp1 hb1 hl1'
      (fun mb hmb => hreg mb (fperm% hmb))
      (by dsimp only [hp] at hm1_all; fperm hm1_all)
    exact hk pb memLen m1 (Nat.le_refl _) hpb' hpst.r20_unsat hunit_force
      (fun h10 => by
        rcases hpst.ret_cases with rfl | rfl | rfl
        · cases h10
        · exact absurd rfl hne1
        · cases h10)
      (wasmMemInv_unpack hcap0 (fperm% hm_opt))
  · change pb = 1#64 at heq1
    have hno_unit : vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False := fun huf =>
      absurd (heq1 ▸ hunit_force huf) (by decide)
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
          extend_len_le := hcw.extend_len_le, dense_zero := hcw.dense_zero
          swp_sched_len_le := by
            rw [hgu, hpst.glue_used23_eq, hmv_cfg]; exact hw_sp.swp_sched_len_le }⟩
    exact vibesatWasmPostParse_det_wp hPrep hSearch hExtend hCheck hAll0 hSwp0
      hwp_base hwlen_eq hcarve hpad0 hvm_ok hfit_cnf hfit_w64 hfit_w hwlen hmd0 hb0 hparse
      (congrArg FullHdrCfg.mv hpst.cfg) hcap0 hpst.m6 hcomp1 hb1 hl1'
      (searchSparseInv_congr_prep heq_in1 hsp1_patch) hlvl1 hreg
      (by dsimp only [hp] at hm1_all; fperm hm1_all)
      (fun r' memLen' m'' hml' hr' h20' h10' hm'' =>
        hk r' memLen' m'' hml' hr' h20' (fun huf => False.elim (hno_unit huf)) h10' hm'')
      rfl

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
    rw [show vibesatRelocCfg.alignLog2 1 = 6 from rfl, ← hwp_base] at ha
    exact alignPad_eq_zero_of_dvd64 ha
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
      (wasmMemInv_unpack hcap0 (by dsimp only [solveBytesMem]; fperm hm0))
  have hw_lt : wlen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_w
  have hwlen : wlen ≤ 2 ^ 64 := Nat.le_of_lt hw_lt
  have hc_lt : cnfBytes.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_cnf
  have hw3456 : 3456 ≤ wlen := hwlen_eq ▸ Nat.le_add_right 3456 _
  have hfit_w' : alignPad work_ptr ≤ wlen := hpad0 ▸ Nat.zero_le wlen
  have hpad_bv : (8#64 - (work_ptr &&& 7#64) &&& 7#64) = 0#64 :=
    (align_pad_bv_eq work_ptr).trans (by rw [hpad0])
  have hov_c := Proofs.Search.bv64_ugt_sub_allOnes_false cnf_ptr (BitVec.ofNat 64 cnfBytes.length)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]; exact hfit_cnf)
  have hov_w := Proofs.Search.bv64_ugt_sub_allOnes_false work_ptr (BitVec.ofNat 64 wlen)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]; exact hfit_w)
  have hlt_av : (BitVec.ofNat 64 wlen).ult
      (((8#64 - (work_ptr &&& 7#64)) &&& 7#64) + 3456#64) = false := by
    rw [hpad_bv, BitVec.zero_add]
    exact bv64_ult_ofNat_false hw_lt (by decide) hw3456
  dsimp only [Func.wp, vibesat_solve_bytes_wasm_body]
  refine wp_let_eq0_jnz
    (fun hfl0 => hret0 fun ⟨_, _, _, _, _, hf, _⟩ => by rw [hfl0] at hf; exact Nat.lt_irrefl 0 hf)
    fun _ => wp_let_eq0_jnz
    (fun hc0 => hret0 fun ⟨_, _, _, hc, _⟩ => hc hc0)
    fun _ => wp_let_eq0_jnz
    (fun hw0 => hret0 fun ⟨_, _, _, _, hw, _⟩ => hw hw0)
    fun _ => jnz_false hov_c (jnz_false hov_w (jnz_false hlt_av ?_))
  dsimp only [lift2, Arg.val]
  rw [align_pad_bv_eq work_ptr]
  refine wp_let_add_sub_add ?_
  dsimp only []
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)
  have hwb_ptr : work_base = work_ptr := by
    dsimp only [work_base]; rw [hpad0]; exact BitVec.add_zero work_ptr
  have hwb_eq : work_base = ρ₁.base 1 := hwb_ptr.trans hwp_base
  have hav_bv : avail = BitVec.ofNat 64 wlen := by
    dsimp only [avail]; rw [hpad0]; exact BitVec.sub_zero _
  have hav_eq : avail.toNat = wlen - alignPad work_ptr := by
    rw [hav_bv, hpad0, Nat.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  have hwb_fit : work_base.toNat + avail.toNat < 2 ^ 64 := by
    rw [hwb_ptr, hav_eq, hpad0, Nat.sub_zero]; exact hfit_w
  have heq_w : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := Nat.add_sub_cancel' hfit_w'
  have hm_split : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆
      (region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen memCap R)) m := by
    have hsp := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (heq_w.symm ▸ hwlen)
    rw [heq_w] at hsp
    rw [hsp, ← hav_eq] at hm0; dsimp only [work_base]; fperm hm0
  refine ⟨_, _, hInit
    (cnf_ptr, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, work_base, avail, fuel, ()) m _ X
    ⟨cnfBytes, region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen memCap R,
      by change ρ₁.base 2 = work_base + 3456#64; rw [hwb_eq, hcarve],
      by rw [hav_eq, hpad0, Nat.sub_zero, hwlen_eq]; exact Nat.le_refl _,
      rfl, hfit_cnf, hwb_fit, hm_split, ?_, ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  · intro m' hm' hfail
    refine jnz_true rfl ?_
    have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
        wasmOptFrame vmCtx memBase memLen memCap R) m' := by
      have hr1 : ((region work_ptr (alignPad work_ptr) ⋆ region work_base avail.toNat) ⋆
          (bytes cnf_ptr cnfBytes ⋆ wasmOptFrame vmCtx memBase memLen memCap R)) m' := by fperm hm'
      rw [hav_eq] at hr1; dsimp only [work_base] at hr1
      rw [region_merge_eq heq_w hwlen] at hr1; fperm hr1
    refine hk 0#64 memLen m' (Nat.le_refl _)
      ⟨.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), ?_⟩
      (fun h => absurd h (by decide))
      (wasmMemInv_unpack hcap0 (by dsimp only [solveBytesMem]; fperm hm_reg))
    rintro ⟨mv, nc, i0, _, _, _, ⟨hfit, hnc⟩, _, hhdr, _⟩
    exfalso
    have hpad_raw : (8 - work_ptr.toNat % 8) % 8 = 0 := hpad0
    rw [hpad_raw, Nat.zero_add] at hfit
    rw [hav_eq, hpad0, Nat.sub_zero] at hfail
    rcases hfail with hsmall | hshort
    · exact Nat.not_lt.mpr hw3456 hsmall
    · have hle : Spec.Internal.fullFixedBytes mv + nc * 40 + 136 ≤ wlen - 2304 := by
        change 2304 + Spec.Internal.fullFixedBytes mv + nc * 40 + 136 ≤ wlen at hfit
        rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (Spec.Internal.fullFixedBytes mv)] at hfit
        exact Nat.le_sub_of_add_le' hfit
      exact Proofs.Search.not_fullInitAvailInsufficient_of_le hle hnc
        (hshort mv nc (cnfBytes.drop i0) hhdr)
  · intro h0 ext0 a j rest m' hav3456 hext0 hsOk hm'
    have hcarve_hdr : ρ₁.base 2 = (work_base + 2304#64) + 1152#64 := by
      rw [hwb_eq, hcarve, BitVec.add_assoc]; rfl
    have hav_hdr : avail.toNat - 2304 ≤ 1152 + ρ₁.size 2 := by
      rw [hav_eq, hpad0, Nat.sub_zero, hwlen_eq, show (3456 : Nat) = 2304 + 1152 from rfl,
        Nat.add_assoc, Nat.add_sub_cancel_left]
      exact Nat.le_refl _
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
    have h2304_le : 2304 ≤ wlen - alignPad work_ptr := Nat.le_trans (by decide) hav3456
    have hp_to : hp.toNat = work_ptr.toNat + 2304 := by
      have h2304_lt : work_ptr.toNat + 2304 < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans (by decide) hw3456) _) hfit_w
      dsimp only [hp]; rw [hwb_ptr]
      change (work_ptr + 2304#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2304 < 2 ^ 64),
        Nat.mod_eq_of_lt h2304_lt]
    have hhp_ne : hp ≠ 0#64 := fun hz =>
      Nat.ne_of_gt (Nat.add_pos_right _ (by decide : 0 < 2304)) (by rw [← hp_to, hz]; rfl)
    have hm60 : M6Geom hp ext0 :=
      { cfg := hp_to.symm ▸ Nat.le_add_left 2304 work_ptr.toNat, len := hext0 }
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
      have hmd_lt : Spec.Internal.fullMinDepthOf h0.max_vars.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Proofs.Internal.fullMinDepthOf_le _) (by decide)
      rw [← hpt]; dsimp only [Spec.Internal.initPtrsUpd]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmd_lt]
    have hmd_le : h0.min_depth.toNat ≤ 1000 :=
      hmd_eq.symm ▸ Proofs.Internal.fullMinDepthOf_le _
    have hsb0 : SearchHdrBounds h0 :=
      { dense :=
          { max_vars_lt := hsOk.max_vars_lt, arena_cap_lt := hsOk.arena_cap_lt
            wcap_lt := hsOk.wcap_lt
            cur_vars_le := hcv_eq.symm ▸ hsOk.max_vars_eq.symm ▸ Nat.le_add_right _ _
            arena_len_le := by rw [hal_eq]; exact Nat.zero_le _
            wlen_le := by rw [hwl_eq]; exact hsOk.wcap_pos
            trail_end_le := by rw [hte_eq]; exact Nat.zero_le _
            propagated_le := by rw [hpr_eq]; exact Nat.zero_le _ }
        tmp_len_le := by rw [htmp_eq]; exact Nat.zero_le _
        min_clr_len_le := by rw [hmclr_eq]; exact Nat.zero_le _
        mv_lt := hsOk.mv_lt, nc_lt := hsOk.nc_lt, bva_sum := hsOk.max_vars_eq.symm
        delayed_cap_lt := hsOk.delayed_cap_lt, red_cap_lt := hsOk.red_cap_lt
        extend_cap_lt := hsOk.extend_cap_lt, scratch_cap_lt := hsOk.scratch_cap_lt }
    have hlen0 : ArrLensOk h0 ArrayFieldTag.all vs0 := fun t _ => by
      change (Spec.ArrVals.get vs0 t).length = Spec.Dense.expectedArrLen h0 t
      have ha := a.ok
      cases t <;> first
        | exact List.length_replicate
        | exact (List.length_map _).trans List.length_range
        | exact List.length_replicate.trans (congrArg (2 * ·) hmd_eq.symm)
        | exact ha.1 | exact ha.2.1 | exact ha.2.2.1 | exact ha.2.2.2.1 | exact ha.2.2.2.2.1
        | exact ha.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.1
        | exact ha.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.1
        | exact ha.2.2.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.2.2.1
        | exact ha.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact ha.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hswp_eq : swpSchedRegion h0 =
        region (h0.last_learned + 64#64) (Spec.Internal.u32FullBytes mx0) := by
      dsimp only [swpSchedRegion, swpSchedBytes, Spec.Internal.u32FullBytes]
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
        rw [hswp_eq] at hbdy; fperm hbdy
      have hbdy1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
          (ArrRegionSet h0 ArrayFieldTag.all ⋆
            Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304))) m_body := by
        have hwb : hp - 2304#64 = work_base := BitVec.add_sub_cancel work_base 2304#64
        rw [← hwb]; fperm hbdy0
      have hm1 : ((region hp 1152 ⋆ region work_base 2304) ⋆
          region (hp + 1152#64) (((wlen - alignPad work_ptr) - 2304) - 1152)) m_body :=
        sep_mono_r (fun _ hx => Proofs.Internal.initArrsRegionsMem_to_region hg
          (vibesat_init_regs_to_init_regs hmd_eq hx)) hbdy1
      have h1152 : 1152 ≤ (wlen - alignPad work_ptr) - 2304 := Nat.le_sub_of_add_le hav3456
      have hsum1 : (wlen - alignPad work_ptr) - 2304 =
          1152 + (((wlen - alignPad work_ptr) - 2304) - 1152) := (Nat.add_sub_cancel' h1152).symm
      have hsum2 : (wlen - alignPad work_ptr) =
          2304 + ((wlen - alignPad work_ptr) - 2304) := (Nat.add_sub_cancel' h2304_le).symm
      have hsp_hp : region hp ((wlen - alignPad work_ptr) - 2304) =
          (region hp 1152 ⋆ region (hp + 1152#64)
            (((wlen - alignPad work_ptr) - 2304) - 1152)) := by
        have hsp := region_split (a := hp) (n1 := 1152)
          (n2 := ((wlen - alignPad work_ptr) - 2304) - 1152)
          (hsum1 ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hwlen))
        rwa [← hsum1] at hsp
      have hsp_wb : region work_base (wlen - alignPad work_ptr) =
          (region work_base 2304 ⋆ region hp ((wlen - alignPad work_ptr) - 2304)) := by
        have hsp := region_split (a := work_base) (n1 := 2304)
          (n2 := (wlen - alignPad work_ptr) - 2304)
          (hsum2 ▸ Nat.le_trans (Nat.sub_le _ _) hwlen)
        rwa [← hsum2] at hsp
      rw [hsp_wb, hsp_hp]; fperm hm1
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
        dsimp only [work_base, hp] at *; fperm hm'
      have hm2' : ((ArrSet h0 ArrayFieldTag.all vs0 ⋆
            Spec.Internal.initPad h0 ((wlen - alignPad work_ptr) - 2304)) ⋆
          (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext0 ⋆ Eq (h0.At hp) ⋆
            (region work_ptr (alignPad work_ptr) ⋆
              wasmOptFrame vmCtx memBase memLen memCap R))) m' :=
        sep_mono (fun _ hx => vibesat_init_arrs_to_arrSet a hx) hm1'
      dsimp only [Spec.Internal.initPad] at hm2'
      dsimp only [Pad]; rw [hswp_eq]; fperm hm2'
    dsimp only [hp, work_base] at hhp_ne hm60 hm_out hreg ⊢
    exact vibesatWasmAfterInit_det_wp hParseBody hPrep hSearch hExtend hCheck hInCnf hAll0 hSwp0
      hwp_base hwlen_eq hcarve hpad0 hvm_ok hfit_cnf hfit_w hfit_w' hwlen hcap0 hhp_ne hm60 hsb0
      hmd_le hlen0 (vibesat_init_sparse_inv_empty hsOk a) hsOk.parse_ok hsOk.j_le hsOk.drop_eq
      hcv_eq hsOk.d_cur_eq hal_eq hte_eq hpr_eq hcl hoom hinc hprob rfl rfl hreg hm_out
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
  | e' :: _, hnd, e, he, _, _, _, _, h => by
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
  | _ :: _, e :: _, hsig, f, as, bs, hmem => by
    simp only [List.map_cons, List.cons.injEq, SpecEntry.sig, Fn.sig] at hsig
    rw [List.map_cons] at hmem
    rcases List.mem_cons.mp hmem with h1 | h2
    · cases (h1.trans hsig.1.symm)
      exact ⟨e, .head _, rfl, rfl, rfl⟩
    · obtain ⟨e', he', hn, ha, hr⟩ := sig_of_mem_sigs_eq' hsig.2 h2
      exact ⟨e', .tail _ he', hn, ha, hr⟩
  | [], _ :: _, h, _, _, _, _ => nomatch h
  | _ :: _, [], h, _, _, _, _ => nomatch h

private theorem mem_vibesatHostTable_of_leaf {e : SpecEntry}
    (h : e ∈ Kissat.Proofs.Full.fullLeafSpecs) : e ∈ vibesatHostTable := by
  dsimp only [vibesatHostTable, vibesatHostSpecs]
  iterate 4 apply List.mem_append_left
  exact h

private theorem mem_vibesatHostTable_of_dimacs {e : SpecEntry} (h : e ∈ Spec.Dimacs.specs) :
    e ∈ vibesatHostTable := by
  refine mem_vibesatHostTable_of_leaf ?_
  dsimp only [Kissat.Proofs.Full.fullLeafSpecs, Kissat.Proofs.FullLeaf.prePropLeafSpecs]
  iterate 11 apply List.mem_append_left
  exact List.mem_append_right _ h

private theorem env_full_agree_vibesat_leaf_ex :
    ∀ {f as bs}, (f, as, bs) ∈ kissat40Fns.map Fn.sig →
      ∀ xs m P E, fullEnv f as bs xs m P E ↔ vibesatHostEnv f as bs xs m P E := by
  intro f as bs hmem xs m P E
  have heq : Kissat.Proofs.Full.fullLeafFns = kissat40Fns :=
    List.append_cancel_right Kissat.Proofs.Full.kissatFns_split.symm
  obtain ⟨e, he_leaf, hnm, has, hrs⟩ :=
    sig_of_mem_sigs_eq' Kissat.Proofs.Full.fullLeafSpecs_sigs (heq ▸ hmem)
  have he_full : e ∈ Kissat.Proofs.Full.fullSpecs := List.mem_append_left _ he_leaf
  have he_host : e ∈ vibesatHostTable := mem_vibesatHostTable_of_leaf he_leaf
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
  | .call _ (bs := bs) _ k _, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨List.mem_filter.mpr ⟨hc.1, h1⟩, callsOk_filter_of_exprCallsNone' (k (Tup.units bs)) hc.2 h2⟩
  | .callTable _ (bs := bs) _ _ k, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨fun f hf => List.mem_filter.mpr ⟨hc.1 f hf, List.all_eq_true.mp h1 f hf⟩,
       callsOk_filter_of_exprCallsNone' (k (Tup.units bs)) hc.2 h2⟩
  | .callInd _ (bs := bs) _ k, hc, hn =>
      callsOk_filter_of_exprCallsNone' (k (Tup.units bs)) hc hn
  | .stackalloc _ _ (ts := ts) body k, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨callsOk_filter_of_exprCallsNone' (body () ()) hc.1 h1,
       callsOk_filter_of_exprCallsNone' (k (Tup.units ts)) hc.2 h2⟩
  | .jnz _ t e, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨callsOk_filter_of_exprCallsNone' t hc.1 h1, callsOk_filter_of_exprCallsNone' e hc.2 h2⟩
  | .jump _ _, hc, _ | .ret _, hc, _ | .exit _ _, hc, _ | .hlt, hc, _ => hc
  | .group (sig := sig) bodies k, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨blocks_callsOk_filter_of_none' (bodies (Tup.units sig)) hc.1 h1,
       callsOk_filter_of_exprCallsNone' (k (Tup.units sig)) hc.2 h2⟩

private theorem blocks_callsOk_filter_of_none' {bad : List Sym} {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed exits → blocksCallsNone bad bs = true →
    bs.callsOk (allowed.filter fun se => !(bad.any (· == se.1))) exits
  | _, .nil, _, _ => trivial
  | _, .cons b bs, hc, hn =>
      let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hn
      ⟨callsOk_filter_of_exprCallsNone' (b (Tup.units _)) hc.1 h1,
       blocks_callsOk_filter_of_none' bs hc.2 h2⟩
end

private def k40BadNames : List Sym :=
  ["kissat_check_model", "kissat_preprocess", "kissat_search",
   "kissat_solve_bytes_seeded", "kissat_solve_bytes",
   "vibesat_preprocess_m6", "vibesat_search_m6",
   "vibesat_solve_bytes_wasm", "vibesat_solve_bytes"]

private abbrev fnCheckModel : Fn := Kissat.Src.Dimacs.fns[7]

private theorem fnCheckModel_name : fnCheckModel.name = "kissat_check_model" := by
  t_kernel_rfl

private theorem fnCheckModel_mem_k40 : fnCheckModel ∈ kissat40Fns := by
  dsimp only [kissat40Fns]
  iterate 38 apply List.mem_append_left
  exact List.mem_append_right _ (List.getElem_mem _)

private theorem kissat40Fns_sub_host {fn : Fn} (h : fn ∈ kissat40Fns) :
    fn ∈ vibesatHostFns := by
  rw [vibesatHostFns_split]; exact List.mem_append_left _ h

private theorem vibesatDetNames_sub_host_check :
    (vibesatDetNames.all fun s => (vibesatHostFns.map Fn.name).any (· == s)) = true := by
  t_kernel_rfl

private theorem vibesatDetNames_sub_host {s : Sym} (h : s ∈ vibesatDetNames) :
    s ∈ vibesatHostFns.map Fn.name := by
  obtain ⟨y, hy, hEq⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp vibesatDetNames_sub_host_check s h)
  exact beq_iff_eq.mp hEq ▸ hy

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

private theorem det_names_in_k7_or_bad :
    ((overridden12Names ++ vibesatDetNames).all fun s =>
      vibesatKissat7Names.any (· == s) || k40BadNames.any (· == s)) = true := by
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
      exprCallsNone k40BadNames
        (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) = true := by
  t_kernel_rfl

private theorem tail_det_calls_none :
    (((XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns).all fun fn =>
      fn.name == "vibesat_solve_bytes_wasm" ||
      fn.name == "vibesat_solve_bytes" ||
      exprCallsNone vibesatDetNames
        (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as))) = true := by
  t_kernel_rfl

private theorem vibesatDetSpecs_extract (ρ₁ : Placement) (i : Nat) {e : SpecEntry}
    (hi : (vibesatDetSpecs ρ₁)[i]? = some e) (hno : e.noExit = true) (hx : e.spec.XFree)
    {xs : Tup Val e.as} {m : Mem 64} {Q : Post e.rs} {X : XPost}
    (h : Env.ofTable (vibesatDetSpecs ρ₁) e.name e.as e.rs xs m Q X) : e.spec xs m Q X :=
  ofTable_extract (List.mem_of_getElem? hi) (vibesatDetSpecs_nodup ρ₁) hno hx h

private theorem not_mem_of_k7_bad {g : Sym} (h7 : g ∉ vibesatKissat7Names)
    (hnb : g ∉ k40BadNames) : g ∉ overridden12Names ∧ g ∉ vibesatDetNames := by
  have h1 : ∀ s ∈ overridden12Names ++ vibesatDetNames,
      s ∈ vibesatKissat7Names ∨ s ∈ k40BadNames := fun s hs => by
    have ha := List.all_eq_true.mp det_names_in_k7_or_bad s hs
    rcases Bool.or_eq_true _ _ |>.mp ha with h | h
    · obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h; exact .inl (beq_iff_eq.mp heq ▸ hy)
    · obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h; exact .inr (beq_iff_eq.mp heq ▸ hy)
  exact ⟨fun hm => (h1 g (List.mem_append_left _ hm)).elim h7 hnb,
    fun hm => (h1 g (List.mem_append_right _ hm)).elim h7 hnb⟩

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
  rcases list_eq_append_split hsplit with ⟨_, hg_eq, _⟩ | ⟨a', rfl, hh_eq⟩
  · have hfn_g : fn ∈ topoMod.fns := hg_eq ▸ List.mem_append_right _ List.mem_cons_self
    have hpre_no_det : ∀ s ∈ pre.map Fn.sig, s.1 ∉ vibesatDetNames := by
      intro s hs hdet
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
      exact hnd_app.2.2 g.name (List.mem_map_of_mem (hg_eq ▸ List.mem_append_left _ hg)) g.name
        (vibesatDetNames_sub_host hdet) rfl
    have hspec_full : vibesatFullEnv topoMod fn.name fn.as fn.rs xs m Q X :=
      (vibesatDetEnv_old fun hdet => hnd_app.2.2 fn.name (List.mem_map_of_mem hfn_g) fn.name
        (vibesatDetNames_sub_host hdet) rfl).mp hspec
    have hcalls' : (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
        (pre.map Fn.sig) [] := by
      dsimp only [Fn.callsOk, vibesatLinkedMod] at hcalls_fn
      rwa [List.map_nil, List.append_nil] at hcalls_fn
    exact wp_env_agree_of_callsOk
      (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
      hcalls' (fun _ _ _ hg _ _ _ _ hf => (vibesatDetEnv_old (hpre_no_det _ hg)).mpr hf) m
      (hwp_full xs m Q X hspec_full)
  · have hh_eq' := hh_eq
    rw [vibesatHostFns_split] at hh_eq'
    rcases list_eq_append_split hh_eq' with ⟨b', hk_eq, _⟩ | ⟨_, rfl, htail_eq⟩
    · have hfn_k40 : fn ∈ kissat40Fns := hk_eq ▸ List.mem_append_right _ List.mem_cons_self
      by_cases hcm : fn.name = "kissat_check_model"
      · obtain rfl := fn_eq_of_mem_nodup (List.nodup_append.mp hnd_full).1
          (List.mem_append_right _ (hh_eq ▸ List.mem_append_right _ List.mem_cons_self))
          (kissat40Fns_sub_vibesat fnCheckModel_mem_k40) (hcm.trans fnCheckModel_name.symm)
        have hspec_cm : detVibesatCheckModelSpec ρ₁ xs m Q X := by
          rw [vibesatDetEnv, fnCheckModel_name,
            Env.override_neg (by decide : "kissat_check_model" ∉ vibesatKissat7Names),
            Env.override_pos (by decide : "kissat_check_model" ∈ _)] at hspec
          exact vibesatDetSpecs_extract ρ₁ 0 rfl rfl (fun _ _ _ _ _ h => h) hspec
        have hHasD : ∀ (i : Nat) (e : SpecEntry), Spec.Dimacs.specs[i]? = some e →
            e.name ∉ vibesatDetNames → e.noExit = true → e.spec.XFree →
            (vibesatDetEnv topoMod ρ₁).Has e.name e.spec := by
          intro i e hi hnot hno hx xs' m' Q' X' hs'
          refine (vibesatDetEnv_old hnot).mpr (vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _ ?_)
          exact Env.ofTable_of_mem (e := e)
            (mem_vibesatHostTable_of_dimacs (List.mem_of_getElem? hi))
            vibesatHostTable_nodup
            (by dsimp only [SpecEntry.eff]; rw [hno, ite_eq_left rfl]; exact hx _ _ _ _ _ hs')
        exact detVibesatCheckModel_wp (vibesatDetEnv topoMod ρ₁) ρ₁
          (hHasD 5 _ rfl (by decide) rfl (fun _ _ _ _ _ h => h))
          (hHasD 6 _ rfl (by decide) rfl (fun _ _ _ _ _ h => h))
          (hHasD 2 _ rfl (by decide) rfl (fun _ _ _ _ _ h => h)) xs m Q X hspec_cm
      · have hksplit : kissatModule.fns = a' ++ fn :: (b' ++ Kissat.Src.Search.fns) := by
          change kissat40Fns ++ Kissat.Src.Search.fns = _
          rw [← hk_eq, List.append_assoc]; rfl
        obtain ⟨_, hcalls_k, hwp_k⟩ :=
          hKissatOk.fnsOk a' fn (b' ++ Kissat.Src.Search.fns) hksplit
        have hk_no := List.all_eq_true.mp kissat40_callsOk_none_check fn hfn_k40
        have hcalls_40 := callsOk_filter_of_exprCallsNone' _
          (Fn.callsOk_mono (fun s hs => by
            dsimp only [Kissat.Src.Full.kissatModule] at hs
            rw [List.map_nil, List.append_nil] at hs
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
            exact List.mem_map_of_mem (hk_eq ▸ List.mem_append_left _ hg)) hcalls_k) hk_no
        have hspec_k : detEnv ρ₁ fn.name fn.as fn.rs xs m Q X := by
          by_cases h7 : fn.name ∈ vibesatKissat7Names
          · rw [vibesatDetEnv, Env.override_pos h7] at hspec; exact hspec
          · have hnot : fn.name ∉ vibesatDetNames := fun hm => by
              have hchk := List.all_eq_true.mp k40_not_vibesatDet_other fn hfn_k40
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hchk
              rcases hchk with (hnb | h_cm) | ⟨w, hw, heq⟩
              · exact Bool.false_ne_true
                  (hnb.symm.trans (List.any_eq_true.mpr ⟨fn.name, hm, beq_self_eq_true _⟩))
              · exact hcm h_cm
              · exact h7 (heq ▸ hw)
            have hhost_v : vibesatHostEnv fn.name fn.as fn.rs xs m Q X := by
              rcases (vibesatDetEnv_old hnot).mp hspec with hg | hh
              · exact absurd rfl (hnd_app.2.2 fn.name (ofModule_name_mem hext hg) fn.name
                  (List.mem_map_of_mem (kissat40Fns_sub_host hfn_k40)))
              · exact hh
            have hfull_v := (env_full_agree_vibesat_leaf_ex
              (List.mem_map_of_mem hfn_k40) xs m Q X).mpr hhost_v
            have hnot12 : fn.name ∉ overridden12Names := fun hm => by
              have hchk := List.all_eq_true.mp k40_not_overridden12_other fn hfn_k40
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hchk
              rcases hchk with (hnb | h_cm) | ⟨w, hw, heq⟩
              · exact Bool.false_ne_true
                  (hnb.symm.trans (List.any_eq_true.mpr ⟨fn.name, hm, beq_self_eq_true _⟩))
              · exact hcm h_cm
              · exact h7 (heq ▸ hw)
            exact (detEnv_eq_fullEnv_of_not_mem hnot12).mpr hfull_v
        refine wp_env_agree_of_callsOk
          (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
          hcalls_40 ?_ m (hwp_k xs m Q X hspec_k)
        intro g as bs hg xs' m' Q' X' hdk
        have hg_flt := List.mem_filter.mp hg
        have hg_nb : g ∉ k40BadNames := fun hm => by
          have ha : (k40BadNames.any (· == g)) = true :=
            List.any_eq_true.mpr ⟨g, hm, beq_self_eq_true g⟩
          rw [ha] at hg_flt; cases hg_flt.2
        by_cases h7 : g ∈ vibesatKissat7Names
        · rw [vibesatDetEnv, Env.override_pos h7]; exact hdk
        · obtain ⟨hnot12, hnot_v⟩ := not_mem_of_k7_bad h7 hg_nb
          rw [vibesatDetEnv_old hnot_v]
          exact vibesatHostEnv_le_full topoMod g as bs xs' m' Q' X'
            ((env_full_agree_vibesat_leaf_ex hg_flt.1 xs' m' Q' X').mp
              ((detEnv_eq_fullEnv_of_not_mem hnot12).mp hdk))
    · have hfn_tail : fn ∈ (XorGaussWasm.fns ++ Cardinality.fns) ++ Vibesat.Src.Search.fns :=
        htail_eq ▸ List.mem_append_right _ List.mem_cons_self
      by_cases hwasm : fn.name = "vibesat_solve_bytes_wasm"
      · obtain rfl : fn = fnVibesatSolveBytesWasm :=
          fn_eq_of_mem_nodup (List.nodup_append.mp hnd_full).1
            (List.mem_append_right _ (hh_eq ▸ List.mem_append_right _ List.mem_cons_self))
            (List.mem_append_right _ (by
              rw [vibesatHostFns_split]
              exact List.mem_append_right _ (List.mem_append_right _ (List.getElem_mem _))))
            hwasm
        have hspec_w : detVibesatSolveBytesWasmSpec ρ₁ xs m Q X := by
          rw [vibesatDetEnv,
            show fnVibesatSolveBytesWasm.name = "vibesat_solve_bytes_wasm" from rfl,
            Env.override_neg (by decide : "vibesat_solve_bytes_wasm" ∉ vibesatKissat7Names),
            Env.override_pos (by decide : "vibesat_solve_bytes_wasm" ∈ _)] at hspec
          exact vibesatDetSpecs_extract ρ₁ 3 rfl rfl (fun _ _ _ _ _ h => h) hspec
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
          rw [vibesatDetEnv,
            Env.override_neg (by decide : "vibesat_solve_bytes" ∉ vibesatKissat7Names),
            Env.override_pos (by decide : "vibesat_solve_bytes" ∈ _)] at hspec
          exact False.elim (vibesatDetSpecs_extract ρ₁ 4 rfl rfl (fun _ _ _ _ _ h => h) hspec)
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
            (by dsimp only [Fn.callsOk, vibesatLinkedMod] at hcalls_fn
                rwa [List.map_nil, List.append_nil] at hcalls_fn)
            hnone
          have hspec_full : vibesatFullEnv topoMod fn.name fn.as fn.rs xs m Q X := by
            by_cases hpp : fn.name = "vibesat_preprocess_m6"
            · obtain ⟨has_pp, hrs_pp⟩ := Or.resolve_left hsigs_t.1.2 (fun hn => hn hpp)
              rcases fn with ⟨fnm, fas, frs, fbody⟩
              dsimp only at hpp has_pp hrs_pp
              subst hpp; subst has_pp; subst hrs_pp
              rw [vibesatDetEnv,
                Env.override_neg (by decide : "vibesat_preprocess_m6" ∉ vibesatKissat7Names),
                Env.override_pos (by decide : "vibesat_preprocess_m6" ∈ _)] at hspec
              have hpr' := detVibesatPreprocessSpec_le ρ₁ xs m Q X
                (vibesatDetSpecs_extract ρ₁ 1 rfl rfl (fun _ _ _ _ _ h => h) hspec)
              exact vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _
                (Env.ofTable_of_mem (e := ⟨"vibesat_preprocess_m6", [i64, i64], [i64],
                  vibesatPreprocessSpec, true⟩)
                  (List.mem_append_left _ (List.mem_append_right _
                    (List.mem_of_getElem? (i := 0) rfl)))
                  vibesatHostTable_nodup hpr')
            · by_cases hsr : fn.name = "vibesat_search_m6"
              · obtain ⟨has_sr, hrs_sr⟩ := Or.resolve_left hsigs_t.2 (fun hn => hn hsr)
                rcases fn with ⟨fnm, fas, frs, fbody⟩
                dsimp only at hsr has_sr hrs_sr
                subst hsr; subst has_sr; subst hrs_sr
                rw [vibesatDetEnv,
                  Env.override_neg (by decide : "vibesat_search_m6" ∉ vibesatKissat7Names),
                  Env.override_pos (by decide : "vibesat_search_m6" ∈ _)] at hspec
                have hsr_d := vibesatDetSpecs_extract ρ₁ 2 rfl rfl (fun _ _ _ _ _ h => h) hspec
                have hsr' : searchSpec xs m Q X := by
                  rcases hsr_d with ⟨F0, h, ext, vs, R, _, _, hm6, hb, hl, hsp, hcl, hm, hQ⟩
                  exact ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl, hm, hQ⟩
                exact vibesatHostEnv_le_full topoMod _ _ _ _ _ _ _
                  (Env.ofTable_of_mem (e := ⟨"vibesat_search_m6", [i64], [i64], searchSpec, true⟩)
                    (List.mem_append_left _ (List.mem_append_right _
                      (List.mem_of_getElem? (i := 2) rfl)))
                    vibesatHostTable_nodup hsr')
              · have hnot : fn.name ∉ vibesatDetNames := fun hm => by
                  have hchk := List.all_eq_true.mp tail_not_vibesatDet_other fn hfn_tail
                  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
                  rcases hchk with (((hnb | h_pp) | h_sr) | h_w) | h_s
                  · exact Bool.false_ne_true
                      (hnb.symm.trans (List.any_eq_true.mpr ⟨fn.name, hm, beq_self_eq_true _⟩))
                  · exact hpp h_pp
                  · exact hsr h_sr
                  · exact hwasm h_w
                  · exact hsb h_s
                exact (vibesatDetEnv_old hnot).mp hspec
          refine wp_env_agree_of_callsOk
            (hwf_fn Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
            hcalls' (fun g _ _ hg _ _ _ _ => by
              have hg_out : g ∉ vibesatDetNames := fun hm => by
                have := (List.mem_filter.mp hg).2
                simp only [Bool.not_eq_true'] at this
                exact Bool.false_ne_true
                  (this.symm.trans (List.any_eq_true.mpr ⟨g, hm, beq_self_eq_true _⟩))
              exact (vibesatDetEnv_old hg_out).mpr)
            m (hwp_full xs m Q X hspec_full)

end LeanQbe.T.Examples.Vibesat.DetReloc
