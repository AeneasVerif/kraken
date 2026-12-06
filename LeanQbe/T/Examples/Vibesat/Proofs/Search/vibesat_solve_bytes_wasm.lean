/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_solve_bytes_wasm
public import LeanQbe.T.Examples.Vibesat.Spec.Search.vibesat_preprocess_m6
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Extend.kissat_extend
public import LeanQbe.T.Examples.Kissat.Spec.Dimacs.kissat_check_model
public import LeanQbe.T.Examples.Vibesat.Src.Search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Vibesat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Search.SolveBytesHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.ModelSound
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `vibesat_solve_bytes_wasm`
(`Vibesat.Proofs.Search.vibesat_solve_bytes_wasm`)

Verifies `vibesat_solve_bytes_wasm_body` against `Vibesat.Spec.Search.vibesatSolveBytesWasmSpec`:
dual SAT+UNSAT soundness (unconditional `kissat_extend` + `kissat_check_model` on `r = 10#64`),
deterministic `vibesatUnitUnsatForced → r = 20#64` non-vacuity, and `WasmMemInv (vmCtx != 0#64)`
framing (`set_option framecalc.check true`, `0` legacy `Kissat` Proof imports, `0` hub imports,
`0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.Search

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Extend
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Src.Search

private theorem fullHdr_load_mv {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ R) m) : loadVal m i64 hp = some h.d.mv := by
  have htake : h.toBytes.take 32 = h.d.toBytes := FullHdr.slice_d h
  have hlen : h.toBytes.length = 1152 := FullHdr.toBytes_length h
  have hsep := Mem.At_append_sep (h.toBytes.take 32) (h.toBytes.drop 32) hp (by simp [hlen])
  rw [List.take_append_drop, htake, KissatDimacs.toBytes_length] at hsep
  rw [hsep] at hm
  have hm_d : (Eq (h.d.At hp) ⋆ (bytes (hp + 32#64) (h.toBytes.drop 32) ⋆ R)) m := by
    framecalc using hm
  have hcell : ∃ F : Mem 64 → Prop, (cell64 hp h.d.mv ⋆ F) m := by
    framecalc using hm_d
  obtain ⟨_, hF⟩ := hcell
  exact loadVal_cell64 hF

private theorem vibesatWasmL30_wp {Γ : Env}
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {memLen1 r : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hml1 : memLen.toNat ≤ memLen1.toNat)
    (hcap1 : vmCtx ≠ 0#64 → memLen1.toNat ≤ memCap.toNat)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hc1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1) (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64)
    (h20 : r = 20#64 → (Ref.shiftDownCnf cnf).Unsat)
    (h10 : r = 10#64 → h1.extend_len.toNat ≤ h1.extend_cap.toNat)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
        2304#64) ext1 ⋆ ArrSet h1 ArrayFieldTag.all vs1 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen1 memCap R) m)
    (hk : ∀ r' memLen' m',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (r' = 10#64 → ∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m' →
      Q (r', ()) m')
    {eL30 : Expr Val Cont [i64]}
    (he : eL30 = .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var r, Arg.imm 10, ())) fun p25 =>
      .jnz (Arg.var p25.fst)
        (.call (as := [i64]) (bs := []) "kissat_extend"
          (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
            BitVec.ofNat 64 fullM6ExtBytes), ()) fun _ =>
          .store (t := i64) (Arg.var h0.d.mv)
            (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
              BitVec.ofNat 64 fullM6ExtBytes))
            (.let_ (op2 (.add i64)
              (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 768)) fun p27 =>
              .load i64 (Arg.var p27.fst) fun ld1 =>
                .let_ (op2 (.sub i64) (Arg.var ld1) (Arg.var h0.d.mv)) fun p28 =>
                  .let_ (op2 (.add i64)
                    (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                      BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 784)) fun p29 =>
                    .store (t := i64) (Arg.var p28.fst) (Arg.var p29.fst)
                      (.let_ (op2 (.add i64)
                        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                          BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 64)) fun p33 =>
                        .load i64 (Arg.var p33.fst) fun ld2 =>
                          .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                            "kissat_check_model"
                            (Arg.var cnf_ptr,
                              Arg.var (cnf_ptr + BitVec.ofNat 64 cnfBytes.length),
                              Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                BitVec.ofNat 64 fullM6ExtBytes),
                              Arg.var ld2, Arg.var h0.d.mv, ()) fun p =>
                            .group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) .nil)
                              (fun Js =>
                                .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                  (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                  .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 10, ()))
                                    (.jump Js.fst (Arg.imm 0, ()))))))
        (.ret (Arg.var r, ()))) :
    wp Γ Q X eL30 m := by
  subst he
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hk_done : (∀ r' memLen' m',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (r' = 10#64 → ∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m' →
      Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq10 : r = 10#64 := by assumption
        have hmx1 := hb1.dense.max_vars_lt
        have hex1 := hb1.extend_cap_lt
        unfold dimacsBound at hmx1 hex1
        have hok_ext : ExtendStackOk h1 vs1.values vs1.flags vs1.extend_stk :=
          { vals_len := hl1 .values (ArrayFieldTag.mem_all _)
            fl_len := hl1 .flags (ArrayFieldTag.mem_all _)
            ext_len := hl1 .extend_stk (ArrayFieldTag.mem_all _)
            el_le := h10 heq10
            mv_bound := by omega
            ec_bound := by omega }
        rw [ArrSet.carve [.values, .flags, .extend_stk]
          (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
          ArrayFieldTag.all_nodup
          (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)] at hm
        have hm_ext : (Eq (h1.At hp) ⋆ array (t := i8) h1.values vs1.values ⋆
            array (t := i32) h1.flags vs1.flags ⋆ array (t := i32) h1.extend_stk vs1.extend_stk ⋆
            (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
              swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
              wasmOptFrame vmCtx memBase memLen1 memCap R)) m := by
          dsimp only [hp]
          rw [ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp] at hm
          simp only [arrAtom] at hm
          framecalc using hm
        refine wp_call_of_spec _ _ (hExtend (hp, ()) m _ X
          ⟨h1, vs1.values, vs1.flags, vs1.extend_stk,
            bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 ⋆
              swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
              wasmOptFrame vmCtx memBase memLen1 memCap R,
            hok_ext, hm_ext, ?_⟩)
        intro vals2 m2 hlen2 hm2
        let vs2 := vs1.set .values vals2
        have hl2 : ArrLensOk h1 ArrayFieldTag.all vs2 := by
          intro a ha
          cases a <;> first | exact hl1 _ ha | exact hlen2.trans (hl1 .values ha)
        have hrest_eq :
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs1 =
            ArrSet h1 (ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk])) vs2 :=
          ArrSet.set_of_not_mem
            (as := ArrayFieldTag.all.filter (· ∉ [.values, .flags, .extend_stk]))
            (a := .values) (by decide) vals2
        have hm2_all : (bytes cnf_ptr cnfBytes ⋆ Eq (h1.At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
            ArrSet h1 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
            region work_ptr (alignPad work_ptr) ⋆
            wasmOptFrame vmCtx memBase memLen1 memCap R) m2 := by
          rw [ArrSet.carve [.values, .flags, .extend_stk]
            (by decide : [.values, .flags, .extend_stk] ⊆ ArrayFieldTag.all)
            ArrayFieldTag.all_nodup
            (by decide : ([.values, .flags, .extend_stk] : List ArrayFieldTag).Nodup)]
          rw [← hrest_eq, ArrSet.cons, ArrSet.cons, ArrSet.cons, ArrSet.nil, sep_emp]
          simp only [arrAtom]
          have hv : vs2.values = vals2 := rfl
          have hf : vs2.flags = vs1.flags := rfl
          have he : vs2.extend_stk = vs1.extend_stk := rfl
          rw [hv, hf, he]
          dsimp only [hp]
          framecalc using hm2
        clear hm2
        have hvl2 : vs2.values.length = expectedArrLen h1 .values :=
          hl2 .values (ArrayFieldTag.mem_all _)
        let h_mv := (h1.set_d_mv h0.d.mv).set_bva_cap (h1.max_vars - h0.d.mv)
        sym =>
          fsteps_nogrp
          ftactic =>
            have hvals_raw_le : vs2.values.length ≤ 2 ^ 64 := by
              have hmx := hb1.dense.max_vars_lt
              unfold dimacsBound at hmx
              rw [hvl2]
              change 2 * h1.max_vars.toNat ≤ 2 ^ 64
              omega
            have hvals_ge : 2 * h0.d.mv.toNat ≤ (vs2.values.map UInt8.ofBitVec).length := by
              rw [List.length_map, hvl2]
              have hsum0 := hb0.bva_sum
              have hmx_eq : h1.max_vars.toNat = h0.max_vars.toNat :=
                congrArg BitVec.toNat hc1.max_vars_eq
              change h0.d.mv.toNat + h0.bva_cap.toNat = h0.max_vars.toNat at hsum0
              change 2 * h0.d.mv.toNat ≤ 2 * h1.max_vars.toNat
              omega
            have hvals_le : (vs2.values.map UInt8.ofBitVec).length ≤ 2 ^ 64 := by
              rw [List.length_map]; exact hvals_raw_le
            refine wp_call_of_spec _ _ (hCheck
              (cnf_ptr, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, hp,
                h1.values, h0.d.mv, ()) _ _ X
              ⟨h_mv.d, cnfBytes, vs2.values.map UInt8.ofBitVec,
                region (hp + 32#64) 1120 ⋆ array64 (hp - 2304#64) ext1 ⋆
                  ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                  swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                  wasmOptFrame vmCtx memBase memLen1 memCap R,
                rfl, hfit_cnf, hvals_ge, hvals_le, ?_, ?_⟩)
            · have hval_b : ∀ m_v, arrAtom h1 .values vs2 m_v →
                  bytes h1.values (vs2.values.map UInt8.ofBitVec) m_v :=
                fun _ hv => array_i8_to_bytes hvals_raw_le hv
              have hhdr_split : ∀ m_h, Eq (h_mv.At hp) m_h →
                  (Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 1120) m_h := by
                intro m_h hh
                have htake : h_mv.toBytes.take 32 = h_mv.d.toBytes := FullHdr.slice_d h_mv
                have hlen : h_mv.toBytes.length = 1152 := FullHdr.toBytes_length h_mv
                have hsep := Mem.At_append_sep (h_mv.toBytes.take 32) (h_mv.toBytes.drop 32)
                  hp (by simp [hlen])
                rw [List.take_append_drop, htake, KissatDimacs.toBytes_length] at hsep
                exact sep_mono_r (fun _ ht => by simpa [hlen] using bytes_to_region ht)
                  ((congrFun hsep m_h).mp hh)
              dsimp only [hp]
              rw [ArrSet.extract_filter (ArrayFieldTag.mem_all .values) ArrayFieldTag.all_nodup]
                at *
              have hconv : ∀ m_x,
                  (Eq (h_mv.At hp) ⋆ (arrAtom h1 .values vs2 ⋆
                    (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                      wasmOptFrame vmCtx memBase memLen1 memCap R))) m_x →
                  (bytes cnf_ptr cnfBytes ⋆ Eq (h_mv.d.At hp) ⋆
                    bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                    (region (hp + 32#64) 1120 ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                      wasmOptFrame vmCtx memBase memLen1 memCap R)) m_x := by
                intro m_x hm_x
                have hm' : ((Eq (h_mv.d.At hp) ⋆ region (hp + 32#64) 1120) ⋆
                    (bytes h1.values (vs2.values.map UInt8.ofBitVec) ⋆
                    (bytes cnf_ptr cnfBytes ⋆ array64 (hp - 2304#64) ext1 ⋆
                      ArrSet h1 (ArrayFieldTag.all.filter (· ≠ .values)) vs2 ⋆
                      swpSchedRegion h0 ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                      wasmOptFrame vmCtx memBase memLen1 memCap R))) m_x :=
                  sep_mono2 hhdr_split (fun _ hv => sep_mono hval_b hv) m_x hm_x
                framecalc using hm'
              refine hconv _ ?_
              dsimp only [hp, h_mv]
              framecalc
            intro rchk d' m_chk hrchk hm_chk
            dsimp only [hp] at hm_chk
            have hm_opt : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
                wasmOptFrame vmCtx memBase memLen1 memCap R) m_chk :=
              restore_work_region_from_vals (Pad := swpSchedRegion h0 ⋆ Pad)
                (R := wasmOptFrame vmCtx memBase memLen1 memCap R)
                hwlen hfit_w hmd0 hm61 hc1 hb1 hl2 (fun mb hmb => hreg mb (by framecalc using hmb))
                (by framecalc using hm_chk)
            have hm_wasm : WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen1 memCap
                (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m_chk :=
              wasmMemInv_unpack hcap1 (by framecalc using hm_opt)
            refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
              (fun rv m'' => m'' = m_chk ∧ (rv = 0#64 ∨ (rv = 10#64 ∧ rchk = 1#64))) ?_ ?_
            · intro _ rv m'' ⟨hm'', hrv⟩
              rw [hm'']
              sym =>
                fsteps_nogrp
                ftactic =>
                  rcases hrv with rfl | ⟨rfl, hrchk1⟩
                  · exact hk_done.1 0#64 memLen1 m_chk hml1 (.inl rfl)
                      (fun h => absurd h (by decide)) (fun h => absurd h (by decide)) hm_wasm
                  · refine hk_done.1 10#64 memLen1 m_chk hml1 (.inr (.inl rfl))
                      (fun h => absurd h (by decide)) (fun _ => ?_) hm_wasm
                    have hrun : Spec.Dimacs.runKissatCheckModel cnfBytes
                        (vs2.values.map UInt8.ofBitVec) h_mv.d.mv.toNat = true := by
                      dsimp only [h_mv] at *
                      by_cases ht : Spec.Dimacs.runKissatCheckModel cnfBytes
                          (vs2.values.map UInt8.ofBitVec) h0.d.mv.toNat = true
                      · exact ht
                      · rw [hrchk1, ite_eq_right_of_eq_false _ _ (eq_false ht)] at hrchk
                        exact absurd hrchk (by decide)
                    obtain ⟨cnf', _mv', hpd', _hcm, _hnu, α, hsat'⟩ :=
                      Proofs.Dimacs.runKissatCheckModel_sound hrun
                    exact ⟨cnf', α, hpd', hsat'⟩
            · intro _ _
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨rfl, .inr ⟨rfl, by assumption⟩⟩
                · ftactic => exact ⟨rfl, .inl rfl⟩
    · ftactic =>
        have hm_opt : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
            wasmOptFrame vmCtx memBase memLen1 memCap R) m :=
          restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
            (R := wasmOptFrame vmCtx memBase memLen1 memCap R)
            hwlen hfit_w hmd0 hm61 hc1 hb1 hl1 (fun mb hmb => hreg mb (by framecalc using hmb))
            (by framecalc using hm)
        have hm_wasm : WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen1 memCap
            (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m :=
          wasmMemInv_unpack hcap1 (by framecalc using hm_opt)
        exact hk_done.1 r memLen1 m hml1 hr
          (fun eq20 =>
            ⟨cnf, hparse, Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20 eq20)⟩)
          (fun eq10 => absurd eq10 (by assumption)) hm_wasm

private def WasmL30Inv (cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64)
    (cnfBytes : List UInt8) (h0 : FullHdr) (cnf : CNF Nat) (Pad R : Mem 64 → Prop)
    (r : BitVec 64) (m : Mem 64) : Prop :=
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  ∃ (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (memLen' : BitVec 64),
    M6Geom hp ext' ∧ CompactCfgCompat h0 h' ∧ SearchHdrBounds h' ∧
    ArrLensOk h' ArrayFieldTag.all vs' ∧
    memLen.toNat ≤ memLen'.toNat ∧
    (vmCtx ≠ 0#64 → memLen'.toNat ≤ memCap.toNat) ∧
    (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
    (r = 20#64 → (Ref.shiftDownCnf cnf).Unsat) ∧
    (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) ∧
    (bytes cnf_ptr cnfBytes ⋆ Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' ArrayFieldTag.all vs' ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen' memCap R) m

private theorem wasmPostPrep_wp {Γ : Env}
    (hSearch : Γ.Has "vibesat_search_m6" searchSpec)
    {cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8}
    {Pad R : Mem 64 → Prop} {h0 h2 : FullHdr} {ext2 : List (BitVec 64)} {vs2 : ArrVals}
    {cnf : CNF Nat} {memLen2 pp : BitVec 64} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {J : Cont [i64]}
    (hm62 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext2)
    (hcomp2 : CompactCfgCompat h0 h2) (hb2 : SearchHdrBounds h2)
    (hl2 : ArrLensOk h2 ArrayFieldTag.all vs2)
    (hml2 : memLen.toNat ≤ memLen2.toNat)
    (hcap2 : vmCtx ≠ 0#64 → memLen2.toNat ≤ memCap.toNat)
    (hpp : pp = 0#64 ∨ pp = 1#64 ∨ pp = 10#64 ∨ pp = 20#64)
    (hne20 : pp ≠ 20#64)
    (h1_2 : pp = 1#64 → SearchSparseInv (Ref.shiftDownCnf cnf) h2 vs2 ∧ h2.cur_level = 0#64)
    (h10_2 : pp = 10#64 → h2.extend_len.toNat ≤ h2.extend_cap.toNat)
    (hm2 : (bytes cnf_ptr cnfBytes ⋆
      Eq (h2.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext2 ⋆
      ArrSet h2 ArrayFieldTag.all vs2 ⋆ swpSchedRegion h0 ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen2 memCap R) m2)
    (hJ : ∀ rv m',
      WasmL30Inv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R rv m' →
      J (rv, ()) m')
    {ePP : Expr Val Cont [i64]}
    (hePP : ePP = .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var pp, Arg.imm 10, ())) fun p24 =>
      .jnz (Arg.var p24.fst) (.jump J (Arg.imm 10, ()))
        (.group (sig := [[i64]])
          (fun _ => .cons (fun p => .jump J (Arg.var p.fst, ())) .nil)
          fun Js1 =>
            .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var pp, Arg.imm 0, ())) fun p25 =>
              .jnz (Arg.var p25.fst)
                (.let_ (op2 (.add i64)
                  (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                    BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 944)) fun p27 =>
                  .store (t := i64) (Arg.imm 0) (Arg.var p27.fst)
                    (.call (as := [i64]) (bs := [i64]) "vibesat_search_m6"
                      (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                        BitVec.ofNat 64 fullM6ExtBytes), ()) fun p =>
                      .jump Js1.fst (Arg.var p.fst, ())))
                (.jump Js1.fst (Arg.imm 0, ())))) :
    wp Γ Q X ePP m2 := by
  subst hePP
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq10 : pp = 10#64 := by assumption
        exact ⟨h2, ext2, vs2, memLen2, hm62, hcomp2, hb2, hl2, hml2, hcap2,
          .inr (.inl rfl), fun h => absurd h (by decide), fun _ => h10_2 heq10,
          by framecalc using hm2⟩
    · ftactic =>
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (WasmL30Inv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j hm_j
          sym =>
            fsteps_nogrp
            ftactic => exact hm_j
        · intro _ hJsub
          sym =>
            fsteps_nogrp
            · ftactic =>
                have heq1 : pp = 1#64 := by
                  rcases hpp with rfl | rfl | rfl | rfl
                  · exact absurd rfl (by assumption)
                  · rfl
                  · exact absurd rfl (by assumption)
                  · exact absurd rfl (by assumption)
                obtain ⟨hsp2, hlvl2⟩ := h1_2 heq1
                let h2_rng := h2.set_rng_state 0#64
                have hv_rng : searchView h2_rng = searchView h2 := rfl
                have hb2r := searchHdrBounds_of_view hv_rng hb2
                have hl2r := arrLensOk_of_cfgEq rfl hl2
                have hsp2r := searchSparseInv_of_view hv_rng hsp2
                have hcr : CompactCfgCompat h0 h2_rng := hcomp2.trans (.of_cfgEq rfl)
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hSearch (hp, ()) _ _ X
                      ⟨Ref.shiftDownCnf cnf, h2_rng, ext2, vs2,
                        ArrSet h2_rng (ArrayFieldTag.all.filter (· ∉ searchArrs)) vs2 ⋆
                          bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
                          wasmOptFrame vmCtx memBase memLen2 memCap R,
                        hm62, hb2r, arrLensOk_subset (by decide) hl2r, hsp2r, hlvl2, ?_,
                        fun rs h3 ext3 vs3 m3 hm63 hcomp3 hb3 hl3 hrs h20_3 h10_3 hm3 => ?_⟩)
                    · unfold SearchMem
                      dsimp only [h2_rng]
                      rw [← ArrSet.congr_hdr (h := h2) (h' := h2_rng) (as := searchArrs) rfl,
                        ← ArrSet.congr_hdr (h := h2) (h' := h2_rng)
                          (as := ArrayFieldTag.all.filter (· ∉ searchArrs)) rfl,
                        hcr.swpSchedRegion_eq]
                      simp only [sep_assoc]
                      rw [← sep_assoc (swpSchedRegion h0) _ _,
                        sep_comm (swpSchedRegion h0) _,
                        sep_assoc _ (swpSchedRegion h0) _,
                        ← sep_assoc (ArrSet h2 searchArrs vs2),
                        ← ArrSet.carve searchArrs (by decide) ArrayFieldTag.all_nodup
                          searchArrs_nodup]
                      framecalc
                    · obtain ⟨hl3', hm3'⟩ := searchAll_merge
                        (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                          BitVec.ofNat 64 fullM6ExtBytes)
                        (ext' := ext3) (m' := m3) hcomp3 hl2r hl3
                        (by unfold SearchMem at hm3 ⊢; framecalc using hm3)
                      rw [(hcr.trans hcomp3).swpSchedRegion_eq] at hm3'
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact ⟨h3, ext3, _, memLen2, hm63, hcr.trans hcomp3, hb3, hl3',
                            hml2, hcap2, hrs, h20_3, h10_3, by framecalc using hm3'⟩
            · ftactic =>
                exact ⟨h2, ext2, vs2, memLen2, hm62, hcomp2, hb2, hl2, hml2, hcap2,
                  .inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
                  by framecalc using hm2⟩

private theorem wasmPostParse_wp {Γ : Env}
    (hPrep : Γ.Has "vibesat_preprocess_m6" vibesatPreprocessSpec)
    (hSearch : Γ.Has "vibesat_search_m6" searchSpec)
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 h1 : FullHdr} {ext1 : List (BitVec 64)} {vs1 : ArrVals}
    {cnf : CNF Nat} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_w : alignPad work_ptr ≤ wlen) (hwlen : wlen ≤ 2 ^ 64)
    (hmd0 : h0.min_depth.toNat ≤ 1000) (hb0 : SearchHdrBounds h0)
    (hparse : Ref.parseDimacs cnfBytes = some cnf)
    (hmv_eq : h1.d.mv = h0.d.mv)
    (hcap0 : vmCtx ≠ 0#64 → memLen.toNat ≤ memCap.toNat)
    (hm61 : M6Geom
      (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes) ext1)
    (hcomp1 : CompactCfgCompat h0 h1) (hb1 : SearchHdrBounds h1)
    (hl1 : ArrLensOk h1 ArrayFieldTag.all vs1)
    (hsp1 : SearchSparseInv (Ref.shiftDownCnf cnf) h1 vs1) (hlvl1 : h1.cur_level = 0#64)
    (hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
        1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes -
         2304#64) 2304 ⋆ ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr)) (wlen - alignPad work_ptr) m_body)
    (hm1 : (bytes cnf_ptr cnfBytes ⋆
      Eq (h1.At (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)) ⋆
      array64 (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) ext1 ⋆
      ArrSet h1 ArrayFieldTag.all vs1 ⋆ swpSchedRegion h0 ⋆
      Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R) m1)
    (hk : ∀ r' memLen' m',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (r' = 10#64 → ∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m' →
      Q (r', ()) m')
    {ePP0 : Expr Val Cont [i64]}
    (hePP0 : ePP0 = .load i64
      (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes)) fun ld =>
      .call (as := [i64, i64]) (bs := [i64]) "vibesat_preprocess_m6"
        (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
          BitVec.ofNat 64 fullM6ExtBytes), Arg.var vmCtx, ()) fun p22 =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p22.fst, Arg.imm 20, ())) fun p23 =>
          .jnz (Arg.var p23.fst) (.ret (Arg.imm 20, ()))
            (.group (sig := [[i64]])
              (fun _ => .cons (fun p24 =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p24.fst, Arg.imm 10, ()))
                  fun p25 =>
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
                                  BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 784)) fun p29 =>
                                .store (t := i64) (Arg.var p28.fst) (Arg.var p29.fst)
                                  (.let_ (op2 (.add i64)
                                    (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                      BitVec.ofNat 64 fullM6ExtBytes)) (Arg.imm 64)) fun p33 =>
                                    .load i64 (Arg.var p33.fst) fun ld2 =>
                                      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                        "kissat_check_model"
                                        (Arg.var cnf_ptr,
                                          Arg.var (cnf_ptr + BitVec.ofNat 64 cnfBytes.length),
                                          Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                            BitVec.ofNat 64 fullM6ExtBytes),
                                          Arg.var ld2, Arg.var ld, ()) fun p =>
                                        .group (sig := [[i64]])
                                          (fun _ => Blocks.cons (fun p =>
                                            .ret (Arg.var p.fst, ())) .nil)
                                          (fun Js =>
                                            .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                              (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                              .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 10, ()))
                                                (.jump Js.fst (Arg.imm 0, ()))))))
                    (.ret (Arg.var p24.fst, ()))) .nil)
              fun Js =>
                .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p22.fst, Arg.imm 10, ()))
                  fun p24 =>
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
                                  (Arg.var (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
                                    BitVec.ofNat 64 fullM6ExtBytes), ()) fun p =>
                                  .jump Js1.fst (Arg.var p.fst, ())))
                            (.jump Js1.fst (Arg.imm 0, ()))))) :
    wp Γ Q X ePP0 m1 := by
  subst hePP0
  let hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes
  have hk_done : (∀ r' memLen' m',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf', Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Unsat) →
      (r' = 10#64 → ∃ cnf' α, Ref.parseDimacs cnfBytes = some cnf' ∧ cnf'.Sat α) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m' →
      Q (r', ()) m') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  rw [wp_load]
  dsimp only [Arg.val]
  refine ⟨h1.d.mv, fullHdr_load_mv (by framecalc using hm1), ?_⟩
  let R_prep := ArrSet h1 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs1 ⋆
    bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr)
  have hm_carve := prepAll_carve
    (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆
      region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen memCap R)
    (h := h1) (ext := ext1) (vs := vs1) (m := m1) (by
      rw [← hcomp1.swpSchedRegion_eq] at hm1
      framecalc using hm1)
  have hm_prep_opt : (SearchPrepMem (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes) h1 ext1 vs1 ⋆
      wasmOptFrame vmCtx memBase memLen memCap (R_prep ⋆ R)) m1 := by
    rw [wasmOptFrame_pull]
    dsimp only [R_prep]
    unfold SearchPrepMem at hm_carve ⊢
    framecalc using hm_carve
  refine wp_call_of_spec _ _ (hPrep (hp, vmCtx, ()) m1 _ X
    ⟨Ref.shiftDownCnf cnf, h1, ext1, vs1, memBase, memLen, memCap, R_prep ⋆ R,
      hm61, hb1, arrLensOk_subset (by decide) hl1, hsp1, hlvl1, wasmMemInv_unpack hcap0 hm_prep_opt,
      fun pp h2 ext2 vs2 memLen2 m2 hm62 hcomp2 hb2 hl2 hml2 hpp _ h20_2 h1_2 h10_2 hm2_w => ?_⟩)
  obtain ⟨hcap2, hm2_opt⟩ := wasmMemInv_pack hm2_w
  rw [wasmOptFrame_pull] at hm2_opt
  obtain ⟨heq_in2, hl2', hm2'⟩ := prepAll_merge
    (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
    (ext' := ext2) (m' := m2) hcomp2 hl1 hl2
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen2 memCap R)
    (by
      dsimp only [R_prep] at hm2_opt
      unfold SearchPrepMem at hm2_opt ⊢
      framecalc using hm2_opt)
  rw [(hcomp1.trans hcomp2).swpSchedRegion_eq] at hm2'
  sym =>
    fsteps_nogrp
    · ftactic =>
        have heq20 : pp = 20#64 := by assumption
        have hm_opt := restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
          (m := m2) (R := wasmOptFrame vmCtx memBase memLen2 memCap R)
          hwlen hfit_w hmd0 hm62 (hcomp1.trans hcomp2) hb2 hl2'
          (fun mb hmb => hreg mb (by framecalc using hmb)) (by framecalc using hm2')
        exact hk_done.1 20#64 memLen2 m2 hml2 (.inr (.inr rfl))
          (fun _ => ⟨cnf, hparse,
            Ref.shiftDownCnf_unsat (parseDimacs_cnfVarsPos hparse) (h20_2 heq20)⟩)
          (fun h => absurd h (by decide))
          (wasmMemInv_unpack hcap2 (by framecalc using hm_opt))
    · ftactic =>
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (WasmL30Inv cnf_ptr work_ptr vmCtx memBase memLen memCap cnfBytes h0 cnf Pad R) ?_ ?_
        · intro _ rv m_j ⟨h3, ext3, vs3, memLen3, hm63, hcomp3, hb3, hl3, hml3, hcap3,
              hrv, h20_3, h10_3, hm_j⟩
          rw [hmv_eq]
          exact vibesatWasmL30_wp hExtend hCheck hfit_cnf hfit_w hwlen hmd0 hb0 hparse
            hml3 hcap3 hm63 hcomp3 hb3 hl3 hrv h20_3 h10_3 hreg (by framecalc using hm_j)
            hk_done.1 rfl
        · intro J hJ
          exact wasmPostPrep_wp hSearch hm62 (hcomp1.trans hcomp2) hb2 hl2' hml2 hcap2 hpp
            (by assumption) (fun eq1 => ⟨searchSparseInv_congr_prep heq_in2 (h1_2 eq1).1,
              (h1_2 eq1).2⟩) h10_2 (by framecalc using hm2') hJ rfl

private theorem wasmAfterInit_wp {Γ : Env}
    (hParseBody : Γ.Has "kissat_parse_dimacs_body" parseDimacsBodySpec)
    (hPrep : Γ.Has "vibesat_preprocess_m6" vibesatPreprocessSpec)
    (hSearch : Γ.Has "vibesat_search_m6" searchSpec)
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec)
    {cnf_ptr work_ptr fuel vmCtx memBase memLen memCap : BitVec 64}
    {cnfBytes : List UInt8} {wlen : Nat}
    {Pad R : Mem 64 → Prop} {h0 : FullHdr} {ext0 : List (BitVec 64)} {vs0 : ArrVals}
    {j : Nat} {rest : List UInt8} {m' : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit_cnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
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
      ArrSet h0 ArrayFieldTag.all vs0 ⋆ swpSchedRegion h0 ⋆
      Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R) m')
    (hk : ∀ r' memLen' m'',
      memLen.toNat ≤ memLen'.toNat →
      (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
      (r' = 20#64 → ∃ cnf, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
      (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r' = 20#64) →
      (r' = 10#64 → ∃ cnf α, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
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
      (r' = 10#64 → ∃ cnf α, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
      WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
        (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m'' →
      Q (r', ()) m'') ∧ True :=
    ⟨hk, trivial⟩
  clear hk
  rw [wp_let_cmp_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, liftCmp, OpCode.eq, evalBits_eq_beq]
  rw [wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · change (hp == 0#64) = true at hc
    exact absurd (beq_iff_eq.mp hc) hne0
  have hm_pb := prepAll_carve
    (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R)
    (h := h0) (vs := vs0) (m := m') (by framecalc using hm')
  refine wp_call_of_spec _ _
    (hParseBody (hp, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, ()) m' _ X
      ⟨h0, ext0, vs0, cnf_ptr, cnfBytes, j,
        ArrSet h0 (ArrayFieldTag.all.filter (· ∉ preprocessArrs)) vs0 ⋆ Pad ⋆
          region work_ptr (alignPad work_ptr) ⋆ wasmOptFrame vmCtx memBase memLen memCap R,
        rfl, hfit_cnf, hj, hdrop ▸ hph0, hcv0, hdcur0, hlvl0, hte0, hpr0, halen0, hoom0,
        hprob0, hinc0, hvals0, hwvec0, hm60, hb0, arrLensOk_subset (by decide) hl0, hsp0,
        by unfold SearchPrepMem at hm_pb ⊢; framecalc using hm_pb,
        fun pb h1 ext1 vs1 m1 hm61 hce1 hb1 hl1 hpb hfl1 hoom1 hprob1 h20_1 h1_1 hunit_1
          hm1 => ?_⟩)
  have hcomp1 : CompactCfgCompat h0 h1 := .of_cfgEq hce1
  obtain ⟨heq_in1, hl1', hm1_all⟩ := prepAll_merge
    (hp := work_ptr + BitVec.ofNat 64 (alignPad work_ptr) + BitVec.ofNat 64 fullM6ExtBytes)
    (ext' := ext1) (m' := m1) hcomp1 hl0 hl1
    (R := bytes cnf_ptr cnfBytes ⋆ Pad ⋆ region work_ptr (alignPad work_ptr) ⋆
      wasmOptFrame vmCtx memBase memLen memCap R)
    (by
      unfold SearchPrepMem at hm1 ⊢
      framecalc using hm1)
  rw [hcomp1.swpSchedRegion_eq] at hm1_all
  have hunit_force : vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen →
      pb = 20#64 := by
    rintro ⟨mv, nc, i0, _, _, _, _, hi0, hph_u, hu⟩
    have heq := Option.some.inj ((hdrop ▸ hph0).symm.trans hph_u)
    have hmv_eq : h0.d.mv.toNat = mv := congrArg Prod.fst heq
    have hnc_eq : h0.d.nc.toNat = nc := congrArg (fun x => x.2.1) heq
    have hrest_eq : cnfBytes.drop j = cnfBytes.drop i0 := congrArg (fun x => x.2.2) heq
    have htake : vs0.values.take (2 * h0.d.mv.toNat) =
        List.replicate (2 * h0.d.mv.toNat) 0#8 := by
      rw [hvals0, List.take_replicate]
      exact congrArg (List.replicate · 0#8) (Nat.min_eq_left (by have := hb0.bva_sum; omega))
    apply hunit_1
    rw [htake, hmv_eq, hnc_eq, hrest_eq]
    exact hu
  dsimp only
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · change (pb != 1#64) = true at hc
    have hne1 : pb ≠ 1#64 := bne_iff_ne.mp hc
    rw [wp_ret]; dsimp only [vals, Arg.val]
    have hpb' : pb = 0#64 ∨ pb = 10#64 ∨ pb = 20#64 := by
      rcases hpb with rfl | rfl | rfl
      · exact .inl rfl
      · exact absurd rfl hne1
      · exact .inr (.inr rfl)
    have hm_opt := restore_work_region_from_hdr (Pad := swpSchedRegion h0 ⋆ Pad)
      (m := m1) (R := wasmOptFrame vmCtx memBase memLen memCap R)
      hwlen hfit_w hmd0 hm61 hcomp1 hb1 hl1' (fun mb hmb => hreg mb (by framecalc using hmb))
      (by framecalc using hm1_all)
    refine hk_done.1 pb memLen m1 (Nat.le_refl _) hpb' h20_1 hunit_force
      (fun h10 => by
        exfalso
        rcases hpb with rfl | rfl | rfl
        · cases h10
        · exact absurd rfl hne1
        · cases h10)
      (wasmMemInv_unpack hcap0 (by framecalc using hm_opt))
  · change (pb != 1#64) = false at hc
    have heq1 : pb = 1#64 := bne_eq_false_iff_eq.mp hc
    have hno_unit : vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False :=
      fun huf => by
        have h20 := hunit_force huf
        rw [heq1] at h20
        exact absurd h20 (by decide)
    have hk_nu : (∀ r' memLen' m'',
        memLen.toNat ≤ memLen'.toNat →
        (r' = 0#64 ∨ r' = 10#64 ∨ r' = 20#64) →
        (r' = 20#64 → ∃ cnf, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
        (r' = 10#64 → ∃ cnf α, Ref.parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) →
        WasmMemInv (vmCtx != 0#64) vmCtx memBase memLen' memCap
          (fun hm => (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) hm) m'' →
        Q (r', ()) m'') ∧ True :=
      ⟨fun r' memLen' m'' hml' hr' h20' h10' hm'' =>
        hk_done.1 r' memLen' m'' hml' hr' h20' (fun huf => False.elim (hno_unit huf))
          h10' hm'', trivial⟩
    obtain ⟨cnf, hparse, hsp1, hlvl1⟩ := h1_1 heq1
    have hsp1' := searchSparseInv_congr_prep heq_in1 hsp1
    have hmv_eq : h1.d.mv = h0.d.mv := by simpa using congrArg FullHdrCfg.mv hce1
    exact wasmPostParse_wp hPrep hSearch hExtend hCheck hfit_cnf hfit_w hwlen hmd0 hb0
      hparse hmv_eq hcap0 hm61 hcomp1 hb1 hl1' hsp1' hlvl1 hreg
      (by framecalc using hm1_all)
      hk_nu.1 rfl

/-- FrameCalc WP soundness proof for `vibesat_solve_bytes_wasm` against
`Vibesat.Spec.Search.vibesatSolveBytesWasmSpec`. -/
public theorem vibesat_solve_bytes_wasm_wp (Γ : Env)
    (hInit : Γ.Has "kissat_init_workspace" initWorkspaceSpec)
    (hParseBody : Γ.Has "kissat_parse_dimacs_body" parseDimacsBodySpec)
    (hPrep : Γ.Has "vibesat_preprocess_m6" vibesatPreprocessSpec)
    (hSearch : Γ.Has "vibesat_search_m6" searchSpec)
    (hExtend : Γ.Has "kissat_extend" extendSpec)
    (hCheck : Γ.Has "kissat_check_model" kissatCheckModelSpec) :
    ∀ xs m Q X, vibesatSolveBytesWasmSpec xs m Q X →
      Func.wp Γ vibesat_solve_bytes_wasm_body xs m Q X := by
  rintro ⟨cnf_ptr, cnf_len, work_ptr, work_len, fuel, vmCtx, ⟨⟩⟩ m Q X
    ⟨cnfBytes, wlen, memBase, memLen, memCap, R, ⟨rfl, rfl, hfit_cnf, hfit_w⟩, hm_raw, hk⟩
  obtain ⟨hcap0, hm0⟩ := wasmMemInv_pack hm_raw
  dsimp only [solveBytesMem] at hm0
  have hret0 : (vibesatUnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → False) →
      Q (0#64, ()) m := fun hno =>
    hk 0#64 memLen m (Nat.le_refl _)
      ⟨.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => False.elim (hno h)⟩
      (wasmMemInv_unpack hcap0 (by dsimp only [solveBytesMem]; framecalc using hm0))
  have hwlen : wlen ≤ 2 ^ 64 := by omega
  have hw_lt : wlen < 2 ^ 64 := by omega
  have hc_lt : cnfBytes.length < 2 ^ 64 := by omega
  have hpad_lt : alignPad work_ptr < 8 := alignPad_lt8 work_ptr
  unfold Func.wp vibesat_solve_bytes_wasm_body
  dsimp only
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change (fuel == 0#64) = true at hc; rw [beq_iff_eq] at hc
    exact hret0 (fun ⟨_, _, _, _, _, hf, _⟩ => by rw [hc] at hf; simp at hf)
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change (cnf_ptr == 0#64) = true at hc; rw [beq_iff_eq] at hc
    exact hret0 (fun ⟨_, _, _, hc0, _⟩ => hc0 hc)
  rw [wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change (work_ptr == 0#64) = true at hc; rw [beq_iff_eq] at hc
    exact hret0 (fun ⟨_, _, _, _, hw0, _⟩ => hw0 hc)
  rw [wp_let_not_eq, wp_let_sub_eq, wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · exfalso
    change ((~~~0#64 - cnf_ptr).ult (BitVec.ofNat 64 cnfBytes.length)) = true at hc
    rw [BitVec.ult_iff_lt] at hc; revert hc; bv_omega
  rw [wp_let_not_eq, wp_let_sub_eq, wp_let_cmp_eq, wp_jnz]
  refine ⟨fun hc => ?_, fun _ => ?_⟩
  · exfalso
    change ((~~~0#64 - work_ptr).ult (BitVec.ofNat 64 wlen)) = true at hc
    rw [BitVec.ult_iff_lt] at hc; revert hc; bv_omega
  rw [wp_let_and_eq, wp_let_sub_eq, wp_let_and_eq, wp_let_add_eq, wp_let_cmp_eq, wp_jnz]
  dsimp only [vals, Arg.val, lift2, liftCmp, OpCode.ult, evalBits_ult_eq, Ty.hasFloat, ite_false]
  rw [align_pad_bv_eq work_ptr]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [wp_ret]; dsimp only [vals, Arg.val]
    change ((BitVec.ofNat 64 wlen).ult
      (BitVec.ofNat 64 (alignPad work_ptr) + 3456#64)) = true at hc
    rw [BitVec.ult_iff_lt] at hc
    have hlt : wlen < alignPad work_ptr + 3456 := by bv_omega
    exact hret0 (fun ⟨mv, _, _, _, _, _, hneed, _⟩ => by
      have hfx := fullFixedBytes_ge_1472 mv
      have hext : fullM6ExtBytes = 2304 := rfl
      omega)
  change ((BitVec.ofNat 64 wlen).ult
    (BitVec.ofNat 64 (alignPad work_ptr) + 3456#64)) = false at hc
  rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_lt] at hc
  have hge : alignPad work_ptr + 3456 ≤ wlen := by bv_omega
  have hm6 : m6HdrTotalBytes = 3456 := rfl
  have hfit_w' : alignPad work_ptr ≤ wlen := by omega
  rw [wp_let_add_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, lift2]
  rw [wp_let_sub_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, lift2]
  rw [wp_let_add_eq]
  dsimp only [Ty.hasFloat, ite_false, vals, Arg.val, lift2]
  let work_base := work_ptr + BitVec.ofNat 64 (alignPad work_ptr)
  let avail := BitVec.ofNat 64 wlen - BitVec.ofNat 64 (alignPad work_ptr)
  have hav_eq : avail.toNat = wlen - alignPad work_ptr := by
    dsimp only [avail]; bv_omega
  have hwb_fit : work_base.toNat + avail.toNat < 2 ^ 64 := by
    dsimp only [work_base]; bv_omega
  have hm_split : (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆
      (region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen memCap R)) m := by
    have hsp := region_split (a := work_ptr) (n1 := alignPad work_ptr)
      (n2 := wlen - alignPad work_ptr) (by omega)
    have heq : alignPad work_ptr + (wlen - alignPad work_ptr) = wlen := by omega
    rw [heq] at hsp
    rw [hsp, ← hav_eq] at hm0
    dsimp only [work_base]
    framecalc using hm0
  refine wp_call_of_spec _ _ (hInit
    (cnf_ptr, cnf_ptr + BitVec.ofNat 64 cnfBytes.length, work_base, avail, fuel, ()) m _ X
    ⟨cnfBytes, region work_ptr (alignPad work_ptr) ⋆
        wasmOptFrame vmCtx memBase memLen memCap R,
      rfl, hfit_cnf, hwb_fit, hm_split, ?_, ?_⟩)
  · intro m' hm' hfail
    rw [wp_let_cmp_eq, wp_jnz]
    refine ⟨fun _ => ?_, fun hc0 => by change (0#64 == 0#64) = false at hc0; simp at hc0⟩
    rw [wp_ret]; dsimp only [vals, Arg.val]
    have hm_reg : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
        wasmOptFrame vmCtx memBase memLen memCap R) m' := by
      have hr1 : ((region work_ptr (alignPad work_ptr) ⋆ region work_base avail.toNat) ⋆
          (bytes cnf_ptr cnfBytes ⋆ wasmOptFrame vmCtx memBase memLen memCap R)) m' := by
        framecalc using hm'
      rw [hav_eq] at hr1
      dsimp only [work_base] at hr1
      rw [region_merge_eq (by omega) hwlen] at hr1
      framecalc using hr1
    refine hk 0#64 memLen m' (Nat.le_refl _)
      ⟨.inl rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
        by
          rintro ⟨mv, nc, i0, _, _, _, hfit, _, hhdr, _⟩
          exfalso
          rw [hav_eq] at hfail
          rcases hfail with hsmall | hshort
          · have := fullFixedBytes_ge_1472 mv
            have hext : fullM6ExtBytes = 2304 := rfl
            have hal : alignPad work_ptr = (8 - work_ptr.toNat % 8) % 8 := rfl
            omega
          · have := hshort mv nc (cnfBytes.drop i0) hhdr
            have hext : fullM6ExtBytes = 2304 := rfl
            have hal : alignPad work_ptr = (8 - work_ptr.toNat % 8) % 8 := rfl
            omega⟩
      (wasmMemInv_unpack hcap0 (by dsimp only [solveBytesMem]; framecalc using hm_reg))
  intro h0 ext0 vs0 j rest Pad m' hp hne0 hm60 hb0 hmd0 hl0 hsp0 hph0 hj hdrop
    hcv0 hdcur0 halen0 hwlen0 hte0 hpr0 hlvl0 hfl0 hoom0 hinc0 hprob0 hvals0 hwvec0
    hreg_raw hm'
  have hreg : ∀ m_body,
      (region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes) 1152 ⋆
       region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr) +
        BitVec.ofNat 64 fullM6ExtBytes - 2304#64) 2304 ⋆
       ArrRegionSet h0 ArrayFieldTag.all ⋆ swpSchedRegion h0 ⋆ Pad) m_body →
      region (work_ptr + BitVec.ofNat 64 (alignPad work_ptr))
        (wlen - alignPad work_ptr) m_body := by
    intro m_body hbdy
    rw [← hav_eq]
    exact hreg_raw m_body hbdy
  dsimp only [hp, work_base] at hne0 hm60 hm' ⊢
  exact wasmAfterInit_wp hParseBody hPrep hSearch hExtend hCheck hfit_cnf hfit_w' hwlen hcap0
    hne0 hm60 hb0 hmd0 hl0 hsp0 hph0 hj hdrop hcv0 hdcur0 halen0 hte0 hpr0 hlvl0 hoom0 hinc0
    hprob0 hvals0 hwvec0 hreg (by framecalc using hm')
    (fun r' memLen' m'' hml' hr' h20' hunit' h10' hm'' =>
      hk r' memLen' m'' hml' ⟨hr', h20', h10', hunit'⟩ hm'') rfl

end LeanQbe.T.Examples.Vibesat.Proofs.Search
