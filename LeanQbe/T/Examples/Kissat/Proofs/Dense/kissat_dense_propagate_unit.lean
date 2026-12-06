/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_dense_propagate_unit
public import LeanQbe.T.Examples.Kissat.Spec.Limits.kissat_dec_clause_count
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_dense_propagate_unit`
(`Proofs.Dense.kissat_dense_propagate_unit`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private abbrev DpuRest : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos, .phases, .q_prev, .q_next,
   .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best]

private theorem dpu_idx_mul4 (p : BitVec 64) (hp : p.toNat < 2 ^ 61) :
    (p * 4#64).toNat / 4 = p.toNat := by
  rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dpu_idx_add_mul4 (p : BitVec 64) (k : Nat) (hp : p.toNat + k < 2 ^ 61) :
    ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k := by
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dpu_idx_add3_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hi := bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hi,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem dpu_mem_carve {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ ArrSet hL denseUnitArrs vsL ⋆ F hp hL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, arrSet_carve_denseUnit_scan] at hm
  simpa only [sep_assoc] using hm

private theorem dpu_mem_uncarve {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {hp : BitVec 64} {h hL : FullHdr} {vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hcfg : h.CfgEq hL)
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) m) :
    (Eq (hL.At hp) ⋆ ArrSet hL denseUnitArrs vsL ⋆ F hp hL ⋆ R) m := by
  rw [← ArrSet.congr_hdr hcfg, arrSet_carve_denseUnit_scan]
  simpa only [sep_assoc] using hm

private theorem dpu_slice_trans {F_cur : List (List Nat)} {h hL h1 : FullHdr}
    {vs vsL vs1 : ArrVals} {l p rem : Nat}
    (hfrL : DensePropFrame h hL vs vsL) (hfr1 : DensePropFrame h h1 vs vs1)
    (hs : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      l p rem) :
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
      l p rem := by
  have hrefs : arenaClauseRefs vs1.arena h.arena_len.toNat =
      arenaClauseRefs vsL.arena h.arena_len.toNat := by
    have h1 := hfr1.arena_refs; rw [hfr1.arena_len] at h1
    have h2 := hfrL.arena_refs; rw [hfrL.arena_len] at h2
    exact h1.trans h2.symm
  exact denseWatchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p)
    (Nat.le_refl _) (fun r hr => hrefs.symm ▸ hr) (fun _ _ => rfl) hs

private theorem dpu_conflict_exit {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {mC : Mem 64}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena) (hl0L : hL.cur_level = 0#64)
    (huns : (cnfOfClauses F_cur).Unsat)
    (hmC : (Eq ((hL.set_inconsistent 1#64).At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) mC)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    Q (false, ()) mC := by
  let hC := hL.set_inconsistent 1#64
  refine hQ false hC vsL mC { hfrL with hdr := { hfrL.hdr with cfg := hfrL.hdr.cfg } }
    { hbL with }
    (fun a ha => by rw [expectedArrLen_congr_hdr (h := hL) (h' := hC) rfl]; exact hlenL a ha)
    { hwL with inconsistent_sound := fun _ => huns } hndL hl0L (fun _ => hwL.ext_sound.2 huns) ?_
  rw [hF hp hL hC ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩] at hmC
  exact dpu_mem_uncarve hfrL.hdr.cfg hmC

private theorem dpu_mark_garb_step {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {cr : BitVec 32} {ag' : BitVec 64} {m' : Mem 64}
    {Goal : Mem 64 → Prop}
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena) (hl0L : hL.cur_level = 0#64)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hcr_lt : cr.toNat < vsL.arena.length)
    (hm' : (Eq ((hL.set_arena_garbage ag').At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena (vsL.arena.set cr.toNat (vsL.arena[cr.toNat]'hcr_lt |||
        0x00080000#32)) ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) m')
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals),
      DensePropFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 vs1 → ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.cur_level = 0#64 →
      (Eq (h1.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DpuRest vs1 ⋆ F hp h1 ⋆ R) m' →
      Goal m') :
    Goal m' := by
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have halen : hL.arena_len.toNat ≤ vsL.arena.length := by have := hbL.arena_len_le; omega
  obtain ⟨hrefs, hw1, hnd1, _⟩ :=
    coreWitnessInv_markGarb_level0 halen hwL hl0L hcr_mem ag' hL.num_irred
  have h1_eq : (hL.set_arena_garbage ag').set_num_irred hL.num_irred =
      hL.set_arena_garbage ag' := by
    cases hL; rfl
  rw [h1_eq] at hw1
  have hhdr : arenaHdr vsL.arena cr.toNat = vsL.arena[cr.toNat]'hcr_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hcr_lt, Option.getD_some]
  let h1 := hL.set_arena_garbage ag'
  let ar1 := vsL.arena.set cr.toNat (arenaHdr vsL.arena cr.toNat ||| 0x00080000#32)
  let vs1 := { vsL with arena := ar1 }
  refine hK h1 vs1
    ⟨{ hfrL.hdr with cfg := hfrL.hdr.cfg }, hfrL.arena_len, hfrL.wlen, hfrL.fuel,
      hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk, hrefs.trans hfrL.arena_refs,
      fun idx hi => by
        have hb := (arenaScanRefs_mem_bounds hcr_mem).2; rw [hfrL.arena_len] at hb
        exact (List.getElem?_set_ne (by omega)).trans (hfrL.arena_tail idx hi)⟩
    { hbL with } ?_ hw1 (hnd1 hndL) hl0L ?_
  · intro a ha
    cases a with
    | arena =>
      change (vsL.arena.set _ _).length = hL.arena_cap.toNat
      rw [List.length_set]; exact har_len
    | _ => exact hlenL _ ha
  · have hrest : ArrSet h DpuRest vs1 = ArrSet h DpuRest vsL :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    rw [hrest, ← hF hp hL h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
    simpa only [hhdr, h1, vs1, ar1] using hm'

private abbrev dpuSatScanAst (arenaPtr valuesPtr : BitVec 64) (cr sz : BitVec 32)
    (J : Cont [Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_1 : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_1.fst, Arg.var sz, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm 3, ()) } fun p =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_1.fst, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.var p_3.fst, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p.fst, ()) } fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var valuesPtr, Arg.var p.fst, ()) } fun p =>
            Expr.load i8 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) } fun p_4 =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                args := (Arg.var p_4.fst, Arg.var p.fst, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.jump (J, ()).fst (Arg.imm true, Arg.var p_1.fst, ()))
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_1.fst, Arg.imm 1, ()) } fun p =>
                Expr.jump Js.fst (Arg.var p.fst, ())))
            (Expr.jump (J, ()).fst (Arg.imm false, Arg.var p_1.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem dpu_sat_scan_wp (Γ : Env) (Q : Post [Ty.bool]) (X : XPost)
    (arenaPtr valuesPtr : BitVec 64) (cr sz : BitVec 32) (J : Cont [Ty.bool, i32])
    (ar : List (BitVec 32)) (vals : List (BitVec 8)) (R_scan : Mem 64 → Prop) (ml : Mem 64)
    (har_bd : ar.length < 2 ^ 61) (hbd_cr : cr.toNat + 3 + sz.toNat ≤ ar.length)
    (hlits_lt : ∀ (k : Nat) (hk : k < sz.toNat),
      (ar[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr)).toNat <
        vals.length)
    (hm_scan : (array (t := i8) valuesPtr vals ⋆ array (t := i32) arenaPtr ar ⋆ R_scan) ml)
    (hDone : ∀ xs mS, mS = ml → J xs mS) :
    wp Γ Q X (dpuSatScanAst arenaPtr valuesPtr cr sz J) ml := by
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  unfold dpuSatScanAst
  refine wp_loop_inv (ts := [i32]) (fun (kk, ()) m1 => m1 = ml ∧ kk.toNat ≤ sz.toNat)
    (fun (kk, ()) _ => sz.toNat - kk.toNat) ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, by change 0 ≤ sz.toNat; omega⟩
  · rintro _ ⟨kk, ⟨⟩⟩ m1 ⟨rfl, hkk_le⟩ hIn
    rw [Blocks.get_here]
    by_cases hkk_lt : kk.toNat < sz.toNat
    · have hkk_ar : cr.toNat + 3 + kk.toNat < ar.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt _) hbd_cr
      have hidx_k := dpu_idx_add3_zext_mul4 (cr.setWidth 64) kk (by omega)
      have hcl_bd := hlits_lt kk.toNat hkk_lt
      have hnk : (kk + 1#32).toNat = kk.toNat + 1 := by have := sz.isLt; bv_omega
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic =>
            change sz.toNat - (kk + 1#32).toNat < sz.toNat - kk.toNat
            rw [hnk]; omega
        · ftactic => exact ⟨rfl, by rw [show (kk + 1).toNat = kk.toNat + 1 from hnk]; omega⟩
    · sym =>
        fsteps_nogrp
        ftactic => rfl

private abbrev dpuMarkGarbBodyAst (hp arenaPtr : BitVec 64) (cr hdr0 sz : BitVec 32)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p_52 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_52.fst, Arg.imm 4, ()) }
    fun p_53 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.var p_53.fst, ()) }
    fun p_54 =>
  Expr.let_ { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var hdr0, Arg.imm 524288, ()) }
    fun p_55 =>
  Expr.store (Arg.var p_55.fst) (Arg.var p_54.fst)
    (Expr.let_
      { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 472, ()) }
      fun p_56 =>
    Expr.load i64 (Arg.var p_56.fst) fun ld =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 3, ()) }
      fun p_57 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var sz, ()) } fun p_58 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var p_57.fst, Arg.var p_58.fst, ()) } fun p_59 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 472, ()) }
      fun p_60 =>
    Expr.store (Arg.var p_59.fst) (Arg.var p_60.fst) k)

private abbrev dpuMarkGarbAst (hp arenaPtr : BitVec 64) (cr hdr0 sz : BitVec 32)
    (k : Expr Val Cont [.bool]) : Expr Val Cont [.bool] :=
  Expr.call (as := [i64, i32]) (bs := []) "kissat_dec_clause_count"
    (Arg.var hp, Arg.var hdr0, ()) fun (_ : Tup Val []) =>
  dpuMarkGarbBodyAst hp arenaPtr cr hdr0 sz k

private theorem dpu_hdrFrame_decClauseCountHdr (h : FullHdr) (hdr : BitVec 32) :
    DenseHdrFrame h (decClauseCountHdr h hdr) := by
  unfold decClauseCountHdr
  by_cases h1 : (hdr &&& 0x00080000#32) ≠ 0#32
  · simp [h1, DenseHdrFrame.refl]
  · by_cases h2 : (hdr &&& 0x00400000#32) ≠ 0#32
    · by_cases h3 : 0#64 < h.num_redundant
      · simp [h1, h2, h3, FullHdr.set_num_redundant]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, DenseHdrFrame.refl]
    · by_cases h3 : 0#64 < h.num_irred
      · simp [h1, h2, h3, FullHdr.set_num_irred]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp [h1, h2, h3, DenseHdrFrame.refl]

private theorem dpu_dec_clause_count_pres {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {hdr0 : BitVec 32} {mD : Mem 64}
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hl0L : hL.cur_level = 0#64)
    (hmD : (Eq ((decClauseCountHdr hL hdr0).At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) mD) :
    let hD := decClauseCountHdr hL hdr0
    DensePropFrame h hD vs vsL ∧ DenseHdrBounds hD ∧ ArrLensOk hD denseUnitArrs vsL ∧
    CoreWitnessInv F0 F_cur hD vsL ∧ hD.cur_level = 0#64 ∧ hD.arena_len = hL.arena_len ∧
    (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hD ⋆ R) mD := by
  intro hD
  have hhd := dpu_hdrFrame_decClauseCountHdr hL hdr0
  have hred : ∀ x, DensePropFrame h (hL.set_num_redundant x) vs vsL ∧
      DenseHdrBounds (hL.set_num_redundant x) ∧
      CoreWitnessInv F0 F_cur (hL.set_num_redundant x) vsL ∧
      (hL.set_num_redundant x).cur_level = 0#64 ∧
      (hL.set_num_redundant x).arena_len = hL.arena_len := fun x =>
    ⟨⟨hfrL.hdr.trans (by simp [FullHdr.set_num_redundant]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩),
      hfrL.arena_len, hfrL.wlen, hfrL.fuel, hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk,
      hfrL.arena_refs, hfrL.arena_tail⟩,
      { hbL with }, { hwL with ext_sound := hwL.ext_sound }, hl0L, rfl⟩
  have hirr : ∀ x, DensePropFrame h (hL.set_num_irred x) vs vsL ∧
      DenseHdrBounds (hL.set_num_irred x) ∧
      CoreWitnessInv F0 F_cur (hL.set_num_irred x) vsL ∧
      (hL.set_num_irred x).cur_level = 0#64 ∧
      (hL.set_num_irred x).arena_len = hL.arena_len := fun x =>
    ⟨⟨hfrL.hdr.trans (by simp [FullHdr.set_num_irred]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩),
      hfrL.arena_len, hfrL.wlen, hfrL.fuel, hfrL.dense_mode, hfrL.watch_vec, hfrL.watch_stk,
      hfrL.arena_refs, hfrL.arena_tail⟩,
      { hbL with }, { hwL with ext_sound := hwL.ext_sound }, hl0L, rfl⟩
  have ⟨hfrD, hbD, hwD, hl0D, halD⟩ : DensePropFrame h hD vs vsL ∧ DenseHdrBounds hD ∧
      CoreWitnessInv F0 F_cur hD vsL ∧ hD.cur_level = 0#64 ∧ hD.arena_len = hL.arena_len := by
    dsimp only [hD, decClauseCountHdr]
    repeat' split
    all_goals first | exact ⟨hfrL, hbL, hwL, hl0L, rfl⟩ | exact hred _ | exact hirr _
  have hlenD : ArrLensOk hD denseUnitArrs vsL := fun a ha => by
    rw [expectedArrLen_congr_hdr (h := hL) (h' := hD) hhd.cfg]
    exact hlenL a ha
  refine ⟨hfrD, hbD, hlenD, hwD, hl0D, halD, ?_⟩
  dsimp only [hD] at hmD ⊢; rw [← hF hp hL hD hhd]; exact hmD

private theorem dpu_mark_garb_body_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (Q : Post [.bool]) (X : XPost) (hp : BitVec 64) (h hD : FullHdr)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsL : ArrVals) (R : Mem 64 → Prop)
    (cr hdr0 sz : BitVec 32) (hcr_ar : cr.toNat < vsL.arena.length)
    (hhdr0 : hdr0 = vsL.arena[cr.toNat]'hcr_ar)
    (k : Expr Val Cont [.bool]) (mD : Mem 64)
    (hfrD : DensePropFrame h hD vs vsL) (hbD : DenseHdrBounds hD)
    (hlenD : ArrLensOk hD denseUnitArrs vsL) (hwD : CoreWitnessInv F0 F_cur hD vsL)
    (hndD : ArenaVarsNodup hD.arena_len.toNat vsL.arena) (hl0D : hD.cur_level = 0#64)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hD.arena_len.toNat)
    (hmD : (Eq (hD.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hD ⋆ R) mD)
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      DensePropFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 vs1 → ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.cur_level = 0#64 →
      (Eq (h1.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DpuRest vs1 ⋆ F hp h1 ⋆ R) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (dpuMarkGarbBodyAst hp h.arena cr hdr0 sz k) mD := by
  have hacD : hD.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrD.hdr.cfg
  have har_len : vsL.arena.length = hD.arena_cap.toNat := hlenD .arena (by decide)
  have hac0 := hbD.arena_cap_lt; unfold dimacsBound at hac0
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  have hidx_cr := dpu_idx_mul4 (cr.setWidth 64) (by omega)
  unfold dpuMarkGarbBodyAst
  sym =>
    fsteps_nogrp
    ftactic =>
      refine dpu_mark_garb_step (hp := hp) (R := R) hF hfrD hbD hlenD hwD hndD hl0D
        hcr_mem hcr_ar (ag' := hD.arena_garbage + 3#64 + sz.setWidth 64)
        (by rw [← hhdr0]; framecalc) ?_
      intro h1 vs1 hfr1 hb1 hlen1 hw1 hnd1 hl01 hm1
      exact hK h1 vs1 _ hfr1 hb1 hlen1 hw1 hnd1 hl01 hm1

private theorem dpu_mark_garb_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp : BitVec 64) (h hL : FullHdr)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsL : ArrVals) (R : Mem 64 → Prop)
    (cr sz : BitVec 32) (hcr_ar : cr.toNat < vsL.arena.length)
    (k : Expr Val Cont [.bool]) (ml : Mem 64)
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena) (hl0L : hL.cur_level = 0#64)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hmL : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) ml)
    (hK : ∀ (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      DensePropFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 vs1 → ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.cur_level = 0#64 →
      (Eq (h1.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DpuRest vs1 ⋆ F hp h1 ⋆ R) m1 →
      wp Γ Q X k m1) :
    wp Γ Q X (dpuMarkGarbAst hp h.arena cr (vsL.arena[cr.toNat]'hcr_ar) sz k) ml := by
  have hm_pre : (Eq (hL.At hp) ⋆ (array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R)) ml := by
    framecalc
  unfold dpuMarkGarbAst
  refine wp_call_of_spec _ _ (hDec _ ml _ X ?_)
  dsimp only [decClauseCountSpec, vals, Arg.val]
  refine ⟨hL, _, hm_pre, fun mD hmD => ?_⟩
  have hmD1 : (Eq ((decClauseCountHdr hL (vsL.arena[cr.toNat]'hcr_ar)).At hp) ⋆
      array (t := i8) h.values vsL.values ⋆ array (t := i32) h.watch_vec vsL.watch_vec ⋆
      array (t := i32) h.watch_stk vsL.watch_stk ⋆ array (t := i32) h.arena vsL.arena ⋆
      ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) mD := by
    framecalc
  obtain ⟨hfrD, hbD, hlenD, hwD, hl0D, halD, hmD'⟩ :=
    dpu_dec_clause_count_pres hF hfrL hbL hlenL hwL hl0L hmD1
  exact dpu_mark_garb_body_wp Γ F hF Q X hp h _ F0 F_cur vs vsL R cr
    (vsL.arena[cr.toNat]'hcr_ar) sz hcr_ar rfl k mD hfrD hbD hlenD hwD
    (by rw [halD]; exact hndL) hl0D (by rw [halD]; exact hcr_mem) hmD' hK

private abbrev dpuLoop2Ast (hp : BitVec 64) (h : FullHdr) (off2 end2 : BitVec 64) :
    Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (_ : Tup Cont [[i64]]) =>
      Blocks.cons (fun (_ : Tup Val [i64]) => Expr.ret (Arg.imm true, ())) Blocks.nil)
    fun (Js : Tup Cont [[i64]]) =>
    Expr.group
      (fun (Js_1 : Tup Cont [[i64]]) =>
        Blocks.cons
          (fun (p : Tup Val [i64]) =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var p.fst, Arg.var end2, ()) } fun p_1 =>
            Expr.jnz (Arg.var p_1.fst)
              (Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var h.watch_stk, Arg.var p_2.fst, ()) } fun p_3 =>
              Expr.load i32 (Arg.var p_3.fst) fun ld =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_4 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                  args := (Arg.var p_4.fst, Arg.imm 0, ()) } fun p_5 =>
              Expr.jnz (Arg.var p_5.fst) (Expr.jump Js_1.fst (Arg.var p.fst, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                    args := (Arg.var p.fst, Arg.var end2, ()) } fun p_6 =>
                Expr.jnz (Arg.var p_6.fst) (Expr.jump Js.fst (Arg.var p.fst, ()))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p.fst, Arg.imm 4, ()) } fun p_7 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h.watch_stk, Arg.var p_7.fst, ()) } fun p_8 =>
                  Expr.load i32 (Arg.var p_8.fst) fun cr =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                  Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p_9 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_9.fst, Arg.imm 4, ()) } fun p_10 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var h.arena, Arg.var p_10.fst, ()) } fun p_11 =>
                  Expr.load i32 (Arg.var p_11.fst) fun hdr =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.and i32,
                      args := (Arg.var hdr, Arg.imm 524288, ()) } fun p_12 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                      args := (Arg.var p_12.fst, Arg.imm 0, ()) } fun p_13 =>
                  Expr.jnz (Arg.var p_13.fst) (Expr.jump Js_1.fst (Arg.var p.fst, ()))
                    (Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var cr, ()) } fun p_14 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_14.fst, Arg.imm 2, ()) } fun p_15 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_15.fst, Arg.imm 4, ()) } fun p_16 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var h.arena, Arg.var p_16.fst, ()) } fun p_17 =>
                    Expr.load i32 (Arg.var p_17.fst) fun sz =>
                    Expr.group
                      (fun (_ : Tup Cont [[Ty.bool, i32]]) =>
                        Blocks.cons
                          (fun (p_1 : Tup Val [Ty.bool, i32]) =>
                            Expr.group
                              (fun (_ : Tup Cont [[]]) =>
                                Blocks.cons
                                  (fun (_ : Tup Val []) => Expr.jump Js_1.fst (Arg.var p.fst, ()))
                                  Blocks.nil)
                              fun (Js_m : Tup Cont [[]]) =>
                              Expr.jnz (Arg.var p_1.fst)
                                (dpuMarkGarbAst hp h.arena cr hdr sz (Expr.jump Js_m.fst ()))
                                (Expr.jump Js_m.fst ()))
                          Blocks.nil)
                      fun (Js_sat : Tup Cont [[Ty.bool, i32]]) =>
                      dpuSatScanAst h.arena h.values cr sz Js_sat.fst))))
              (Expr.jump Js.fst (Arg.var p.fst, ())))
          Blocks.nil)
      fun Js_1 => Expr.jump Js_1.fst (Arg.var off2, ())

private theorem dpu_loop2_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [Ty.bool]) (X : XPost) (hp : BitVec 64) (lit : BitVec 32)
    (h hM : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsM : ArrVals)
    (R : Mem 64 → Prop) (off2 end2 : BitVec 64) (mMid : Mem 64)
    (hb0 : DenseHdrBounds h) (hlen0 : ArrLensOk h denseUnitArrs vs) (hdm0 : h.dense_mode ≠ 0#64)
    (hlit_lt : lit.toNat < 2 * h.cur_vars.toNat)
    (hoff2_eq : off2.toNat = watchOff vs.watch_vec lit.toNat)
    (hend2_eq : end2.toNat = off2.toNat + watchSize vs.watch_vec lit.toNat)
    (hend2_le : end2.toNat ≤ h.wlen.toNat)
    (hfrM : DensePropFrame h hM vs vsM) (hbM : DenseHdrBounds hM)
    (hlenM : ArrLensOk hM denseUnitArrs vsM) (hwM : CoreWitnessInv F0 F_cur hM vsM)
    (hndM : ArenaVarsNodup hM.arena_len.toNat vsM.arena) (hl0M : hM.cur_level = 0#64)
    (hmM : (Eq (hM.At hp) ⋆ array (t := i8) h.values vsM.values ⋆
      array (t := i32) h.watch_vec vsM.watch_vec ⋆ array (t := i32) h.watch_stk vsM.watch_stk ⋆
      array (t := i32) h.arena vsM.arena ⋆ ArrSet h DpuRest vsM ⋆ F hp hM ⋆ R) mMid)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dpuLoop2Ast hp h off2 end2) mMid := by
  have hmv0 := hb0.max_vars_lt; have hac0 := hb0.arena_cap_lt; have hwc0 := hb0.wcap_lt
  have hcv0 := hb0.cur_vars_le; have hal0 := hb0.arena_len_le; have hwl0 := hb0.wlen_le
  unfold dimacsBound at hmv0 hac0 hwc0
  have hwstk0_len : vs.watch_stk.length = h.wcap.toNat := hlen0 .watch_stk (by decide)
  let StateOk : FullHdr → ArrVals → Mem 64 → Prop := fun hS vsS mS =>
    DensePropFrame h hS vs vsS ∧ DenseHdrBounds hS ∧ ArrLensOk hS denseUnitArrs vsS ∧
    CoreWitnessInv F0 F_cur hS vsS ∧ ArenaVarsNodup hS.arena_len.toNat vsS.arena ∧
    hS.cur_level = 0#64 ∧
    (Eq (hS.At hp) ⋆ array (t := i8) h.values vsS.values ⋆
      array (t := i32) h.watch_vec vsS.watch_vec ⋆ array (t := i32) h.watch_stk vsS.watch_stk ⋆
      array (t := i32) h.arena vsS.arena ⋆ ArrSet h DpuRest vsS ⋆ F hp hS ⋆ R) mS
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv2 : St → Mem 64 → Prop := fun (p, hL, vsL) ml =>
    p.toNat ≤ end2.toNat ∧ StateOk hL vsL ml ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      lit.toNat p.toNat (end2.toNat - p.toNat)
  unfold dpuLoop2Ast
  refine wp_join_group (ts := [i64]) (fun _ mE => ∃ hE vsE, StateOk hE vsE mE) ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ mE ⟨hE, vsE, hfrE, hbE, hlenE, hwE, hndE, hl0E, hmE⟩
    rw [Blocks.get_here]
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hQ true hE vsE mE hfrE hbE hlenE hwE hndE hl0E (fun hf => by cases hf)
          (dpu_mem_uncarve hfrE.hdr.cfg hmE)
  · intro _ hExit2
    refine wp_while_state1 (α := St) (fun st => st.1)
      (fun st => end2.toNat - st.1.toNat) Inv2 ?_ ?_
    · intro _ hLoop2
      sym =>
        fsteps_nogrp
        ftactic =>
          have hdwM : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat
              h.wlen.toNat vsM.arena vs.watch_vec vs.watch_stk := by
            have hm := hwM.watches; unfold ModeWatchesInv at hm
            rw [hfrM.hdr.cur_vars, hfrM.arena_len, hfrM.wlen, hfrM.dense_mode,
              hfrM.watch_vec, hfrM.watch_stk] at hm
            simpa [hdm0] using hm
          refine hLoop2 (off2, hM, vsM) mMid
            ⟨by omega, ⟨hfrM, hbM, hlenM, hwM, hndM, hl0M, hmM⟩, ?_⟩
          exact denseSlice_congr hoff2_eq.symm (by omega) (hdwM.slices lit.toNat hlit_lt)
    · rintro _ ⟨p, hL, vsL⟩ ml
        ⟨hp_le, ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩, hsliceL⟩ hLoop2
      clear hmM
      have hcvL : hL.cur_vars = h.cur_vars := hfrL.hdr.cur_vars
      have halL : hL.arena_len = h.arena_len := hfrL.arena_len
      have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrL.hdr.cfg
      have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg
      have hvalsL_len : vsL.values.length = 2 * h.max_vars.toNat := by
        rw [← hmvL]; exact hlenL .values (by decide)
      have harL_len : vsL.arena.length = h.arena_cap.toNat := by
        rw [← hacL]; exact hlenL .arena (by decide)
      have hwstkL_eq : vsL.watch_stk = vs.watch_stk := hfrL.watch_stk
      rw [Blocks.get_here]
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hp_lt : p.toNat < end2.toNat := by assumption
            have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
            have hidx_p := dpu_idx_mul4 p (by omega)
            let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
            have hw0_at : vs.watch_stk[p.toNat]? = some w0 := by
              rw [← hwstkL_eq, List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
            obtain ⟨_, _, _, hslice1⟩ :=
              denseSlice_step_bin hsliceL (by omega) hw0_at (by assumption)
            have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hlt1 : end2.toNat - (p + 1#64).toNat < end2.toNat - p.toNat := by omega
            exact hLoop2 (p + 1#64, hL, vsL) ml hlt1
              ⟨by omega, ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩,
                denseSlice_congr hp1_eq.symm (by omega) hslice1⟩
        · ftactic => exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩
        · ftactic =>
            have hp_lt : p.toNat < end2.toNat := by assumption
            have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
            have hidx_p := dpu_idx_mul4 p (by omega)
            let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
            have hw0_at : vs.watch_stk[p.toNat]? = some w0 := by
              rw [← hwstkL_eq, List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
            obtain ⟨cr, h2rem, hp1_at, _, _, hcr_mem, hslice2⟩ :=
              denseSlice_step_occ hsliceL (by omega) hw0_at (by assumption)
            have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
              rw [BitVec.toNat_add, BitVec.toNat_add,
                show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hlt2 : end2.toNat - (p + 1#64 + 1#64).toNat < end2.toNat - p.toNat := by omega
            have hidx_p1 := dpu_idx_add_mul4 p 1 (by omega)
            have hp1_stk : p.toNat + 1 < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
            have hcr_eq : vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'(by
                rw [hidx_p1]; exact hp1_stk) = cr := by
              rw [← hwstkL_eq, List.getElem?_eq_getElem hp1_stk] at hp1_at
              simp only [Option.some.injEq] at hp1_at; simpa only [hidx_p1] using hp1_at
            have hcr_wf := hwL.arena.refs_wf cr.toNat (by rw [halL]; exact hcr_mem)
            rw [halL] at hcr_wf
            have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
            have hidx_cr := dpu_idx_mul4 (cr.setWidth 64) (by omega)
            have hidx_cr2 := dpu_idx_add_mul4 (cr.setWidth 64) 2 (by omega)
            have hcr_ar : cr.toNat < vsL.arena.length := by omega
            have hcr2_ar : cr.toNat + 2 < vsL.arena.length := by omega
            have hslice2' : DenseWatchSliceOk F_cur h.cur_vars.toNat
                h.arena_len.toNat vsL.arena vs.watch_stk lit.toNat
                (p + 1#64 + 1#64).toNat (end2.toNat - (p + 1#64 + 1#64).toNat) :=
              denseSlice_congr hp2_eq.symm (by omega) hslice2
            have hskip2 : Inv2 (p + 1#64 + 1#64, hL, vsL) ml :=
              ⟨by omega, ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩, hslice2'⟩
            sym =>
              fsteps_nogrp
              · ftactic => exact hLoop2 (p + 1#64 + 1#64, hL, vsL) ml hlt2 hskip2
              · ftactic =>
                  have hng : arenaClauseGarb vsL.arena cr.toNat = false := by
                    have hg0 : (vsL.arena[cr.toNat]'hcr_ar &&& 0x00080000#32) = 0#32 := by
                      have : (vsL.arena[(vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'
                          (by rw [hidx_p1]; exact hp1_stk)).toNat]'
                          (by rw [hcr_eq]; exact hcr_ar) &&& 0x00080000#32) = 0#32 := by assumption
                      simpa only [hcr_eq] using this
                    unfold arenaClauseGarb arenaHdr
                    rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some, bne_eq_false_iff_eq]
                    exact hg0
                  let sz := vsL.arena[((cr.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
                    rw [hidx_cr2, hcr_n]; exact hcr2_ar)
                  have hsz_eq : sz.toNat = arenaClauseSize vsL.arena cr.toNat := by
                    dsimp only [sz]; unfold arenaClauseSize
                    rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
                    simp only [hidx_cr2, hcr_n]
                  have hbd_cr : cr.toNat + 3 + sz.toNat ≤ vsL.arena.length := by omega
                  have hlits_lt : ∀ (k : Nat) (hk : k < sz.toNat),
                      (vsL.arena[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le
                        (Nat.add_lt_add_left hk _) hbd_cr)).toNat <
                        vsL.values.length := fun k hk => by
                    have hkr : cr.toNat + 3 + k < vsL.arena.length :=
                      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr
                    have hm := (arenaClauseLits_mem_iff
                      (by rw [← hsz_eq]; exact hbd_cr)).mpr
                      ⟨k, by rw [← hsz_eq]; exact hk, by
                        rw [List.getElem?_eq_getElem hkr, Option.getD_some]⟩
                    have hl := hwL.arena.lits_lt cr.toNat (by rw [halL]; exact hcr_mem) hng _ hm
                    rw [hcvL] at hl; omega
                  refine wp_join_group (ts := [Ty.bool, i32]) (fun _ mS => mS = ml) ?_ ?_
                  · rintro _ ⟨sat, _, ⟨⟩⟩ mS rfl
                    rw [Blocks.get_here]
                    refine wp_join_group (ts := [])
                      (fun _ mN => ∃ h1 vs1, Inv2 (p + 1#64 + 1#64, h1, vs1) mN) ?_ ?_
                    · rintro _ ⟨⟩ mN ⟨h1, vs1, hinv1⟩
                      rw [Blocks.get_here]
                      exact hLoop2 (p + 1#64 + 1#64, h1, vs1) mN hlt2 hinv1
                    · intro _ hJ2
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            simp only [hcr_eq]
                            refine dpu_mark_garb_wp Γ F hF hDec Q X hp h hL F0 F_cur vs vsL R cr sz
                              hcr_ar _ mS hfrL hbL hlenL hwL hndL hl0L
                              (by rw [halL]; exact hcr_mem) hmL ?_
                            intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hl01 hm1
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                exact ⟨h1, vs1, by omega, ⟨hfr1, hb1, hlen1, hw1, hnd1, hl01, hm1⟩,
                                  dpu_slice_trans hfrL hfr1 hslice2'⟩
                        · ftactic => exact ⟨hL, vsL, hskip2⟩
                  · intro J2 hSatDone
                    simp only [hcr_eq]
                    exact dpu_sat_scan_wp Γ Q X h.arena h.values cr sz J2
                      vsL.arena vsL.values _ ml (by omega) hbd_cr hlits_lt
                      (by framecalc) hSatDone
        · ftactic => exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩

private theorem dpu_assign_pre {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {vs vsL : ArrVals} {R : Mem 64 → Prop} {m : Mem 64} {u : BitVec 32}
    {Q : Tup Val [.bool] → Mem 64 → Prop}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena) (hl0L : hL.cur_level = 0#64)
    (hdmL : hL.dense_mode ≠ 0#64) (hu_lt : u.toNat < 2 * hL.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [u.toNat]))
    (hm : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) m)
    (hK : ∀ (ok : Bool) (h1 : FullHdr) (vs1 : ArrVals) (m1 : Mem 64),
      DensePropFrame h h1 vs vs1 → DenseHdrBounds h1 → ArrLensOk h1 denseUnitArrs vs1 →
      CoreWitnessInv F0 F_cur h1 vs1 → ArenaVarsNodup h1.arena_len.toNat vs1.arena →
      h1.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h1.At hp) ⋆ array (t := i8) h.values vs1.values ⋆
        array (t := i32) h.watch_vec vs1.watch_vec ⋆ array (t := i32) h.watch_stk vs1.watch_stk ⋆
        array (t := i32) h.arena vs1.arena ⋆ ArrSet h DpuRest vs1 ⋆ F hp h1 ⋆ R) m1 →
      Q (ok, ()) m1) :
    assignUnitSpecWith F (hp, u, ()) m Q X := by
  refine ⟨hL, F0, F_cur, vsL, R, hbL, hlenL, hwL, hl0L, hdmL, hu_lt, hent,
    dpu_mem_uncarve hfrL.hdr.cfg hm, ?_⟩
  intro ok h1 vs1 m1 hfr1 hb1 hlen1 hw1 hl01 har1 hnok1 hm1
  have hfr01 := DensePropFrame.trans hfrL hfr1
  have hnd1 : ArenaVarsNodup h1.arena_len.toNat vs1.arena := by
    rw [hfr1.arena_len, har1]; exact hndL
  exact hK ok h1 vs1 m1 hfr01 hb1 hlen1 hw1 hnd1 hl01 (fun hf => (hnok1 hf).1)
    (dpu_mem_carve hfr01.hdr.cfg hm1)

private abbrev DpuScanInv (cv cr csz : Nat) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (sat : Bool) (nf u ii : BitVec 32) : Prop :=
  ii.toNat ≤ csz ∧ nf.toNat ≤ 1 ∧
  (sat = false → nf.toNat = 0 → ∀ k < ii.toNat,
    vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) ∧
  (sat = false → nf.toNat = 1 →
    u.toNat < 2 * cv ∧ vals[u.toNat]?.getD 0#8 = 0#8 ∧
    ∀ k < ii.toNat, (ar[cr + 3 + k]?.getD 0#32).toNat ≠ u.toNat →
      vals[(ar[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8)

private theorem dpu_all_false_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {cr : Nat}
    (hwL : CoreWitnessInv F0 F_cur hL vsL) (hl0 : hL.cur_level = 0#64)
    (hcr_mem : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr = false)
    (hbd : cr + 3 + arenaClauseSize vsL.arena cr ≤ vsL.arena.length)
    (hall : ∀ k < arenaClauseSize vsL.arena cr,
      vsL.values[(vsL.arena[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).Unsat :=
  dense_clause_all_false_unsat (hwL.toLevel0 hl0) (hwL.arena.entails cr hcr_mem hng)
    (hwL.arena.lits_lt cr hcr_mem hng) fun l hl => by
      obtain ⟨k, hk, heq⟩ := (arenaClauseLits_mem_iff hbd).mp hl
      rw [← heq]; exact hall k hk

private theorem dpu_one_unass_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hL : FullHdr} {vsL : ArrVals} {cr u : Nat}
    (hwL : CoreWitnessInv F0 F_cur hL vsL) (hl0 : hL.cur_level = 0#64)
    (hcr_mem : cr ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr = false)
    (hbd : cr + 3 + arenaClauseSize vsL.arena cr ≤ vsL.arena.length)
    (hoth : ∀ k < arenaClauseSize vsL.arena cr,
      (vsL.arena[cr + 3 + k]?.getD 0#32).toNat ≠ u →
      vsL.values[(vsL.arena[cr + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [u]) :=
  dense_clause_one_unass_entails (hwL.toLevel0 hl0) (hwL.arena.entails cr hcr_mem hng)
    (hwL.arena.lits_lt cr hcr_mem hng) fun l hl hne => by
      obtain ⟨k, hk, heq⟩ := (arenaClauseLits_mem_iff hbd).mp hl
      rw [← heq] at hne ⊢; exact hoth k hk hne

private theorem dpu_scan_step_zero {cv cr csz : Nat} {ar : List (BitVec 32)}
    {vals : List (BitVec 8)}
    {nf u ii cl : BitVec 32}
    (hinv : DpuScanInv cv cr csz ar vals false nf u ii)
    (hii_lt : ii.toNat < csz) (hni : (ii + 1).toNat = ii.toNat + 1)
    (hnf_le1 : ¬ 1 < (nf + 1).toNat)
    (hcl_eq : ar[cr + 3 + ii.toNat]?.getD 0#32 = cl)
    (hcl_lt : cl.toNat < 2 * cv) (hcl0 : vals[cl.toNat]?.getD 0#8 = 0#8) :
    DpuScanInv cv cr csz ar vals false (nf + 1) cl (ii + 1) := by
  have hnf_le := hinv.2.1
  have hnf1 : (nf + 1).toNat = nf.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hnf_z : nf.toNat = 0 := by omega
  refine ⟨by rw [hni]; omega, by omega, fun _ h0 => by omega,
    fun _ _ => ⟨hcl_lt, hcl0, fun k hk hne => ?_⟩⟩
  by_cases hki : k < ii.toNat
  · exact hinv.2.2.1 rfl hnf_z k hki
  · have hke : k = ii.toNat := by rw [hni] at hk; omega
    subst hke; rw [hcl_eq] at hne; exact absurd rfl hne

private theorem dpu_scan_step_neg {cv cr csz : Nat} {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {nf u ii cl : BitVec 32}
    (hinv : DpuScanInv cv cr csz ar vals false nf u ii)
    (hii_lt : ii.toNat < csz) (hni : (ii + 1).toNat = ii.toNat + 1)
    (hcl_eq : ar[cr + 3 + ii.toNat]?.getD 0#32 = cl)
    (hcl_neg : vals[cl.toNat]?.getD 0#8 = 0xFF#8) :
    DpuScanInv cv cr csz ar vals false nf u (ii + 1) := by
  refine ⟨by rw [hni]; omega, hinv.2.1, fun _ h0 k hk => ?_, fun _ h1 => ?_⟩
  · by_cases hki : k < ii.toNat
    · exact hinv.2.2.1 rfl h0 k hki
    · have hke : k = ii.toNat := by rw [hni] at hk; omega
      subst hke; rw [hcl_eq]; exact hcl_neg
  · obtain ⟨hu, hvu, hoth⟩ := hinv.2.2.2 rfl h1
    refine ⟨hu, hvu, fun k hk hne => ?_⟩
    by_cases hki : k < ii.toNat
    · exact hoth k hki hne
    · have hke : k = ii.toNat := by rw [hni] at hk; omega
      subst hke; rw [hcl_eq]; exact hcl_neg

private abbrev dpuScan1Ast (arenaPtr valuesPtr : BitVec 64) (cr sz : BitVec 32)
    (J : Cont [Ty.bool, i32, i32, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Js : Tup Cont [[i32, i32, i32]]) =>
      Blocks.cons
        (fun (p_1 : Tup Val [i32, i32, i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_1.snd.snd.fst, Arg.var sz, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var cr, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm 3, ()) } fun p =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64,
                args := (Arg.var p_1.snd.snd.fst, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.var p_3.fst, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p.fst, ()) } fun p =>
            Expr.load i32 (Arg.var p.fst) fun ld =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var valuesPtr, Arg.var p.fst, ()) } fun p =>
            Expr.load i8 (Arg.var p.fst) fun ld_1 =>
            Expr.let_
              { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_1, ()) } fun p_4 =>
            Expr.let_
              { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                args := (Arg.var p_4.fst, Arg.var p.fst, ()) } fun p =>
            Expr.jnz (Arg.var p.fst)
              (Expr.jump (J, ()).fst
                (Arg.imm true, Arg.var p_1.fst, Arg.var p_1.snd.fst, Arg.var p_1.snd.snd.fst, ()))
              (Expr.group
                (fun (_ : Tup Cont [[i32, i32]]) =>
                  Blocks.cons
                    (fun (p : Tup Val [i32, i32]) =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_1.snd.snd.fst, Arg.imm 1, ()) } fun p_5 =>
                      Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_5.fst, ()))
                    Blocks.nil)
                fun (Js_2 : Tup Cont [[i32, i32]]) =>
                Expr.let_
                  { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p =>
                Expr.let_
                  { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld_1, ()) } fun p_5 =>
                Expr.let_
                  { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p.fst, ()) } fun p =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                    args := (Arg.var p_5.fst, Arg.var p.fst, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p_1.fst, Arg.imm 1, ()) } fun p =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .ugt i32 Ty.bool rfl,
                      args := (Arg.var p.fst, Arg.imm 1, ()) } fun p_6 =>
                  Expr.jnz (Arg.var p_6.fst)
                    (Expr.jump (J, ()).fst
                      (Arg.imm false, Arg.var p.fst, Arg.var p_1.snd.fst,
                        Arg.var p_1.snd.snd.fst, ()))
                    (Expr.jump Js_2.fst (Arg.var p.fst, Arg.var ld, ())))
                  (Expr.jump Js_2.fst (Arg.var p_1.fst, Arg.var p_1.snd.fst, ()))))
            (Expr.jump (J, ()).fst
              (Arg.imm false, Arg.var p_1.fst, Arg.var p_1.snd.fst, Arg.var p_1.snd.snd.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, Arg.imm 0, ())

private theorem dpu_scan1_wp (Γ : Env) (Q : Post [Ty.bool]) (X : XPost)
    (arenaPtr valuesPtr : BitVec 64) (cr sz : BitVec 32)
    (J : Cont [Ty.bool, i32, i32, i32]) (cv : Nat) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (R_scan : Mem 64 → Prop) (ml : Mem 64)
    (hvals_le : 2 * cv ≤ vals.length) (har_bd : ar.length < 2 ^ 61)
    (hbd_cr : cr.toNat + 3 + sz.toNat ≤ ar.length)
    (hlits_lt : ∀ (k : Nat) (hk : k < sz.toNat),
      (ar[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr)).toNat < 2 * cv)
    (hdom : ∀ l < 2 * cv,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hm_scan : (array (t := i8) valuesPtr vals ⋆ array (t := i32) arenaPtr ar ⋆ R_scan) ml)
    (hScanDone : ∀ xs mS,
      (match xs with
      | (sat, nf, u, _, ()) => mS = ml ∧
        (sat = false → nf.toNat ≤ 1 → DpuScanInv cv cr.toNat sz.toNat ar vals sat nf u sz)) →
      J xs mS) :
    wp Γ Q X (dpuScan1Ast arenaPtr valuesPtr cr sz J) ml := by
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  unfold dpuScan1Ast
  refine wp_loop_inv (ts := [i32, i32, i32])
    (fun (nf, u, kk, ()) m1 => m1 = ml ∧ DpuScanInv cv cr.toNat sz.toNat ar vals false nf u kk)
    (fun (_, _, kk, ()) _ => sz.toNat - kk.toNat) ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨rfl, by change 0 ≤ sz.toNat; omega, by change 0 ≤ 1; omega,
          fun _ _ k hk => by omega, fun _ h1 => by cases h1⟩
  · rintro _ ⟨nf, u, kk, ⟨⟩⟩ m1 ⟨rfl, hinv⟩ hIn
    rw [Blocks.get_here]
    by_cases hkk_lt : kk.toNat < sz.toNat
    · have hkk_ar : cr.toNat + 3 + kk.toNat < ar.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt _) hbd_cr
      have hidx_k := dpu_idx_add3_zext_mul4 (cr.setWidth 64) kk (by omega)
      have hcl_lt := hlits_lt kk.toNat hkk_lt
      let cl := ar[((cr.setWidth 64 + 3#64 + kk.setWidth 64) * 4#64).toNat / 4]'(by
        rw [hidx_k, hcr_n]; exact hkk_ar)
      have hcl_eq : cl = ar[cr.toNat + 3 + kk.toNat]'hkk_ar := by simp only [cl, hidx_k, hcr_n]
      have hcl_get : ar[cr.toNat + 3 + kk.toNat]?.getD 0#32 = cl := by
        rw [List.getElem?_eq_getElem hkk_ar, Option.getD_some, hcl_eq]
      have hcl_lt' : cl.toNat < 2 * cv := by rw [hcl_eq]; exact hcl_lt
      have hcl_bd : cl.toNat < vals.length := Nat.lt_of_lt_of_le hcl_lt' hvals_le
      have hnk : (kk + 1).toNat = kk.toNat + 1 := by have := sz.isLt; bv_omega
      have hidx_raw : (cr.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
          cr.toNat + 3 + kk.toNat := by
        rw [Nat.mod_eq_of_lt (by omega), show (4 : Nat) % 2 ^ 64 = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hcl_raw : ar[(cr.toNat + 3 + kk.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
          (by rw [hidx_raw]; exact hkk_ar) = cl := by rw [hcl_eq]; congr 1
      have hdom_cl := hdom cl.toNat hcl_lt'
      rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some] at hdom_cl
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, fun hf => by cases hf⟩
        · ftactic =>
            refine wp_join_group (ts := [i32, i32])
              (fun (nf', u', ()) m2 => m2 = m1 ∧
                DpuScanInv cv cr.toNat sz.toNat ar vals false nf' u' (kk + 1#32)) ?_ ?_
            · rintro _ ⟨nf', u', ⟨⟩⟩ m2 ⟨rfl, hinv'⟩
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change sz.toNat - (kk + 1#32).toNat < sz.toNat - kk.toNat
                    rw [show (kk + 1#32).toNat = kk.toNat + 1 from hnk]; omega
                · ftactic => exact ⟨rfl, hinv'⟩
            · intro _ hNext
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hgt : 1 < (nf + 1).toNat := by assumption
                    exact ⟨rfl, fun _ hle => by omega⟩
                · ftactic =>
                    have hcl0 : vals[cl.toNat]?.getD 0#8 = 0#8 := by
                      have h0 : (vals[cl.toNat]'hcl_bd).signExtend 32 = 0#32 := by
                        have : (vals[(ar[(cr.toNat + 3 + kk.toNat) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_raw]; exact hkk_ar)).toNat]'
                            (by rw [hcl_raw]; exact hcl_bd)).signExtend 32 = 0#32 := by assumption
                        simpa only [hcl_raw] using this
                      rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some]
                      exact (bv8_sext32_eq0_iff hdom_cl).mp h0
                    exact ⟨rfl, dpu_scan_step_zero hinv hkk_lt hnk (by assumption)
                      hcl_get hcl_lt' hcl0⟩
                · ftactic =>
                    have hcl_neg : vals[cl.toNat]?.getD 0#8 = 0xFF#8 := by
                      have hnp : (BitVec.ofNat 32 0).slt
                          ((vals[cl.toNat]'hcl_bd).signExtend 32) = false := by
                        have : (BitVec.ofNat 32 0).slt ((vals[(ar[(cr.toNat + 3 + kk.toNat) %
                            2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4]'
                            (by rw [hidx_raw]; exact hkk_ar)).toNat]'
                            (by rw [hcl_raw]; exact hcl_bd)).signExtend 32) = false := by assumption
                        simpa only [hcl_raw] using this
                      have hne0 : (vals[cl.toNat]'hcl_bd).signExtend 32 ≠ 0#32 := by
                        have : (vals[(ar[(cr.toNat + 3 + kk.toNat) % 2 ^ 64 *
                            (4 % 2 ^ 64) % 2 ^ 64 / 4]'(by rw [hidx_raw]; exact hkk_ar)).toNat]'
                            (by rw [hcl_raw]; exact hcl_bd)).signExtend 32 ≠ 0#32 := by assumption
                        simpa only [hcl_raw] using this
                      rw [List.getElem?_eq_getElem hcl_bd, Option.getD_some]
                      exact bv8_dom_neg_of_not_pos_ne0 hdom_cl (by rw [hnp]; decide) hne0
                    exact ⟨rfl, dpu_scan_step_neg hinv hkk_lt hnk hcl_get hcl_neg⟩
    · sym =>
        fsteps_nogrp
        ftactic =>
          have hkeq : kk = sz := by have := hinv.1; exact BitVec.eq_of_toNat_eq (by omega)
          subst hkeq; exact ⟨rfl, fun _ _ => hinv⟩

private abbrev DpuStateOk (F : BitVec 64 → FullHdr → Mem 64 → Prop) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R : Mem 64 → Prop) (hL : FullHdr) (vsL : ArrVals) (ml : Mem 64) : Prop :=
  DensePropFrame h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL denseUnitArrs vsL ∧
  CoreWitnessInv F0 F_cur hL vsL ∧ ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
  hL.cur_level = 0#64 ∧
  (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
    array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
    array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) ml

private abbrev dpuLoop1PostScanAst (hp arenaPtr : BitVec 64) (cr hdr0 sz : BitVec 32)
    (p2 : BitVec 64) (Jloop : Cont [i64]) (p_51 : Tup Val [.bool, i32, i32, i32]) :
    Expr Val Cont [.bool] :=
  Expr.group
    (fun (_ : Tup Cont [[]]) =>
      Blocks.cons (fun (_ : Tup Val []) => Expr.jump Jloop (Arg.var p2, ())) Blocks.nil)
    fun (Js : Tup Cont [[]]) =>
  Expr.jnz (Arg.var p_51.fst) (dpuMarkGarbAst hp arenaPtr cr hdr0 sz (Expr.jump Js.fst ()))
    (Expr.let_
      { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
        args := (Arg.var p_51.snd.fst, Arg.imm 0, ()) } fun p_52 =>
    Expr.jnz (Arg.var p_52.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 1024, ()) }
        fun p => Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm false, ())))
      (Expr.group
        (fun (_ : Tup Cont [[]]) =>
          Blocks.cons (fun (_ : Tup Val []) => Expr.jump Js.fst ()) Blocks.nil)
        fun (Js_2 : Tup Cont [[]]) =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
          args := (Arg.var p_51.snd.fst, Arg.imm 1, ()) } fun p_53 =>
      Expr.jnz (Arg.var p_53.fst)
        (dpuMarkGarbAst hp arenaPtr cr hdr0 sz
          (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
            (Arg.var hp, Arg.var p_51.snd.snd.fst, ()) fun (p_r : Tup Val [.bool]) =>
          Expr.jnz (Arg.var p_r.fst) (Expr.jump Js_2.fst ()) (Expr.ret (Arg.imm false, ()))))
        (Expr.jump Js_2.fst ())))

private theorem dpu_loop1_post_scan_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp p2 end1 : BitVec 64) (h hL : FullHdr)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (vs vsL : ArrVals) (R : Mem 64 → Prop)
    (nl32 cr sz : BitVec 32) (sat : Bool) (nf u u_d : BitVec 32)
    (Jloop : Cont [i64]) (ml : Mem 64)
    (hfrL : DensePropFrame h hL vs vsL) (hbL : DenseHdrBounds hL)
    (hlenL : ArrLensOk hL denseUnitArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena) (hl0L : hL.cur_level = 0#64)
    (hdm0 : h.dense_mode ≠ 0#64) (hcr_ar : cr.toNat < vsL.arena.length)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vsL.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vsL.arena cr.toNat = false)
    (hsz_eq : sz.toNat = arenaClauseSize vsL.arena cr.toNat)
    (hslice2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl32.toNat p2.toNat (end1.toNat - p2.toNat))
    (hscan : sat = false → nf.toNat ≤ 1 →
      DpuScanInv h.cur_vars.toNat cr.toNat sz.toNat vsL.arena vsL.values sat nf u sz)
    (hmL : (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) ml)
    (hCont : ∀ h1 vs1 m1, DpuStateOk F F0 F_cur hp h vs R h1 vs1 m1 →
      DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
        nl32.toNat p2.toNat (end1.toNat - p2.toNat) → Jloop (p2, ()) m1)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dpuLoop1PostScanAst hp h.arena cr (vsL.arena[cr.toNat]'hcr_ar) sz p2 Jloop
      (sat, nf, u, u_d, ())) ml := by
  have halL : hL.arena_len = h.arena_len := hfrL.arena_len
  have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg
  have hac0 := hbL.arena_cap_lt; have hal0 := hbL.arena_len_le
  rw [hacL] at hac0; rw [halL, hacL] at hal0; unfold dimacsBound at hac0
  have harL_len : vsL.arena.length = h.arena_cap.toNat := by
    rw [← hacL]; exact hlenL .arena (by decide)
  have hcr_wf := hwL.arena.refs_wf cr.toNat (by rw [halL]; exact hcr_mem)
  rw [halL] at hcr_wf
  have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
  have hidx_cr := dpu_idx_mul4 (cr.setWidth 64) (by omega)
  have hskip2 : DpuStateOk F F0 F_cur hp h vs R hL vsL ml :=
    ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩
  unfold dpuLoop1PostScanAst
  refine wp_join_group (ts := []) (fun _ mN => ∃ h1 vs1,
    DpuStateOk F F0 F_cur hp h vs R h1 vs1 mN ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
      nl32.toNat p2.toNat (end1.toNat - p2.toNat)) ?_ ?_
  · rintro _ ⟨⟩ mN ⟨h1, vs1, hst1, hsl1⟩
    rw [Blocks.get_here]; exact hCont h1 vs1 mN hst1 hsl1
  · intro _ hJ1Outer
    sym =>
      fsteps_nogrp
      · ftactic =>
          refine dpu_mark_garb_wp Γ F hF hDec Q X hp h hL F0 F_cur vs vsL R cr sz
            hcr_ar _ ml hfrL hbL hlenL hwL hndL hl0L
            (by rw [halL]; exact hcr_mem) hmL ?_
          intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hl01 hm1
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨h1, vs1, ⟨hfr1, hb1, hlen1, hw1, hnd1, hl01, hm1⟩,
                dpu_slice_trans hfrL hfr1 hslice2⟩
      · ftactic =>
          have hsf : sat = false := by cases sat <;> simp_all
          have h0 : nf = 0#32 := by assumption
          have hnf0 : nf.toNat = 0 := by rw [h0]; rfl
          have huns := dpu_all_false_unsat hwL hl0L (by rw [halL]; exact hcr_mem) hng (by omega)
            fun k hk => (hscan hsf (by omega)).2.2.1 hsf hnf0 k (by omega)
          exact dpu_conflict_exit hF hfrL hbL hlenL hwL hndL hl0L huns (by framecalc) hQ
      · ftactic =>
          have hsf : sat = false := by cases sat <;> simp_all
          refine wp_join_group (ts := []) (fun _ mN => ∃ h1 vs1,
            DpuStateOk F F0 F_cur hp h vs R h1 vs1 mN ∧
            DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs1.arena vs.watch_stk
              nl32.toNat p2.toNat (end1.toNat - p2.toNat)) ?_ ?_
          · rintro _ ⟨⟩ mN hinv1
            rw [Blocks.get_here]; exact hJ1Outer () mN hinv1
          · intro _ hJ1
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have h1 : nf = 1#32 := by assumption
                  have hnf1 : nf.toNat = 1 := by rw [h1]; rfl
                  obtain ⟨hu_lt, _, hoth⟩ := (hscan hsf (by omega)).2.2.2 hsf hnf1
                  have hu_ent := dpu_one_unass_entails hwL hl0L (by rw [halL]; exact hcr_mem) hng
                    (by omega) fun k hk hne => hoth k (by omega) hne
                  refine dpu_mark_garb_wp Γ F hF hDec Q X hp h hL F0 F_cur vs vsL R cr sz
                    hcr_ar _ ml hfrL hbL hlenL hwL hndL hl0L
                    (by rw [halL]; exact hcr_mem) hmL ?_
                  intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hl01 hm1
                  refine wp_call_of_spec _ _ (hUnit _ _ _ X ?_)
                  refine dpu_assign_pre hfr1 hb1 hlen1 hw1 hnd1 hl01
                    (by rw [hfr1.dense_mode]; exact hdm0)
                    (by rw [hfr1.hdr.cur_vars]; exact hu_lt) hu_ent hm1 ?_
                  intro ok2 h2 vs2 m2 hfr2 hb2 hlen2 hw2 hnd2 hl02 hnok2 hm2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact ⟨h2, vs2, ⟨hfr2, hb2, hlen2, hw2, hnd2, hl02, hm2⟩,
                          dpu_slice_trans hfrL hfr2 hslice2⟩
                    · ftactic =>
                        have hokf : ok2 = false := by cases ok2 <;> simp_all
                        exact hQ false h2 vs2 m2 hfr2 hb2 hlen2 hw2 hnd2 hl02
                          (fun _ => hnok2 hokf) (dpu_mem_uncarve hfr2.hdr.cfg hm2)
              · ftactic => exact ⟨hL, vsL, hskip2, hslice2⟩

private abbrev dpuLoop1Ast (hp valuesPtr wstkPtr arenaPtr off1 end1 : BitVec 64)
    (Jmid : Cont [i64]) : Expr Val Cont [.bool] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p_31 : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_31.fst, Arg.var end1, ()) } fun p_32 =>
          Expr.jnz (Arg.var p_32.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_31.fst, Arg.imm 4, ()) } fun p_33 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var wstkPtr, Arg.var p_33.fst, ()) } fun p_34 =>
            Expr.load i32 (Arg.var p_34.fst) fun ld_7 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_31.fst, Arg.imm 1, ()) } fun p_35 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_7, Arg.imm 2147483648, ()) } fun p_36 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                args := (Arg.var p_36.fst, Arg.imm 0, ()) } fun p_37 =>
            Expr.jnz (Arg.var p_37.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.and i32,
                  args := (Arg.var ld_7, Arg.imm 2147483647, ()) } fun p_38 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_38.fst, ()) }
                fun p_39 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var valuesPtr, Arg.var p_39.fst, ()) } fun p_40 =>
              Expr.load i8 (Arg.var p_40.fst) fun ld =>
              Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                fun p_41 =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                fun p_42 =>
              Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_41.fst, ()) }
                fun p_43 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .slt i32 Ty.bool rfl,
                  args := (Arg.var p_42.fst, Arg.var p_43.fst, ()) } fun p_44 =>
              Expr.jnz (Arg.var p_44.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var hp, Arg.imm 1024, ()) } fun p =>
                Expr.store (t := i64) (Arg.imm 1) (Arg.var p.fst) (Expr.ret (Arg.imm false, ())))
                (Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) }
                  fun p_45 =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var ld, ()) }
                  fun p_46 =>
                Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (Arg.var p_45.fst, ()) }
                  fun p_47 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                    args := (Arg.var p_46.fst, Arg.var p_47.fst, ()) } fun p_48 =>
                Expr.jnz (Arg.var p_48.fst)
                  (Expr.call (as := [i64, i32]) (bs := [.bool]) "kissat_assign_unit"
                    (Arg.var hp, Arg.var p_38.fst, ()) fun (p_r : Tup Val [.bool]) =>
                  Expr.jnz (Arg.var p_r.fst) (Expr.jump Js_1.fst (Arg.var p_35.fst, ()))
                    (Expr.ret (Arg.imm false, ())))
                  (Expr.jump Js_1.fst (Arg.var p_35.fst, ()))))
              (Expr.let_
                { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                  args := (Arg.var p_35.fst, Arg.var end1, ()) } fun p_38 =>
              Expr.jnz (Arg.var p_38.fst) (Expr.jump Jmid (Arg.var p_35.fst, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_35.fst, Arg.imm 4, ()) } fun p_39 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var wstkPtr, Arg.var p_39.fst, ()) } fun p_40 =>
                Expr.load i32 (Arg.var p_40.fst) fun ld_8 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p_35.fst, Arg.imm 1, ()) } fun p_41 =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_8, ()) }
                  fun p_42 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_42.fst, Arg.imm 4, ()) } fun p_43 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var arenaPtr, Arg.var p_43.fst, ()) } fun p_44 =>
                Expr.load i32 (Arg.var p_44.fst) fun ld_9 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.and i32,
                    args := (Arg.var ld_9, Arg.imm 524288, ()) } fun p_45 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
                    args := (Arg.var p_45.fst, Arg.imm 0, ()) } fun p_46 =>
                Expr.jnz (Arg.var p_46.fst) (Expr.jump Js_1.fst (Arg.var p_41.fst, ()))
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_8, ()) }
                    fun p_47 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var p_47.fst, Arg.imm 2, ()) } fun p_48 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_48.fst, Arg.imm 4, ()) } fun p_49 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var arenaPtr, Arg.var p_49.fst, ()) } fun p_50 =>
                  Expr.load i32 (Arg.var p_50.fst) fun ld_10 =>
                  Expr.group
                    (fun (_ : Tup Cont [[.bool, i32, i32, i32]]) =>
                      Blocks.cons
                        (fun (p_51 : Tup Val [.bool, i32, i32, i32]) =>
                          dpuLoop1PostScanAst hp arenaPtr ld_8 ld_9 ld_10 p_41.fst Js_1.fst p_51)
                        Blocks.nil)
                    fun (Js_s : Tup Cont [[.bool, i32, i32, i32]]) =>
                    dpuScan1Ast arenaPtr valuesPtr ld_8 ld_10 Js_s.fst))))
            (Expr.jump Jmid (Arg.var p_31.fst, ())))
        Blocks.nil)
    fun (Js_1 : Tup Cont [[i64]]) => Expr.jump Js_1.fst (Arg.var off1, ())

private theorem dpu_loop1_wp (Γ : Env) (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec)
    (Q : Post [.bool]) (X : XPost) (hp off1 end1 : BitVec 64) (nl32 : BitVec 32)
    (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop)
    (Jmid : Cont [i64]) (m : Mem 64)
    (hb0 : DenseHdrBounds h) (hlen0 : ArrLensOk h denseUnitArrs vs)
    (hw0 : CoreWitnessInv F0 F_cur h vs) (hnd0 : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hl0 : h.cur_level = 0#64) (hdm0 : h.dense_mode ≠ 0#64)
    (hnl_lt : nl32.toNat < 2 * h.cur_vars.toNat)
    (hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl32.toNat ^^^ 1]))
    (hoff1_eq : off1.toNat = watchOff vs.watch_vec nl32.toNat)
    (hend1_eq : end1.toNat = off1.toNat + watchSize vs.watch_vec nl32.toNat)
    (hend1_le : end1.toNat ≤ h.wlen.toNat)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.watch_stk vs.watch_stk ⋆
      array (t := i32) h.arena vs.arena ⋆ ArrSet h DpuRest vs ⋆ F hp h ⋆ R) m)
    (hMid : ∀ xs mM, (∃ hM vsM, DpuStateOk F F0 F_cur hp h vs R hM vsM mM) → Jmid xs mM)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      DensePropFrame h h' vs vs' → DenseHdrBounds h' → ArrLensOk h' denseUnitArrs vs' →
      CoreWitnessInv F0 F_cur h' vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      h'.cur_level = 0#64 → (ok = false → F0.Unsat) →
      (Eq (h'.At hp) ⋆ ArrSet h' denseUnitArrs vs' ⋆ F hp h' ⋆ R) m' → Q (ok, ()) m') :
    wp Γ Q X (dpuLoop1Ast hp h.values h.watch_stk h.arena off1 end1 Jmid) m := by
  have hmv0 := hb0.max_vars_lt; have hac0 := hb0.arena_cap_lt; have hwc0 := hb0.wcap_lt
  have hcv0 := hb0.cur_vars_le; have hal0 := hb0.arena_len_le; have hwl0 := hb0.wlen_le
  unfold dimacsBound at hmv0 hac0 hwc0
  have hwstk0_len : vs.watch_stk.length = h.wcap.toNat := hlen0 .watch_stk (by decide)
  have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw0.watches; unfold ModeWatchesInv at hm; simpa [hdm0] using hm
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv1 : St → Mem 64 → Prop := fun (p, hL, vsL) ml =>
    p.toNat ≤ end1.toNat ∧ DpuStateOk F F0 F_cur hp h vs R hL vsL ml ∧
    DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena vs.watch_stk
      nl32.toNat p.toNat (end1.toNat - p.toNat)
  unfold dpuLoop1Ast
  refine wp_while_state1 (α := St) (fun st => st.1) (fun st => end1.toNat - st.1.toNat) Inv1 ?_ ?_
  · intro _ hLoop1
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hLoop1 (off1, h, vs) m
          ⟨by omega, ⟨DensePropFrame.refl h vs, hb0, hlen0, hw0, hnd0, hl0, hm0⟩, ?_⟩
        exact denseSlice_congr hoff1_eq.symm (by omega) (hdw0.slices nl32.toNat hnl_lt)
  · rintro _ ⟨p, hL, vsL⟩ ml
      ⟨hp_le, ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩, hsliceL⟩ hLoop1
    clear hm0
    have hcvL : hL.cur_vars = h.cur_vars := hfrL.hdr.cur_vars
    have halL : hL.arena_len = h.arena_len := hfrL.arena_len
    have hmvL : hL.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfrL.hdr.cfg
    have hacL : hL.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfrL.hdr.cfg
    have hvalsL_len : vsL.values.length = 2 * h.max_vars.toNat := by
      rw [← hmvL]; exact hlenL .values (by decide)
    have harL_len : vsL.arena.length = h.arena_cap.toNat := by
      rw [← hacL]; exact hlenL .arena (by decide)
    have hwstkL_eq : vsL.watch_stk = vs.watch_stk := hfrL.watch_stk
    have hdmL : hL.dense_mode ≠ 0#64 := by rw [hfrL.dense_mode]; exact hdm0
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < end1.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hidx_p := dpu_idx_mul4 p (by omega)
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          have hw0_at : vs.watch_stk[p.toNat]? = some w0 := by
            rw [← hwstkL_eq, List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
          obtain ⟨_, hot_lt, hbin_ent, hslice1⟩ :=
            denseSlice_step_bin hsliceL (by omega) hw0_at (by assumption)
          have hot_ent : (cnfOfClauses F_cur).EntailsClause
              (cnfClause [(w0 &&& 0x7FFFFFFF#32).toNat]) := by
            simpa only [↓reduceIte] using dense_resolve_bin_unit hbin_ent (Or.inl rfl) hnl_ent
          have hp1_eq : (p + 1#64).toNat = p.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hlt1 : end1.toNat - (p + 1#64).toNat < end1.toNat - p.toNat := by omega
          have hslice1' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena
              vs.watch_stk nl32.toNat (p + 1#64).toNat (end1.toNat - (p + 1#64).toNat) :=
            denseSlice_congr hp1_eq.symm (by omega) hslice1
          let ot := w0 &&& 0x7FFFFFFF#32
          have hot_lt' : ot.toNat < 2 * h.cur_vars.toNat := hot_lt
          have hot_bd : ot.toNat < vsL.values.length := by omega
          have hdom_ot := hwL.vals_domain ot.toNat (by rw [hcvL]; exact hot_lt')
          rw [List.getElem?_eq_getElem hot_bd, Option.getD_some] at hdom_ot
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hneg : vsL.values[ot.toNat]?.getD 0#8 = 0xFF#8 := by
                  have hlt0 : ((vsL.values[ot.toNat]'hot_bd).signExtend 32).slt 0#32 = true := by
                    assumption
                  rw [List.getElem?_eq_getElem hot_bd, Option.getD_some]
                  exact (bv8_sext32_slt0_iff hdom_ot).mp hlt0
                have huns := dense_unsat_of_lit_neg hot_ent
                  (dense_vals_false_entails (hwL.toLevel0 hl0L)
                    (by rw [hcvL]; exact hot_lt') hneg)
                exact dpu_conflict_exit hF hfrL hbL hlenL hwL hndL hl0L huns (by framecalc) hQ
            · ftactic =>
                refine wp_call_of_spec _ _ (hUnit _ ml _ X ?_)
                refine dpu_assign_pre hfrL hbL hlenL hwL hndL hl0L hdmL
                  (by rw [hcvL]; exact hot_lt') hot_ent hmL ?_
                intro ok1 h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hl01 hnok1 hm1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hLoop1 (p + 1#64, h1, vs1) m1 hlt1
                        ⟨by omega, ⟨hfr1, hb1, hlen1, hw1, hnd1, hl01, hm1⟩,
                          dpu_slice_trans hfrL hfr1 hslice1'⟩
                  · ftactic =>
                      have hokf : ok1 = false := by cases ok1 <;> simp_all
                      exact hQ false h1 vs1 m1 hfr1 hb1 hlen1 hw1 hnd1 hl01
                        (fun _ => hnok1 hokf) (dpu_mem_uncarve hfr1.hdr.cfg hm1)
            · ftactic =>
                exact hLoop1 (p + 1#64, hL, vsL) ml hlt1
                  ⟨by omega, ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩, hslice1'⟩
      · ftactic => exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩
      · ftactic =>
          have hp_lt : p.toNat < end1.toNat := by assumption
          have hp_stk : p.toNat < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hidx_p := dpu_idx_mul4 p (by omega)
          let w0 := vsL.watch_stk[(p * 4#64).toNat / 4]'(by rw [hidx_p]; exact hp_stk)
          have hw0_at : vs.watch_stk[p.toNat]? = some w0 := by
            rw [← hwstkL_eq, List.getElem?_eq_getElem hp_stk]; simp only [w0, hidx_p]
          obtain ⟨cr, h2rem, hp1_at, _, _, hcr_mem, hslice2⟩ :=
            denseSlice_step_occ hsliceL (by omega) hw0_at (by assumption)
          have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by
            rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hlt2 : end1.toNat - (p + 1#64 + 1#64).toNat < end1.toNat - p.toNat := by omega
          have hidx_p1 := dpu_idx_add_mul4 p 1 (by omega)
          have hp1_stk : p.toNat + 1 < vsL.watch_stk.length := by rw [hwstkL_eq]; omega
          have hcr_eq : vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'(by
              rw [hidx_p1]; exact hp1_stk) = cr := by
            rw [← hwstkL_eq, List.getElem?_eq_getElem hp1_stk] at hp1_at
            simp only [Option.some.injEq] at hp1_at; simpa only [hidx_p1] using hp1_at
          have hcr_wf := hwL.arena.refs_wf cr.toNat (by rw [halL]; exact hcr_mem)
          rw [halL] at hcr_wf
          have hcr_n : (cr.setWidth 64).toNat = cr.toNat := bv32_setWidth64_toNat cr
          have hidx_cr := dpu_idx_mul4 (cr.setWidth 64) (by omega)
          have hidx_cr2 := dpu_idx_add_mul4 (cr.setWidth 64) 2 (by omega)
          have hcr_ar : cr.toNat < vsL.arena.length := by omega
          have hcr2_ar : cr.toNat + 2 < vsL.arena.length := by omega
          have hslice2' : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vsL.arena
              vs.watch_stk nl32.toNat (p + 1#64 + 1#64).toNat
              (end1.toNat - (p + 1#64 + 1#64).toNat) :=
            denseSlice_congr hp2_eq.symm (by omega) hslice2
          have hskip2 : Inv1 (p + 1#64 + 1#64, hL, vsL) ml :=
            ⟨by omega, ⟨hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩, hslice2'⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hLoop1 (p + 1#64 + 1#64, hL, vsL) ml hlt2 hskip2
            · ftactic =>
                have hng : arenaClauseGarb vsL.arena cr.toNat = false := by
                  have hg0 : (vsL.arena[cr.toNat]'hcr_ar &&& 0x00080000#32) = 0#32 := by
                    have : (vsL.arena[(vsL.watch_stk[((p + 1#64) * 4#64).toNat / 4]'
                        (by rw [hidx_p1]; exact hp1_stk)).toNat]'
                        (by rw [hcr_eq]; exact hcr_ar) &&& 0x00080000#32) = 0#32 := by assumption
                    simpa only [hcr_eq] using this
                  unfold arenaClauseGarb arenaHdr
                  rw [List.getElem?_eq_getElem hcr_ar, Option.getD_some, bne_eq_false_iff_eq]
                  exact hg0
                let sz := vsL.arena[((cr.setWidth 64 + 2#64) * 4#64).toNat / 4]'(by
                  rw [hidx_cr2, hcr_n]; exact hcr2_ar)
                have hsz_eq : sz.toNat = arenaClauseSize vsL.arena cr.toNat := by
                  dsimp only [sz]; unfold arenaClauseSize
                  rw [List.getElem?_eq_getElem hcr2_ar, Option.getD_some]
                  simp only [hidx_cr2, hcr_n]
                have hbd_cr : cr.toNat + 3 + sz.toNat ≤ vsL.arena.length := by omega
                have hlits_lt : ∀ (k : Nat) (hk : k < sz.toNat),
                    (vsL.arena[cr.toNat + 3 + k]'(Nat.lt_of_lt_of_le
                      (Nat.add_lt_add_left hk _) hbd_cr)).toNat < 2 * h.cur_vars.toNat :=
                  fun k hk => by
                    have hkr : cr.toNat + 3 + k < vsL.arena.length :=
                      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hbd_cr
                    have hm := (arenaClauseLits_mem_iff (by rw [← hsz_eq]; exact hbd_cr)).mpr
                      ⟨k, by rw [← hsz_eq]; exact hk, by
                        rw [List.getElem?_eq_getElem hkr, Option.getD_some]⟩
                    rw [← hcvL]
                    exact hwL.arena.lits_lt cr.toNat (by rw [halL]; exact hcr_mem) hng _ hm
                refine wp_join_group (ts := [Ty.bool, i32, i32, i32])
                  (fun (sat, nf, u, _, ()) mS => mS = ml ∧
                    (sat = false → nf.toNat ≤ 1 →
                      DpuScanInv h.cur_vars.toNat cr.toNat sz.toNat vsL.arena vsL.values
                        sat nf u sz)) ?_ ?_
                · rintro _ ⟨sat, nf, u, u_d, ⟨⟩⟩ mS ⟨rfl, hscan⟩
                  rw [Blocks.get_here]; simp only [hcr_eq]
                  exact dpu_loop1_post_scan_wp Γ F hF hUnit hDec Q X hp (p + 1#64 + 1#64) end1 h hL
                    F0 F_cur vs vsL R nl32 cr sz sat nf u u_d _ mS hfrL hbL hlenL hwL hndL hl0L
                    hdm0 hcr_ar hcr_mem hng hsz_eq hslice2' hscan hmL
                    (fun h1 vs1 m1 hst1 hsl1 => hLoop1 (p + 1#64 + 1#64, h1, vs1) m1 hlt2
                      ⟨by omega, hst1, hsl1⟩) hQ
                · intro J1 hScanDone
                  simp only [hcr_eq]
                  exact dpu_scan1_wp Γ Q X h.arena h.values cr sz J1 h.cur_vars.toNat vsL.arena
                    vsL.values _ ml (by omega) (by omega) hbd_cr hlits_lt
                    (fun l hl => by rw [← hcvL] at hl; exact hwL.vals_domain l hl)
                    (by framecalc) hScanDone
      · ftactic => exact ⟨hL, vsL, hfrL, hbL, hlenL, hwL, hndL, hl0L, hmL⟩

/-- Framed WP soundness proof for `kissat_dense_propagate_unit`. -/
public theorem kissat_dense_propagate_unit_wp_framed (Γ : Env)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → F hp h = F hp h')
    (hUnit : Γ.Has "kissat_assign_unit" (assignUnitSpecWith F))
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, densePropUnitSpecWith F a m Q X →
      Func.wp Γ kissat_dense_propagate_unit_body a m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb0, hlen0, hw0, hnd0, hl0, hdm0, hm0, hQ⟩
  have hmv0 := hb0.max_vars_lt; have hac0 := hb0.arena_cap_lt; have hwc0 := hb0.wcap_lt
  have hcv0 := hb0.cur_vars_le; have hal0 := hb0.arena_len_le; have hwl0 := hb0.wlen_le
  unfold dimacsBound at hmv0 hac0 hwc0
  have hvals0_len : vs.values.length = 2 * h.max_vars.toNat := hlen0 .values (by decide)
  have hwvec0_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen0 .watch_vec (by decide)
  have hwstk0_len : vs.watch_stk.length = h.wcap.toNat := hlen0 .watch_stk (by decide)
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := bv64_shl1_toNat (by omega)
  have hlit_n : (lit.setWidth 64).toNat = lit.toNat := bv32_setWidth64_toNat lit
  let nl32 := lit ^^^ 1#32
  have hnl_eq : (nl32.setWidth 64).toNat = lit.toNat ^^^ 1 := by
    rw [bv32_setWidth64_toNat, bv32_xor1_toNat]
  replace hm0 := dpu_mem_carve rfl hm0
  let StateOk (hL : FullHdr) (vsL : ArrVals) (ml : Mem 64) : Prop :=
    DensePropFrame h hL vs vsL ∧ DenseHdrBounds hL ∧ ArrLensOk hL denseUnitArrs vsL ∧
    CoreWitnessInv F0 F_cur hL vsL ∧ ArenaVarsNodup hL.arena_len.toNat vsL.arena ∧
    hL.cur_level = 0#64 ∧
    (Eq (hL.At hp) ⋆ array (t := i8) h.values vsL.values ⋆
      array (t := i32) h.watch_vec vsL.watch_vec ⋆ array (t := i32) h.watch_stk vsL.watch_stk ⋆
      array (t := i32) h.arena vsL.arena ⋆ ArrSet h DpuRest vsL ⋆ F hp hL ⋆ R) ml
  unfold Func.wp kissat_dense_propagate_unit_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ true h vs m (DensePropFrame.refl h vs) hb0 hlen0 hw0 hnd0 hl0
          (fun hf => by cases hf) (dpu_mem_uncarve rfl hm0)
    · ftactic =>
        exact hQ true h vs m (DensePropFrame.refl h vs) hb0 hlen0 hw0 hnd0 hl0
          (fun hf => by cases hf) (dpu_mem_uncarve rfl hm0)
    · ftactic =>
        have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by
          have hlt : ¬ (h.cur_vars <<< 1#64).toNat ≤ lit.toNat % 2 ^ 64 := by assumption
          have := lit.isLt; rw [hnlits, Nat.mod_eq_of_lt (by omega)] at hlt; omega
        have hnl_lt : nl32.toNat < 2 * h.cur_vars.toNat := by
          have hx := bv32_xor1_toNat lit; have hd := nat_xor1_div2 lit.toNat
          change (lit ^^^ 1#32).toNat < 2 * h.cur_vars.toNat
          rw [hx]; omega
        have hlit_val : vs.values[lit.toNat]?.getD 0#8 = 1#8 := by
          have hnot : ((vs.values[lit.toNat]'(by omega)).signExtend 32).sle 0#32 = false := by
            assumption
          have hdom := hw0.vals_domain lit.toNat hlit_lt
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at hdom ⊢
          rcases hdom with h0 | h1 | hff
          · rw [h0] at hnot; cases hnot
          · exact h1
          · rw [hff] at hnot; cases hnot
        have hnl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [nl32.toNat ^^^ 1]) := by
          have h1 := dense_vals_true_entails (hw0.toLevel0 hl0) hlit_lt hlit_val
          have h2 : nl32.toNat ^^^ 1 = lit.toNat := by
            rw [bv32_xor1_toNat, nat_xor1_xor1]
          rwa [h2]
        have hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
            vs.arena vs.watch_vec vs.watch_stk := by
          have hm := hw0.watches; unfold ModeWatchesInv at hm; simpa [hdm0] using hm
        have hshl_nl : ((nl32.setWidth 64) <<< 1#64).toNat = 2 * nl32.toNat := by
          rw [bv64_shl1_bv_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]
        have hidx_off1 : (((nl32.setWidth 64) <<< 1#64) * 4#64).toNat / 4 = 2 * nl32.toNat := by
          rw [dpu_idx_mul4 _ (by omega), hshl_nl]
        have hidx_sz1 : ((((nl32.setWidth 64) <<< 1#64) + 1#64) * 4#64).toNat / 4 =
            2 * nl32.toNat + 1 := by rw [dpu_idx_add_mul4 _ 1 (by omega), hshl_nl]
        let off1 := (vs.watch_vec[(((nl32.setWidth 64) <<< 1#64) * 4#64).toNat / 4]'(by
          rw [hidx_off1]; omega)).setWidth 64
        let sz1 := (vs.watch_vec[((((nl32.setWidth 64) <<< 1#64) + 1#64) * 4#64).toNat / 4]'(by
          rw [hidx_sz1]; omega)).setWidth 64
        let end1 := off1 + sz1
        have hoff1_eq : off1.toNat = watchOff vs.watch_vec nl32.toNat := by
          dsimp only [off1]; unfold watchOff
          rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [hidx_off1]
        have hsz1_eq : sz1.toNat = watchSize vs.watch_vec nl32.toNat := by
          dsimp only [sz1]; unfold watchSize
          rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
          simp only [hidx_sz1]
        have hbd1 := hdw0.layout.bounds nl32.toNat hnl_lt
        have hend1_eq : end1.toNat = off1.toNat + sz1.toNat := by
          dsimp only [end1]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := [i64])
              (fun _ mMid => ∃ hM vsM, DpuStateOk F F0 F_cur hp h vs R hM vsM mMid) ?_ ?_
            · rintro _ ⟨_, ⟨⟩⟩ mMid ⟨hM, vsM, hfrM, hbM, hlenM, hwM, hndM, hl0M, hmM⟩
              rw [Blocks.get_here]
              have hshl_l : ((lit.setWidth 64) <<< 1#64).toNat = 2 * lit.toNat := by
                rw [bv64_shl1_bv_toNat (by omega), hlit_n]
              have hidx_off2 : (((lit.setWidth 64) <<< 1#64) * 4#64).toNat / 4 = 2 * lit.toNat := by
                rw [dpu_idx_mul4 _ (by omega), hshl_l]
              have hidx_sz2 : ((((lit.setWidth 64) <<< 1#64) + 1#64) * 4#64).toNat / 4 =
                  2 * lit.toNat + 1 := by rw [dpu_idx_add_mul4 _ 1 (by omega), hshl_l]
              have hwvecM_eq : vsM.watch_vec = vs.watch_vec := hfrM.watch_vec
              have hwstkM_eq : vsM.watch_stk = vs.watch_stk := hfrM.watch_stk
              have hwvecM_len : vsM.watch_vec.length = 4 * h.max_vars.toNat := by
                rw [hwvecM_eq]; exact hwvec0_len
              let off2 := (vsM.watch_vec[(((lit.setWidth 64) <<< 1#64) * 4#64).toNat / 4]'(by
                rw [hidx_off2]; omega)).setWidth 64
              let sz2 := (vsM.watch_vec[((((lit.setWidth 64) <<< 1#64) + 1#64) * 4#64).toNat / 4]'
                (by rw [hidx_sz2]; omega)).setWidth 64
              let end2 := off2 + sz2
              have hoff2_eq : off2.toNat = watchOff vs.watch_vec lit.toNat := by
                dsimp only [off2]; unfold watchOff
                rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
                simp only [hwvecM_eq, hidx_off2]
              have hsz2_eq : sz2.toNat = watchSize vs.watch_vec lit.toNat := by
                dsimp only [sz2]; unfold watchSize
                rw [bv32_setWidth64_toNat, List.getElem?_eq_getElem (by omega), Option.getD_some]
                simp only [hwvecM_eq, hidx_sz2]
              have hbd2 := hdw0.layout.bounds lit.toNat hlit_lt
              have hend2_eq : end2.toNat = off2.toNat + sz2.toNat := by
                dsimp only [end2]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact dpu_loop2_wp Γ F hF hDec Q X hp lit h hM F0 F_cur vs vsM R off2 end2
                    mMid hb0 hlen0 hdm0 hlit_lt hoff2_eq (by rw [hend2_eq, hsz2_eq])
                    (by rw [hend2_eq, hoff2_eq, hsz2_eq]; exact hbd2)
                    hfrM hbM hlenM hwM hndM hl0M hmM hQ
            · intro _ hMid
              exact dpu_loop1_wp Γ F hF hUnit hDec Q X hp off1 end1 nl32 h F0 F_cur vs R _ m hb0
                hlen0 hw0 hnd0 hl0 hdm0 hnl_lt hnl_ent hoff1_eq (by rw [hend1_eq, hsz1_eq])
                (by rw [hend1_eq, hoff1_eq, hsz1_eq]; exact hbd1) hm0 hMid hQ

/-- Unframed small-footprint WP soundness proof for `kissat_dense_propagate_unit`. -/
public theorem kissat_dense_propagate_unit_wp (Γ : Env)
    (hUnit : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hDec : Γ.Has "kissat_dec_clause_count" decClauseCountSpec) :
    ∀ a m Q X, densePropagateUnitSpec a m Q X →
      Func.wp Γ kissat_dense_propagate_unit_body a m Q X :=
  fun a m Q X hs =>
    kissat_dense_propagate_unit_wp_framed Γ denseEmpFrame
      (fun hp h h' hf => denseEmpFrame_cfgEq hp h h' hf.cfg) hUnit hDec
      a m Q X (densePropUnitSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
