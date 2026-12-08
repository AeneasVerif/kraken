/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Spec.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Spec.Reduce.kissat_reduce
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Search.SearchCalls
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.ControlComb

/-!
# Post-Propagate Maintenance Stages for `kissat_search` (`Proofs.Search.SearchStages`)

Modular FrameCalc WP proofs for the `8` maintenance stages of `kissat_search`: `decide`,
`simplify(false, true)`, `simplify(true, false)`, `rephase`, `reorder`, `restart`, `mode_switch`,
and `reduce` (`set_option framecalc.check true`, zero `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Search

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Search

/-- Shared return obligation for `kissat_search` stages (with frame predicate `F`). -/
@[expose] public def SearchPostQ (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (hp : BitVec 64) (h0 : FullHdr) (R : Mem 64 → Prop)
    (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
    M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
    ArrLensOk h' searchArrs vs' → (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
    (r = 20#64 → F0.Unsat) → (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
    (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' → Q (r, ()) m'

private theorem searchMeasure_lt_of_fuel_rel {hs h' : FullHdr}
    (hmv : h'.max_vars = hs.max_vars) (hb' : SearchHdrBounds h')
    (hfl : h'.fuel.toNat < hs.fuel.toNat) :
    searchMeasure h' < searchMeasure hs := by
  unfold searchMeasure
  have h1 := hb'.dense.trail_end_le
  have h2 := hb'.dense.cur_vars_le
  rw [hmv] at h2 ⊢
  have hm : h'.fuel.toNat + 1 ≤ hs.fuel.toNat := hfl
  have hmul := Nat.mul_le_mul_right (2 * hs.max_vars.toNat + 4) hm
  rw [Nat.add_mul, Nat.one_mul] at hmul
  split <;> split <;> omega

private theorem searchMeasure_lt_of_trail_rel {hs h' : FullHdr}
    (hmv : h'.max_vars = hs.max_vars) (hb' : SearchHdrBounds h')
    (hfl : h'.fuel.toNat ≤ hs.fuel.toNat)
    (hc0 : h'.cur_level ≠ 0#64)
      (hte : hs.cur_level = 0#64 ∨ hs.trail_end.toNat < h'.trail_end.toNat) :
    searchMeasure h' < searchMeasure hs := by
  unfold searchMeasure
  have h1 := hb'.dense.trail_end_le
  have h2 := hb'.dense.cur_vars_le
  rw [hmv] at h2 ⊢
  rcases Nat.eq_or_lt_of_le hfl with heq | hlt
  · rw [heq, ite_eq_right hc0]
    rcases hte with hcs0 | hlt_te
    · rw [hcs0, ite_eq_left rfl]; omega
    · split <;> omega
  · have hm : h'.fuel.toNat + 1 ≤ hs.fuel.toNat := hlt
    have hmul := Nat.mul_le_mul_right (2 * hs.max_vars.toNat + 4) hm
    rw [Nat.add_mul, Nat.one_mul] at hmul
    split <;> split <;> omega

public abbrev decFuelExpr (h : Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 168)) fun p =>
    .load i64 (Arg.var p.fst) fun ld =>
      .let_ (op2 (.sub i64) (Arg.var ld) (Arg.imm 1)) fun q =>
        .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 168)) fun r =>
          .store (t := i64) (Arg.var q.fst) (Arg.var r.fst) k

public abbrev setStableZeroExpr (h : Val i64) (k : Expr Val Cont [i64]) :
    Expr Val Cont [i64] :=
  .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 552)) fun p =>
    .store (t := i64) (Arg.imm 0) (Arg.var p.fst) k

public abbrev searchDecideExpr (h : Val i64) (J_el0 : Cont []) : Expr Val Cont [i64] :=
  .call (as := [i64]) (bs := [i64]) "kissat_decide" (Arg.var h, ()) fun p30 =>
    .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p30.fst, Arg.imm 0, ())) fun p31 =>
      .jnz (Arg.var p31.fst)
        (setStableZeroExpr h
          (.group (sig := [[i64]])
            (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) .nil)
            (fun Js =>
              .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 792)) fun p =>
                .load i64 (Arg.var p.fst) fun ld =>
                  .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p =>
                    .jnz (Arg.var p.fst) (.jump Js.fst (Arg.imm 10, ()))
                      (.jump Js.fst (Arg.imm 0, ())))))
        (.jump J_el0 ())

public abbrev searchElimExpr (h ls : Val i64) (J_pr0 : Cont []) :
    Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => .jump J_pr0 ()) .nil)
    (fun Js =>
      .group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => searchDecideExpr h Js.fst) .nil)
        (fun Js6 =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p29 =>
            .load i64 (Arg.var p29.fst) fun ld =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.var ls, ())) fun p30 =>
                .jnz (Arg.var p30.fst)
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p31 =>
                    .load i64 (Arg.var p31.fst) fun ld =>
                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 992)) fun p32 =>
                        .load i64 (Arg.var p32.fst) fun ld1 =>
                          .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                            (Arg.var ld, Arg.var ld1, ())) fun p33 =>
                            .jnz (Arg.var p33.fst)
                              (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 488)) fun p34 =>
                                .load i64 (Arg.var p34.fst) fun ld =>
                                  .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 504)) fun p35 =>
                                    .load i64 (Arg.var p35.fst) fun ld2 =>
                                      .let_ (op2 (.add i64) (Arg.var ld) (Arg.var ld2)) fun p36 =>
                                        .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                                          (Arg.var p36.fst, Arg.imm 0, ())) fun p37 =>
                                          .jnz (Arg.var p37.fst)
                                            (.call (as := [i64]) (bs := [.bool])
                                              "kissat_has_elim_candidates" (Arg.var h, ())
                                              fun p38 =>
                                              .jnz (Arg.var p38.fst)
                                                (decFuelExpr h
                                                  (.call (as := [i64, .bool, .bool]) (bs := [i64])
                                                    "kissat_simplify"
                                                    (Arg.var h, Arg.imm false, Arg.imm true, ())
                                                    fun p =>
                                                    .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                                      (Arg.var p.fst, Arg.imm 20, ())) fun p41 =>
                                                      .jnz (Arg.var p41.fst)
                                                        (setStableZeroExpr h
                                                          (.ret (Arg.imm 20, ())))
                                                        (.let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                                          (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                                          .jnz (Arg.var p.fst)
                                                            (setStableZeroExpr h
                                                              (.ret (Arg.imm 0, ())))
                                                            (.jump Js.fst ()))))
                                                (.jump Js6.fst ()))
                                            (.jump Js6.fst ()))
                              (.jump Js6.fst ()))
                  (.jump Js6.fst ())))

public abbrev searchProbeExpr (h ls : Val i64) (J_rp0 : Cont []) :
    Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => .jump J_rp0 ()) .nil)
    (fun Js =>
      .group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => searchElimExpr h ls Js.fst) .nil)
        (fun Js5 =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p28 =>
            .load i64 (Arg.var p28.fst) fun ld =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.var ls, ())) fun p29 =>
                .jnz (Arg.var p29.fst)
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p30 =>
                    .load i64 (Arg.var p30.fst) fun ld =>
                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 976)) fun p31 =>
                        .load i64 (Arg.var p31.fst) fun ld1 =>
                          .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                            (Arg.var ld, Arg.var ld1, ())) fun p32 =>
                            .jnz (Arg.var p32.fst)
                              (decFuelExpr h
                                (.call (as := [i64, .bool, .bool]) (bs := [i64])
                                  "kissat_simplify"
                                  (Arg.var h, Arg.imm true, Arg.imm false, ()) fun p =>
                                  .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                    (Arg.var p.fst, Arg.imm 20, ())) fun p36 =>
                                    .jnz (Arg.var p36.fst)
                                      (setStableZeroExpr h (.ret (Arg.imm 20, ())))
                                      (.let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                        (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                        .jnz (Arg.var p.fst)
                                          (setStableZeroExpr h (.ret (Arg.imm 0, ())))
                                          (.jump Js.fst ()))))
                              (.jump Js5.fst ()))
                  (.jump Js5.fst ())))

public abbrev searchRephaseExpr (h nr rc ls : Val i64) (J_ro : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[]])
    (fun _ => Blocks.cons (fun _ => .jump J_ro (Arg.var nr, Arg.var rc, ())) .nil)
    (fun Js =>
      .group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => searchProbeExpr h ls Js.fst) .nil)
        (fun Js4 =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 552)) fun p27 =>
            .load i64 (Arg.var p27.fst) fun ld =>
              .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p28 =>
                .jnz (Arg.var p28.fst)
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p29 =>
                    .load i64 (Arg.var p29.fst) fun ld =>
                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 664)) fun p30 =>
                        .load i64 (Arg.var p30.fst) fun ld1 =>
                          .let_ (Op.mk (.cmp .ugt i64 .bool rfl)
                            (Arg.var ld, Arg.var ld1, ())) fun p31 =>
                            .jnz (Arg.var p31.fst)
                              (decFuelExpr h
                                (.call (as := [i64]) (bs := []) "kissat_rephase"
                                  (Arg.var h, ()) fun _ => .jump Js.fst ()))
                              (.jump Js4.fst ()))
                  (.jump Js4.fst ())))

public abbrev searchReorderExpr (h nr rc ls : Val i64) (J_rst : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun _ => Blocks.cons (fun p => .jump J_rst (Arg.var p.fst, Arg.var p.snd.fst, ())) .nil)
    (fun Js =>
      .group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => searchRephaseExpr h nr rc ls Js.fst) .nil)
        (fun Js3 =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 160)) fun p26 =>
            .load i64 (Arg.var p26.fst) fun ld =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p27 =>
                .jnz (Arg.var p27.fst)
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p28 =>
                    .load i64 (Arg.var p28.fst) fun ld =>
                      .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                        (Arg.var ld, Arg.var nr, ())) fun p29 =>
                        .jnz (Arg.var p29.fst)
                          (.let_ (op2 (.add i64) (Arg.var rc) (Arg.imm 1)) fun p30 =>
                            .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p31 =>
                              .load i64 (Arg.var p31.fst) fun ld =>
                                .let_ (op2 (.mul i64) (Arg.imm 10000) (Arg.var p30.fst)) fun p32 =>
                                  .let_ (op2 (.add i64) (Arg.var ld) (Arg.var p32.fst)) fun p33 =>
                                    decFuelExpr h
                                      (.call (as := [i64, i64]) (bs := [i64]) "kissat_reorder"
                                        (Arg.var h, Arg.imm 256, ()) fun _ =>
                                        .jump Js.fst (Arg.var p33.fst, Arg.var p30.fst, ())))
                          (.jump Js3.fst ()))
                  (.jump Js3.fst ())))

public abbrev searchRestartExpr (h nr rc ls : Val i64) (J_nr_rc : Cont [i64, i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun _ => Blocks.cons (fun p => .jump J_nr_rc (Arg.var p.fst, Arg.var p.snd.fst, ())) .nil)
    (fun Js =>
      .call (as := [i64]) (bs := [i64]) "kissat_restarting" (Arg.var h, ()) fun p24 =>
        .let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var p24.fst, Arg.imm 0, ())) fun p25 =>
          .jnz (Arg.var p25.fst)
            (decFuelExpr h
              (.call (as := [i64]) (bs := []) "kissat_restart" (Arg.var h, ()) fun _ =>
                .jump Js.fst (Arg.var nr, Arg.var rc, ())))
            (searchReorderExpr h nr rc ls Js.fst))

public abbrev searchModeExpr (h nr rc ls : Val i64) (J_outer : Cont [i64, i64, i64]) :
    Expr Val Cont [i64] :=
  .group (sig := [[i64, i64]])
    (fun _ => Blocks.cons (fun p =>
      .jump J_outer (Arg.var p.fst, Arg.var p.snd.fst, Arg.var ls, ())) .nil)
    (fun Js =>
      .group (sig := [[i32]])
        (fun _ => Blocks.cons (fun p22 =>
          .let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var p22.fst, Arg.imm 0, ())) fun p23 =>
            .jnz (Arg.var p23.fst)
              (decFuelExpr h
                (.call (as := [i64]) (bs := []) "kissat_switch_search_mode" (Arg.var h, ()) fun _ =>
                  .jump Js.fst (Arg.var nr, Arg.var rc, ())))
              (searchRestartExpr h nr rc ls Js.fst)) .nil)
        (fun JsM =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 552)) fun p22 =>
            .load i64 (Arg.var p22.fst) fun ld =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p23 =>
                .jnz (Arg.var p23.fst)
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p24 =>
                    .load i64 (Arg.var p24.fst) fun ld =>
                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 576)) fun p =>
                        .load i64 (Arg.var p.fst) fun ld1 =>
                          .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                            (Arg.var ld, Arg.var ld1, ())) fun p =>
                            .let_ (Op.mk (.ofBool 32) (Arg.var p.fst, ())) fun p =>
                              .jump JsM.fst (Arg.var p.fst, ()))
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 600)) fun p24 =>
                    .load i64 (Arg.var p24.fst) fun ld =>
                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 584)) fun p =>
                        .load i64 (Arg.var p.fst) fun ld1 =>
                          .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                            (Arg.var ld, Arg.var ld1, ())) fun p =>
                            .let_ (Op.mk (.ofBool 32) (Arg.var p.fst, ())) fun p =>
                              .jump JsM.fst (Arg.var p.fst, ()))))

public abbrev searchPostPropExpr (h nr rc ls : Val i64)
    (J_loop : Cont [i64, i64, i64]) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i64, i64]])
    (fun _ => Blocks.cons (fun p =>
      .jump J_loop (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p.snd.snd.fst, ())) .nil)
    (fun Js =>
      .group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => searchModeExpr h nr rc ls Js.fst) .nil)
        (fun Js1 =>
          .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 496)) fun p21 =>
            .load i64 (Arg.var p21.fst) fun ld =>
              .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.imm 0, ())) fun p22 =>
                .jnz (Arg.var p22.fst)
                  (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p23 =>
                    .load i64 (Arg.var p23.fst) fun ld =>
                      .let_ (op2 (.add i64) (Arg.var h) (Arg.imm 680)) fun p24 =>
                        .load i64 (Arg.var p24.fst) fun ld1 =>
                          .let_ (Op.mk (.cmp .uge i64 .bool rfl)
                            (Arg.var ld, Arg.var ld1, ())) fun p25 =>
                            .jnz (Arg.var p25.fst)
                              (.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 336)) fun p26 =>
                                .load i64 (Arg.var p26.fst) fun ld =>
                                  decFuelExpr h
                                    (.call (as := [i64, .bool]) (bs := [i64]) "kissat_reduce"
                                      (Arg.var h, Arg.imm false, ()) fun p =>
                                      .let_ (Op.mk (.cmp .eq i64 .bool rfl)
                                        (Arg.var p.fst, Arg.imm 20, ())) fun p30 =>
                                        .jnz (Arg.var p30.fst)
                                          (setStableZeroExpr h (.ret (Arg.imm 20, ())))
                                          (.let_ (Op.mk (.cmp .ne i64 .bool rfl)
                                            (Arg.var p.fst, Arg.imm 1, ())) fun p =>
                                            .jnz (Arg.var p.fst)
                                              (setStableZeroExpr h (.ret (Arg.imm 0, ())))
                                              (.jump Js.fst
                                                (Arg.var nr, Arg.var rc, Arg.var ld, ())))))
                              (.jump Js1.fst ()))
                  (.jump Js1.fst ())))

/-- Lifts `Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h searchArrs vs ⋆ swpSchedRegion h ⋆
F hp h ⋆ R` across `h.CfgEq h'` into `SearchMem hp h' ext vs ⋆ F hp h' ⋆ R`. -/
public theorem searchFrame_set_hdr
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    {hp : BitVec 64} (h h' : FullHdr) {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} (hc : h.CfgEq h')
    (hm : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h searchArrs vs ⋆ swpSchedRegion h ⋆
      F hp h ⋆ R) m) :
    (SearchMem hp h' ext vs ⋆ F hp h' ⋆ R) m := by
  have hm1 : (SearchMem hp h' ext vs ⋆ (F hp h ⋆ R)) m := by
    unfold SearchMem
    rw [← ArrSet.congr_hdr hc, swpSchedRegion_cfgEq hc]
    exact sep_cast hm (by ac_rfl)
  exact sep_cast (sep_mono_r (P := SearchMem hp h' ext vs) (Q := F hp h ⋆ R)
    (Q' := F hp h' ⋆ R) (fun _ hx => sep_mono (fun _ hy => hF hp h h' (.of_cfgEq hc) _ hy) hx)
    hm1) (by ac_rfl)

public theorem searchPostQ_set_stable
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    {F0 : CNF Nat} {hp : BitVec 64} {h0 h' : FullHdr} {ext' : List (BitVec 64)}
    {vs' : ArrVals} {R : Mem 64 → Prop} {Q : Post [i64]} {r : BitVec 64} {m' : Mem 64}
    (hk : SearchPostQ F F0 hp h0 R Q)
    (hm6' : M6Geom hp ext') (hcomp' : CompactCfgCompat h0 h')
    (hb' : SearchHdrBounds h') (hl' : ArrLensOk h' searchArrs vs')
    (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64)
    (h20 : r = 20#64 → F0.Unsat)
    (h10 : r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat)
    (hm' : (Eq ((h'.set_stable 0#64).At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
      ArrSet h' searchArrs vs' ⋆ swpSchedRegion h' ⋆ F hp h' ⋆ R) m') :
    Q (r, ()) m' := by
  let hs := h'.set_stable 0#64
  have hvs : searchView hs = searchView h' := rfl
  exact hk r hs ext' vs' m' hm6' (hcomp'.trans (.of_cfgEq rfl))
    (searchHdrBounds_of_view hvs hb') (arrLensOk_of_cfgEq rfl hl') hr h20 h10
    (searchFrame_set_hdr hF h' hs rfl hm')

private theorem cfgEq_of_view {h h' : FullHdr} (hv : searchView h' = searchView h) :
    h.CfgEq h' :=
  congrArg SearchCoreView.cfg hv

private def StageBackInv (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (hp : BitVec 64) (h0 hs : FullHdr)
    (R : Mem 64 → Prop) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
    (m' : Mem 64) : Prop :=
  M6Geom hp ext' ∧ CompactCfgCompat h0 h' ∧ SearchHdrBounds h' ∧ ArrLensOk h' searchArrs vs' ∧
  SearchSparseInv F0 h' vs' ∧ searchMeasure h' < searchMeasure hs ∧
  (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m'

private theorem search_decide_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {J_el0 : Cont []}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ h' ext' vs' m', StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_el0 () m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchDecideExpr hp J_el0) m := by
  dsimp only [searchDecideExpr]
  refine wp_call_of_spec _ _ ?_
  dsimp only [vals, Arg.val]
  apply hDec
  refine ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, ?_⟩
  intro r h' ext' vs' m' hm6' hce' hb' hl' hsp' hfl' hr h1 hm'
  have hm'_pre := hm'
  unfold SearchMem at hm'
  sym =>
    fsteps_nogrp
    · ftactic =>
        let hs' := h'.set_stable 0#64
        have hvs' : searchView hs' = searchView h' := rfl
        refine wp_join_state (fun rv : BitVec 64 => (rv, ()))
          (fun rv m'' => (SearchMem hp hs' ext' vs' ⋆ F hp hs' ⋆ R) m'' ∧
            (rv = 0#64 ∨ rv = 10#64)) ?_ ?_
        · intro _ rv m'' ⟨hm'', hrv⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              obtain ⟨_, hw'⟩ := hsp'
              exact hk rv hs' ext' vs' m'' hm6'
                ((hcomp.trans (.of_cfgEq hce')).trans (.of_cfgEq rfl))
                (searchHdrBounds_of_view hvs' hb') (arrLensOk_of_cfgEq rfl hl')
                (by rcases hrv with rfl | rfl; exact .inl rfl; exact .inr (.inl rfl))
                (fun h => by rcases hrv with rfl | rfl <;> exact absurd h (by decide))
                (fun _ => hw'.extend_len_le) hm''
        · intro J hJ
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨searchFrame_set_hdr hF h' hs' rfl (by framecalc), .inr rfl⟩
            · ftactic => exact ⟨searchFrame_set_hdr hF h' hs' rfl (by framecalc), .inl rfl⟩
    · ftactic =>
        have ⟨hc', hte'⟩ := h1 (Or.resolve_left hr (by assumption))
        have hcomp' := hcomp.trans (.of_cfgEq hce')
        have hfl'_le : h'.fuel.toNat ≤ hs.fuel.toNat := hfl'.symm ▸ hfl_le
        have hc0 : h'.cur_level ≠ 0#64 := fun he => by rw [he] at hc'; simp at hc'
        have hlt := searchMeasure_lt_of_trail_rel
          (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb' hfl'_le hc0
          (hte_le.elim Or.inl fun hle => Or.inr (by omega))
        exact hBack h' ext' vs' m' ⟨hm6', hcomp', hb', hl', hsp', hlt, hm'_pre⟩

private theorem search_elim_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {ls : BitVec 64}
    {J_pr0 : Cont []}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ h' ext' vs' m', StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_pr0 () m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchElimExpr hp ls J_pr0) m := by
  dsimp only [searchElimExpr]
  refine wp_join0 (fun m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ m' ⟨h', ext', vs', hinv⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack h' ext' vs' m' hinv
  · intro Jel hJel
    refine wp_join0 (fun m' => (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m') ?_ ?_
    · intro _ m' hm'
      exact search_decide_wp hF hDec hcs hm6 hcomp hb hl hsp hfl_le hte_le hm'
        (fun h' ext' vs' m'' hinv => hJel m'' ⟨h', ext', vs', hinv⟩) hk
    · intro _ _
      have hm_pre := hm
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hHasElim
            refine ⟨h, ext, vs, R, hb, hl, hm_pre, fun b m_c hm_c => ?_⟩
            have hm_c0 := hm_c
            unfold SearchMem at hm_c
            sym =>
              fsteps_nogrp
              · ftactic =>
                  let h1 := h.set_fuel (h.fuel - 1#64)
                  have hv1 : searchView h1 = searchView h := rfl
                  have hb1 := searchHdrBounds_of_view hv1 hb
                  have hl1 := arrLensOk_of_cfgEq rfl hl
                  have hsp1 := searchSparseInv_of_view hv1 hsp
                  have hfl1 := bv64_sub1_toNat_lt hfl0
                  have hcc1 : CompactCfgCompat h h1 := .of_cfgEq rfl
                  refine wp_call_of_spec _ _ ?_
                  dsimp only [vals, Arg.val]
                  apply hSimp
                  refine ⟨F0, h1, ext, vs, R, hm6, hb1, hl1, hsp1,
                    searchFrame_set_hdr hF h h1 rfl (by framecalc),
                    fun _ h' ext' vs' m' hm6' hc' hb' hl' _ hfl' h20 h1' hm' => ?_⟩
                  have hm'_pre := hm'
                  unfold SearchMem at hm'
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        exact searchPostQ_set_stable hF hk hm6' (hcomp.trans (hcc1.trans hc'))
                          hb' hl' (.inr (.inr rfl)) (fun _ => h20 (by assumption))
                          (fun h => absurd h (by decide)) (by framecalc)
                    · ftactic =>
                        exact searchPostQ_set_stable hF hk hm6' (hcomp.trans (hcc1.trans hc'))
                          hb' hl' (.inl rfl) (fun h => absurd h (by decide))
                          (fun h => absurd h (by decide)) (by framecalc)
                    · ftactic =>
                        have ⟨hsp', _⟩ := h1' (by assumption)
                        have hcomp' := hcomp.trans (hcc1.trans hc')
                        have hlt := searchMeasure_lt_of_fuel_rel
                          (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb'
                          (Nat.lt_of_le_of_lt hfl' (Nat.lt_of_lt_of_le hfl1 hfl_le))
                        exact ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'_pre⟩
              · ftactic => exact hm_c0
        · ftactic => exact hm_pre
        · ftactic => exact hm_pre
        · ftactic => exact hm_pre

private theorem search_probe_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {ls : BitVec 64}
    {J_rp0 : Cont []}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ h' ext' vs' m', StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_rp0 () m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchProbeExpr hp ls J_rp0) m := by
  dsimp only [searchProbeExpr]
  refine wp_join0 (fun m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ m' ⟨h', ext', vs', hinv⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack h' ext' vs' m' hinv
  · intro Jrp hJrp
    refine wp_join0 (fun m' => m' = m) ?_ ?_
    · intro _ m' hm_eq
      subst hm_eq
      exact search_elim_wp hF hDec hSimp hHasElim hcs hm6 hcomp hb hl hsp hfl0 hfl_le hte_le hm
        (fun h' ext' vs' m'' hinv => hJrp m'' ⟨h', ext', vs', hinv⟩) hk
    · intro _ _
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            let h1 := h.set_fuel (h.fuel - 1#64)
            have hv1 : searchView h1 = searchView h := rfl
            have hb1 := searchHdrBounds_of_view hv1 hb
            have hl1 := arrLensOk_of_cfgEq rfl hl
            have hsp1 := searchSparseInv_of_view hv1 hsp
            have hfl1 := bv64_sub1_toNat_lt hfl0
            have hcc1 : CompactCfgCompat h h1 := .of_cfgEq rfl
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hSimp
            refine ⟨F0, h1, ext, vs, R, hm6, hb1, hl1, hsp1,
              searchFrame_set_hdr hF h h1 rfl (by framecalc),
              fun _ h' ext' vs' m' hm6' hc' hb' hl' _ hfl' h20 h1' hm' => ?_⟩
            have hm'_pre := hm'
            unfold SearchMem at hm'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact searchPostQ_set_stable hF hk hm6' (hcomp.trans (hcc1.trans hc')) hb' hl'
                    (.inr (.inr rfl)) (fun _ => h20 (by assumption))
                    (fun h => absurd h (by decide)) (by framecalc)
              · ftactic =>
                  exact searchPostQ_set_stable hF hk hm6' (hcomp.trans (hcc1.trans hc')) hb' hl'
                    (.inl rfl) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (by framecalc)
              · ftactic =>
                  have ⟨hsp', _⟩ := h1' (by assumption)
                  have hcomp' := hcomp.trans (hcc1.trans hc')
                  have hlt := searchMeasure_lt_of_fuel_rel
                    (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb'
                    (Nat.lt_of_le_of_lt hfl' (Nat.lt_of_lt_of_le hfl1 hfl_le))
                  exact ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'_pre⟩
        · ftactic => rfl
        · ftactic => rfl

private theorem search_rephase_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {nr rc ls : BitVec 64} {J_ro : Cont [i64, i64]}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ nr' rc' h' ext' vs' m',
      StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_ro (nr', rc', ()) m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchRephaseExpr hp nr rc ls J_ro) m := by
  dsimp only [searchRephaseExpr]
  refine wp_join0 (fun m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ m' ⟨h', ext', vs', hinv⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack nr rc h' ext' vs' m' hinv
  · intro Jrp hJrp
    refine wp_join0 (fun m' => m' = m) ?_ ?_
    · intro _ m' hm_eq
      subst hm_eq
      exact search_probe_wp hF hDec hSimp hHasElim hcs hm6 hcomp hb hl hsp hfl0 hfl_le hte_le hm
        (fun h' ext' vs' m'' hinv => hJrp m'' ⟨h', ext', vs', hinv⟩) hk
    · intro _ _
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            let h1 := h.set_fuel (h.fuel - 1#64)
            have hv1 : searchView h1 = searchView h := rfl
            have hb1 := searchHdrBounds_of_view hv1 hb
            have hl1 := arrLensOk_of_cfgEq rfl hl
            have hsp1 := searchSparseInv_of_view hv1 hsp
            have hfl1 := bv64_sub1_toNat_lt hfl0
            have hcc1 : CompactCfgCompat h h1 := .of_cfgEq rfl
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hRephase
            refine ⟨F0, h1, ext, vs, R, hm6, hb1, hl1, hsp1,
              searchFrame_set_hdr hF h h1 rfl (by framecalc),
              ?_⟩
            intro h' ext' vs' m' hm6' hce' hb' hl' hsp' _ hfl' hm'
            have hcomp' := hcomp.trans (hcc1.trans (.of_cfgEq hce'))
            have hlt := searchMeasure_lt_of_fuel_rel
              (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb'
              (Nat.lt_of_le_of_lt hfl' (Nat.lt_of_lt_of_le hfl1 hfl_le))
            sym =>
              fsteps_nogrp
              ftactic => exact ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'⟩
        · ftactic => rfl
        · ftactic => rfl

private theorem search_reorder_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    (hReorder : Γ.Has "kissat_reorder" (reorderSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {nr rc ls : BitVec 64} {J_rst : Cont [i64, i64]}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ nr' rc' h' ext' vs' m',
      StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_rst (nr', rc', ()) m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchReorderExpr hp nr rc ls J_rst) m := by
  dsimp only [searchReorderExpr]
  refine wp_join_state (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (fun _ m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ ⟨nr', rc'⟩ m' ⟨h', ext', vs', hinv⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack nr' rc' h' ext' vs' m' hinv
  · intro Jro hJro
    refine wp_join0 (fun m' => m' = m) ?_ ?_
    · intro _ m' hm_eq
      subst hm_eq
      exact search_rephase_wp hF hDec hSimp hHasElim hRephase hcs hm6 hcomp hb hl hsp hfl0 hfl_le
        hte_le hm
        (fun nr' rc' h' ext' vs' m'' hinv => hJro (nr', rc') m'' ⟨h', ext', vs', hinv⟩) hk
    · intro _ _
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            let h1 := h.set_fuel (h.fuel - 1#64)
            have hv1 : searchView h1 = searchView h := rfl
            have hb1 := searchHdrBounds_of_view hv1 hb
            have hl1 := arrLensOk_of_cfgEq rfl hl
            have hsp1 := searchSparseInv_of_view hv1 hsp
            have hfl1 := bv64_sub1_toNat_lt hfl0
            have hcc1 : CompactCfgCompat h h1 := .of_cfgEq rfl
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hReorder
            refine ⟨F0, h1, ext, vs, R, hm6, hb1, hl1, hsp1,
              searchFrame_set_hdr hF h h1 rfl (by framecalc),
              ?_⟩
            intro _ h' ext' vs' m' hm6' hce' hb' hl' hsp' _ hfl' hm'
            have hcomp' := hcomp.trans (hcc1.trans (.of_cfgEq hce'))
            have hlt := searchMeasure_lt_of_fuel_rel
              (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb'
              (hfl'.symm ▸ Nat.lt_of_lt_of_le hfl1 hfl_le)
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJro (_, _) m' ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'⟩
        · ftactic => rfl
        · ftactic => rfl

private theorem search_restart_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    (hReorder : Γ.Has "kissat_reorder" (reorderSpecWith F))
    (hRestarting : Γ.Has "kissat_restarting" (searchRestartingSpecWith F))
    (hRestart : Γ.Has "kissat_restart" (restartSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {nr rc ls : BitVec 64} {J_nr_rc : Cont [i64, i64]}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ nr' rc' h' ext' vs' m',
      StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_nr_rc (nr', rc', ()) m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchRestartExpr hp nr rc ls J_nr_rc) m := by
  dsimp only [searchRestartExpr]
  refine wp_join_state (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (fun _ m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ ⟨nr', rc'⟩ m' ⟨h', ext', vs', hinv⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack nr' rc' h' ext' vs' m' hinv
  · intro Jrst hJrst
    refine wp_call_of_spec _ _ ?_
    dsimp only [vals, Arg.val]
    apply hRestarting
    refine ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, ?_⟩
    intro _ h1 ext1 vs1 m1 hm61 hv1 hfl1 _ hl1 hsp1 hm1
    have hce1 : h.CfgEq h1 := cfgEq_of_view hv1
    have hb1 := searchHdrBounds_of_view hv1 hb
    have hte1 : h1.trail_end = h.trail_end := congrArg SearchCoreView.trail_end hv1
    have hcomp1 := hcomp.trans (.of_cfgEq hce1)
    have hfl1_nz : h1.fuel ≠ 0#64 := hfl1.symm ▸ hfl0
    have hfl1_le : h1.fuel.toNat ≤ hs.fuel.toNat := by rw [hfl1]; exact hfl_le
    have hte1_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h1.trail_end.toNat :=
      hte_le.elim Or.inl fun h => Or.inr (by rw [hte1]; exact h)
    sym =>
      fsteps_nogrp
      · ftactic =>
          let h2 := h1.set_fuel (h1.fuel - 1#64)
          have hv2 : searchView h2 = searchView h1 := rfl
          have hb2 := searchHdrBounds_of_view hv2 hb1
          have hl2 := arrLensOk_of_cfgEq rfl hl1
          have hsp2 := searchSparseInv_of_view hv2 hsp1
          have hfl2 := bv64_sub1_toNat_lt hfl1_nz
          have hcc2 : CompactCfgCompat h1 h2 := .of_cfgEq rfl
          refine wp_call_of_spec _ _ ?_
          dsimp only [vals, Arg.val]
          apply hRestart
          refine ⟨F0, h2, ext1, vs1, R, hm61, hb2, hl2, hsp2,
            searchFrame_set_hdr hF h1 h2 rfl (by framecalc), ?_⟩
          intro h' ext' vs' m' hm6' hce' hb' hl' hsp' hfl' _ hm'
          have hcomp' := hcomp1.trans (hcc2.trans (.of_cfgEq hce'))
          have hfl'_lt : h'.fuel.toNat < hs.fuel.toNat := by
            have h12 : h2.fuel.toNat < h1.fuel.toNat := hfl2
            rw [← hfl'] at h12
            omega
          have hlt := searchMeasure_lt_of_fuel_rel
            (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb' hfl'_lt
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hJrst (nr, rc) m' ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'⟩
      · ftactic =>
          exact search_reorder_wp hF hDec hSimp hHasElim hRephase hReorder hcs hm61 hcomp1 hb1 hl1
            hsp1 hfl1_nz hfl1_le hte1_le hm1
            (fun nr' rc' h' ext' vs' m'' hinv => hJrst (nr', rc') m'' ⟨h', ext', vs', hinv⟩) hk

private theorem search_mode_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    (hReorder : Γ.Has "kissat_reorder" (reorderSpecWith F))
    (hRestarting : Γ.Has "kissat_restarting" (searchRestartingSpecWith F))
    (hRestart : Γ.Has "kissat_restart" (restartSpecWith F))
    (hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {nr rc ls : BitVec 64} {J_outer : Cont [i64, i64, i64]}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ nr' rc' ls' h' ext' vs' m',
      StageBackInv F F0 hp h0 hs R h' ext' vs' m' → J_outer (nr', rc', ls', ()) m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchModeExpr hp nr rc ls J_outer) m := by
  dsimp only [searchModeExpr]
  refine wp_join_state (fun st : BitVec 64 × BitVec 64 => (st.1, st.2, ()))
    (fun _ m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ ⟨nr', rc'⟩ m' ⟨h', ext', vs', hinv⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack nr' rc' ls h' ext' vs' m' hinv
  · intro Jnr hJnr
    refine wp_join_state (fun b : BitVec 32 => (b, ())) (fun _ m' => m' = m) ?_ ?_
    · intro _ _ m' hm_eq
      subst hm_eq
      have hm_pre := hm
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            let h1 := h.set_fuel (h.fuel - 1#64)
            have hv1 : searchView h1 = searchView h := rfl
            have hb1 := searchHdrBounds_of_view hv1 hb
            have hl1 := arrLensOk_of_cfgEq rfl hl
            have hsp1 := searchSparseInv_of_view hv1 hsp
            have hfl1 := bv64_sub1_toNat_lt hfl0
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hSwitch
            refine ⟨F0, h1, ext, vs, R, hm6, hb1, hl1, hsp1,
              searchFrame_set_hdr hF h h1 rfl (by framecalc), ?_⟩
            · intro h' ext' vs' m' hm6' hv' hfl' _ hl' hsp' hm'
              have hce' : h1.CfgEq h' := cfgEq_of_view hv'
              have hb' := searchHdrBounds_of_view hv' hb1
              have hcomp' := hcomp.trans (.of_cfgEq hce')
              have hfl'_lt : h'.fuel.toNat < hs.fuel.toNat := by
                rw [hfl']; exact Nat.lt_of_lt_of_le hfl1 hfl_le
              have hlt := searchMeasure_lt_of_fuel_rel
                (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb' hfl'_lt
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact hJnr (nr, rc) m' ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'⟩
        · ftactic =>
            exact search_restart_wp hF hDec hSimp hHasElim hRephase hReorder hRestarting hRestart
              hcs hm6 hcomp hb hl hsp hfl0 hfl_le hte_le hm_pre
              (fun nr' rc' h' ext' vs' m'' hinv => hJnr (nr', rc') m'' ⟨h', ext', vs', hinv⟩) hk
    · intro _ _
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic => rfl
        · ftactic => rfl

/-- FrameCalc WP proof for the post-propagate maintenance stage chain of `kissat_search`. -/
public theorem search_post_prop_wp {Γ : Env}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactCfgFrame F)
    (hDec : Γ.Has "kissat_decide" (decideSpecWith F))
    (hSimp : Γ.Has "kissat_simplify" (searchSimplifySpecWith F))
    (hHasElim : Γ.Has "kissat_has_elim_candidates" (searchHasElimCandsSpecWith F))
    (hRephase : Γ.Has "kissat_rephase" (rephaseSpecWith F))
    (hReorder : Γ.Has "kissat_reorder" (reorderSpecWith F))
    (hRestarting : Γ.Has "kissat_restarting" (searchRestartingSpecWith F))
    (hRestart : Γ.Has "kissat_restart" (restartSpecWith F))
    (hSwitch : Γ.Has "kissat_switch_search_mode" (searchM6ScalarSpecWith [] F))
    (hReduce : Γ.Has "kissat_reduce" (searchReduceSpecWith F))
    {hp : BitVec 64} {F0 : CNF Nat} {h0 hs h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {nr rc ls : BitVec 64} {J_loop : Cont [i64, i64, i64]}
    (hcs : CompactCfgCompat h0 hs) (hm6 : M6Geom hp ext) (hcomp : CompactCfgCompat h0 h)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h searchArrs vs)
    (hsp : SearchSparseInv F0 h vs) (hfl0 : h.fuel ≠ 0#64)
    (hfl_le : h.fuel.toNat ≤ hs.fuel.toNat)
    (hte_le : hs.cur_level = 0#64 ∨ hs.trail_end.toNat ≤ h.trail_end.toNat)
    (hm : (SearchMem hp h ext vs ⋆ F hp h ⋆ R) m)
    (hBack : ∀ nr' rc' ls' h' ext' vs' m',
      M6Geom hp ext' → CompactCfgCompat h0 h' → SearchHdrBounds h' →
      ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
      searchMeasure h' < searchMeasure hs → (SearchMem hp h' ext' vs' ⋆ F hp h' ⋆ R) m' →
      J_loop (nr', rc', ls', ()) m')
    (hk : SearchPostQ F F0 hp h0 R Q) :
    wp Γ Q X (searchPostPropExpr hp nr rc ls J_loop) m := by
  dsimp only [searchPostPropExpr]
  refine wp_join_state (fun st : BitVec 64 × BitVec 64 × BitVec 64 => (st.1, st.2.1, st.2.2, ()))
    (fun _ m' => ∃ h' ext' vs', StageBackInv F F0 hp h0 hs R h' ext' vs' m') ?_ ?_
  · intro _ ⟨nr', rc', ls'⟩ m' ⟨h', ext', vs', hm6', hc', hb', hl', hsp', hlt, hm'⟩
    sym =>
      fsteps_nogrp
      ftactic => exact hBack nr' rc' ls' h' ext' vs' m' hm6' hc' hb' hl' hsp' hlt hm'
  · intro Jout hJout
    refine wp_join0 (fun m' => m' = m) ?_ ?_
    · intro _ m' hm_eq
      subst hm_eq
      exact search_mode_wp hF hDec hSimp hHasElim hRephase hReorder hRestarting hRestart hSwitch
        hcs hm6 hcomp hb hl hsp hfl0 hfl_le hte_le hm
        (fun nr' rc' ls' h' ext' vs' m'' hinv => hJout (nr', rc', ls') m'' ⟨h', ext', vs', hinv⟩) hk
    · intro _ _
      unfold SearchMem at hm
      sym =>
        fsteps_nogrp
        · ftactic =>
            let h1 := h.set_fuel (h.fuel - 1#64)
            have hv1 : searchView h1 = searchView h := rfl
            have hb1 := searchHdrBounds_of_view hv1 hb
            have hl1 := arrLensOk_of_cfgEq rfl hl
            have hsp1 := searchSparseInv_of_view hv1 hsp
            have hfl1 := bv64_sub1_toNat_lt hfl0
            have hcc1 : CompactCfgCompat h h1 := .of_cfgEq rfl
            refine wp_call_of_spec _ _ ?_
            dsimp only [vals, Arg.val]
            apply hReduce
            refine ⟨rfl, F0, h1, ext, vs, R, hm6, hb1, hl1, hsp1,
              searchFrame_set_hdr hF h h1 rfl (by framecalc),
              fun _ h' ext' vs' m' hm6' hc' hb' hl' hsp' _ hfl' h20 hm' => ?_⟩
            have hm'_pre := hm'
            unfold SearchMem at hm'
            sym =>
              fsteps_nogrp
              · ftactic =>
                  exact searchPostQ_set_stable hF hk hm6' (hcomp.trans (hcc1.trans hc')) hb' hl'
                    (.inr (.inr rfl)) (fun _ => h20 (by assumption))
                    (fun h => absurd h (by decide)) (by framecalc)
              · ftactic =>
                  exact searchPostQ_set_stable hF hk hm6' (hcomp.trans (hcc1.trans hc')) hb' hl'
                    (.inl rfl) (fun h => absurd h (by decide))
                    (fun h => absurd h (by decide)) (by framecalc)
              · ftactic =>
                  have hcomp' := hcomp.trans (hcc1.trans hc')
                  have hlt := searchMeasure_lt_of_fuel_rel
                    (hcomp'.max_vars_eq.trans hcs.max_vars_eq.symm) hb'
                    (Nat.lt_of_le_of_lt hfl' (Nat.lt_of_lt_of_le hfl1 hfl_le))
                  exact hJout (nr, rc, _) m'
                    ⟨h', ext', vs', hm6', hcomp', hb', hl', hsp', hlt, hm'_pre⟩
        · ftactic => rfl
        · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Search
