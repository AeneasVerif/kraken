/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaTransLog
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

/-!
# Branch Helpers for `ca_log` (`Flint/Proofs/CaTransLogHelpers.lean`)

Modular FrameCalc WP helpers for `ca_log` (`Flint/Src/Ca.lean`):
- `caLog_rat_wp`: Branch 1 (non-zero, non-one rational prime splitting)
- `caLog_exp_finish_wp` & `caLog_exp_cert_wp`: Branch 3b (certified `log(exp(y)) = y + 2πik`)
- `caLog_exp_branch_wp`: Branch 3a (single `CA_EXT_EXP(y)` generator scan)
-/

set_option autoImplicit false
set_option maxRecDepth 2048
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Small Helpers & Shared AST Definitions -/

theorem arbSlot_ne_arbAt_tl {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm : (ArbSlot p ⋆ (ArbAt st p v ⋆ R)) m)
  obtain ⟨m1a, m1b, rfl, hd1, ⟨w0, _, _, hw1⟩, _⟩ := sep_iff.mp h1
  have hv1 := loadVal_of_memSub (memSub_union_left hd1) (loadVal_cell64 (by framecalc using hw1))
  have hMem1 : p ∈ m1a.union m1b := by
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv1
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  obtain ⟨m2a, m2c, rfl, hd2, hArf, _⟩ := sep_iff.mp h2
  obtain ⟨mv, rv, _, hArfSep⟩ := hArf
  obtain ⟨m2b, m2d, rfl, hd2b, ⟨mant, _, _, _, hM2⟩, _⟩ := sep_iff.mp hArfSep
  have hv2 := loadVal_of_memSub
    (memSub_trans (memSub_union_left hd2b) (memSub_union_left hd2))
    (loadVal_cell64 (by framecalc using hM2))
  have hMem2 : p ∈ (m2b.union m2d).union m2c := by
    simp only [loadVal, mem_loadInt_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv2
    obtain ⟨_, ⟨bs, hbs, _⟩, _⟩ := hv2
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      Mem.mem_of_loadBytes hbs (by decide : 0 < i64.bytes)
  exact (eq_empty_iff_forall_not_mem.mp hd p)
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hMem1, hMem2⟩)

theorem caLog_fieldArrayAt_split {st : PoolState} {p : BitVec 64} {fs : List CaFieldEntry}
    {i : Nat} (hi : i < fs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFieldArrayAt st p fs ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaFieldFullAt st (p + BitVec.ofNat 64 (96 * i)) (fs[i]'hi) ⋆ F) m := by
  have hsp : fs = fs.take i ++ (fs[i]'hi) :: fs.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i fs).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caFieldArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaFieldArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0⟩

theorem caLog_extArrayAt_split {st : PoolState} {p : BitVec 64} {es : List CaExtEntry}
    {i : Nat} (hi : i < es.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaExtArrayAt st p es ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (CaExtFullAt st (p + BitVec.ofNat 64 (224 * i)) (es[i]'hi) ⋆ F) m := by
  have hsp : es = es.take i ++ (es[i]'hi) :: es.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi]; exact (List.take_append_drop i es).symm
  obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp hm
  rw [hsp, caExtArrayAt_append, List.length_take_of_le (Nat.le_of_lt hi)] at h1
  simp only [CaExtArrayAt] at h1
  exact ⟨_, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩; framecalc using h0⟩

theorem acbAt_to_acbReads_tl {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : AcbReads st m p v := by
  obtain ⟨m1, _, rfl, hd, h1, _⟩ := sep_iff.mp hm
  exact ⟨m1, memSub_union_left hd, h1⟩

theorem caLog_fieldIdx_ne_zero_of_nf_mpoly {L : CaCtxLayout} {cs : CaCtxState} {fi : Nat}
    (hcsWf : cs.Wf L) (hNeQq : cs.fields[fi]? ≠ some .qq) (hLt : fi < cs.fields.length) :
    BitVec.ofNat 64 fi ≠ 0#64 := by
  have hfiNz : fi ≠ 0 := fun h0 => by
    subst h0; exact hNeQq hcsWf.2.2.2.2.1
  intro hBv
  have h1 := congrArg BitVec.toNat hBv
  have hCap := hcsWf.1.2.2.2.2.2.2.1
  have hLen := hcsWf.2.2.1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
  exact hfiNz h1

theorem rat_lt_zero_of_num_neg {q : Rat} (hlt : q.num < 0) : q < 0 := by
  have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have h2 : (0 : Rat) < -(q.num : Rat) := by
    have : (q.num : Rat) < ((0 : Int) : Rat) := Rat.intCast_lt_intCast.mpr hlt
    grind
  have h3 : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
  have h4 := Rat.mul_pos h2 (Rat.inv_pos.mpr h3)
  rw [h1, Rat.div_def]; grind

theorem rat_pos_of_num_pos {q : Rat} (hgt : 0 < q.num) : 0 < q := by
  have h1 : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have h2 : (0 : Rat) < (q.num : Rat) := by
    have : ((0 : Int) : Rat) < (q.num : Rat) := Rat.intCast_lt_intCast.mpr hgt
    simpa using this
  have h3 : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
  rw [h1, Rat.div_def]; exact Rat.mul_pos h2 (Rat.inv_pos.mpr h3)

@[expose] def caLogExpFinishExpr (ctx resPtr arenaPtr ic pic yPtr kBi : BitVec 64) :
    Expr Val Cont [i64] :=
  .load i64 (Arg.var kBi) fun kH =>
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var kH, Arg.imm 1, ()) } fun bk0 =>
  .jnz (Arg.var bk0.1)
    (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
      (Arg.var ctx, Arg.var resPtr, Arg.var yPtr, ()) fun rCp =>
     .ret (Arg.var rCp.1, ()))
    (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
      (Arg.var arenaPtr, Arg.imm 144, ()) fun kc =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var kc.1, Arg.imm 0, ()) } fun bkc =>
     .jnz (Arg.var bkc.1) (.ret (Arg.imm 0, ()))
       (.call (as := [i64, i64]) (bs := [i64]) "ca_pi" (Arg.var ctx, Arg.var pic, ()) fun rP =>
        .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rP.1, Arg.imm 0, ()) } fun bP =>
        .jnz (Arg.var bP.1) (.ret (Arg.imm 0, ()))
          (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
            (Arg.var ctx, Arg.var pic, Arg.var pic, Arg.var ic, ()) fun rM1 =>
           .let_ { code := .cmp .eq i64 .bool rfl,
                   args := (Arg.var rM1.1, Arg.imm 0, ()) } fun bM1 =>
           .jnz (Arg.var bM1.1) (.ret (Arg.imm 0, ()))
             (.let_ { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) } fun s2 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul_si"
                (Arg.var ctx, Arg.var pic, Arg.var pic, Arg.var s2.1, ()) fun rM2 =>
              .let_ { code := .cmp .eq i64 .bool rfl,
                      args := (Arg.var rM2.1, Arg.imm 0, ()) } fun bM2 =>
              .jnz (Arg.var bM2.1) (.ret (Arg.imm 0, ()))
                (.load i64 (Arg.var kBi) fun kH2 =>
                 .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpz"
                   (Arg.var ctx, Arg.var kc.1, Arg.var kH2, ()) fun rSZ =>
                 .let_ { code := .cmp .eq i64 .bool rfl,
                         args := (Arg.var rSZ.1, Arg.imm 0, ()) } fun bSZ =>
                 .jnz (Arg.var bSZ.1) (.ret (Arg.imm 0, ()))
                   (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                     (Arg.var ctx, Arg.var pic, Arg.var pic, Arg.var kc.1, ()) fun rM3 =>
                    .let_ { code := .cmp .eq i64 .bool rfl,
                            args := (Arg.var rM3.1, Arg.imm 0, ()) } fun bM3 =>
                    .jnz (Arg.var bM3.1) (.ret (Arg.imm 0, ()))
                      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                        (Arg.var ctx, Arg.var resPtr, Arg.var yPtr, Arg.var pic, ()) fun rAd =>
                       .ret (Arg.var rAd.1, ()))))))))

@[expose] def caLogExpCertExpr (ctx resPtr xPtr arenaPtr ic pic yPtr : BitVec 64) (Jfb : Cont []) :
    Expr Val Cont [i64] :=
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 80, ()) fun p44 =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 80, ()) fun p45 =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 80, ()) fun p46 =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 40, ()) fun p47 =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 40, ()) fun p48 =>
  .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
    (Arg.var arenaPtr, Arg.imm 8, ()) fun p49 =>
  .let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var p44.1, Arg.imm 0, ()) } fun b0 =>
  .jnz (Arg.var b0.1)
    (.let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var p45.1, Arg.imm 0, ()) } fun b1 =>
     .jnz (Arg.var b1.1)
       (.let_ { code := .cmp .ne i64 .bool rfl, args := (Arg.var p46.1, Arg.imm 0, ()) } fun b2 =>
        .jnz (Arg.var b2.1)
          (.let_
            { code := .cmp .ne i64 .bool rfl, args := (Arg.var p47.1, Arg.imm 0, ()) } fun b3 =>
           .jnz (Arg.var b3.1)
             (.let_
               { code := .cmp .ne i64 .bool rfl, args := (Arg.var p48.1, Arg.imm 0, ()) } fun b4 =>
              .jnz (Arg.var b4.1)
                (.let_
                  { code := .cmp .ne i64 .bool rfl, args := (Arg.var p49.1, Arg.imm 0, ()) }
                    fun b5 =>
                 .jnz (Arg.var b5.1)
                   (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                     (Arg.var ctx, Arg.var p44.1, Arg.var xPtr, Arg.imm 96, ()) fun r1 =>
                    .let_
                      { code := .cmp .ne i64 .bool rfl, args := (Arg.var r1.1, Arg.imm 0, ()) }
                        fun c1 =>
                    .jnz (Arg.var c1.1)
                      (.let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) } fun a1 =>
                       .load i64 (Arg.var a1.1) fun arb1 =>
                       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "acb_log"
                         (Arg.var arb1, Arg.var p45.1, Arg.var p44.1, Arg.imm 96, ()) fun r2 =>
                       .let_
                         { code := .cmp .ne i64 .bool rfl, args := (Arg.var r2.1, Arg.imm 0, ()) }
                           fun c2 =>
                       .jnz (Arg.var c2.1)
                         (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_eval_acb"
                           (Arg.var ctx, Arg.var p46.1, Arg.var yPtr, Arg.imm 96, ()) fun r3 =>
                          .let_
                            { code := .cmp .ne i64 .bool rfl, args :=
                              (Arg.var r3.1, Arg.imm 0, ()) } fun c3 =>
                          .jnz (Arg.var c3.1)
                            (.let_
                              { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) } fun a2 =>
                             .load i64 (Arg.var a2.1) fun arb2 =>
                             .let_
                               { code := .add i64, args := (Arg.var p45.1, Arg.imm 40, ()) }
                                 fun lIm =>
                             .let_
                               { code := .add i64, args := (Arg.var p46.1, Arg.imm 40, ()) }
                                 fun yIm =>
                             .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sub"
                               (Arg.var arb2, Arg.var p47.1, Arg.var lIm.1, Arg.var yIm.1,
                                 Arg.imm 96, ()) fun r4 =>
                             .let_
                               { code := .cmp .ne i64 .bool rfl, args :=
                                 (Arg.var r4.1, Arg.imm 0, ()) } fun c4 =>
                             .jnz (Arg.var c4.1)
                               (.let_
                                 { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
                                   fun a3 =>
                                .load i64 (Arg.var a3.1) fun arb3 =>
                                .call (as := [i64, i64, i64]) (bs := [i64]) "arb_const_pi"
                                  (Arg.var arb3, Arg.var p48.1, Arg.imm 96, ()) fun r5 =>
                                .let_
                                  { code := .cmp .ne i64 .bool rfl, args :=
                                    (Arg.var r5.1, Arg.imm 0, ()) } fun c5 =>
                                .jnz (Arg.var c5.1)
                                  (.let_
                                    { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
                                      fun a4 =>
                                   .load i64 (Arg.var a4.1) fun arb4 =>
                                   .let_
                                     { code := .sext 32 64, args := (Arg.imm (2 : BitVec 32), ()) }
                                       fun t2 =>
                                   .call (as := [i64, i64, i64, i64, i64])
                                     (bs := [i64]) "arb_mul_si"
                                     (Arg.var arb4, Arg.var p48.1, Arg.var p48.1, Arg.var t2.1,
                                       Arg.imm 96, ()) fun r6 =>
                                   .let_
                                     { code := .cmp .ne i64 .bool rfl, args :=
                                       (Arg.var r6.1, Arg.imm 0, ()) } fun c6 =>
                                   .jnz (Arg.var c6.1)
                                     (.let_
                                       { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
                                         fun a5 =>
                                      .load i64 (Arg.var a5.1) fun arb5 =>
                                      .call (as := [i64, i64, i64, i64, i64])
                                        (bs := [i64]) "arb_div"
                                        (Arg.var arb5, Arg.var p47.1, Arg.var p47.1, Arg.var p48.1,
                                          Arg.imm 96, ()) fun r7 =>
                                      .let_
                                        { code := .cmp .ne i64 .bool rfl, args :=
                                          (Arg.var r7.1, Arg.imm 0, ()) } fun c7 =>
                                      .jnz (Arg.var c7.1)
                                        (.let_
                                          { code := .add i64, args := (Arg.var ctx, Arg.imm 8, ()) }
                                            fun a6 =>
                                         .load i64 (Arg.var a6.1) fun arb6 =>
                                         .call (as := [i64, i64, i64])
                                           (bs := [i64]) "arb_get_unique_fmpz"
                                           (Arg.var arb6, Arg.var p49.1, Arg.var p47.1, ())
                                             fun r8 =>
                                         .let_
                                           { code := .cmp .ne i64 .bool rfl, args :=
                                             (Arg.var r8.1, Arg.imm 0, ()) } fun c8 =>
                                         .jnz (Arg.var c8.1)
                                           (caLogExpFinishExpr ctx resPtr arenaPtr ic pic yPtr
                                             p49.1)
                                           (.jump Jfb ()))
                                        (.jump Jfb ()))
                                     (.jump Jfb ()))
                                  (.jump Jfb ()))
                               (.jump Jfb ()))
                            (.jump Jfb ()))
                         (.jump Jfb ()))
                      (.jump Jfb ()))
                   (.jump Jfb ()))
                (.jump Jfb ()))
             (.jump Jfb ()))
          (.jump Jfb ()))
       (.jump Jfb ()))
    (.jump Jfb ())

/-! ## 2. Branch 1 Helper: Rational Prime-Splitting Log (`caLog_rat_wp`) -/

set_option maxHeartbeats 400000 in
theorem caLog_rat_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hLogPos : Γ.Has "ca_log_add_pos_int" caLogAddPosIntFullSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {q : Rat}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hqNz : q.num ≠ 0)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs resPtr xPtr (.rat q) R) m)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog (CReal.ofRat q, 0)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var L.arenaPtr, Arg.imm 144, ()) fun p8 =>
       .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var L.arenaPtr, Arg.imm 144, ()) fun p9 =>
       .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
        (Arg.var L.arenaPtr, Arg.imm 144, ()) fun p10 =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p8.1, Arg.imm 0, ()) } fun p11 =>
       .jnz (Arg.var p11.1) (.ret (Arg.imm 0, ()))
         (.let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var p9.1, Arg.imm 0, ()) } fun p12 =>
          .jnz (Arg.var p12.1) (.ret (Arg.imm 0, ()))
            (.let_
              { code := .cmp .eq i64 .bool rfl, args := (Arg.var p10.1, Arg.imm 0, ()) } fun p13 =>
             .jnz (Arg.var p13.1) (.ret (Arg.imm 0, ()))
               (.call (as := [i64, i64]) (bs := []) "ca_zero"
                 (Arg.var ctx, Arg.var p8.1, ()) fun _ =>
                .let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 16, ()) } fun p15 =>
                .load i64 (Arg.var p15.1) fun ld5 =>
                .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
                  (Arg.var L.poolPtr, Arg.var ld5, ()) fun p16 =>
                .group (sig := [[i64]]) (fun _Js =>
                  Blocks.cons (fun p17 =>
                    .let_
                      { code := .cmp .eq i64 .bool rfl, args := (Arg.var p17.1, Arg.imm 0, ()) }
                        fun p18 =>
                    .jnz (Arg.var p18.1) (.ret (Arg.imm 0, ()))
                      (.let_
                        { code := .sext 32 64, args := (Arg.imm (1 : BitVec 32), ()) } fun p19 =>
                       .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_log_add_pos_int"
                         (Arg.var ctx, Arg.var p8.1, Arg.var p17.1, Arg.var p19.1, ()) fun p20 =>
                       .let_
                         { code := .cmp .eq i64 .bool rfl, args := (Arg.var p20.1, Arg.imm 0, ()) }
                           fun p21 =>
                       .jnz (Arg.var p21.1) (.ret (Arg.imm 0, ()))
                         (.let_
                           { code := .add i64, args := (Arg.var xPtr, Arg.imm 24, ()) } fun p22 =>
                          .load i64 (Arg.var p22.1) fun ldD =>
                          .let_
                            { code := .neg i32, args := (Arg.imm (1 : BitVec 32), ()) } fun p23 =>
                          .let_ { code := .sext 32 64, args := (Arg.var p23.1, ()) } fun p24 =>
                          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_log_add_pos_int"
                            (Arg.var ctx, Arg.var p8.1, Arg.var ldD, Arg.var p24.1, ()) fun p25 =>
                          .let_
                            { code := .cmp .eq i64 .bool rfl, args :=
                              (Arg.var p25.1, Arg.imm 0, ()) } fun p26 =>
                          .jnz (Arg.var p26.1) (.ret (Arg.imm 0, ()))
                            (.group (sig := [[]]) (fun _Js2 =>
                               Blocks.cons (fun _ =>
                                 .call (as := [i64, i64, i64]) (bs := [i64]) "ca_copy_struct"
                                   (Arg.var ctx, Arg.var resPtr, Arg.var p8.1, ()) fun rC =>
                                 .ret (Arg.var rC.1, ()))
                               Blocks.nil)
                             (fun Js2 =>
                               .let_
                                 { code := .cmp .ne i64 .bool rfl, args :=
                                   (Arg.var p16.1, Arg.imm 0, ()) } fun p27 =>
                               .jnz (Arg.var p27.1)
                                 (.call (as := [i64, i64]) (bs := [i64]) "ca_i"
                                   (Arg.var ctx, Arg.var p9.1, ()) fun p28 =>
                                  .let_
                                    { code := .cmp .eq i64 .bool rfl, args :=
                                      (Arg.var p28.1, Arg.imm 0, ()) } fun p29 =>
                                  .jnz (Arg.var p29.1) (.ret (Arg.imm 0, ()))
                                    (.call (as := [i64, i64]) (bs := [i64]) "ca_pi"
                                      (Arg.var ctx, Arg.var p10.1, ()) fun p30 =>
                                     .let_
                                       { code := .cmp .eq i64 .bool rfl, args :=
                                         (Arg.var p30.1, Arg.imm 0, ()) } fun p31 =>
                                     .jnz (Arg.var p31.1) (.ret (Arg.imm 0, ()))
                                       (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                                         (Arg.var ctx, Arg.var p9.1, Arg.var p9.1, Arg.var p10.1,
                                           ()) fun p32 =>
                                        .let_
                                          { code := .cmp .eq i64 .bool rfl, args :=
                                            (Arg.var p32.1, Arg.imm 0, ()) } fun p33 =>
                                        .jnz (Arg.var p33.1) (.ret (Arg.imm 0, ()))
                                          (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_add"
                                            (Arg.var ctx, Arg.var p8.1, Arg.var p8.1, Arg.var p9.1,
                                              ()) fun p34 =>
                                           .let_
                                             { code := .cmp .eq i64 .bool rfl, args :=
                                               (Arg.var p34.1, Arg.imm 0, ()) } fun p35 =>
                                           .jnz (Arg.var p35.1) (.ret (Arg.imm 0, ()))
                                             (.jump Js2.1 ())))))
                                 (.jump Js2.1 ()))))))
                  Blocks.nil)
                (fun Js =>
                  .let_
                    { code := .cmp .ne i64 .bool rfl, args := (Arg.var p16.1, Arg.imm 0, ()) }
                      fun p17 =>
                  .jnz (Arg.var p17.1)
                    (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 16, ()) } fun pN1 =>
                     .load i64 (Arg.var pN1.1) fun ld6 =>
                     .call (as := [i64, i64]) (bs := [i64]) "bi_neg"
                       (Arg.var L.poolPtr, Arg.var ld6, ()) fun rN =>
                     .jump Js.1 (Arg.var rN.1, ()))
                    (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 16, ()) } fun pN2 =>
                     .load i64 (Arg.var pN2.1) fun ld7 =>
                     .jump Js.1 (Arg.var ld7, ()))))))) m := by
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun acc ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun ipi ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun pic ar3 m3 har3 hE3 hm3 => ?_)
  have hStep03 := CaStep.of_arena (cs := cs) hst har3
    (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3))
  have hFailA : Q (0#64, ()) m3 := by
    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
      (by framecalc using hm3 : (CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) m3)
    exact hFail st ar3 cs _ m3 hStep03 (by framecalc using s1)
  wp_unfold
  fbranch hacc0 haccNz; · exact hFailA
  fbranch hipi0 hipiNz; · exact hFailA
  fbranch hpic0 hpicNz; · exact hFailA
  simp only [show acc ≠ 0#64 from haccNz, show ipi ≠ 0#64 from hipiNz,
    show pic ≠ 0#64 from hpicNz, ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot acc ⋆ CaFullSlot ipi ⋆ CaFullSlot pic ⋆
      CaUnaryPre L st cs resPtr xPtr (.rat q) R) m3 := by
    have s1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm3 : (region acc 144 ⋆ _) m3)
    have s2 := sep_mono (P' := CaFullSlot ipi) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s1 : (region ipi 144 ⋆ _) m3)
    have s3 := sep_mono (P' := CaFullSlot pic) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s2 : (region pic 144 ⋆ _) m3)
    framecalc using s3
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar3, cs, _, hst, har3, by framecalc using hm3Sl, fun ar4 m4 har4 hE4 hm4 => ?_⟩
  have hStep04 := CaStep.trans hStep03 (CaStep.of_arena hst har4 hE4)
  dsimp only; wp_unfold
  have hRdX4 := caLog_unaryPre_to_caReads_full (by framecalc using hm4 :
    (CaCtxFullAt L ctx st ar4 cs ⋆ CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) m4)
  obtain ⟨mQ4, hSubQ4, qnH, _, hQCells4, hDenQN0, _⟩ := hRdX4.2.2
  have hDenQN : BigInt.Denotes st qnH q.num := by simpa [BigRat.ofRat] using hDenQN0
  have hldQN : loadVal m4 i64 (xPtr + 16#64) = some qnH :=
    loadVal_of_memSub hSubQ4 (loadVal_cell64 (by framecalc using hQCells4))
  refine ⟨qnH, hldQN, ?_⟩
  obtain ⟨Fp, hSpP, hMoP, hReP⟩ := caCtxFullAt_split_pool (by framecalc using hm4 :
    (CaCtxFullAt L ctx st ar4 cs ⋆ _) m4)
  refine wp_call_spec hIsNeg ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hst, hDenQN, by framecalc using hSpP, ?_⟩
  let absNum : Int := if q.num < 0 then -q.num else q.num
  have habsPos : 1 ≤ absNum := by dsimp only [absNum]; split <;> omega
  dsimp only
  refine wp_join_state1 (t := i64) (α := BitVec 64 × PoolState) (fun s => s.1)
    (fun ⟨anH, stA⟩ mA =>
      CaStep st stA ar ar4 cs cs ∧ (anH = 0#64 ∨ BigInt.Denotes stA anH absNum) ∧
      (CaCtxFullAt L ctx stA ar4 cs ⋆ CaFullAt stA acc (.rat 0) ⋆ CaFullSlot ipi ⋆
       CaFullSlot pic ⋆ CaUnaryPre L stA cs resPtr xPtr (.rat q) R) mA)
    (fun _ ⟨anH, stA⟩ mA ⟨hStepA, hAnRes, hmA⟩ => ?_)
    (fun Jan hJan => ?_)
  · wp_unfold; fbranch han0 hanNz
    · have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
        (by framecalc using hmA : (CaUnaryPre L stA cs resPtr xPtr (.rat q) R ⋆ _) mA)
      exact hFail stA ar4 cs _ mA hStepA (by framecalc using s1)
    · rcases hAnRes with h0 | hDenAn
      · exact absurd h0 hanNz
      · have hSign1 : (BitVec.signExtend 64 (1 : BitVec 32)).toInt = 1 := by decide
        refine wp_call_spec hLogPos ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stA, ar4, cs, .rat 0, absNum, _, hStepA.1, har4, trivial, habsPos, hDenAn,
          Or.inl hSign1, by framecalc using hmA, fun rc1 st1 ar1 cs1 acc1 m1 hrc1 hStep1 => ?_⟩
        have hStep01 := CaStep.trans hStepA hStep1
        dsimp only; refine ⟨fun h11 hwf1 hsc1 hDen1 hm1 => ?_, fun h01 hm1 => ?_⟩
        · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
          wp_unfold
          have hsc1' := hsc1 (caFieldScale_zero hcsWf)
          have hDen1' : caDen cs1.toRef acc1 = some (cLog (CReal.ofRat (absNum : Rat)), 0) := by
            have h0 := hDen1 (caFieldScale_zero hcsWf) (0, 0) (by simp [caDen, CReal.ofRat_zero])
            rw [h0, hSign1]; apply congrArg some
            have h1R : ((1 : Int) : Rat) = 1 := rfl
            rw [h1R, CReal.ofRat_one]
            apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
          have hm1U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr (.rat q) R)
            (fun _ h => caLog_unaryPre_mono hStep1.2.1 hStep1.2.2.2.2.1 h)
            (by framecalc using hm1 : (CaUnaryPre L stA cs resPtr xPtr (.rat q) R ⋆ _) m1)
          have hRdX1 := caLog_unaryPre_to_caReads_full (by framecalc using hm1U :
            (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaUnaryPre L st1 cs1 resPtr xPtr (.rat q) R ⋆ _) m1)
          obtain ⟨mQ1, hSubQ1, _, qdH1, hQCells1, _, hDenQD10⟩ := hRdX1.2.2
          have hDenQD1 : BigInt.Denotes st1 qdH1 (q.den : Int) := by
            simpa [BigRat.ofRat] using hDenQD10
          have hldQD : loadVal m1 i64 (xPtr + 24#64) = some qdH1 := by
            have hv := loadVal_of_memSub hSubQ1 (loadVal_cell64 (by framecalc using hQCells1 :
              (cell64 (xPtr + 16#64 + 8#64) qdH1 ⋆ _) mQ1))
            rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide] at hv
          refine ⟨qdH1, hldQD, ?_⟩
          have hSignM1 : (BitVec.signExtend 64 (-(1 : BitVec 32))).toInt = -1 := by decide
          have hDenPos : 1 ≤ (q.den : Int) := by have := q.den_pos; omega
          refine wp_call_spec hLogPos ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st1, ar1, cs1, acc1, (q.den : Int), _, hStep01.1, hStep01.2.2.1, hwf1,
            hDenPos, hDenQD1, Or.inr hSignM1, by framecalc using hm1U,
            fun rc2 st2 ar2 cs2 acc2 m2 hrc2 hStep2 => ?_⟩
          have hStep02 := CaStep.trans hStep01 hStep2
          dsimp only; refine ⟨fun h12 hwf2 hsc2 hDen2 hm2 => ?_, fun h02 hm2 => ?_⟩
          · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
            have hsc2' := hsc2 hsc1'
            have hDen2' : caDen cs2.toRef acc2 =
                some (cLog (CReal.ofRat (absNum : Rat)) - cLog (CReal.ofRat (q.den : Rat)), 0) := by
              have h0 := hDen2 hsc1' _ hDen1'
              rw [h0, hSignM1, Rat.intCast_natCast q.den]
              have hm1R : ((-1 : Int) : Rat) = -1 := rfl
              rw [hm1R, CReal.ofRat_neg, CReal.ofRat_one]
              apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
            have hm2U := sep_mono (P' := CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R)
              (fun _ h => caLog_unaryPre_mono hStep2.2.1 hStep2.2.2.2.2.1 h)
              (by framecalc using hm2 : (CaUnaryPre L st1 cs1 resPtr xPtr (.rat q) R ⋆ _) m2)
            refine wp_join0 (fun mC =>
              ∃ (stC : PoolState) (arC : ArenaState) (csC : CaCtxState) (accC : CaElemRef)
                (P : Mem 64 → Prop),
                CaStep st stC ar arC cs csC ∧ CaElemWf csC accC ∧
                caFieldScale csC (caElemFieldIdx accC) = 1 ∧
                caDen csC.toRef accC = some (caComplexLog (CReal.ofRat q, 0)) ∧
                (CaCtxFullAt L ctx stC arC csC ⋆ CaFullAt stC acc accC ⋆
                 P ⋆ CaFullSlot resPtr ⋆ R) mC)
              (fun _ mC ⟨stC, arC, csC, accC, P, hStepC, hwfC, hscC, hDenC, hmC⟩ => by
                wp_unfold
                have hCpPre : (CaCtxFullAt L ctx stC arC csC ⋆
                    CaUnaryPre L stC csC resPtr acc accC (CaFullAt stC acc accC ⋆ P ⋆ R)) mC :=
                  caFullSlot_readable_to_unaryPre_ctx (by framecalc using hmC)
                    (fun _ hR => Or.inl (caFullAt_to_caReads (R := P ⋆ R) (by framecalc using hR)))
                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                refine Or.inl ⟨L, stC, arC, csC, accC, _, hStepC.1, hStepC.2.2.1, hwfC, hCpPre,
                  fun rcK arK mK hrcK harK hEK => ?_⟩
                have hStepK := CaStep.trans hStepC (CaStep.of_arena hStepC.1 harK hEK)
                dsimp only; refine ⟨fun h1K hmK => ?_, fun h0K hmK => ?_⟩
                · subst h1K; wp_unfold
                  exact hSucc stC arK csC accC _ mK hStepK hwfC hscC hDenC (by framecalc using hmK)
                · subst h0K; wp_unfold
                  exact hFail stC arK csC _ mK hStepK (by framecalc using hmK))
              (fun Jcp hJcp => ?_)
            wp_unfold; fbranch hnegNz hneg0
            · have hlt : q.num < 0 := by
                by_cases h : q.num < 0
                · exact h
                · simp only [h, ↓reduceIte] at hnegNz; exact absurd rfl hnegNz
              have hqNeg : q < 0 := rat_lt_zero_of_num_neg hlt
              have hAbsEq : absNum = -q.num := by simp only [absNum, hlt, ↓reduceIte]
              refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
              refine ⟨L, st2, ar2, cs2, _, hStep02.1, hStep02.2.2.1, by framecalc using hm2U,
                fun rcI stI arI csI icE mI hrcI hStepI => ?_⟩
              have hStep0I := CaStep.trans hStep02 hStepI
              dsimp only; refine ⟨fun h1I hwfI hscI hDenI hmI => ?_, fun h0I hmI => ?_⟩
              · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
                refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stI, arI, csI, _, hStep0I.1, hStep0I.2.2.1, by framecalc using hmI,
                  fun rcP stP arP csP piE mP hrcP hStepP => ?_⟩
                have hStep0P := CaStep.trans hStep0I hStepP
                dsimp only; refine ⟨fun h1P hwfP hscP hDenP hmP => ?_, fun h0P hmP => ?_⟩
                · subst h1P; fbranch hbadP _hokP; · exact absurd hbadP (by decide)
                  have hmPI := sep_mono (P' := CaFullAt stP ipi icE)
                    (fun _ h => CaFullAt.mono hStepP.2.1 h)
                    (by framecalc using hmP : (CaFullAt stI ipi icE ⋆ _) mP)
                  have hMulPre : (CaCtxFullAt L ctx stP arP csP ⋆
                      CaBinPre L stP csP ipi ipi pic icE piE
                        (CaFullAt stP pic piE ⋆ CaFullAt st2 acc acc2 ⋆
                         CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R)) mP := by
                    obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmPI :
                      (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP ipi icE ⋆
                        (CaFullAt stP pic piE ⋆ CaFullAt st2 acc acc2 ⋆
                         CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R))) mP)
                    exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
                      caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP) hO
                        (fun _ hR => caFullAt_to_caReads
                          (R := CaFullAt st2 acc acc2 ⋆ CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R)
                          (by framecalc using hR))⟩
                  have hcsIWf : csI.Wf L :=
                    (caCtxFullAt_unpack (by framecalc using hmI :
                      (CaCtxFullAt L ctx stI arI csI ⋆ _) mI)).1
                  have hwfIP := caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfI
                  have hscIP : caFieldScale csP (caElemFieldIdx icE) = 1 := by
                    rw [caFieldScale_elem_mono hcsIWf hStepP.2.2.2.2.1 hwfI]; exact hscI
                  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                  refine ⟨L, stP, arP, csP, icE, piE, _, hStep0P.1, hStep0P.2.2.1, hwfIP, hwfP,
                    hMulPre, fun rcM stM arM csM ipiM mM hrcM hStepM => ?_⟩
                  have hStep0M := CaStep.trans hStep0P hStepM
                  dsimp only; refine ⟨fun h1M hwfM hscM hDenM _ hmM => ?_, fun h0M hmM => ?_⟩
                  · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
                    have hscM1 := hscM hscIP hscP
                    have hDenM' : caDen csM.toRef ipiM = some (0, cPi) := by
                      have h1 := (hDenM (caFieldCompatible_of_scale_one hscIP hscP)).1 _ _
                        (caDen_mono_ctx hcsIWf hStepP.2.2.2.2.1 hDenI) hDenP
                      rw [h1]; apply congrArg some
                      apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
                    have hPool2M := PoolState.Extends.trans hStepI.2.1
                      (PoolState.Extends.trans hStepP.2.1 hStepM.2.1)
                    have hExt2M := CaCtxState.Extends.trans hStepI.2.2.2.2.1
                      (CaCtxState.Extends.trans hStepP.2.2.2.2.1 hStepM.2.2.2.2.1)
                    have hmMAcc := sep_mono (P' := CaFullAt stM acc acc2)
                      (fun _ h => CaFullAt.mono hPool2M h)
                      (by framecalc using hmM : (CaFullAt st2 acc acc2 ⋆ _) mM)
                    have hcs2Wf : cs2.Wf L :=
                      (caCtxFullAt_unpack (by framecalc using hm2U :
                        (CaCtxFullAt L ctx st2 ar2 cs2 ⋆ _) m2)).1
                    have hwfAccM := caElemWf_mono_ctx hExt2M hwf2
                    have hscAccM : caFieldScale csM (caElemFieldIdx acc2) = 1 := by
                      rw [caFieldScale_elem_mono hcs2Wf hExt2M hwf2]; exact hsc2'
                    have hAddPre : (CaCtxFullAt L ctx stM arM csM ⋆
                        CaBinPre L stM csM acc acc ipi acc2 ipiM
                          (CaFullAt stM ipi ipiM ⋆ CaFullAt stP pic piE ⋆
                           CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R)) mM := by
                      obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmMAcc :
                        (CaCtxFullAt L ctx stM arM csM ⋆ (CaFullAt stM acc acc2 ⋆
                          (CaFullAt stM ipi ipiM ⋆ CaFullAt stP pic piE ⋆
                           CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R))) mM)
                      exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
                        caFullAt_caReads_to_binPre_self (L := L) (st := stM) (cs := csM) hO
                          (fun _ hR => caFullAt_to_caReads
                            (R := CaFullAt stP pic piE ⋆
                              CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R)
                            (by framecalc using hR))⟩
                    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
                    refine ⟨L, stM, arM, csM, acc2, ipiM, _, hStep0M.1, hStep0M.2.2.1,
                      hwfAccM, hwfM, hAddPre, fun rcA stA arA csA accA mA hrcA hStepA => ?_⟩
                    have hStep0A := CaStep.trans hStep0M hStepA
                    dsimp only; refine ⟨fun h1A hwfA hscA hDenA _ hmA => ?_, fun h0A hmA => ?_⟩
                    · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
                      have hmASl := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                        (fun _ h => caLog_unaryPre_to_caFullSlot h)
                        (by framecalc using hmA :
                          (CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R ⋆ _) mA)
                      refine hJcp mA ⟨stA, arA, csA, accA, _, hStep0A, hwfA,
                        hscA hscAccM hscM1, ?_, by framecalc using hmASl⟩
                      have h1 := hDenA (caFieldCompatible_of_scale_one hscAccM hscM1) _ _
                        (caDen_mono_ctx hcs2Wf hExt2M hDen2') hDenM' trivial
                      rw [h1, hAbsEq, cLog_rat_neg_eq hT hqNeg]
                      apply congrArg some
                      apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
                    · subst h0A; fbranch _hokA hbadA
                      · wp_unfold
                        have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                          (fun _ h => caLog_unaryPre_to_caFullSlot h)
                          (by framecalc using hmA :
                            (CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R ⋆ _) mA)
                        exact hFail stA arA csA _ mA hStep0A (by framecalc using s1)
                      · exact absurd rfl hbadA
                  · subst h0M; fbranch _hokM hbadM
                    · wp_unfold
                      have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                        (fun _ h => caLog_unaryPre_to_caFullSlot h)
                        (by framecalc using hmM :
                          (CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R ⋆ _) mM)
                      exact hFail stM arM csM _ mM hStep0M (by framecalc using s1)
                    · exact absurd rfl hbadM
                · subst h0P; fbranch _hokP hbadP
                  · wp_unfold
                    have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                      (fun _ h => caLog_unaryPre_to_caFullSlot h)
                      (by framecalc using hmP :
                        (CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R ⋆ _) mP)
                    exact hFail stP arP csP _ mP hStep0P (by framecalc using s1)
                  · exact absurd rfl hbadP
              · subst h0I; fbranch _hokI hbadI
                · wp_unfold
                  have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                    (fun _ h => caLog_unaryPre_to_caFullSlot h)
                    (by framecalc using hmI :
                      (CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R ⋆ _) mI)
                  exact hFail stI arI csI _ mI hStep0I (by framecalc using s1)
                · exact absurd rfl hbadI
            · have hqNumPos : 0 < q.num := by
                have hGe : ¬ (q.num < 0) := fun hlt => by
                  simp only [hlt, ↓reduceIte] at hneg0; exact absurd hneg0 (by decide)
                omega
              have hqPos : 0 < q := rat_pos_of_num_pos hqNumPos
              have hAbsEq : absNum = q.num := by
                simp only [absNum, show ¬ (q.num < 0) by omega, ↓reduceIte]
              have hm2Sl := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ h => caLog_unaryPre_to_caFullSlot h)
                (by framecalc using hm2U : (CaUnaryPre L st2 cs2 resPtr xPtr (.rat q) R ⋆ _) m2)
              refine hJcp m2 ⟨st2, ar2, cs2, acc2, _, hStep02, hwf2, hsc2', ?_,
                by framecalc using hm2Sl⟩
              rw [hDen2', hAbsEq, cLog_rat_pos_eq hT hqPos]
          · subst h02; fbranch _hok2 hbad2
            · wp_unfold
              have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
                (fun _ h => caLog_unaryPre_to_caFullSlot h)
                (by framecalc using hm2 : (CaUnaryPre L st1 cs1 resPtr xPtr (.rat q) R ⋆ _) m2)
              exact hFail st2 ar2 cs2 _ m2 hStep02 (by framecalc using s1)
            · exact absurd rfl hbad2
        · subst h01; fbranch _hok1 hbad1
          · wp_unfold
            have s1 := sep_mono (P' := CaFullSlot resPtr ⋆ R)
              (fun _ h => caLog_unaryPre_to_caFullSlot h)
              (by framecalc using hm1 : (CaUnaryPre L stA cs resPtr xPtr (.rat q) R ⋆ _) m1)
            exact hFail st1 ar1 cs1 _ m1 hStep01 (by framecalc using s1)
          · exact absurd rfl hbad1
  · wp_unfold; fbranch hnegNz hneg0
    · have hlt : q.num < 0 := by
        by_cases h : q.num < 0
        · exact h
        · simp only [h, ↓reduceIte] at hnegNz; exact absurd rfl hnegNz
      refine ⟨qnH, hldQN, ?_⟩
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, q.num, _, hst, hDenQN, by framecalc using hSpP,
        fun rN stN mN hstN hExtN hResN hmN => ?_⟩
      have hmNF := sep_mono (P' := Fp stN) (fun _ h => hMoP st stN _ hExtN h)
        (by framecalc using hmN : (Fp st ⋆ _) mN)
      have hmNAcc := sep_mono (P' := CaFullAt stN acc (.rat 0)) (fun _ h => CaFullAt.mono hExtN h)
        (by framecalc using hmNF : (CaFullAt st acc (.rat 0) ⋆ _) mN)
      have hmNU := sep_mono (P' := CaUnaryPre L stN cs resPtr xPtr (.rat q) R)
        (fun _ h => caLog_unaryPre_mono hExtN (CaCtxState.Extends.refl cs) h)
        (by framecalc using hmNAcc : (CaUnaryPre L st cs resPtr xPtr (.rat q) R ⋆ _) mN)
      have hmNCtx := hReP stN _ mN (by framecalc using hmNU)
      dsimp only; wp_unfold
      refine hJan (rN, stN) mN ⟨CaStep.trans hStep04 (CaStep.of_pool ⟨hstN, hExtN⟩ har4), ?_,
        by framecalc using hmNCtx⟩
      simpa only [absNum, hlt, ↓reduceIte] using hResN
    · have hGe : ¬ (q.num < 0) := fun hlt => by
        simp only [hlt, ↓reduceIte] at hneg0; exact absurd hneg0 (by decide)
      refine ⟨qnH, hldQN, ?_⟩
      exact hJan (qnH, st) m4
        ⟨hStep04, Or.inr (by simpa only [absNum, hGe, ↓reduceIte] using hDenQN),
        by framecalc using hm4⟩

/-! ## 3. Branch 3b Helpers: Certified `y + 2πik` Finish & Arb Chain -/

set_option maxHeartbeats 400000 in
theorem caLog_exp_finish_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    {L : CaCtxLayout} {ctx resPtr ic pic kBi kH : BitVec 64}
    {st st8 : PoolState} {ar ar6 : ArenaState} {cs cs3 : CaCtxState}
    {icE yElem : CaElemRef} {zY : CComplex} {aidx : Nat} {kZ : Int}
    {P0 R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m8 : Mem 64}
    (hStep8 : CaStep st st8 ar ar6 cs cs3)
    (hwfIc : CaElemWf cs3 icE) (hscIc : caFieldScale cs3 (caElemFieldIdx icE) = 1)
    (hDenIc : caDen cs3.toRef icE = some (0, 1))
    (haLt3 : aidx < cs3.args.length) (hArgY3 : cs3.args[aidx]? = some yElem)
    (hwfY3 : CaElemWf cs3 yElem) (hscY3 : caFieldScale cs3 (caElemFieldIdx yElem) = 1)
    (hDenY3 : caDen cs3.toRef yElem = some zY)
    (hDenK : BigInt.Denotes st8 kH kZ)
    (hCertEq : caComplexLog (caComplexExp zY) =
      CComplex.cAdd zY (0, CReal.ofRat (kZ : Rat) * (CReal.ofRat 2 * cPi)))
    (hm8 : (CaCtxFullAt L ctx st8 ar6 cs3 ⋆ CaFullAt st8 ic icE ⋆ CaFullSlot pic ⋆
      cell64 kBi kH ⋆ CaFullSlot resPtr ⋆ R ⋆ P0) m8)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog (caComplexExp zY)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (caLogExpFinishExpr ctx resPtr L.arenaPtr ic pic
      (L.argsPtr + BitVec.ofNat 64 aidx * 144) kBi) m8 := by
  dsimp only [caLogExpFinishExpr]; wp_unfold
  have hcs3Wf : cs3.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm8 : (CaCtxFullAt L ctx st8 ar6 cs3 ⋆ _) m8)).1
  have hyPtrEq : L.argsPtr + BitVec.ofNat 64 aidx * 144 =
      L.argsPtr + BitVec.ofNat 64 (144 * aidx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (144 : BitVec 64).toNat = 144 from rfl]
    rw [Nat.mod_mul_mod, Nat.mul_comm]
  refine ⟨kH, loadVal_cell64 (by framecalc using hm8), ?_⟩
  fbranch hk0 hkNz
  · have hkZ0 : kZ = 0 := (bigInt_denotes_eq_one_iff_zero hDenK).mp hk0
    have hCpPre : (CaCtxFullAt L ctx st8 ar6 cs3 ⋆
        CaUnaryPre L st8 cs3 resPtr (L.argsPtr + BitVec.ofNat 64 aidx * 144) yElem
          (CaFullAt st8 ic icE ⋆ CaFullSlot pic ⋆ cell64 kBi kH ⋆ R ⋆ P0)) m8 :=
      caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm8)
        (fun _ _ => Or.inr (Or.inl ⟨aidx, haLt3, hyPtrEq, hArgY3⟩))
    refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
    refine Or.inl ⟨L, st8, ar6, cs3, yElem, _, hStep8.1, hStep8.2.2.1, hwfY3, hCpPre,
      fun rcC arC mC hrcC harC hEC => ?_⟩
    have hStepC := CaStep.trans hStep8 (CaStep.of_arena hStep8.1 harC hEC)
    dsimp only; refine ⟨fun h1C hmC => ?_, fun h0C hmC => ?_⟩
    · subst h1C; wp_unfold
      refine hSucc st8 arC cs3 yElem _ mC hStepC hwfY3 hscY3 ?_ (by framecalc using hmC)
      rw [hDenY3, hCertEq, hkZ0, show ((0 : Int) : Rat) = 0 from rfl, CReal.ofRat_zero]
      apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cAdd] <;> grind
    · subst h0C; wp_unfold; exact hFail st8 arC cs3 _ mC hStepC (by framecalc using hmC)
  · refine wp_ca_arena_alloc_opt (al := 144) hAlloc hStep8.2.2.1 rfl 144#64 rfl (by decide)
      (by framecalc using hm8) (fun kc ar7 m7 har7 hE7 hm7 => ?_)
    have hStep07 := CaStep.trans hStep8 (CaStep.of_arena hStep8.1 har7 hE7)
    wp_unfold; fbranch hkc0 hkcNz
    · exact hFail st8 ar7 cs3 _ m7 hStep07 (by framecalc using hm7)
    simp only [show kc ≠ 0#64 from hkcNz, ↓reduceIte] at hm7
    have hm7Kc := sep_mono (P' := CaFullSlot kc) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm7 : (region kc 144 ⋆ _) m7)
    refine wp_call_spec hPi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st8, ar7, cs3, _, hStep07.1, har7, by framecalc using hm7Kc,
      fun rcP stP arP csP piE mP hrcP hStepP => ?_⟩
    have hStep0P := CaStep.trans hStep07 hStepP
    dsimp only; refine ⟨fun h1P hwfP hscP hDenP hmP => ?_, fun h0P hmP => ?_⟩
    rotate_left
    · subst h0P; fbranch _hok hbad
      · wp_unfold; exact hFail stP arP csP _ mP hStep0P (by framecalc using hmP)
      · exact absurd rfl hbad
    subst h1P; fbranch hbadP _hokP; · exact absurd hbadP (by decide)
    have hmPIc := sep_mono (P' := CaFullAt stP ic icE) (fun _ h => CaFullAt.mono hStepP.2.1 h)
      (by framecalc using hmP : (CaFullAt st8 ic icE ⋆ _) mP)
    have hwfIcP := caElemWf_mono_ctx hStepP.2.2.2.2.1 hwfIc
    have hscIcP : caFieldScale csP (caElemFieldIdx icE) = 1 := by
      rw [caFieldScale_elem_mono hcs3Wf hStepP.2.2.2.2.1 hwfIc]; exact hscIc
    have hMul1Pre : (CaCtxFullAt L ctx stP arP csP ⋆
        CaBinPre L stP csP pic pic ic piE icE
          (CaFullAt stP ic icE ⋆ cell64 kBi kH ⋆ CaFullSlot kc ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)) mP :=
            by
      obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmPIc :
        (CaCtxFullAt L ctx stP arP csP ⋆ (CaFullAt stP pic piE ⋆
          (CaFullAt stP ic icE ⋆ cell64 kBi kH ⋆ CaFullSlot kc ⋆ CaFullSlot resPtr ⋆ R ⋆ P0))) mP)
      exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
        caFullAt_caReads_to_binPre_self (L := L) (st := stP) (cs := csP) hO
          (fun _ hR => caFullAt_to_caReads (R := cell64 kBi kH ⋆ CaFullSlot kc ⋆
            CaFullSlot resPtr ⋆ R ⋆ P0) (by framecalc using hR))⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stP, arP, csP, piE, icE, _, hStep0P.1, hStep0P.2.2.1, hwfP, hwfIcP, hMul1Pre,
      fun rcM1 stM1 arM1 csM1 pic1 mM1 hrcM1 hStepM1 => ?_⟩
    have hStep0M1 := CaStep.trans hStep0P hStepM1
    dsimp only; refine ⟨fun h1M1 hwfM1 hscM1 hDenM1 _ hmM1 => ?_, fun h0M1 hmM1 => ?_⟩
    rotate_left
    · subst h0M1; fbranch _hok hbad
      · wp_unfold; exact hFail stM1 arM1 csM1 _ mM1 hStep0M1 (by framecalc using hmM1)
      · exact absurd rfl hbad
    subst h1M1; fbranch hbadM1 _hokM1; · exact absurd hbadM1 (by decide)
    have hscM1' := hscM1 hscP hscIcP
    have hDenM1' : caDen csM1.toRef pic1 = some (0, cPi) := by
      have h1 := (hDenM1 (caFieldCompatible_of_scale_one hscP hscIcP)).1 _ _
        hDenP (caDen_mono_ctx hcs3Wf hStepP.2.2.2.2.1 hDenIc)
      rw [h1]; apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    wp_unfold
    have hMul2Pre : (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆
        CaUnaryPre L stM1 csM1 pic pic pic1
          (CaFullAt stP ic icE ⋆ cell64 kBi kH ⋆ CaFullSlot kc ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)) mM1 :=
            by
      obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmM1 :
        (CaCtxFullAt L ctx stM1 arM1 csM1 ⋆ (CaFullAt stM1 pic pic1 ⋆
          (CaFullAt stP ic icE ⋆ cell64 kBi kH ⋆ CaFullSlot kc ⋆ CaFullSlot resPtr ⋆ R ⋆ P0))) mM1)
      exact sep_iff.mpr ⟨mC, mO, hu, hd, hC, caLog_fullAt_to_unaryPre_self hO⟩
    refine wp_call_spec hMulSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM1, arM1, csM1, pic1, _, hStep0M1.1, hStep0M1.2.2.1, hwfM1, trivial, hMul2Pre,
      fun rcM2 stM2 arM2 csM2 pic2 mM2 hrcM2 hStepM2 => ?_⟩
    have hStep0M2 := CaStep.trans hStep0M1 hStepM2
    dsimp only; refine ⟨fun h1M2 hwfM2 hscM2 hDenM2 _ hmM2 => ?_, fun h0M2 hmM2 => ?_⟩
    rotate_left
    · subst h0M2; fbranch _hok hbad
      · wp_unfold; exact hFail stM2 arM2 csM2 _ mM2 hStep0M2 (by framecalc using hmM2)
      · exact absurd rfl hbad
    subst h1M2; fbranch hbadM2 _hokM2; · exact absurd hbadM2 (by decide)
    have h2Int : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
    have hscM2' := hscM2 hscM1'
    have hDenM2' : caDen csM2.toRef pic2 = some (0, CReal.ofRat 2 * cPi) := by
      have h1 := hDenM2 _ hDenM1' (fun h => absurd h (by rw [h2Int]; decide))
      rw [h1, h2Int, show ((2 : Int) : Rat) = 2 from rfl]
      apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    wp_unfold
    refine ⟨kH, loadVal_cell64 (by framecalc using hmM2), ?_⟩
    have hPool8M2 := PoolState.Extends.trans hStepP.2.1
      (PoolState.Extends.trans hStepM1.2.1 hStepM2.2.1)
    refine wp_call_spec hSetZ ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM2, arM2, csM2, kZ, _, hStep0M2.1, hStep0M2.2.2.1,
      BigInt.Denotes.mono hPool8M2 hDenK, by framecalc using hmM2,
      fun arS mS harS hES hmS => ?_⟩
    have hStep0S := CaStep.trans hStep0M2 (CaStep.of_arena hStep0M2.1 harS hES)
    dsimp only; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
    have hcsM2Wf : csM2.Wf L :=
      (caCtxFullAt_unpack (by framecalc using hmS : (CaCtxFullAt L ctx stM2 arS csM2 ⋆ _) mS)).1
    have hMul3Pre : (CaCtxFullAt L ctx stM2 arS csM2 ⋆
        CaBinPre L stM2 csM2 pic pic kc pic2 (.rat (kZ : Rat))
          (CaFullAt stM2 kc (.rat (kZ : Rat)) ⋆ CaFullAt stP ic icE ⋆
           cell64 kBi kH ⋆ CaFullSlot resPtr ⋆ R ⋆ P0)) mS := by
      obtain ⟨mC, mO, hu, hd, hC, hO⟩ := sep_iff.mp (by framecalc using hmS :
        (CaCtxFullAt L ctx stM2 arS csM2 ⋆ (CaFullAt stM2 pic pic2 ⋆
          (CaFullAt stM2 kc (.rat (kZ : Rat)) ⋆ CaFullAt stP ic icE ⋆
           cell64 kBi kH ⋆ CaFullSlot resPtr ⋆ R ⋆ P0))) mS)
      exact sep_iff.mpr ⟨mC, mO, hu, hd, hC,
        caFullAt_caReads_to_binPre_self (L := L) (st := stM2) (cs := csM2) hO
          (fun _ hR => caFullAt_to_caReads (R := CaFullAt stP ic icE ⋆ cell64 kBi kH ⋆
            CaFullSlot resPtr ⋆ R ⋆ P0) (by framecalc using hR))⟩
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM2, arS, csM2, pic2, .rat (kZ : Rat), _, hStep0S.1, harS, hwfM2, trivial,
      hMul3Pre, fun rcM3 stM3 arM3 csM3 pic3 mM3 hrcM3 hStepM3 => ?_⟩
    have hStep0M3 := CaStep.trans hStep0S hStepM3
    dsimp only; refine ⟨fun h1M3 hwfM3 hscM3 hDenM3 _ hmM3 => ?_, fun h0M3 hmM3 => ?_⟩
    rotate_left
    · subst h0M3; fbranch _hok hbad
      · wp_unfold; exact hFail stM3 arM3 csM3 _ mM3 hStep0M3 (by framecalc using hmM3)
      · exact absurd rfl hbad
    subst h1M3; fbranch hbadM3 _hokM3; · exact absurd hbadM3 (by decide)
    have hscM3' := hscM3 hscM2' (caFieldScale_zero hcsM2Wf)
    have hDenM3' : caDen csM3.toRef pic3 =
        some (0, CReal.ofRat (kZ : Rat) * (CReal.ofRat 2 * cPi)) := by
      have h1 := (hDenM3 (caFieldCompatible_of_scale_one hscM2' (caFieldScale_zero hcsM2Wf))).1
        _ (CReal.ofRat (kZ : Rat), 0) hDenM2' (by simp [caDen])
      rw [h1]; apply congrArg some; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
    have hExt3M3 := CaCtxState.Extends.trans hStepP.2.2.2.2.1
      (CaCtxState.Extends.trans hStepM1.2.2.2.2.1
        (CaCtxState.Extends.trans hStepM2.2.2.2.2.1 hStepM3.2.2.2.2.1))
    have haLtM3 : aidx < csM3.args.length := by have := hExt3M3.2.2.1; omega
    have hArgYM3 : csM3.args[aidx]? = some yElem := by
      rw [hExt3M3.2.2.2.2.2.1 aidx haLt3, hArgY3]
    have hwfYM3 := caElemWf_mono_ctx hExt3M3 hwfY3
    have hscYM3 : caFieldScale csM3 (caElemFieldIdx yElem) = 1 := by
      rw [caFieldScale_elem_mono hcs3Wf hExt3M3 hwfY3]; exact hscY3
    have hAddPre : (CaCtxFullAt L ctx stM3 arM3 csM3 ⋆
        CaBinPre L stM3 csM3 resPtr (L.argsPtr + BitVec.ofNat 64 aidx * 144) pic yElem pic3
          (CaFullAt stM3 pic pic3 ⋆ CaFullAt stM2 kc (.rat (kZ : Rat)) ⋆ CaFullAt stP ic icE ⋆
           cell64 kBi kH ⋆ R ⋆ P0)) mM3 :=
      caFullSlot_readable_to_binPre_ctx (by framecalc using hmM3)
        (fun _ _ => Or.inr (Or.inl ⟨aidx, haLtM3, hyPtrEq, hArgYM3⟩))
        (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullAt stM2 kc (.rat (kZ : Rat)) ⋆
          CaFullAt stP ic icE ⋆ cell64 kBi kH ⋆ R ⋆ P0) (by framecalc using hR)))
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stM3, arM3, csM3, yElem, pic3, _, hStep0M3.1, hStep0M3.2.2.1, hwfYM3, hwfM3,
      hAddPre, fun rcA stA arA csA resE mA hrcA hStepA => ?_⟩
    have hStep0A := CaStep.trans hStep0M3 hStepA
    dsimp only; refine ⟨fun h1A hwfA hscA hDenA _ hmA => ?_, fun h0A hmA => ?_⟩
    · subst h1A; wp_unfold
      refine hSucc stA arA csA resE _ mA hStep0A hwfA (hscA hscYM3 hscM3') ?_
        (by framecalc using hmA)
      rw [hDenA (caFieldCompatible_of_scale_one hscYM3 hscM3') _ _
        (caDen_mono_ctx hcs3Wf hExt3M3 hDenY3) hDenM3' trivial, ← hCertEq]
    · subst h0A; wp_unfold; exact hFail stA arA csA _ mA hStep0A (by framecalc using hmA)

set_option maxHeartbeats 600000 in
theorem caLog_exp_cert_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbLog : Γ.Has "acb_log" CaDeps.acbLogSpec)
    (hArbSub : Γ.Has "arb_sub" CaDeps.arbSubSpec)
    (hArbPi : Γ.Has "arb_const_pi" CaDeps.arbConstPiSpec)
    (hArbMulSi : Γ.Has "arb_mul_si" arbMulSiSpec)
    (hArbDiv : Γ.Has "arb_div" CaDeps.arbDivSpec)
    (hArbUniq : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzCtxSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr ic pic : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {x icE yElem : CaElemRef} {zY : CComplex} {aidx : Nat}
    {P0 R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {Jfb : Cont []}
    (hStep0 : CaStep st st0 ar ar0 cs cs0)
    (hwfX0 : CaElemWf cs0 x) (hwfIc : CaElemWf cs0 icE)
    (hscIc : caFieldScale cs0 (caElemFieldIdx icE) = 1)
    (hDenIc : caDen cs0.toRef icE = some (0, 1))
    (haLt : aidx < cs0.args.length) (hArgY : cs0.args[aidx]? = some yElem)
    (hwfY : CaElemWf cs0 yElem) (hscY : caFieldScale cs0 (caElemFieldIdx yElem) = 1)
    (hDenY : caDen cs0.toRef yElem = some zY)
    (hDenX : caDen cs0.toRef x = some (caComplexExp zY))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆
      CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog (caComplexExp zY)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m')
    (hJfb : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
      Jfb () m') :
    wp Γ Q X (caLogExpCertExpr ctx resPtr xPtr L.arenaPtr ic pic
      (L.argsPtr + BitVec.ofNat 64 aidx * 144) Jfb) m0 := by
  dsimp only [caLogExpCertExpr]
  have hcs0Wf : cs0.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ _) m0)).1
  have hyPtrEq : L.argsPtr + BitVec.ofNat 64 aidx * 144 =
      L.argsPtr + BitVec.ofNat 64 (144 * aidx) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (144 : BitVec 64).toNat = 144 from rfl]
    rw [Nat.mod_mul_mod, Nat.mul_comm]
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc hStep0.2.2.1 rfl 80#64 rfl (by decide)
    (by framecalc using hm0) (fun xb ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har1 rfl 80#64 rfl (by decide)
    (by framecalc using hm1) (fun lb ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 80) hAlloc har2 rfl 80#64 rfl (by decide)
    (by framecalc using hm2) (fun yb ar3 m3 har3 hE3 hm3 => ?_)
  refine wp_ca_arena_alloc_opt (al := 40) hAlloc har3 rfl 40#64 rfl (by decide)
    (by framecalc using hm3) (fun imD ar4 m4 har4 hE4 hm4 => ?_)
  refine wp_ca_arena_alloc_opt (al := 40) hAlloc har4 rfl 40#64 rfl (by decide)
    (by framecalc using hm4) (fun twoPi ar5 m5 har5 hE5 hm5 => ?_)
  refine wp_ca_arena_alloc_opt (al := 8) hAlloc har5 rfl 8#64 rfl (by decide)
    (by framecalc using hm5) (fun kBi ar6 m6 har6 hE6 hm6 => ?_)
  have hStep06 := CaStep.trans hStep0 (CaStep.of_arena hStep0.1 har6
    (ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2
      (ArenaState.Extends.trans hE3 (ArenaState.Extends.trans hE4
        (ArenaState.Extends.trans hE5 hE6))))))
  have hFb6 : Jfb () m6 := hJfb st0 ar6 cs0 _ m6 hStep06 (by framecalc using hm6)
  wp_unfold
  fbranch hxbNz hxb0; rotate_left; · exact hFb6
  fbranch hlbNz hlb0; rotate_left; · exact hFb6
  fbranch hybNz hyb0; rotate_left; · exact hFb6
  fbranch himNz him0; rotate_left; · exact hFb6
  fbranch htpNz htp0; rotate_left; · exact hFb6
  fbranch hkbNz hkb0; rotate_left; · exact hFb6
  simp only [show xb ≠ 0#64 from hxbNz, show lb ≠ 0#64 from hlbNz,
    show yb ≠ 0#64 from hybNz, show imD ≠ 0#64 from himNz,
    show twoPi ≠ 0#64 from htpNz, show kBi ≠ 0#64 from hkbNz, ↓reduceIte] at hm6
  obtain ⟨wk0, hm6Sl⟩ : ∃ wk0 : BitVec 64,
      (CaCtxFullAt L ctx st0 ar6 cs0 ⋆ AcbSlot xb ⋆ AcbSlot lb ⋆ AcbSlot yb ⋆
       ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆ CaFullAt st0 ic icE ⋆
       CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) m6 := by
    have s1 := sep_mono (P' := AcbSlot xb) (fun _ h => caTail_region80_to_acbSlot h)
      (by framecalc using hm6 : (region xb 80 ⋆ _) m6)
    have s2 := sep_mono (P' := AcbSlot lb) (fun _ h => caTail_region80_to_acbSlot h)
      (by framecalc using s1 : (region lb 80 ⋆ _) m6)
    have s3 := sep_mono (P' := AcbSlot yb) (fun _ h => caTail_region80_to_acbSlot h)
      (by framecalc using s2 : (region yb 80 ⋆ _) m6)
    have s4 := sep_mono (P' := ArbSlot imD) (fun _ h => caTail_region40_to_arbSlot h)
      (by framecalc using s3 : (region imD 40 ⋆ _) m6)
    have s5 := sep_mono (P' := ArbSlot twoPi) (fun _ h => caTail_region40_to_arbSlot h)
      (by framecalc using s4 : (region twoPi 40 ⋆ _) m6)
    obtain ⟨mK, mOK, hu, hd, hK, hOK⟩ := sep_iff.mp
      (by framecalc using s5 : (region kBi 8 ⋆ _) m6)
    obtain ⟨wk, hwk⟩ := region8_to_cell64 hK
    have ht := sep_iff.mpr ⟨mK, mOK, hu, hd, hwk, hOK⟩
    exact ⟨wk, by framecalc using ht⟩
  have hEv1Pre : (CaCtxFullAt L ctx st0 ar6 cs0 ⋆ AcbSlot xb ⋆
      CaReadPre L st0 cs0 xPtr x
        (AcbSlot lb ⋆ AcbSlot yb ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
         CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) m6 := by
    obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hm6Sl :
      ((CaCtxFullAt L ctx st0 ar6 cs0 ⋆ AcbSlot xb) ⋆
        (AcbSlot lb ⋆ AcbSlot yb ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
         CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) m6)
    have hRd : CaReadable L st0 cs0 mO xPtr x := by
      obtain ⟨mU, _, huU, hdU, hU, _⟩ := sep_iff.mp (by framecalc using hO :
        (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mO)
      exact CaReadable.mono_mem (by rw [← huU]; exact memSub_union_left hdU)
        (caLog_unaryPre_to_caReadable hU)
    have ht : ((CaCtxFullAt L ctx st0 ar6 cs0 ⋆ AcbSlot xb) ⋆
        CaReadPre L st0 cs0 xPtr x
          (AcbSlot lb ⋆ AcbSlot yb ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
           CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) m6 :=
      sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, ⟨hRd, hO⟩⟩
    framecalc using ht
  refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st0, ar6, cs0, x, _, hStep06.1, har6, hwfX0, hEv1Pre,
    fun rc1 st1 cs1 vX mE1 hrc1 hStepE1 => ?_⟩
  have hStep0E1 := CaStep.trans hStep06 hStepE1
  dsimp only; refine ⟨fun h11 hContX hmE1 => ?_, fun h01 hmE1 => ?_⟩
  rotate_left
  · subst h01; fbranch hbad _hok; · exact absurd rfl hbad
    have hm1U := sep_mono (P' := CaUnaryPre L st1 cs1 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono hStepE1.2.1 hStepE1.2.2.2.2.1 h)
      (by framecalc using hmE1 : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE1)
    exact hJfb st1 ar6 cs1 _ mE1 hStep0E1 (by framecalc using hm1U)
  subst h11; fbranch _hok1 hbad1; rotate_left; · exact absurd hbad1 (by decide)
  have hContX' : vX.contains (caComplexExp zY) :=
    hContX _ (caDen_mono_ctx hcs0Wf hStepE1.2.2.2.2.1 hDenX)
  wp_unfold
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hmE1), ?_⟩
  obtain ⟨Fa1, hSpA1, hMoA1, hReA1⟩ := caCtxFullAt_split_arb (by framecalc using hmE1 :
    (CaCtxFullAt L ctx st1 ar6 cs1 ⋆ _) mE1)
  have hLogPre : (CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot lb ⋆
      (fun mR => AcbReads st1 mR xb vX ∧
        (AcbAt st1 xb vX ⋆ Fa1 st1 ⋆ AcbSlot yb ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
         CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆
           P0) mR)) mE1 := by
    obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hSpA1 :
      ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot lb) ⋆
        (AcbAt st1 xb vX ⋆ Fa1 st1 ⋆ AcbSlot yb ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
         CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) mE1)
    have ht : ((CaArbCtxPtrs L.arbPtr L.poolPtr L.scrPtr L.scrCap st1 ⋆ AcbSlot lb) ⋆
        (fun mR => AcbReads st1 mR xb vX ∧
          (AcbAt st1 xb vX ⋆ Fa1 st1 ⋆ AcbSlot yb ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
           CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆
             P0) mR)) mE1 :=
      sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, ⟨acbAt_to_acbReads_tl (by framecalc using hO), hO⟩⟩
    framecalc using ht
  refine wp_call_spec hAcbLog ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st1, vX, _, hStep0E1.1, hLogPre,
    fun rc2 st2 vL mE2 hrc2 hPS2 => ?_⟩
  have hStep0E2 := CaStep.trans hStep0E1 (CaStep.of_pool hPS2 har6)
  dsimp only; refine ⟨fun h12 hContL hmE2 => ?_, fun h02 hmE2 => ?_⟩
  rotate_left
  · subst h02; fbranch hbad _hok; · exact absurd rfl hbad
    have hmE2F := sep_mono (P' := Fa1 st2) (fun _ h => hMoA1 st1 st2 _ hPS2.2 h)
      (by framecalc using hmE2 : (Fa1 st1 ⋆ _) mE2)
    have hm2Ctx := hReA1 st2 _ mE2 (by framecalc using hmE2F)
    have hm2U := sep_mono (P' := CaUnaryPre L st2 cs1 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono (PoolState.Extends.trans hStepE1.2.1 hPS2.2)
        hStepE1.2.2.2.2.1 h)
      (by framecalc using hm2Ctx : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE2)
    exact hJfb st2 ar6 cs1 _ mE2 hStep0E2 (by framecalc using hm2U)
  subst h12; fbranch _hok2 hbad2; rotate_left; · exact absurd hbad2 (by decide)
  have hContL' : vL.contains (caComplexLog (caComplexExp zY)) := hContL _ hContX' trivial
  have hmE2F := sep_mono (P' := Fa1 st2) (fun _ h => hMoA1 st1 st2 _ hPS2.2 h)
    (by framecalc using hmE2 : (Fa1 st1 ⋆ _) mE2)
  have hm2Ctx := hReA1 st2 _ mE2 (by framecalc using hmE2F)
  have haLt1 : aidx < cs1.args.length := by have := hStepE1.2.2.2.2.1.2.2.1; omega
  have hArgY1 : cs1.args[aidx]? = some yElem := by
    rw [hStepE1.2.2.2.2.1.2.2.2.2.2.1 aidx haLt, hArgY]
  have hwfY1 := caElemWf_mono_ctx hStepE1.2.2.2.2.1 hwfY
  have hEv3Pre : (CaCtxFullAt L ctx st2 ar6 cs1 ⋆ AcbSlot yb ⋆
      CaReadPre L st2 cs1 (L.argsPtr + BitVec.ofNat 64 aidx * 144) yElem
        (AcbAt st2 lb vL ⋆ AcbAt st1 xb vX ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
         CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) mE2 :=
           by
    obtain ⟨mCA, mO, hu, hd, hCA, hO⟩ := sep_iff.mp (by framecalc using hm2Ctx :
      ((CaCtxFullAt L ctx st2 ar6 cs1 ⋆ AcbSlot yb) ⋆
        (AcbAt st2 lb vL ⋆ AcbAt st1 xb vX ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
         CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) mE2)
    have hRdY : CaReadable L st2 cs1 mO (L.argsPtr + BitVec.ofNat 64 aidx * 144) yElem :=
      Or.inr (Or.inl ⟨aidx, haLt1, hyPtrEq, hArgY1⟩)
    have ht : ((CaCtxFullAt L ctx st2 ar6 cs1 ⋆ AcbSlot yb) ⋆
        CaReadPre L st2 cs1 (L.argsPtr + BitVec.ofNat 64 aidx * 144) yElem
          (AcbAt st2 lb vL ⋆ AcbAt st1 xb vX ⋆ ArbSlot imD ⋆ ArbSlot twoPi ⋆ cell64 kBi wk0 ⋆
           CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆ CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0)) mE2 :=
      sep_iff.mpr ⟨mCA, mO, hu, hd, hCA, ⟨hRdY, hO⟩⟩
    framecalc using ht
  refine wp_call_spec hEvalAcb ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st2, ar6, cs1, yElem, _, hStep0E2.1, har6, hwfY1, hEv3Pre,
    fun rc3 st3 cs3 vY mE3 hrc3 hStepE3 => ?_⟩
  have hStep0E3 := CaStep.trans hStep0E2 hStepE3
  have hExt03 := CaCtxState.Extends.trans hStepE1.2.2.2.2.1 hStepE3.2.2.2.2.1
  have hPool03 := PoolState.Extends.trans hStepE1.2.1 (PoolState.Extends.trans hPS2.2 hStepE3.2.1)
  dsimp only; refine ⟨fun h13 hContY hmE3 => ?_, fun h03 hmE3 => ?_⟩
  rotate_left
  · subst h03; fbranch hbad _hok; · exact absurd rfl hbad
    have hm3U := sep_mono (P' := CaUnaryPre L st3 cs3 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono hPool03 hExt03 h)
      (by framecalc using hmE3 : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE3)
    exact hJfb st3 ar6 cs3 _ mE3 hStep0E3 (by framecalc using hm3U)
  subst h13; fbranch _hok3 hbad3; rotate_left; · exact absurd hbad3 (by decide)
  have hContY' : vY.contains zY := hContY _ (caDen_mono_ctx hcs0Wf hExt03 hDenY)
  wp_unfold
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hmE3), ?_⟩
  obtain ⟨Fa3, hSpA3, hMoA3, hReA3⟩ := caCtxFullAt_split_arb (by framecalc using hmE3 :
    (CaCtxFullAt L ctx st3 ar6 cs3 ⋆ _) mE3)
  have hm3L := sep_mono (P' := ArbAt st3 lb vL.1 ⋆ ArbAt st3 (lb + 40#64) vL.2)
    (fun _ h => AcbAt.mono hStepE3.2.1 h)
    (by framecalc using hSpA3 : (AcbAt st2 lb vL ⋆ _) mE3)
  have hm3LY := sep_mono (P' := ArbAt st3 yb vY.1 ⋆ ArbAt st3 (yb + 40#64) vY.2)
    (fun _ h => h) (by framecalc using hm3L : (AcbAt st3 yb vY ⋆ _) mE3)
  have hNeImL : imD ≠ lb + 40 := arbSlot_ne_arbAt_tl (m := mE3) (by framecalc using hm3LY)
  refine wp_call_spec hArbSub ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st3, vL.2, vY.2, _, hStep0E3.1,
    by simp only [hNeImL, ↓reduceIte]; framecalc using hm3LY,
    fun rc4 st4 vIm1 mE4 hrc4 hPS4 => ?_⟩
  have hStep0E4 := CaStep.trans hStep0E3 (CaStep.of_pool hPS4 har6)
  dsimp only; refine ⟨fun h14 hContIm1 hmE4 => ?_, fun h04 hmE4 => ?_⟩
  rotate_left
  · subst h04; fbranch hbad _hok; · exact absurd rfl hbad
    have hm4F := sep_mono (P' := Fa3 st4) (fun _ h => hMoA3 st3 st4 _ hPS4.2 h)
      (by framecalc using hmE4 : (Fa3 st3 ⋆ _) mE4)
    have hm4Ctx := hReA3 st4 _ mE4 (by framecalc using hm4F)
    have hm4U := sep_mono (P' := CaUnaryPre L st4 cs3 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono (PoolState.Extends.trans hPool03 hPS4.2) hExt03 h)
      (by framecalc using hm4Ctx : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE4)
    exact hJfb st4 ar6 cs3 _ mE4 hStep0E4 (by framecalc using hm4U)
  subst h14; fbranch _hok4 hbad4; rotate_left; · exact absurd hbad4 (by decide)
  have hContIm1' : vIm1.contains ((caComplexLog (caComplexExp zY)).2 - zY.2) :=
    hContIm1 _ _ hContL'.2 hContY'.2 trivial
  have hm4F := sep_mono (P' := Fa3 st4) (fun _ h => hMoA3 st3 st4 _ hPS4.2 h)
    (by framecalc using hmE4 : (Fa3 st3 ⋆ _) mE4)
  wp_unfold
  have hm4Ctx := hReA3 st4 _ mE4 (by framecalc using hm4F)
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm4Ctx), ?_⟩
  refine wp_call_spec hArbPi ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st4, _, hStep0E4.1, by framecalc using hm4F,
    fun rc5 st5 vPi mE5 hrc5 hPS5 => ?_⟩
  have hStep0E5 := CaStep.trans hStep0E4 (CaStep.of_pool hPS5 har6)
  dsimp only; refine ⟨fun h15 hContPi _ hmE5 => ?_, fun h05 hmE5 => ?_⟩
  rotate_left
  · subst h05; fbranch hbad _hok; · exact absurd rfl hbad
    have hm5F := sep_mono (P' := Fa3 st5) (fun _ h => hMoA3 st4 st5 _ hPS5.2 h)
      (by framecalc using hmE5 : (Fa3 st4 ⋆ _) mE5)
    have hm5Ctx := hReA3 st5 _ mE5 (by framecalc using hm5F)
    have hm5U := sep_mono (P' := CaUnaryPre L st5 cs3 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono
        (PoolState.Extends.trans hPool03 (PoolState.Extends.trans hPS4.2 hPS5.2)) hExt03 h)
      (by framecalc using hm5Ctx : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE5)
    exact hJfb st5 ar6 cs3 _ mE5 hStep0E5 (by framecalc using hm5U)
  subst h15; fbranch _hok5 hbad5; rotate_left; · exact absurd hbad5 (by decide)
  have hm5F := sep_mono (P' := Fa3 st5) (fun _ h => hMoA3 st4 st5 _ hPS5.2 h)
    (by framecalc using hmE5 : (Fa3 st4 ⋆ _) mE5)
  wp_unfold
  have hm5Ctx := hReA3 st5 _ mE5 (by framecalc using hm5F)
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm5Ctx), ?_⟩
  refine wp_call_spec hArbMulSi ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st5, vPi, _, hStep0E5.1, trivial,
    by simp only [↓reduceIte]; framecalc using hm5F,
    fun rc6 st6 v2Pi mE6 hrc6 hPS6 => ?_⟩
  have hStep0E6 := CaStep.trans hStep0E5 (CaStep.of_pool hPS6 har6)
  dsimp only; refine ⟨fun h16 hCont2Pi _ hmE6 => ?_, fun h06 hmE6 => ?_⟩
  rotate_left
  · subst h06; fbranch hbad _hok; · exact absurd rfl hbad
    have hm6F := sep_mono (P' := Fa3 st6) (fun _ h => hMoA3 st5 st6 _ hPS6.2 h)
      (by framecalc using hmE6 : (Fa3 st5 ⋆ _) mE6)
    have hm6Ctx := hReA3 st6 _ mE6 (by framecalc using hm6F)
    have hm6U := sep_mono (P' := CaUnaryPre L st6 cs3 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono
        (PoolState.Extends.trans hPool03
          (PoolState.Extends.trans hPS4.2 (PoolState.Extends.trans hPS5.2 hPS6.2))) hExt03 h)
      (by framecalc using hm6Ctx : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE6)
    exact hJfb st6 ar6 cs3 _ mE6 hStep0E6 (by framecalc using hm6U)
  subst h16; fbranch _hok6 hbad6; rotate_left; · exact absurd hbad6 (by decide)
  have h2Int : (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 := by decide
  have hCont2Pi' : v2Pi.contains (cPi * CReal.ofRat 2) := by
    have h1 := hCont2Pi cPi hContPi
    rw [h2Int, show ((2 : Int) : Rat) = 2 from rfl] at h1; exact h1
  have hm6F := sep_mono (P' := Fa3 st6) (fun _ h => hMoA3 st5 st6 _ hPS6.2 h)
    (by framecalc using hmE6 : (Fa3 st5 ⋆ _) mE6)
  wp_unfold
  have hm6Ctx := hReA3 st6 _ mE6 (by framecalc using hm6F)
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm6Ctx), ?_⟩
  have hm6Im := sep_mono (P' := ArbAt st6 imD vIm1)
    (fun _ h => ArbAt.mono (PoolState.Extends.trans hPS5.2 hPS6.2) h)
    (by framecalc using hm6F : (ArbAt st4 imD vIm1 ⋆ _) mE6)
  refine wp_call_spec hArbDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st6, vIm1, v2Pi, _, hStep0E6.1,
    by simp only [↓reduceIte]; framecalc using hm6Im,
    fun rc7 st7 vIm2 mE7 hrc7 hPS7 => ?_⟩
  have hStep0E7 := CaStep.trans hStep0E6 (CaStep.of_pool hPS7 har6)
  dsimp only; refine ⟨fun h17 hContIm2 hmE7 => ?_, fun h07 hmE7 => ?_⟩
  rotate_left
  · subst h07; fbranch hbad _hok; · exact absurd rfl hbad
    have hm7F := sep_mono (P' := Fa3 st7) (fun _ h => hMoA3 st6 st7 _ hPS7.2 h)
      (by framecalc using hmE7 : (Fa3 st6 ⋆ _) mE7)
    have hm7Ctx := hReA3 st7 _ mE7 (by framecalc using hm7F)
    have hm7U := sep_mono (P' := CaUnaryPre L st7 cs3 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono
        (PoolState.Extends.trans hPool03
          (PoolState.Extends.trans hPS4.2
            (PoolState.Extends.trans hPS5.2 (PoolState.Extends.trans hPS6.2 hPS7.2)))) hExt03 h)
      (by framecalc using hm7Ctx : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE7)
    exact hJfb st7 ar6 cs3 _ mE7 hStep0E7 (by framecalc using hm7U)
  subst h17; fbranch _hok7 hbad7; rotate_left; · exact absurd hbad7 (by decide)
  have h2PiNe : cPi * CReal.ofRat 2 ≠ 0 :=
    (cReal_mul_pos hT.cPi_pos ((cReal_ofRat_lt_iff 0 2).mpr (by decide))).2.symm
  have hContIm2' : vIm2.contains (((caComplexLog (caComplexExp zY)).2 - zY.2) /
      (cPi * CReal.ofRat 2)) := hContIm2 _ _ hContIm1' hCont2Pi' h2PiNe
  have hm7F := sep_mono (P' := Fa3 st7) (fun _ h => hMoA3 st6 st7 _ hPS7.2 h)
    (by framecalc using hmE7 : (Fa3 st6 ⋆ _) mE7)
  wp_unfold
  have hm7Ctx := hReA3 st7 _ mE7 (by framecalc using hm7F)
  refine ⟨L.arbPtr, caCtxFullAt_load_arb (by framecalc using hm7Ctx), ?_⟩
  refine wp_call_spec hArbUniq ?_; dsimp only [vals, Arg.val]
  refine ⟨L.poolPtr, L.scrPtr, L.scrCap, st7, vIm2, wk0, _, hStep0E7.1,
    by framecalc using hm7F, fun rc8 st8 kH kZ mE8 hrc8 hPS8 => ?_⟩
  have hStep0E8 := CaStep.trans hStep0E7 (CaStep.of_pool hPS8 har6)
  have hPool08 := PoolState.Extends.trans hPool03
    (PoolState.Extends.trans hPS4.2 (PoolState.Extends.trans hPS5.2
      (PoolState.Extends.trans hPS6.2 (PoolState.Extends.trans hPS7.2 hPS8.2))))
  dsimp only; refine ⟨fun h18 hDenK hUniqK hmE8 => ?_, fun h08 hmE8 => ?_⟩
  rotate_left
  · subst h08; fbranch hbad _hok; · exact absurd rfl hbad
    have hm8F := sep_mono (P' := Fa3 st8) (fun _ h => hMoA3 st7 st8 _ hPS8.2 h)
      (by framecalc using hmE8 : (Fa3 st7 ⋆ _) mE8)
    have hm8Ctx := hReA3 st8 _ mE8 (by framecalc using hm8F)
    have hm8U := sep_mono (P' := CaUnaryPre L st8 cs3 resPtr xPtr x R)
      (fun _ h => caLog_unaryPre_mono hPool08 hExt03 h)
      (by framecalc using hm8Ctx : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE8)
    exact hJfb st8 ar6 cs3 _ mE8 hStep0E8 (by framecalc using hm8U)
  subst h18; fbranch _hok8 hbad8; rotate_left; · exact absurd hbad8 (by decide)
  have hm8F := sep_mono (P' := Fa3 st8) (fun _ h => hMoA3 st7 st8 _ hPS8.2 h)
    (by framecalc using hmE8 : (Fa3 st7 ⋆ _) mE8)
  have hm8Ctx := hReA3 st8 _ mE8 (by framecalc using hm8F)
  have hm8Ic := sep_mono (P' := CaFullAt st8 ic icE) (fun _ h => CaFullAt.mono hPool08 h)
    (by framecalc using hm8Ctx : (CaFullAt st0 ic icE ⋆ _) mE8)
  have hm8Sl := sep_mono (P' := CaFullSlot resPtr ⋆ R) (fun _ h => caLog_unaryPre_to_caFullSlot h)
    (by framecalc using hm8Ic : (CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ _) mE8)
  have haLt3 : aidx < cs3.args.length := by have := hExt03.2.2.1; omega
  have hArgY3 : cs3.args[aidx]? = some yElem := by
    rw [hExt03.2.2.2.2.2.1 aidx haLt, hArgY]
  exact caLog_exp_finish_wp Γ hAlloc hCopy hPi hMul hMulSi hSetZ hAdd hStep0E8
    (caElemWf_mono_ctx hExt03 hwfIc)
    (by rw [caFieldScale_elem_mono hcs0Wf hExt03 hwfIc]; exact hscIc)
    (caDen_mono_ctx hcs0Wf hExt03 hDenIc) haLt3 hArgY3
    (caElemWf_mono_ctx hExt03 hwfY)
    (by rw [caFieldScale_elem_mono hcs0Wf hExt03 hwfY]; exact hscY)
    (caDen_mono_ctx hcs0Wf hExt03 hDenY) hDenK
    (caLog_exp_cert_k hT zY hContIm2' hUniqK) (by framecalc using hm8Sl) hFail hSucc

/-! ## 4. Branch 3a Helper: Single `CA_EXT_EXP(y)` Generator Scan (`caLog_exp_branch_wp`) -/

abbrev caLogExpBranchExpr (ctx resPtr xPtr poolPtr arenaPtr ic pic fPtr : BitVec 64)
    (Jfb : Cont []) : Expr Val Cont [i64] :=
  .load i64 (Arg.var fPtr) fun ld6 =>
  .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld6, Arg.imm 2, ()) } fun p15 =>
  .jnz (Arg.var p15.1)
    (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 80, ()) } fun p16 =>
     .load i64 (Arg.var p16.1) fun ld7 =>
     .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld7, Arg.imm 1, ()) } fun p17 =>
     .jnz (Arg.var p17.1)
       (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 120, ()) } fun p18 =>
        .load i64 (Arg.var p18.1) fun ld8 =>
        .let_
          { code := .cmp .eq i64 .bool rfl, args := (Arg.var ld8, Arg.imm 1, ()) } fun p19 =>
        .jnz (Arg.var p19.1)
          (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 64, ()) } fun p20 =>
           .load i64 (Arg.var p20.1) fun ld9 =>
           .let_ { code := .mul i64, args := (Arg.imm 0, Arg.imm 8, ()) } fun p21 =>
           .let_ { code := .add i64, args := (Arg.var ld9, Arg.var p21.1, ()) } fun p22 =>
           .load i64 (Arg.var p22.1) fun ld10 =>
           .call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
             (Arg.var poolPtr, Arg.var ld10, Arg.imm 3, ()) fun p23 =>
           .let_ { code := .sext 32 64, args := (Arg.imm (0 : BitVec 32), ()) } fun p24 =>
           .let_
             { code := .cmp .eq i64 .bool rfl, args := (Arg.var p23.1, Arg.var p24.1, ()) }
               fun p25 =>
           .jnz (Arg.var p25.1)
             (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 104, ()) } fun p26 =>
              .call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_is_one"
                (Arg.var poolPtr, Arg.var p26.1, ()) fun p27 =>
              .let_
                { code := .cmp .ne i64 .bool rfl, args := (Arg.var p27.1, Arg.imm 0, ()) }
                  fun p28 =>
              .jnz (Arg.var p28.1)
                (.let_ { code := .add i64, args := (Arg.var xPtr, Arg.imm 96, ()) } fun p29 =>
                 .load i64 (Arg.var p29.1) fun nvLd =>
                 .group (sig := [[i64, i64, i64]]) (fun Js1 =>
                   Blocks.cons (fun p30 =>
                     .let_
                       { code := .cmp .ult i64 .bool rfl, args :=
                         (Arg.var p30.2.2.1, Arg.var nvLd, ()) } fun p31 =>
                     .jnz (Arg.var p31.1)
                       (.let_
                         { code := .add i64, args := (Arg.var xPtr, Arg.imm 72, ()) }
                           fun p32 =>
                        .load i64 (Arg.var p32.1) fun ld11 =>
                        .let_
                          { code := .mul i64, args := (Arg.var p30.2.2.1, Arg.imm 4, ()) }
                            fun p33 =>
                        .let_
                          { code := .add i64, args := (Arg.var ld11, Arg.var p33.1, ()) }
                            fun p34 =>
                        .load i32 (Arg.var p34.1) fun ld12 =>
                        .group (sig := [[i64, i64]]) (fun _JsN =>
                          Blocks.cons (fun pN =>
                            .let_
                              { code := .add i64, args := (Arg.var p30.2.2.1, Arg.imm 1, ()) }
                                fun p35 =>
                            .jump Js1.1 (Arg.var pN.1, Arg.var pN.2.1, Arg.var p35.1, ()))
                          Blocks.nil)
                        (fun JsN =>
                          .group (sig := [[]]) (fun _JsE =>
                            Blocks.cons (fun _ =>
                              .group (sig := [[i64]]) (fun _JsO =>
                                Blocks.cons (fun pO =>
                                  .jump JsN.1 (Arg.var p30.1, Arg.var pO.1, ()))
                                Blocks.nil)
                              (fun JsO =>
                                .let_ { code := .cmp .ne i32 .bool rfl,
                                        args :=
                                          (Arg.var ld12, Arg.imm (0 : BitVec 32), ()) }
                                            fun bNz =>
                                .jnz (Arg.var bNz.1) (.jump JsO.1 (Arg.imm 0, ()))
                                  (.jump JsO.1 (Arg.var p30.2.1, ()))))
                            Blocks.nil)
                          (fun JsE =>
                            .let_ { code := .cmp .eq i32 .bool rfl,
                                    args :=
                                      (Arg.var ld12, Arg.imm (1 : BitVec 32), ()) } fun b1 =>
                            .jnz (Arg.var b1.1)
                              (.let_
                                { code := .add i64, args := (Arg.var ctx, Arg.imm 24, ()) }
                                  fun p36 =>
                               .load i64 (Arg.var p36.1) fun ld13 =>
                               .let_
                                 { code := .add i64, args := (Arg.var fPtr, Arg.imm 16, ()) }
                                   fun p37 =>
                               .load i64 (Arg.var p37.1) fun ld14 =>
                               .let_
                                 { code := .mul i64, args :=
                                   (Arg.var p30.2.2.1, Arg.imm 8, ()) } fun p38 =>
                               .let_
                                 { code := .add i64, args :=
                                   (Arg.var ld14, Arg.var p38.1, ()) } fun p39 =>
                               .load i64 (Arg.var p39.1) fun ld15 =>
                               .let_
                                 { code := .mul i64, args := (Arg.var ld15, Arg.imm 224, ()) }
                                   fun p40 =>
                               .let_
                                 { code := .add i64, args :=
                                   (Arg.var ld13, Arg.var p40.1, ()) } fun p41 =>
                               .load i64 (Arg.var p41.1) fun ld16 =>
                               .let_
                                 { code := .cmp .eq i64 .bool rfl, args :=
                                   (Arg.var ld16, Arg.imm 3, ()) } fun p42 =>
                               .jnz (Arg.var p42.1)
                                 (.let_
                                   { code := .add i64, args := (Arg.var ctx, Arg.imm 24, ()) }
                                     fun q36 =>
                                  .load i64 (Arg.var q36.1) fun ld17 =>
                                  .let_
                                    { code := .add i64, args :=
                                      (Arg.var fPtr, Arg.imm 16, ()) } fun q37 =>
                                  .load i64 (Arg.var q37.1) fun ld18 =>
                                  .let_
                                    { code := .mul i64, args :=
                                      (Arg.var p30.2.2.1, Arg.imm 8, ()) } fun q38 =>
                                  .let_
                                    { code := .add i64, args :=
                                      (Arg.var ld18, Arg.var q38.1, ()) } fun q39 =>
                                  .load i64 (Arg.var q39.1) fun ld19 =>
                                  .let_
                                    { code := .mul i64, args :=
                                      (Arg.var ld19, Arg.imm 224, ()) } fun q40 =>
                                  .let_
                                    { code := .add i64, args :=
                                      (Arg.var ld17, Arg.var q40.1, ()) } fun q41 =>
                                  .let_
                                    { code := .add i64, args :=
                                      (Arg.var q41.1, Arg.imm 16, ()) } fun q42 =>
                                  .load i64 (Arg.var q42.1) fun ld20 =>
                                  .let_ { code := .cmp .ne i64 .bool rfl,
                                          args :=
                                            (Arg.var ld20, Arg.imm 18446744073709551615, ()) }
                                              fun bA =>
                                  .jnz (Arg.var bA.1)
                                    (.group (sig := [[i64]]) (fun _JsH =>
                                       Blocks.cons (fun pH =>
                                         .jump JsN.1 (Arg.var p30.2.2.1, Arg.var pH.1, ()))
                                       Blocks.nil)
                                     (fun JsH =>
                                       .let_ { code := .cmp .ult i64 .bool rfl,
                                               args :=
                                                 (Arg.var p30.1, Arg.var nvLd, ()) }
                                                   fun bDup =>
                                       .jnz (Arg.var bDup.1) (.jump JsH.1 (Arg.imm 0, ()))
                                         (.jump JsH.1 (Arg.var p30.2.1, ()))))
                                    (.jump JsE.1 ()))
                                 (.jump JsE.1 ()))
                              (.jump JsE.1 ()))))
                       (.group (sig := [[]]) (fun _Js2 =>
                          Blocks.cons (fun _ => .jump Jfb ()) Blocks.nil)
                        (fun Js2 =>
                         .let_
                           { code := .cmp .ne i64 .bool rfl, args :=
                             (Arg.var p30.2.1, Arg.imm 0, ()) } fun bOk =>
                         .jnz (Arg.var bOk.1)
                           (.let_
                             { code := .cmp .ult i64 .bool rfl, args :=
                               (Arg.var p30.1, Arg.var nvLd, ()) } fun bHit =>
                            .jnz (Arg.var bHit.1)
                              (.let_
                                { code := .add i64, args := (Arg.var ctx, Arg.imm 72, ()) }
                                  fun rA =>
                               .load i64 (Arg.var rA.1) fun argsP =>
                               .let_
                                 { code := .add i64, args := (Arg.var ctx, Arg.imm 24, ()) }
                                   fun rE =>
                               .load i64 (Arg.var rE.1) fun extsP =>
                               .let_
                                 { code := .add i64, args := (Arg.var fPtr, Arg.imm 16, ()) }
                                   fun rF =>
                               .load i64 (Arg.var rF.1) fun fExtP =>
                               .let_
                                 { code := .mul i64, args := (Arg.var p30.1, Arg.imm 8, ()) }
                                   fun rH8 =>
                               .let_
                                 { code := .add i64, args :=
                                   (Arg.var fExtP, Arg.var rH8.1, ()) } fun rFH =>
                               .load i64 (Arg.var rFH.1) fun eH =>
                               .let_
                                 { code := .mul i64, args := (Arg.var eH, Arg.imm 224, ()) }
                                   fun rE2 =>
                               .let_
                                 { code := .add i64, args :=
                                   (Arg.var extsP, Arg.var rE2.1, ()) } fun rEE =>
                               .let_
                                 { code := .add i64, args := (Arg.var rEE.1, Arg.imm 16, ()) }
                                   fun rEA =>
                               .load i64 (Arg.var rEA.1) fun aH =>
                               .let_
                                 { code := .mul i64, args := (Arg.var aH, Arg.imm 144, ()) }
                                   fun rA1 =>
                               .let_
                                 { code := .add i64, args :=
                                   (Arg.var argsP, Arg.var rA1.1, ()) } fun yP =>
                               caLogExpCertExpr ctx resPtr xPtr arenaPtr ic pic yP.1 Js2.1)
                              (.jump Js2.1 ()))
                           (.jump Js2.1 ()))))
                   Blocks.nil)
                 (fun Js1 => .jump Js1.1 (Arg.var nvLd, Arg.imm 1, Arg.imm 0, ())))
                (.jump Jfb ()))
             (.jump Jfb ()))
          (.jump Jfb ()))
       (.jump Jfb ()))
    (.jump Jfb ())

private theorem caLog_exp_den_eq {cs0 : CaCtxState} {fi hit eIdx : Nat} {Nx Dx : FmpzMpoly}
    {es : List Nat} {ideal : List FmpzMpoly} {isVieta : Bool} {sc : Int} {vp : FmpzPoly}
    {nTerm : MpolyTerm} {eEnt : CaExtEntry} {zx zY : CComplex}
    (hGetF : cs0.fields[fi]? = some (.mpoly es ideal isVieta sc vp))
    (hscX0 : caFieldScale cs0 (caElemFieldIdx (.mpolyQ fi Nx Dx)) = 1)
    (hDenX0 : caDen cs0.toRef (.mpolyQ fi Nx Dx) = some zx)
    (hnvN : Nx.nvars = es.length) (hnvD : Dx.nvars = es.length)
    (hNxEq : Nx.terms = [nTerm]) (hnCoeff1 : nTerm.coeff = 1)
    (hDxOne : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩])
    (hHitLt : hit < es.length) (hnExpLen : nTerm.exp.length = es.length)
    (hExpAll : ∀ j : Nat, j < es.length → (hj : j < nTerm.exp.length) →
      nTerm.exp[j]'hj = if j = hit then 1 else 0)
    (hGetEs : es[hit]? = some eIdx) (hGetEx : cs0.exts[eIdx]? = some eEnt)
    (hExpK : eEnt.kind = .expOf zY) :
    zx = caComplexExp zY := by
  have hsc1 : isVieta = true → sc = 1 := fun hv => by
    subst hv
    simp only [caFieldScale, caElemFieldIdx, hGetF, Option.map_some, Option.getD_some,
      CaFieldEntry.scale] at hscX0
    exact hscX0
  simp only [caDen, CaCtxState.toRef, List.getElem?_map, hGetF, Option.map_some] at hDenX0
  have hNxEq' : Nx = ⟨es.length, [⟨1, nTerm.exp⟩]⟩ := by
    cases Nx with
    | mk nvs ts =>
      dsimp only at hnvN hNxEq; subst hnvN; subst hNxEq
      congr 1; congr 1; cases nTerm; dsimp only at hnCoeff1; subst hnCoeff1; rfl
  have hDxEq' : Dx = ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩ := by
    cases Dx with
    | mk nvs ts => dsimp only at hnvD hDxOne; subst hnvD; subst hDxOne; rfl
  have h1Nz : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h => by
    have := (CReal.ofRat_inj (p := 1) (q := 0)).mp
      (by simpa [CReal.ofRat_one, CReal.ofRat_zero] using congrArg Prod.fst h)
    grind
  rw [hNxEq', hDxEq', caLog_evalMpolyC_one,
    caLog_evalMpolyC_single_unit hHitLt hnExpLen (fun j hj => hExpAll j hj (by omega))] at hDenX0
  simp only [h1Nz, ↓reduceIte] at hDenX0
  have hEnvHit : ((CaFieldEntry.mpoly es ideal isVieta sc vp).toRef cs0.exts).env hit =
      caComplexExp zY := by
    cases isVieta with
    | false =>
      simp only [CaFieldEntry.toRef, CaFieldRef.env, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_map, hGetEs, Option.map_some, hGetEx, hExpK, CaExtKind.denote]
    | true =>
      simp only [CaFieldEntry.toRef, CaFieldRef.env, ↓reduceIte, List.getElem?_map,
        hGetEs, Option.map_some, hGetEx, hExpK, CaExtKind.denote, hsc1 rfl]
      have h1R : ((1 : Int) : Rat) = 1 := rfl
      rw [h1R, CReal.ofRat_one]
      apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  rw [hEnvHit] at hDenX0
  have hDiv1 : caComplexDiv (caComplexExp zY) (1, 0) = caComplexExp zY := by
    rw [cComplex_cDiv_eq_iff h1Nz]; apply CComplex.ext <;> dsimp only [CComplex.cMul] <;> grind
  rw [hDiv1] at hDenX0
  exact (Option.some.inj hDenX0).symm

set_option maxHeartbeats 600000 in
theorem caLog_exp_branch_wp (Γ : Env) (hT : CaTransLaws)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hIsOne : Γ.Has "fmpz_mpoly_is_one" fmpzMpolyIsOneReadsSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hEvalAcb : Γ.Has "ca_eval_acb" caEvalAcbFullSpec)
    (hAcbLog : Γ.Has "acb_log" CaDeps.acbLogSpec)
    (hArbSub : Γ.Has "arb_sub" CaDeps.arbSubSpec)
    (hArbPi : Γ.Has "arb_const_pi" CaDeps.arbConstPiSpec)
    (hArbMulSi : Γ.Has "arb_mul_si" arbMulSiSpec)
    (hArbDiv : Γ.Has "arb_div" CaDeps.arbDivSpec)
    (hArbUniq : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzCtxSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hPi : Γ.Has "ca_pi" caPiFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hSetZ : Γ.Has "ca_set_fmpz" caSetFmpzFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    {L : CaCtxLayout} {ctx resPtr xPtr ic pic : BitVec 64}
    {st st0 : PoolState} {ar ar0 : ArenaState} {cs cs0 : CaCtxState}
    {x icE : CaElemRef} {zx : CComplex}
    {P0 R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64} {Jfb : Cont []}
    (hStep0 : CaStep st st0 ar ar0 cs cs0)
    (hwfX0 : CaElemWf cs0 x) (hscX0 : caFieldScale cs0 (caElemFieldIdx x) = 1)
    (hDenX0 : caDen cs0.toRef x = some zx)
    (hNotSp : ∀ tag, x ≠ .special tag)
    (hwfIc : CaElemWf cs0 icE) (hscIc : caFieldScale cs0 (caElemFieldIdx icE) = 1)
    (hDenIc : caDen cs0.toRef icE = some (0, 1))
    (hm0 : (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaFullAt st0 ic icE ⋆ CaFullSlot pic ⋆
      CaUnaryPre L st0 cs0 resPtr xPtr x R ⋆ P0) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      CaElemWf cs' xr → caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexLog zx) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m')
    (hJfb : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaUnaryPre L st' cs' resPtr xPtr x R) m' →
      Jfb () m') :
    let fPtr := L.fieldsPtr + BitVec.ofNat 64 (caElemFieldIdx x) * 96
    wp Γ Q X (caLogExpBranchExpr ctx resPtr xPtr L.poolPtr L.arenaPtr ic pic fPtr Jfb) m0 := by
  dsimp only [caLogExpBranchExpr]; wp_unfold
  have hFb0 : Jfb () m0 := hJfb st0 ar0 cs0 _ m0 hStep0 (by framecalc using hm0)
  obtain ⟨hcs0Wf, hUnp⟩ := caCtxFullAt_unpack (by framecalc using hm0 :
    (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ _) m0)
  have hfiMul : ∀ fi : Nat, BitVec.ofNat 64 fi * (96 : BitVec 64) = BitVec.ofNat 64 (96 * fi) :=
    fun fi => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (96 : BitVec 64).toNat = 96 from rfl]
      rw [Nat.mod_mul_mod, Nat.mul_comm]
  cases x with
  | special tag => exact absurd rfl (hNotSp tag)
  | rat q =>
    dsimp only [caElemFieldIdx]
    have h0Lt : 0 < cs0.fields.length := by
      cases h : cs0.fields with
      | nil => have hq0 := hcs0Wf.2.2.2.2.1; rw [h] at hq0; simp at hq0
      | cons _ _ => simp
    obtain ⟨F0, hF0⟩ := caLog_fieldArrayAt_split h0Lt
      (by framecalc using hUnp : (CaFieldArrayAt st0 L.fieldsPtr cs0.fields ⋆ _) m0)
    have hF0Eq : cs0.fields[0]'h0Lt = .qq := by
      have hq0 := hcs0Wf.2.2.2.2.1; rw [List.getElem?_eq_getElem h0Lt] at hq0
      exact Option.some.inj hq0
    rw [hF0Eq] at hF0; dsimp only [CaFieldFullAt] at hF0
    rw [hfiMul 0]
    refine ⟨0#64, loadVal_cell64 (by framecalc using hF0), ?_⟩
    fbranch hbad _hok; · exact absurd hbad (by decide)
    exact hFb0
  | nf fi poly =>
    dsimp only [caElemFieldIdx]
    obtain ⟨hfiLt, ⟨eIdx, nfMod, hGetF⟩, _⟩ := hwfX0
    obtain ⟨Ff, hFf⟩ := caLog_fieldArrayAt_split hfiLt
      (by framecalc using hUnp : (CaFieldArrayAt st0 L.fieldsPtr cs0.fields ⋆ _) m0)
    have hFEq : cs0.fields[fi]'hfiLt = .nf eIdx nfMod := by
      rw [List.getElem?_eq_getElem hfiLt] at hGetF; exact Option.some.inj hGetF
    rw [hFEq] at hFf
    obtain ⟨mF, _, huF, hdF, ⟨_, hFCells⟩, _⟩ := sep_iff.mp hFf
    rw [hfiMul fi]
    refine ⟨1#64, loadVal_of_memSub (by rw [← huF]; exact memSub_union_left hdF)
      (loadVal_cell64 (by framecalc using hFCells)), ?_⟩
    fbranch hbad _hok; · exact absurd hbad (by decide)
    exact hFb0
  | mpolyQ fi Nx Dx =>
    dsimp only [caElemFieldIdx]
    obtain ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩ := hwfX0
    have hfiLt : fi < cs0.fields.length := by
      cases hlt : decide (fi < cs0.fields.length)
      · exfalso; have hge : cs0.fields.length ≤ fi := by simp at hlt; omega
        rw [List.getElem?_eq_none hge] at hGetF; cases hGetF
      · simpa using hlt
    have hFWf : (CaFieldEntry.mpoly es ideal isVieta sc vp).Wf cs0.exts :=
      hcs0Wf.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hGetF)
    let nv := es.length
    have hnvLt : nv < 2 ^ 24 := hFWf.2.2.1
    obtain ⟨Ff, hFf⟩ := caLog_fieldArrayAt_split hfiLt
      (by framecalc using hUnp : (CaFieldArrayAt st0 L.fieldsPtr cs0.fields ⋆ _) m0)
    have hFEq : cs0.fields[fi]'hfiLt = .mpoly es ideal isVieta sc vp := by
      rw [List.getElem?_eq_getElem hfiLt] at hGetF; exact Option.some.inj hGetF
    rw [hFEq] at hFf
    obtain ⟨mF, _, huF, hdF, ⟨extPtr, _, _, _, _, _, _, hFCells⟩, _⟩ := sep_iff.mp hFf
    have hSubF : memSub mF m0 := by rw [← huF]; exact memSub_union_left hdF
    rw [hfiMul fi]
    refine ⟨2#64, loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells)), ?_⟩
    fbranch _hokK hbadK; rotate_left; · exact absurd rfl hbadK
    have hRdX := caLog_unaryPre_to_caReads_full (by framecalc using hm0 :
      (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ CaUnaryPre L st0 cs0 resPtr xPtr (.mpolyQ fi Nx Dx) R ⋆ _)
        m0)
    obtain
      ⟨mN, hSubN, cN, eN, hsN, cTailN, eTailN, hCanN, hU32N', hhsNLen, hAlNLt, _, hDenN, hCellsN⟩ :=
      hRdX.2.2.2.2.1
    obtain ⟨mD, hSubD, _, _, hsD, cTailD, _, _, _, hhsDLen, hAlDLt, _, _, hCellsD⟩ := hRdX.2.2.2.2.2
    dsimp only at hCanN hU32N' hhsNLen hAlNLt hhsDLen hAlDLt hDenN
    have hldLenN : loadVal m0 i64 (xPtr + 80#64) = some (BitVec.ofNat 64 Nx.terms.length) := by
      have hv := loadVal_of_memSub hSubN (loadVal_cell64 (by framecalc using hCellsN :
        (cell64 (xPtr + 64#64 + 16#64) (BitVec.ofNat 64 Nx.terms.length) ⋆ _) mN))
      rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 16#64 = 80#64 by decide] at hv
    refine ⟨BitVec.ofNat 64 Nx.terms.length, hldLenN, ?_⟩
    fbranch hLenN1 hLenNNe1; rotate_left; · exact hFb0
    have hldLenD : loadVal m0 i64 (xPtr + 120#64) = some (BitVec.ofNat 64 Dx.terms.length) := by
      have hv := loadVal_of_memSub hSubD (loadVal_cell64 (by framecalc using hCellsD :
        (cell64 (xPtr + 64#64 + 40#64 + 16#64) (BitVec.ofNat 64 Dx.terms.length) ⋆ _) mD))
      rwa [BitVec.add_assoc, BitVec.add_assoc,
        show (64#64 : BitVec 64) + (40#64 + 16#64) = 120#64 by decide] at hv
    refine ⟨BitVec.ofNat 64 Dx.terms.length, hldLenD, ?_⟩
    fbranch hLenD1 hLenDNe1; rotate_left; · exact hFb0
    have hNxLen1 : Nx.terms.length = 1 := by
      have h1 := congrArg BitVec.toNat hLenN1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1 : BitVec 64).toNat = 1 from rfl]
        at h1
      exact h1
    obtain ⟨nTerm, hNxEq⟩ : ∃ t : MpolyTerm, Nx.terms = [t] := by
      cases h : Nx.terms with
      | nil => simp [h] at hNxLen1
      | cons t tl => cases tl with | nil => exact ⟨t, rfl⟩ | cons _ _ => simp [h] at hNxLen1
    have h0N : 0 < hsN.length := by omega
    have hDenN0 := bigIntListDenotes_getElem hDenN 0 h0N (by simp [hNxEq])
    simp only [hNxEq, List.map_cons, List.getElem_cons_zero] at hDenN0
    have hldCN : loadVal m0 i64 (xPtr + 64#64) = some cN :=
      loadVal_of_memSub hSubN (loadVal_cell64 (by framecalc using hCellsN))
    have hldNC0 : loadVal m0 i64 (cN + (0 : BitVec 64) * 8) = some (hsN[0]'h0N) := by
      have hv := loadVal_of_memSub hSubN (loadVal_array64 (i := 0) (by simp; omega)
        (by framecalc using hCellsN : (array64 cN (hsN ++ cTailN) ⋆ _) mN))
      rw [List.getElem_append_left h0N] at hv
      simpa [show cN + (0 : BitVec 64) * 8 = cN + BitVec.ofNat 64 (8 * 0) by bv_normalize] using hv
    refine ⟨cN, hldCN, hsN[0]'h0N, hldNC0, ?_⟩
    obtain ⟨Fp, hSpP, _, _⟩ := caCtxFullAt_split_pool (by framecalc using hm0 :
      (CaCtxFullAt L ctx st0 ar0 cs0 ⋆ _) m0)
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, nTerm.coeff, 1, _, hStep0.1, hDenN0, bigInt_denotes_one_tl st0,
      by framecalc using hSpP, ?_⟩
    wp_unfold
    have hs0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
    rw [hs0]; fbranch hCmp0 hCmpNe0; rotate_left; · exact hFb0
    have hnCoeff1 : nTerm.coeff = 1 := cmpInt64_eq_zero_iff_tl.mp hCmp0
    refine wp_call_spec hIsOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, Dx, _, hStep0.1, caLog_split_pool_unary_reads (by framecalc using hm0), ?_⟩
    wp_unfold; fbranch hIsOneNz hIsOne0; rotate_left; · exact hFb0
    have hDxOne : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩] := by
      by_cases h : Dx.terms = [⟨1, List.replicate Dx.nvars 0⟩]
      · exact h
      · simp only [h, ↓reduceIte] at hIsOneNz; exact absurd rfl hIsOneNz
    have hldNv : loadVal m0 i64 (xPtr + 96#64) = some (BitVec.ofNat 64 nv) := by
      have hv := loadVal_of_memSub hSubN (loadVal_cell64 (by framecalc using hCellsN :
        (cell64 (xPtr + 64#64 + 32#64) (BitVec.ofNat 64 Nx.nvars) ⋆ _) mN))
      rw [hnvN, BitVec.add_assoc, show (64#64 : BitVec 64) + 32#64 = 96#64 by decide] at hv
      exact hv
    refine ⟨BitVec.ofNat 64 nv, hldNv, ?_⟩
    have hnTermCan := hCanN.1 nTerm (by rw [hNxEq]; exact List.mem_cons_self ..)
    have hnExpLen : nTerm.exp.length = nv := by
      change nTerm.exp.length = es.length; rw [← hnvN]; exact hnTermCan.2
    let InvV : Nat × BitVec 64 × Nat → Prop := fun ⟨hit, okMon, v⟩ =>
      v ≤ nv ∧ (hit = nv ∨ hit < v) ∧
      (okMon ≠ 0#64 →
        (∀ j : Nat, j < v → (hj : j < nTerm.exp.length) →
          nTerm.exp[j]'hj = if j = hit then 1 else 0) ∧
        (∀ _hHitLt : hit < nv,
          ∃ (eIdx aidx : Nat) (eEnt : CaExtEntry) (zY : CComplex),
            es[hit]? = some eIdx ∧ cs0.exts[eIdx]? = some eEnt ∧
            eEnt.kind = .expOf zY ∧ eEnt.argIdx = some aidx))
    let MemV : Nat × BitVec 64 × Nat → Mem 64 → Prop := fun _ m' => m' = m0
    refine wp_while_record (α := Nat × BitVec 64 × Nat)
      (proj := fun s => (BitVec.ofNat 64 s.1, s.2.1, BitVec.ofNat 64 s.2.2, ()))
      (μ := fun s => nv - s.2.2) InvV MemV emp
      (fun Jv hJv => by
        wp_unfold; have h0 : MemV (nv, 1#64, 0) m0 := rfl
        exact hJv (nv, 1#64, 0) m0
          ⟨Nat.zero_le _, Or.inl rfl, fun _ => ⟨fun _ hj _ => by omega, fun h => by omega⟩⟩
          (by framecalc using h0))
      (fun Jv ⟨hit, okMon, v⟩ mlV ⟨hvLe, hHitB, hOkInv⟩ hmlV ihV => ?_)
    wp_unfold
    have hmlEq : m0 = mlV := (by framecalc using hmlV : MemV (hit, okMon, v) mlV).symm
    cases hmlEq
    have hvNat : (BitVec.ofNat 64 v).toNat = v := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hhitNat : (BitVec.ofNat 64 hit).toNat = hit := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fbranch hvLt hvGe
    · have hvLt' : v < nv := by rw [hvNat, hnvNat] at hvLt; exact hvLt
      have hldEN : loadVal m0 i64 (xPtr + 72#64) = some eN := by
        have hv := loadVal_of_memSub hSubN (loadVal_cell64 (by framecalc using hCellsN :
          (cell64 (xPtr + 64#64 + 8#64) eN ⋆ _) mN))
        rwa [BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 by decide] at hv
      have hv4 : BitVec.ofNat 64 v * (4 : BitVec 64) = BitVec.ofNat 64 (4 * v) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (4 : BitVec 64).toNat = 4 from rfl]
        rw [Nat.mod_mul_mod, Nat.mul_comm]
      have hEncList : mpolyEncodeExps Nx.terms = nTerm.exp.map (BitVec.ofNat 32) := by
        simp [hNxEq, mpolyEncodeExps]
      have hldEv : loadVal m0 i32 (eN + BitVec.ofNat 64 v * 4) =
          some (BitVec.ofNat 32 (nTerm.exp[v]'(by omega))) := by
        have hv := loadVal_of_memSub hSubN (loadVal_array (t := i32) (i := v) (by decide)
          (by simp [hEncList, hnExpLen]; omega) (by framecalc using hCellsN :
            (array (t := i32) eN (mpolyEncodeExps Nx.terms ++ eTailN) ⋆ _) mN))
        rw [List.getElem_append_left (by simp [hEncList, hnExpLen]; omega)] at hv
        change loadVal m0 i32 (eN + BitVec.ofNat 64 (4 * v)) = _ at hv
        rw [hv4]; simpa [hEncList] using hv
      refine ⟨eN, hldEN, BitVec.ofNat 32 (nTerm.exp[v]'(by omega)), hldEv, ?_⟩
      refine wp_join_state (α := Nat × BitVec 64) (fun s => (BitVec.ofNat 64 s.1, s.2, ()))
        (fun ⟨h', ok'⟩ mN' => m0 = mN' ∧ InvV (h', ok', v + 1))
        (fun _ ⟨h', ok'⟩ mN' ⟨hmN', hInv'⟩ => by
          cases hmN'; wp_unfold
          rw [bv64_ofNat_add_one (by omega)]
          exact ihV (h', ok', v + 1) m0 (by dsimp only; omega) hInv'
            (by have h0 : MemV (h', ok', v + 1) m0 := rfl; framecalc using h0))
        (fun JsN hJsN => ?_)
      refine wp_join0 (fun mE => m0 = mE)
        (fun _ mE hmE => by
          cases hmE; wp_unfold
          refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
            (fun ok' mO => m0 = mO ∧ InvV (hit, ok', v + 1))
            (fun _ ok' mO ⟨hmO, hInv'⟩ => by
              cases hmO; wp_unfold; exact hJsN (hit, ok') m0 ⟨rfl, hInv'⟩)
            (fun JsO hJsO => by
              fbranch heNz he0
              · exact hJsO 0#64 m0 ⟨rfl, by omega, by omega, fun h => absurd rfl h⟩
              · have hev0 : nTerm.exp[v]'(by omega) = 0 := by
                  have hlt32 := hU32N' nTerm (by rw [hNxEq]; exact List.mem_cons_self ..)
                    (nTerm.exp[v]'(by omega)) (List.getElem_mem (by omega))
                  have h1 := congrArg BitVec.toNat he0
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32,
                    show (0 : BitVec 32).toNat = 0 from rfl] at h1
                  exact h1
                refine hJsO okMon m0 ⟨rfl, by omega, by omega, fun hok => ?_⟩
                obtain ⟨hPrev, hHitInfo⟩ := hOkInv hok
                refine ⟨fun j hj hjl => ?_, hHitInfo⟩
                by_cases hjv : j = v
                · subst j
                  have hNeH : v ≠ hit := by omega
                  simp only [hNeH, ↓reduceIte]; exact hev0
                · exact hPrev j (by omega) hjl))
        (fun JsE hJsE => ?_)
      fbranch he1 heNe1; rotate_left; · exact hJsE m0 rfl
      have hev1 : nTerm.exp[v]'(by omega) = 1 := by
        have hlt32 := hU32N' nTerm (by rw [hNxEq]; exact List.mem_cons_self ..)
          (nTerm.exp[v]'(by omega)) (List.getElem_mem (by omega))
        have h1 := congrArg BitVec.toNat he1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, show (1 : BitVec 32).toNat = 1 from rfl]
          at h1
        exact h1
      have hvLtEs : v < es.length := hvLt'
      let evIdx := es[v]'hvLtEs
      have hevLt : evIdx < cs0.exts.length := hFWf.2.1 evIdx (List.getElem_mem hvLtEs)
      let eEnt := cs0.exts[evIdx]'hevLt
      have hldExtsP : loadVal m0 i64 (ctx + 24#64) = some L.extsPtr :=
        loadVal_cell64 (by framecalc using hUnp)
      have hldFExtP : loadVal m0 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
          some extPtr :=
        loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
      have hv8 : BitVec.ofNat 64 v * (8 : BitVec 64) = BitVec.ofNat 64 (8 * v) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
        rw [Nat.mod_mul_mod, Nat.mul_comm]
      have hldEvIdx : loadVal m0 i64 (extPtr + BitVec.ofNat 64 v * 8) =
          some (BitVec.ofNat 64 evIdx) := by
        have hv := loadVal_of_memSub hSubF (loadVal_array64 (i := v) (by simp; omega)
          (by framecalc using hFCells : (array64 extPtr (es.map (BitVec.ofNat 64)) ⋆ _) mF))
        rw [List.getElem_map] at hv; rwa [hv8]
      obtain ⟨Fe, hFe⟩ := caLog_extArrayAt_split hevLt
        (by framecalc using hUnp : (CaExtArrayAt st0 L.extsPtr cs0.exts ⋆ _) m0)
      obtain ⟨mE, _, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hFe
      have hSubE : memSub mE m0 := by rw [← huE]; exact memSub_union_left hdE
      have hev224 : BitVec.ofNat 64 evIdx * (224 : BitVec 64) = BitVec.ofNat 64 (224 * evIdx) := by
        apply BitVec.eq_of_toNat_eq
        simp only
          [BitVec.toNat_mul, BitVec.toNat_ofNat, show (224 : BitVec 64).toNat = 224 from rfl]
        rw [Nat.mod_mul_mod, Nat.mul_comm]
      have hldTag : loadVal m0 i64 (L.extsPtr + BitVec.ofNat 64 evIdx * 224) =
          some (caExtTag eEnt.kind) := by
        rw [hev224]; exact loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
      refine ⟨L.extsPtr, hldExtsP, extPtr, hldFExtP, BitVec.ofNat 64 evIdx, hldEvIdx,
        caExtTag eEnt.kind, hldTag, ?_⟩
      fbranch hTag3 hTagNe3; rotate_left; · exact hJsE m0 rfl
      have hldArgIdx : ∃ wA : BitVec 64,
          loadVal m0 i64 (L.extsPtr + BitVec.ofNat 64 evIdx * 224 + 16#64) = some wA ∧
          (wA ≠ 0xFFFFFFFFFFFFFFFF#64 → ∃ aidx : Nat, eEnt.argIdx = some aidx) := by
        rw [hev224]; dsimp only [eEnt]
        cases hAi : (cs0.exts[evIdx]'hevLt).argIdx with
        | none =>
          rw [hAi] at hECells
          exact ⟨0xFFFFFFFFFFFFFFFF#64,
            loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells)),
            fun h => absurd rfl h⟩
        | some a =>
          rw [hAi] at hECells
          exact ⟨BitVec.ofNat 64 a,
            loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells)),
            fun _ => ⟨a, rfl⟩⟩
      obtain ⟨wA, hldW, _⟩ := hldArgIdx
      refine ⟨L.extsPtr, hldExtsP, extPtr, hldFExtP, BitVec.ofNat 64 evIdx, hldEvIdx, wA, hldW, ?_⟩
      fbranch hArgNe hArgNo; rotate_left; · exact hJsE m0 rfl
      have heWf := hcs0Wf.2.2.2.2.2.1 evIdx hevLt
      have hKindExp : ∃ (zY : CComplex) (aidx : Nat),
        eEnt.kind = .expOf zY ∧ eEnt.argIdx = some aidx := by
        have hkWf := heWf.2.2
        cases hk : eEnt.kind with
        | expOf zY => rw [hk] at hkWf; obtain ⟨aidx, _, hAi, _⟩ := hkWf; exact ⟨zY, aidx, rfl, hAi⟩
        | atanOf _ => rw [hk] at hkWf; exact False.elim hkWf
        | qqbar _ _ | constPi | constLog2 | logOf _ | sqrtOf _ | atanhOf _ =>
          rw [hk] at hTag3; simp only [caExtTag] at hTag3; exact absurd hTag3 (by decide)
      obtain ⟨zY, aidx, hExpK, hExpA⟩ := hKindExp
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
        (fun ok' mH => m0 = mH ∧ InvV (v, ok', v + 1))
        (fun _ ok' mH ⟨hmH, hInv'⟩ => by
          cases hmH; wp_unfold; exact hJsN (v, ok') m0 ⟨rfl, hInv'⟩)
        (fun JsH hJsH => by
          fbranch hDup hNoDup
          · exact hJsH 0#64 m0 ⟨rfl, by omega, Or.inr (by omega), fun h => absurd rfl h⟩
          · have hHitEqNv : hit = nv := by rw [hhitNat, hnvNat] at hNoDup; omega
            refine hJsH okMon m0 ⟨rfl, by omega, Or.inr (by omega), fun hok => ?_⟩
            obtain ⟨hPrev, _⟩ := hOkInv hok
            refine ⟨fun j hj hjl => ?_, fun _ => ⟨evIdx, aidx, eEnt, zY,
              List.getElem?_eq_getElem hvLtEs, List.getElem?_eq_getElem hevLt, hExpK, hExpA⟩⟩
            by_cases hjv : j = v
            · subst hjv; simp only [↓reduceIte]; exact hev1
            · have hPrevJ := hPrev j (by omega) hjl
              rw [hHitEqNv] at hPrevJ
              have hNe1 : j ≠ nv := by omega
              have hNe2 : j ≠ v := hjv
              simp only [hNe1, hNe2, ↓reduceIte] at hPrevJ ⊢; exact hPrevJ)
    · have hvEq : v = nv := by rw [hvNat, hnvNat] at hvGe; omega
      subst v
      refine wp_join0 (fun mF =>
        ∃ (stF : PoolState) (arF : ArenaState) (csF : CaCtxState) (PF : Mem 64 → Prop),
          CaStep st stF ar arF cs csF ∧
          (CaCtxFullAt L ctx stF arF csF ⋆ PF ⋆
            CaUnaryPre L stF csF resPtr xPtr (.mpolyQ fi Nx Dx) R) mF)
        (fun _ mF ⟨stF, arF, csF, PF, hStepF, hmF⟩ => by
          wp_unfold; exact hJfb stF arF csF PF mF hStepF hmF)
        (fun Js2 hJs2 => ?_)
      have hFb2 : Js2 () m0 := hJs2 m0 ⟨st0, ar0, cs0, _, hStep0, by framecalc using hm0⟩
      wp_unfold
      fbranch hokNz hok0; rotate_left; · exact hFb2
      fbranch hHitLt hHitGe; rotate_left; · exact hFb2
      have hHitLt' : hit < nv := by rw [hhitNat, hnvNat] at hHitLt; exact hHitLt
      obtain ⟨hExpAll, hHitInfo⟩ := hOkInv hokNz
      obtain ⟨eIdx, aidx, eEnt, zY, hGetEs, hGetEx, hExpK, hExpA⟩ := hHitInfo hHitLt'
      have heIdxLt : eIdx < cs0.exts.length := by
        cases hlt : decide (eIdx < cs0.exts.length)
        · exfalso; have hge : cs0.exts.length ≤ eIdx := by simp at hlt; omega
          rw [List.getElem?_eq_none hge] at hGetEx; cases hGetEx
        · simpa using hlt
      have heEntEq : cs0.exts[eIdx]'heIdxLt = eEnt := by
        rw [List.getElem?_eq_getElem heIdxLt] at hGetEx; exact Option.some.inj hGetEx
      have heWf := hcs0Wf.2.2.2.2.2.1 eIdx heIdxLt
      rw [heEntEq] at heWf
      have hArgWf := heWf.2.2; rw [hExpK] at hArgWf
      obtain ⟨aidx', yElem, hAi', hArgY, hwfY, hscY, hDenY⟩ := hArgWf
      have haEq : aidx' = aidx := Option.some.inj (hAi'.symm.trans hExpA)
      subst aidx'
      have haLt : aidx < cs0.args.length := by
        cases hlt : decide (aidx < cs0.args.length)
        · exfalso; have hge : cs0.args.length ≤ aidx := by simp at hlt; omega
          rw [List.getElem?_eq_none hge] at hArgY; cases hArgY
        · simpa using hlt
      have hzxEq := caLog_exp_den_eq hGetF hscX0 hDenX0 hnvN hnvD hNxEq hnCoeff1 hDxOne
        hHitLt' hnExpLen hExpAll hGetEs hGetEx hExpK
      have hldArgsP : loadVal m0 i64 (ctx + 72#64) = some L.argsPtr :=
        loadVal_cell64 (by framecalc using hUnp)
      have hldExtsP : loadVal m0 i64 (ctx + 24#64) = some L.extsPtr :=
        loadVal_cell64 (by framecalc using hUnp)
      have hldFExtP : loadVal m0 i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) =
          some extPtr :=
        loadVal_of_memSub hSubF (loadVal_cell64 (by framecalc using hFCells))
      have hh8 : BitVec.ofNat 64 hit * (8 : BitVec 64) = BitVec.ofNat 64 (8 * hit) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl]
        rw [Nat.mod_mul_mod, Nat.mul_comm]
      have hldEH : loadVal m0 i64 (extPtr + BitVec.ofNat 64 hit * 8) =
        some (BitVec.ofNat 64 eIdx) := by
        have hv := loadVal_of_memSub hSubF (loadVal_array64 (i := hit) (by simp; omega)
          (by framecalc using hFCells : (array64 extPtr (es.map (BitVec.ofNat 64)) ⋆ _) mF))
        rw [List.getElem_map] at hv
        have heq : es[hit]'hHitLt' = eIdx := by
          rw [List.getElem?_eq_getElem hHitLt'] at hGetEs; exact Option.some.inj hGetEs
        rw [heq] at hv; rwa [hh8]
      obtain ⟨Fe, hFe⟩ := caLog_extArrayAt_split heIdxLt
        (by framecalc using hUnp : (CaExtArrayAt st0 L.extsPtr cs0.exts ⋆ _) m0)
      rw [heEntEq] at hFe
      obtain ⟨mE, _, huE, hdE, ⟨_, _, hECells⟩, _⟩ := sep_iff.mp hFe
      have hSubE : memSub mE m0 := by rw [← huE]; exact memSub_union_left hdE
      have he224 : BitVec.ofNat 64 eIdx * (224 : BitVec 64) = BitVec.ofNat 64 (224 * eIdx) := by
        apply BitVec.eq_of_toNat_eq
        simp only
          [BitVec.toNat_mul, BitVec.toNat_ofNat, show (224 : BitVec 64).toNat = 224 from rfl]
        rw [Nat.mod_mul_mod, Nat.mul_comm]
      have hldAH : loadVal m0 i64 (L.extsPtr + BitVec.ofNat 64 eIdx * 224 + 16#64) =
          some (BitVec.ofNat 64 aidx) := by
        rw [he224, hExpA] at *
        exact loadVal_of_memSub hSubE (loadVal_cell64 (by framecalc using hECells))
      refine ⟨L.argsPtr, hldArgsP, L.extsPtr, hldExtsP, extPtr, hldFExtP,
        BitVec.ofNat 64 eIdx, hldEH, BitVec.ofNat 64 aidx, hldAH, ?_⟩
      subst hzxEq
      exact caLog_exp_cert_wp (x := .mpolyQ fi Nx Dx) Γ hT hAlloc hEvalAcb hAcbLog hArbSub
        hArbPi hArbMulSi hArbDiv hArbUniq hCopy hPi hMul hMulSi hSetZ hAdd hStep0
        ⟨es, ideal, isVieta, sc, vp, hGetF, hnvN, hnvD, hCanQ, hU32N, hU32D⟩
        hwfIc hscIc hDenIc haLt hArgY hwfY hscY hDenY.1 hDenX0 hm0 hFail hSucc
        (fun st' ar' cs' P' m' hSt' hm' => hJs2 m' ⟨st', ar', cs', P', hSt', hm'⟩)

end

end LeanQbe.T.Examples.Flint.Proofs
