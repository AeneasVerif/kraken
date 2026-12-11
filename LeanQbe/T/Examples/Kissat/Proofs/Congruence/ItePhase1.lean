/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Congruence.kissat_congruence_extract_ites
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Phase 1 AST and WP Helpers for `kissat_congruence_extract_ites`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true
set_option framecalc.rankHyps true

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Congruence.IteHelpers2

public abbrev qC32 {rs : List Ty} (o : CmpOp) (a b : Arg Val i32)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp o i32 .bool rfl, args := (a, b, ()) }
    fun r => k (.var r.1)

public abbrev qC64 {rs : List Ty} (o : CmpOp) (a b : Arg Val i64)
    (k : Arg Val .bool → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp o i64 .bool rfl, args := (a, b, ()) }
    fun r => k (.var r.1)

public abbrev qBin32 {rs : List Ty} (c : OpCode [i32, i32] [i32]) (a b : Arg Val i32)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32, i32], code := c, args := (a, b, ()) } fun r => k (.var r.1)

public abbrev qBin64 {rs : List Ty} (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64, i64], code := c, args := (a, b, ()) } fun r => k (.var r.1)

public abbrev qZ32 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } fun r => k (.var r.1)

public abbrev qTr64 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } fun r => k (.var r.1)

public abbrev qTr8 {rs : List Ty} (a : Arg Val i32)
    (k : Arg Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (a, ()) } fun r => k (.var r.1)

public abbrev qSext8 {rs : List Ty} (a : Arg Val i8)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := [i8], code := OpCode.sext 8 32, args := (a, ()) } fun r => k (.var r.1)

public abbrev qLd32 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i32 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load i32 a fun r => k (.var r)

public abbrev qLd64 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i64 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load i64 a fun r => k (.var r)

public abbrev qLd8 {rs : List Ty} (a : Arg Val i64)
    (k : Arg Val i8 → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load i8 a fun r => k (.var r)

public abbrev phase1ScanAst (Jdone : Cont [i32, i32, i32, i32, .bool, i32])
    (cr64 arPtr valPtr : BitVec 64) (sz : BitVec 32) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32, i32, i32]])
    (fun Js => Blocks.cons (fun p =>
      qC32 .ult (.var p.2.2.2.2.1) (.var sz) fun p36 =>
      Expr.jnz p36
        (qBin64 (OpCode.add i64) (.var cr64) (.imm 3) fun p37 =>
        qZ32 (.var p.2.2.2.2.1) fun p38 =>
        qBin64 (OpCode.add i64) p37 p38 fun p39 =>
        qBin64 (OpCode.mul i64) p39 (.imm 4) fun p40 =>
        qBin64 (OpCode.add i64) (.var arPtr) p40 fun p41 =>
        qLd32 p41 fun ld =>
        qZ32 ld fun p42 =>
        qBin64 (OpCode.add i64) (.var valPtr) p42 fun p43 =>
        qLd8 p43 fun ld14 =>
        qTr8 (.imm 0) fun p44 =>
        qSext8 ld14 fun p45 =>
        qSext8 p44 fun p46 =>
        qC32 .sgt p45 p46 fun p47 =>
        Expr.jnz p47
          (Expr.jump Jdone (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1,
            .imm true, .var p.2.2.2.2.1, ()))
          (Expr.group (sig := [[i32, i32, i32, i32]])
            (fun _ => Blocks.cons (fun p48 =>
              qBin32 (OpCode.add i32) (.var p.2.2.2.2.1) (.imm 1) fun pk1 =>
              Expr.jump Js.1 (.var p48.1, .var p48.2.1, .var p48.2.2.1,
                .var p48.2.2.2.1, pk1, ())) Blocks.nil)
            fun Js2 =>
            qTr8 (.imm 0) fun p48 =>
            qSext8 ld14 fun p49 =>
            qSext8 p48 fun p50 =>
            qC32 .eq p49 p50 fun p51 =>
            Expr.jnz p51
              (Expr.group (sig := [[i32, i32, i32]])
                (fun _ => Blocks.cons (fun p52 =>
                  qBin32 (OpCode.add i32) (.var p.2.2.2.1) (.imm 1) fun p53 =>
                  qC32 .ugt p53 (.imm 3) fun p54 =>
                  Expr.jnz p54
                    (Expr.jump Jdone (.var p52.1, .var p52.2.1, .var p52.2.2.1,
                      p53, .imm false, .var p.2.2.2.2.1, ()))
                    (Expr.jump Js2.1 (.var p52.1, .var p52.2.1, .var p52.2.2.1,
                      p53, ()))) Blocks.nil)
                fun Js3 =>
                qC32 .eq (.var p.2.2.2.1) (.imm 0) fun p52 =>
                Expr.jnz p52
                  (Expr.jump Js3.1 (ld, .var p.2.1, .var p.2.2.1, ()))
                  (Expr.group (sig := [[i32, i32]])
                    (fun _ => Blocks.cons (fun p53 =>
                      Expr.jump Js3.1 (.var p.1, .var p53.1, .var p53.2.1, ())) Blocks.nil)
                    fun Js4 =>
                    qC32 .eq (.var p.2.2.2.1) (.imm 1) fun p53 =>
                    Expr.jnz p53
                      (Expr.jump Js4.1 (ld, .var p.2.2.1, ()))
                      (Expr.group (sig := [[i32]])
                        (fun _ => Blocks.cons (fun p54 =>
                          Expr.jump Js4.1 (.var p.2.1, .var p54.1, ())) Blocks.nil)
                        fun Js5 =>
                        qC32 .eq (.var p.2.2.2.1) (.imm 2) fun p54 =>
                        Expr.jnz p54
                          (Expr.jump Js5.1 (ld, ()))
                          (Expr.jump Js5.1 (.var p.2.2.1, ())))))
              (Expr.jump Js2.1 (.var p.1, .var p.2.1, .var p.2.2.1,
                .var p.2.2.2.1, ()))))
        (Expr.jump Jdone (.var p.1, .var p.2.1, .var p.2.2.1, .var p.2.2.2.1,
          .imm false, .var p.2.2.2.2.1, ()))) Blocks.nil)
    fun Js => Expr.jump Js.1 (.imm 0, .imm 0, .imm 0, .imm 0, .imm 0, ())

private theorem phase1Scan_wp {Γ : Env} {Q : Tup Val [i32] → Mem 64 → Prop}
    {X : String → ∀ as, Tup Val as → Mem 64 → Prop}
    {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {cr64 arPtr valPtr : BitVec 64} {sz : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Jdone : Cont [i32, i32, i32, i32, .bool, i32]}
    (_hcv_lt : 2 * cv < 2 ^ 30)
    (hsz_eq : arenaClauseSize ar cr64.toNat = sz.toNat)
    (har_len : alen ≤ ar.length) (hal_lt : ar.length < 2 ^ 29)
    (hval_len : 2 * cv ≤ vals.length)
    (har : ArenaClausesInv F_cur cv alen ar)
    (hmem : cr64.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr64.toNat = false)
    (hm : (array (t := i32) arPtr ar ⋆ array (t := i8) valPtr vals ⋆ R) m)
    (hJ : ∀ (u0 u1 u2 cnt : BitVec 32) (skip : Bool) (k : BitVec 32),
      ((skip = false ∧ 1 ≤ cnt.toNat → u0.toNat < 2 * cv) ∧
       (skip = false ∧ 2 ≤ cnt.toNat → u1.toNat < 2 * cv) ∧
       (skip = false ∧ 3 ≤ cnt.toNat → u2.toNat < 2 * cv)) →
      Jdone (u0, u1, u2, cnt, skip, k, ()) m) :
    wp Γ Q X (phase1ScanAst Jdone cr64 arPtr valPtr sz) m := by
  rcases har.refs_wf cr64.toNat hmem with ⟨_, hge3, hnext, hle, _⟩
  have hbd_ar : cr64.toNat + 3 + arenaClauseSize ar cr64.toNat ≤ ar.length := by omega
  have hlits : ∀ k, k < arenaClauseSize ar cr64.toNat →
      (ar[cr64.toNat + 3 + k]?.getD 0#32).toNat < 2 * cv := fun k hk =>
    har.lits_lt cr64.toNat hmem hng _ ((arenaClauseLits_mem_iff hbd_ar).2 ⟨k, hk, rfl⟩)
  refine wp_while_state (ts := [i32, i32, i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (fun (u0, u1, u2, cnt, k) => (u0, u1, u2, cnt, k, ()))
    (fun (_, _, _, _, k) => sz.toNat - k.toNat)
    (fun (u0, u1, u2, cnt, k) mk =>
      mk = m ∧ k.toNat ≤ sz.toNat ∧ cnt.toNat ≤ 3 ∧
      (1 ≤ cnt.toNat → u0.toNat < 2 * cv) ∧
      (2 ≤ cnt.toNat → u1.toNat < 2 * cv) ∧
      (3 ≤ cnt.toNat → u2.toNat < 2 * cv)) ?_ ?_
  · intro Js hJs
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hJs (0#32, 0#32, 0#32, 0#32, 0#32) m
          ⟨rfl, Nat.zero_le _, by decide,
            fun h => by simp at h,
            fun h => by simp at h,
            fun h => by simp at h⟩
  · rintro Js ⟨u0, u1, u2, cnt, k⟩ mk ⟨rfl, hk_le, hcnt_le, hu0, hu1, hu2⟩ ih
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk_lt : k.toNat < sz.toNat := by assumption
          have hlit_lt : (ar[cr64.toNat + 3 + k.toNat]?.getD 0#32).toNat < 2 * cv :=
            hlits k.toNat (by omega)
          let lit32 := ar[cr64.toNat + k.toNat + 3]'(by omega)
          have hlit_w : lit32.toNat < 2 * cv := by
            have hidx : cr64.toNat + k.toNat + 3 = cr64.toNat + 3 + k.toNat := by omega
            have hget :=
              List.getElem?_eq_getElem (l := ar) (i := cr64.toNat + 3 + k.toNat) (by omega)
            simpa [lit32, hidx, hget, Option.getD_some] using hlit_lt
          have hlit_val : (BitVec.setWidth 64 lit32).toNat < vals.length := by
            rw [Common.bv32_setWidth64_toNat]
            omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact ⟨fun h => False.elim (by cases h.1),
                  fun h => False.elim (by cases h.1),
                  fun h => False.elim (by cases h.1)⟩
            · ftactic =>
                refine wp_join_state_pure (ts := [i32, i32, i32, i32])
                  (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
                  (fun (a, b, c, d) => (a, b, c, d, ()))
                  (fun (a, b, c, d) =>
                    d.toNat ≤ 3 ∧
                    (1 ≤ d.toNat → a.toNat < 2 * cv) ∧
                    (2 ≤ d.toNat → b.toNat < 2 * cv) ∧
                    (3 ≤ d.toNat → c.toNat < 2 * cv)) ?_ ?_
                · rintro _ ⟨a, b, c, d⟩ ⟨hd, ha, hb, hc⟩
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      have hk1 : (k + 1#32).toNat = k.toNat + 1 := by
                        have : k.toNat + 1 < 2 ^ 32 := by
                          have : sz.toNat < 2 ^ 31 := by omega
                          omega
                        bv_omega
                      exact ih (a, b, c, d, k + 1#32) mk (by dsimp only; rw [hk1]; omega)
                        ⟨rfl, by rw [hk1]; omega, hd, ha, hb, hc⟩
                · intro Jnext hJnext
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcnt1_bd : cnt.toNat + 1 < 2 ^ 32 := by omega
                        have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 := by bv_omega
                        refine wp_join_state_pure (ts := [i32, i32, i32])
                          (α := BitVec 32 × BitVec 32 × BitVec 32)
                          (fun (a, b, c) => (a, b, c, ()))
                          (fun (a, b, c) =>
                            (1 ≤ cnt.toNat + 1 → a.toNat < 2 * cv) ∧
                            (2 ≤ cnt.toNat + 1 → b.toNat < 2 * cv) ∧
                            (3 ≤ cnt.toNat + 1 → c.toNat < 2 * cv)) ?_ ?_
                        · rintro _ ⟨a, b, c⟩ ⟨ha, hb, hcb⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact ⟨fun h => ha (by bv_omega),
                                  fun h => hb (by bv_omega),
                                  fun h => hcb (by bv_omega)⟩
                            · ftactic =>
                                have hle3 : cnt.toNat + 1 ≤ 3 := by bv_omega
                                exact hJnext (a, b, c, cnt + 1#32)
                                  ⟨by bv_omega,
                                   fun h => ha (by bv_omega),
                                   fun h => hb (by bv_omega),
                                   fun h => hcb (by bv_omega)⟩
                        · intro J0 hJ0
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                exact hJ0 (lit32, u1, u2)
                                  ⟨fun _ => hlit_w,
                                   fun h => False.elim (by bv_omega),
                                   fun h => False.elim (by bv_omega)⟩
                            · ftactic =>
                                have hne0 : cnt ≠ 0#32 := by assumption
                                refine wp_join_state_pure (ts := [i32, i32])
                                  (α := BitVec 32 × BitVec 32)
                                  (fun (b, c) => (b, c, ()))
                                  (fun (b, c) =>
                                    (2 ≤ cnt.toNat + 1 → b.toNat < 2 * cv) ∧
                                    (3 ≤ cnt.toNat + 1 → c.toNat < 2 * cv))
                                  (fun _ ⟨b, c⟩ ⟨hb, hcb⟩ => by
                                    rw [Blocks.get_here]; dsimp only
                                    exact hJ0 (u0, b, c) ⟨fun _ => hu0 (by bv_omega), hb, hcb⟩) ?_
                                intro J1 hJ1
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hJ1 (lit32, u2)
                                        ⟨fun _ => hlit_w, fun h => False.elim (by bv_omega)⟩
                                  · ftactic =>
                                      have hne1 : cnt ≠ 1#32 := by assumption
                                      refine wp_join_state_pure (ts := [i32])
                                        (α := BitVec 32)
                                        (fun c => (c, ()))
                                        (fun c => 3 ≤ cnt.toNat + 1 → c.toNat < 2 * cv)
                                        (fun _ c hcb => by
                                          rw [Blocks.get_here]; dsimp only
                                          exact hJ1 (u1, c) ⟨fun _ => hu1 (by bv_omega), hcb⟩) ?_
                                      intro J2 hJ2
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact fun _ => hlit_w
                                        · ftactic =>
                                            have hne2 : cnt ≠ 2#32 := by assumption
                                            exact fun h => hu2 (by bv_omega)
                    · ftactic => exact hJnext (u0, u1, u2, cnt) ⟨hcnt_le, hu0, hu1, hu2⟩
      · ftactic =>
          exact ⟨fun h => hu0 h.2, fun h => hu1 h.2, fun h => hu2 h.2⟩

/-- Canonical WP soundness proof for `kissat_congruence_extract_ites`. -/
public abbrev phase1IncTrAst (trPtr : Arg Val i64) (u : Arg Val i32)
    (k : Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  qZ32 u fun p => qBin64 (.mul i64) p (.imm 4) fun p =>
  qBin64 (.add i64) trPtr p fun ptr =>
  qZ32 u fun p4 => qBin64 (.mul i64) p4 (.imm 4) fun p5 =>
  qBin64 (.add i64) trPtr p5 fun ptr2 =>
  Expr.load i32 ptr2 fun ld =>
  qBin32 (.add i32) (.var ld) (.imm 1) fun p7 =>
  Expr.store p7 ptr k

public abbrev phase1WriteCandAst (Jnc : Cont [i64])
    (scrPtr cr64 gCap64 remCap nc : BitVec 64) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]])
    (fun _Js => Blocks.cons (fun p => Expr.jump Jnc (.var p.1, ())) Blocks.nil)
    fun Js =>
    qC64 .ult (.var nc) (.var remCap) fun c_cap =>
    Expr.jnz c_cap
      (qBin64 (.add i64) (.var gCap64) (.var nc) fun idx64 =>
       qBin64 (.mul i64) idx64 (.imm 4) fun off =>
       qBin64 (.add i64) (.var scrPtr) off fun ptr =>
       qTr64 (.var cr64) fun cr32 =>
       Expr.store cr32 ptr
         (qBin64 (.add i64) (.var nc) (.imm 1) fun nc1 =>
          Expr.jump Js.1 (nc1, ())))
      (Expr.jump Js.1 (.var nc, ()))

private theorem phase1WriteCand_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Jnc : Cont [i64]}
    {maxA cv alen : Nat} {F_cur : List (List Nat)}
    {ar sc0 scr1 : List (BitVec 32)} {g_len g_cap : BitVec 32}
    {scrPtr cr sc_cap nc : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hcr_lt32 : cr.toNat < 2 ^ 32) (hcr_mem : cr.toNat ∈ arenaClauseRefs ar alen)
    (hng : arenaClauseGarb ar cr.toNat = false)
    (hscr_bd : sc_cap.toNat < 2 ^ 28) (hgcap_le : g_cap.toNat ≤ sc_cap.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat) (hscr_len : scr1.length = sc_cap.toNat)
    (hnc_le : nc.toNat ≤ sc_cap.toNat - g_cap.toNat)
    (hcand : CandListOk ar alen scr1 g_cap.toNat nc.toNat)
    (hpref : ∀ idx < g_len.toNat, scr1[idx]? = sc0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr1 g_len.toNat 0)
    (hm : (array (t := i32) scrPtr scr1 ⋆ R) m)
    (hJnc : ∀ (nc' : BitVec 64) (scr2 : List (BitVec 32)) (m' : Mem 64),
      scr2.length = sc_cap.toNat → nc'.toNat ≤ sc_cap.toNat - g_cap.toNat →
      CandListOk ar alen scr2 g_cap.toNat nc'.toNat →
      (∀ idx < g_len.toNat, scr2[idx]? = sc0[idx]?) →
      CongGateSeqOk maxA F_cur cv scr2 g_len.toNat 0 →
      (array (t := i32) scrPtr scr2 ⋆ R) m' → Jnc (nc', ()) m') :
    wp Γ Q X (phase1WriteCandAst Jnc scrPtr cr (BitVec.setWidth 64 g_cap)
      (sc_cap - BitVec.setWidth 64 g_cap) nc) m := by
  dsimp only [phase1WriteCandAst]
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32))
    (fun (nc', _) => (nc', ()))
    (fun (nc', scr2) m' =>
      scr2.length = sc_cap.toNat ∧ nc'.toNat ≤ sc_cap.toNat - g_cap.toNat ∧
      CandListOk ar alen scr2 g_cap.toNat nc'.toNat ∧
      (∀ idx < g_len.toNat, scr2[idx]? = sc0[idx]?) ∧
      CongGateSeqOk maxA F_cur cv scr2 g_len.toNat 0 ∧ (array (t := i32) scrPtr scr2 ⋆ R) m')
    (fun _ ⟨nc', scr2⟩ m' ⟨h1, h2, h3, h4, h5, h6⟩ => by
      rw [Blocks.get_here]; exact hJnc nc' scr2 m' h1 h2 h3 h4 h5 h6)
    ?_
  intro Js hJs
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hnc_lt : nc.toNat < sc_cap.toNat - g_cap.toNat := by bv_omega
        have hnc1 : (nc + 1#64).toNat = nc.toNat + 1 := by bv_omega
        have hcr32_nat : (BitVec.setWidth 32 cr).toNat = cr.toNat := by bv_omega
        have hcand' := candListOk_push hcand (cr := BitVec.setWidth 32 cr) (by omega)
          (by rwa [hcr32_nat]) (by rwa [hcr32_nat])
        have hpref' : ∀ idx < g_len.toNat,
            (scr1.set (nc.toNat + g_cap.toNat) (BitVec.setWidth 32 cr))[idx]? = sc0[idx]? := by
          intro idx hidx; rw [List.getElem?_set_ne (by omega)]; exact hpref idx hidx
        have hseq' := congGateSeqOk_set_ge hseq
          (idx := nc.toNat + g_cap.toNat) (val := BitVec.setWidth 32 cr) (by omega)
        rw [Nat.add_comm g_cap.toNat nc.toNat, ← hnc1] at hcand'
        refine hJs (nc + 1#64, _) _ ⟨?_, by rw [hnc1]; omega, hcand', hpref', hseq', by framecalc⟩
        simp [List.length_set, hscr_len]
    · ftactic => exact hJs (nc, scr1) m ⟨hscr_len, hnc_le, hcand, hpref, hseq, hm⟩

public abbrev phase1DoneAst (Jstep : Cont [i64])
    (trPtr scrPtr cr64 gCap64 remCap nc : BitVec 64)
    (u0 u1 u2 uc : BitVec 32) (sk : Bool) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i64]])
    (fun _Js => Blocks.cons (fun p => Expr.jump Jstep (.var p.1, ())) Blocks.nil)
    fun Js =>
    Expr.jnz (.var sk) (Expr.jump Js.1 (.var nc, ()))
      (qC32 .eq (.var uc) (.imm 3) fun c_uc =>
       Expr.jnz c_uc
         (qBin32 (.lshr i32) (.var u0) (.imm 1) fun v0a =>
          qBin32 (.lshr i32) (.var u1) (.imm 1) fun v1a =>
          qC32 .ne v0a v1a fun c01 =>
          Expr.jnz c01
            (qBin32 (.lshr i32) (.var u0) (.imm 1) fun v0b =>
             qBin32 (.lshr i32) (.var u2) (.imm 1) fun v2b =>
             qC32 .ne v0b v2b fun c02 =>
             Expr.jnz c02
               (qBin32 (.lshr i32) (.var u1) (.imm 1) fun v1c =>
                qBin32 (.lshr i32) (.var u2) (.imm 1) fun v2c =>
                qC32 .ne v1c v2c fun c12 =>
                Expr.jnz c12
                  (phase1IncTrAst (.var trPtr) (.var u0)
                    (phase1IncTrAst (.var trPtr) (.var u1)
                      (phase1IncTrAst (.var trPtr) (.var u2)
                        (phase1WriteCandAst Js.1 scrPtr cr64 gCap64 remCap nc))))
                  (Expr.jump Js.1 (.var nc, ())))
               (Expr.jump Js.1 (.var nc, ())))
            (Expr.jump Js.1 (.var nc, ())))
         (Expr.jump Js.1 (.var nc, ())))

private theorem phase1Done_wp {Γ : Env} {Q : Post [i32]} {X : XPost} {Jstep : Cont [i64]}
    {maxA cv mv alen : Nat} {F_cur : List (List Nat)}
    {ar sc0 tr1 scr1 : List (BitVec 32)} {g_len g_cap : BitVec 32}
    {trPtr scrPtr cr sc_cap nc : BitVec 64} {u0 u1 u2 uc : BitVec 32} {sk : Bool}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcr_lt32 : cr.toNat < 2 ^ 32) (hcv_mv : cv ≤ mv) (_h2mv30 : 2 * mv < 2 ^ 30)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs ar alen) (hng : arenaClauseGarb ar cr.toNat = false)
    (hscr_bd : sc_cap.toNat < 2 ^ 28) (hgcap_le : g_cap.toNat ≤ sc_cap.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat)
    (htr_len : tr1.length = 2 * mv) (hscr_len : scr1.length = sc_cap.toNat)
    (hnc_le : nc.toNat ≤ sc_cap.toNat - g_cap.toNat)
    (hcand : CandListOk ar alen scr1 g_cap.toNat nc.toNat)
    (hpref : ∀ idx < g_len.toNat, scr1[idx]? = sc0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur cv scr1 g_len.toNat 0)
    (hu0 : sk = false ∧ 1 ≤ uc.toNat → u0.toNat < 2 * cv)
    (hu1 : sk = false ∧ 2 ≤ uc.toNat → u1.toNat < 2 * cv)
    (hu2 : sk = false ∧ 3 ≤ uc.toNat → u2.toNat < 2 * cv)
    (hm : (array (t := i32) scrPtr scr1 ⋆ array (t := i32) trPtr tr1 ⋆ R) m)
    (hJstep : ∀ (nc' : BitVec 64) (tr2 scr2 : List (BitVec 32)) (m' : Mem 64),
      tr2.length = 2 * mv → scr2.length = sc_cap.toNat →
      nc'.toNat ≤ sc_cap.toNat - g_cap.toNat →
      CandListOk ar alen scr2 g_cap.toNat nc'.toNat →
      (∀ idx < g_len.toNat, scr2[idx]? = sc0[idx]?) →
      CongGateSeqOk maxA F_cur cv scr2 g_len.toNat 0 →
      (array (t := i32) scrPtr scr2 ⋆ array (t := i32) trPtr tr2 ⋆ R) m' →
      Jstep (nc', ()) m') :
    wp Γ Q X (phase1DoneAst Jstep trPtr scrPtr cr (BitVec.setWidth 64 g_cap)
      (sc_cap - BitVec.setWidth 64 g_cap) nc u0 u1 u2 uc sk) m := by
  dsimp only [phase1DoneAst]
  refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun (nc', _, _) => (nc', ()))
    (fun (nc', tr2, scr2) m' =>
      tr2.length = 2 * mv ∧ scr2.length = sc_cap.toNat ∧
      nc'.toNat ≤ sc_cap.toNat - g_cap.toNat ∧
      CandListOk ar alen scr2 g_cap.toNat nc'.toNat ∧
      (∀ idx < g_len.toNat, scr2[idx]? = sc0[idx]?) ∧
      CongGateSeqOk maxA F_cur cv scr2 g_len.toNat 0 ∧
      (array (t := i32) scrPtr scr2 ⋆ array (t := i32) trPtr tr2 ⋆ R) m')
    (fun _ ⟨nc', tr2, scr2⟩ m' ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
      rw [Blocks.get_here]; exact hJstep nc' tr2 scr2 m' h1 h2 h3 h4 h5 h6 h7)
    ?_
  intro Js hJs
  sym =>
    fsteps_nogrp
    · ftactic => exact hJs (nc, tr1, scr1) m ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩
    · ftactic =>
        refine phase1WriteCand_wp hcr_lt32 hcr_mem hng hscr_bd hgcap_le hglen_le
          hscr_len hnc_le hcand hpref hseq (by framecalc) ?_
        intro nc' scr2 m' h1 h2 h3 h4 h5 hm'
        refine hJs (nc', _, scr2) m' ⟨?_, h1, h2, h3, h4, h5, by framecalc⟩
        omega
    · ftactic => exact hJs (nc, tr1, scr1) m ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩
    · ftactic => exact hJs (nc, tr1, scr1) m ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩
    · ftactic => exact hJs (nc, tr1, scr1) m ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩
    · ftactic => exact hJs (nc, tr1, scr1) m ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩

public abbrev phase1PostAst (Jp : Cont [i64, i64, i64])
    (arPtr valPtr trPtr scrPtr cr64 gCap64 remCap nc tk : BitVec 64)
    (hdrWord sz crNext : BitVec 32) : Expr Val Cont [i32] :=
  qZ32 (.var crNext) fun crNext64 =>
  qBin64 (.add i64) (.var tk) (.imm 1) fun tk1 =>
  Expr.group (sig := [[i64]])
    (fun _Js =>
      Blocks.cons (fun p => Expr.jump Jp (.var p.1, tk1, crNext64, ())) Blocks.nil)
    fun Js =>
    qBin32 (.or i32) (.imm 524288) (.imm 4194304) fun mask =>
    qBin32 (.and i32) (.var hdrWord) mask fun masked =>
    qC32 .eq masked (.imm 0) fun c_ng =>
    Expr.jnz c_ng
      (qC32 .uge (.var sz) (.imm 3) fun c_sz =>
       Expr.jnz c_sz
         (Expr.group (sig := [[i32, i32, i32, i32, .bool, i32]])
           (fun _Js_1 =>
             Blocks.cons
               (fun p =>
                 phase1DoneAst Js.1 trPtr scrPtr cr64 gCap64 remCap nc
                   p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1)
               Blocks.nil)
           fun Js => phase1ScanAst Js.1 cr64 arPtr valPtr sz)
         (Expr.jump Js.1 (.var nc, ())))
      (Expr.jump Js.1 (.var nc, ()))

private theorem phase1Post_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Jp : Cont [i64, i64, i64]}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {g_len g_cap : BitVec 32} {cr nc tk : BitVec 64} {hdrWord sz crNext : BitVec 32}
    {tr1 scr1 : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hdb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractItesArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hcr_mem : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hhdr_eq : hdrWord = vs.arena[cr.toNat]?.getD 0#32)
    (hsz_eq : sz.toNat = arenaClauseSize vs.arena cr.toNat)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat)
    (htr_len : tr1.length = 2 * h.max_vars.toNat)
    (hscr_len : scr1.length = h.scratch_cap.toNat)
    (hnc_le : nc.toNat ≤ h.scratch_cap.toNat - g_cap.toNat)
    (hcand : CandListOk vs.arena h.arena_len.toNat scr1 g_cap.toNat nc.toNat)
    (hpref : ∀ idx < g_len.toNat, scr1[idx]? = vs.scratch_buf[idx]?)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr1 g_len.toNat 0)
    (hm : (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
      array (t := i32) h.scratch_buf scr1 ⋆ array (t := i32) h.tarjan_reach tr1 ⋆ R) m)
    (hJp : ∀ (nc' : BitVec 64) (tr2 scr2 : List (BitVec 32)) (m' : Mem 64),
      tr2.length = 2 * h.max_vars.toNat →
      scr2.length = h.scratch_cap.toNat →
      nc'.toNat ≤ h.scratch_cap.toNat - g_cap.toNat →
      CandListOk vs.arena h.arena_len.toNat scr2 g_cap.toNat nc'.toNat →
      (∀ idx < g_len.toNat, scr2[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g_len.toNat 0 →
      (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.scratch_buf scr2 ⋆ array (t := i32) h.tarjan_reach tr2 ⋆ R) m' →
      Jp (nc', tk + 1#64, BitVec.setWidth 64 crNext, ()) m') :
    wp Γ Q X (phase1PostAst Jp h.arena h.values h.tarjan_reach h.scratch_buf cr
      (BitVec.setWidth 64 g_cap) (h.scratch_cap - BitVec.setWidth 64 g_cap) nc tk
      hdrWord sz crNext) m := by
  have ⟨_, _, h2cv30, h2mv30, _, hac29, _, hsc28⟩ := ite_dimacs_bounds hdb hcb
  have ⟨_, _, _, hcv_le, hal_le, _, _, _⟩ := hdb
  have ⟨_, hva_len, har_len, _, _, _, _, _, _, _⟩ := ite_arrLensOk_gets hlen
  dsimp only [phase1PostAst]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state (ts := [i64]) (α := BitVec 64 × List (BitVec 32) × List (BitVec 32))
        (fun (nc', _, _) => (nc', ()))
        (fun (nc', tr2, scr2) m' =>
          tr2.length = 2 * h.max_vars.toNat ∧ scr2.length = h.scratch_cap.toNat ∧
          nc'.toNat ≤ h.scratch_cap.toNat - g_cap.toNat ∧
          CandListOk vs.arena h.arena_len.toNat scr2 g_cap.toNat nc'.toNat ∧
          (∀ idx < g_len.toNat, scr2[idx]? = vs.scratch_buf[idx]?) ∧
          CongGateSeqOk maxA F_cur h.cur_vars.toNat scr2 g_len.toNat 0 ∧
          (array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
            array (t := i32) h.scratch_buf scr2 ⋆ array (t := i32) h.tarjan_reach tr2 ⋆ R) m')
        (fun _ ⟨nc', tr2, scr2⟩ m' ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
          rw [Blocks.get_here]; dsimp only
          exact hJp nc' tr2 scr2 m' h1 h2 h3 h4 h5 h6 h7)
        ?_
      intro Jstep hJstep
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hmask0 : (hdrWord &&& (524288#32 ||| 4194304#32)) = 0#32 := by bv_omega
            rw [hhdr_eq] at hmask0
            have hng : arenaClauseGarb vs.arena cr.toNat = false :=
              ite_arena_not_garb_of_mask hmask0
            refine wp_join_state (ts := [i32, i32, i32, i32, .bool, i32])
              (α := BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × Bool × BitVec 32)
              (fun (u0, u1, u2, cnt, sk, k) => (u0, u1, u2, cnt, sk, k, ()))
              (fun (u0, u1, u2, cnt, sk, _) m' =>
                m' = m ∧
                (sk = false ∧ 1 ≤ cnt.toNat → u0.toNat < 2 * h.cur_vars.toNat) ∧
                (sk = false ∧ 2 ≤ cnt.toNat → u1.toNat < 2 * h.cur_vars.toNat) ∧
                (sk = false ∧ 3 ≤ cnt.toNat → u2.toNat < 2 * h.cur_vars.toNat))
              ?_ ?_
            · rintro _ ⟨u0, u1, u2, cnt, sk, k⟩ m' ⟨rfl, hu0, hu1, hu2⟩
              rw [Blocks.get_here]; dsimp only
              have hwf_cr := har.refs_wf cr.toNat hcr_mem
              refine phase1Done_wp (by omega) hcv_le h2mv30 hcr_mem hng hsc28 hgcap_le
                hglen_le htr_len hscr_len hnc_le hcand hpref hseq hu0 hu1 hu2 (by framecalc) ?_
              intro nc' tr2 scr2 m'' h1 h2 h3 h4 h5 h6 hm''
              exact hJstep (nc', tr2, scr2) m'' ⟨h1, h2, h3, h4, h5, h6, by framecalc⟩
            · intro Jdone hJdone
              exact phase1Scan_wp (vals := vs.values) h2cv30 hsz_eq.symm (by omega) (by omega)
                (by omega) har hcr_mem hng (by framecalc)
                (fun u0 u1 u2 cnt sk k ⟨h1, h2, h3⟩ =>
                  hJdone (u0, u1, u2, cnt, sk, k) m ⟨rfl, h1, h2, h3⟩)
        · ftactic =>
            exact hJstep (nc, tr1, scr1) m
              ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩
        · ftactic =>
            exact hJstep (nc, tr1, scr1) m
              ⟨htr_len, hscr_len, hnc_le, hcand, hpref, hseq, hm⟩

public abbrev phase1Ast
    (cont1 : Tup Val [i64, i64, i64] → Expr Val Cont [i32])
    (hp arPtr valPtr trPtr scrPtr tick_lim gCap64 remCap : BitVec 64) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64, i64]])
    (fun Jp =>
      Blocks.cons
        (fun p =>
          Expr.group (sig := [[]])
            (fun _Js => Blocks.cons (fun _ => cont1 p) Blocks.nil)
            fun Jp_exit =>
            qBin64 (.add i64) (.var hp) (.imm 48) fun p_len =>
            Expr.load i64 p_len fun ld_len =>
            qC64 .ult (.var p.2.2.1) (.var ld_len) fun c_cr =>
            Expr.jnz c_cr
              (qC64 .ult (.var p.2.1) (.var tick_lim) fun c_tk =>
               Expr.jnz c_tk
                 (qBin64 (.mul i64) (.var p.2.2.1) (.imm 4) fun off0 =>
                  qBin64 (.add i64) (.var arPtr) off0 fun ptr0 =>
                  Expr.load i32 ptr0 fun hdrWord =>
                  qBin64 (.add i64) (.var p.2.2.1) (.imm 2) fun cr2 =>
                  qBin64 (.mul i64) cr2 (.imm 4) fun off2 =>
                  qBin64 (.add i64) (.var arPtr) off2 fun ptr2 =>
                  Expr.load i32 ptr2 fun sz =>
                  qTr64 (.var p.2.2.1) fun cr32 =>
                  @Expr.call Val Cont [i32] "kissat_arena_next" [i64, i32] [i32]
                    (.var hp, cr32, ()) (fun p_next =>
                  phase1PostAst Jp.1 arPtr valPtr trPtr scrPtr
                    p.2.2.1 gCap64 remCap p.1 p.2.1 hdrWord sz p_next.1) .auto)
                 (Expr.jump Jp_exit.1 ()))
              (Expr.jump Jp_exit.1 ()))
        Blocks.nil)
    fun Jp => Expr.jump Jp.1 (.imm 0, .imm 0, .imm 0, ())

public theorem phase1_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {cont1 : Tup Val [i64, i64, i64] → Expr Val Cont [i32]}
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {g_len g_cap : BitVec 32} (hp tick_lim : BitVec 64)
    {tr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hdb : DenseHdrBounds h) (hcb : CongCapBounds h)
    (hlen : ArrLensOk h congExtractItesArrs vs)
    (har : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hgcap_le : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hglen_le : g_len.toNat ≤ g_cap.toNat)
    (htr0 : tr0.length = 2 * h.max_vars.toNat)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hm1 : (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      array (t := i32) h.tarjan_reach tr0 ⋆ R) m1)
    (hcont1 : ∀ (nc tk cr : BitVec 64) (tr1 scr1 : List (BitVec 32)) (m2 : Mem 64),
      tr1.length = 2 * h.max_vars.toNat →
      scr1.length = h.scratch_cap.toNat →
      nc.toNat ≤ h.scratch_cap.toNat - g_cap.toNat →
      CandListOk vs.arena h.arena_len.toNat scr1 g_cap.toNat nc.toNat →
      (∀ idx < g_len.toNat, scr1[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr1 g_len.toNat 0 →
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf scr1 ⋆
        array (t := i32) h.tarjan_reach tr1 ⋆ R) m2 →
      wp Γ Q X (cont1 (nc, tk, cr, ())) m2) :
    wp Γ Q X (phase1Ast cont1 hp h.arena h.values h.tarjan_reach
      h.scratch_buf tick_lim (BitVec.setWidth 64 g_cap)
      (h.scratch_cap - BitVec.setWidth 64 g_cap)) m1 := by
  have ⟨_, _, _, _, _, hac29, _, _⟩ := ite_dimacs_bounds hdb hcb
  have ⟨_, _, _, _, hal_le, _, _, _⟩ := hdb
  have ⟨_, _, har_len, hsc_len, _, _, _, _, _, _⟩ := ite_arrLensOk_gets hlen
  dsimp only [phase1Ast]
  refine wp_while_state (ts := [i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
    (fun (nc, tk, cr, _, _) => (nc, tk, cr, ()))
    (fun (_, _, cr, _, _) => h.arena_len.toNat - cr.toNat)
    (fun (nc, tk, cr, tr1, scr1) m2 =>
      (cr.toNat = h.arena_len.toNat ∨ cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
      tr1.length = 2 * h.max_vars.toNat ∧
      scr1.length = h.scratch_cap.toNat ∧
      nc.toNat ≤ h.scratch_cap.toNat - g_cap.toNat ∧
      CandListOk vs.arena h.arena_len.toNat scr1 g_cap.toNat nc.toNat ∧
      (∀ idx < g_len.toNat, scr1[idx]? = vs.scratch_buf[idx]?) ∧
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr1 g_len.toNat 0 ∧
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ array (t := i32) h.scratch_buf scr1 ⋆
        array (t := i32) h.tarjan_reach tr1 ⋆ R) m2)
    ?_ ?_
  · intro Jp hJp
    sym =>
      fsteps_nogrp
      ftactic =>
        refine hJp (0#64, 0#64, 0#64, tr0, vs.scratch_buf) m1
          ⟨?_, htr0, hsc_len, Nat.zero_le _, candListOk_zero _ _ _ _,
            fun _ _ => rfl, hseq0, hm1⟩
        by_cases hal0 : h.arena_len.toNat = 0
        · exact Or.inl hal0.symm
        · exact Or.inr (cg_arenaClauseRefs_zero_mem har (Nat.pos_of_ne_zero hal0))
  · rintro Jp ⟨nc, tk, cr, tr1, scr1⟩ m2
      ⟨hcr_wf, htr1, hscr1, hnc_le, hcand, hpref, hseq, hm2⟩ ihp
    rw [Blocks.get_here]; dsimp only
    refine wp_join_state (ts := ([] : List Ty)) (α := Unit) (fun _ => ()) (fun _ m3 => m3 = m2)
      ?_ ?_
    · rintro _ ⟨⟩ m3 rfl
      rw [Blocks.get_here]
      exact hcont1 nc tk cr tr1 scr1 m3 htr1 hscr1 hnc_le hcand hpref hseq hm2
    · intro Jp_exit hJp_exit
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hcr_lt : cr.toNat < h.arena_len.toNat := by assumption
            have htk_lt : tk.toNat < tick_lim.toNat := by assumption
            have hcr_mem : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat := by
              rcases hcr_wf with h_eq | h_m
              · exact False.elim (by omega)
              · exact h_m
            have hwf := har.refs_wf cr.toNat hcr_mem
            have hcr2 : cr.toNat + 2 < vs.arena.length := by omega
            have h_arOk : ArenaOk h vs.arena := cg_arenaOk_of_dense hdb har_len
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_call_of_spec _ _
                  (hNext (hp, cr.truncate 32, ()) m2 _ X
                    ⟨h, vs.arena, _, h_arOk, by framecalc, ?_⟩)
                dsimp only
                have hcr32 : (BitVec.setWidth 32 cr).toNat = cr.toNat := by bv_omega
                have hnext_mem :
                    arenaNextOff vs.arena h.arena_len.toNat cr.toNat = h.arena_len.toNat ∨
                    arenaNextOff vs.arena h.arena_len.toNat cr.toNat ∈
                      arenaClauseRefs vs.arena h.arena_len.toNat :=
                  arenaClauseRefs_next_mem har hcr_mem
                refine phase1Post_wp hdb hcb hlen har hcr_mem ?_ ?_ hgcap_le hglen_le htr1 hscr1
                  hnc_le hcand hpref hseq (by framecalc) ?_
                · rw [List.getElem?_eq_getElem (i := cr.toNat) (by omega), Option.getD_some]
                · rw [arenaClauseSize, List.getElem?_eq_getElem (i := cr.toNat + 2) (by omega),
                    Option.getD_some]
                · intro nc' tr2 scr2 m3 htr2 hscr2 hnc2 hcand2 hpref2 hseq2 hm3
                  have hnext_lt : arenaNextOff vs.arena h.arena_len.toNat cr.toNat < 2 ^ 32 := by
                    omega
                  have hnext64 : (BitVec.setWidth 64 (BitVec.ofNat 32
                      (arenaNextOff vs.arena h.arena_len.toNat
                        (BitVec.setWidth 32 cr).toNat))).toNat =
                      arenaNextOff vs.arena h.arena_len.toNat cr.toNat := by
                    rw [hcr32]; bv_omega
                  refine ihp (nc', tk + 1#64, _, tr2, scr2) m3 (by dsimp only; rw [hnext64]; omega)
                    ⟨?_, htr2, hscr2, hnc2, hcand2, hpref2, hseq2, by framecalc⟩
                  rw [hnext64]; exact hnext_mem
        · ftactic => exact hJp_exit () m2 rfl
        · ftactic => exact hJp_exit () m2 rfl
end LeanQbe.T.Examples.Kissat.Proofs.Congruence.ItePhase1
