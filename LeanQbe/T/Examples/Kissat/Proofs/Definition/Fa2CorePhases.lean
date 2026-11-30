/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2Helpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Modular FrameCalc Phases for `kissat_def_kitten_core`
(`Proofs.Definition.Fa2CorePhases`)

Splits the trail-traceback loop (`core_phase2_trace_wp`) and Phase-3 active-clause closure
(`core_phase3_clause_wp`) into separate declarations so each stays well within the default
heartbeat budget (`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. `FidCoreInv` Store-Step & Address Helpers -/

public theorem core_inv_meta_clear {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt &&& ~~~2147483648#32)) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]
  have hp' := fa2_km_core_clear_pres (scr[4224 + 33 * mv + cid]'hlt)
  have hg : scr[4224 + 33 * mv + cid]?.getD 0#32 = scr[4224 + 33 * mv + cid]'hlt :=
    fa2_list_getElem?_getD_eq hlt
  exact fidCoreInv_set_meta hmv_eq hnc_le hik hcid
    (by rw [hg]; exact hp'.1) (by rw [hg]; exact hp'.2)

public theorem core_inv_meta_or {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt ||| 2147483648#32)) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]
  have hp' := fa2_km_core_or_pres (scr[4224 + 33 * mv + cid]'hlt)
  have hg : scr[4224 + 33 * mv + cid]?.getD 0#32 = scr[4224 + 33 * mv + cid]'hlt :=
    fa2_list_getElem?_getD_eq hlt
  exact fidCoreInv_set_meta hmv_eq hnc_le hik hcid
    (by rw [hg]; exact hp'.1) (by rw [hg]; exact hp'.2)

public theorem core_inv_flags {scr0 scr pk : List (BitVec 32)} {mv nc v idx : Nat}
    {val : BitVec 32} (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (hidx : idx = 4224 + 6 * mv + v)
    (hpk : pk = scr.set idx val) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]; exact fidCoreInv_set_flags hmv_eq hik hv val

public theorem core_step_meta_clear {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt &&& ~~~2147483648#32))
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_meta_clear hmv_eq hnc_le hik hcid hidx hlt hpk, by simpa only [sep_assoc] using hm⟩

public theorem core_step_meta_or {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt ||| 2147483648#32))
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_meta_or hmv_eq hnc_le hik hcid hidx hlt hpk, by simpa only [sep_assoc] using hm⟩

public theorem core_step_flags {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc v idx : Nat} {val : BitVec 32} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (hidx : idx = 4224 + 6 * mv + v)
    (hpk : pk = scr.set idx val)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_flags hmv_eq hik hv hidx hpk, by simpa only [sep_assoc] using hm⟩

public theorem bv32_off_toNat (k : Nat) {mv x : BitVec 32}
    (hfit : 4224 + k * mv.toNat + x.toNat < 2 ^ 32) (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hk]; omega

/-! ## 2. Compact C0 Scratch-Array Sub-AST Combinators -/

@[reducible, expose] public def fa2ScrPtr {ts : List Ty} (pScr : Val i64) (idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[reducible, expose] public def fa2ScrOffPtr {ts : List Ty} (pScr : Val i64)
    (base idx : Val i32) (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  fa2ScrPtr pScr p.fst k

/-! ## 3. Phase 2 Trail Traceback & Flag-Clear Sub-WP -/

/-- Extracted C0 `Expr` for `kissat_def_kitten_core` Phase 2 trail traceback + `flags & 2` clear. -/
@[expose] public def corePhase2TraceExpr (pScr : BitVec 64)
    (mv nc nv acap ti0 : BitVec 32) (J2 : Cont [i32]) : Expr Val Cont [] :=
  let o_rsn : BitVec 32 := 4224 + mv
  let o_trl : BitVec 32 := 4224 + 5 * mv
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_cl_off : BitVec 32 := 4224 + 29 * mv
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_arena : BitVec 32 := 4224 + 45 * mv
  Expr.group (sig := [[i32]]) (fun Js_4 =>
    Blocks.cons (fun p_44 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                  args := (Arg.var p_44.fst, Arg.imm 0, ()) } fun p_45 =>
      Expr.jnz (Arg.var p_45.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.sub i32,
                     args := (Arg.var p_44.fst, Arg.imm 1, ()) } fun p_46 =>
         fa2ScrOffPtr pScr o_trl p_46.fst fun p_50 =>
         Expr.load i32 (Arg.var p_50) fun ld_10 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_10, Arg.imm 1, ()) } fun p_51 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                     args := (Arg.var p_51.fst, Arg.var nv, ()) } fun p_52 =>
         Expr.jnz (Arg.var p_52.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
           (fa2ScrOffPtr pScr o_flags p_51.fst fun p_56 =>
            Expr.load i32 (Arg.var p_56) fun ld_11 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_57 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var p_57.fst, Arg.imm 0, ()) } fun p_58 =>
            Expr.jnz (Arg.var p_58.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
              (fa2ScrOffPtr pScr o_flags p_51.fst fun p_62 =>
               fa2ScrOffPtr pScr o_flags p_51.fst fun p_66 =>
               Expr.load i32 (Arg.var p_66) fun ld_12 =>
               Expr.let_ { sig := [i32], code := OpCode.not i32,
                           args := (Arg.imm 2, ()) } fun p_67 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                           args := (Arg.var ld_12, Arg.var p_67.fst, ()) } fun p_68 =>
               Expr.store (Arg.var p_68.fst) (Arg.var p_62)
                 (fa2ScrOffPtr pScr o_rsn p_51.fst fun p_r =>
                  Expr.load i32 (Arg.var p_r) fun ld_13 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                (by decide), args := (Arg.var ld_13, Arg.var nc, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
                    (fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m =>
                     fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m2 =>
                     Expr.load i32 (Arg.var p_m2) fun ld_14 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                 args := (Arg.var ld_14, Arg.imm 2147483648, ()) } fun p_73 =>
                     Expr.store (Arg.var p_73.fst) (Arg.var p_m)
                       (fa2ScrOffPtr pScr o_cl_off ld_13 fun p_o =>
                        Expr.load i32 (Arg.var p_o) fun ld_15 =>
                        fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m3 =>
                        Expr.load i32 (Arg.var p_m3) fun ld_16 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                    args := (Arg.var ld_16, Arg.imm 65535, ()) } fun p =>
                        Expr.group (sig := [[]]) (fun _ =>
                          Blocks.cons (fun _ => Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
                            Blocks.nil) fun Js =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_15, Arg.var p.fst, ()) } fun p_74 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var p_74.fst, Arg.var acap, ()) } fun p_75 =>
                        Expr.jnz (Arg.var p_75.fst)
                          (Expr.group (sig := [[i32]]) (fun Js_5 =>
                             Blocks.cons (fun p_76 =>
                               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32
                                             Ty.bool (by decide),
                                           args := (Arg.var p_76.fst, Arg.var p.fst, ()) } fun p =>
                               Expr.jnz (Arg.var p.fst)
                                 (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                              args := (Arg.var o_arena, Arg.var ld_15, ()) }
                                    fun pa =>
                                  fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
                                  Expr.load i32 (Arg.var pa2) fun ld_17 =>
                                  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                              args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
                                  Expr.group (sig := [[]]) (fun _ =>
                                    Blocks.cons (fun _ =>
                                      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                                  args := (Arg.var p_76.fst, Arg.imm 1, ()) }
                                        fun p =>
                                      Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32
                                                Ty.bool (by decide),
                                              args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
                                  Expr.jnz (Arg.var p_77.fst)
                                    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32
                                                   Ty.bool (by decide),
                                                 args := (Arg.var p.fst, Arg.var p_51.fst, ()) }
                                       fun p_78 =>
                                     Expr.jnz (Arg.var p_78.fst)
                                       (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
                                        fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
                                        Expr.load i32 (Arg.var p_83) fun ld =>
                                        Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                                    args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
                                        Expr.store (Arg.var p.fst) (Arg.var p_82)
                                          (Expr.jump Js.fst ()))
                                       (Expr.jump Js.fst ()))
                                    (Expr.jump Js.fst ()))
                                 (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                           Expr.jump Js.fst (Arg.imm 0, ()))
                          (Expr.jump Js.fst ())))))))
        (Expr.group (sig := [[i32]]) (fun Js_5 =>
           Blocks.cons (fun p =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                         args := (Arg.var p.fst, Arg.var nv, ()) } fun p_46 =>
             Expr.jnz (Arg.var p_46.fst)
               (fa2ScrOffPtr pScr o_flags p.fst fun p_50 =>
                fa2ScrOffPtr pScr o_flags p.fst fun p_54 =>
                Expr.load i32 (Arg.var p_54) fun ld =>
                Expr.let_ { sig := [i32], code := OpCode.not i32,
                            args := (Arg.imm 2, ()) } fun p_55 =>
                Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                            args := (Arg.var ld, Arg.var p_55.fst, ()) } fun p_56 =>
                Expr.store (Arg.var p_56.fst) (Arg.var p_50)
                  (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                   Expr.jump Js_5.fst (Arg.var p.fst, ())))
               (Expr.jump J2 (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
         Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var ti0, ())

@[reducible] private def getAt {xs : List (BitVec 32)} {n : Nat}
    (hlen : xs.length = n) (i : Nat) (hi : i < n) : BitVec 32 :=
  xs[i]'(hlen ▸ hi)

/-- Inner literal-marking loop inside `corePhase2TraceExpr`. -/
@[expose] public def coreTraceMarkExpr (pScr : BitVec 64)
    (mv nv v roff rsz : BitVec 32) (Jc : Cont []) : Expr Val Cont [] :=
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_arena : BitVec 32 := 4224 + 45 * mv
  Expr.group (sig := [[i32]]) (fun Js_5 =>
    Blocks.cons (fun p_76 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_76.fst, Arg.var rsz, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var roff, ()) } fun pa =>
         fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
         Expr.load i32 (Arg.var pa2) fun ld_17 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
         Expr.jnz (Arg.var p_77.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                        args := (Arg.var p.fst, Arg.var v, ()) } fun p_78 =>
            Expr.jnz (Arg.var p_78.fst)
              (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
               fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
               Expr.load i32 (Arg.var p_83) fun ld =>
               Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                           args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
               Expr.store (Arg.var p.fst) (Arg.var p_82) (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.jump Jc ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, ())

private theorem core_trace_mark_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrb : List (BitVec 32)} {mv nc nv acap v roff rsz : BitVec 32}
    {Jc : Cont []} {mb : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 45 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hrsz_le : rsz.toNat ≤ 65535) (hbnd : roff.toNat + rsz.toNat ≤ acap.toNat)
    (hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb)
    (hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    (hJc : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jc () m') :
    wp Γ Q X (coreTraceMarkExpr h.scratch_buf mv nv v roff rsz Jc) mb := by
  let CoreMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  dsimp only [coreTraceMarkExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => rsz.toNat - st.1.toNat)
    (fun st mj => st.1.toNat ≤ rsz.toNat ∧ CoreMem st.2 mj) ?_ ?_
  · intro _ hLj
    sym =>
      fsteps_nogrp
      ftactic => exact hLj (0#32, scrb) mb ⟨Nat.zero_le _, hikb, hmb⟩
  · rintro _ ⟨k, scrk⟩ mk ⟨hk_le, hikk, hmk⟩ hLj
    dsimp only at hk_le hikk hmk hLj
    rw [Blocks.get_here]
    have hlk : scrk.length = scr0.length := hikk.2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hk_lt : k.toNat < rsz.toNat := hc
        have hk1 : (k + 1#32).toNat = k.toNat + 1 := fa2_bv32_add1_toNat (by omega)
        have har_off : (4224#32 + 45#32 * mv + roff + k).toNat =
            4224 + 45 * mv.toNat + roff.toNat + k.toNat := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.reduceToNat]; omega
        refine wp_join0 (fun ms => ∃ scrs, CoreMem scrs ms) ?_ ?_
        · rintro _ ms ⟨scrs, hiks, hms⟩
          rw [Blocks.get_here]
          sym =>
            fsteps_nogrp
            ftactic =>
              exact hLj (k + 1#32, scrs) ms (by dsimp only; rw [hk1]; omega)
                ⟨by dsimp only; rw [hk1]; omega, hiks, hms⟩
        · intro _ hJs
          sym =>
            fsteps_nogrp
            · ftactic =>
              let lv := scrk[(4224#32 + 45#32 * mv + roff + k).toNat]'(by omega) >>> 1#32
              have hlv_lt : lv.toNat < nv.toNat := by
                have h1 : (4224 + 45 % 2 ^ 32 * mv.toNat + roff.toNat + k.toNat) % 2 ^ 32 =
                    (4224#32 + 45#32 * mv + roff + k).toNat := by omega
                grind
              have hidx_f := bv32_off_toNat 6 (mv := mv) (x := lv) (by omega)
              have hstep_f := core_step_flags hmv_n hikk (by omega) hidx_f
                (by assumption) (by assumption)
              exact ⟨_, hstep_f⟩
            · ftactic => exact ⟨scrk, hikk, hmk⟩
            · ftactic => exact ⟨scrk, hikk, hmk⟩
      · ftactic => exact hJc scrk mk hikk hmk

/-- FrameCalc WP proof for Phase 2 trail traceback + `flags & 2` clear. -/
public theorem core_phase2_trace_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrm : List (BitVec 32)} {mv nc nv acap ti0 : BitVec 32}
    {J2 : Cont [i32]} {mm : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat)
    (hac_n : (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 45 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hti0 : ti0.toNat ≤ mv.toNat) (hikm : FidCoreInv scr0 mv.toNat nc.toNat scrm)
    (hmm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm)
    (hJ2 : ∀ (x : BitVec 32) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scrf →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf → J2 (x, ()) mf) :
    wp Γ Q X (corePhase2TraceExpr h.scratch_buf mv nc nv acap ti0 J2) mm := by
  let CoreMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  dsimp only [corePhase2TraceExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => st.1.toNat)
    (fun st mt => st.1.toNat ≤ mv.toNat ∧ CoreMem st.2 mt) ?_ ?_
  · intro _ hLt
    sym =>
      fsteps_nogrp
      ftactic => exact hLt (ti0, scrm) mm ⟨hti0, hikm, hmm⟩
  · rintro _ ⟨ti, scrt⟩ mt ⟨hti_le, hikt, hmt⟩ hLt
    dsimp only at hti_le hikt hmt hLt
    rw [Blocks.get_here]
    have hlt_t : scrt.length = scr0.length := hikt.2.1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hti_pos : 0 < ti.toNat := by assumption
        have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := fa2_bv32_sub1_toNat hti_pos
        exact hLt (ti - 1#32, scrt) mt (by dsimp only; rw [hti1]; omega)
          ⟨by dsimp only; rw [hti1]; omega, hikt, hmt⟩
      · ftactic =>
        have hti_pos : 0 < ti.toNat := by assumption
        have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := fa2_bv32_sub1_toNat hti_pos
        exact hLt (ti - 1#32, scrt) mt (by dsimp only; rw [hti1]; omega)
          ⟨by dsimp only; rw [hti1]; omega, hikt, hmt⟩
      · ftactic =>
        have hti_pos : 0 < ti.toNat := by assumption
        have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := fa2_bv32_sub1_toNat hti_pos
        have htr_off : (4224#32 + 5#32 * mv + (ti - 1#32)).toNat =
            4224 + 5 * mv.toNat + (ti.toNat - 1) := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, hti1, BitVec.reduceToNat]; omega
        let v := scrt[(4224#32 + 5#32 * mv + (ti - 1#32)).toNat]'(by omega) >>> 1#32
        have hv_lt : v.toNat < nv.toNat := by
          have h1 : (4224 + 5 % 2 ^ 32 * mv.toNat + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) % 2 ^ 32 =
              (4224#32 + 5#32 * mv + (ti - 1#32)).toNat := by omega
          grind
        have hidx_fl := bv32_off_toNat 6 (mv := mv) (x := v) (by omega)
        have hstep1 := core_step_flags hmv_n hikt (by omega) hidx_fl
          (by assumption) (by assumption)
        exact hLt (ti - 1#32, _) _ (by dsimp only; rw [hti1]; omega)
          ⟨by dsimp only; rw [hti1]; omega, hstep1⟩
      · ftactic =>
        have hti_pos : 0 < ti.toNat := by assumption
        have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := fa2_bv32_sub1_toNat hti_pos
        have htr_off : (4224#32 + 5#32 * mv + (ti - 1#32)).toNat =
            4224 + 5 * mv.toNat + (ti.toNat - 1) := by
          simp only [BitVec.toNat_add, BitVec.toNat_mul, hti1, BitVec.reduceToNat]; omega
        let v := scrt[(4224#32 + 5#32 * mv + (ti - 1#32)).toNat]'(by omega) >>> 1#32
        have hv_lt : v.toNat < nv.toNat := by
          have h1 : (4224 + 5 % 2 ^ 32 * mv.toNat + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) % 2 ^ 32 =
              (4224#32 + 5#32 * mv + (ti - 1#32)).toNat := by omega
          grind
        have hidx_fl := bv32_off_toNat 6 (mv := mv) (x := v) (by omega)
        have hik1 := core_inv_flags hmv_n hikt (by omega) hidx_fl (by assumption)
        have hrs_off : (4224#32 + mv + v).toNat = 4224 + mv.toNat + v.toNat := by
          simp only [BitVec.toNat_add, BitVec.reduceToNat]; omega
        let rsn := getAt hik1.2.1 (4224#32 + mv + v).toNat (by omega)
        have hrsn_lt : rsn.toNat < nc.toNat := by
          have h1 : (4224 + 5 % 2 ^ 32 * mv.toNat + (2 ^ 32 - 1 % 2 ^ 32 + ti.toNat)) % 2 ^ 32 =
              (4224#32 + 5#32 * mv + (ti - 1#32)).toNat := by omega
          have h2 : (4224 + mv.toNat + v.toNat) % 2 ^ 32 = (4224#32 + mv + v).toNat := by omega
          grind
        have hidx_mr := bv32_off_toNat 33 (mv := mv) (x := rsn) (by omega)
        have hstep2 := core_step_meta_or hmv_n hnc_le hik1 hrsn_lt hidx_mr
          (by have := hik1.2.1; omega) (by assumption) (by assumption)
        refine wp_join0 (fun mj => ∃ scrj, CoreMem scrj mj) ?_ ?_
        · rintro _ mj ⟨scrj, hikj, hmj⟩
          rw [Blocks.get_here]
          exact hLt (ti - 1#32, scrj) mj (by dsimp only; rw [hti1]; omega)
            ⟨by dsimp only; rw [hti1]; omega, hikj, hmj⟩
        · intro _ hJc
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hcl := fidCoreInv_clause_ok hmv_n hnc_n hstep2.1 hrsn_lt
              rw [hac_n] at hcl
              have hor_off := bv32_off_toNat 29 (mv := mv) (x := rsn) (by omega)
              let roff := getAt hstep2.1.2.1 (4224#32 + 29#32 * mv + rsn).toNat (by omega)
              let rmeta := getAt hstep2.1.2.1 (4224#32 + 33#32 * mv + rsn).toNat (by omega)
              let rsz := rmeta &&& 0xFFFF#32
              have hrsz_le : rsz.toNat ≤ 65535 := fa2_bv32_and_ffff_le _
              have hroff_bnd : roff.toNat + rsz.toNat ≤ acap.toNat := by
                have h1 := hcl.1
                have hlt2 := hstep2.1.2.1
                have ho_eq : getAt hstep2.1.2.1 (4224 + 29 * mv.toNat + rsn.toNat) (by omega) =
                    roff := by
                  dsimp only [roff, getAt]; congr 1; exact hor_off.symm
                have hm_eq : getAt hstep2.1.2.1 (4224 + 33 * mv.toNat + rsn.toNat) (by omega) =
                    rmeta := by
                  dsimp only [rmeta, getAt]; congr 1; exact hidx_mr.symm
                rw [fa2_list_getElem?_getD_eq (by omega), fa2_list_getElem?_getD_eq (by omega)]
                  at h1
                change (getAt hstep2.1.2.1 (4224 + 29 * mv.toNat + rsn.toNat) (by omega)).toNat +
                  (getAt hstep2.1.2.1 (4224 + 33 * mv.toNat + rsn.toNat) (by omega) &&&
                    0xFFFF#32).toNat ≤ acap.toNat at h1
                rw [ho_eq, hm_eq] at h1; exact h1
              exact core_trace_mark_wp hmv_n hmv_lo hmv_hi hnv_le hfit hlt_cap hrsz_le hroff_bnd
                hstep2.1 hstep2.2 (fun scr' m' h1 h2 => hJc m' ⟨scr', h1, h2⟩)
            · ftactic => exact ⟨_, hstep2⟩
      · ftactic =>
        refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
          (fun st => st.1) (fun st => nv.toNat - st.1.toNat)
          (fun st mf => st.1.toNat ≤ nv.toNat ∧ CoreMem st.2 mf) ?_ ?_
        · intro _ hLf
          sym =>
            fsteps_nogrp
            ftactic => exact hLf (0#32, scrt) mt ⟨Nat.zero_le _, hikt, hmt⟩
        · rintro _ ⟨f, scrf⟩ mf ⟨hf_le, hikf, hmf⟩ hLf
          dsimp only at hf_le hikf hmf hLf
          rw [Blocks.get_here]
          have hlf : scrf.length = scr0.length := hikf.2.1
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hf_lt : f.toNat < nv.toNat := hc
              have hf1 : (f + 1#32).toNat = f.toNat + 1 := fa2_bv32_add1_toNat (by omega)
              have hidx := bv32_off_toNat 6 (mv := mv) (x := f) (by omega)
              have hstep := core_step_flags hmv_n hikf (by omega) hidx
                (by assumption) (by assumption)
              exact hLf (f + 1#32, _) _ (by dsimp only; rw [hf1]; omega)
                ⟨by dsimp only; rw [hf1]; omega, hstep⟩
            · ftactic => exact hJ2 f scrf mf hikf hmf

/-! ## 4. Phase 3 Active-Clause Closure Sub-WP -/

/-- Extracted C0 `Expr` for one active clause's antecedent & level-0 closure in Phase 3. -/
@[expose] public def corePhase3ClauseExpr (pScr : BitVec 64)
    (mv nc nv acap cid' cmeta off sz : BitVec 32) (chg_c : Bool)
    (Jc : Cont [.bool]) : Expr Val Cont [] :=
  let o_rsn : BitVec 32 := 4224 + mv
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_cl_aux : BitVec 32 := 4224 + 37 * mv
  let o_arena : BitVec 32 := 4224 + 45 * mv
  Expr.group (sig := [[.bool]]) (fun _ =>
    Blocks.cons (fun p_36 =>
      Expr.group (sig := [[.bool]]) (fun _ =>
        Blocks.cons (fun p => Expr.jump Jc (Arg.var p.fst, ())) Blocks.nil) fun Jw =>
      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var off, Arg.var sz, ()) } fun p_37 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                  args := (Arg.var p_37.fst, Arg.var acap, ()) } fun p_38 =>
      Expr.jnz (Arg.var p_38.fst)
        (Expr.group (sig := [[.bool, i32]]) (fun Js_3 =>
           Blocks.cons (fun p_39 =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                         args := (Arg.var p_39.snd.fst, Arg.var sz, ()) } fun p_40 =>
             Expr.jnz (Arg.var p_40.fst)
               (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                            args := (Arg.var o_arena, Arg.var off, ()) } fun p_41 =>
                fa2ScrOffPtr pScr p_41.fst p_39.snd.fst fun p_45 =>
                Expr.load i32 (Arg.var p_45) fun ld_8 =>
                Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                            args := (Arg.var ld_8, Arg.imm 1, ()) } fun p_46 =>
                Expr.group (sig := [[.bool]]) (fun _ =>
                  Blocks.cons (fun p =>
                    Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                args := (Arg.var p_39.snd.fst, Arg.imm 1, ()) } fun p_47 =>
                    Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_47.fst, ())) Blocks.nil) fun Jk =>
                Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool
                              (by decide), args := (Arg.var p_46.fst, Arg.var nv, ()) } fun p_47 =>
                Expr.jnz (Arg.var p_47.fst)
                  (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.imm 4224, Arg.var p_46.fst, ()) } fun p_48 =>
                   fa2ScrPtr pScr p_48.fst fun p_51 =>
                   Expr.load i32 (Arg.var p_51) fun ld_9 =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                 (by decide), args := (Arg.var ld_9, Arg.imm 0, ()) } fun p_52 =>
                   Expr.jnz (Arg.var p_52.fst)
                     (fa2ScrOffPtr pScr o_rsn p_46.fst fun p_r =>
                      Expr.load i32 (Arg.var p_r) fun ld_10 =>
                      Expr.group (sig := [[.bool]]) (fun _ =>
                        Blocks.cons (fun p => Expr.jump Jk.fst (Arg.var p.fst, ())) Blocks.nil)
                          fun J9 =>
                      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool
                                    (by decide),
                                  args := (Arg.var ld_10, Arg.var nc, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst)
                        (fa2ScrOffPtr pScr o_cl_meta ld_10 fun p_m =>
                         Expr.load i32 (Arg.var p_m) fun ld_11 =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                     args := (Arg.var ld_11, Arg.imm 2147483648, ()) } fun p =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                       (by decide),
                                     args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
                         Expr.jnz (Arg.var p.fst)
                           (fa2ScrOffPtr pScr o_cl_meta ld_10 fun p_s =>
                            fa2ScrOffPtr pScr o_cl_meta ld_10 fun p_l =>
                            Expr.load i32 (Arg.var p_l) fun ld =>
                            Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                        args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_57 =>
                            Expr.store (Arg.var p_57.fst) (Arg.var p_s)
                              (Expr.jump J9.fst (Arg.imm true, ())))
                           (Expr.jump J9.fst (Arg.var p_39.fst, ())))
                        (Expr.jump J9.fst (Arg.var p_39.fst, ())))
                     (Expr.jump Jk.fst (Arg.var p_39.fst, ())))
                  (Expr.jump Jk.fst (Arg.var p_39.fst, ())))
               (Expr.jump Jw.fst (Arg.var p_39.fst, ()))) Blocks.nil) fun Js =>
         Expr.jump Js.fst (Arg.var p_36.fst, Arg.imm 0, ()))
        (Expr.jump Jw.fst (Arg.var p_36.fst, ()))) Blocks.nil) fun Jm =>
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
              args := (Arg.var cmeta, Arg.imm 1073741824, ()) } fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (fa2ScrOffPtr pScr o_cl_aux cid' fun p_a =>
     Expr.load i32 (Arg.var p_a) fun ld_8 =>
     Expr.group (sig := [[.bool]]) (fun _ =>
       Blocks.cons (fun p => Expr.jump Jm.fst (Arg.var p.fst, ())) Blocks.nil) fun Jw =>
     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var off, Arg.var sz, ()) } fun p =>
     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var p.fst, Arg.var ld_8, ()) } fun p =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                 args := (Arg.var p.fst, Arg.var acap, ()) } fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.group (sig := [[.bool, i32]]) (fun Js_2 =>
          Blocks.cons (fun p_loop =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                        args := (Arg.var p_loop.snd.fst, Arg.var ld_8, ()) } fun p_36 =>
            Expr.jnz (Arg.var p_36.fst)
              (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var o_arena, Arg.var off, ()) } fun p_37 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var p_37.fst, Arg.var sz, ()) } fun p_38 =>
               fa2ScrOffPtr pScr p_38.fst p_loop.snd.fst fun p_42 =>
               Expr.load i32 (Arg.var p_42) fun ld_9 =>
               Expr.group (sig := [[.bool]]) (fun _ =>
                 Blocks.cons (fun p_43 =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p_loop.snd.fst, Arg.imm 1, ()) } fun p =>
                   Expr.jump Js_2.fst (Arg.var p_43.fst, Arg.var p.fst, ())) Blocks.nil) fun Js_k =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                           args := (Arg.var ld_9, Arg.var nc, ()) } fun p_43 =>
               Expr.jnz (Arg.var p_43.fst)
                 (fa2ScrOffPtr pScr o_cl_meta ld_9 fun p_47 =>
                  Expr.load i32 (Arg.var p_47) fun ld_10 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld_10, Arg.imm 2147483648, ()) } fun p_48 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                (by decide),
                              args := (Arg.var p_48.fst, Arg.imm 0, ()) } fun p_49 =>
                  Expr.jnz (Arg.var p_49.fst)
                    (fa2ScrOffPtr pScr o_cl_meta ld_9 fun pa3 =>
                     fa2ScrOffPtr pScr o_cl_meta ld_9 fun p_53 =>
                     Expr.load i32 (Arg.var p_53) fun ld =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                 args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_54 =>
                     Expr.store (Arg.var p_54.fst) (Arg.var pa3)
                       (Expr.jump Js_k.fst (Arg.imm true, ())))
                    (Expr.jump Js_k.fst (Arg.var p_loop.fst, ())))
                 (Expr.jump Js_k.fst (Arg.var p_loop.fst, ())))
              (Expr.jump Jw.fst (Arg.var p_loop.fst, ()))) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.var chg_c, Arg.imm 0, ()))
       (Expr.jump Jw.fst (Arg.var chg_c, ())))
    (Expr.jump Jm.fst (Arg.var chg_c, ()))

/-- FrameCalc WP proof for one active clause in Phase 3 (`corePhase3ClauseExpr`). -/
public theorem core_phase3_clause_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrc : List (BitVec 32)} {mv nc nv acap cid' cmeta off sz : BitVec 32}
    {chg_c : Bool} {Jc : Cont [.bool]} {mc : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 45 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hcid'_lt : cid'.toNat < nc.toNat)
    (hsz_le : sz.toNat ≤ 65535)
    (hos_le : off.toNat + sz.toNat ≤ acap.toNat)
    (hlrn_le : (cmeta &&& 0x40000000#32) ≠ 0#32 →
      off.toNat + sz.toNat + (scrc[4224 + 37 * mv.toNat + cid'.toNat]?.getD 0#32).toNat ≤
        acap.toNat)
    (hikc : FidCoreInv scr0 mv.toNat nc.toNat scrc)
    (hmc : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
    (hJc : ∀ (ch : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jc (ch, ()) m') :
    wp Γ Q X (corePhase3ClauseExpr h.scratch_buf mv nc nv acap cid' cmeta off sz chg_c Jc) mc := by
  let CoreMem : List (BitVec 32) → Mem 64 → Prop := fun scr m =>
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  have hlc : scrc.length = scr0.length := hikc.2.1
  dsimp only [corePhase3ClauseExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
    (fun st mj => CoreMem st.2 mj) ?_ ?_
  · rintro _ ⟨chg_m, scrm⟩ mm ⟨hikm, hmm⟩
    dsimp only at hikm hmm
    rw [Blocks.get_here]
    have hlm : scrm.length = scr0.length := hikm.2.1
    refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
      (fun st mj => CoreMem st.2 mj) ?_ ?_
    · rintro _ ⟨chg_w, scrw⟩ mw ⟨hikw, hmw⟩
      dsimp only at hikw hmw
      rw [Blocks.get_here]
      exact hJc chg_w scrw mw hikw hmw
    · intro _ hJw
      sym =>
        fsteps_nogrp
        · ftactic =>
          refine wp_while_state (ts := [.bool, i32])
            (α := Bool × BitVec 32 × List (BitVec 32))
            (fun st => (st.1, st.2.1, ()))
            (fun st => sz.toNat - st.2.1.toNat)
            (fun st mj => st.2.1.toNat ≤ sz.toNat ∧ CoreMem st.2.2 mj) ?_ ?_
          · intro _ hLj
            sym =>
              fsteps_nogrp
              ftactic => exact hLj (chg_m, 0#32, scrm) mm ⟨Nat.zero_le _, hikm, hmm⟩
          · rintro _ ⟨chgj, j, scrj⟩ mj ⟨hj_le, hikj, hmj⟩ hLj
            dsimp only at hj_le hikj hmj hLj
            rw [Blocks.get_here]
            have hlj : scrj.length = scr0.length := hikj.2.1
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hj_lt : j.toNat < sz.toNat := hc
                have hj1 : (j + 1#32).toNat = j.toNat + 1 := fa2_bv32_add1_toNat (by omega)
                refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
                  (fun st mk => CoreMem st.2 mk) ?_ ?_
                · rintro _ ⟨chgk, scrk⟩ mk ⟨hikk, hmk⟩
                  dsimp only at hikk hmk
                  rw [Blocks.get_here]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact hLj (chgk, j + 1#32, scrk) mk (by dsimp only; rw [hj1]; omega)
                        ⟨by dsimp only; rw [hj1]; omega, hikk, hmk⟩
                · intro _ hJk
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
                        (fun st m9 => CoreMem st.2 m9) ?_ ?_
                      · rintro _ ⟨chg9, scr9⟩ m9 ⟨hik9, hm9⟩
                        dsimp only at hik9 hm9
                        rw [Blocks.get_here]
                        exact hJk (chg9, scr9) m9 ⟨hik9, hm9⟩
                      · intro _ hJ9
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have har_off : (4224#32 + 45#32 * mv + off + j).toNat =
                                4224 + 45 * mv.toNat + off.toNat + j.toNat := by
                              simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.reduceToNat]
                              omega
                            let lv := scrj[(4224#32 + 45#32 * mv + off + j).toNat]'(by omega) >>>
                              1#32
                            have hlv_lt : lv.toNat < nv.toNat := by
                              have h1 : (4224 + 45 % 2 ^ 32 * mv.toNat + off.toNat + j.toNat) %
                                  2 ^ 32 = (4224#32 + 45#32 * mv + off + j).toNat := by omega
                              grind
                            have hrs_off : (4224#32 + mv + lv).toNat =
                                4224 + mv.toNat + lv.toNat := by
                              simp only [BitVec.toNat_add, BitVec.reduceToNat]; omega
                            let r0 := scrj[(4224#32 + mv + lv).toNat]'(by omega)
                            have hr0_lt : r0.toNat < nc.toNat := by
                              have h1 : (4224 + 45 % 2 ^ 32 * mv.toNat + off.toNat + j.toNat) %
                                  2 ^ 32 = (4224#32 + 45#32 * mv + off + j).toNat := by omega
                              have h2 : (4224 + mv.toNat + lv.toNat) % 2 ^ 32 =
                                  (4224#32 + mv + lv).toNat := by omega
                              grind
                            have hidx := bv32_off_toNat 33 (mv := mv) (x := r0) (by omega)
                            have hstep := core_step_meta_or hmv_n hnc_le hikj hr0_lt hidx
                              (by omega) (by assumption) (by assumption)
                            exact hJ9 (true, _) _ hstep
                          · ftactic => exact hJ9 (chgj, scrj) mj ⟨hikj, hmj⟩
                          · ftactic => exact hJ9 (chgj, scrj) mj ⟨hikj, hmj⟩
                    · ftactic => exact hJk (chgj, scrj) mj ⟨hikj, hmj⟩
                    · ftactic => exact hJk (chgj, scrj) mj ⟨hikj, hmj⟩
              · ftactic => exact hJw (chgj, scrj) mj ⟨hikj, hmj⟩
  · intro _ hJm
    sym =>
      fsteps_nogrp
      · ftactic =>
        have haux_idx := bv32_off_toNat 37 (mv := mv) (x := cid') (by omega)
        have hna_eq : scrc[4224 + 37 * mv.toNat + cid'.toNat]?.getD 0#32 =
            scrc[(4224#32 + 37#32 * mv + cid').toNat]'(by omega) := by
          rw [fa2_list_getElem?_getD_eq (by omega)]; congr 1; exact haux_idx.symm
        have hosn_le : off.toNat + sz.toNat +
            (scrc[(4224#32 + 37#32 * mv + cid').toNat]'(by omega)).toNat ≤ acap.toNat := by
          have h1 := hlrn_le hc
          rwa [hna_eq] at h1
        refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
          (fun st mj => CoreMem st.2 mj) ?_ ?_
        · rintro _ ⟨chg_w, scrw⟩ mw ⟨hikw, hmw⟩
          dsimp only at hikw hmw
          rw [Blocks.get_here]
          exact hJm (chg_w, scrw) mw ⟨hikw, hmw⟩
        · intro _ hJw
          sym =>
            fsteps_nogrp
            · ftactic =>
              refine wp_while_state (ts := [.bool, i32])
                (α := Bool × BitVec 32 × List (BitVec 32))
                (fun st => (st.1, st.2.1, ()))
                (fun st => (scrc[(4224#32 + 37#32 * mv + cid').toNat]'(by omega)).toNat -
                  st.2.1.toNat)
                (fun st mj => st.2.1.toNat ≤
                  (scrc[(4224#32 + 37#32 * mv + cid').toNat]'(by omega)).toNat ∧
                  CoreMem st.2.2 mj) ?_ ?_
              · intro _ hLj
                sym =>
                  fsteps_nogrp
                  ftactic => exact hLj (chg_c, 0#32, scrc) mc ⟨Nat.zero_le _, hikc, hmc⟩
              · rintro _ ⟨chgj, j, scrj⟩ mj ⟨hj_le, hikj, hmj⟩ hLj
                dsimp only at hj_le hikj hmj hLj
                rw [Blocks.get_here]
                have hlj : scrj.length = scr0.length := hikj.2.1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hj_lt : j.toNat <
                        (scrc[(4224#32 + 37#32 * mv + cid').toNat]'(by omega)).toNat := by
                      have h1 : (4224 + 37 % 2 ^ 32 * mv.toNat + cid'.toNat) % 2 ^ 32 =
                          (4224#32 + 37#32 * mv + cid').toNat := by omega
                      grind
                    have hj1 : (j + 1#32).toNat = j.toNat + 1 := fa2_bv32_add1_toNat (by omega)
                    refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
                      (fun st mk => CoreMem st.2 mk) ?_ ?_
                    · rintro _ ⟨chgk, scrk⟩ mk ⟨hikk, hmk⟩
                      dsimp only at hikk hmk
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          exact hLj (chgk, j + 1#32, scrk) mk (by dsimp only; rw [hj1]; omega)
                            ⟨by dsimp only; rw [hj1]; omega, hikk, hmk⟩
                    · intro _ hJk
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hj_off : (4224#32 + 45#32 * mv + off + sz + j).toNat =
                              4224 + 45 * mv.toNat + off.toNat + sz.toNat + j.toNat := by
                            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.reduceToNat]
                            omega
                          let ant := scrj[(4224#32 + 45#32 * mv + off + sz + j).toNat]'(by omega)
                          have hant_lt : ant.toNat < nc.toNat := by
                            have h1 : (4224 + 45 % 2 ^ 32 * mv.toNat + off.toNat + sz.toNat +
                                j.toNat) % 2 ^ 32 =
                                (4224#32 + 45#32 * mv + off + sz + j).toNat := by omega
                            grind
                          have hidx := bv32_off_toNat 33 (mv := mv) (x := ant) (by omega)
                          have hstep := core_step_meta_or hmv_n hnc_le hikj hant_lt hidx
                            (by omega) (by assumption) (by assumption)
                          exact hJk (true, _) _ hstep
                        · ftactic => exact hJk (chgj, scrj) mj ⟨hikj, hmj⟩
                        · ftactic => exact hJk (chgj, scrj) mj ⟨hikj, hmj⟩
                  · ftactic => exact hJw (chgj, scrj) mj ⟨hikj, hmj⟩
      · ftactic => exact hJm (chg_c, scrc) mc ⟨hikc, hmc⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
