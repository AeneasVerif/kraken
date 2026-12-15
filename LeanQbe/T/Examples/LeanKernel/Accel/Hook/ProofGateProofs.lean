/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.Cert
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.Proofs
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
public import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Transitive `<= std3` Proof-Gate `WP` Proof & Hostile Rejection (`Accel/Hook/ProofGateProofs`)

Proves all remaining read-only walk functions of `Hook/ProofGate`:
- `lk_ro_vis_enqueue_wp`, `lk_ro_enqueue_name_list_wp`, `lk_ro_enqueue_rec_ctors_wp`,
  `lk_ro_enqueue_cinfo_names_wp` (`InductiveVal.{all, ctors}`, `ConstructorVal.induct`,
  `RecursorVal.{all, rules[].ctor}`),
- `lk_ro_scan_expr_stk_wp` (non-`fvar`/`mvar` + per-node `Expr.Data` mask + `Expr.proj.typeName`),
- `lk_ro_check_expr_std3_wp` (full `CollectAxioms`-parity BFS preserving `Eq m_ro` and certifying
  `exprDataIsGround proofVal.data = true ∧ RoExprClosedStd3 pe proofVal` on return `1#32`),
together with explicit hostile rejection theorems (`sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, custom axioms, fake `BadQuot` `quotInfo`, hidden `badAx` via
`Expr.proj` -> `InductiveVal.ctors`, forged root-only `Expr.Data = 0` with dirty child flags,
`unsafeDef`/`partialDef`, `opaqueInfo`, unforced thunks, and `False.elim (fvar x)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.CoreVM
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Codec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.EnvPinned
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Dispatch
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGate
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.Spec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateSpec
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsEnvCore

/-! ## 1. Expression-Stack Scanner `WP` Proof (`lk_ro_scan_expr_stk_wp`) -/

/-- Factored `app`/`lam`/`forallE` head step for `lk_ro_scan_expr_stk_wp`
(delegating `letE`/`mdata`/`proj` to `kRest` via `pg_scan_nonleaf_tail_wp`). -/
private theorem pg_scan_nonleaf_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i64]} {X : XPost} {m_ro m' : Mem 64} {F : Mem 64 → Prop}
    {dataMask exprStk exprCap sp1 depth stepsNext ePtr : BitVec 64}
    {sW : List (BitVec 64)} {initE : List RoExprVal} {sI rest : List PgStkItem}
    {vN : List RoNameVal} {eVal : RoExprVal} {J : Cont [i64, i64, i64]}
    {kRest : Expr Val Cont [i64]} {ok5 ok5c ok6 ok6c ok6d ok7 ok7c ok7d}
    (hStk : PgStkItemsOk m_ro sW (sp1.toNat + 1) sI)
    (hInv : pgScanInv dataMask initE depth.toNat sI vN)
    (hsplit : sI = rest ++ [.expr eVal]) (hrLen : rest.length = sp1.toNat)
    (heRo : RoExpr m_ro ePtr eVal) (heDep : roExprNamesDepthOk eVal)
    (hMaskOk : (eVal.data &&& dataMask) = 0#64)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hsp1Le : sp1.toNat ≤ exprCap.toNat)
    (hNotLeaf : pgExprTag eVal ≠ 0#32 ∧ pgExprTag eVal ≠ 1#32 ∧ pgExprTag eVal ≠ 2#32 ∧
      pgExprTag eVal ≠ 3#32 ∧ pgExprTag eVal ≠ 4#32 ∧ pgExprTag eVal ≠ 9#32)
    (hm' : (Eq m_ro ⋆ array64 exprStk sW ⋆ F) m')
    (hFail0 : Q (stepsNext, ()) m')
    (hJump : ∀ (spN depthN : BitVec 64) (sW' : List (BitVec 64))
      (sI' : List PgStkItem) (mN : Mem 64),
      spN.toNat ≤ exprCap.toNat → sW'.length = sW.length →
      PgStkItemsOk m_ro sW' spN.toNat sI' → pgScanInv dataMask initE depthN.toNat sI' vN →
      (Eq m_ro ⋆ array64 exprStk sW' ⋆ F) mN →
      J (stepsNext, spN, depthN, ()) mN)
    (hkRest : pgExprTag eVal ≠ 5#32 → pgExprTag eVal ≠ 6#32 → pgExprTag eVal ≠ 7#32 →
      wp Γ Q X kRest m') :
    let tag := pgExprTag eVal
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok5,
          args := (Arg.var tag, Arg.imm 5, ()) } fun p5 =>
       .jnz (Arg.var p5.fst)
         (.let_ (ts := [i64])
           { sig := [i64, i64], code := OpCode.sub i64,
             args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
          .let_ (ts := [Ty.bool])
           { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok5c,
             args := (Arg.var ps.fst, Arg.imm 2, ()) } fun pc =>
          .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
            (.let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
             .let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
             .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (Arg.var ePtr, Arg.imm 0, ()) fun v0 =>
             .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
               .let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var ePtr, Arg.imm 1, ()) fun v1 =>
               .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                (.let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var sp1, Arg.imm 2, ()) } fun spN =>
                 .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depth, ())))))
        (.let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok6,
            args := (Arg.var tag, Arg.imm 6, ()) } fun p6 =>
         .jnz (Arg.var p6.fst)
           (.let_ (ts := [i64])
             { sig := [i64, i64], code := OpCode.sub i64,
               args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
            .let_ (ts := [Ty.bool])
             { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok6c,
               args := (Arg.var ps.fst, Arg.imm 3, ()) } fun pc =>
            .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
             (.let_ (ts := [Ty.bool])
               { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok6d,
                 args := (Arg.var depth, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun pd =>
              .jnz (Arg.var pd.fst) (.ret (Arg.var stepsNext, ()))
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                .let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                  (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
                .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                  .store (t := i64) (Arg.imm 1) (Arg.var b2.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                    .store (t := i64) (Arg.var v1.fst) (Arg.var c2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 3, ()) } fun spN =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var depth, Arg.imm 1, ()) } fun depthN =>
                      .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depthN.fst, ())))))))
          (.let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok7,
              args := (Arg.var tag, Arg.imm 7, ()) } fun p7 =>
           .jnz (Arg.var p7.fst)
             (.let_ (ts := [i64])
               { sig := [i64, i64], code := OpCode.sub i64,
                 args := (Arg.var exprCap, Arg.var sp1, ()) } fun ps =>
              .let_ (ts := [Ty.bool])
               { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool ok7c,
                 args := (Arg.var ps.fst, Arg.imm 3, ()) } fun pc =>
              .jnz (Arg.var pc.fst) (.ret (Arg.var stepsNext, ()))
               (.let_ (ts := [Ty.bool])
                 { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok7d,
                   args := (Arg.var depth, Arg.imm 0xFFFFFFFFFFFFFFFF, ()) } fun pd =>
                .jnz (Arg.var pd.fst) (.ret (Arg.var stepsNext, ()))
                 (.let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var sp1, Arg.imm 8, ()) } fun a0 =>
                  .let_ (ts := [i64])
                   { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var exprStk, Arg.var a0.fst, ()) } fun a1 =>
                  .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                    (Arg.var ePtr, Arg.imm 1, ()) fun v0 =>
                  .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var sp1, Arg.imm 1, ()) } fun b0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var exprStk, Arg.var b1.fst, ()) } fun b2 =>
                    .store (t := i64) (Arg.imm 1) (Arg.var b2.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var sp1, Arg.imm 2, ()) } fun c0 =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var c0.fst, Arg.imm 8, ()) } fun c1 =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var exprStk, Arg.var c1.fst, ()) } fun c2 =>
                      .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                        (Arg.var ePtr, Arg.imm 2, ()) fun v1 =>
                      .store (t := i64) (Arg.var v1.fst) (Arg.var c2.fst)
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var sp1, Arg.imm 3, ()) } fun spN =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var depth, Arg.imm 1, ()) } fun depthN =>
                        .jump J (Arg.var stepsNext, Arg.var spN.fst, Arg.var depthN.fst, ())))))))
             kRest))) m' := by
  cases eVal with
  | bvar _ _ => exact absurd rfl hNotLeaf.1
  | fvar _ _ => exact absurd rfl hNotLeaf.2.1
  | mvar _ _ => exact absurd rfl hNotLeaf.2.2.1
  | sort _ _ => exact absurd rfl hNotLeaf.2.2.2.1
  | const _ _ _ => exact absurd rfl hNotLeaf.2.2.2.2.1
  | lit _ _ => exact absurd rfl hNotLeaf.2.2.2.2.2
  | app dA fn arg =>
    rcases heRo with ⟨p0, p1, _, hc0, hc1, hfn, harg⟩
    obtain ⟨hd1, hd2⟩ := roExprNamesDepthOk_app heDep
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hsp1A : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (by simpa using hc0) (by omega) (by omega) hm' fun m1 hm1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hc1)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    rw [hsp1A] at hm2
    exact hJump (sp1 + 2#64) depth _ (rest ++ [.expr fn, .expr arg]) m2 (by omega) (by simp)
      (hsp1A2 ▸ pgStkItemsOk_replace_two (c1 := .expr fn) (c2 := .expr arg)
        hStk (by omega) hsplit hrLen ⟨hfn, hd1⟩ ⟨harg, hd2⟩)
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hch => by
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          pgScanItemsOk] at hch
        obtain ⟨hargS, hargC, hfnS, hfnC, hrest⟩ := hch
        exact ⟨⟨hMaskOk, hfnS, hargS⟩,
          fun x hx => (List.mem_append.mp hx).elim (hfnC x) (hargC x), hrest⟩)
      (by framecalc using hm2)
  | lam dL bi bnm ty bd | forallE dL bi bnm ty bd =>
    rcases heRo with ⟨_, p1, p2, _, _, hc1, hc2, _, _, hty, hbd⟩
    have ⟨hd1, hd2⟩ : roExprNamesDepthOk ty ∧ roExprNamesDepthOk bd := by
      first | exact roExprNamesDepthOk_lam heDep | exact roExprNamesDepthOk_forallE heDep
    first
    | refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    | refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    refine wp_sub_ult_jnz hsp1Le (fun _ => hFail0) (fun hcap3 => ?_)
    refine wp_cmp_eq_jnz (fun _ => hFail0) (fun hdNoOv => ?_)
    have h3n : (3 : BitVec 64).toNat = 3 := rfl
    have hsp1A1 : (sp1 + 1#64).toNat = sp1.toNat + 1 := by bv_omega
    have hsp1A2 : (sp1 + 2#64).toNat = sp1.toNat + 2 := by bv_omega
    have hsp1A3 : (sp1 + 3#64).toNat = sp1.toNat + 3 := by bv_omega
    have hdNext : (depth + 1#64).toNat = depth.toNat + 1 := by
      have hneMax : depth.toNat ≠ 0xFFFFFFFFFFFFFFFF := fun h =>
        hdNoOv (BitVec.eq_of_toNat_eq h)
      bv_omega
    refine pg_store_stk1 hGet (roCell64_off hc1) (by omega) (by omega) hm' fun m1 hm1 => ?_
    refine pg_store_imm_off (off := 1#64) (imm := 1#64)
      (by simp; omega) (by simp; omega) hm1 fun m2 hm2 => ?_
    refine pg_store_stk_off (off := 2#64) hGet (roCell64_off hc2)
      (by simp; omega) (by simp; omega) hm2 fun m3 hm3 => ?_
    rw [hsp1A1, hsp1A2] at hm3
    exact hJump (sp1 + 3#64) (depth + 1#64) _ (rest ++ [.expr ty, .popDepth, .expr bd]) m3
      (by omega) (by simp)
      (hsp1A3 ▸ pgStkItemsOk_replace_three (c1 := .expr ty) (c2 := .popDepth) (c3 := .expr bd)
        hStk (by omega) hsplit hrLen ⟨hty, hd1⟩ rfl ⟨hbd, hd2⟩)
      (pgScanInv_replace (hsplit ▸ hInv) ⟨[], by simp⟩ fun S _ hch => by
        rw [hdNext] at hch
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          pgScanItemsOk, Nat.add_sub_cancel] at hch
        obtain ⟨hbdS, hbdC, _, htyS, htyC, hrest⟩ := hch
        exact ⟨⟨hMaskOk, htyS, hbdS⟩,
          fun x hx => (List.mem_append.mp hx).elim (htyC x) (hbdC x), hrest⟩)
      (by framecalc using hm3)
  | letE _ _ _ _ _ _ | mdata _ _ | proj _ _ _ _ =>
    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          hkRest (by simp [pgExprTag]) (by simp [pgExprTag]) (by simp [pgExprTag]))))

/-- Factored single-level DFS step (`lv == 1` .. `return steps`) for `lk_ro_scan_expr_stk_wp`. -/
private theorem pg_scan_lvl_step_wp {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i64]} {X : XPost} {m_ro mC : Mem 64} {F : Mem 64 → Prop}
    {dataMask pairsPtr capPairs stNext lsp1 : BitVec 64}
    {wWC : List (BitVec 64)} {lvsC lRest initLvs : List RoLevelVal} {lvVal : RoLevelVal}
    {Jl : Cont [i64, i64]} {ok1 okP okZ okPm okPmM okS okSc okM okMc okI okIc}
    (hLvl1 : PgLvlStkOk m_ro wWC (lsp1.toNat + 1) lvsC)
    (hlSplit : lvsC = lRest ++ [lvVal]) (hlrLen : lRest.length = lsp1.toNat)
    (hwCL : capPairs.toNat ≤ wWC.length) (hwFit : wWC.length * 8 < 2 ^ 64)
    (hlsp1Le : lsp1.toNat ≤ capPairs.toNat)
    (hlvRo : RoLevel m_ro (wWC[lsp1.toNat]'(by have := hLvl1.1; omega)) lvVal)
    (hLImp : (∀ u ∈ lvsC, roLevelSafe ((dataMask &&& 0x0000080000000000#64) == 0#64) u) →
      ∀ u ∈ initLvs, roLevelSafe ((dataMask &&& 0x0000080000000000#64) == 0#64) u)
    (hmC : (Eq m_ro ⋆ array64 pairsPtr wWC ⋆ F) mC)
    (hFail : Q (stNext, ()) mC)
    (hCont : ∀ (lspN : BitVec 64) (wW' : List (BitVec 64)) (lvs' : List RoLevelVal) (m' : Mem 64),
      lspN.toNat ≤ capPairs.toNat → wW'.length = wWC.length →
      PgLvlStkOk m_ro wW' lspN.toNat lvs' →
      ((∀ u ∈ lvs', roLevelSafe ((dataMask &&& 0x0000080000000000#64) == 0#64) u) →
        ∀ u ∈ initLvs, roLevelSafe ((dataMask &&& 0x0000080000000000#64) == 0#64) u) →
      (Eq m_ro ⋆ array64 pairsPtr wW' ⋆ F) m' → Jl (stNext, lspN, ()) m') :
    let lv := wWC[lsp1.toNat]'(by have := hLvl1.1; omega)
    wp Γ Q X
      (.let_ (ts := [Ty.bool])
        { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool ok1,
          args := (Arg.var lv, Arg.imm 1, ()) } fun p1 =>
       .jnz (Arg.var p1.fst) (.jump Jl (Arg.var stNext, Arg.var lsp1, ()))
        (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var lv, ()) fun rp =>
         .let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okP,
            args := (Arg.var rp.fst, Arg.imm 0, ()) } fun pp =>
         .jnz (Arg.var pp.fst) (.ret (Arg.var stNext, ()))
          (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var lv, ()) fun lt =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okZ,
              args := (Arg.var lt.fst, Arg.imm 0, ()) } fun pz =>
           .jnz (Arg.var pz.fst) (.jump Jl (Arg.var stNext, Arg.var lsp1, ()))
            (.let_ (ts := [Ty.bool])
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okPm,
                args := (Arg.var lt.fst, Arg.imm 4, ()) } fun ppm =>
             .jnz (Arg.var ppm.fst)
               (.let_ (ts := [i64])
                 { sig := [i64, i64], code := OpCode.and i64,
                   args := (Arg.var dataMask, Arg.var 0x0000080000000000#64, ()) } fun pa =>
                .let_ (ts := [Ty.bool])
                 { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool okPmM,
                   args := (Arg.var pa.fst, Arg.imm 0, ()) } fun pm =>
                .jnz (Arg.var pm.fst) (.ret (Arg.var stNext, ()))
                  (.jump Jl (Arg.var stNext, Arg.var lsp1, ())))
              (.let_ (ts := [Ty.bool])
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okS,
                  args := (Arg.var lt.fst, Arg.imm 1, ()) } fun ps =>
               .jnz (Arg.var ps.fst)
                 (.let_ (ts := [Ty.bool])
                   { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool okSc,
                     args := (Arg.var lsp1, Arg.var capPairs, ()) } fun pc =>
                  .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.mul i64,
                       args := (Arg.var lsp1, Arg.imm 8, ()) } fun a0 =>
                    .let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
                    .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                      (Arg.var lv, Arg.imm 0, ()) fun v0 =>
                    .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var lsp1, Arg.imm 1, ()) } fun lN =>
                      .jump Jl (Arg.var stNext, Arg.var lN.fst, ()))))
                (.let_ (ts := [Ty.bool])
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okM,
                    args := (Arg.var lt.fst, Arg.imm 2, ()) } fun pmx =>
                 .jnz (Arg.var pmx.fst)
                   (.let_ (ts := [i64])
                     { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var capPairs, Arg.var lsp1, ()) } fun pd =>
                    .let_ (ts := [Ty.bool])
                     { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool okMc,
                       args := (Arg.var pd.fst, Arg.imm 2, ()) } fun pc =>
                    .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.mul i64,
                         args := (Arg.var lsp1, Arg.imm 8, ()) } fun a0 =>
                      .let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
                      .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                        (Arg.var lv, Arg.imm 0, ()) fun v0 =>
                      .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var lsp1, Arg.imm 1, ()) } fun b0 =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pairsPtr, Arg.var b1.fst, ()) } fun b2 =>
                        .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                          (Arg.var lv, Arg.imm 1, ()) fun v1 =>
                        .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                         (.let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var lsp1, Arg.imm 2, ()) } fun lN =>
                          .jump Jl (Arg.var stNext, Arg.var lN.fst, ())))))
                  (.let_ (ts := [Ty.bool])
                    { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okI,
                      args := (Arg.var lt.fst, Arg.imm 3, ()) } fun pimx =>
                   .jnz (Arg.var pimx.fst)
                     (.let_ (ts := [i64])
                       { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.var capPairs, Arg.var lsp1, ()) } fun pd =>
                      .let_ (ts := [Ty.bool])
                       { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool okIc,
                         args := (Arg.var pd.fst, Arg.imm 2, ()) } fun pc =>
                      .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
                       (.let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var lsp1, Arg.imm 8, ()) } fun a0 =>
                        .let_ (ts := [i64])
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
                        .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                          (Arg.var lv, Arg.imm 0, ()) fun v0 =>
                        .store (t := i64) (Arg.var v0.fst) (Arg.var a1.fst)
                         (.let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var lsp1, Arg.imm 1, ()) } fun b0 =>
                          .let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.mul i64,
                             args := (Arg.var b0.fst, Arg.imm 8, ()) } fun b1 =>
                          .let_ (ts := [i64])
                           { sig := [i64, i64], code := OpCode.add i64,
                             args := (Arg.var pairsPtr, Arg.var b1.fst, ()) } fun b2 =>
                          .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                            (Arg.var lv, Arg.imm 1, ()) fun v1 =>
                          .store (t := i64) (Arg.var v1.fst) (Arg.var b2.fst)
                           (.let_ (ts := [i64])
                             { sig := [i64, i64], code := OpCode.add i64,
                               args := (Arg.var lsp1, Arg.imm 2, ()) } fun lN =>
                            .jump Jl (Arg.var stNext, Arg.var lN.fst, ())))))
                    (.ret (Arg.var stNext, ()))))))))) mC := by
  have hmCRo : (Eq m_ro ⋆ (array64 pairsPtr wWC ⋆ F)) mC := by framecalc using hmC
  cases lvVal with
  | zero =>
    have hlv1 : wWC[lsp1.toNat]'(by have := hLvl1.1; omega) = 1#64 := hlvRo
    rw [hlv1]
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    exact hCont lsp1 wWC lRest mC hlsp1Le rfl (pgLvlStkOk_pop hLvl1 hlSplit hlrLen)
      (fun hr => hLImp fun u hu => by
        rw [hlSplit] at hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hr u h1
        · rcases List.mem_singleton.mp h2 with rfl; trivial) hmC
  | succ u =>
    rcases hlvRo with ⟨lHdr, uP, hlNe, hlEv, hlTag, hlcH, hlcU, huRo⟩
    have hlNe1 : wWC[lsp1.toNat]'(by have := hLvl1.1; omega) ≠ 1#64 :=
      fun h => by rw [h] at hlEv; cases hlEv
    refine wp_cmp_eq_jnz (fun h => absurd h hlNe1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hlNe, hlEv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hlNe hlEv hlcH hmCRo ?_; rw [hlTag]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))
    refine wp_cmp_uge_vv_jnz (fun _ => hFail) (fun hltCap => ?_)
    have hlsp1A : (lsp1 + 1#64).toNat = lsp1.toNat + 1 := by bv_omega
    refine pg_store_stk1 hGet (by simpa using hlcU) (by omega) hwFit hmC fun mC1 hmC1 => ?_
    exact hCont (lsp1 + 1#64) _ (lRest ++ [u]) mC1 (by omega) (by simp)
      (hlsp1A ▸ pgLvlStkOk_replace_one hLvl1 hlSplit hlrLen huRo)
      (fun hr => hLImp fun x hx => by
        rw [hlSplit] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hr x (List.mem_append_left _ h1)
        · rcases List.mem_singleton.mp h2 with rfl
          exact hr u (List.mem_append_right _ List.mem_cons_self)) hmC1
  | max u v | imax u v =>
    rcases hlvRo with ⟨lHdr, uP, vP, hlNe, hlEv, hlTag, hlcH, hlcU, hlcV, huRo, hvRo⟩
    have hlNe1 : wWC[lsp1.toNat]'(by have := hLvl1.1; omega) ≠ 1#64 :=
      fun h => by rw [h] at hlEv; cases hlEv
    refine wp_cmp_eq_jnz (fun h => absurd h hlNe1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hlNe, hlEv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hlNe hlEv hlcH hmCRo ?_; rw [hlTag]
    first
    | refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))))
    | refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)))))
    refine wp_sub_ult_jnz hlsp1Le (fun _ => hFail) (fun hcap2 => ?_)
    have h2n : (2 : BitVec 64).toNat = 2 := rfl
    have hlsp1A1 : (lsp1 + 1#64).toNat = lsp1.toNat + 1 := by bv_omega
    have hlsp1A2 : (lsp1 + 2#64).toNat = lsp1.toNat + 2 := by bv_omega
    refine pg_store_stk1 hGet (by simpa using hlcU) (by omega) hwFit hmC fun mC1 hmC1 => ?_
    refine pg_store_stk_off (off := 1#64) hGet (roCell64_off hlcV)
      (by simp; omega) (by simp; omega) hmC1 fun mC2 hmC2 => ?_
    rw [hlsp1A1] at hmC2
    exact hCont (lsp1 + 2#64) _ (lRest ++ [u, v]) mC2 (by omega) (by simp)
      (hlsp1A2 ▸ pgLvlStkOk_replace_two hLvl1 (by omega) hlSplit hlrLen huRo hvRo)
      (fun hr => hLImp fun x hx => by
        rw [hlSplit] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hr x (List.mem_append_left _ h1)
        · rcases List.mem_singleton.mp h2 with rfl
          exact ⟨hr u (List.mem_append_right _ List.mem_cons_self),
            hr v (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩) hmC2
  | param pnm =>
    rcases hlvRo with ⟨lHdr, nP, hlNe, hlEv, hlTag, hlcH, _, _⟩
    have hlNe1 : wWC[lsp1.toNat]'(by have := hLvl1.1; omega) ≠ 1#64 :=
      fun h => by rw [h] at hlEv; cases hlEv
    refine wp_cmp_eq_jnz (fun h => absurd h hlNe1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hlNe, hlEv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hlNe hlEv hlcH hmCRo ?_; rw [hlTag]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
    refine wp_and_ne0_jnz (fun _ => hFail) (fun hLp0 => ?_)
    have halT : ((dataMask &&& 0x0000080000000000#64) == 0#64) = true := by
      rw [beq_iff_eq]; exact hLp0
    exact hCont lsp1 wWC lRest mC hlsp1Le rfl (pgLvlStkOk_pop hLvl1 hlSplit hlrLen)
      (fun hr => hLImp fun x hx => by
        rw [hlSplit] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hr x h1
        · rcases List.mem_singleton.mp h2 with rfl; exact halT) hmC
  | mvar mnm =>
    rcases hlvRo with ⟨lHdr, nP, hlNe, hlEv, hlTag, hlcH, _, _⟩
    have hlNe1 : wWC[lsp1.toNat]'(by have := hLvl1.1; omega) ≠ 1#64 :=
      fun h => by rw [h] at hlEv; cases hlEv
    refine wp_cmp_eq_jnz (fun h => absurd h hlNe1) (fun _ => ?_)
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hlNe, hlEv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_obj_tag_ptr hTag hlNe hlEv hlcH hmCRo ?_; rw [hlTag]
    exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
      wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
        wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
          wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
            wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hFail)))))

/-- Factored `Const` level-list `cons` push step for `lk_ro_scan_expr_stk_wp`. -/
private theorem pg_scan_us_cons_wp {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {Q : Post [i64]} {X : XPost} {m_ro mU : Mem 64} {F : Mem 64 → Prop}
    {pairsPtr capPairs stNext lspU usC : BitVec 64}
    {wWU : List (BitVec 64)} {lvsU tlLvs : List RoLevelVal} {hdLv : RoLevelVal}
    {Ju : Cont [i64, i64, i64]} {okP okT okC}
    (hLvlU : PgLvlStkOk m_ro wWU lspU.toNat lvsU)
    (hwUL : capPairs.toNat ≤ wWU.length) (hwFit : wWU.length * 8 < 2 ^ 64)
    (hRemRo : RoListLevel m_ro usC (hdLv :: tlLvs))
    (hmU : (Eq m_ro ⋆ array64 pairsPtr wWU ⋆ F) mU)
    (hFail : Q (stNext, ()) mU)
    (hCont : ∀ (tlP : BitVec 64) (wW' : List (BitVec 64)) (m' : Mem 64),
      (lspU + 1#64).toNat ≤ capPairs.toNat → wW'.length = wWU.length →
      PgLvlStkOk m_ro wW' (lspU + 1#64).toNat (lvsU ++ [hdLv]) →
      RoListLevel m_ro tlP tlLvs →
      (Eq m_ro ⋆ array64 pairsPtr wW' ⋆ F) m' →
      Ju (stNext, lspU + 1#64, tlP, ()) m') :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var usC, ()) fun rp =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okP,
          args := (Arg.var rp.fst, Arg.imm 0, ()) } fun pp =>
       .jnz (Arg.var pp.fst) (.ret (Arg.var stNext, ()))
        (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var usC, ()) fun ut =>
         .let_ (ts := [Ty.bool])
          { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool okT,
            args := (Arg.var ut.fst, Arg.imm 1, ()) } fun pt =>
         .jnz (Arg.var pt.fst) (.ret (Arg.var stNext, ()))
          (.let_ (ts := [Ty.bool])
            { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool okC,
              args := (Arg.var lspU, Arg.var capPairs, ()) } fun pc =>
           .jnz (Arg.var pc.fst) (.ret (Arg.var stNext, ()))
            (.let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var lspU, Arg.imm 8, ()) } fun a0 =>
             .let_ (ts := [i64])
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pairsPtr, Arg.var a0.fst, ()) } fun a1 =>
             .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (Arg.var usC, Arg.imm 0, ()) fun hd =>
             .store (t := i64) (Arg.var hd.fst) (Arg.var a1.fst)
              (.let_ (ts := [i64])
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var lspU, Arg.imm 1, ()) } fun lN =>
               .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
                 (Arg.var usC, Arg.imm 1, ()) fun tl =>
               .jump Ju (Arg.var stNext, Arg.var lN.fst, Arg.var tl.fst, ())))))) mU := by
  rcases hRemRo with ⟨uHdr, hdP, tlP, huNe, huEv, huTag, hucH, hucHd, hucTl, hhdRo, htlRo⟩
  have hmURo : (Eq m_ro ⋆ (array64 pairsPtr wWU ⋆ F)) mU := by framecalc using hmU
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr huNe, huEv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine wp_call_ro_obj_tag_ptr hTag huNe huEv hucH hmURo ?_; rw [huTag]
  refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
  refine wp_cmp_uge_vv_jnz (fun _ => hFail) (fun hlspLt => ?_)
  have hlspUNext : (lspU + 1#64).toNat = lspU.toNat + 1 := by bv_omega
  refine pg_store_stk1 hGet (by simpa using hucHd) (by omega) hwFit hmU fun mU1 hmU1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off hucTl) (by framecalc using hmU1) ?_
  exact hCont tlP _ mU1 (by omega) (by simp)
    (hlspUNext ▸ pgLvlStkOk_push_one hLvlU (by omega) hhdRo) htlRo hmU1

private theorem pgExAppend {α : Type} {a b c : List α}
    (h1 : ∃ e1, b = a ++ e1) (h2 : ∃ e2, c = b ++ e2) : ∃ e, c = a ++ e := by
  rcases h1 with ⟨e1, rfl⟩; rcases h2 with ⟨e2, rfl⟩; exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

private theorem pgLvlStkOk_singleton {m_ro : Mem 64} {wW : List (BitVec 64)} {uPtr : BitVec 64}
    {u : RoLevelVal} (hw : 0 < wW.length) (hu : RoLevel m_ro uPtr u) :
    PgLvlStkOk m_ro (wW.set 0 uPtr) 1 [u] :=
  ⟨by simp; omega, rfl, fun k p x hk hp hx => by
    have hk0 : k = 0 := by omega
    subst hk0; rw [List.getElem?_set_self hw] at hp; cases Option.some.inj hp
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact hu⟩

public section

theorem lk_ro_scan_expr_stk_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hEData : Γ.Has "lk_ro_expr_data" lkRoExprDataSpec)
    (hEnq : Γ.Has "lk_ro_vis_enqueue" lkRoVisEnqueueSpec) :
    ∀ xs m Q X, lkRoScanExprStkSpec xs m Q X → Func.wp Γ lk_ro_scan_expr_stk.body xs m Q X := by
  dsimp [lk_ro_scan_expr_stk]
  rintro ⟨(scPtr : BitVec 64), (dataMask : BitVec 64), (steps0 : BitVec 64), ⟨⟩⟩ m Q X
    ⟨m_ro, exprStk, exprCap, exprSp0, visBuf, visCap, visLen0, maxSteps,
     pairsPtr, capPairs, wlMaxSteps, stkWs0, visWs0, wlWs0, stkExprs0, visNms0, R,
     hsL0, hs8, hvL0, hv8, hwL0, hw16, hst0Le, hStk0, hVis0, hm0, hQ⟩
  unfold Func.wp lk_ro_scan_expr_stk_body; dsimp only
  let Ffix : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆ cell64 (scPtr + 24#64) visBuf ⋆
    cell64 (scPtr + 32#64) visCap ⋆ cell64 (scPtr + 48#64) maxSteps ⋆
    cell64 (scPtr + 56#64) pairsPtr ⋆ cell64 (scPtr + 64#64) capPairs ⋆
    cell64 (scPtr + 72#64) wlMaxSteps ⋆ R
  have h64a : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
  have h72a : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
  have hPack : ∀ spC vlC sW vW wW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vlC ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap spC visBuf visCap vlC maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' := fun spC vlC sW vW wW m' hx => by
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
    rw [h64a, h72a]; dsimp only [Ffix] at hx; framecalc using hx
  unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm0; rw [h64a, h72a] at hm0
  have hFail0 : ∀ m1, (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
      cell64 (scPtr + 40#64) visLen0 ⋆ array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆
      array64 pairsPtr wlWs0 ⋆ Ffix) m1 → Q (steps0, ()) m1 := fun m1 hm1 =>
    hQ steps0 1#64 visLen0 stkWs0 visWs0 wlWs0 visNms0 m1 rfl rfl rfl (Nat.le_refl _)
      hst0Le hVis0 ⟨[], by simp⟩ (fun h => by cases h)
      (hPack 1#64 visLen0 stkWs0 visWs0 wlWs0 m1 hm1)
  sym =>
    fsteps_nogrp
    · tactic => rename_i m1 hm1; exact hFail0 m1 (by dsimp only [Ffix]; framecalc using hm1)
    · tactic => rename_i m1 hm1 _hc1; exact hFail0 m1 (by dsimp only [Ffix]; framecalc using hm1)
    · ftactic =>
        rename_i m1 hm1 _hc1
        have hcapPos : 0 < capPairs.toNat := by
          have hnz : capPairs ≠ 0#64 := by assumption
          have : capPairs.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h); omega
        have hm1' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) visLen0 ⋆
            array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆ array64 pairsPtr wlWs0 ⋆ Ffix) m1 := by
          dsimp only [Ffix]; framecalc using hm1
        let Inv : Tup Val [i64, i64, i64] → Mem 64 → Prop := fun (steps, sp, depth, ()) m' =>
          sp.toNat ≤ exprCap.toNat ∧ steps0.toNat ≤ steps.toNat ∧ steps.toNat ≤ maxSteps.toNat ∧
          ∃ (vl : BitVec 64) (sW vW wW : List (BitVec 64))
            (sI : List PgStkItem) (vN : List RoNameVal),
            sW.length = stkWs0.length ∧ vW.length = visWs0.length ∧ wW.length = wlWs0.length ∧
            PgStkItemsOk m_ro sW sp.toNat sI ∧ PgVisOk m_ro vW vl.toNat vN ∧
            (∃ extra, vN = visNms0 ++ extra) ∧ pgScanInv dataMask stkExprs0 depth.toNat sI vN ∧
            (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl ⋆
              array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m'
        refine wp_loop_inv Inv (fun (steps, _, _, ()) _ => maxSteps.toNat - steps.toNat)
          (fun J hJ => hJ (steps0, exprSp0, 0#64, ()) m1
            ⟨by have := hStk0.1; omega, Nat.le_refl _, hst0Le, visLen0, stkWs0, visWs0, wlWs0,
             stkExprs0.map .expr, visNms0, rfl, rfl, rfl, pgStkItemsOk_of_exprStkOk hStk0, hVis0,
             ⟨[], by simp⟩, (fun _ _ h => pgScanItemsOk_of_exprs h), hm1'⟩)
          (fun J (steps, sp, depth, ()) m' hInv ih => ?_)
        rcases hInv with
          ⟨hspLe, hstGe0, hstLe, vl, sW, vW, wW, sI, vN, hsL, hvL, hwL, hStk, hVis, hex, hScan, hm'⟩
        clear hm0 hm1 hm1' m1
        by_cases hsp0 : sp.toNat = 0
        · have hgtSp : (0#64 : BitVec 64).ult sp = false := by unfold BitVec.ult; simp [hsp0]
          have hnil : sI = [] := List.eq_nil_of_length_eq_zero (by have := hStk.2.1; omega)
          have hDone : ∀ e ∈ stkExprs0,
              roExprNodesSafe dataMask e ∧ ∀ nm ∈ roExprConsts e, nm ∈ vN :=
            hScan vN (fun _ hx => hx) (by rw [hnil]; trivial)
          have hm'Sp : (cell64 (scPtr + 16#64) 1#64 ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl ⋆
              array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
            framecalc using hm'
          sym =>
            fsteps
            tactic =>
              rename_i hm2
              exact hQ steps 0#64 vl sW vW wW vN _ hsL hvL hwL hstGe0 hstLe hVis hex
                (fun _ => hDone) (hPack 0#64 vl sW vW wW _ (by framecalc using hm2))
        have hgtSp : (0#64 : BitVec 64).ult sp = true := by unfold BitVec.ult; simp; omega
        by_cases hstGe : maxSteps.toNat ≤ steps.toNat
        · have hultSt : steps.ult maxSteps = false := by unfold BitVec.ult; simp [hstGe]
          sym =>
            fsteps
            tactic =>
              exact hQ steps 1#64 vl sW vW wW vN m' hsL hvL hwL hstGe0 hstLe hVis hex
                (fun h => by cases h) (hPack 1#64 vl sW vW wW m' hm')
        have hultSt : steps.ult maxSteps = true := by unfold BitVec.ult; simp; omega
        have hstNext : (steps + 1#64).toNat = steps.toNat + 1 := by have := maxSteps.isLt; bv_omega
        let sp1 := sp - 1#64
        have hsp1Nat : sp1.toNat = sp.toNat - 1 := by dsimp only [sp1]; bv_omega
        have hStk1 : PgStkItemsOk m_ro sW (sp1.toNat + 1) sI := by
          rwa [show sp1.toNat + 1 = sp.toNat by omega]
        obtain ⟨rest, itVal, hsplit, hrLen, hitProp⟩ := pgStkItemsOk_top hStk1
        have hFailGen : ∀ (stepsF vl' : BitVec 64) (vW' wW' : List (BitVec 64))
            (vN' : List RoNameVal) (m2 : Mem 64),
            steps0.toNat ≤ stepsF.toNat → stepsF.toNat ≤ maxSteps.toNat →
            vW'.length = vW.length → wW'.length = wW.length →
            PgVisOk m_ro vW' vl'.toNat vN' → (∃ extra, vN' = vN ++ extra) →
            (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl' ⋆
              array64 exprStk sW ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW' ⋆ Ffix) m2 →
            Q (stepsF, ()) m2 :=
          fun stepsF vl' vW' wW' vN' m2 hgeF hleF hvL' hwL' hVis' hex' hm2 =>
            hQ stepsF 1#64 vl' sW vW' wW' vN' m2 hsL (hvL'.trans hvL) (hwL'.trans hwL)
              hgeF hleF hVis' (pgExAppend hex hex') (fun h => by cases h)
              (hPack 1#64 vl' sW vW' wW' m2 hm2)
        have hFailHere : Q (steps + 1#64, ()) m' :=
          hFailGen (steps + 1#64) vl vW wW vN m' (by omega) (by omega)
            rfl rfl hVis ⟨[], by simp⟩ hm'
        have hm'Stk : (array64 exprStk sW ⋆ (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
            cell64 (scPtr + 40#64) vl ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
          framecalc using hm'
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ProofGateCoreProofs.wp_load_array64 (idx := sp1) (by omega) (by omega) hm'Stk ?_
          ftactic =>
            cases itVal with
            | popDepth =>
              have hpop1 : sW[sp1.toNat]'(by have := hStk1.1; omega) = 1#64 := hitProp
              rw [hpop1]
              refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
              by_cases hd0 : depth = 0#64
              · subst hd0; exact wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)
              · refine wp_cmp_eq_jnz (fun h => absurd h hd0) (fun _ => ?_)
                have hdPos : 0 < depth.toNat := by
                  have hnz : depth.toNat ≠ 0 := fun h => hd0 (BitVec.eq_of_toNat_eq h); omega
                have hdSub : (depth - 1#64).toNat = depth.toNat - 1 := by bv_omega
                exact ih (steps + 1#64, sp1, depth - 1#64, ()) m' (by dsimp only; omega)
                  ⟨by omega, by omega, by omega, vl, sW, vW, wW, rest, vN,
                    hsL, hvL, hwL, pgStkItemsOk_pop hStk1 hsplit hrLen, hVis, hex,
                    hdSub ▸ pgScanInv_popDepth hdPos (hsplit ▸ hScan), hm'⟩
            | expr eVal =>
              obtain ⟨heRo, heDep⟩ := hitProp
              obtain ⟨numObjs, htagLe11, heHdr⟩ := pgExpr_hdr_props heRo
              have ⟨hdrE, heNe, heEv, heTag, _, hcEH, _⟩ := heHdr
              have heNe1 : sW[sp1.toNat]'(by have := hStk1.1; omega) ≠ 1#64 :=
                fun h1 => by rw [h1] at heEv; cases heEv
              have hm'Ro : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl ⋆
                  array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
                framecalc using hm'
              refine wp_cmp_eq_jnz (fun h => absurd h heNe1) (fun _ => ?_)
              sym =>
                ftactic =>
                  apply wp_call_ro_is_ptr hIsPtr
                  simp only [Arg.val, bne_iff_ne.mpr heNe, heEv, beq_self_eq_true, Bool.and_self,
                    ↓reduceIte]
                fsteps_nogrp
                ftactic =>
                  refine wp_call_ro_obj_tag_ptr hTag heNe heEv hcEH hm'Ro ?_; rw [heTag]
                ftactic =>
                  have h11 : (11 : BitVec 32).toNat = 11 := rfl
                  refine wp_cmp_ugt_jnz (fun hgt => by dsimp only at hgt; omega) (fun _ => ?_)
                  refine wp_call_ro_expr_data hEData heHdr hm'Ro ?_
                  refine wp_and_ne0_jnz (fun _ => hFailHere) (fun hMaskOk => ?_)
                  have hLeafStep : ∀ (steps' vl' : BitVec 64) (vW' wW' : List (BitVec 64))
                      (vN' : List RoNameVal) (m2 : Mem 64),
                      steps.toNat < steps'.toNat → steps'.toNat ≤ maxSteps.toNat →
                      vW'.length = vW.length → wW'.length = wW.length →
                      PgVisOk m_ro vW' vl'.toNat vN' → (∃ extra, vN' = vN ++ extra) →
                      (∀ (S : List RoNameVal), (∀ nm ∈ vN', nm ∈ S) →
                        roExprNodesSafeAt dataMask depth.toNat eVal ∧
                        ∀ nm ∈ roExprConsts eVal, nm ∈ S) →
                      (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl' ⋆
                        array64 exprStk sW ⋆ array64 visBuf vW' ⋆ array64 pairsPtr wW' ⋆ Ffix) m2 →
                      J (steps', sp1, depth, ()) m2 :=
                    fun steps' vl' vW' wW' vN' m2 hstInc' hstLe' hvL' hwL' hVis' hex' hok hm2 =>
                      ih (steps', sp1, depth, ()) m2 (by dsimp only; omega)
                        ⟨by omega, by omega, hstLe', vl', sW, vW', wW', rest, vN',
                         hsL, hvL'.trans hvL, hwL'.trans hwL, pgStkItemsOk_pop hStk1 hsplit hrLen,
                         hVis', pgExAppend hex hex', pgScanInv_pop (hsplit ▸ hScan) hex' hok, hm2⟩
                  by_cases h0 : pgExprTag eVal = 0#32
                  · rw [h0]; refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
                    cases eVal with
                    | bvar dB idx =>
                      rcases heRo with ⟨pIdx, _, hcIdx, hnatIdx⟩
                      refine wp_call_ro_ctor_get hGet (by simpa using hcIdx) hm'Ro ?_
                      sym =>
                        fsteps_nogrp
                        · tactic => exact hFailHere
                        · tactic => exact hFailHere
                        · tactic =>
                            have hne0 : (pIdx &&& 1#64) ≠ 0#64 := by assumption
                            have hidxEq : idx = (pIdx >>> (1 : BitVec 64)).toNat := by
                              rcases hnatIdx with ⟨_, heq⟩ | ⟨_, _, _, _, _, _, h0a, _⟩
                              · exact heq
                              · exact absurd h0a hne0
                            have hltNat : idx < depth.toNat := by
                              rw [hidxEq]; exact Nat.lt_of_not_ge (by assumption)
                            exact hLeafStep (steps + 1#64) vl vW wW vN m' (by omega) (by omega)
                              rfl rfl hVis ⟨[], by simp⟩
                              (fun _ _ => ⟨⟨hMaskOk, hltNat⟩, fun _ h => nomatch h⟩) hm'
                    | _ => simp [pgExprTag] at h0
                  refine wp_cmp_eq_jnz (fun h => absurd h h0) (fun _ => ?_)
                  by_cases h9 : pgExprTag eVal = 9#32
                  · rw [h9]
                    refine wp_cmp_eq_jnz (fun _ =>
                      hLeafStep (steps + 1#64) vl vW wW vN m' (by omega) (by omega) rfl rfl
                        hVis ⟨[], by simp⟩ (fun _ _ => ?_) hm')
                      (fun h => absurd rfl h)
                    cases eVal <;> simp [pgExprTag] at h9; exact ⟨hMaskOk, fun _ h => nomatch h⟩
                  refine wp_cmp_eq_jnz (fun h => absurd h h9) (fun _ => ?_)
                  by_cases h1 : pgExprTag eVal = 1#32
                  · rw [h1]; exact wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)
                  refine wp_cmp_eq_jnz (fun h => absurd h h1) (fun _ => ?_)
                  by_cases h2 : pgExprTag eVal = 2#32
                  · rw [h2]; exact wp_cmp_eq_jnz (fun _ => hFailHere) (fun h => absurd rfl h)
                  refine wp_cmp_eq_jnz (fun h => absurd h h2) (fun _ => ?_)
                  by_cases h34 : pgExprTag eVal = 3#32 ∨ pgExprTag eVal = 4#32
                  · let allowLP : Bool := (dataMask &&& 0x0000080000000000#64) == 0#64
                    refine wp_join_group (fun () mJ => mJ = m')
                      (fun _ () mJ hmJ => by
                        subst mJ
                        refine wp_join_group
                          (fun (stL, lspL, ()) mL =>
                            steps.toNat < stL.toNat ∧ stL.toNat ≤ maxSteps.toNat ∧
                            lspL.toNat ≤ capPairs.toNat ∧
                            ∃ vlL vW1 wW1 vN1 initLvs,
                              vW1.length = vW.length ∧ wW1.length = wW.length ∧
                              PgVisOk m_ro vW1 vlL.toNat vN1 ∧ (∃ extra, vN1 = vN ++ extra) ∧
                              PgLvlStkOk m_ro wW1 lspL.toNat initLvs ∧
                              (∀ (S : List RoNameVal), (∀ nm ∈ vN1, nm ∈ S) →
                                (∀ u ∈ initLvs, roLevelSafe allowLP u) →
                                roExprNodesSafeAt dataMask depth.toNat eVal ∧
                                ∀ nm ∈ roExprConsts eVal, nm ∈ S) ∧
                              (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                cell64 (scPtr + 40#64) vlL ⋆ array64 exprStk sW ⋆
                                array64 visBuf vW1 ⋆ array64 pairsPtr wW1 ⋆ Ffix) mL)
                          (fun _ (stepsL, lsp0, ()) mL
                            ⟨hstLgt, hstLle, hlsp0Le, vlL, vW1, wW1, vN1, initLvs,
                             hv1L, hw1L, hVis1, hex1, hLvl0, hFin, hmL⟩ => by
                            let InvL : Tup Val [i64, i64] → Mem 64 → Prop :=
                              fun (stC, lspC, ()) mC =>
                                lspC.toNat ≤ capPairs.toNat ∧ steps.toNat < stC.toNat ∧
                                stC.toNat ≤ maxSteps.toNat ∧
                                ∃ (wWC : List (BitVec 64)) (lvsC : List RoLevelVal),
                                  wWC.length = wW.length ∧ PgLvlStkOk m_ro wWC lspC.toNat lvsC ∧
                                  ((∀ u ∈ lvsC, roLevelSafe allowLP u) →
                                    ∀ u ∈ initLvs, roLevelSafe allowLP u) ∧
                                  (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                    cell64 (scPtr + 40#64) vlL ⋆ array64 exprStk sW ⋆
                                    array64 visBuf vW1 ⋆ array64 pairsPtr wWC ⋆ Ffix) mC
                            refine wp_loop_inv InvL
                              (fun (stC, _, ()) _ => maxSteps.toNat - stC.toNat)
                              (fun Jl hJl => hJl (stepsL, lsp0, ()) mL
                                ⟨hlsp0Le, hstLgt, hstLle, wW1, initLvs, hw1L, hLvl0, id, hmL⟩)
                              (fun Jl (stC, lspC, ()) mC hInvL ihL => ?_)
                            rcases hInvL with
                              ⟨hlspLe, hstCgt, hstCle, wWC, lvsC, hwCL, hLvlC, hLImp, hmC⟩
                            by_cases hlsp0 : lspC.toNat = 0
                            · refine wp_cmp_ugt_jnz (fun h => by dsimp only at h; omega)
                                (fun _ => ?_)
                              have hnilL : lvsC = [] :=
                                List.eq_nil_of_length_eq_zero (by have := hLvlC.2.1; omega)
                              have hAllSafe : ∀ u ∈ initLvs, roLevelSafe allowLP u :=
                                hLImp (by rw [hnilL]; intro _ h; nomatch h)
                              exact hLeafStep stC vlL vW1 wWC vN1 mC hstCgt hstCle hv1L hwCL
                                hVis1 hex1 (fun S hsub => hFin S hsub hAllSafe) hmC
                            have hlspPos : 0 < lspC.toNat := by omega
                            refine wp_cmp_ugt_jnz (fun _ => ?_) (fun h => by
                              dsimp only at h; have : (0 : BitVec 64).toNat = 0 := rfl; omega)
                            refine wp_cmp_uge_vv_jnz
                              (fun _ => hFailGen stC vlL vW1 wWC vN1 mC (by omega) hstCle hv1L
                                hwCL hVis1 hex1 hmC) (fun hstClt => ?_)
                            dsimp only at hstClt
                            have hstCNext : (stC + 1#64).toNat = stC.toNat + 1 := by
                              have := maxSteps.isLt; bv_omega
                            let lsp1 := lspC - 1#64
                            have hlsp1Nat : lsp1.toNat = lspC.toNat - 1 := by
                              dsimp only [lsp1]; bv_omega
                            have hLvl1 : PgLvlStkOk m_ro wWC (lsp1.toNat + 1) lvsC := by
                              rwa [show lsp1.toNat + 1 = lspC.toNat by omega]
                            obtain ⟨lRest, lvVal, hlSplit, hlrLen, hlvRo⟩ := pgLvlStkOk_top hLvl1
                            have hmCStk : (array64 pairsPtr wWC ⋆ (Eq m_ro ⋆
                                cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vlL ⋆
                                array64 exprStk sW ⋆ array64 visBuf vW1 ⋆ Ffix)) mC := by
                              framecalc using hmC
                            have hFailL1 : Q (stC + 1#64, ()) mC :=
                              hFailGen (stC + 1#64) vlL vW1 wWC vN1 mC (by omega) (by omega) hv1L
                                hwCL hVis1 hex1 hmC
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ProofGateCoreProofs.wp_load_array64 (idx := lsp1)
                                  (by omega) (by omega) hmCStk ?_
                              ftactic =>
                                refine pg_scan_lvl_step_wp
                                  (F := cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vlL ⋆
                                    array64 exprStk sW ⋆ array64 visBuf vW1 ⋆ Ffix)
                                  hIsPtr hTag hGet hLvl1 hlSplit hlrLen (by omega) (by omega)
                                  (by omega) hlvRo hLImp (by framecalc using hmC) hFailL1
                                  (fun lspN wW' lvs' m' hlspN hwW' hLvl' hLImp' hm' =>
                                    ihL (stC + 1#64, lspN, ()) m' (by dsimp only; omega)
                                      ⟨hlspN, by omega, by omega, wW', lvs', hwW'.trans hwCL,
                                       hLvl', hLImp', by framecalc using hm'⟩))
                          (fun _ hJsc => ?_)
                        cases eVal with
                        | sort dS u =>
                          rcases heRo with ⟨uPtr, _, hcU, huRo⟩
                          refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
                          have hmW : (array64 pairsPtr wW ⋆
                              (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                array64 visBuf vW ⋆ Ffix)) m' := by framecalc using hm'
                          refine wp_call_ro_ctor_get hGet (by simpa using hcU)
                            (by framecalc using hm') ?_
                          have ⟨hok0, hmW1⟩ := store_array64 (i := 0) uPtr (by omega) hmW
                          have haddr0 : pairsPtr + (0 : BitVec 64) * (8 : BitVec 64) =
                              pairsPtr + BitVec.ofNat 64 (8 * 0) := by bv_omega
                          refine ⟨by dsimp only [Arg.val, lift2]; rw [haddr0]; exact hok0, ?_⟩
                          dsimp only [Arg.val, lift2]; rw [haddr0]
                          exact hJsc (steps + 1#64, 1#64, ()) _
                            ⟨by omega, by omega, by bv_omega, vl, vW, wW.set 0 uPtr, vN, [u],
                             rfl, by simp, hVis, ⟨[], by simp⟩,
                             pgLvlStkOk_singleton (by omega) huRo,
                             (fun _ _ hu =>
                               ⟨⟨hMaskOk, hu u List.mem_cons_self⟩, fun _ hm => nomatch hm⟩),
                             by framecalc using hmW1⟩
                        | const dC nm us =>
                          rcases heRo with ⟨nmPtr, usPtr, _, hcNm, hcUs, hnmRo, husRo⟩
                          have hnmDep : nm.depth ≤ 64 := heDep nm List.mem_cons_self
                          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                          change wp Γ Q X (.call (rs := [i64]) "lk_ro_ctor_get"
                            (as := [i64, i32]) (bs := [i64]) (Arg.var _, Arg.imm 0, ()) _) m'
                          refine wp_call_ro_ctor_get hGet (by simpa using hcNm) hm'Ro ?_
                          refine wp_call_ro_vis_enqueue (visCap := Arg.var visCap)
                            (visLenOutPtr := Arg.var (scPtr + 40#64))
                            (F := cell64 (scPtr + 16#64) 1#64 ⋆ array64 exprStk sW ⋆
                              array64 pairsPtr wW ⋆ Ffix)
                            hEnq (by dsimp only [Arg.val]; omega) hv8 hVis hnmRo hnmDep
                            (by dsimp only [Arg.val]; framecalc using hm') ?_
                          intro r vW1 vl1 vN1 m2 hvL1 hr01 hVis1 hex1 hnmMem hm2
                          dsimp only [Arg.val] at hm2
                          rcases hr01 with rfl | rfl
                          · exact wp_cmp_eq_jnz
                              (fun _ => hFailGen (steps + 1#64) vl1 vW1 wW vN1 m2 (by omega)
                                (by omega) hvL1 rfl hVis1 hex1 (by framecalc using hm2))
                              (fun h => absurd rfl h)
                          · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                            refine wp_call_ro_ctor_get hGet (roCell64_off hcUs)
                              (by framecalc using hm2) ?_
                            let InvU : Tup Val [i64, i64, i64] → Mem 64 → Prop :=
                              fun (stU, lspU, usC, ()) mU =>
                                lspU.toNat ≤ capPairs.toNat ∧ steps.toNat < stU.toNat ∧
                                stU.toNat ≤ maxSteps.toNat ∧
                                ∃ (wWU : List (BitVec 64)) (lvsU remUs : List RoLevelVal),
                                  wWU.length = wW.length ∧ PgLvlStkOk m_ro wWU lspU.toNat lvsU ∧
                                  RoListLevel m_ro usC remUs ∧
                                  (∀ u ∈ us, u ∈ lvsU ∨ u ∈ remUs) ∧
                                  (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆
                                    cell64 (scPtr + 40#64) vl1 ⋆ array64 exprStk sW ⋆
                                    array64 visBuf vW1 ⋆ array64 pairsPtr wWU ⋆ Ffix) mU
                            refine wp_loop_inv InvU
                              (fun (stU, _, _, ()) _ => maxSteps.toNat - stU.toNat)
                              (fun Ju hJu => hJu (steps + 1#64, 0#64, usPtr, ()) m2
                                ⟨Nat.zero_le _, by omega, by omega, wW, [], us, rfl,
                                 ⟨Nat.zero_le _, rfl, fun _ _ _ hk => absurd hk (by simp)⟩,
                                 husRo, (fun _ hu => Or.inr hu), by framecalc using hm2⟩)
                              (fun Ju (stU, lspU, usC, ()) mU hInvU ihU => ?_)
                            rcases hInvU with
                              ⟨hlspU, hstUgt, hstUle, wWU, lvsU, remUs, hwUL, hLvlU, hRemRo,
                               hUsMem, hmU⟩
                            cases remUs with
                            | nil =>
                              have hus1 : usC = 1#64 := hRemRo; rw [hus1]
                              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                              exact hJsc (stU, lspU, ()) mU
                                ⟨hstUgt, hstUle, hlspU, vl1, vW1, wWU, vN1, lvsU,
                                 hvL1, hwUL, hVis1, hex1, hLvlU,
                                 (fun S hsub hlvSafe =>
                                   ⟨⟨hMaskOk, fun u hu => by
                                      rcases hUsMem u hu with h1 | h2
                                      · exact hlvSafe u h1
                                      · nomatch h2⟩,
                                    fun y hy => by
                                      rcases List.mem_singleton.mp hy with rfl
                                      exact hsub _ (hnmMem rfl)⟩), hmU⟩
                            | cons hdLv tlLvs =>
                              have huNe1 : usC ≠ 1#64 := by
                                rcases hRemRo with ⟨_, _, _, _, huEv, _, _, _, _, _, _⟩
                                exact fun h => by rw [h] at huEv; cases huEv
                              refine wp_cmp_ne_jnz (fun _ => ?_) (fun h => absurd h huNe1)
                              refine wp_cmp_uge_vv_jnz
                                (fun _ => hFailGen stU vl1 vW1 wWU vN1 mU (by omega) hstUle
                                  hvL1 hwUL hVis1 hex1 hmU) (fun hstUlt => ?_)
                              dsimp only at hstUlt
                              have hstUNext : (stU + 1#64).toNat = stU.toNat + 1 := by
                                have := maxSteps.isLt; bv_omega
                              refine pg_scan_us_cons_wp
                                (F := cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl1 ⋆
                                  array64 exprStk sW ⋆ array64 visBuf vW1 ⋆ Ffix)
                                hIsPtr hTag hGet hLvlU (by rw [hwUL, hwL, hwL0]; omega)
                                (by rw [hwUL, hwL, hwL0]; omega) hRemRo
                                (by framecalc using hmU)
                                (hFailGen (stU + 1#64) vl1 vW1 wWU vN1 mU (by omega) (by omega)
                                  hvL1 hwUL hVis1 hex1 hmU)
                                (fun tlP wW' mU1 hlspN hwW' hLvl' htlRo hmU1 =>
                                  ihU (stU + 1#64, lspU + 1#64, tlP, ()) mU1
                                    (by dsimp only; omega)
                                    ⟨hlspN, by omega, by omega, wW', lvsU ++ [hdLv], tlLvs,
                                     hwW'.trans hwUL, hLvl', htlRo,
                                     (fun u hu => by
                                       rcases hUsMem u hu with h1 | h2
                                       · exact Or.inl (List.mem_append_left _ h1)
                                       · rcases List.mem_cons.mp h2 with rfl | ht
                                         · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
                                         · exact Or.inr ht),
                                     by framecalc using hmU1⟩)
                        | _ => rcases h34 with h | h <;> simp [pgExprTag] at h)
                      (fun _ hJor => by
                        rcases h34 with h3 | h4
                        · rw [h3]
                          exact wp_cmp_eq_jnz (fun _ => hJor () m' rfl) (fun h => absurd rfl h)
                        · rw [h4]; exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
                            wp_cmp_eq_jnz (fun _ => hJor () m' rfl) (fun h => absurd rfl h)))
                  have ⟨h3, h4⟩ : pgExprTag eVal ≠ 3#32 ∧ pgExprTag eVal ≠ 4#32 :=
                    ⟨fun h => h34 (.inl h), fun h => h34 (.inr h)⟩
                  refine wp_join_group (fun () _ => False) (fun _ () _ hf => False.elim hf)
                    (fun _ _ =>
                      wp_cmp_eq_jnz (fun h => absurd h h3) (fun _ =>
                        wp_cmp_eq_jnz (fun h => absurd h h4) (fun _ =>
                          pg_scan_nonleaf_wp
                            (F := cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) vl ⋆
                              array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)
                            hGet hStk1 hScan hsplit hrLen heRo heDep hMaskOk
                            (by omega) hs8 (by dsimp only [sp1] at hsp1Nat; bv_omega)
                            ⟨h0, h1, h2, h3, h4, h9⟩ (by framecalc using hm') hFailHere
                            (fun spN depthN sW' sI' mN hspN hsW' hStkN hScanN hmN =>
                              ih (steps + 1#64, spN, depthN, ()) mN (by dsimp only; omega)
                                ⟨hspN, by omega, by omega, vl, sW', vW, wW, sI', vN,
                                 hsW'.trans hsL, hvL, hwL, hStkN, hVis, hex, hScanN,
                                 by framecalc using hmN⟩)
                            (fun h5 h6 h7 =>
                              pg_scan_nonleaf_tail_wp
                                (F := cell64 (scPtr + 16#64) 1#64 ⋆ array64 pairsPtr wW ⋆ Ffix)
                                hGet hEnq hStk1 hVis hScan hsplit hrLen heRo heDep hMaskOk
                                (by omega) hs8 (by omega) hv8
                                (by dsimp only [sp1] at hsp1Nat; bv_omega)
                                ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9⟩ (by framecalc using hm')
                                (fun vl' vW' vN' m2 hvL' hVis' hex' hm2 =>
                                  hFailGen (steps + 1#64) vl' vW' wW vN' m2 (by omega) (by omega)
                                    hvL' rfl hVis' hex' (by framecalc using hm2))
                                (fun spN depthN vl' sW' vW' sI' vN' mN hspN hsW' hvW' hStkN hVisN
                                    hexN hScanN hmN =>
                                  ih (steps + 1#64, spN, depthN, ()) mN (by dsimp only; omega)
                                    ⟨hspN, by omega, by omega, vl', sW', vW', wW, sI', vN',
                                     hsW'.trans hsL, hvW'.trans hvL, hwL, hStkN, hVisN,
                                     pgExAppend hex hexN, hScanN, by framecalc using hmN⟩)))))

end

/-! ## 2. Transitive `<= std3` BFS Closure Proof (`lk_ro_check_expr_std3_wp`) -/

private def pgBfsNodeOk (pe : RoProofEnv) (visNms : List RoNameVal) (nm : RoNameVal) : Prop :=
  ∃ ci,
    roEnvFindPure pe.base nm = some ci ∧
    roConstInfoIsSafeDecl ci (pe.quotKind nm) = true ∧
    (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) ∧
    (∀ cv qk, ci = .quotInfo cv qk → roNameIsStdQuotPure nm = true) ∧
    ((∀ cv qk, ci ≠ .quotInfo cv qk) → roNameIsStdQuotPure nm = false) ∧
    (∀ nm' ∈ roConstInfoDeclNames ci, nm' ∈ visNms) ∧
    (∀ e ∈ roProofEnvDeclExprs pe nm ci,
      roExprNodesSafe (roDeclDataMask ci) e ∧ ∀ nm' ∈ roExprConsts e, nm' ∈ visNms)

private theorem pgBfsNodeOk_append {pe : RoProofEnv} {visNms extra : List RoNameVal}
    {nm : RoNameVal} (h : pgBfsNodeOk pe visNms nm) :
    pgBfsNodeOk pe (visNms ++ extra) nm := by
  rcases h with ⟨ci, hfind, hsafe, hax, hqt, hnq, hdn, hde⟩
  exact ⟨ci, hfind, hsafe, hax, hqt, hnq,
    fun nm' h => List.mem_append_left _ (hdn nm' h),
    fun e he => ⟨(hde e he).1, fun nm' h => List.mem_append_left _ ((hde e he).2 nm' h)⟩⟩

private theorem pgBfs_finish {pe : RoProofEnv} {proofVal : RoExprVal} {visNms : List RoNameVal}
    (hProofSafe : roExprNodesSafe lkNoFVarMVarLParamMask proofVal)
    (hProofConsts : ∀ nm ∈ roExprConsts proofVal, nm ∈ visNms)
    (hAll : ∀ nm ∈ visNms, pgBfsNodeOk pe visNms nm) :
    RoExprClosedStd3 pe proofVal := by
  have hReachMem : ∀ a b, RoConstReach pe a b → a ∈ visNms → b ∈ visNms := by
    intro a b hr
    induction hr with
    | refl _ => exact id
    | step hstep _ ih =>
      intro ha
      rcases hstep with ⟨ci, hfind, hdep⟩
      obtain ⟨ci', hfind', _, _, _, _, hdn, hde⟩ := hAll _ ha
      rw [hfind] at hfind'; cases Option.some.inj hfind'
      rcases hdep with hnm | ⟨e, he, hb⟩
      · exact ih (hdn _ hnm)
      · exact ih ((hde e he).2 _ hb)
  refine ⟨hProofSafe, fun nm hreach => ?_⟩
  rcases hreach with ⟨nm0, hnm0, hr⟩
  have hnmVis : nm ∈ visNms := hReachMem nm0 nm hr (hProofConsts nm0 hnm0)
  obtain ⟨ci, hfind, hsafe, hax, hqt, hnq, _, hde⟩ := hAll nm hnmVis
  exact ⟨ci, hfind, hsafe, hax, hqt, hnq, fun e he => (hde e he).1⟩

private theorem roNameIsStdQuotPure_false_of_std3 {nm : RoNameVal}
    (h : roNameIsStd3AxiomPure nm = true) : roNameIsStdQuotPure nm = false := by
  cases nm with
  | anon | num _ _ _ => simp [roNameIsStd3AxiomPure] at h
  | str pre s _ =>
    cases pre with
    | anon =>
      simp only [roNameIsStd3AxiomPure, beq_iff_eq] at h; subst h; rfl
    | num _ _ _ => simp [roNameIsStd3AxiomPure] at h
    | str pre2 p _ =>
      cases pre2 with
      | anon =>
        simp only [roNameIsStd3AxiomPure, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      | str _ _ _ | num _ _ _ => simp [roNameIsStd3AxiomPure] at h

private theorem pg_bfs_anti_spoof_wp {Γ : Env}
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    {Q : Post [i32]} {X : XPost} {m_ro m1 : Mem 64} {F : Mem 64 → Prop}
    {ciPtr nmPtr : BitVec 64} {ci : RoConstInfoVal} {nm : RoNameVal}
    {k : Expr Val Cont [i32]} {okAx okStd3 okQt okStdQ okNq}
    (hciRo : RoConstInfo m_ro ciPtr ci) (hnmRo : RoName m_ro nmPtr nm)
    (hm1 : (Eq m_ro ⋆ F) m1) (hFail : Q (0#32, ()) m1)
    (hk : (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) →
      (∀ cv qk, ci = .quotInfo cv qk → roNameIsStdQuotPure nm = true) →
      ((∀ cv qk, ci ≠ .quotInfo cv qk) → roNameIsStdQuotPure nm = false) →
      wp Γ Q X k m1) :
    wp Γ Q X
      (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var ciPtr, ()) fun pTag =>
       .group
         (fun (_Js : Tup Cont [[]]) =>
           Blocks.cons (ts := []) (fun (_ : Tup Val []) => k) Blocks.nil)
         (fun Js =>
           .let_ (ts := [Ty.bool])
            { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okAx,
              args := (Arg.var pTag.fst, Arg.imm 0, ()) } fun qAx =>
           .jnz (Arg.var qAx.fst)
             (.call "lk_ro_name_is_std3_axiom" (as := [i64]) (bs := [i32])
               (Arg.var nmPtr, ()) fun pStd =>
              .let_ (ts := [Ty.bool])
               { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okStd3,
                 args := (Arg.var pStd.fst, Arg.imm 0, ()) } fun qStd =>
              .jnz (Arg.var qStd.fst) (.ret (Arg.imm 0, ())) (.jump Js.fst PUnit.unit))
             (.group
               (fun (_Js1 : Tup Cont [[]]) =>
                 Blocks.cons (ts := []) (fun (_ : Tup Val []) => .jump Js.fst PUnit.unit)
                   Blocks.nil)
               (fun Js1 =>
                 .let_ (ts := [Ty.bool])
                  { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okQt,
                    args := (Arg.var pTag.fst, Arg.imm 4, ()) } fun qQt =>
                 .jnz (Arg.var qQt.fst)
                   (.call "lk_ro_name_is_std_quot" (as := [i64]) (bs := [i32])
                     (Arg.var nmPtr, ()) fun pQ =>
                    .let_ (ts := [Ty.bool])
                     { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okStdQ,
                       args := (Arg.var pQ.fst, Arg.imm 0, ()) } fun qQ =>
                    .jnz (Arg.var qQ.fst) (.ret (Arg.imm 0, ())) (.jump Js1.fst PUnit.unit))
                   (.call "lk_ro_name_is_std_quot" (as := [i64]) (bs := [i32])
                     (Arg.var nmPtr, ()) fun pNq =>
                    .let_ (ts := [Ty.bool])
                     { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool okNq,
                       args := (Arg.var pNq.fst, Arg.imm 0, ()) } fun qNq =>
                    .jnz (Arg.var qNq.fst) (.ret (Arg.imm 0, ())) (.jump Js1.fst PUnit.unit))))))
      m1 := by
  obtain ⟨hdrCi, _, _, _, hciNe, hciEv, _, _, _, _, hcCiH, _, _, _, htagCi⟩ :=
    roConstInfo_tag_cval hciRo
  refine wp_call_ro_obj_tag_ptr hTag hciNe hciEv hcCiH hm1 ?_
  refine wp_join_group
    (fun () mJ => mJ = m1 ∧
      (∀ cv isU, ci = .axInfo cv isU → roNameIsStd3AxiomPure nm = true) ∧
      (∀ cv qk, ci = .quotInfo cv qk → roNameIsStdQuotPure nm = true) ∧
      ((∀ cv qk, ci ≠ .quotInfo cv qk) → roNameIsStdQuotPure nm = false))
    (fun _ () mJ ⟨hmJ, haxOk, hqtOk, hnqOk⟩ => by subst hmJ; exact hk haxOk hqtOk hnqOk)
    (fun _ hJ => ?_)
  cases ci with
  | axInfo cv isU =>
    rw [htagCi.1]
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_call_ro_name_is_std3_axiom hStd3 hnmRo hm1 ?_
    cases haxNm : roNameIsStd3AxiomPure nm with
    | false => exact wp_cmp_eq_jnz (fun _ => hFail) (fun h => absurd rfl h)
    | true =>
      exact wp_cmp_eq_jnz (fun h => by cases h)
        (fun _ => hJ () m1 ⟨rfl, (fun _ _ _ => haxNm), (fun _ _ h => by cases h),
          (fun _ => roNameIsStdQuotPure_false_of_std3 haxNm)⟩)
  | quotInfo cv qk =>
    rw [htagCi.1]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_join_group
      (fun () mJ => mJ = m1 ∧ roNameIsStdQuotPure nm = true)
      (fun _ () mJ ⟨hmJ, hqNm⟩ => by
        subst mJ; exact hJ () m1 ⟨rfl, (fun _ _ h => by cases h), (fun _ _ _ => hqNm),
          (fun h => absurd rfl (h cv qk))⟩)
      (fun _ hJ1 => ?_)
    refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
    refine wp_call_ro_name_is_std_quot hStdQ hnmRo hm1 ?_
    cases hqNm : roNameIsStdQuotPure nm with
    | false => exact wp_cmp_eq_jnz (fun _ => hFail) (fun h => absurd rfl h)
    | true =>
      exact wp_cmp_eq_jnz (fun h => by cases h) (fun _ => hJ1 () m1 ⟨rfl, hqNm⟩)
  | defnInfo _ _ _ _ _ | thmInfo _ | opaqueInfo _
  | inductInfo _ _ _ _ _ _ _ _ _ | ctorInfo _ _ _ _ _ _ | recInfo _ _ _ _ _ _ _ _ _ =>
    rw [htagCi.1]
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_join_group (fun () mJ => mJ = m1 ∧ roNameIsStdQuotPure nm = false)
      (fun _ () mJ ⟨hmJ, hnq⟩ => by
        subst mJ
        exact hJ () m1 ⟨rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ => hnq)⟩)
      (fun _ hJ1 => ?_)
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    refine wp_call_ro_name_is_std_quot hStdQ hnmRo hm1 ?_
    cases hqNm : roNameIsStdQuotPure nm with
    | true => exact wp_cmp_ne_jnz (fun _ => hFail) (fun h => by cases h)
    | false => exact wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => hJ1 () m1 ⟨rfl, hqNm⟩)

/-- Factored `push_cinfo_exprs` + `dmask` + `scan_expr_stk` tail of the BFS loop body. -/
private theorem pg_bfs_push_and_scan_wp {Γ : Env}
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec)
    {Q : Post [i32]} {X : XPost} {m_ro mB : Mem 64} {R : Mem 64 → Prop}
    {pe : RoProofEnv} {nm : RoNameVal} {ci : RoConstInfoVal}
    {scPtr exprStk exprCap visBuf visCap maxSteps pairsPtr capPairs wlMaxSteps spC vl2 ciPtr
      stepsNext visHeadNext : BitVec 64}
    {sW vW2 wW1 : List (BitVec 64)} {vN2 : List RoNameVal}
    {J : Cont [i64, i64]} {okPush okLp okSp}
    (hciRo : RoConstInfo m_ro ciPtr ci)
    (hdepExprs : ∀ e ∈ roProofEnvDeclExprs pe nm ci, roExprNamesDepthOk e)
    (hthm : ∀ cv, ci = .thmInfo cv →
      ∃ val, pe.thmVal nm = some val ∧
        ∀ p, RoConstInfo m_ro p (.thmInfo cv) → RoThmValAt m_ro p val)
    (hsL : sW.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hv2L : vW2.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hw1L : wW1.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hstLe : stepsNext.toNat ≤ maxSteps.toNat)
    (hVis2 : PgVisOk m_ro vW2 vl2.toNat vN2)
    (hmB : (Eq m_ro ⋆
      proofGateScratchMem scPtr exprStk exprCap spC visBuf visCap vl2 maxSteps
        pairsPtr capPairs wlMaxSteps sW vW2 wW1 ⋆ R) mB)
    (hFail : ∀ sp' vl' sW' vW' wW' mX,
      sW'.length = sW.length → vW'.length = vW2.length → wW'.length = wW1.length →
      (Eq m_ro ⋆
        proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
          pairsPtr capPairs wlMaxSteps sW' vW' wW' ⋆ R) mX →
      Q (0#32, ()) mX)
    (hCont : ∀ steps2 sp3 vl3 sW3 vW3 wW3 vN3 mE,
      stepsNext.toNat ≤ steps2.toNat → steps2.toNat ≤ maxSteps.toNat →
      sW3.length = sW.length → vW3.length = vW2.length → wW3.length = wW1.length →
      PgVisOk m_ro vW3 vl3.toNat vN3 → (∃ extra, vN3 = vN2 ++ extra) →
      (∀ e ∈ roProofEnvDeclExprs pe nm ci,
        roExprNodesSafe (roDeclDataMask ci) e ∧ ∀ nm' ∈ roExprConsts e, nm' ∈ vN3) →
      (Eq m_ro ⋆
        proofGateScratchMem scPtr exprStk exprCap sp3 visBuf visCap vl3 maxSteps
          pairsPtr capPairs wlMaxSteps sW3 vW3 wW3 ⋆ R) mE →
      J (steps2, visHeadNext, ()) mE) :
    wp Γ Q X
      (.let_ (ts := [i64])
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp0 =>
       .store (t := i64) (Arg.imm 0) (Arg.var psp0.fst)
       (.let_ (ts := [i64])
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp1 =>
        .call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
          (Arg.var ciPtr, Arg.var exprStk, Arg.var exprCap, Arg.var psp1.fst, ()) fun prP =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool okPush,
           args := (Arg.var prP.fst, Arg.imm 0, ()) } fun qP =>
        .jnz (Arg.var qP.fst) (.ret (Arg.imm 0, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ciPtr, Arg.imm 0, ()) fun pv =>
         .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var pv.fst, Arg.imm 0, ()) fun pcv =>
         .group
           (fun (_Js : Tup Cont [[i64]]) =>
             Blocks.cons (ts := [i64])
               (fun (dm : Tup Val [i64]) =>
                 .call "lk_ro_scan_expr_stk" (as := [i64, i64, i64]) (bs := [i64])
                   (Arg.var scPtr, Arg.var dm.fst, Arg.var stepsNext, ()) fun pst =>
                 .let_ (ts := [i64])
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var scPtr, Arg.imm 16, ()) } fun psp2 =>
                 .load i64 (Arg.var psp2.fst) fun sp3 =>
                 .let_ (ts := [Ty.bool])
                  { sig := [i64, i64], code := OpCode.cmp .ne i64 Ty.bool okSp,
                    args := (Arg.var sp3, Arg.imm 0, ()) } fun qSp =>
                 .jnz (Arg.var qSp.fst) (.ret (Arg.imm 0, ()))
                   (.jump J (Arg.var pst.fst, Arg.var visHeadNext, ())))
               Blocks.nil)
           (fun Js =>
             .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
               (Arg.var pcv.fst, Arg.imm 1, ()) fun plp =>
             .let_ (ts := [Ty.bool])
              { sig := [i64, i64], code := OpCode.cmp .eq i64 Ty.bool okLp,
                args := (Arg.var plp.fst, Arg.imm 1, ()) } fun qLp =>
             .jnz (Arg.var qLp.fst)
               (.jump Js.fst (Arg.imm 0x00000F0000000000, ()))
               (.jump Js.fst (Arg.imm 0x0000070000000000, ())))))) mB := by
  let Frest : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
    cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
    cell64 (scPtr + 48#64) maxSteps ⋆
    worklistMem (scPtr + 56#64) pairsPtr capPairs wlMaxSteps wW1 ⋆ R
  have hUnpack : ∀ sp' vl' sW' vW' mX,
      (Eq m_ro ⋆
        proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
          pairsPtr capPairs wlMaxSteps sW' vW' wW1 ⋆ R) mX →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ Frest) mX := by
    intro sp' vl' sW' vW' mX hx
    unfold proofGateScratchMem proofGateScratchHdrMem at hx; dsimp only [Frest]; framecalc using hx
  have hPack : ∀ sp' vl' sW' vW' mX,
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW' ⋆ array64 visBuf vW' ⋆ Frest) mX →
      (Eq m_ro ⋆
        proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
          pairsPtr capPairs wlMaxSteps sW' vW' wW1 ⋆ R) mX := by
    intro sp' vl' sW' vW' mX hx
    unfold proofGateScratchMem proofGateScratchHdrMem; dsimp only [Frest] at hx; framecalc using hx
  have hmB' := hUnpack spC vl2 sW vW2 mB hmB
  have hmBSp : (cell64 (scPtr + 16#64) spC ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl2 ⋆
      array64 exprStk sW ⋆ array64 visBuf vW2 ⋆ Frest)) mB := by framecalc using hmB'
  change wp Γ Q X (.store (t := i64) (Arg.imm 0) (Arg.var (scPtr + 16#64)) _) mB
  refine wp_store_cell64 hmBSp fun mC hmC => ?_
  change wp Γ Q X (.call "lk_ro_push_cinfo_exprs" (as := [i64, i64, i64, i64]) (bs := [i32])
    (Arg.var ciPtr, Arg.var exprStk, Arg.var exprCap, Arg.var (scPtr + 16#64), ()) _) mC
  apply wp_call_of_spec; apply hPushCi
  dsimp only [lkRoPushCinfoExprsSpec, vals, Arg.val]
  refine ⟨m_ro, ci, pe.thmVal nm, sW, 0#64,
    (cell64 (scPtr + 40#64) vl2 ⋆ array64 visBuf vW2 ⋆ Frest), hciRo,
    fun cv hciT => by
      subst hciT; obtain ⟨val, hopt, hall⟩ := hthm cv rfl; exact ⟨val, hopt, hall ciPtr hciRo⟩,
    hsL, hs8, Nat.zero_le _, by framecalc using hmC, ?_⟩
  intro rP sW2 sp2 mD hs2L hrP01 hrPOk hmD
  rcases hrP01 with rfl | rfl
  · exact wp_cmp_eq_jnz
      (fun _ => hFail sp2 vl2 sW2 vW2 wW1 mD hs2L rfl rfl
        (hPack _ _ _ _ _ (by framecalc using hmD)))
      (fun h => absurd rfl h)
  · obtain ⟨hsp2Eq, hsp2Le, _, hpushedP⟩ := hrPOk rfl
    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
    obtain ⟨hdrCi, v, cvP, cv, _, _, _, _, _, _, _, hcv, hcvP, hcvRep, htagCi⟩ :=
      roConstInfo_tag_cval hciRo
    rcases hcvRep with ⟨_, lpPtr, _, _, _, _, hclp, _, _, hLp, _⟩
    have hDmaskEq : roDeclDataMask ci =
        if cv.levelParams.isEmpty then lkNoFVarMVarLParamMask else lkNoFVarMVarMask := by
      cases ci <;> rcases htagCi with ⟨_, rfl⟩ <;> rfl
    have hmDRo : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) sp2 ⋆ cell64 (scPtr + 40#64) vl2 ⋆
        array64 exprStk sW2 ⋆ array64 visBuf vW2 ⋆ Frest)) mD := by framecalc using hmD
    refine wp_call_ro_ctor_get hGet (by simpa using hcv) hmDRo ?_
    refine wp_call_ro_ctor_get hGet (by simpa using hcvP) hmDRo ?_
    refine wp_join_group (fun (dm, ()) mJ => mJ = mD ∧ dm = roDeclDataMask ci)
      (fun _ (dm, ()) mJ ⟨hmJ, hdm⟩ => ?_) (fun _ hJ => ?_)
    · subst mJ; subst hdm
      have hStk2 : PgExprStkOk m_ro sW2 sp2.toNat (roProofEnvDeclExprs pe nm ci) := by
        refine ⟨by omega, by simp [hsp2Eq, roProofEnvDeclExprs], fun k p ex hk hp hex' => ?_⟩
        have hp' : sW2[(0#64 : BitVec 64).toNat + k]? = some p := by simpa using hp
        exact ⟨hpushedP k p ex hp' hex', hdepExprs ex (List.mem_of_getElem? hex')⟩
      have hmDMem := hPack sp2 vl2 sW2 vW2 mD (by framecalc using hmD)
      apply wp_call_of_spec; apply hScan
      dsimp only [lkRoScanExprStkSpec, vals, Arg.val]
      refine ⟨m_ro, exprStk, exprCap, sp2, visBuf, visCap, vl2, maxSteps,
        pairsPtr, capPairs, wlMaxSteps, sW2, vW2, wW1,
        roProofEnvDeclExprs pe nm ci, vN2, R,
        by omega, hs8, hv2L, hv8, hw1L, hw16, hstLe, hStk2, hVis2, hmDMem, ?_⟩
      intro steps2 sp3 vl3 sW3 vW3 wW3 vN3 mE hs3L hv3L hw3L hst2Ge hst2Le hVis3 hex3 hScan3 hmE
      have hmESp : (cell64 (scPtr + 16#64) sp3 ⋆ (Eq m_ro ⋆
          cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
          cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
          cell64 (scPtr + 40#64) vl3 ⋆ cell64 (scPtr + 48#64) maxSteps ⋆
          worklistMem (scPtr + 56#64) pairsPtr capPairs wlMaxSteps wW3 ⋆
          array64 exprStk sW3 ⋆ array64 visBuf vW3 ⋆ R)) mE := by
        unfold proofGateScratchMem proofGateScratchHdrMem at hmE; framecalc using hmE
      change wp Γ Q X (.load i64 (Arg.var (scPtr + 16#64)) _) mE
      refine wp_load_cell64 hmESp ?_
      refine wp_cmp_ne_jnz
        (fun _ => hFail sp3 vl3 sW3 vW3 wW3 mE (hs3L.trans hs2L) hv3L hw3L hmE)
        (fun hsp3Zero => ?_)
      exact hCont steps2 sp3 vl3 sW3 vW3 wW3 vN3 mE hst2Ge hst2Le (hs3L.trans hs2L) hv3L hw3L
        hVis3 hex3 (hScan3 hsp3Zero) hmE
    · refine wp_call_ro_ctor_get hGet (roCell64_off hclp) hmDRo ?_
      cases hlp : cv.levelParams with
      | nil =>
        rw [hlp] at hLp
        have hlp1 : lpPtr = 1#64 := hLp; subst hlp1
        refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
        exact hJ (lkNoFVarMVarLParamMask, ()) mD ⟨rfl, by rw [hDmaskEq, hlp]; rfl⟩
      | cons _ _ =>
        rw [hlp] at hLp
        rcases hLp with ⟨_, _, _, _, hlpEv, _⟩
        have hlpNe1 : lpPtr ≠ 1#64 := fun h => by rw [h] at hlpEv; cases hlpEv
        refine wp_cmp_eq_jnz (fun h => absurd h hlpNe1) (fun _ => ?_)
        exact hJ (lkNoFVarMVarMask, ()) mD ⟨rfl, by rw [hDmaskEq, hlp]; rfl⟩

public section

theorem lk_ro_check_expr_std3_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec) :
    ∀ xs m Q X, lkRoCheckExprStd3Spec xs m Q X →
      Func.wp Γ lk_ro_check_expr_std3.body xs m Q X := by
  dsimp [lk_ro_check_expr_std3]
  rintro ⟨env, proofPtr, scPtr, ⟨⟩⟩ m Q X
    ⟨m_ro, pe, proofVal, exprStk, exprCap, exprSp, visBuf, visCap, visLen0, maxSteps,
     pairsPtr, capPairs, wlMaxSteps, stkWs0, visWs0, wlWs0, R,
     hpe, hproofRo, hproofDep, hscNe, hstkL, hstk8, hvisL, hvis8, hwlL, hwl16, hm, hQ⟩
  unfold Func.wp lk_ro_check_expr_std3_body; dsimp only
  have henvPtr : env ≠ 0#64 ∧ (env &&& 1#64) = 0#64 := by
    rcases hpe.1 with ⟨_, _, _, _, hne, hev, _⟩; exact ⟨hne, hev⟩
  have hproofPtr : proofPtr ≠ 0#64 ∧ (proofPtr &&& 1#64) = 0#64 := by
    obtain ⟨_, _, _, hne, hev, _⟩ := pgExpr_hdr_props hproofRo; exact ⟨hne, hev⟩
  have hRet0 : ∀ sp' vl' sW vW wW m',
      sW.length = stkWs0.length → vW.length = visWs0.length → wW.length = wlWs0.length →
      (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' → Q (0#32, ()) m' :=
    fun sp' vl' sW vW wW m' hs hv hw hm' =>
      hQ 0#32 sp' vl' sW vW wW m' hs hv hw (Or.inl rfl) (fun h => by cases h) hm'
  let Fwl : Mem 64 → Prop :=
    cell64 (scPtr + 56#64) pairsPtr ⋆ cell64 (scPtr + 64#64) capPairs ⋆
    cell64 (scPtr + 72#64) wlMaxSteps ⋆ R
  let Ffix : Mem 64 → Prop :=
    cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
    cell64 (scPtr + 24#64) visBuf ⋆ cell64 (scPtr + 32#64) visCap ⋆
    cell64 (scPtr + 48#64) maxSteps ⋆ Fwl
  have hFpack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps
        pairsPtr capPairs wlMaxSteps sW vW wW ⋆ R) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem
    have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
    have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
    rw [h64, h72]; dsimp only [Ffix, Fwl] at hx; sep_ac hx
  have hHdrPack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' →
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ (array64 pairsPtr wW ⋆ Fwl)) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchHdrMem; dsimp only [Ffix] at hx; sep_ac hx
  have hHdrUnpack : ∀ sp' vl' sW vW wW m',
      (Eq m_ro ⋆
        proofGateScratchHdrMem scPtr exprStk exprCap sp' visBuf visCap vl' maxSteps ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ (array64 pairsPtr wW ⋆ Fwl)) m' →
      (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
        array64 exprStk sW ⋆ array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix) m' := by
    intro sp' vl' sW vW wW m' hx
    unfold proofGateScratchHdrMem at hx; dsimp only [Ffix]; sep_ac hx
  have hmU : (Eq m_ro ⋆ (cell64 scPtr exprStk ⋆ cell64 (scPtr + 8#64) exprCap ⋆
      cell64 (scPtr + 16#64) exprSp ⋆ cell64 (scPtr + 24#64) visBuf ⋆
      cell64 (scPtr + 32#64) visCap ⋆ cell64 (scPtr + 40#64) visLen0 ⋆
      cell64 (scPtr + 48#64) maxSteps ⋆ cell64 (scPtr + 56#64) pairsPtr ⋆
      cell64 (scPtr + 64#64) capPairs ⋆ cell64 (scPtr + 72#64) wlMaxSteps ⋆
      array64 pairsPtr wlWs0 ⋆ array64 exprStk stkWs0 ⋆ array64 visBuf visWs0 ⋆ R)) m := by
    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm
    have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
    have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
    rw [h64, h72] at hm; sep_ac hm
  sym =>
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr henvPtr.1, henvPtr.2, beq_self_eq_true, Bool.and_self,
        ↓reduceIte]
    fsteps_nogrp
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
    · ftactic =>
        have hexCapPos : 0 < exprCap.toNat := by bv_omega
        have hcap64 : 64 ≤ capPairs.toNat := by bv_omega
        sym =>
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hproofPtr.1, hproofPtr.2, beq_self_eq_true,
              Bool.and_self, ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_pg_expr_is_ground hGround hproofRo hmU ?_
          ftactic =>
            cases hgnd : exprDataIsGround proofVal.data with
            | false =>
              sym =>
                fsteps
                tactic => exact hRet0 exprSp visLen0 stkWs0 visWs0 wlWs0 m rfl rfl rfl hm
            | true =>
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i m1 pk1 hpk1 hpk1L hm1 m2 hm2 m3 hm3
                  rw [hpk1] at hm3
                  have hm3' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) 1#64 ⋆ cell64 (scPtr + 40#64) 0#64 ⋆
                      array64 exprStk (stkWs0.set 0 proofPtr) ⋆ array64 visBuf visWs0 ⋆
                      array64 pairsPtr wlWs0 ⋆ Ffix) m3 := by
                    dsimp only [Ffix, Fwl]; sep_ac hm3
                  have hInitStk : PgExprStkOk m_ro (stkWs0.set 0 proofPtr) 1 [proofVal] :=
                    ⟨by simp; omega, rfl, fun k p e hk hp he => by
                      have hk0 : k = 0 := by omega
                      subst hk0
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he
                      rw [List.getElem?_set_self (by omega)] at hp; cases Option.some.inj hp
                      exact ⟨hproofRo, hproofDep⟩⟩
                  have hInitVis : PgVisOk m_ro visWs0 0 [] :=
                    ⟨Nat.zero_le _, rfl, fun _ _ _ hk => absurd hk (by simp)⟩
                  apply wp_call_of_spec; apply hScan
                  dsimp only [lkRoScanExprStkSpec, vals, Arg.val]
                  refine ⟨m_ro, exprStk, exprCap, 1#64, visBuf, visCap, 0#64, maxSteps,
                    pairsPtr, capPairs, wlMaxSteps, stkWs0.set 0 proofPtr, visWs0, wlWs0,
                    [proofVal], [], R,
                    by simp [hstkL], hstk8, hvisL, hvis8, hwlL, hwl16, Nat.zero_le _,
                    hInitStk, hInitVis, hFpack 1#64 0#64 _ _ _ m3 hm3', ?_⟩
                  intro steps1 sp1 vl1 sW1 vW1 wW1 vN1 m4 hs1L hv1L hw1L _ hst1Le hVis1 _ hScan1 hm4
                  have hm4' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp1 ⋆ cell64 (scPtr + 40#64) vl1 ⋆
                      array64 exprStk sW1 ⋆ array64 visBuf vW1 ⋆
                      array64 pairsPtr wW1 ⋆ Ffix) m4 := by
                    unfold proofGateScratchMem proofGateScratchHdrMem worklistMem at hm4
                    have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by bv_omega
                    have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by bv_omega
                    rw [h64, h72] at hm4; dsimp only [Ffix, Fwl]; framecalc using hm4
                  have hs1L' : sW1.length = stkWs0.length := by simpa using hs1L
                  have hm4Sp : (cell64 (scPtr + 16#64) sp1 ⋆ (Eq m_ro ⋆ cell64 (scPtr + 40#64) vl1 ⋆
                      array64 exprStk sW1 ⋆ array64 visBuf vW1 ⋆
                      array64 pairsPtr wW1 ⋆ Ffix)) m4 := by framecalc using hm4'
                  sym =>
                    fsteps_nogrp
                    ftactic => refine wp_load_cell64 hm4Sp ?_
                    ftactic =>
                      by_cases hsp1Ne : sp1 ≠ 0#64
                      · sym =>
                          fsteps
                          tactic =>
                            exact hRet0 sp1 vl1 sW1 vW1 wW1 m4 hs1L' hv1L hw1L
                              (hFpack sp1 vl1 sW1 vW1 wW1 m4 hm4')
                      have hsp1Zero : sp1 = 0#64 := Classical.not_not.mp hsp1Ne
                      subst hsp1Zero
                      obtain ⟨hProofSafe, hProofConsts⟩ :=
                        hScan1 rfl proofVal List.mem_cons_self
                      clear hm hmU hm1 hpk1 hpk1L pk1 m1 hm2 m2 hm3 hm3' m3 hm4 hm4Sp
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          let Inv : Tup Val [i64, i64] → Mem 64 → Prop :=
                            fun (steps, visHead, ()) m' =>
                              steps.toNat ≤ maxSteps.toNat ∧
                              ∃ (spC vl : BitVec 64) (sW vW wW : List (BitVec 64))
                                (vN : List RoNameVal),
                                visHead.toNat ≤ vl.toNat ∧
                                sW.length = stkWs0.length ∧ vW.length = visWs0.length ∧
                                wW.length = wlWs0.length ∧
                                PgVisOk m_ro vW vl.toNat vN ∧
                                (∀ nm ∈ roExprConsts proofVal, nm ∈ vN) ∧
                                (∀ (k : Nat) (nm : RoNameVal),
                                  k < visHead.toNat → vN[k]? = some nm → pgBfsNodeOk pe vN nm) ∧
                                (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vl ⋆
                                  array64 exprStk sW ⋆ array64 visBuf vW ⋆
                                  array64 pairsPtr wW ⋆ Ffix) m'
                          refine wp_loop_inv Inv
                            (fun (steps, _, ()) _ => maxSteps.toNat - steps.toNat)
                            (fun J hJ => ?_) (fun J (steps, visHead, ()) m' hInv ih => ?_)
                          · exact hJ (steps1, 0#64, ()) m4
                              ⟨hst1Le, 0#64, vl1, sW1, vW1, wW1, vN1, Nat.zero_le _, hs1L',
                               hv1L, hw1L, hVis1, hProofConsts, (fun _ _ hk => absurd hk (by simp)),
                               hm4'⟩
                          rcases hInv with
                            ⟨hstLe, spC, vl, sW, vW, wW, vN, hvhLe, hsL, hvL, hwL, hVis,
                             hPrfC, hDone, hm'⟩
                          clear hm4' m4 hVis1 hProofConsts
                          have hFailB : ∀ sp' vl' sW' vW' wW' mX,
                              sW'.length = stkWs0.length → vW'.length = visWs0.length →
                              wW'.length = wlWs0.length →
                              (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp' ⋆ cell64 (scPtr + 40#64) vl' ⋆
                                array64 exprStk sW' ⋆ array64 visBuf vW' ⋆
                                array64 pairsPtr wW' ⋆ Ffix) mX → Q (0#32, ()) mX :=
                            fun sp' vl' sW' vW' wW' mX h1 h2 h3 hmX =>
                              hRet0 sp' vl' sW' vW' wW' mX h1 h2 h3
                                (hFpack sp' vl' sW' vW' wW' mX hmX)
                          have hm'Vl : (cell64 (scPtr + 40#64) vl ⋆ (Eq m_ro ⋆
                              cell64 (scPtr + 16#64) spC ⋆ array64 exprStk sW ⋆
                              array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by sep_ac hm'
                          sym =>
                            fsteps_nogrp
                            ftactic => refine wp_load_cell64 hm'Vl ?_
                            ftactic =>
                              by_cases hvhGe : vl.toNat ≤ visHead.toNat
                              · have hultVh : visHead.ult vl = false := by
                                  unfold BitVec.ult; simp; omega
                                have hAllDone : ∀ nm ∈ vN, pgBfsNodeOk pe vN nm := by
                                  intro nm hnm
                                  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hnm
                                  exact hDone k nm (by have := hVis.2.1; omega)
                                    (by rw [List.getElem?_eq_getElem hk, hget])
                                have hClosed : RoExprClosedStd3 pe proofVal :=
                                  pgBfs_finish hProofSafe hPrfC hAllDone
                                have hm'Sp : (cell64 (scPtr + 16#64) spC ⋆ (Eq m_ro ⋆
                                    cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                    array64 visBuf vW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
                                  sep_ac hm'
                                sym =>
                                  fsteps
                                  tactic =>
                                    rename_i hmF
                                    exact hQ 1#32 0#64 vl sW vW wW _ hsL hvL hwL (Or.inr rfl)
                                      (fun _ => ⟨hgnd, hClosed⟩)
                                      (hFpack 0#64 vl sW vW wW _ (by sep_ac hmF))
                              have hvhLt : visHead.toNat < vl.toNat := by omega
                              have hultVh : visHead.ult vl = true := by
                                unfold BitVec.ult; simp; omega
                              by_cases hstGe : maxSteps.toNat ≤ steps.toNat
                              · have hultSt : steps.ult maxSteps = false := by
                                  unfold BitVec.ult; simp [hstGe]
                                sym =>
                                  fsteps
                                  tactic => exact hFailB spC vl sW vW wW m' hsL hvL hwL hm'
                              have hstLt : steps.toNat < maxSteps.toNat := by omega
                              have hultSt : steps.ult maxSteps = true := by
                                unfold BitVec.ult; simp; omega
                              have hstInc : (steps + 1#64).toNat = steps.toNat + 1 := by
                                have := maxSteps.isLt; bv_omega
                              have hstInc' : (steps + (1 : BitVec 64)).toNat = steps.toNat + 1 :=
                                hstInc
                              have hvhInc : (visHead + 1#64).toNat = visHead.toNat + 1 := by
                                have := vl.isLt; bv_omega
                              have hvhVis : visHead.toNat < vW.length := by
                                have := hVis.1; omega
                              have hvhNms : visHead.toNat < vN.length := by
                                have := hVis.2.1; omega
                              let nmPtr := vW[visHead.toNat]'hvhVis
                              let nm := vN[visHead.toNat]'hvhNms
                              obtain ⟨hnmRo, hnmDep⟩ :=
                                hVis.2.2 visHead.toNat nmPtr nm hvhLt
                                  (List.getElem?_eq_getElem hvhVis)
                                  (List.getElem?_eq_getElem hvhNms)
                              have hm'Vis : (array64 visBuf vW ⋆ (Eq m_ro ⋆
                                  cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vl ⋆
                                  array64 exprStk sW ⋆ array64 pairsPtr wW ⋆ Ffix)) m' := by
                                sep_ac hm'
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine ProofGateCoreProofs.wp_load_array64 (idx := visHead)
                                    hvhVis (by omega) hm'Vis ?_
                                fsteps_nogrp
                                ftactic =>
                                  have hsplitW : array64 pairsPtr wW =
                                      (array64 pairsPtr (wW.take 64) ⋆
                                        array64 (pairsPtr + BitVec.ofNat 64 (8 * 64))
                                          (wW.drop 64)) :=
                                    array64_split_at (by omega)
                                  have hmW : (Eq m_ro ⋆ array64 pairsPtr (wW.take 64) ⋆
                                      (array64 (pairsPtr + BitVec.ofNat 64 (8 * 64)) (wW.drop 64) ⋆
                                        cell64 (scPtr + 16#64) spC ⋆ cell64 (scPtr + 40#64) vl ⋆
                                        array64 exprStk sW ⋆ array64 visBuf vW ⋆ Ffix)) m' := by
                                    rw [hsplitW] at hm'; sep_ac hm'
                                  apply wp_call_of_spec; apply hEnvFind
                                  dsimp only [lkRoEnvFindSpec, vals, Arg.val]
                                  refine ⟨m_ro, pe.base, nm, wW.take 64, _, hpe.1, hnmRo, hnmDep,
                                    by rw [List.length_take_of_le (by omega)]; rfl,
                                    by rw [List.length_take_of_le (by omega)]; decide, hmW, ?_⟩
                                  intro ciPtr pathWs1 mA hp1L hciFind hmA
                                  let wW1 := pathWs1 ++ wW.drop 64
                                  have hw1L : wW1.length = wlWs0.length := by
                                    simp [wW1, hp1L]; omega
                                  have hmA' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) spC ⋆
                                      cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                      array64 visBuf vW ⋆ array64 pairsPtr wW1 ⋆ Ffix) mA := by
                                    rw [array64_append, hp1L, List.length_take_of_le (by omega)]
                                    sep_ac hmA
                                  have hFailA : Q (0#32, ()) mA :=
                                    hFailB spC vl sW vW wW1 mA hsL hvL hw1L hmA'
                                  refine wp_cmp_eq_jnz (fun _ => hFailA) (fun hci0 => ?_)
                                  obtain ⟨ci, hfindEq, hciRo⟩ := hciFind hci0
                                  obtain ⟨⟨hdepNames, hdepExprs⟩, hciExtra⟩ := hpe.2 nm ci hfindEq
                                  have hmARo : (Eq m_ro ⋆ (cell64 (scPtr + 16#64) spC ⋆
                                      cell64 (scPtr + 40#64) vl ⋆ array64 exprStk sW ⋆
                                      array64 visBuf vW ⋆ array64 pairsPtr wW1 ⋆ Ffix)) mA := by
                                    sep_ac hmA'
                                  apply wp_call_of_spec; apply hSafeDecl
                                  dsimp only [lkRoCinfoIsSafeDeclSpec, vals, Arg.val]
                                  refine ⟨m_ro, ci, pe.quotKind nm, _, hciRo,
                                    fun cv qk0 hciQ => by
                                      subst hciQ
                                      obtain ⟨qk, hqopt, rfl, _⟩ := hciExtra
                                      exact hqopt,
                                    hmARo, ?_⟩
                                  cases hsafe : roConstInfoIsSafeDecl ci (pe.quotKind nm) with
                                  | false =>
                                    exact wp_cmp_eq_jnz (fun _ => hFailA) (fun h => absurd rfl h)
                                  | true =>
                                    refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                                    refine pg_bfs_anti_spoof_wp hTag hStd3 hStdQ hciRo hnmRo
                                      hmARo hFailA fun haxOk hqtOk hnqOk => ?_
                                    change wp Γ Q X (.call (rs := [i32]) "lk_ro_enqueue_cinfo_names"
                                      (as := [i64, i64, i64, i64]) (bs := [i32])
                                      (Arg.var ciPtr, Arg.var visBuf, Arg.var visCap,
                                        Arg.var (scPtr + 40#64), ()) _) mA
                                    apply wp_call_of_spec; apply hEnqCi
                                    dsimp only [lkRoEnqueueCinfoNamesSpec, vals, Arg.val]
                                    refine ⟨m_ro, ci, vW, vl, vN,
                                      (cell64 (scPtr + 16#64) spC ⋆ array64 exprStk sW ⋆
                                        array64 pairsPtr wW1 ⋆ Ffix),
                                      hciRo, hdepNames, by omega, hvis8, hVis,
                                      by framecalc using hmA', ?_⟩
                                    intro rE vW2 vl2 vN2 mB hv2L hrE01 hVis2 hex2 hciNmsMem hmB
                                    have hv2L' : vW2.length = visWs0.length := hv2L.trans hvL
                                    rcases hrE01 with rfl | rfl
                                    · exact wp_cmp_eq_jnz
                                        (fun _ => hFailB spC vl2 sW vW2 wW1 mB hsL hv2L' hw1L
                                          (by framecalc using hmB))
                                        (fun h => absurd rfl h)
                                    · refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                                      have hmBMem := hFpack spC vl2 sW vW2 wW1 mB
                                        (by framecalc using hmB)
                                      refine pg_bfs_push_and_scan_wp hGet hPushCi hScan hciRo
                                        hdepExprs
                                        (fun cv hciT => by subst hciT; exact hciExtra)
                                        (by omega) hstk8 (by omega) hvis8 (by omega) hwl16
                                        (by omega) hVis2 hmBMem
                                        (fun sp' vl' sW' vW' wW' mX h1 h2 h3 hmX =>
                                          hRet0 sp' vl' sW' vW' wW' mX (h1.trans hsL)
                                            (h2.trans hv2L') (h3.trans hw1L) hmX)
                                        (fun steps2 sp3 vl3 sW3 vW3 wW3 vN3 mE hst2Ge hst2Le
                                            hs3L hv3L hw3L hVis3 hex3 hDeOk hmE => by
                                          have hex23 : ∃ extra, vN3 = vN ++ extra := by
                                            rcases hex2 with ⟨e2, rfl⟩; rcases hex3 with ⟨e3, rfl⟩
                                            exact ⟨e2 ++ e3, by simp [List.append_assoc]⟩
                                          have hvl3Ge : vl.toNat ≤ vl3.toNat := by
                                            rcases hex23 with ⟨e, he⟩
                                            have h1 := hVis.2.1; have h2 := hVis3.2.1
                                            have := congrArg List.length he; simp at this; omega
                                          have hmE' : (Eq m_ro ⋆ cell64 (scPtr + 16#64) sp3 ⋆
                                              cell64 (scPtr + 40#64) vl3 ⋆ array64 exprStk sW3 ⋆
                                              array64 visBuf vW3 ⋆ array64 pairsPtr wW3 ⋆ Ffix)
                                              mE := by
                                            unfold proofGateScratchMem proofGateScratchHdrMem
                                              worklistMem at hmE
                                            have h64 : scPtr + 56#64 + 8#64 = scPtr + 64#64 := by
                                              bv_omega
                                            have h72 : scPtr + 56#64 + 16#64 = scPtr + 72#64 := by
                                              bv_omega
                                            rw [h64, h72] at hmE; dsimp only [Ffix, Fwl]
                                            framecalc using hmE
                                          exact ih (steps2, visHead + 1#64, ()) mE
                                            (by dsimp only; omega)
                                            ⟨hst2Le, sp3, vl3, sW3, vW3, wW3, vN3, by omega,
                                             hs3L.trans hsL, hv3L.trans hv2L', hw3L.trans hw1L,
                                             hVis3,
                                             (fun x hx => by
                                               rcases hex23 with ⟨e, rfl⟩
                                               exact List.mem_append_left _ (hPrfC x hx)),
                                             (fun k y hk hy => by
                                               rcases hex23 with ⟨e23, he23⟩
                                               by_cases hkl : k < visHead.toNat
                                               · rw [he23, List.getElem?_append_left (by omega)]
                                                   at hy
                                                 exact he23 ▸ pgBfsNodeOk_append (hDone k y hkl hy)
                                               · have hke : k = visHead.toNat := by omega
                                                 subst k
                                                 rw [he23, List.getElem?_append_left (by omega),
                                                   List.getElem?_eq_getElem hvhNms] at hy
                                                 cases Option.some.inj hy
                                                 refine ⟨ci, hfindEq, hsafe, haxOk, hqtOk, hnqOk,
                                                   ?_, hDeOk⟩
                                                 intro nm' hnm'
                                                 rcases hex3 with ⟨e3, rfl⟩
                                                 exact List.mem_append_left _
                                                   (hciNmsMem rfl nm' hnm')),
                                             hmE'⟩)

/-! ## 3. Explicit `std3`, `Quot`, `CollectAxioms`, Child-`Data`, & Hostile Rejection Theorems -/

@[expose] def propextName (h : BitVec 64) : RoNameVal := .str .anon std3PropextBytes h
@[expose] def quotName (h : BitVec 64) : RoNameVal := .str .anon std3QuotBytes h
@[expose] def quotMkName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) stdQuotMkBytes h2
@[expose] def quotLiftName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) stdQuotLiftBytes h2
@[expose] def quotIndName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) stdQuotIndBytes h2
@[expose] def badQuotName (h : BitVec 64) : RoNameVal :=
  .str .anon [0x42, 0x61, 0x64, 0x51, 0x75, 0x6F, 0x74, 0x00] h
@[expose] def quotSoundName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3QuotBytes h1) std3SoundBytes h2
@[expose] def classicalChoiceName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon std3ClassicalBytes h1) std3ChoiceBytes h2
@[expose] def sorryAxName (h : BitVec 64) : RoNameVal :=
  .str .anon [0x73, 0x6F, 0x72, 0x72, 0x79, 0x41, 0x78, 0x00] h
@[expose] def leanOfReduceBoolName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon [0x4C, 0x65, 0x61, 0x6E, 0x00] h1)
    [0x6F, 0x66, 0x52, 0x65, 0x64, 0x75, 0x63, 0x65, 0x42, 0x6F, 0x6F, 0x6C, 0x00] h2
@[expose] def leanTrustCompilerName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon [0x4C, 0x65, 0x61, 0x6E, 0x00] h1)
    [0x74, 0x72, 0x75, 0x73, 0x74, 0x43, 0x6F, 0x6D, 0x70, 0x69, 0x6C, 0x65, 0x72, 0x00] h2
@[expose] def falseElimName (h1 h2 : BitVec 64) : RoNameVal :=
  .str (.str .anon [0x46, 0x61, 0x6C, 0x73, 0x65, 0x00] h1)
    [0x65, 0x6C, 0x69, 0x6D, 0x00] h2

theorem roNameIsStd3AxiomPure_propext (h : BitVec 64) :
    roNameIsStd3AxiomPure (propextName h) = true := rfl

theorem roNameIsStd3AxiomPure_quot_sound (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (quotSoundName h1 h2) = true := rfl

theorem roNameIsStd3AxiomPure_classical_choice (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (classicalChoiceName h1 h2) = true := rfl

theorem roNameIsStd3AxiomPure_rejects_sorryAx (h : BitVec 64) :
    roNameIsStd3AxiomPure (sorryAxName h) = false := rfl

theorem roNameIsStd3AxiomPure_rejects_ofReduceBool (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (leanOfReduceBoolName h1 h2) = false := rfl

theorem roNameIsStd3AxiomPure_rejects_trustCompiler (h1 h2 : BitVec 64) :
    roNameIsStd3AxiomPure (leanTrustCompilerName h1 h2) = false := rfl

theorem roNameIsStdQuotPure_quot (h : BitVec 64) :
    roNameIsStdQuotPure (quotName h) = true := rfl

theorem roNameIsStdQuotPure_quot_mk (h1 h2 : BitVec 64) :
    roNameIsStdQuotPure (quotMkName h1 h2) = true := rfl

theorem roNameIsStdQuotPure_quot_lift (h1 h2 : BitVec 64) :
    roNameIsStdQuotPure (quotLiftName h1 h2) = true := rfl

theorem roNameIsStdQuotPure_quot_ind (h1 h2 : BitVec 64) :
    roNameIsStdQuotPure (quotIndName h1 h2) = true := rfl

theorem roNameIsStdQuotPure_rejects_badQuot (h : BitVec 64) :
    roNameIsStdQuotPure (badQuotName h) = false := rfl

theorem lk_ro_name_is_std3_axiom_rejects_sorryAx_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {nmPtr h : BitVec 64}
    (hnm : RoName m_ro nmPtr (sorryAxName h)) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_name_is_std3_axiom.body (nmPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m _ _
    ⟨m_ro, sorryAxName h, R, hnm, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_name_is_std3_axiom_rejects_ofReduceBool_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {nmPtr h1 h2 : BitVec 64}
    (hnm : RoName m_ro nmPtr (leanOfReduceBoolName h1 h2)) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_name_is_std3_axiom.body (nmPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m _ _
    ⟨m_ro, leanOfReduceBoolName h1 h2, R, hnm, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_name_is_std3_axiom_rejects_trustCompiler_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {nmPtr h1 h2 : BitVec 64}
    (hnm : RoName m_ro nmPtr (leanTrustCompilerName h1 h2)) (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_name_is_std3_axiom.body (nmPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m _ _
    ⟨m_ro, leanTrustCompilerName h1 h2, R, hnm, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_cinfo_is_safe_decl_rejects_badQuot_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hQuotTag : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSpec)
    {m_ro m : Mem 64} {R : Mem 64 → Prop} {ciPtr h : BitVec 64}
    {lps : List RoNameVal} {ty : RoExprVal} {qk : BitVec 8}
    (hci : RoConstInfo m_ro ciPtr (.quotInfo ⟨badQuotName h, lps, ty⟩ qk))
    (hm : (Eq m_ro ⋆ R) m) :
    Func.wp Γ lk_ro_cinfo_is_safe_decl.body (ciPtr, ()) m
      (fun r m' => r = (0#32, ()) ∧ m' = m) (fun _ _ _ _ => False) :=
  lk_ro_cinfo_is_safe_decl_wp Γ hIsPtr hTag hGet hGet8 hStd3 hQuotTag (ciPtr, ()) m _ _
    ⟨m_ro, .quotInfo ⟨badQuotName h, lps, ty⟩ qk, some qk, R, hci,
     fun _ _ h => by cases h; rfl, hm, ⟨rfl, rfl⟩⟩

theorem lk_ro_check_expr_std3_rejects_of_not_ok (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec)
    {m_ro m : Mem 64} {pe : RoProofEnv} {proofVal : RoExprVal}
    {env proofPtr scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
      pairsPtr capPairs wlMaxSteps : BitVec 64}
    {stkWs visWs wlWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hpe : RoProofEnvRep m_ro env pe) (hpr : RoExpr m_ro proofPtr proofVal)
    (hdep : roExprNamesDepthOk proofVal) (hsc : scPtr ≠ 0#64)
    (hsL : stkWs.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : visWs.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hwL : wlWs.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap exprSp visBuf visCap visLen
      maxSteps pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m)
    (hbad : ¬ (exprDataIsGround proofVal.data = true ∧ RoExprClosedStd3 pe proofVal)) :
    Func.wp Γ lk_ro_check_expr_std3.body (env, proofPtr, scPtr, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ ∃ R', (Eq m_ro ⋆ R') m') (fun _ _ _ _ => False) := by
  refine lk_ro_check_expr_std3_wp Γ hIsPtr hTag hGet hGround hEnvFind hStd3 hStdQ hSafeDecl
    hEnqCi hPushCi hScan (env, proofPtr, scPtr, ()) m _ _
    ⟨m_ro, pe, proofVal, exprStk, exprCap, exprSp, visBuf, visCap, visLen, maxSteps,
     pairsPtr, capPairs, wlMaxSteps, stkWs, visWs, wlWs, R,
     hpe, hpr, hdep, hsc, hsL, hs8, hvL, hv8, hwL, hw16, hm, ?_⟩
  intro r _ _ _ _ _ m' _ _ _ hr01 hr1 hm'
  rcases hr01 with rfl | rfl
  · repeat rw [sep_assoc] at hm'
    exact ⟨rfl, _, hm'⟩
  · exact absurd (hr1 rfl) hbad

theorem not_roExprClosedStd3_of_sorryAx {pe : RoProofEnv} {e : RoExprVal} {h : BitVec 64}
    {cv : RoConstVal} {isU : BitVec 8}
    (hreach : RoExprReachesConst pe e (sorryAxName h))
    (hfind : roEnvFindPure pe.base (sorryAxName h) = some (.axInfo cv isU)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, hax, _, _, _⟩ := hcl.2 (sorryAxName h) hreach
  rw [hfind] at hf; cases Option.some.inj hf
  have h1 := hax cv isU rfl
  rw [roNameIsStd3AxiomPure_rejects_sorryAx] at h1; cases h1

theorem not_roExprClosedStd3_of_custom_axiom {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    {cv : RoConstVal} {isU : BitVec 8}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.axInfo cv isU))
    (hnot : roNameIsStd3AxiomPure nm = false ∨ roNameIsStd3AxiomPure cv.name = false) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, hax, _, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  rcases hnot with h1 | h2
  · have := hax cv isU rfl; rw [h1] at this; cases this
  · simp [roConstInfoIsSafeDecl, h2] at hsafe

theorem not_roExprClosedStd3_of_badQuot {pe : RoProofEnv} {e : RoExprVal} {h : BitVec 64}
    {cv : RoConstVal} {qk : BitVec 8}
    (hreach : RoExprReachesConst pe e (badQuotName h))
    (hfind : roEnvFindPure pe.base (badQuotName h) = some (.quotInfo cv qk)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, _, hqt, _, _⟩ := hcl.2 (badQuotName h) hreach
  rw [hfind] at hf; cases Option.some.inj hf
  have h1 := hqt cv qk rfl
  rw [roNameIsStdQuotPure_rejects_badQuot] at h1; cases h1

theorem not_roExprClosedStd3_of_proj_induct_ctor_badAx {pe : RoProofEnv} {d : BitVec 64}
    {innerNm ctorNm badAxNm : RoNameVal} {idx : Nat} {st : RoExprVal}
    {cvI cvC cvA : RoConstVal} {np ni nn cidx npC nfC : Nat} {all ctors : List RoNameVal}
    {isR isU isRf isUC isUA : BitVec 8}
    (hInd : roEnvFindPure pe.base innerNm =
      some (.inductInfo cvI np ni nn all ctors isR isU isRf))
    (hCtMem : ctorNm ∈ ctors)
    (hCtor : roEnvFindPure pe.base ctorNm = some (.ctorInfo cvC innerNm cidx npC nfC isUC))
    (hBadMem : badAxNm ∈ roExprConsts cvC.type)
    (hAx : roEnvFindPure pe.base badAxNm = some (.axInfo cvA isUA))
    (hNotStd3 : roNameIsStd3AxiomPure badAxNm = false) :
    ¬ RoExprClosedStd3 pe (.proj d innerNm idx st) := by
  have hStep1 : RoConstStep pe innerNm ctorNm :=
    ⟨_, hInd, .inl (List.mem_append_right _ hCtMem)⟩
  have hStep2 : RoConstStep pe ctorNm badAxNm :=
    ⟨_, hCtor, .inr ⟨cvC.type, List.mem_cons_self, hBadMem⟩⟩
  have hReach : RoExprReachesConst pe (.proj d innerNm idx st) badAxNm :=
    ⟨innerNm, List.mem_cons_self, .step hStep1 (.step hStep2 (.refl _))⟩
  exact not_roExprClosedStd3_of_custom_axiom hReach hAx (.inl hNotStd3)

theorem not_roExprClosedStd3_of_forged_root_dirty_child {pe : RoProofEnv}
    {dChild : BitVec 64} {e1 : RoExprVal}
    (hdirty : (dChild &&& lkNoFVarMVarLParamMask) ≠ 0#64) :
    ¬ RoExprClosedStd3 pe (.app 0#64 e1 (.sort dChild .zero)) := by
  intro hcl
  exact hdirty hcl.1.2.2.1

theorem not_roExprClosedStd3_of_unsafe_or_partial_def {pe : RoProofEnv} {e : RoExprVal}
    {nm : RoNameVal} {cv : RoConstVal} {val : RoExprVal} {hints : RoHintsVal}
    {saf : BitVec 8} {all : List RoNameVal}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.defnInfo cv val hints saf all))
    (hnsaf : saf ≠ 1#8) : ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, _, _, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  simp [roConstInfoIsSafeDecl, beq_false_of_ne hnsaf] at hsafe

theorem not_roExprClosedStd3_of_opaque {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    {cv : RoConstVal}
    (hreach : RoExprReachesConst pe e nm)
    (hfind : roEnvFindPure pe.base nm = some (.opaqueInfo cv)) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, hsafe, _, _, _, _⟩ := hcl.2 nm hreach
  rw [hfind] at hf; cases Option.some.inj hf
  simp [roConstInfoIsSafeDecl] at hsafe

theorem not_roExprClosedStd3_of_unforced_thunk {pe : RoProofEnv} {e : RoExprVal} {nm : RoNameVal}
    (hreach : RoExprReachesConst pe e nm)
    (hloc : pe.base.localMap nm = none)
    (himp : pe.base.importedLookup nm = .unforcedThunk) :
    ¬ RoExprClosedStd3 pe e := by
  intro hcl
  obtain ⟨ci, hf, _, _, _, _, _⟩ := hcl.2 nm hreach
  simp [roEnvFindPure, hloc, himp] at hf

/-- **TCB-P0-2 / P1-1 Structural Rejection (Forged `Expr.Data = 0` Loose `bvar`):**
Even with forged `Expr.Data = 0#64`, `RoExprClosedStd3` rejects loose `bvar`s at top level! -/
theorem loose_bvar_forged_data_rejected_by_dfs (pe : RoProofEnv) (idx : Nat) :
    ¬ RoExprClosedStd3 pe (.bvar 0#64 idx) := by
  intro hcl; exact Nat.not_lt_zero idx hcl.1.2

/-- **TCB-P0-2 / P1-1 Structural Rejection (Forged `Level.Data = 0` `Level.mvar`):**
Even with forged `Expr.Data = 0#64`, `RoExprClosedStd3` rejects `Level.mvar` in BOTH `Sort` and
`Const`! -/
theorem level_mvar_forged_data_rejected_by_dfs (pe : RoProofEnv) (nm mnm : RoNameVal) :
    ¬ RoExprClosedStd3 pe (.sort 0#64 (.mvar mnm)) ∧
    ¬ RoExprClosedStd3 pe (.const 0#64 nm [.mvar mnm]) :=
  ⟨fun hcl => hcl.1.2, fun hcl => hcl.1.2 (.mvar mnm) List.mem_cons_self⟩

/-- **TCB-P0-1 Structural Rejection (`def Quot := α` Shadowing):**
`roConstInfoIsSafeDecl` rejects any `defnInfo` shadowing `Quot`
(`Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind`)! -/
theorem shadowed_defn_quot_rejected_by_safe_decl (h : BitVec 64) (lps : List RoNameVal)
    (ty val : RoExprVal) (hints : RoHintsVal) (all : List RoNameVal) :
    roConstInfoIsSafeDecl (.defnInfo ⟨quotName h, lps, ty⟩ val hints 1#8 all) none = false := rfl

theorem exprDataIsGround_false_of_flags {d : BitVec 64}
    (h : exprDataHasFVar d = true ∨ exprDataHasExprMVar d = true ∨
         exprDataHasLevelMVar d = true ∨ exprDataHasLevelParam d = true ∨
         0 < exprDataLooseBVarRange d) :
    exprDataIsGround d = false := by
  cases hg : exprDataIsGround d with
  | false => rfl
  | true =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := (Proofs.exprDataIsGround_iff d).mp hg
    rcases h with h | h | h | h | h
    · rw [h1] at h; cases h
    · rw [h2] at h; cases h
    · rw [h3] at h; cases h
    · rw [h4] at h; cases h
    · omega

/-! ## 4. Contradictory-Context Mutation Test (`False.elim (fvar x)`) -/

/-- Adversarial proof term `False.elim (fvar x)` with arbitrary `Expr.Data` header `d` (either
honest `hasFVar = true` or corrupted/forged `d = 0#64`). -/
@[expose] def falseElimFVarExpr (d dF dX h1 h2 hX : BitVec 64) : RoExprVal :=
  .app d (.const dF (falseElimName h1 h2) []) (.fvar dX (.str .anon [0x78, 0x00] hX))

/-- Concrete trapping program `progOobLoad` is provably NOT `CallSafe`. -/
theorem not_callSafe_progOobLoad :
    ¬ CallSafe (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 := by
  intro hsafe
  have hdec : decodeMod0 (encodeMod0 progOobLoad) = some progOobLoad := rfl
  have hstuck : runSafeLqb0 (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 32 = .stuck := by
    unfold runSafeLqb0; rw [hdec]; rfl
  exact runSafeLqb0_ne_stuck hsafe 32 hstuck

/-- **Mutation-Test Part 1 (Why Axioms-Only Is Unsound)**:
An axioms-only transitive reachability check ACCEPTS `False.elim (fvar x)` (0 disallowed axioms!)
even on trapping `progOobLoad` where `¬ CallSafe`! -/
theorem axiomsOnly_accepts_falseElim_fvar (d dF dX h1 h2 hX : BitVec 64)
    (pe : RoProofEnv)
    (hFE : roEnvFindPure pe.base (falseElimName h1 h2) =
      some (.defnInfo ⟨falseElimName h1 h2, [], .sort 0#64 .zero⟩ (.sort 0#64 .zero)
        .opaque_ 1#8 [])) :
    ¬ CallSafe (encodeMod0 progOobLoad) (encodeBytesNat [1, 2]) 0 ∧
    ∀ nm, RoExprReachesConst pe (falseElimFVarExpr d dF dX h1 h2 hX) nm →
      RoConstSafeStd3 pe nm := by
  refine ⟨not_callSafe_progOobLoad, fun nm hreach => ?_⟩
  rcases hreach with ⟨nm0, hnm0, hr⟩
  simp only [falseElimFVarExpr, roExprConsts, List.append_nil, List.mem_singleton] at hnm0
  subst hnm0
  cases hr with
  | refl =>
    exact ⟨_, hFE, rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ => rfl),
      fun e he => by
        simp only [roProofEnvDeclExprs, roConstInfoDeclExprs, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;>
          exact ⟨(by decide : (0#64 &&& lkNoFVarMVarLParamMask) = 0#64), trivial⟩⟩
  | step hstep _ =>
    rcases hstep with ⟨ci, hf, hdep⟩
    rw [hFE] at hf; cases Option.some.inj hf
    rcases hdep with hnm | ⟨e, he, hmem⟩
    · simp [roConstInfoDeclNames] at hnm
    · simp only [roProofEnvDeclExprs, roConstInfoDeclExprs, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [roExprConsts] at hmem

/-- **Mutation-Test Part 2a (O(1) Groundness Gate Rejection)**:
With `hasFVar = true`, `False.elim (fvar x)` is immediately rejected by `exprDataIsGround` and
`roRecognizeWpTriggerPure`. -/
theorem falseElim_fvar_rejected_by_ground_gate {d dF dX h1 h2 hX : BitVec 64}
    (hfv : exprDataHasFVar d = true) :
    exprDataIsGround (falseElimFVarExpr d dF dX h1 h2 hX).data = false ∧
    ∀ (d0 d1 d2 d3 dP dI dS dC : BitVec 64) (hnm : RoNameVal) (p i s : Nat)
      (rslOpt evalOpt : Option RoNameVal),
      roRecognizeWpTriggerPure
        (.app d0 (.app d1 (.app d2 (.app d3 (.const dC hnm []) (.lit dP (.natVal p)))
          (.lit dI (.natVal i))) (.lit dS (.natVal s))) (falseElimFVarExpr d dF dX h1 h2 hX))
        rslOpt evalOpt = none := by
  have hng : exprDataIsGround d = false := exprDataIsGround_false_of_flags (.inl hfv)
  refine ⟨hng, fun d0 d1 d2 d3 dP dI dS dC hnm p i s rslOpt evalOpt => ?_⟩
  unfold roRecognizeWpTriggerPure
  cases hg0 : exprDataIsGround d0 <;> simp [RoExprVal.data, falseElimFVarExpr, hng]

/-- **Mutation-Test Part 2b (Structural DFS Defense-in-Depth — Even With Corrupted Cache Bits!)**:
EVEN IF `Expr.Data` is forged to `0#64`, `RoExprClosedStd3` rejects `.fvar` structurally so
`lk_ro_check_expr_std3` provably returns `0#32`! -/
theorem falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted (pe : RoProofEnv)
    (d dF dX h1 h2 hX : BitVec 64) :
    ¬ RoExprClosedStd3 pe (falseElimFVarExpr d dF dX h1 h2 hX) := by
  intro hcl
  exact hcl.1.2.2

theorem lk_ro_check_expr_std3_rejects_falseElim_fvar_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hEnvFind : Γ.Has "lk_ro_env_find" lkRoEnvFindSpec)
    (hStd3 : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxiomSpec)
    (hStdQ : Γ.Has "lk_ro_name_is_std_quot" lkRoNameIsStdQuotSpec)
    (hSafeDecl : Γ.Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSpec)
    (hEnqCi : Γ.Has "lk_ro_enqueue_cinfo_names" lkRoEnqueueCinfoNamesSpec)
    (hPushCi : Γ.Has "lk_ro_push_cinfo_exprs" lkRoPushCinfoExprsSpec)
    (hScan : Γ.Has "lk_ro_scan_expr_stk" lkRoScanExprStkSpec)
    {m_ro m : Mem 64} {pe : RoProofEnv} {d dF dX h1 h2 hX : BitVec 64}
    {env proofPtr scPtr exprStk exprCap exprSp visBuf visCap visLen maxSteps
      pairsPtr capPairs wlMaxSteps : BitVec 64}
    {stkWs visWs wlWs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hpe : RoProofEnvRep m_ro env pe)
    (hpr : RoExpr m_ro proofPtr (falseElimFVarExpr d dF dX h1 h2 hX))
    (hsc : scPtr ≠ 0#64)
    (hsL : stkWs.length = exprCap.toNat) (hs8 : exprCap.toNat * 8 < 2 ^ 64)
    (hvL : visWs.length = visCap.toNat) (hv8 : visCap.toNat * 8 < 2 ^ 64)
    (hwL : wlWs.length = 2 * capPairs.toNat) (hw16 : 16 * capPairs.toNat < 2 ^ 64)
    (hm : (Eq m_ro ⋆ proofGateScratchMem scPtr exprStk exprCap exprSp visBuf visCap visLen
      maxSteps pairsPtr capPairs wlMaxSteps stkWs visWs wlWs ⋆ R) m) :
    Func.wp Γ lk_ro_check_expr_std3.body (env, proofPtr, scPtr, ()) m
      (fun (r, ()) m' => r = 0#32 ∧ ∃ R', (Eq m_ro ⋆ R') m') (fun _ _ _ _ => False) :=
  lk_ro_check_expr_std3_rejects_of_not_ok Γ hIsPtr hTag hGet hGround hEnvFind hStd3 hStdQ hSafeDecl
    hEnqCi hPushCi hScan hpe hpr
    (fun nm hnm => by
      simp only [falseElimFVarExpr, roExprConsts, List.append_nil, List.mem_singleton] at hnm
      subst hnm; change 2 ≤ 64; omega)
    hsc hsL hs8 hvL hv8 hwL hw16 hm
    (fun ⟨_, hcl⟩ => falseElim_fvar_rejected_by_dfs_even_if_cache_corrupted pe d dF dX h1 h2 hX hcl)

end

end LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateProofs
