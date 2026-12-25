/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolConicWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Layer 3 Curved Stitch & BFS Shell WP Proofs (`14`–`16`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedBoolStitchWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for Fns `14`–`16`:
14. `vkcb_check_stitch_hes_wp`
15. `vkcb_bfs_expand_shell_wp`
16. `vkcb_verify_curved_stitch_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Function `14`: `brep_vkcb_check_stitch_hes` WP Proof -/

private theorem wp_while_nat {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {init : Tup (Arg Val) ts}
    (I : Tup Val ts → Mem 64 → Prop) (V : Tup Val ts → Mem 64 → Nat)
    (hInit : I (vals init) m)
    (hStep : ∀ (J : Cont ts) (xs : Tup Val ts) (ml : Mem 64), I xs ml →
      (∀ ys ml', I ys ml' ∧ V ys ml' < V xs ml → J ys ml') →
      wp Γ Q X ((bodies (J, ())).get Member.here xs) ml) :
    wp Γ Q X (Expr.group (sig := [ts]) bodies (fun Js => Expr.jump Js.1 init)) m :=
  LeanQbe.T.FC.Ext.wp_loop_inv I V
    (fun _ hJ => hJ (vals init) m hInit)
    (fun J xs ml hi ih => hStep J xs ml hi fun ys ml' ⟨hi', hlt⟩ => ih ys ml' hlt hi')

private theorem vkcb_wp_passthru1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64]}
    {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil) body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkcb_st_wp_ld_idx0_ne_ret6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base idx v exp : BitVec 64} {k : Expr Val Cont [i64]}
    (hLd : loadVal m i64 (base + idx * 64#64) = some v)
    (hFail : v ≠ exp → Q (6#64, ()) m) (hk : v = exp → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .load i64 (.var q.1) fun r =>
       .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var r, .var exp, ())) fun c =>
       .jnz (.var c.1) (.ret (.imm 6#64, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨v, hLd, fun h => hFail (of_decide_eq_true h),
    fun h => hk (by simpa using of_decide_eq_false h)⟩

private theorem vkcb_st_wp_ld_idx_ne_ret6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base idx off v exp : BitVec 64} {k : Expr Val Cont [i64]}
    (hLd : loadVal m i64 (base + idx * 64#64 + off) = some v)
    (hFail : v ≠ exp → Q (6#64, ()) m) (hk : v = exp → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .let_ (Op.mk (OpCode.add i64) (.var q.1, .imm off, ())) fun a =>
       .load i64 (.var a.1) fun r =>
       .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var r, .var exp, ())) fun c =>
       .jnz (.var c.1) (.ret (.imm 6#64, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨v, hLd, fun h => hFail (of_decide_eq_true h),
    fun h => hk (by simpa using of_decide_eq_false h)⟩

private theorem vkcb_st_wp_sub1_ld_idx_ne_ret6 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base idx off v sn : BitVec 64} {k : Expr Val Cont [i64]}
    (hLd : loadVal m i64 (base + idx * 64#64 + off) = some v)
    (hFail : v ≠ (1 : BitVec 64) - sn → Q (6#64, ()) m)
    (hk : v = (1 : BitVec 64) - sn → wp Γ Q X k m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .let_ (Op.mk (OpCode.add i64) (.var q.1, .imm off, ())) fun a =>
       .load i64 (.var a.1) fun r =>
       .let_ (Op.mk (OpCode.sub i64) (.imm 1#64, .var sn, ())) fun d =>
       .let_ (Op.mk (OpCode.cmp .ne i64 .bool rfl) (.var r, .var d.1, ())) fun c =>
       .jnz (.var c.1) (.ret (.imm 6#64, ())) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, liftCmp, CmpOp.evalBits, Arg.val]
  refine ⟨v, hLd, fun h => hFail (of_decide_eq_true h),
    fun h => hk (by simpa using of_decide_eq_false h)⟩

private theorem vkcb_st_wp_ld_idx0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base idx v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 64#64) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .load i64 (.var q.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

private theorem vkcb_st_wp_ld_idx_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {base idx off v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (hLd : loadVal m i64 (base + idx * 64#64 + off) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.mul i64) (.var idx, .imm 64#64, ())) fun p =>
       .let_ (Op.mk (OpCode.add i64) (.var base, .var p.1, ())) fun q =>
       .let_ (Op.mk (OpCode.add i64) (.var q.1, .imm off, ())) fun a =>
       .load i64 (.var a.1) k) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]; exact ⟨v, hLd, hk⟩

/-- 14. `brep_vkcb_check_stitch_hes`: exact curved stitch topology validator WP proof. -/
public theorem vkcb_check_stitch_hes_wp (Γ : Env) :
    ∀ xs m Q X, vkcbCheckStitchHesSpec xs m Q X →
      Func.wp Γ brep_vkcb_check_stitch_hes.body xs m Q X := by
  dsimp [brep_vkcb_check_stitch_hes, vkcbCheckStitchHesSpec]
  rintro ⟨hdrPtr, hesPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hHdrNe, hHesNe, hdr, hes, hHdrRo, hLenH, hLen57, hHesRo, hQ⟩)
  · unfold Func.wp brep_vkcb_check_stitch_hes_body
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  · have hHold : VkcbHold (∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrCertFail) →
        (rc = 1#64 ↔ VkcbStitchValid hdr hes) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF6 : VkcbHold (¬ VkcbStitchValid hdr hes → Q (6#64, ()) m) :=
      ⟨fun hN => hHold.val 6#64 (Or.inr rfl)
        (vkcb_fail_iff (k := 6) (by decide) (by decide) hN)⟩
    rcases hHdrRo with ⟨hnv64, hne64, hnh64, hnf64, _, lnv, lne, lnh, lnf, _⟩
    have hnvN := vkcb_bv64_ofNat_toNat hnv64
    have hneN := vkcb_bv64_ofNat_toNat hne64
    have hnhN := vkcb_bv64_ofNat_toNat hnh64
    have hnfN := vkcb_bv64_ofNat_toNat hnf64
    unfold Func.wp brep_vkcb_check_stitch_hes_body
    sym =>
      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lnv
      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lne
      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lnh
      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lnf
      fsteps_nogrp
      · ftactic =>
          exact hF6.val fun h => by
            have := h.1
            have h0 : hdr.nVerts = 0 := by
              have e := congrArg BitVec.toNat hc; rw [hnvN] at e; exact e
            omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.1; unfold vkcbMaxStitch at this
            have hm : (16384 : BitVec 64).toNat = 16384 := rfl
            rw [hm, Nat.mod_eq_of_lt hnv64] at hc; omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.1
            have h0 : hdr.nEdges = 0 := by
              have e := congrArg BitVec.toNat hc; rw [hneN] at e; exact e
            omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.2.1; unfold vkcbMaxStitch at this
            have hm : (16384 : BitVec 64).toNat = 16384 := rfl
            rw [hm, Nat.mod_eq_of_lt hne64] at hc; omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.2.2.1; have h2 : (2 : BitVec 64).toNat = 2 := rfl
            rw [h2, Nat.mod_eq_of_lt hnh64] at hc; omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.2.2.2.1; unfold vkcbMaxStitch at this
            have hm : (16384 : BitVec 64).toNat = 16384 := rfl
            rw [hm, Nat.mod_eq_of_lt hnh64] at hc; omega
      · ftactic =>
          exact hF6.val fun h => by
            have hEq := h.2.2.2.2.2.2.1
            apply hc; apply BitVec.eq_of_toNat_eq
            have hneLe : hdr.nEdges ≤ 16384 := h.2.2.2.1
            have h2n : (2 : BitVec 64).toNat = 2 := rfl
            rw [hnhN, BitVec.toNat_mul, hneN, h2n, Nat.mod_eq_of_lt (by omega)]; exact hEq
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.2.2.2.2.2.2.1
            have h0 : hdr.nFaces = 0 := by
              have e := congrArg BitVec.toNat hc; rw [hnfN] at e; exact e
            omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.2.2.2.2.2.2.2.1; unfold vkcbMaxStitch at this
            have hm : (16384 : BitVec 64).toNat = 16384 := rfl
            rw [hm, Nat.mod_eq_of_lt hnf64] at hc; omega
      · ftactic =>
          rename_i hnvNe hnvLe hneNe hneLe hnhGe2 hnhLe hnhMul hnfNe
          have hm16 : (16384 : BitVec 64).toNat = 16384 := rfl
          have h2n : (2 : BitVec 64).toNat = 2 := rfl
          have hNvPos : 0 < hdr.nVerts := by
            have : hdr.nVerts ≠ 0 := fun e => hnvNe (by rw [e]; rfl); omega
          have hNvMax : hdr.nVerts ≤ vkcbMaxStitch := by
            unfold vkcbMaxStitch; rw [hm16, Nat.mod_eq_of_lt hnv64] at hnvLe; omega
          have hNePos : 0 < hdr.nEdges := by
            have : hdr.nEdges ≠ 0 := fun e => hneNe (by rw [e]; rfl); omega
          have hNeMax : hdr.nEdges ≤ vkcbMaxStitch := by
            unfold vkcbMaxStitch; rw [hm16, Nat.mod_eq_of_lt hne64] at hneLe; omega
          have hNhGe2 : 2 ≤ hdr.nHes := by rw [h2n, Nat.mod_eq_of_lt hnh64] at hnhGe2; omega
          have hNhMax : hdr.nHes ≤ vkcbMaxStitch := by
            unfold vkcbMaxStitch; rw [hm16, Nat.mod_eq_of_lt hnh64] at hnhLe; omega
          have hNhEq2 : hdr.nHes = hdr.nEdges * 2 := by
            have e := congrArg BitVec.toNat hnhMul
            rw [hnhN, BitVec.toNat_mul, hneN, h2n,
              Nat.mod_eq_of_lt (by unfold vkcbMaxStitch at hNeMax; omega)] at e
            exact e
          have hNfPos : 0 < hdr.nFaces := by
            have : hdr.nFaces ≠ 0 := fun e => hnfNe (by rw [e]; rfl); omega
          have hNfMax : hdr.nFaces ≤ vkcbMaxStitch := by
            unfold vkcbMaxStitch; rw [hm16, Nat.mod_eq_of_lt hnf64] at hc; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_while_nat (ts := [i64])
                (I := fun (hBv, ()) ml =>
                  ml = m ∧ hBv.toNat ≤ hes.length ∧
                  ∀ (j : Nat) (hj : j < hBv.toNat) (hjL : j < hes.length),
                    let he := hes[j]'hjL
                    he.v0 < hdr.nVerts ∧ he.v1 < hdr.nVerts ∧
                    he.edgeId < hdr.nEdges ∧ he.faceId < hdr.nFaces ∧
                    he.twin < hdr.nHes ∧ he.twin ≠ j ∧
                    he.next < hdr.nHes ∧ he.prev < hdr.nHes ∧ he.sense ≤ 1 ∧
                    let tw := hes.getD he.twin default
                    let nx := hes.getD he.next default
                    let pr := hes.getD he.prev default
                    tw.twin = j ∧ tw.v0 = he.v1 ∧ tw.v1 = he.v0 ∧
                    tw.edgeId = he.edgeId ∧ tw.sense = 1 - he.sense ∧
                    nx.prev = j ∧ pr.next = j ∧
                    nx.faceId = he.faceId ∧ pr.faceId = he.faceId ∧
                    nx.v0 = he.v1)
                (V := fun (hBv, ()) _ => hes.length - hBv.toNat)
              · refine ⟨rfl, ?_, fun _ hj _ => by simp [Arg.val] at hj⟩; simp [Arg.val]
              · rintro _Jl ⟨hBv, ⟨⟩⟩ ml ⟨rfl, hhLe, hPrev⟩ _hJl
                have hPrevH : VkcbHold _ := ⟨hPrev⟩; clear hPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hhLt : hBv.toNat < hes.length := by
                        rw [Nat.mod_eq_of_lt hnh64] at hc; omega
                      have hAddr := vkcb_bv64_mul_off hesPtr hBv 64
                      have hHeRo := hHesRo hBv.toNat hhLt
                      rw [← hAddr] at hHeRo
                      rcases hHeRo with ⟨hv064, hv164, heid64, hfid64, htw64, hnx64, hpr64, hsn64,
                        lv0, lv1, leid, lfid, ltw, lnx, lpr, lsn⟩
                      let he := hes[hBv.toNat]'hhLt
                      have hv0N := vkcb_bv64_ofNat_toNat hv064
                      have hv1N := vkcb_bv64_ofNat_toNat hv164
                      have heidN := vkcb_bv64_ofNat_toNat heid64
                      have hfidN := vkcb_bv64_ofNat_toNat hfid64
                      have htwN := vkcb_bv64_ofNat_toNat htw64
                      have hnxN := vkcb_bv64_ofNat_toNat hnx64
                      have hprN := vkcb_bv64_ofNat_toNat hpr64
                      have hsnN := vkcb_bv64_ofNat_toNat hsn64
                      apply vkcb_st_wp_ld_idx0 lv0
                      apply vkcb_st_wp_ld_idx_off lv1
                      apply vkcb_st_wp_ld_idx_off leid
                      apply vkcb_st_wp_ld_idx_off lfid
                      apply vkcb_st_wp_ld_idx_off ltw
                      apply vkcb_st_wp_ld_idx_off lnx
                      apply vkcb_st_wp_ld_idx_off lpr
                      apply vkcb_st_wp_ld_idx_off lsn
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).1
                              rw [Nat.mod_eq_of_lt hv064, Nat.mod_eq_of_lt hnv64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.1
                              rw [Nat.mod_eq_of_lt hv164, Nat.mod_eq_of_lt hnv64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.1
                              rw [Nat.mod_eq_of_lt heid64, Nat.mod_eq_of_lt hne64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.1
                              rw [Nat.mod_eq_of_lt hfid64, Nat.mod_eq_of_lt hnf64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.1
                              rw [Nat.mod_eq_of_lt htw64, Nat.mod_eq_of_lt hnh64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.1
                              have e := congrArg BitVec.toNat hc; rw [htwN] at e; exact this e
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.1
                              rw [Nat.mod_eq_of_lt hnx64, Nat.mod_eq_of_lt hnh64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.1
                              rw [Nat.mod_eq_of_lt hpr64, Nat.mod_eq_of_lt hnh64] at hc; omega
                        · ftactic =>
                            exact hF6.val fun h => by
                              have := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.1
                              have h1n : (1 : BitVec 64).toNat = 1 := rfl
                              rw [h1n, Nat.mod_eq_of_lt hsn64] at hc; omega
                        · ftactic =>
                            rename_i hv0O hv1O heidO hfidO htwO htwNe hnxO hprO
                            have h1n : (1 : BitVec 64).toNat = 1 := rfl
                            have hv0Lt : he.v0 < hdr.nVerts := by
                              rw [Nat.mod_eq_of_lt hv064, Nat.mod_eq_of_lt hnv64] at hv0O
                              dsimp only [he]; omega
                            have hv1Lt : he.v1 < hdr.nVerts := by
                              rw [Nat.mod_eq_of_lt hv164, Nat.mod_eq_of_lt hnv64] at hv1O
                              dsimp only [he]; omega
                            have heidLt : he.edgeId < hdr.nEdges := by
                              rw [Nat.mod_eq_of_lt heid64, Nat.mod_eq_of_lt hne64] at heidO
                              dsimp only [he]; omega
                            have hfidLt : he.faceId < hdr.nFaces := by
                              rw [Nat.mod_eq_of_lt hfid64, Nat.mod_eq_of_lt hnf64] at hfidO
                              dsimp only [he]; omega
                            have htwLt : he.twin < hdr.nHes := by
                              rw [Nat.mod_eq_of_lt htw64, Nat.mod_eq_of_lt hnh64] at htwO
                              dsimp only [he]; omega
                            have htwNeH : he.twin ≠ hBv.toNat := fun e =>
                              htwNe (BitVec.eq_of_toNat_eq (by rw [htwN, e]))
                            have hnxLt : he.next < hdr.nHes := by
                              rw [Nat.mod_eq_of_lt hnx64, Nat.mod_eq_of_lt hnh64] at hnxO
                              dsimp only [he]; omega
                            have hprLt : he.prev < hdr.nHes := by
                              rw [Nat.mod_eq_of_lt hpr64, Nat.mod_eq_of_lt hnh64] at hprO
                              dsimp only [he]; omega
                            have hsnLe : he.sense ≤ 1 := by
                              rw [h1n, Nat.mod_eq_of_lt hsn64] at hc; dsimp only [he]; omega
                            have hTwIdx : he.twin < hes.length := by omega
                            have hNxIdx : he.next < hes.length := by omega
                            have hPrIdx : he.prev < hes.length := by omega
                            have hGetTw : hes.getD he.twin default = hes[he.twin]'hTwIdx := by
                              rw [List.getD, List.getElem?_eq_getElem hTwIdx]; rfl
                            have hGetNx : hes.getD he.next default = hes[he.next]'hNxIdx := by
                              rw [List.getD, List.getElem?_eq_getElem hNxIdx]; rfl
                            have hGetPr : hes.getD he.prev default = hes[he.prev]'hPrIdx := by
                              rw [List.getD, List.getElem?_eq_getElem hPrIdx]; rfl
                            have hAddrTw := vkcb_bv64_mul_off hesPtr (BitVec.ofNat 64 he.twin) 64
                            have hAddrNx := vkcb_bv64_mul_off hesPtr (BitVec.ofNat 64 he.next) 64
                            have hAddrPr := vkcb_bv64_mul_off hesPtr (BitVec.ofNat 64 he.prev) 64
                            rw [htwN] at hAddrTw; rw [hnxN] at hAddrNx; rw [hprN] at hAddrPr
                            have hTwRo := hHesRo he.twin hTwIdx; rw [← hAddrTw] at hTwRo
                            have hNxRo := hHesRo he.next hNxIdx; rw [← hAddrNx] at hNxRo
                            have hPrRo := hHesRo he.prev hPrIdx; rw [← hAddrPr] at hPrRo
                            rcases hTwRo with ⟨htv0_64, htv1_64, hteid_64, _, httw_64, _, _,
                              htsn_64, ltv0, ltv1, lteid, _, lttw, _, _, ltsn⟩
                            rcases hNxRo with ⟨hnv0_64, _, _, hnfid_64, _, _, hnpr_64, _, lnv0, _,
                              _, lnfid, _, _, lnpr, _⟩
                            rcases hPrRo with ⟨_, _, _, hpfid_64, _, hpnx_64, _, _, _, _, _, lpfid,
                              _, lpnx, _, _⟩
                            have hSnOpp : (1 : BitVec 64) - BitVec.ofNat 64 he.sense =
                                BitVec.ofNat 64 (1 - he.sense) := by
                              have h01 : he.sense = 0 ∨ he.sense = 1 := by omega
                              rcases h01 with h0 | h1
                              · rw [h0]; decide
                              · rw [h1]; decide
                            dsimp only [he] at hSnOpp
                            apply vkcb_st_wp_ld_idx_ne_ret6 lttw (fun hc => hF6.val fun h => by
                              have e := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.2.1
                              rw [hGetTw] at e
                              exact hc (BitVec.eq_of_toNat_eq
                                (by rw [vkcb_bv64_ofNat_toNat httw_64, e])))
                            intro hTwTwC
                            apply vkcb_st_wp_ld_idx0_ne_ret6 ltv0 (fun hc => hF6.val fun h => by
                              have e := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetTw] at e; exact hc (by rw [e]))
                            intro hTwV0C
                            apply vkcb_st_wp_ld_idx_ne_ret6 ltv1 (fun hc => hF6.val fun h => by
                              have e :=
                                (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetTw] at e; exact hc (by rw [e]))
                            intro hTwV1C
                            apply vkcb_st_wp_ld_idx_ne_ret6 lteid (fun hc => hF6.val fun h => by
                              have e :=
                                (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetTw] at e; exact hc (by rw [e]))
                            intro hTwEidC
                            apply vkcb_st_wp_sub1_ld_idx_ne_ret6 ltsn (fun hc => hF6.val fun h => by
                              have e :=
                                (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetTw] at e; rw [hSnOpp] at hc; exact hc (by rw [e]))
                            intro hTwSnC
                            apply vkcb_st_wp_ld_idx_ne_ret6 lnpr (fun hc => hF6.val fun h => by
                              have e :=
                                (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetNx] at e
                              exact hc (BitVec.eq_of_toNat_eq
                                (by rw [vkcb_bv64_ofNat_toNat hnpr_64, e])))
                            intro hNxPrC
                            apply vkcb_st_wp_ld_idx_ne_ret6 lpnx (fun hc => hF6.val fun h => by
                              have e := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat
                                hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetPr] at e
                              exact hc (BitVec.eq_of_toNat_eq
                                (by rw [vkcb_bv64_ofNat_toNat hpnx_64, e])))
                            intro hPrNxC
                            apply vkcb_st_wp_ld_idx_ne_ret6 lnfid (fun hc => hF6.val fun h => by
                              have e := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat
                                hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetNx] at e; exact hc (by rw [e]))
                            intro hNxFC
                            apply vkcb_st_wp_ld_idx_ne_ret6 lpfid (fun hc => hF6.val fun h => by
                              have e := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat
                                hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                              rw [hGetPr] at e; exact hc (by rw [e]))
                            intro hPrFC
                            apply vkcb_st_wp_ld_idx0_ne_ret6 lnv0 (fun hc => hF6.val fun h => by
                              have e := (h.2.2.2.2.2.2.2.2.2.2 hBv.toNat
                                hhLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                              rw [hGetNx] at e; exact hc (by rw [e]))
                            intro hc
                            have hTwTw : (hes.getD he.twin default).twin = hBv.toNat := by
                              rw [hGetTw]
                              have e := congrArg BitVec.toNat hTwTwC
                              rwa [vkcb_bv64_ofNat_toNat httw_64] at e
                            have hTwV0 : (hes.getD he.twin default).v0 = he.v1 := by
                              rw [hGetTw]
                              have e := congrArg BitVec.toNat hTwV0C
                              rwa [vkcb_bv64_ofNat_toNat htv0_64, hv1N] at e
                            have hTwV1 : (hes.getD he.twin default).v1 = he.v0 := by
                              rw [hGetTw]
                              have e := congrArg BitVec.toNat hTwV1C
                              rwa [vkcb_bv64_ofNat_toNat htv1_64, hv0N] at e
                            have hTwEid : (hes.getD he.twin default).edgeId = he.edgeId := by
                              rw [hGetTw]
                              have e := congrArg BitVec.toNat hTwEidC
                              rwa [vkcb_bv64_ofNat_toNat hteid_64, heidN] at e
                            have hTwSn : (hes.getD he.twin default).sense = 1 - he.sense := by
                              rw [hGetTw]; rw [hSnOpp] at hTwSnC
                              have e := congrArg BitVec.toNat hTwSnC
                              rwa [vkcb_bv64_ofNat_toNat htsn_64,
                                vkcb_bv64_ofNat_toNat (by omega)] at e
                            have hNxPr : (hes.getD he.next default).prev = hBv.toNat := by
                              rw [hGetNx]
                              have e := congrArg BitVec.toNat hNxPrC
                              rwa [vkcb_bv64_ofNat_toNat hnpr_64] at e
                            have hPrNx : (hes.getD he.prev default).next = hBv.toNat := by
                              rw [hGetPr]
                              have e := congrArg BitVec.toNat hPrNxC
                              rwa [vkcb_bv64_ofNat_toNat hpnx_64] at e
                            have hNxF : (hes.getD he.next default).faceId = he.faceId := by
                              rw [hGetNx]
                              have e := congrArg BitVec.toNat hNxFC
                              rwa [vkcb_bv64_ofNat_toNat hnfid_64, hfidN] at e
                            have hPrF : (hes.getD he.prev default).faceId = he.faceId := by
                              rw [hGetPr]
                              have e := congrArg BitVec.toNat hPrFC
                              rwa [vkcb_bv64_ofNat_toNat hpfid_64, hfidN] at e
                            have hNxV0 : (hes.getD he.next default).v0 = he.v1 := by
                              rw [hGetNx]
                              have e := congrArg BitVec.toNat hc
                              rwa [vkcb_bv64_ofNat_toNat hnv0_64, hv1N] at e
                            have hh1 := vkcb_bv64_add1_toNat (x := hBv) (by omega)
                            dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                            apply _hJl (hBv + 1, ()) ml
                            dsimp only
                            refine ⟨⟨rfl, by omega, fun j hj hjL => ?_⟩, by omega⟩
                            by_cases hjeq : j = hBv.toNat
                            · subst hjeq
                              exact ⟨hv0Lt, hv1Lt, heidLt, hfidLt, htwLt,
                                htwNeH, hnxLt, hprLt, hsnLe,
                                hTwTw, hTwV0, hTwV1, hTwEid, hTwSn, hNxPr,
                                  hPrNx, hNxF, hPrF, hNxV0⟩
                            · exact hPrevH.val j (by omega) hjL
                  · ftactic =>
                      have hhEq : hBv.toNat = hes.length := by
                        rw [Nat.mod_eq_of_lt hnh64] at hc; omega
                      have hValid : VkcbStitchValid hdr hes :=
                        ⟨hNvPos, hNvMax, hNePos, hNeMax, hNhGe2, hNhMax, hNhEq2, hLenH, hNfPos,
                          hNfMax, fun j hj => hPrevH.val j (by omega) hj⟩
                      exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩

/-! ## 2. Function `15`: `brep_vkcb_bfs_expand_shell` WP Proof -/

private theorem vkcb_bfsExpandFuel_unfold_step (hes : List VkcbStitchHeModel)
    (nFaces shellId fuel qHead : Nat) (shells queue : List Nat) (hlt : qHead < queue.length) :
    vkcbBfsExpandFuel hes nFaces shellId (fuel + 1) qHead shells queue =
      let (sh', q') := vkcbBfsScanHes hes (queue.getD qHead 0) nFaces shellId shells queue
      vkcbBfsExpandFuel hes nFaces shellId fuel (qHead + 1) sh' q' := by
  simp only [vkcbBfsExpandFuel, hlt, ↓reduceIte]

private theorem vkcb_bfsExpandFuel_done (hes : List VkcbStitchHeModel)
    (nFaces shellId fuel qHead : Nat) (shells queue : List Nat) (hge : ¬ qHead < queue.length) :
    vkcbBfsExpandFuel hes nFaces shellId fuel qHead shells queue = (shells, queue) := by
  cases fuel with
  | zero => rfl
  | succ k => simp only [vkcbBfsExpandFuel, hge, ↓reduceIte]

/-- 15. `brep_vkcb_bfs_expand_shell`: exact single-component BFS shell expansion WP proof. -/
public theorem vkcb_bfs_expand_shell_wp (Γ : Env) :
    ∀ xs m Q X, vkcbBfsExpandShellSpec xs m Q X →
      Func.wp Γ brep_vkcb_bfs_expand_shell.body xs m Q X := by
  dsimp [brep_vkcb_bfs_expand_shell, vkcbBfsExpandShellSpec]
  rintro ⟨hesPtr, nHesBv, nFacesBv, shellIdBv, outShellPtr, qPtr, ⟨⟩⟩ m Q X
    ⟨hes, shells0, seed, qTailCap, R, mR, hRmR, hnHes, hLen57, hnFaces, hNfPos, hNfMax, hQCap,
     hShLt, hSeedLt, hSeedSh, hHesRo, hMem0, hQ⟩
  dsimp only at hnHes hnFaces hQCap hShLt hSeedLt hSeedSh
  have hHold : VkcbHold (∀ rc m',
      let (shellsFin, qFin) :=
        vkcbBfsExpandFuel hes shells0.length shellIdBv.toNat shells0.length 0 shells0 [seed]
      rc = BitVec.ofNat 64 qFin.length →
      (VkcbWord64ArrayAt outShellPtr shellsFin ⋆ VkcbWord64Slots qPtr qTailCap ⋆ R) m' →
      Q (rc, ()) m') := ⟨hQ⟩
  clear hQ
  have hHesBasic : ∀ h < hes.length, (hes.getD h default).faceId < shells0.length ∧
      (hes.getD h default).twin < hes.length := fun h hh => by
    have hGet : hes.getD h default = hes[h]'hh := by simp [List.getD, List.getElem?_eq_getElem hh]
    rw [hGet]; have := hHesRo h hh; exact ⟨this.1, this.2.1⟩
  have hUnvis0 : vkcbCountUnvis shells0.length shells0 ≤ shells0.length - 1 := by
    have hNe : shells0.getD seed 0 ≠ shells0.length := by rw [hSeedSh]; omega
    -- At least one element (at index `seed`) does not equal `shells0.length`
    have hAux : ∀ (l : List Nat) (idx : Nat), idx < l.length → l.getD idx 0 ≠ shells0.length →
        vkcbCountUnvis shells0.length l + 1 ≤ l.length := by
      intro l; induction l with
      | nil => intro _ hi; simp at hi
      | cons x rest ih =>
        intro idx hi hne
        cases idx with
        | zero =>
          unfold vkcbCountUnvis
          simp only [List.getD, List.getElem?_cons_zero, Option.getD] at hne
          have hbf : (x == shells0.length) = false := beq_false_of_ne hne
          simp only [List.filter_cons, hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have := List.length_filter_le (fun v => v == shells0.length) rest; omega
        | succ k =>
          simp only [List.getD, List.getElem?_cons_succ] at hne
          have hRec := ih k (by simp at hi; omega) hne
          unfold vkcbCountUnvis at hRec ⊢
          simp only [List.filter_cons, List.length_cons]
          by_cases hbx : (x == shells0.length) = true
          · simp only [hbx, ↓reduceIte, List.length_cons]; omega
          · have hbx' := Bool.eq_false_iff.mpr hbx
            simp only [hbx', Bool.false_eq_true, ↓reduceIte]; omega
    have := hAux shells0 seed hSeedLt hNe; omega
  have hFinalEq :=
    vkcbBfsExpandFuel hes shells0.length shellIdBv.toNat shells0.length 0 shells0 [seed]
  have hMemInit : (VkcbWord64ArrayAt outShellPtr shells0 ⋆
      VkcbWord64ArrayAt qPtr [seed] ⋆
      VkcbWord64Slots (qPtr + BitVec.ofNat 64 (8 * 1)) (qTailCap - 1) ⋆ Eq mR) m := by
    simp only [VkcbWord64ArrayAt]
    obtain ⟨m1, m2, hu, hdj, hC, hRest⟩ := sep_iff.mp (fperm% hMem0 :
      (cell64 qPtr (BitVec.ofNat 64 seed) ⋆
       (VkcbWord64ArrayAt outShellPtr shells0 ⋆
        VkcbWord64Slots (qPtr + 8#64) (qTailCap - 1) ⋆ Eq mR)) m)
    have hW : ((fun mx => seed < 2 ^ 64 ∧ cell64 qPtr (BitVec.ofNat 64 seed) mx) ⋆
        (VkcbWord64ArrayAt outShellPtr shells0 ⋆
         VkcbWord64Slots (qPtr + 8#64) (qTailCap - 1) ⋆ Eq mR)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hdj, ⟨by omega, hC⟩, hRest⟩
    fperm hW
  unfold Func.wp brep_vkcb_bfs_expand_shell_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_while_nat (ts := [i64, i64])
        (I := fun (qhBv, qtBv, ()) ml =>
          ∃ (shells queue : List Nat),
            qhBv.toNat ≤ queue.length ∧ qtBv.toNat = queue.length ∧
            shells.length = shells0.length ∧
            queue.length + vkcbCountUnvis shells0.length shells ≤ shells0.length ∧
            (∀ f ∈ queue, f < shells0.length) ∧
            vkcbBfsExpandFuel hes shells0.length shellIdBv.toNat (shells0.length - qhBv.toNat)
              qhBv.toNat shells queue =
            vkcbBfsExpandFuel hes shells0.length shellIdBv.toNat shells0.length 0 shells0 [seed] ∧
            (VkcbWord64ArrayAt outShellPtr shells ⋆
             VkcbWord64ArrayAt qPtr queue ⋆
             VkcbWord64Slots (qPtr + BitVec.ofNat 64 (8 * queue.length)) (qTailCap - queue.length) ⋆
             Eq mR) ml)
        (V := fun (qhBv, _, _) _ => shells0.length - qhBv.toNat)
      · refine ⟨shells0, [seed], by simp, by simp, rfl, by simp; omega,
          fun f hm => by rw [List.mem_singleton.mp hm]; exact hSeedLt, by simp, hMemInit⟩
      · rintro _Jl ⟨qhBv, qtBv, ⟨⟩⟩ ml ⟨shells, queue, hqhLe, hqtEq, hShLen, hCapInv, hQMem,
          hFuelEq, hMl⟩ _hJl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hqhLt : qhBv.toNat < queue.length := by omega
              have hFuelPos : 0 < shells0.length - qhBv.toNat := by omega
              have hFuelS : shells0.length - qhBv.toNat = (shells0.length - (qhBv.toNat + 1)) + 1 :=
                by omega
              have ⟨hCur64, lCur⟩ := vkcb_word64Array_load (i := qhBv.toNat) hqhLt (fperm% hMl :
                (VkcbWord64ArrayAt qPtr queue ⋆ _) ml)
              have hAddrQ := vkcb_bv64_mul_off qPtr qhBv 8
              rw [← hAddrQ] at lCur
              let curF := queue[qhBv.toNat]'hqhLt
              have hGetCur : queue.getD qhBv.toNat 0 = curF := by
                simp [List.getD, List.getElem?_eq_getElem hqhLt, curF]
              have hCurN := vkcb_bv64_ofNat_toNat hCur64
              have hqh1 := vkcb_bv64_add1_toNat (x := qhBv) (by omega)
              sym =>
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lCur
                fsteps_nogrp
                ftactic =>
                  apply wp_while_nat (ts := [i64, i64])
                    (I := fun (qt2Bv, hBv, ()) ml2 =>
                      hBv.toNat ≤ hes.length ∧
                      let (sh2, q2) := (hes.take hBv.toNat).foldl
                        (vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes) (shells, queue)
                      qt2Bv.toNat = q2.length ∧
                      sh2.length = shells0.length ∧
                      q2.length + vkcbCountUnvis shells0.length sh2 ≤ shells0.length ∧
                      (∀ f ∈ q2, f < shells0.length) ∧
                      (VkcbWord64ArrayAt outShellPtr sh2 ⋆
                       VkcbWord64ArrayAt qPtr q2 ⋆
                       VkcbWord64Slots (qPtr + BitVec.ofNat 64 (8 * q2.length)) (qTailCap -
                         q2.length) ⋆
                       Eq mR) ml2)
                    (V := fun (_, hBv, _) _ => hes.length - hBv.toNat)
                  · exact ⟨Nat.zero_le _, hqtEq, hShLen, hCapInv, hQMem, hMl⟩
                  · rintro _Jl2 ⟨qt2Bv, hBv, ⟨⟩⟩ ml2 ⟨hhLe, hqt2Eq, hSh2Len, hCap2, hQ2Mem,
                      hMl2⟩ _hJl2
                    let st2 := (hes.take hBv.toNat).foldl
                      (vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes) (shells, queue)
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hhLt : hBv.toNat < hes.length := by omega
                          have hAddrH := vkcb_bv64_mul_off hesPtr hBv 64
                          have ⟨hfidLt, htwLt, hHeRo⟩ := hHesRo hBv.toNat hhLt
                          rw [← hAddrH] at hHeRo
                          have hEqMl2 : (Eq mR ⋆ (VkcbWord64ArrayAt outShellPtr st2.1 ⋆
                            VkcbWord64ArrayAt qPtr st2.2 ⋆
                              VkcbWord64Slots (qPtr +
                                BitVec.ofNat 64 (8 * st2.2.length)) (qTailCap -
                                  st2.2.length))) ml2 := by fperm hMl2
                          rcases hHeRo with ⟨_, _, _, hfid64, htw64, _, _, _, _, _, _, lfid, ltw, _,
                            _, _⟩
                          have lfidM := loadVal_frame hEqMl2 lfid
                          have ltwM := loadVal_frame hEqMl2 ltw
                          have hfidN := vkcb_bv64_ofNat_toNat hfid64
                          have htwN := vkcb_bv64_ofNat_toNat htw64
                          let he := hes[hBv.toNat]'hhLt
                          let stNext :=
                            vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes st2 he
                          have hTakeSucc : (hes.take (hBv.toNat + 1)).foldl
                              (vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes) (shells,
                                queue) =
                              stNext := by
                            rw [List.take_succ_eq_append_getElem hhLt, List.foldl_append,
                              List.foldl_cons, List.foldl_nil]
                          have hh1 := vkcb_bv64_add1_toNat (x := hBv) (by omega)
                          apply wp_join_group (ts := [i64])
                            (P := fun (qt3Bv, ()) ml3 =>
                              qt3Bv.toNat = stNext.2.length ∧
                              stNext.1.length = shells0.length ∧
                              stNext.2.length + vkcbCountUnvis shells0.length stNext.1 ≤
                                shells0.length ∧
                              (∀ f ∈ stNext.2, f < shells0.length) ∧
                              (VkcbWord64ArrayAt outShellPtr stNext.1 ⋆
                               VkcbWord64ArrayAt qPtr stNext.2 ⋆
                               VkcbWord64Slots (qPtr + BitVec.ofNat 64 (8 * stNext.2.length))
                                 (qTailCap - stNext.2.length) ⋆ Eq mR) ml3)
                          · rintro _Js ⟨qt3Bv, ⟨⟩⟩ ml3 ⟨h1, h2, h3, h4, h5⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                refine ⟨⟨by omega, ?_⟩, by omega⟩
                                rw [hh1, hTakeSucc]; exact ⟨h1, h2, h3, h4, h5⟩
                          · intro _Js _hJs
                            sym =>
                              fsteps_nogrp; ftactic => apply vkcb_wp_load64 lfidM
                              fsteps_nogrp
                              · ftactic =>
                                  have hfEq : he.faceId = curF := by
                                    have e := congrArg BitVec.toNat hc; rwa [hfidN, hCurN] at e
                                  have hAddrTw :=
                                    vkcb_bv64_mul_off hesPtr (BitVec.ofNat 64 he.twin) 64
                                  rw [htwN] at hAddrTw
                                  have ⟨hnbLt, _, hTwRo⟩ := hHesRo he.twin htwLt
                                  rw [← hAddrTw] at hTwRo
                                  rcases hTwRo with ⟨_, _, _, hnb64, _, _, _, _, _, _, _, lnb, _, _,
                                    _, _⟩
                                  have lnbM := loadVal_frame hEqMl2 lnb
                                  have hnbN := vkcb_bv64_ofNat_toNat hnb64
                                  let nbF := (hes[he.twin]'htwLt).faceId
                                  have hGetNb : (hes.getD he.twin default).faceId = nbF := by
                                    rw [List.getD, List.getElem?_eq_getElem htwLt]; rfl
                                  have hnbLtSh : nbF < st2.1.length := by
                                    dsimp only [nbF]; rw [hSh2Len]; exact hnbLt
                                  have ⟨hShNb64, lShNb⟩ := vkcb_word64Array_load (i := nbF) hnbLtSh
                                    (fperm% hMl2 : (VkcbWord64ArrayAt outShellPtr st2.1 ⋆ _) ml2)
                                  have hAddrSh :=
                                    vkcb_bv64_mul_off outShellPtr (BitVec.ofNat 64 nbF) 8
                                  dsimp only [nbF] at hAddrSh lShNb
                                  rw [hnbN] at hAddrSh; rw [← hAddrSh] at lShNb
                                  have hGetSh : st2.1.getD nbF 0 = st2.1[nbF]'hnbLtSh := by
                                    rw [List.getD, List.getElem?_eq_getElem hnbLtSh]; rfl
                                  sym =>
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 ltwM
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lnbM
                                    fsteps_nogrp; ftactic =>
                                      apply vkcb_wp_passthru1 _hJs; intro _Js2 _hJs2
                                      sym =>
                                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lShNb
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hUnvis : st2.1.getD nbF 0 = shells0.length := by
                                              rw [hGetSh]; have e := congrArg BitVec.toNat hc
                                              rwa [vkcb_bv64_ofNat_toNat hShNb64, hnFaces] at e
                                            have hDec := vkcb_countUnvis_set hnbLtSh hUnvis hShLt
                                            have hNextEq : stNext = (st2.1.set nbF shellIdBv.toNat,
                                              st2.2 ++ [nbF]) := by
                                              simp only [stNext, vkcbBfsScanHeStep, hfEq,
                                                ↓reduceIte, hGetNb, hUnvis]
                                            have hShIdBv : shellIdBv =
                                              BitVec.ofNat 64 shellIdBv.toNat :=
                                                (BitVec.eq_of_toNat_eq (by simp)).symm
                                            obtain ⟨hOkSh, hStSh⟩ :=
                                              vkcb_word64Array_store_set hnbLtSh
                                              (by omega : shellIdBv.toNat < 2 ^ 64)
                                              (fperm% hMl2 : (VkcbWord64ArrayAt outShellPtr st2.1 ⋆
                                                _) ml2)
                                            rw [← hAddrSh] at hOkSh hStSh
                                            rw [← hShIdBv] at hStSh
                                            have hRemPos : qTailCap - st2.2.length = (qTailCap -
                                              (st2.2.length + 1)) + 1 := by
                                              have h1 := hCap2; have h2 := hDec; have h3 := hQCap
                                              dsimp only [st2] at h1 h2 ⊢; omega
                                            have hStSh' : (VkcbWord64ArrayAt qPtr st2.2 ⋆
                                                VkcbWord64Slots (qPtr +
                                                  BitVec.ofNat 64 (8 * st2.2.length))
                                                  ((qTailCap - (st2.2.length + 1)) + 1) ⋆
                                                (VkcbWord64ArrayAt outShellPtr (st2.1.set nbF
                                                  shellIdBv.toNat) ⋆ Eq mR))
                                                (storeMem ml2 i64 (outShellPtr +
                                                  BitVec.ofNat 64 hes[he.twin].faceId *
                                                    8#64) shellIdBv) := by
                                              rw [← hRemPos]; fperm hStSh
                                            obtain ⟨hOkQ, hStQ⟩ :=
                                              vkcb_word64Slots_store_nat_at hnb64 hStSh'
                                            have hAddrQt := vkcb_bv64_mul_off qPtr qt2Bv 8
                                            rw [hqt2Eq] at hAddrQt; rw [← hAddrQt] at hOkQ
                                            have hqt1 := vkcb_bv64_add1_toNat (x :=
                                              qt2Bv) (by omega)
                                            sym =>
                                              fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOkSh
                                              fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOkQ
                                              fsteps_nogrp
                                              ftactic =>
                                                rw [hNextEq]
                                                refine ⟨by rw [hqt1, hqt2Eq, List.length_append,
                                                  List.length_singleton],
                                                  by rw [List.length_set, hSh2Len],
                                                  by simp only [List.length_append,
                                                    List.length_singleton]
                                                     have h1 := hCap2; have h2 := hDec
                                                     dsimp only [st2] at h1 h2 ⊢; omega,
                                                  ?_, ?_⟩
                                                · intro f hm
                                                  rcases List.mem_append.mp hm with hm1 | hm2
                                                  · exact hQ2Mem f hm1
                                                  · rw [List.mem_singleton.mp hm2]; exact hnbLt
                                                · rw [List.length_append, List.length_singleton,
                                                    hAddrQt]
                                                  fperm hStQ
                                        · ftactic =>
                                            have hVis : st2.1.getD nbF 0 ≠ shells0.length :=
                                              fun e => by
                                              apply hc; apply BitVec.eq_of_toNat_eq
                                              rw [vkcb_bv64_ofNat_toNat hShNb64, hnFaces, ← hGetSh,
                                                e]
                                            have hNextEq : stNext = st2 := by
                                              simp only [stNext, vkcbBfsScanHeStep, hfEq,
                                                ↓reduceIte, hGetNb, hVis]
                                            rw [hNextEq]; exact ⟨hqt2Eq, hSh2Len, hCap2, hQ2Mem,
                                              hMl2⟩
                              · ftactic =>
                                  have hfNe : he.faceId ≠ curF := fun e => by
                                    apply hc; apply BitVec.eq_of_toNat_eq; rw [hfidN, hCurN, e]
                                  have hNextEq : stNext = st2 := by
                                    dsimp [stNext, vkcbBfsScanHeStep]; simp [hfNe]
                                  rw [hNextEq]; exact ⟨hqt2Eq, hSh2Len, hCap2, hQ2Mem, hMl2⟩
                      · ftactic =>
                          have hhEq : hBv.toNat = hes.length := by omega
                          rw [hhEq, List.take_length] at hqt2Eq hSh2Len hCap2 hQ2Mem hMl2
                          have hApp : ∃ tail,
                            (vkcbBfsScanHes hes curF shells0.length shellIdBv.toNat shells queue).2
                              =
                              queue ++ tail := by
                            have hStepApp : ∀ (l : List VkcbStitchHeModel) (st : List Nat × List
                              Nat), ∃ tail,
                                (l.foldl (vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes)
                                  st).2 = st.2 ++ tail := by
                              intro l; induction l with
                              | nil => intro st; exact ⟨[], by simp⟩
                              | cons x r ihr =>
                                intro st; simp only [List.foldl_cons]
                                obtain ⟨t2, ht2⟩ :=
                                  ihr (vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes st
                                    x)
                                have ht1 : ∃ t1,
                                  (vkcbBfsScanHeStep curF shells0.length shellIdBv.toNat hes st x).2
                                    = st.2 ++ t1 := by
                                  unfold vkcbBfsScanHeStep; dsimp only; split
                                  · split
                                    · exact ⟨[(hes.getD x.twin default).faceId], rfl⟩
                                    · exact ⟨[], by simp⟩
                                  · exact ⟨[], by simp⟩
                                obtain ⟨t1, ht1⟩ := ht1
                                exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩
                            exact hStepApp hes (shells, queue)
                          obtain ⟨tail, htail⟩ := hApp
                          have hQLenLe : queue.length ≤
                            (vkcbBfsScanHes hes curF shells0.length shellIdBv.toNat shells
                              queue).2.length := by
                            rw [htail, List.length_append]; omega
                          unfold vkcbBfsScanHes at hQLenLe
                          refine ⟨⟨_, _, by omega, hqt2Eq, hSh2Len, hCap2, hQ2Mem, ?_, hMl2⟩,
                            by omega⟩
                          rw [← hFuelEq, hFuelS,
                            vkcb_bfsExpandFuel_unfold_step hes shells0.length shellIdBv.toNat
                            _ qhBv.toNat shells queue hqhLt, hGetCur, hqh1]
                          unfold vkcbBfsScanHes; rfl
          · ftactic =>
              have hDone : ¬ qhBv.toNat < queue.length := by omega
              have hEqDone := vkcb_bfsExpandFuel_done hes shells0.length shellIdBv.toNat
                (shells0.length - qhBv.toNat) qhBv.toNat shells queue hDone
              rw [hEqDone] at hFuelEq
              have hQSlots : (VkcbWord64Slots qPtr qTailCap ⋆
                (VkcbWord64ArrayAt outShellPtr shells ⋆ Eq mR)) ml := by
                have h1 := vkcb_word64Slots_of_word64Array (fperm% hMl :
                  (VkcbWord64ArrayAt qPtr queue ⋆
                   (VkcbWord64Slots (qPtr + BitVec.ofNat 64 (8 * queue.length)) (qTailCap -
                     queue.length) ⋆
                    VkcbWord64ArrayAt outShellPtr shells ⋆ Eq mR)) ml)
                have h2 : (VkcbWord64Slots qPtr (queue.length + (qTailCap - queue.length)) ⋆
                    (VkcbWord64ArrayAt outShellPtr shells ⋆ Eq mR)) ml := by
                  rw [vkcb_word64Slots_append]; fperm h1
                rw [Nat.add_sub_cancel' (by omega)] at h2; exact h2
              have hFinMem := vkcb_sep_eq_weaken (fperm% hQSlots :
                ((VkcbWord64ArrayAt outShellPtr shells ⋆ VkcbWord64Slots qPtr qTailCap) ⋆
                  Eq mR) ml) hRmR
              apply hHold.val qtBv ml
              · rw [← hFuelEq]
                exact BitVec.eq_of_toNat_eq (by rw [hqtEq,
                  vkcb_bv64_ofNat_toNat (by omega : queue.length < 2 ^ 64)])
              · rw [← hFuelEq]; fperm hFinMem

/-! ## 3. Function `16`: `brep_vkcb_verify_curved_stitch` WP Proof -/

private theorem vkcb_bfsExpandFuel_len (hes : List VkcbStitchHeModel)
    (nFaces shellId fuel qHead : Nat) (shells queue : List Nat) :
    (vkcbBfsExpandFuel hes nFaces shellId fuel qHead shells queue).1.length = shells.length := by
  have hScanLen : ∀ (curF : Nat) (l : List VkcbStitchHeModel) (st : List Nat × List Nat),
      (l.foldl (vkcbBfsScanHeStep curF nFaces shellId hes) st).1.length = st.1.length := by
    intro curF l; induction l with
    | nil => intro _; rfl
    | cons x r ih =>
      intro st; simp only [List.foldl_cons, ih]
      unfold vkcbBfsScanHeStep; dsimp only; split
      · split
        · exact List.length_set
        · rfl
      · rfl
  induction fuel generalizing qHead shells queue with
  | zero => rfl
  | succ k ih =>
    simp only [vkcbBfsExpandFuel]
    split
    · rw [ih]; exact hScanLen _ hes (shells, queue)
    · rfl

/-- 16. `brep_vkcb_verify_curved_stitch`: exact watertight stitch verifier & shell BFS WP proof. -/
public theorem vkcb_verify_curved_stitch_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcb_check_stitch_hes" vkcbCheckStitchHesSpec)
    (hBfs : Γ.Has "brep_vkcb_bfs_expand_shell" vkcbBfsExpandShellSpec) :
    ∀ xs m Q X, vkcbVerifyCurvedStitchSpec xs m Q X →
      Func.wp Γ brep_vkcb_verify_curved_stitch.body xs m Q X := by
  dsimp [brep_vkcb_verify_curved_stitch, vkcbVerifyCurvedStitchSpec]
  rintro ⟨hdrPtr, hesPtr, outShellPtr, qPtr, outNPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hHdrNe, hHesNe, hOutShNe, hQNe, hOutNNe, hdr, hes, R, mR, hRmR,
      hHdrRo, hLenH, hLen57, hHesRo, hMem0, hQ⟩)
  · unfold Func.wp brep_vkcb_verify_curved_stitch_body
    rcases hNull with rfl | rfl | rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  · have hHold : VkcbHold (∀ rc m',
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrCapacity ∨ rc = BitVec.ofNat 64 vkcbErrCertFail) →
        (rc = 1#64 ↔ VkcbStitchValid hdr hes ∧ hdr.nFaces ≤ hdr.queueCap) →
        (if rc = 1#64 then
            let (shells, nShells) := vkcbBfsDecomposeShells hes hdr.nFaces
            (VkcbWord64ArrayAt outShellPtr shells ⋆
              VkcbWord64Slots qPtr hdr.queueCap ⋆
              cell64 outNPtr (BitVec.ofNat 64 nShells) ⋆ R) m'
          else m' = m) → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF6 : VkcbHold (¬ VkcbStitchValid hdr hes → Q (6#64, ()) m) :=
      ⟨fun hN => hHold.val 6#64 m (Or.inr (Or.inr rfl))
        (vkcb_fail_iff (k := 6) (by decide) (by decide) fun h => hN h.1) (by simp)⟩
    have hF5 : VkcbHold (hdr.queueCap < hdr.nFaces → Q (5#64, ()) m) :=
      ⟨fun hN => hHold.val 5#64 m (Or.inr (Or.inl rfl))
        (vkcb_fail_iff (k := 5) (by decide) (by decide) fun h => by omega) (by simp)⟩
    have hEq0 : (Eq mR ⋆ (VkcbWord64Slots outShellPtr hdr.nFaces ⋆
      VkcbWord64Slots qPtr hdr.queueCap ⋆ (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0))) m := by
        fperm hMem0
    rcases hHdrRo with ⟨hnv64, hne64, hnh64, hnf64, hqc64, lnv, lne, lnh, lnf, lqc⟩
    have hHdrM : VkcbStitchHdrRoAt hdrPtr hdr m :=
      ⟨hnv64, hne64, hnh64, hnf64, hqc64, loadVal_frame hEq0 lnv, loadVal_frame hEq0 lne,
       loadVal_frame hEq0 lnh, loadVal_frame hEq0 lnf, loadVal_frame hEq0 lqc⟩
    have hHesM : ∀ (h : Nat) (hh : h < hes.length),
        VkcbStitchHeRoAt (hesPtr + BitVec.ofNat 64 (64 * h)) (hes[h]'hh) m := fun h hh => by
      rcases hHesRo h hh with ⟨a1, a2, a3, a4, a5, a6, a7, a8, l1, l2, l3, l4, l5, l6, l7, l8⟩
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, loadVal_frame hEq0 l1, loadVal_frame hEq0 l2,
        loadVal_frame hEq0 l3, loadVal_frame hEq0 l4, loadVal_frame hEq0 l5,
        loadVal_frame hEq0 l6, loadVal_frame hEq0 l7, loadVal_frame hEq0 l8⟩
    have hnfN := vkcb_bv64_ofNat_toNat hnf64
    have hnhN := vkcb_bv64_ofNat_toNat hnh64
    have hqcN := vkcb_bv64_ofNat_toNat hqc64
    unfold Func.wp brep_vkcb_verify_curved_stitch_body
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hChk
        dsimp only [vals, Arg.val, vkcbCheckStitchHesSpec]
        refine Or.inr ⟨hHdrNe, hHesNe, hdr, hes, hHdrM, hLenH, hLen57, hHesM, fun rc1 _ hIff1 => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact hF6.val fun hV => hc (hIff1.mpr hV)
          · ftactic =>
              have hStV : VkcbStitchValid hdr hes := hIff1.mp hc
              have hNfPos : 0 < hdr.nFaces := hStV.2.2.2.2.2.2.2.2.1
              have hNfMax : hdr.nFaces ≤ vkcbMaxStitch := hStV.2.2.2.2.2.2.2.2.2.1
              have lnf0 := loadVal_frame hEq0 lnf
              have lnh0 := loadVal_frame hEq0 lnh
              have lqc0 := loadVal_frame hEq0 lqc
              sym =>
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lnf0
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lnh0
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lqc0
                fsteps_nogrp
                · ftactic => rw [Nat.mod_eq_of_lt hqc64, Nat.mod_eq_of_lt hnf64] at hc
                  exact hF5.val hc
                · ftactic =>
                    rw [Nat.mod_eq_of_lt hqc64, Nat.mod_eq_of_lt hnf64] at hc
                    have hCapGe : hdr.nFaces ≤ hdr.queueCap := by omega
                    -- Init loop: out_face_shell[0..nf) = nf
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_while_nat (ts := [i64])
                          (I := fun (fBv, ()) ml =>
                            fBv.toNat ≤ hdr.nFaces ∧
                            (VkcbWord64ArrayAt outShellPtr (List.replicate fBv.toNat hdr.nFaces) ⋆
                             VkcbWord64Slots (outShellPtr + BitVec.ofNat 64 (8 * fBv.toNat))
                               (hdr.nFaces - fBv.toNat) ⋆
                             VkcbWord64Slots qPtr hdr.queueCap ⋆
                             (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆ Eq mR) ml)
                          (V := fun (fBv, ()) _ => hdr.nFaces - fBv.toNat)
                        · refine ⟨by simp [Arg.val], ?_⟩
                          have h0n : (0 : BitVec 64).toNat = 0 := rfl
                          dsimp only [vals, Arg.val]
                          rw [h0n, List.replicate_zero, Nat.mul_zero, Nat.sub_zero]
                          have hz : outShellPtr + BitVec.ofNat 64 0 = outShellPtr :=
                            BitVec.add_zero outShellPtr
                          rw [hz]; simp only [VkcbWord64ArrayAt]; fperm hMem0
                        · rintro _Jl ⟨fBv, ⟨⟩⟩ ml ⟨hfLe, hMl⟩ _hJl
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hfLt : fBv.toNat < hdr.nFaces := by
                                  rw [Nat.mod_eq_of_lt hnf64] at hc; omega
                                have hRem : hdr.nFaces - fBv.toNat = (hdr.nFaces - (fBv.toNat +
                                  1)) + 1 := by omega
                                have hLenRep : (List.replicate fBv.toNat hdr.nFaces).length =
                                  fBv.toNat :=
                                  List.length_replicate
                                have hMl' : (VkcbWord64ArrayAt outShellPtr (List.replicate fBv.toNat
                                  hdr.nFaces) ⋆
                                    VkcbWord64Slots (outShellPtr +
                                      BitVec.ofNat 64 (8 *
                                        (List.replicate fBv.toNat hdr.nFaces).length))
                                      ((hdr.nFaces - (fBv.toNat + 1)) + 1) ⋆
                                    (VkcbWord64Slots qPtr hdr.queueCap ⋆
                                     (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆
                                       Eq mR)) ml := by
                                  rw [hLenRep, ← hRem]; fperm hMl
                                obtain ⟨hOkSt, hSt⟩ := vkcb_word64Slots_store_nat_at hnf64 hMl'
                                have hAddrF := vkcb_bv64_mul_off outShellPtr fBv 8
                                rw [hLenRep] at hOkSt hSt
                                rw [← hAddrF] at hOkSt
                                have hf1 := vkcb_bv64_add1_toNat (x := fBv) (by omega)
                                sym =>
                                  fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOkSt
                                  fsteps_nogrp
                                  ftactic =>
                                    refine ⟨⟨by omega, ?_⟩, by omega⟩
                                    rw [hf1, List.replicate_succ', hAddrF]; fperm hSt
                            · ftactic =>
                                have hfEq : fBv.toNat = hdr.nFaces := by
                                  rw [Nat.mod_eq_of_lt hnf64] at hc; omega
                                rw [hfEq, Nat.sub_self] at hMl
                                simp only [VkcbWord64Slots] at hMl
                                -- Outer seed BFS loop
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_while_nat (ts := [i64, i64])
                                      (I := fun (nShBv, seedBv, ()) ml2 =>
                                        ∃ shells : List Nat,
                                          seedBv.toNat ≤ hdr.nFaces ∧
                                          nShBv.toNat ≤ seedBv.toNat ∧
                                          shells.length = hdr.nFaces ∧
                                          vkcbBfsSeedsAux hes hdr.nFaces (hdr.nFaces - seedBv.toNat)
                                            nShBv.toNat shells =
                                          vkcbBfsDecomposeShells hes hdr.nFaces ∧
                                          (VkcbWord64ArrayAt outShellPtr shells ⋆
                                           VkcbWord64Slots qPtr hdr.queueCap ⋆
                                           (fun m0 => ∃ w : BitVec 64, cell64 outNPtr w m0) ⋆
                                           Eq mR) ml2)
                                      (V := fun (_, seedBv, _) _ => hdr.nFaces - seedBv.toNat)
                                    · refine ⟨List.replicate hdr.nFaces hdr.nFaces, Nat.zero_le _,
                                        Nat.le_refl _,
                                        List.length_replicate, by simp [vkcbBfsDecomposeShells],
                                          by fperm hMl⟩
                                    · rintro _Jl ⟨nShBv, seedBv, ⟨⟩⟩ ml2 ⟨shells, hSdLe, hnShLe,
                                        hShLen, hSeedEq, hMl2⟩ _hJl
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            have hSdLt : seedBv.toNat < hdr.nFaces := by
                                              rw [Nat.mod_eq_of_lt hnf64] at hc; omega
                                            have hRemS : hdr.nFaces - seedBv.toNat =
                                                (hdr.nFaces - (seedBv.toNat + 1)) + 1 := by omega
                                            have hSeedIdx : hdr.nFaces - ((hdr.nFaces -
                                              (seedBv.toNat + 1)) + 1) =
                                                seedBv.toNat := by omega
                                            have ⟨hShSd64, lShSd⟩ := vkcb_word64Array_load (i :=
                                              seedBv.toNat)
                                              (by omega) (fperm% hMl2 : (VkcbWord64ArrayAt
                                                outShellPtr shells ⋆ _) ml2)
                                            have hAddrSd := vkcb_bv64_mul_off outShellPtr seedBv 8
                                            rw [← hAddrSd] at lShSd
                                            have hGetSd : shells.getD seedBv.toNat 0 =
                                              shells[seedBv.toNat]'(by omega) := by
                                              simp [List.getD,
                                                List.getElem?_eq_getElem (by omega : seedBv.toNat <
                                                  shells.length)]
                                            have hsd1 := vkcb_bv64_add1_toNat (x := seedBv)
                                              (by omega)
                                            apply wp_join_group (ts := [i64])
                                              (P := fun (nShNext, ()) ml3 =>
                                                ∃ shells',
                                                  nShNext.toNat ≤ seedBv.toNat + 1 ∧
                                                  shells'.length = hdr.nFaces ∧
                                                  vkcbBfsSeedsAux hes hdr.nFaces (hdr.nFaces -
                                                    (seedBv.toNat + 1))
                                                    nShNext.toNat shells' =
                                                  vkcbBfsDecomposeShells hes hdr.nFaces ∧
                                                  (VkcbWord64ArrayAt outShellPtr shells' ⋆
                                                   VkcbWord64Slots qPtr hdr.queueCap ⋆
                                                   (fun m0 => ∃ w : BitVec 64,
                                                     cell64 outNPtr w m0) ⋆
                                                   Eq mR) ml3)
                                            · rintro _Js ⟨nShNext, ⟨⟩⟩ ml3 ⟨sh', h1, h2, h3, h4⟩
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine ⟨⟨sh', by omega, by omega, h2,
                                                    by rw [hsd1]; exact h3, h4⟩, by omega⟩
                                            · intro _Js _hJs
                                              sym =>
                                                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lShSd
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hUnvis : shells.getD seedBv.toNat 0 =
                                                      hdr.nFaces := by
                                                      rw [hGetSd]; have e :=
                                                        congrArg BitVec.toNat hc
                                                      rwa [vkcb_bv64_ofNat_toNat hShSd64, hnfN] at e
                                                    have hnSh64 : nShBv.toNat < 2 ^ 64 := by omega
                                                    have hnShBvEq : nShBv =
                                                      BitVec.ofNat 64 nShBv.toNat :=
                                                        (BitVec.eq_of_toNat_eq (by simp)).symm
                                                    obtain ⟨hOkSd, hStSd⟩ :=
                                                      vkcb_word64Array_store_set
                                                      (i := seedBv.toNat) (by omega) hnSh64
                                                      (fperm% hMl2 : (VkcbWord64ArrayAt outShellPtr
                                                        shells ⋆ _) ml2)
                                                    rw [← hAddrSd] at hOkSd
                                                    rw [← hAddrSd, ← hnShBvEq] at hStSd
                                                    have hQSplit : hdr.queueCap = 1 +
                                                      (hdr.queueCap - 1) := by omega
                                                    have hStSd' : (VkcbWord64Slots qPtr 1 ⋆
                                                        (VkcbWord64Slots (qPtr +
                                                          8#64) (hdr.queueCap - 1) ⋆
                                                         VkcbWord64ArrayAt outShellPtr (shells.set
                                                           seedBv.toNat nShBv.toNat) ⋆
                                                         (fun m0 => ∃ w : BitVec 64,
                                                           cell64 outNPtr w m0) ⋆ Eq mR))
                                                        (storeMem ml2 i64 (outShellPtr +
                                                          seedBv * 8#64) nShBv) := by
                                                      have hSp : VkcbWord64Slots qPtr hdr.queueCap =
                                                          (VkcbWord64Slots qPtr 1 ⋆
                                                            VkcbWord64Slots (qPtr +
                                                              8#64) (hdr.queueCap - 1)) := by
                                                        conv => lhs; rw [hQSplit,
                                                          vkcb_word64Slots_append]
                                                      rw [hSp] at hStSd; fperm hStSd
                                                    obtain ⟨hOkQ0, hStQ0⟩ :=
                                                      vkcb_word64Slots_one_store seedBv hStSd'
                                                    have hq0Addr : qPtr + 0#64 * 8#64 = qPtr := by
                                                      simp
                                                    have hSeedBvEq : seedBv =
                                                      BitVec.ofNat 64 seedBv.toNat :=
                                                        (BitVec.eq_of_toNat_eq (by simp)).symm
                                                    rw [← hq0Addr] at hOkQ0
                                                    have hStQ0' : (cell64 qPtr (BitVec.ofNat 64
                                                      seedBv.toNat) ⋆
                                                        (VkcbWord64Slots (qPtr +
                                                          8#64) (hdr.queueCap - 1) ⋆
                                                         VkcbWord64ArrayAt outShellPtr (shells.set
                                                           seedBv.toNat nShBv.toNat) ⋆
                                                         (fun m0 => ∃ w : BitVec 64,
                                                           cell64 outNPtr w m0) ⋆ Eq mR))
                                                        (storeMem (storeMem ml2 i64 (outShellPtr +
                                                          seedBv * 8#64) nShBv)
                                                          i64 (qPtr + 0#64 * 8#64) seedBv) := by
                                                      rw [hq0Addr, ← hSeedBvEq]; exact hStQ0
                                                    sym =>
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_store64 hOkSd
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_store64 hOkQ0
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        apply wp_call_of_spec; apply hBfs
                                                        dsimp only [vals, Arg.val,
                                                          vkcbBfsExpandShellSpec]
                                                        let shells0 :=
                                                          shells.set seedBv.toNat nShBv.toNat
                                                        have hSh0Len : shells0.length =
                                                          hdr.nFaces := by
                                                            rw [List.length_set, hShLen]
                                                        have hGetSd0 : shells0.getD seedBv.toNat 0 =
                                                          nShBv.toNat := by
                                                          dsimp [shells0]
                                                          have hLt0 :
                                                            seedBv.toNat <
                                                              (shells.set seedBv.toNat
                                                                nShBv.toNat).length := by
                                                            rw [List.length_set, hShLen]
                                                            exact hSdLt
                                                          rw [List.getD,
                                                            List.getElem?_eq_getElem hLt0,
                                                            Option.getD_some, List.getElem_set_self]
                                                        obtain ⟨mMain, mRest2, hu2, hdj2, hMain,
                                                          hRest2⟩ := sep_iff.mp (fperm% hStQ0' :
                                                          ((VkcbWord64ArrayAt outShellPtr shells0 ⋆
                                                            cell64 qPtr (BitVec.ofNat 64
                                                              seedBv.toNat) ⋆
                                                            VkcbWord64Slots (qPtr +
                                                              8#64) (hdr.queueCap - 1)) ⋆
                                                           ((fun m0 => ∃ w : BitVec 64,
                                                             cell64 outNPtr w m0) ⋆ Eq mR)) _)
                                                        have hEqR2 : (Eq mR ⋆ (fun m0 =>
                                                          ∃ w : BitVec 64,
                                                            cell64 outNPtr w m0)) mRest2 := by
                                                          fperm hRest2
                                                        have hMemBfs : (VkcbWord64ArrayAt
                                                          outShellPtr shells0 ⋆
                                                            cell64 qPtr (BitVec.ofNat 64
                                                              seedBv.toNat) ⋆
                                                            VkcbWord64Slots (qPtr +
                                                              8#64) (hdr.queueCap - 1) ⋆ Eq mRest2)
                                                            (storeMem (storeMem ml2 i64 (outShellPtr
                                                              + seedBv * 8#64) nShBv)
                                                              i64 (qPtr + 0#64 * 8#64) seedBv) := by
                                                          have hSep := sep_iff.mpr ⟨mMain, mRest2,
                                                            hu2, hdj2, hMain, rfl⟩
                                                          fperm hSep
                                                        refine ⟨hes, shells0, seedBv.toNat,
                                                          hdr.queueCap,
                                                          ((fun m0 => ∃ w : BitVec 64,
                                                            cell64 outNPtr w m0) ⋆ Eq mR), mRest2,
                                                          hRest2, ?_, hLen57, ?_, by omega,
                                                          by unfold vkcbMaxStitch; omega,
                                                          by omega, by omega, by omega,
                                                          hGetSd0, ?_, hMemBfs,
                                                          fun rcB ml3 hrcB hMl3 => ?_⟩
                                                        · rw [hnhN, hLenH]
                                                        · rw [hnfN, hSh0Len]
                                                        · intro h hh
                                                          have hAll := hStV.2.2.2.2.2.2.2.2.2.2 h hh
                                                          rcases hHesRo h hh with ⟨a1, a2, a3, a4,
                                                            a5, a6, a7, a8, l1, l2, l3, l4, l5, l6,
                                                              l7, l8⟩
                                                          exact ⟨by omega, by omega, a1, a2, a3, a4,
                                                            a5, a6, a7, a8,
                                                            loadVal_frame hEqR2 l1,
                                                              loadVal_frame hEqR2 l2,
                                                            loadVal_frame hEqR2 l3,
                                                              loadVal_frame hEqR2 l4,
                                                            loadVal_frame hEqR2 l5,
                                                              loadVal_frame hEqR2 l6,
                                                            loadVal_frame hEqR2 l7,
                                                              loadVal_frame hEqR2 l8⟩
                                                        · have hnSh1 := vkcb_bv64_add1_toNat (x :=
                                                            nShBv)
                                                            (by omega)
                                                          have hExpLen : (vkcbBfsExpandFuel hes
                                                            hdr.nFaces nShBv.toNat hdr.nFaces 0
                                                              shells0 [seedBv.toNat]).1.length =
                                                                hdr.nFaces := by
                                                            rw [vkcb_bfsExpandFuel_len, hSh0Len]
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              rw [hRemS] at hSeedEq
                                                              simp only [vkcbBfsSeedsAux, hSeedIdx,
                                                                hUnvis, ↓reduceIte] at hSeedEq
                                                              refine ⟨(vkcbBfsExpandFuel hes
                                                                hdr.nFaces nShBv.toNat hdr.nFaces 0
                                                                  shells0 [seedBv.toNat]).1,
                                                                by omega, hExpLen, ?_, ?_⟩
                                                              · rw [hnSh1]; exact hSeedEq
                                                              · rw [hSh0Len] at hMl3; fperm hMl3
                                                · ftactic =>
                                                    have hVis : shells.getD seedBv.toNat 0 ≠
                                                      hdr.nFaces := fun e => by
                                                      apply hc; apply BitVec.eq_of_toNat_eq
                                                      rw [vkcb_bv64_ofNat_toNat hShSd64, hnfN,
                                                        ← hGetSd, e]
                                                    rw [hRemS] at hSeedEq
                                                    simp only [vkcbBfsSeedsAux, hSeedIdx, hVis,
                                                      ↓reduceIte] at hSeedEq
                                                    exact ⟨shells, by omega, hShLen, hSeedEq, hMl2⟩
                                        · ftactic =>
                                            have hSdEq : seedBv.toNat = hdr.nFaces := by
                                              rw [Nat.mod_eq_of_lt hnf64] at hc; omega
                                            rw [hSdEq, Nat.sub_self] at hSeedEq
                                            simp only [vkcbBfsSeedsAux] at hSeedEq
                                            have hOutSlot : (VkcbWord64Slots outNPtr 1 ⋆
                                                VkcbWord64ArrayAt outShellPtr shells ⋆
                                                VkcbWord64Slots qPtr hdr.queueCap ⋆ Eq mR) ml2 := by
                                              simp only [VkcbWord64Slots]; fperm hMl2
                                            obtain ⟨hOkN, hStN⟩ :=
                                              vkcb_word64Slots_one_store nShBv (fperm% hOutSlot :
                                                (VkcbWord64Slots outNPtr 1 ⋆ _) ml2)
                                            sym =>
                                              fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOkN
                                              fsteps_nogrp
                                              ftactic =>
                                                apply hHold.val 1#64 _ (Or.inl rfl)
                                                  ⟨fun _ => ⟨hStV, hCapGe⟩, fun _ => rfl⟩
                                                simp only [↓reduceIte, ← hSeedEq]
                                                have hnShBvEq : BitVec.ofNat 64 nShBv.toNat =
                                                  nShBv := BitVec.eq_of_toNat_eq (by simp)
                                                have hFin := vkcb_sep_eq_weaken (fperm% hStN :
                                                  ((VkcbWord64ArrayAt outShellPtr shells ⋆
                                                    VkcbWord64Slots qPtr hdr.queueCap ⋆
                                                    cell64 outNPtr nShBv) ⋆ Eq mR) _) hRmR
                                                have hFin' : ((VkcbWord64ArrayAt outShellPtr shells
                                                  ⋆
                                                    VkcbWord64Slots qPtr hdr.queueCap ⋆
                                                    cell64 outNPtr (BitVec.ofNat 64 nShBv.toNat)) ⋆
                                                      R)
                                                    (storeMem ml2 i64 outNPtr nShBv) := by
                                                      rw [hnShBvEq]; exact hFin
                                                fperm hFin'

#assert_std3 vkcb_check_stitch_hes_wp
#assert_std3 vkcb_bfs_expand_shell_wp
#assert_std3 vkcb_verify_curved_stitch_wp

end LeanQbe.T.Examples.BRep.Proofs
