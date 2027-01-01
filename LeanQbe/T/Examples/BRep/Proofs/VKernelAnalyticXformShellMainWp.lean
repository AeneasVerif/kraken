/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticXform
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformSurfCsgWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticXformShellWp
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
# FrameCalc V2.10 Shell Transform Main Export WP Proof (`12`) for Stage P2
  (`BRep/Proofs/VKernelAnalyticXformShellMainWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) Tier-1 total-
correctness WP proof for Function `12`:
- `vkax_xform_shell_wp` (**[EXPORT 4]**)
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
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticXform
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Store Constructors & Helpers for Shell Topology (`hes..solids`, `out_hdr`) -/

private theorem vkax_stepHeAt_of_stores {p : BitVec 64} {he : VkabStepHeModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : he.geomEdgeId < 2 ^ 32) (h1 : he.sense < 2 ^ 32) (h2 : he.loopId < 2 ^ 32)
    (h3 : he.twin < 2 ^ 32) (h4 : he.next < 2 ^ 32) (h5 : he.prev < 2 ^ 32)
    (h6 : he.shellId < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 he.geomEdgeId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 he.sense) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 he.loopId) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 he.twin) ⋆
           cell (t := i32) (p + 16#64) (BitVec.ofNat 32 he.next) ⋆
           cell (t := i32) (p + 20#64) (BitVec.ofNat 32 he.prev) ⋆
           cell (t := i32) (p + 24#64) (BitVec.ofNat 32 he.shellId) ⋆
           cell (t := i32) (p + 28#64) 0#32 ⋆ R) m) :
    (VkaxStepHeAt p he ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
    cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) _ ⋆
    cell (t := i32) (p + 24#64) _ ⋆ cell (t := i32) (p + 28#64) 0#32) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, h5, h6, hx⟩

private theorem vkax_stepLoopAt_of_stores {p : BitVec 64} {lp : VkabStepLoopModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : lp.heStart < 2 ^ 32) (h1 : lp.heCnt < 2 ^ 32)
    (h2 : lp.isOuter < 2 ^ 32) (h3 : lp.faceId < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 lp.heStart) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 lp.heCnt) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 lp.isOuter) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 lp.faceId) ⋆ R) m) :
    (VkaxStepLoopAt p lp ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, hx⟩

private theorem vkax_faceAt_of_stores {p : BitVec 64} {fc : VkabFaceModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : fc.faceId < 2 ^ 64) (h1 : fc.shellId < 2 ^ 64) (h2 : fc.surfId < 2 ^ 64)
    (h3 : fc.orient < 2 ^ 64) (h4 : fc.loopStart < 2 ^ 64) (h5 : fc.loopCnt < 2 ^ 64)
    (h6 : fc.coneROrigS < 2 ^ 64) (h7 : fc.coneSemiS < 2 ^ 64)
    (hC : (cell64 p (BitVec.ofNat 64 fc.faceId) ⋆
           cell64 (p + 8#64) (BitVec.ofNat 64 fc.shellId) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 fc.surfId) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 fc.orient) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 fc.loopStart) ⋆
           cell64 (p + 40#64) (BitVec.ofNat 64 fc.loopCnt) ⋆
           cell64 (p + 48#64) (BitVec.ofNat 64 fc.coneROrigS) ⋆
           cell64 (p + 56#64) (BitVec.ofNat 64 fc.coneSemiS) ⋆ R) m) :
    (VkaxFaceAt p fc ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
    cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
    cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, h5, h6, h7, hx⟩

private theorem vkax_stepShellAt_of_stores {p : BitVec 64} {sh : VkabStepShellModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : sh.shellId < 2 ^ 32) (h1 : sh.solidId < 2 ^ 32) (h2 : sh.isVoid < 2 ^ 32)
    (h3 : sh.faceStart < 2 ^ 32) (h4 : sh.faceCnt < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 sh.shellId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 sh.solidId) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 sh.isVoid) ⋆
           cell (t := i32) (p + 12#64) (BitVec.ofNat 32 sh.faceStart) ⋆
           cell (t := i32) (p + 16#64) (BitVec.ofNat 32 sh.faceCnt) ⋆
           cell (t := i32) (p + 20#64) 0#32 ⋆ cell64 (p + 24#64) 0#64 ⋆ R) m) :
    (VkaxStepShellAt p sh ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) _ ⋆
    cell (t := i32) (p + 16#64) _ ⋆ cell (t := i32) (p + 20#64) 0#32 ⋆ cell64 (p + 24#64) 0#64) ⋆
      R) m)
    fun _ hx => ⟨h0, h1, h2, h3, h4, hx⟩

private theorem vkax_stepSolidAt_of_stores {p : BitVec 64} {so : VkabStepSolidModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h0 : so.solidId < 2 ^ 32) (h1 : so.shellStart < 2 ^ 32) (h2 : so.shellCnt < 2 ^ 32)
    (hC : (cell (t := i32) p (BitVec.ofNat 32 so.solidId) ⋆
           cell (t := i32) (p + 4#64) (BitVec.ofNat 32 so.shellStart) ⋆
           cell (t := i32) (p + 8#64) (BitVec.ofNat 32 so.shellCnt) ⋆
           cell (t := i32) (p + 12#64) 0#32 ⋆ R) m) :
    (VkaxStepSolidAt p so ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell (t := i32) p _ ⋆ cell (t := i32) (p + 4#64) _ ⋆
    cell (t := i32) (p + 8#64) _ ⋆ cell (t := i32) (p + 12#64) 0#32) ⋆ R) m)
    fun _ hx => ⟨h0, h1, h2, hx⟩

private theorem vkax_shellHdrAt_of_stores {p : BitVec 64} {h : VkabShellHdrModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hR : h.nVerts < 2 ^ 64 ∧ h.nSurfs < 2 ^ 64 ∧ h.nCtrlPts < 2 ^ 64 ∧ h.nKnots < 2 ^ 64 ∧
          h.nPcurvePts < 2 ^ 64 ∧ h.nPcurves < 2 ^ 64 ∧ h.nEdges < 2 ^ 64 ∧ h.nHes < 2 ^ 64 ∧
          h.nLoops < 2 ^ 64 ∧ h.nFaces < 2 ^ 64 ∧ h.nShells < 2 ^ 64 ∧ h.nSolids < 2 ^ 64 ∧
          h.coordScale < 2 ^ 64 ∧ h.flags < 2 ^ 64)
    (hC : (cell64 p (BitVec.ofNat 64 h.nVerts) ⋆
           cell64 (p + 8#64) (BitVec.ofNat 64 h.nSurfs) ⋆
           cell64 (p + 16#64) (BitVec.ofNat 64 h.nCtrlPts) ⋆
           cell64 (p + 24#64) (BitVec.ofNat 64 h.nKnots) ⋆
           cell64 (p + 32#64) (BitVec.ofNat 64 h.nPcurvePts) ⋆
           cell64 (p + 40#64) (BitVec.ofNat 64 h.nPcurves) ⋆
           cell64 (p + 48#64) (BitVec.ofNat 64 h.nEdges) ⋆
           cell64 (p + 56#64) (BitVec.ofNat 64 h.nHes) ⋆
           cell64 (p + 64#64) (BitVec.ofNat 64 h.nLoops) ⋆
           cell64 (p + 72#64) (BitVec.ofNat 64 h.nFaces) ⋆
           cell64 (p + 80#64) (BitVec.ofNat 64 h.nShells) ⋆
           cell64 (p + 88#64) (BitVec.ofNat 64 h.nSolids) ⋆
           cell64 (p + 96#64) (BitVec.ofNat 64 h.coordScale) ⋆
           cell64 (p + 104#64) (BitVec.ofNat 64 h.flags) ⋆ R) m) :
    (VkaxShellHdrAt p h ⋆ R) m :=
  vkax_sep_weaken_l' (fperm% hC : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆ cell64 (p + 16#64) _ ⋆
    cell64 (p + 24#64) _ ⋆ cell64 (p + 32#64) _ ⋆ cell64 (p + 40#64) _ ⋆
    cell64 (p + 48#64) _ ⋆ cell64 (p + 56#64) _ ⋆ cell64 (p + 64#64) _ ⋆
    cell64 (p + 72#64) _ ⋆ cell64 (p + 80#64) _ ⋆ cell64 (p + 88#64) _ ⋆
    cell64 (p + 96#64) _ ⋆ cell64 (p + 104#64) _) ⋆ R) m)
    fun _ hx => ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hR.2.2.2.2.2.2.2.2.2.2.2.2.2, hx⟩

private theorem vkax_wp_zext32_64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.zeroExtend 64 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (a, ()) } k) m := hk

private theorem vkax_wp_trunc64_32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.setWidth 32 a.val, ())) m) :
    wp Γ Q X (Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (a, ()) } k) m := hk

private theorem vkax_bv32_sub1_eq (s : Nat) (hs : s ≤ 1) :
    BitVec.setWidth 32 ((1 : BitVec 64) - BitVec.zeroExtend 64 (BitVec.ofNat 32 s)) =
      BitVec.ofNat 32 (1 - s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat,
      show (1 : BitVec 64).toNat = 1 from rfl]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

private theorem vkax_fail_rc_iff {rc : BitVec 64} {P : Prop} (hNe : rc ≠ 1#64) (hNot : ¬ P) :
    rc = 1#64 ↔ P :=
  ⟨fun h => absurd h hNe, fun h => absurd h hNot⟩

private theorem vkax_u64_eq0_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; decide
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this; exact h this

private theorem vkax_u64_ugt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = decide (b < a) := by
  rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem vkax_wp_load64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {base off val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]}
    (hMem : (P ⋆ Eq mR) m) (hL : loadVal mR i64 (base + off) = some val)
    (hk : wp Γ Q X (k val) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.imm off, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) k) m := by
  apply vkax_wp_add64; apply vkax_wp_load64 (vkax_load_from_eq hMem hL); exact hk

private theorem vkax_wp_ptr_nn {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {base off ptr : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hMem : (P ⋆ Eq mR) m) (hl : loadVal mR i64 (base + off) = some ptr) (hne : ptr ≠ 0#64)
    (hk : wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.imm off, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var ld, Arg.imm 0, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) eT eF) m := by
  apply vkax_wp_load64_off hMem hl
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hT => ?_, fun _ => hk⟩
  dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact absurd hT hne

private theorem vkax_wp_opt_nn {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {cnt : Nat} {base off ptr : BitVec 64} {eT eF : Expr Val Cont [i64]}
    (hMem : (P ⋆ Eq mR) m) (hc64 : cnt < 2 ^ 64)
    (hl : loadVal mR i64 (base + off) = some ptr) (hne : cnt > 0 → ptr ≠ 0#64)
    (hk : wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => eF) Blocks.nil) fun Js =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 cnt), Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var base, Arg.imm off, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var ld, Arg.imm 0, ()) } fun c2 =>
          Expr.jnz (Arg.var c2.fst) eT (Expr.jump Js.fst PUnit.unit))
         (Expr.jump Js.fst PUnit.unit)) m := by
  apply wp_join_group (ts := []) (P := fun () m1 => m = m1)
  · rintro _J ⟨⟩ _ rfl; exact hk
  · intro _J _hJ
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hGt => ?_, fun _ => by rw [wp_jump]; exact _hJ () m rfl⟩
    dsimp only [Arg.val] at hGt
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at hGt
    exact vkax_wp_ptr_nn hMem hl (hne hGt) (by rw [wp_jump]; exact _hJ () m rfl)

private theorem vkax_wp_cap_chk {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {cnt cap : Nat} {base off : BitVec 64} {eF : Expr Val Cont [i64]}
    (hMem : (P ⋆ Eq mR) m) (hc64 : cnt < 2 ^ 64) (hcap56 : cap < 2 ^ 56)
    (hl : loadVal mR i64 (base + off) = some (BitVec.ofNat 64 cap))
    (hBad : cap < cnt → Q (5#64, ()) m) (hk : cnt ≤ cap → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.imm off, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 cnt), Arg.var ld, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ())) eF) m := by
  apply vkax_wp_load64_off hMem hl
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [vkax_u64_ugt_iff hc64 (by omega), wp_jnz]
  refine ⟨fun hT => ?_, fun hF => ?_⟩
  · dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact hBad hT
  · dsimp only [Arg.val] at hF; rw [decide_eq_false_iff_not] at hF; exact hk (by omega)

private theorem vkax_wp_store64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {P : Mem 64 → Prop} {base off old new : BitVec 64} {k : Expr Val Cont [i64]}
    (hMem : (cell64 (base + off) old ⋆ P) m)
    (hk : ∀ m', (cell64 (base + off) new ⋆ P) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var base, Arg.imm off, ()) } fun p =>
       Expr.store (t := i64) (Arg.var new) (Arg.var p.fst) k) m := by
  apply vkax_wp_add64; exact vkax_wp_store64_cell hMem hk

private theorem vkax_wp_store32_arr_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {bufPtr bufOff arrPtr idx stride fOff : BitVec 64} {old : BitVec 32}
    {k : Expr Val Cont [i64]} {offVal : BitVec 64}
    (hMul : idx * stride = offVal)
    (hMem : (cell (t := i32) (arrPtr + offVal + fOff) old ⋆ P ⋆ Eq mR) m)
    (hBuf : loadVal mR i64 (bufPtr + bufOff) = some arrPtr)
    (hk : ∀ m', (cell (t := i32) (arrPtr + offVal + fOff) 0#32 ⋆ P ⋆ Eq mR) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bufPtr, Arg.imm bufOff, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun a =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var idx, Arg.imm stride, ()) } fun m1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var a, Arg.var m1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm fOff, ()) } fun p3 =>
       Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p3.fst) k) m := by
  apply vkax_wp_add64
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) hBuf)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [hMul]
  refine vkax_wp_store32_cell (fperm% hMem : (cell (t := i32) (arrPtr + offVal + fOff) old ⋆
    (P ⋆ Eq mR)) m)
    fun m' hm' => hk m' (by fperm hm')

private theorem vkax_wp_store64_arr_zero {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {bufPtr bufOff arrPtr idx stride fOff : BitVec 64} {old : BitVec 64}
    {k : Expr Val Cont [i64]} {offVal : BitVec 64}
    (hMul : idx * stride = offVal)
    (hMem : (cell64 (arrPtr + offVal + fOff) old ⋆ P ⋆ Eq mR) m)
    (hBuf : loadVal mR i64 (bufPtr + bufOff) = some arrPtr)
    (hk : ∀ m', (cell64 (arrPtr + offVal + fOff) 0#64 ⋆ P ⋆ Eq mR) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var bufPtr, Arg.imm bufOff, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun a =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var idx, Arg.imm stride, ()) } fun m1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var a, Arg.var m1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm fOff, ()) } fun p3 =>
       Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p3.fst) k) m := by
  apply vkax_wp_add64
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hMem) hBuf)
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [hMul]
  refine vkax_wp_store64_cell (fperm% hMem : (cell64 (arrPtr + offVal + fOff) old ⋆ (P ⋆ Eq mR)) m)
    fun m' hm' => hk m' (by fperm hm')

private theorem vkax_xform_geom_len {mat : VkaxMat3Model} {sh : VkabShellModel}
    {outC : VkaxShellCaps}
    (hLen : sh.verts.length = sh.hdr.nVerts ∧ sh.surfs.length = sh.hdr.nSurfs ∧
      sh.ctrlPts.length = sh.hdr.nCtrlPts ∧ sh.knots.length = sh.hdr.nKnots ∧
      sh.pcurvePts.length = sh.hdr.nPcurvePts ∧ sh.pcurves.length = sh.hdr.nPcurves ∧
      sh.edges.length = sh.hdr.nEdges)
    (hC : VkaxShellCapsOk sh.hdr outC) :
    (vkaxXformShell mat sh).verts.length ≤ outC.vertsCap ∧
    (vkaxXformShell mat sh).surfs.length ≤ outC.surfsCap ∧
    (vkaxXformShell mat sh).ctrlPts.length ≤ outC.ctrlCap ∧
    (vkaxXformShell mat sh).knots.length ≤ outC.knotsCap ∧
    (vkaxXformShell mat sh).pcurvePts.length ≤ outC.pcurvePtCap ∧
    (vkaxXformShell mat sh).pcurves.length ≤ outC.pcurvesCap ∧
    (vkaxXformShell mat sh).edges.length ≤ outC.edgesCap := by
  dsimp only [vkaxXformShell]; simp only [List.length_map, List.length_range]
  exact ⟨hLen.1.symm ▸ hC.1, hLen.2.1.symm ▸ hC.2.1, hLen.2.2.1.symm ▸ hC.2.2.1,
    hLen.2.2.2.1.symm ▸ hC.2.2.2.1, hLen.2.2.2.2.1.symm ▸ hC.2.2.2.2.1,
    hLen.2.2.2.2.2.1.symm ▸ hC.2.2.2.2.2.1, hLen.2.2.2.2.2.2.symm ▸ hC.2.2.2.2.2.2.1⟩

private theorem vkax_hdr_succ_lt {n : Nat} (h : n ≤ vkabMaxCount) (i : BitVec 64)
    (hi : i.toNat < n) : (i + 1 : BitVec 64).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold vkabMaxCount at h; omega)]

private theorem vkax_hdr_bounds_check {sh : VkabShellModel}
    (hLen : sh.verts.length = sh.hdr.nVerts ∧ sh.surfs.length = sh.hdr.nSurfs ∧
      sh.ctrlPts.length = sh.hdr.nCtrlPts ∧ sh.knots.length = sh.hdr.nKnots ∧
      sh.pcurvePts.length = sh.hdr.nPcurvePts ∧ sh.pcurves.length = sh.hdr.nPcurves ∧
      sh.edges.length = sh.hdr.nEdges ∧ sh.hes.length = sh.hdr.nHes ∧
      sh.loops.length = sh.hdr.nLoops ∧ sh.faces.length = sh.hdr.nFaces ∧
      sh.shells.length = sh.hdr.nShells ∧ sh.solids.length = sh.hdr.nSolids)
    (hB : 0 < sh.hdr.nVerts ∧ sh.hdr.nVerts ≤ vkabMaxCount ∧
      0 < sh.hdr.nSurfs ∧ sh.hdr.nSurfs ≤ vkabMaxCount ∧
      sh.hdr.nCtrlPts ≤ vkabMaxCount ∧ sh.hdr.nKnots ≤ vkabMaxCount ∧
      sh.hdr.nPcurvePts ≤ vkabMaxCount ∧ sh.hdr.nPcurves ≤ vkabMaxCount ∧
      0 < sh.hdr.nEdges ∧ sh.hdr.nEdges ≤ vkabMaxCount ∧
      0 < sh.hdr.nHes ∧ sh.hdr.nHes ≤ vkabMaxCount ∧
      0 < sh.hdr.nLoops ∧ sh.hdr.nLoops ≤ vkabMaxCount ∧
      0 < sh.hdr.nFaces ∧ sh.hdr.nFaces ≤ vkabMaxCount ∧
      0 < sh.hdr.nShells ∧ sh.hdr.nShells ≤ vkabMaxCount ∧
      0 < sh.hdr.nSolids ∧ sh.hdr.nSolids ≤ vkabMaxCount ∧
      0 < sh.hdr.coordScale ∧ sh.hdr.coordScale ≤ vkabMaxScaleMul) :
    VkaxShellHdrOk sh :=
  ⟨hB.1, hB.2.1, hLen.1, hB.2.2.1, hB.2.2.2.1, hLen.2.1,
   hB.2.2.2.2.1, hLen.2.2.1, hB.2.2.2.2.2.1, hLen.2.2.2.1,
   hB.2.2.2.2.2.2.1, hLen.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hLen.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1, hLen.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1, hLen.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLen.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLen.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hLen.2.2.2.2.2.2.2.2.2.2.1,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   hLen.2.2.2.2.2.2.2.2.2.2.2,
   hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem vkax_wp_hdr_range {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {lo hi : Nat} {eF : Expr Val Cont [i64]}
    (hn64 : n < 2 ^ 64) (hhi64 : hi < 2 ^ 64)
    (hBad : (n = 0 ∨ hi < n) → Q (3#64, ()) m)
    (hk : (0 < n ∧ n ≤ hi) → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 n), Arg.imm 0, ()) } fun c1 =>
       Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (Arg.var (BitVec.ofNat 64 n), Arg.imm (BitVec.ofNat 64 hi), ()) }
          fun c2 => Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ())) eF)) m := by
  let _ := lo
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun h0 => ?_, fun hNz => ?_⟩
  · dsimp only [Arg.val] at h0; rw [decide_eq_true_iff] at h0
    have hn0 : n = 0 := by
      have := congrArg BitVec.toNat h0; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
      exact this
    exact hBad (Or.inl hn0)
  · dsimp only [Arg.val] at hNz; rw [decide_eq_false_iff_not] at hNz
    have hnPos : 0 < n := Classical.byContradiction fun h => hNz (by rw [show n = 0 by omega]; rfl)
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [vkax_u64_ugt_iff hn64 hhi64, wp_jnz]
    refine ⟨fun hGt => ?_, fun hLe => ?_⟩
    · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt; exact hBad (Or.inr hGt)
    · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe; exact hk ⟨hnPos, by omega⟩

private theorem vkax_wp_hdr_max {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n hi : Nat} {eF : Expr Val Cont [i64]}
    (hn64 : n < 2 ^ 64) (hhi64 : hi < 2 ^ 64)
    (hBad : hi < n → Q (3#64, ()) m) (hk : n ≤ hi → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var (BitVec.ofNat 64 n), Arg.imm (BitVec.ofNat 64 hi), ()) }
       fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) eF) m := by
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [vkax_u64_ugt_iff hn64 hhi64, wp_jnz]
  refine ⟨fun hGt => ?_, fun hLe => ?_⟩
  · dsimp only [Arg.val] at hGt; rw [decide_eq_true_iff] at hGt; exact hBad hGt
  · dsimp only [Arg.val] at hLe; rw [decide_eq_false_iff_not] at hLe; exact hk (by omega)

private theorem vkax_wp_ptr_block12 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hdrPtr bPtr : BitVec 64} {bp : VkaxShellPtrs} {bc : VkaxShellCaps}
    {h : VkabShellHdrModel} {eF : Expr Val Cont [i64]}
    (hHdr : VkaxShellHdrRoAt hdrPtr h m)
    (hRo : VkaxShellBufsDescRoAt bPtr bp bc m)
    (hOptNe : (h.nCtrlPts > 0 → bp.ctrlPts ≠ 0#64) ∧ (h.nKnots > 0 → bp.knots ≠ 0#64) ∧
      (h.nPcurvePts > 0 → bp.pcurvePts ≠ 0#64) ∧ (h.nPcurves > 0 → bp.pcurves ≠ 0#64))
    (hk : wp Γ Q X eF m) :
    let chk (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bPtr, Arg.imm off, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
        (Arg.var ld, Arg.imm 0, ()) } fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) nxt
    let chkOpt (hOff off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => nxt) Blocks.nil) fun Js =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var hdrPtr, Arg.imm hOff, ()) } fun ph =>
      Expr.load i64 (Arg.var ph.fst) fun cnt =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                  args := (Arg.var cnt, Arg.imm 0, ()) } fun c1 =>
      Expr.jnz (Arg.var c1.fst)
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
          (Arg.var bPtr, Arg.imm off, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
           (Arg.var ld, Arg.imm 0, ()) } fun c2 =>
         Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ())) (Expr.jump Js.fst PUnit.unit))
        (Expr.jump Js.fst PUnit.unit)
    wp Γ Q X
      (Expr.load i64 (Arg.var bPtr) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
         (Arg.var ld, Arg.imm 0, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ()))
         (chk 16 (chk 96 (chk 112 (chk 128 (chk 144 (chk 160 (chk 176
           (chkOpt 16 32 (chkOpt 24 48 (chkOpt 32 64 (chkOpt 40 80 eF)))))))))))) m := by
  have hMem : (emp ⋆ Eq m) m := by rw [emp_sep]
  rcases hHdr with ⟨_, _, hncp64, hnk64, hnpp64, hnpc64, _, _, _, _, _, _, _, _,
    _, _, lhNCp, lhNK, lhNPp, lhNPc, _⟩
  rcases hRo with ⟨hVNe, hSuNe, hENe, hHeNe, hLNe, hFNe, hShNe, hSoNe,
    _, _, _, _, _, _, _, _, _, _, _, _, _,
    lV, _, lSu, _, lCp, _, lK, _, lPp, _, lPc, _, lE, _, lHe, _, lL, _, lF, _, lSh, _, lSo, _⟩
  apply vkax_wp_load64 lV
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hT =>
    by dsimp only [Arg.val] at hT; rw [decide_eq_true_iff] at hT; exact absurd hT hVNe, fun _ => ?_⟩
  apply vkax_wp_ptr_nn hMem lSu hSuNe; apply vkax_wp_ptr_nn hMem lE hENe
  apply vkax_wp_ptr_nn hMem lHe hHeNe; apply vkax_wp_ptr_nn hMem lL hLNe
  apply vkax_wp_ptr_nn hMem lF hFNe; apply vkax_wp_ptr_nn hMem lSh hShNe
  apply vkax_wp_ptr_nn hMem lSo hSoNe
  have hOpt : ∀ {hOff off : BitVec 64} {cnt : Nat} {ptr : BitVec 64} {nxt : Expr Val Cont [i64]},
      cnt < 2 ^ 64 → loadVal m i64 (hdrPtr + hOff) = some (BitVec.ofNat 64 cnt) →
      loadVal m i64 (bPtr + off) = some ptr → (cnt > 0 → ptr ≠ 0#64) → wp Γ Q X nxt m →
      wp Γ Q X
        (Expr.group (fun _ => Blocks.cons (fun (_ : Tup Val []) => nxt) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var hdrPtr, Arg.imm hOff, ()) } fun ph =>
         Expr.load i64 (Arg.var ph.fst) fun c =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var c, Arg.imm 0, ()) } fun c1 =>
         Expr.jnz (Arg.var c1.fst)
           (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var bPtr, Arg.imm off, ()) } fun p =>
            Expr.load i64 (Arg.var p.fst) fun ld =>
            Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                        args := (Arg.var ld, Arg.imm 0, ()) } fun c2 =>
            Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ())) (Expr.jump Js.fst PUnit.unit))
           (Expr.jump Js.fst PUnit.unit)) m := by
    intro hOff off cnt ptr nxt h64 lh lb hne hnxt
    apply wp_join_group (ts := []) (P := fun () m' => m' = m)
    · rintro _Js ⟨⟩ _ rfl; exact hnxt
    · intro _Js _hJs
      apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 lh
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [BitVec.ult_eq_decide, vkax_bv64_ofNat_toNat h64, show (0 : BitVec 64).toNat = 0 from rfl,
          wp_jnz]
      refine ⟨fun hPos => ?_, fun _ => by rw [wp_jump]; exact _hJs () m rfl⟩
      dsimp only [Arg.val] at hPos; rw [decide_eq_true_iff] at hPos
      apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 lb
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      exact ⟨fun h0 => by
        dsimp only [Arg.val] at h0; rw [decide_eq_true_iff] at h0; exact absurd h0 (hne hPos),
        fun _ => by rw [wp_jump]; exact _hJs () m rfl⟩
  apply hOpt hncp64 lhNCp lCp hOptNe.1
  apply hOpt hnk64 lhNK lK hOptNe.2.1
  apply hOpt hnpp64 lhNPp lPp hOptNe.2.2.1
  exact hOpt hnpc64 lhNPc lPc hOptNe.2.2.2 hk

private theorem vkax_wp_cap_block12 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hdrPtr bPtr : BitVec 64} {bp : VkaxShellPtrs} {bc : VkaxShellCaps}
    {h : VkabShellHdrModel} {eF : Expr Val Cont [i64]}
    (hHdr : VkaxShellHdrRoAt hdrPtr h m) (hRo : VkaxShellBufsDescRoAt bPtr bp bc m)
    (hBad : ¬ VkaxShellCapsOk h bc → Q (5#64, ()) m)
    (hk : VkaxShellCapsOk h bc → wp Γ Q X eF m) :
    let chk (hOff off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var hdrPtr, Arg.imm hOff, ()) } fun ph =>
      Expr.load i64 (Arg.var ph.fst) fun cnt =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bPtr, Arg.imm off, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                  args := (Arg.var cnt, Arg.var ld, ()) } fun c =>
      Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ())) nxt
    wp Γ Q X
      (Expr.load i64 (Arg.var hdrPtr) fun cnt0 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var bPtr, Arg.imm 8, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var cnt0, Arg.var ld, ()) } fun c =>
       Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 5, ()))
         (chk 8 24 (chk 16 40 (chk 24 56 (chk 32 72 (chk 40 88 (chk 48 104
           (chk 56 120 (chk 64 136 (chk 72 152 (chk 80 168 (chk 88 184 eF)))))))))))) m := by
  have hMem : (emp ⋆ Eq m) m := by rw [emp_sep]
  rcases hHdr with ⟨hnv64, hnsu64, hncp64, hnk64, hnpp64, hnpc64, hne64, hnhe64,
    hnl64, hnf64, hnsh64, hnso64, _, _,
    lhNV, lhNSu, lhNCp, lhNK, lhNPp, lhNPc, lhNE, lhNHe, lhNL, lhNF, lhNSh, lhNSo, _, _⟩
  rcases hRo with ⟨_, _, _, _, _, _, _, _,
    hVC, hSuC, hCpC, hKC, hPpC, hPcC, hEC, hHeC, hLC, hFC, hShC, hSoC, _,
    _, lVC, _, lSuC, _, lCpC, _, lKC, _, lPpC, _, lPcC, _, lEC, _, lHeC, _, lLC, _, lFC, _, lShC, _,
    lSoC⟩
  apply vkax_wp_load64 lhNV
  apply vkax_wp_cap_chk hMem hnv64 hVC lVC (fun hlt => hBad fun hO => by have := hO.1; omega)
  intro c1
  have hStep : ∀ {hOff off : BitVec 64} {cnt cap : Nat} {nxt : Expr Val Cont [i64]},
      cnt < 2 ^ 64 → cap < 2 ^ 56 →
      loadVal m i64 (hdrPtr + hOff) = some (BitVec.ofNat 64 cnt) →
      loadVal m i64 (bPtr + off) = some (BitVec.ofNat 64 cap) →
      (cap < cnt → Q (5#64, ()) m) → (cnt ≤ cap → wp Γ Q X nxt m) →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var hdrPtr, Arg.imm hOff, ()) } fun ph =>
         Expr.load i64 (Arg.var ph.fst) fun c =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var bPtr, Arg.imm off, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                     args := (Arg.var c, Arg.var ld, ()) } fun cmp =>
         Expr.jnz (Arg.var cmp.fst) (Expr.ret (Arg.imm 5, ())) nxt) m := by
    intro hOff off cnt cap nxt h64 h56 lh lc hb hk'
    apply vkax_wp_add64; dsimp only [Arg.val]; apply vkax_wp_load64 lh
    exact vkax_wp_cap_chk hMem h64 h56 lc hb hk'
  apply hStep hnsu64 hSuC lhNSu lSuC (fun hlt => hBad fun hO => by have := hO.2.1; omega); intro c2
  apply hStep hncp64 hCpC lhNCp lCpC (fun hlt => hBad fun hO => by have := hO.2.2.1; omega)
  intro c3
  apply hStep hnk64 hKC lhNK lKC (fun hlt => hBad fun hO => by have := hO.2.2.2.1; omega); intro c4
  apply hStep hnpp64 hPpC lhNPp lPpC (fun hlt => hBad fun hO => by have := hO.2.2.2.2.1; omega)
  intro c5
  apply hStep hnpc64 hPcC lhNPc lPcC (fun hlt => hBad fun hO => by have := hO.2.2.2.2.2.1; omega)
  intro c6
  apply hStep hne64 hEC lhNE lEC (fun hlt => hBad fun hO => by have := hO.2.2.2.2.2.2.1; omega)
  intro c7
  apply hStep hnhe64 hHeC lhNHe lHeC (fun hlt => hBad fun hO => by
    have := hO.2.2.2.2.2.2.2.1; omega)
  intro c8
  apply hStep hnl64 hLC lhNL lLC (fun hlt => hBad fun hO => by have := hO.2.2.2.2.2.2.2.2.1; omega)
  intro c9
  apply hStep hnf64 hFC lhNF lFC
    (fun hlt => hBad fun hO => by have := hO.2.2.2.2.2.2.2.2.2.1; omega); intro c10
  apply hStep hnsh64 hShC lhNSh lShC
    (fun hlt => hBad fun hO => by have := hO.2.2.2.2.2.2.2.2.2.2.1; omega); intro c11
  apply hStep hnso64 hSoC lhNSo lSoC
    (fun hlt => hBad fun hO => by have := hO.2.2.2.2.2.2.2.2.2.2.2; omega); intro c12
  exact hk ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩

private theorem vkax_wp_store_shell_hdr {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {inHPtr outHPtr : BitVec 64} {h : VkabShellHdrModel}
    (hMem : (VkaxWord64Slots outHPtr 14 ⋆ P ⋆ Eq mR) m)
    (hHdr : VkaxShellHdrRoAt inHPtr h mR)
    (hk : ∀ m', (VkaxShellHdrAt outHPtr h ⋆ P ⋆ Eq mR) m' → Q (1#64, ()) m') :
    let cp (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var inHPtr, Arg.imm off, ()) } fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun v =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outHPtr, Arg.imm off, ()) } fun p2 =>
      Expr.store (t := i64) (Arg.var v) (Arg.var p2.fst) nxt
    let st (off : BitVec 64) (v : Nat) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var outHPtr, Arg.imm off, ()) } fun p =>
      Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 v)) (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.load i64 (Arg.var inHPtr) fun v0 =>
       Expr.store (t := i64) (Arg.var v0) (Arg.var outHPtr)
       (cp 8 (cp 16 (cp 24 (cp 32 (cp 40 (cp 48 (cp 56
        (st 64 h.nLoops (st 72 h.nFaces (st 80 h.nShells (st 88 h.nSolids
         (cp 96 (cp 104 (Expr.ret (Arg.imm 1, ())))))))))))))))) m := by
  rcases hHdr with ⟨hnv64, hnsu64, hncp64, hnk64, hnpp64, hnpc64, hne64, hnhe64,
    hnl64, hnf64, hnsh64, hnso64, hcs64, hfl64,
    lhNV, lhNSu, lhNCp, lhNK, lhNPp, lhNPc, lhNE, lhNHe, _, _, _, _, lhCS, lhFl⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, hmH⟩ :=
    vkax_word64Slots_14_unpack (fperm% hMem : (VkaxWord64Slots outHPtr 14 ⋆ (P ⋆ Eq mR)) m)
  apply vkax_wp_load64 (vkax_load_from_eq (fperm% hmH) lhNV)
  refine vkax_wp_store64_cell (fperm% hmH : (cell64 outHPtr q0 ⋆ _) m) fun m1 hm1 => ?_
  apply vkax_wp_load64_off (fperm% hm1) lhNSu
  refine vkax_wp_store64_off (fperm% hm1) fun m2 hm2 => ?_
  apply vkax_wp_load64_off (fperm% hm2) lhNCp
  refine vkax_wp_store64_off (fperm% hm2) fun m3 hm3 => ?_
  apply vkax_wp_load64_off (fperm% hm3) lhNK
  refine vkax_wp_store64_off (fperm% hm3) fun m4 hm4 => ?_
  apply vkax_wp_load64_off (fperm% hm4) lhNPp
  refine vkax_wp_store64_off (fperm% hm4) fun m5 hm5 => ?_
  apply vkax_wp_load64_off (fperm% hm5) lhNPc
  refine vkax_wp_store64_off (fperm% hm5) fun m6 hm6 => ?_
  apply vkax_wp_load64_off (fperm% hm6) lhNE
  refine vkax_wp_store64_off (fperm% hm6) fun m7 hm7 => ?_
  apply vkax_wp_load64_off (fperm% hm7) lhNHe
  refine vkax_wp_store64_off (fperm% hm7) fun m8 hm8 => ?_
  refine vkax_wp_store64_off (fperm% hm8) fun m9 hm9 => ?_
  refine vkax_wp_store64_off (fperm% hm9) fun m10 hm10 => ?_
  refine vkax_wp_store64_off (fperm% hm10) fun m11 hm11 => ?_
  refine vkax_wp_store64_off (fperm% hm11) fun m12 hm12 => ?_
  apply vkax_wp_load64_off (fperm% hm12) lhCS
  refine vkax_wp_store64_off (fperm% hm12) fun m13 hm13 => ?_
  apply vkax_wp_load64_off (fperm% hm13) lhFl
  refine vkax_wp_store64_off (fperm% hm13) fun m14 hm14 => ?_
  have hAt := vkax_shellHdrAt_of_stores
    ⟨hnv64, hnsu64, hncp64, hnk64, hnpp64, hnpc64, hne64, hnhe64, hnl64, hnf64,
     hnsh64, hnso64, hcs64, hfl64⟩ (by fperm hm14)
  exact hk m14 (by fperm hAt)

private theorem vkax_wp_store_flip_sense {Γ : Env} {Q : Post [i64]} {X : XPost} {m mR : Mem 64}
    {P : Mem 64 → Prop} {bufPtr arrPtr idx offVal : BitVec 64} {old : BitVec 32} {sns : Nat}
    {k : Expr Val Cont [i64]}
    (hSns : sns ≤ 1) (hMul : idx * 32#64 = offVal)
    (hMem : (cell (t := i32) (arrPtr + offVal + 4#64) old ⋆ P ⋆ Eq mR) m)
    (hBuf : loadVal mR i64 (bufPtr + 112#64) = some arrPtr)
    (hk : ∀ m', (cell (t := i32) (arrPtr + offVal + 4#64) (BitVec.ofNat 32 (1 - sns)) ⋆ P ⋆
      Eq mR) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var bufPtr, Arg.imm 112, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun a =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var idx, Arg.imm 32, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var a, Arg.var p2.fst, ()) } fun p3 =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args :=
         (Arg.var (BitVec.ofNat 32 sns), ()) } fun z =>
       Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
         (Arg.imm 1, Arg.var z.fst, ()) } fun d =>
       Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var d.fst, ()) } fun tr =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var p3.fst, Arg.imm 4, ()) } fun p4 =>
       Expr.store (t := i32) (Arg.var tr.fst) (Arg.var p4.fst) k) m := by
  apply vkax_wp_load64_off (fperm% hMem) hBuf
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_zext32_64; apply vkax_wp_sub64; apply vkax_wp_trunc64_32
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show idx * 32 = offVal from hMul,
    show (arrPtr + offVal + 4 : BitVec 64) = arrPtr + offVal + 4#64 from rfl,
      vkax_bv32_sub1_eq sns hSns]
  exact vkax_wp_store32_cell (fperm% hMem : (cell (t := i32) (arrPtr + offVal + 4#64) old ⋆
    (P ⋆ Eq mR)) m)
    fun m' hm' => hk m' (by fperm hm')

private theorem vkax_wp_shell_null5_fail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a0 a1 a2 a3 a4 : BitVec 64} {k : Expr Val Cont [i64]}
    (hNull : a0 = 0#64 ∨ a1 = 0#64 ∨ a2 = 0#64 ∨ a3 = 0#64 ∨ a4 = 0#64)
    (hQ : Q (3#64, ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var a0, Arg.imm 0, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.fst) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var a1, Arg.imm 0, ()) } fun c1 =>
        Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var a2, Arg.imm 0, ()) } fun c2 =>
         Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var a3, Arg.imm 0, ()) } fun c3 =>
          Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var a4, Arg.imm 0, ()) } fun c4 =>
           Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 3, ())) k))))) m := by
  have hHold : VkaxHoldPost (Q (3#64, ()) m) := ⟨hQ⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun _ => hHold.val, fun h1 => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun _ => hHold.val, fun h2 => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun _ => hHold.val, fun h3 => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun _ => hHold.val, fun h4 => ?_⟩
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
  refine ⟨fun _ => hHold.val, fun h5 => ?_⟩
  dsimp only [Arg.val] at h1 h2 h3 h4 h5
  rw [decide_eq_false_iff_not] at h1 h2 h3 h4 h5
  rcases hNull with rfl | rfl | rfl | rfl | rfl <;> exact absurd rfl (by assumption)

private theorem vkax_wp_shell_null5_ok {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a0 a1 a2 a3 a4 : BitVec 64} {k : Expr Val Cont [i64]}
    (h0 : a0 ≠ 0#64) (h1 : a1 ≠ 0#64) (h2 : a2 ≠ 0#64) (h3 : a3 ≠ 0#64) (h4 : a4 ≠ 0#64)
    (hk : wp Γ Q X k m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                   args := (Arg.var a0, Arg.imm 0, ()) } fun c0 =>
       Expr.jnz (Arg.var c0.fst) (Expr.ret (Arg.imm 3, ()))
       (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var a1, Arg.imm 0, ()) } fun c1 =>
        Expr.jnz (Arg.var c1.fst) (Expr.ret (Arg.imm 3, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                     args := (Arg.var a2, Arg.imm 0, ()) } fun c2 =>
         Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (Arg.var a3, Arg.imm 0, ()) } fun c3 =>
          Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                       args := (Arg.var a4, Arg.imm 0, ()) } fun c4 =>
           Expr.jnz (Arg.var c4.fst) (Expr.ret (Arg.imm 3, ())) k))))) m := by
  have step : ∀ {a : BitVec 64} {e : Expr Val Cont [i64]}, a ≠ 0#64 → wp Γ Q X e m →
      wp Γ Q X (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                            args := (Arg.var a, Arg.imm 0, ()) } fun c =>
        Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 3, ())) e) m := fun hne he => by
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    exact ⟨fun h => by dsimp only [Arg.val] at h; rw [decide_eq_true_iff] at h; exact absurd h hne,
      fun _ => he⟩
  exact step h0 (step h1 (step h2 (step h3 (step h4 hk))))

private abbrev vkaxShellHePref (mat : VkaxMat3Model) (sh : VkabShellModel)
    (outP : VkaxShellPtrs) (outC : VkaxShellCaps) : Mem 64 → Prop :=
  VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆
  VkaxArrayAt 32 VkaxStepHeAt outP.hes ((List.range sh.hes.length).map (vkaxXformStepHeAt mat sh)) ⋆
  VkaxSlotArray 32 VkaxStepHeSlot
    (outP.hes + BitVec.ofNat 64 (32 * sh.hes.length)) (outC.hesCap - sh.hes.length)

private abbrev vkaxShellLpPref (mat : VkaxMat3Model) (sh : VkabShellModel)
    (outP : VkaxShellPtrs) (outC : VkaxShellCaps) : Mem 64 → Prop :=
  vkaxShellHePref mat sh outP outC ⋆
  VkaxArrayAt 16 VkaxStepLoopAt outP.loops sh.loops ⋆
  VkaxSlotArray 16 VkaxStepLoopSlot
    (outP.loops + BitVec.ofNat 64 (16 * sh.loops.length)) (outC.loopsCap - sh.loops.length)

private abbrev vkaxShellFcPref (mat : VkaxMat3Model) (sh : VkabShellModel)
    (outP : VkaxShellPtrs) (outC : VkaxShellCaps) : Mem 64 → Prop :=
  vkaxShellLpPref mat sh outP outC ⋆
  VkaxArrayAt 64 VkaxFaceAt outP.faces sh.faces ⋆
  VkaxArraySlots 8
    (outP.faces + BitVec.ofNat 64 (64 * sh.faces.length)) (outC.facesCap - sh.faces.length)

private abbrev vkaxShellShPref (mat : VkaxMat3Model) (sh : VkabShellModel)
    (outP : VkaxShellPtrs) (outC : VkaxShellCaps) : Mem 64 → Prop :=
  vkaxShellFcPref mat sh outP outC ⋆
  VkaxArrayAt 32 VkaxStepShellAt outP.shells sh.shells ⋆
  VkaxSlotArray 32 VkaxStepShellSlot
    (outP.shells + BitVec.ofNat 64 (32 * sh.shells.length)) (outC.shellsCap - sh.shells.length)

private theorem vkax_wp_copy_face8 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outBPtr inBPtr outArr inArr i : BitVec 64} {fc : VkabFaceModel}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hMem : (VkaxWord64Slots (outArr + BitVec.ofNat 64 (64 * i.toNat)) 8 ⋆ P ⋆ Eq mR0) m)
    (loF : loadVal mR0 i64 (outBPtr + 144#64) = some outArr)
    (liF : loadVal mR0 i64 (inBPtr + 144#64) = some inArr)
    (hIn : VkaxFaceRoAt (inArr + BitVec.ofNat 64 (64 * i.toNat)) fc mR0)
    (hk : ∀ m', (VkaxFaceAt (outArr + BitVec.ofNat 64 (64 * i.toNat)) fc ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    let cp (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 144, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 64, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 144, ()) } fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 64, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p3.fst, Arg.imm off, ()) } fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p.fst, Arg.imm off, ()) } fun p =>
      Expr.store (Arg.var ld) (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outBPtr, Arg.imm 144, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 64, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inBPtr, Arg.imm 144, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 64, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i64 (Arg.var p3.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p.fst)
       (cp 8 (cp 16 (cp 24 (cp 32 (cp 40 (cp 48 (cp 56 k)))))))) m := by
  have hiM' : i * 64 = BitVec.ofNat 64 (64 * i.toNat) := vkax_bv64_mul_stride_var i 64 (by decide)
  let bp := outArr + BitVec.ofNat 64 (64 * i.toNat)
  rcases hIn with ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, lf0, lf1, lf2, lf3, lf4, lf5, lf6, lf7⟩
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, hmF⟩ :=
    vkax_word64Slots_8_unpack (fperm% hMem : (VkaxWord64Slots bp 8 ⋆ _) m)
  refine vkax_wp_copy64_0 hiM' (fperm% hmF) loF liF lf0 fun m1 hm1 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm1) loF liF lf1 fun m2 hm2 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm2) loF liF lf2 fun m3 hm3 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm3) loF liF lf3 fun m4 hm4 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm4) loF liF lf4 fun m5 hm5 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm5) loF liF lf5 fun m6 hm6 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm6) loF liF lf6 fun m7 hm7 => ?_
  refine vkax_wp_copy64 hiM' (fperm% hm7) loF liF lf7 fun m8 hm8 => ?_
  exact hk m8 (by have hAt :=
    vkax_faceAt_of_stores hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 (by fperm hm8); fperm hAt)

private theorem vkax_wp_copy_shell7 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outBPtr inBPtr outArr inArr i : BitVec 64} {sh : VkabStepShellModel}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hMem : (VkaxStepShellSlot (outArr + BitVec.ofNat 64 (32 * i.toNat)) ⋆ P ⋆ Eq mR0) m)
    (loS : loadVal mR0 i64 (outBPtr + 160#64) = some outArr)
    (liS : loadVal mR0 i64 (inBPtr + 160#64) = some inArr)
    (hIn : VkaxStepShellRoAt (inArr + BitVec.ofNat 64 (32 * i.toNat)) sh mR0)
    (hk : ∀ m', (VkaxStepShellAt (outArr + BitVec.ofNat 64 (32 * i.toNat)) sh ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    let cp (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 32, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 160, ()) } fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 32, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p3.fst, Arg.imm off, ()) } fun p4 =>
      Expr.load i32 (Arg.var p4.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p.fst, Arg.imm off, ()) } fun p =>
      Expr.store (Arg.var ld) (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 32, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inBPtr, Arg.imm 160, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 32, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p.fst)
       (cp 4 (cp 8 (cp 12 (cp 16
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
           (Arg.var i, Arg.imm 32, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var ld, Arg.var p.fst, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var p.fst, Arg.imm 20, ()) } fun p =>
         Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst)
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outBPtr, Arg.imm 160, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
            (Arg.var i, Arg.imm 32, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var ld, Arg.var p.fst, ()) } fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
            (Arg.var p.fst, Arg.imm 24, ()) } fun p =>
          Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst) k))))))) m := by
  have hiM' : i * 32 = BitVec.ofNat 64 (32 * i.toNat) := vkax_bv64_mul_stride_var i 32 (by decide)
  let bp := outArr + BitVec.ofNat 64 (32 * i.toNat)
  rcases hIn with ⟨hs0, hs1, hs2, hs3, hs4, ls0, ls1, ls2, ls3, ls4⟩
  obtain ⟨w0, w1, w2, w3, w4, w5, q6, hmSh⟩ :=
    vkax_stepShellSlot_unpack (fperm% hMem : (VkaxStepShellSlot bp ⋆ _) m)
  refine vkax_wp_copy32_0 hiM' (fperm% hmSh) loS liS ls0 fun m1 hm1 => ?_
  refine vkax_wp_copy32 hiM' (fperm% hm1) loS liS ls1 fun m2 hm2 => ?_
  refine vkax_wp_copy32 hiM' (fperm% hm2) loS liS ls2 fun m3 hm3 => ?_
  refine vkax_wp_copy32 hiM' (fperm% hm3) loS liS ls3 fun m4 hm4 => ?_
  refine vkax_wp_copy32 hiM' (fperm% hm4) loS liS ls4 fun m5 hm5 => ?_
  refine vkax_wp_store32_arr_zero hiM' (fperm% hm5) loS fun m6 hm6 => ?_
  refine vkax_wp_store64_arr_zero hiM' (fperm% hm6) loS fun m7 hm7 => ?_
  exact hk m7 (by have hAt :=
    vkax_stepShellAt_of_stores hs0 hs1 hs2 hs3 hs4 (by fperm hm7); fperm hAt)

private theorem vkax_wp_copy_solid4 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {outBPtr inBPtr outArr inArr i : BitVec 64} {so : VkabStepSolidModel}
    {P : Mem 64 → Prop} {mR0 m : Mem 64} {k : Expr Val Cont [i64]}
    (hMem : (VkaxStepLoopSlot (outArr + BitVec.ofNat 64 (16 * i.toNat)) ⋆ P ⋆ Eq mR0) m)
    (loS : loadVal mR0 i64 (outBPtr + 176#64) = some outArr)
    (liS : loadVal mR0 i64 (inBPtr + 176#64) = some inArr)
    (hIn : VkaxStepSolidRoAt (inArr + BitVec.ofNat 64 (16 * i.toNat)) so mR0)
    (hk : ∀ m', (VkaxStepSolidAt (outArr + BitVec.ofNat 64 (16 * i.toNat)) so ⋆ P ⋆ Eq mR0) m' →
      wp Γ Q X k m') :
    let cp (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 176, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 16, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p.fst, ()) } fun p =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 176, ()) } fun p1 =>
      Expr.load i64 (Arg.var p1.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
        (Arg.var i, Arg.imm 16, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p3.fst, Arg.imm off, ()) } fun p4 =>
      Expr.load i32 (Arg.var p4.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
        (Arg.var p.fst, Arg.imm off, ()) } fun p =>
      Expr.store (Arg.var ld) (Arg.var p.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var outBPtr, Arg.imm 176, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 16, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p.fst, ()) } fun p =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inBPtr, Arg.imm 176, ()) } fun p1 =>
       Expr.load i64 (Arg.var p1.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
         (Arg.var i, Arg.imm 16, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
         (Arg.var ld, Arg.var p2.fst, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var p.fst)
       (cp 4 (cp 8
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outBPtr, Arg.imm 176, ()) } fun p =>
         Expr.load i64 (Arg.var p.fst) fun ld =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
           (Arg.var i, Arg.imm 16, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var ld, Arg.var p.fst, ()) } fun p =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
           (Arg.var p.fst, Arg.imm 12, ()) } fun p =>
         Expr.store (t := i32) (Arg.imm 0) (Arg.var p.fst) k)))) m := by
  have hiM' : i * 16 = BitVec.ofNat 64 (16 * i.toNat) := vkax_bv64_mul_stride_var i 16 (by decide)
  let bp := outArr + BitVec.ofNat 64 (16 * i.toNat)
  rcases hIn with ⟨ho0, ho1, ho2, lo0, lo1, lo2⟩
  obtain ⟨w0, w1, w2, w3, hmSo⟩ :=
    vkax_stepLoopSlot_unpack (fperm% hMem : (VkaxStepLoopSlot bp ⋆ _) m)
  refine vkax_wp_copy32_0 hiM' (fperm% hmSo) loS liS lo0 fun m1 hm1 => ?_
  refine vkax_wp_copy32 hiM' (fperm% hm1) loS liS lo1 fun m2 hm2 => ?_
  refine vkax_wp_copy32 hiM' (fperm% hm2) loS liS lo2 fun m3 hm3 => ?_
  refine vkax_wp_store32_arr_zero hiM' (fperm% hm3) loS fun m4 hm4 => ?_
  exact hk m4 (by have hAt := vkax_stepSolidAt_of_stores ho0 ho1 ho2 (by fperm hm4); fperm hAt)

/-! ## 2. Function 12: `brep_vkax_xform_shell` (**[EXPORT 4]**) -/

private theorem vkax_mirrorHeIdx_lt_nhes_m {sh : VkabShellModel} {h idx : Nat}
    (hSome : vkaxMirrorHeIdx? sh h = some idx) : idx < sh.hdr.nHes := by
  unfold vkaxMirrorHeIdx? at hSome; dsimp only at hSome
  split at hSome
  · split at hSome
    · split at hSome
      · rename_i h1 h2 h3; cases hSome; omega
      · cases hSome
    · cases hSome
  · cases hSome

private theorem vkax_wp_shell_he_pos_branch {Γ : Env}
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {P : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inBPtr outBPtr i : BitVec 64} {Jh : Cont []}
    (hPos : ¬ vkaxMatDetSign mat < 0) (hiLt : i.toNat < sh.hes.length)
    (loHe : loadVal mR0 i64 (outBPtr + 112#64) = some outP.hes)
    (liHe : loadVal mR0 i64 (inBPtr + 112#64) = some inP.hes)
    (hInHe : VkaxStepHeRoAt (inP.hes + BitVec.ofNat 64 (32 * i.toNat)) (sh.hes[i.toNat]'hiLt) mR0)
    (hMem : (VkaxStepHeSlot (outP.hes + BitVec.ofNat 64 (32 * i.toNat)) ⋆ P ⋆ Eq mR0) m)
    (hFail : (¬ (sh.hes[i.toNat]'hiLt).sense ≤ 1) → Q (3#64, ()) m)
    (hJh : ∀ m', (sh.hes[i.toNat]'hiLt).sense ≤ 1 →
      (VkaxStepHeAt (outP.hes + BitVec.ofNat 64 (32 * i.toNat))
        (vkaxXformStepHeAt mat sh i.toNat) ⋆ P ⋆ Eq mR0) m' → Jh () m') :
    let stHe (off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store (t := i32) vA (Arg.var p3.fst) nxt
    let cpHe (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ld2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm off, ()) } fun p6 =>
      Expr.load i32 (Arg.var p6.fst) fun v =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p7 =>
      Expr.store (t := i32) (Arg.var v) (Arg.var p7.fst) nxt
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p =>
       Expr.load i64 (Arg.var p.fst) fun ld =>
       Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                   args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
       Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p2.fst, Arg.imm 4, ()) } fun p3 =>
       Expr.load i32 (Arg.var p3.fst) fun sns =>
       Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                   args := (Arg.var sns, ()) } fun zSns =>
       Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                   args := (Arg.var zSns.fst, Arg.imm 1, ()) } fun cSns =>
       Expr.jnz (Arg.var cSns.fst) (Expr.ret (Arg.imm 3, ()))
         (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p3 =>
          Expr.load i64 (Arg.var p3.fst) fun ld2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var i, Arg.imm 32, ()) } fun p4 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
          Expr.load i32 (Arg.var p5.fst) fun v =>
          Expr.store (t := i32) (Arg.var v) (Arg.var p2.fst)
          (stHe 4 (Arg.var sns) (cpHe 8 (cpHe 12 (cpHe 16 (cpHe 20
            (cpHe 24 (stHe 28 (Arg.imm 0) (Expr.jump Jh ())))))))))) m := by
  dsimp only
  have hiM' : i * 32 = BitVec.ofNat 64 (32 * i.toNat) := vkax_bv64_mul_stride_var i 32 (by decide)
  let bp := outP.hes + BitVec.ofNat 64 (32 * i.toNat)
  let he := sh.hes[i.toNat]'hiLt
  have hGetI : sh.hes.getD i.toNat default = he := by
    simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt]
  rcases hInHe with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, lh0, lh1, lh2, lh3, lh4, lh5, lh6⟩
  apply vkax_wp_load64_off (fperm% hMem) liHe
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [hiM', show (inP.hes + BitVec.ofNat 64 (32 * i.toNat) + 4 : BitVec 64) =
    inP.hes + BitVec.ofNat 64 (32 * i.toNat) + 4#64 from rfl]
  apply vkax_wp_load32 (vkax_load_from_eq (fperm% hMem) lh1)
  have hSnsZ := vkax_bv32_zext64_toNat he.sense hh1
  apply vkax_wp_zext32_64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [BitVec.ult_eq_decide, hSnsZ, show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
  refine ⟨fun hBadS => ?_, fun hOkS => ?_⟩
  · dsimp only [Arg.val] at hBadS; rw [decide_eq_true_iff] at hBadS
    exact hFail (by dsimp only [he] at hBadS; omega)
  · dsimp only [Arg.val] at hOkS; rw [decide_eq_false_iff_not] at hOkS
    have hSnsLe1 : he.sense ≤ 1 := by omega
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmH⟩ :=
      vkax_stepHeSlot_unpack (fperm% hMem : (VkaxStepHeSlot bp ⋆ _) m)
    refine vkax_wp_copy32_0 hiM' (fperm% hmH) loHe liHe lh0 fun m1 hm1 => ?_
    apply vkax_wp_load64_off (fperm% hm1) loHe
    apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [hiM', show (bp + 4 : BitVec 64) = bp + 4#64 from rfl]
    refine vkax_wp_store32_cell
      (fperm% hm1 : (cell (t := i32) (bp + 4#64) w1 ⋆ _) m1) fun m2 hm2 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm2) loHe liHe lh2 fun m3 hm3 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm3) loHe liHe lh3 fun m4 hm4 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm4) loHe liHe lh4 fun m5 hm5 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm5) loHe liHe lh5 fun m6 hm6 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm6) loHe liHe lh6 fun m7 hm7 => ?_
    refine vkax_wp_store32_arr_zero hiM' (fperm% hm7) loHe fun m8 hm8 => ?_
    have hOutEq : vkaxXformStepHeAt mat sh i.toNat = he := by
      unfold vkaxXformStepHeAt; simp only [hPos, ite_false, hGetI]
    have hAt := vkax_stepHeAt_of_stores (he := vkaxXformStepHeAt mat sh i.toNat)
      (hOutEq ▸ hh0) (hOutEq ▸ hh1) (hOutEq ▸ hh2) (hOutEq ▸ hh3)
      (hOutEq ▸ hh4) (hOutEq ▸ hh5) (hOutEq ▸ hh6) (by rw [hOutEq]; fperm hm8)
    rw [wp_jump]; exact hJh m8 hSnsLe1 (by fperm hAt)

private theorem vkax_wp_shell_he_neg_stores {Γ : Env}
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {P : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inBPtr outBPtr i : BitVec 64} {Jh : Cont []}
    {srcIdx twIdx nxIdx pvIdx : Nat} {hSrc : VkabStepHeModel}
    (hNeg : vkaxMatDetSign mat < 0) (hnheMax : sh.hdr.nHes ≤ vkabMaxCount)
    (hSrcEq : vkaxMirrorHeIdx? sh i.toNat = some srcIdx)
    (hGetSrc : sh.hes.getD srcIdx default = hSrc)
    (hMtw : vkaxMirrorHeIdx? sh hSrc.twin = some twIdx)
    (hMnx : vkaxMirrorHeIdx? sh hSrc.prev = some nxIdx)
    (hMpv : vkaxMirrorHeIdx? sh hSrc.next = some pvIdx)
    (hTwLt : twIdx < sh.hdr.nHes) (hNxLt : nxIdx < sh.hdr.nHes) (hPvLt : pvIdx < sh.hdr.nHes)
    (hSnsLe1 : hSrc.sense ≤ 1)
    (hiM' : i * 32 = BitVec.ofNat 64 (32 * i.toNat))
    (hSrcM : BitVec.ofNat 64 srcIdx * 32#64 = BitVec.ofNat 64 (32 * srcIdx))
    (loHe : loadVal mR0 i64 (outBPtr + 112#64) = some outP.hes)
    (liHe : loadVal mR0 i64 (inBPtr + 112#64) = some inP.hes)
    (hInSrc : VkaxStepHeRoAt (inP.hes + BitVec.ofNat 64 (32 * srcIdx)) hSrc mR0)
    (hMem : (VkaxStepHeSlot (outP.hes + BitVec.ofNat 64 (32 * i.toNat)) ⋆ P ⋆ Eq mR0) m)
    (hJh : ∀ m8, (VkaxStepHeAt (outP.hes + BitVec.ofNat 64 (32 * i.toNat))
      (vkaxXformStepHeAt mat sh i.toNat) ⋆ P ⋆ Eq mR0) m8 → Jh () m8) :
    let stHe (off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store (t := i32) vA (Arg.var p3.fst) nxt
    let cpHe0 (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ld2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofNat 64 srcIdx), Arg.imm 32, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
      Expr.load i32 (Arg.var p5.fst) fun v => Expr.store (t := i32) (Arg.var v) (Arg.var p2.fst) nxt
    let cpHe (off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ld2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var (BitVec.ofNat 64 srcIdx), Arg.imm 32, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm off, ()) } fun p6 =>
      Expr.load i32 (Arg.var p6.fst) fun v =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p7 =>
      Expr.store (t := i32) (Arg.var v) (Arg.var p7.fst) nxt
    let stTr (off : BitVec 64) (x : Nat) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p0 =>
      Expr.load i64 (Arg.var p0.fst) fun l0 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var l0, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                  args := (Arg.var (BitVec.ofNat 64 x), ()) } fun tr =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store (t := i32) (Arg.var tr.fst) (Arg.var p3.fst) nxt
    wp Γ Q X
      (cpHe0
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p1 =>
         Expr.load i64 (Arg.var p1.fst) fun l1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var i, Arg.imm 32, ()) } fun p2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var l1, Arg.var p2.fst, ()) } fun p3 =>
         Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                     args := (Arg.var (BitVec.ofNat 32 hSrc.sense), ()) } fun z2 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                     args := (Arg.imm 1, Arg.var z2.fst, ()) } fun df =>
         Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                     args := (Arg.var df.fst, ()) } fun trS =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p3.fst, Arg.imm 4, ()) } fun p4 =>
         Expr.store (t := i32) (Arg.var trS.fst) (Arg.var p4.fst)
         (cpHe 8 (stTr 12 twIdx (stTr 16 nxIdx (stTr 20 pvIdx
           (cpHe 24 (stHe 28 (Arg.imm 0) (Expr.jump Jh ()))))))))) m := by
  dsimp only
  let bp := outP.hes + BitVec.ofNat 64 (32 * i.toNat)
  rcases hInSrc with ⟨hh0, _, hh2, _, _, _, hh6, lh0, _, lh2, _, _, _, lh6⟩
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hmH⟩ :=
    vkax_stepHeSlot_unpack (fperm% hMem : (VkaxStepHeSlot bp ⋆ _) m)
  have hTr : ∀ x, x < sh.hdr.nHes → BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x :=
    fun x hx => by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold vkabMaxCount at hnheMax; omega
  have hStT : ∀ {off : BitVec 64} {oldV : BitVec 32} {x : Nat} {Q0 : Mem 64 → Prop} {mc : Mem 64}
      {kc : Expr Val Cont [i64]}, x < sh.hdr.nHes →
      (cell (t := i32) (bp + off) oldV ⋆ Q0 ⋆ Eq mR0) mc →
      (∀ mc', (cell (t := i32) (bp + off) (BitVec.ofNat 32 x) ⋆ Q0 ⋆ Eq mR0) mc' →
        wp Γ Q X kc mc') →
      wp Γ Q X
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p0 =>
         Expr.load i64 (Arg.var p0.fst) fun l0 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                     args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var l0, Arg.var p1.fst, ()) } fun p2 =>
         Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                     args := (Arg.var (BitVec.ofNat 64 x), ()) } fun t =>
         Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
         Expr.store (t := i32) (Arg.var t.fst) (Arg.var p3.fst) kc) mc := fun hx hmc hkc => by
    apply vkax_wp_load64_off (fperm% hmc) loHe
    apply vkax_wp_mul64; apply vkax_wp_add64
    apply vkax_wp_trunc64_32; apply vkax_wp_add64; dsimp only [Arg.val]
    rw [hiM', hTr _ hx]
    exact vkax_wp_store32_cell (fperm% hmc) fun m' hm' => hkc m' (fperm% hm')
  apply vkax_wp_load64_off (fperm% hmH) loHe
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_load64_off (fperm% hmH) liHe
  apply vkax_wp_mul64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [hiM',
      show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * srcIdx) from hSrcM]
  apply vkax_wp_load32 (vkax_load_from_eq (fperm% hmH) lh0)
  refine vkax_wp_store32_cell (fperm% hmH : (cell (t := i32) bp w0 ⋆ _) m) fun m1 hm1 => ?_
  refine vkax_wp_store_flip_sense hSnsLe1 hiM' (fperm% hm1) loHe fun m2 hm2 => ?_
  apply vkax_wp_load64_off (fperm% hm2) loHe
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_load64_off (fperm% hm2) liHe
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [hiM',
      show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * srcIdx) from hSrcM,
      show (inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 8 : BitVec 64) =
        inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 8#64 from rfl]
  apply vkax_wp_load32 (vkax_load_from_eq (fperm% hm2) lh2)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bp + 8 : BitVec 64) = bp + 8#64 from rfl]
  refine vkax_wp_store32_cell (fperm% hm2 : (cell (t := i32) (bp + 8#64) w2 ⋆ _) m2)
    fun m3 hm3 => ?_
  refine hStT hTwLt (fperm% hm3) fun m4 hm4 => ?_
  refine hStT hNxLt (fperm% hm4) fun m5 hm5 => ?_
  refine hStT hPvLt (fperm% hm5) fun m6 hm6 => ?_
  apply vkax_wp_load64_off (fperm% hm6) loHe
  apply vkax_wp_mul64; apply vkax_wp_add64
  apply vkax_wp_load64_off (fperm% hm6) liHe
  apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
  rw [hiM',
      show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) = BitVec.ofNat 64 (32 * srcIdx) from hSrcM,
      show (inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 24 : BitVec 64) =
        inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 24#64 from rfl]
  apply vkax_wp_load32 (vkax_load_from_eq (fperm% hm6) lh6)
  apply vkax_wp_add64; dsimp only [Arg.val]
  rw [show (bp + 24 : BitVec 64) = bp + 24#64 from rfl]
  refine vkax_wp_store32_cell (fperm% hm6 : (cell (t := i32) (bp + 24#64) w6 ⋆ _) m6)
    fun m7 hm7 => ?_
  refine vkax_wp_store32_arr_zero hiM' (fperm% hm7) loHe fun m8 hm8 => ?_
  have hOutEq : vkaxXformStepHeAt mat sh i.toNat =
      { hSrc with sense := 1 - hSrc.sense, twin := twIdx, next := nxIdx, prev := pvIdx } := by
    unfold vkaxXformStepHeAt
    simp only [hNeg, ite_true, hSrcEq, Option.getD_some, hGetSrc, hMtw, hMnx, hMpv]
  have hAt := vkax_stepHeAt_of_stores (he := vkaxXformStepHeAt mat sh i.toNat)
    (hOutEq ▸ hh0) (by rw [hOutEq]; dsimp only; omega) (hOutEq ▸ hh2)
    (by rw [hOutEq]; dsimp only; unfold vkabMaxCount at hnheMax; omega)
    (by rw [hOutEq]; dsimp only; unfold vkabMaxCount at hnheMax; omega)
    (by rw [hOutEq]; dsimp only; unfold vkabMaxCount at hnheMax; omega)
    (hOutEq ▸ hh6) (by rw [hOutEq]; fperm hm8)
  rw [wp_jump]; exact hJh m8 (by fperm hAt)

private theorem vkax_wp_shell_he_body {Γ : Env}
    (hMir : Γ.Has "brep_vkax_mirror_he_idx" vkaxMirrorHeIdxSpec)
    {Q : Post [i64]} {X : XPost} {m mR0 : Mem 64} {P : Mem 64 → Prop}
    {mat : VkaxMat3Model} {sh : VkabShellModel} {inP outP : VkaxShellPtrs}
    {inC : VkaxShellCaps} {ds inHPtr inBPtr outBPtr i : BitVec 64}
    {k : Expr Val Cont [i64]}
    (hdsEq : ds.toInt = vkaxMatDetSign mat) (hHdrOk : VkaxShellHdrOk sh)
    (hHdrRo0 : VkaxShellHdrRoAt inHPtr sh.hdr mR0)
    (hInBRo0 : VkaxShellBufsDescRoAt inBPtr inP inC mR0)
    (hInArr0 : VkaxShellArraysRoAt inP sh mR0)
    (loHe : loadVal mR0 i64 (outBPtr + 112#64) = some outP.hes)
    (hiLt : i.toNat < sh.hes.length)
    (hMem : (VkaxStepHeSlot (outP.hes + BitVec.ofNat 64 (32 * i.toNat)) ⋆ P ⋆ Eq mR0) m)
    (hFail : (¬ (if vkaxMatDetSign mat < 0 then
        ∃ src, vkaxMirrorHeIdx? sh i.toNat = some src ∧
          let he := sh.hes.getD src default
          he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
          (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
          (vkaxMirrorHeIdx? sh he.next).isSome = true
      else (sh.hes[i.toNat]'hiLt).sense ≤ 1)) → Q (3#64, ()) m)
    (hk : ∀ m',
      (if vkaxMatDetSign mat < 0 then
        ∃ src, vkaxMirrorHeIdx? sh i.toNat = some src ∧
          let he := sh.hes.getD src default
          he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
          (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
          (vkaxMirrorHeIdx? sh he.next).isSome = true
       else (sh.hes[i.toNat]'hiLt).sense ≤ 1) →
      (VkaxStepHeAt (outP.hes + BitVec.ofNat 64 (32 * i.toNat))
        (vkaxXformStepHeAt mat sh i.toNat) ⋆ P ⋆ Eq mR0) m' → wp Γ Q X k m') :
    let stHe (off : BitVec 64) (vA : Arg Val i32) (nxt : Expr Val Cont [i64]) :
        Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.store (t := i32) vA (Arg.var p3.fst) nxt
    let ldHe (idx off : BitVec 64) (kn : Val i32 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idx, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p3 =>
      Expr.load i32 (Arg.var p3.fst) kn
    let cpHe0 (idx : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ld2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idx, Arg.imm 32, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
      Expr.load i32 (Arg.var p5.fst) fun v =>
      Expr.store (t := i32) (Arg.var v) (Arg.var p2.fst) nxt
    let cpHe (idx off : BitVec 64) (nxt : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var outBPtr, Arg.imm 112, ()) } fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var i, Arg.imm 32, ()) } fun p1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld, Arg.var p1.fst, ()) } fun p2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var inBPtr, Arg.imm 112, ()) } fun p3 =>
      Expr.load i64 (Arg.var p3.fst) fun ld2 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var idx, Arg.imm 32, ()) } fun p4 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var ld2, Arg.var p4.fst, ()) } fun p5 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p5.fst, Arg.imm off, ()) } fun p6 =>
      Expr.load i32 (Arg.var p6.fst) fun v =>
      Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.imm off, ()) } fun p7 =>
      Expr.store (t := i32) (Arg.var v) (Arg.var p7.fst) nxt
    let nheBv := BitVec.ofNat 64 sh.hdr.nHes
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ => k) Blocks.nil)
        (fun Jh =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                      args := (Arg.var ds, Arg.imm 0, ()) } fun cDs =>
          Expr.jnz (Arg.var cDs.fst)
            (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_mirror_he_idx"
               (Arg.var inHPtr, Arg.var inBPtr, Arg.var i, ()) fun src =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                         args := (Arg.var src.fst, Arg.var nheBv, ()) } fun cSrc =>
             Expr.jnz (Arg.var cSrc.fst) (Expr.ret (Arg.imm 3, ()))
               (ldHe src.fst 4 fun sns =>
                Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var sns, ()) } fun zSns =>
                Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                            args := (Arg.var zSns.fst, Arg.imm 1, ()) } fun cSns =>
                Expr.jnz (Arg.var cSns.fst) (Expr.ret (Arg.imm 3, ()))
                  (ldHe src.fst 12 fun tw0 =>
                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var tw0, ()) } fun zTw =>
                   Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_mirror_he_idx"
                     (Arg.var inHPtr, Arg.var inBPtr, Arg.var zTw.fst, ()) fun mtw =>
                   ldHe src.fst 20 fun pv0 =>
                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var pv0, ()) } fun zPv =>
                   Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_mirror_he_idx"
                     (Arg.var inHPtr, Arg.var inBPtr, Arg.var zPv.fst, ()) fun mnx =>
                   ldHe src.fst 16 fun nx0 =>
                   Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                               args := (Arg.var nx0, ()) } fun zNx =>
                   Expr.call (as := [i64, i64, i64]) (bs := [i64]) "brep_vkax_mirror_he_idx"
                     (Arg.var inHPtr, Arg.var inBPtr, Arg.var zNx.fst, ()) fun mpv =>
                   Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                               args := (Arg.var mtw.fst, Arg.var nheBv, ()) } fun cTw =>
                   Expr.jnz (Arg.var cTw.fst) (Expr.ret (Arg.imm 3, ()))
                     (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                  args := (Arg.var mnx.fst, Arg.var nheBv, ()) } fun cNx =>
                      Expr.jnz (Arg.var cNx.fst) (Expr.ret (Arg.imm 3, ()))
                        (Expr.let_ { sig := [i64, i64], code :=
                                     OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                                     args := (Arg.var mpv.fst, Arg.var nheBv, ()) } fun cPv =>
                         Expr.jnz (Arg.var cPv.fst) (Expr.ret (Arg.imm 3, ()))
                           (cpHe0 src.fst
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var outBPtr, Arg.imm 112, ()) } fun ps0 =>
                             Expr.load i64 (Arg.var ps0.fst) fun ls0 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                         args := (Arg.var i, Arg.imm 32, ()) } fun ps1 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var ls0, Arg.var ps1.fst, ()) } fun ps2 =>
                             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                                         args := (Arg.var sns, ()) } fun zS2 =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                                         args := (Arg.imm 1, Arg.var zS2.fst, ()) } fun flS =>
                             Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                         args := (Arg.var flS.fst, ()) } fun trS =>
                             Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                         args := (Arg.var ps2.fst, Arg.imm 4, ()) } fun ps3 =>
                             Expr.store (t := i32) (Arg.var trS.fst) (Arg.var ps3.fst)
                             (cpHe src.fst 8
                              (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var outBPtr, Arg.imm 112, ()) } fun pt0 =>
                               Expr.load i64 (Arg.var pt0.fst) fun lt0 =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                           args := (Arg.var i, Arg.imm 32, ()) } fun pt1 =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var lt0, Arg.var pt1.fst, ()) } fun pt2 =>
                               Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                           args := (Arg.var mtw.fst, ()) } fun trTw =>
                               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                           args := (Arg.var pt2.fst, Arg.imm 12, ()) } fun pt3 =>
                               Expr.store (t := i32) (Arg.var trTw.fst) (Arg.var pt3.fst)
                               (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var outBPtr, Arg.imm 112, ()) } fun pn0 =>
                                Expr.load i64 (Arg.var pn0.fst) fun ln0 =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var i, Arg.imm 32, ()) } fun pn1 =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var ln0, Arg.var pn1.fst, ()) } fun pn2 =>
                                Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                            args := (Arg.var mnx.fst, ()) } fun trNx =>
                                Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                            args := (Arg.var pn2.fst, Arg.imm 16, ()) } fun pn3 =>
                                Expr.store (t := i32) (Arg.var trNx.fst) (Arg.var pn3.fst)
                                (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var outBPtr, Arg.imm 112, ()) }
                                   fun pp0 =>
                                 Expr.load i64 (Arg.var pp0.fst) fun lp0 =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                             args := (Arg.var i, Arg.imm 32, ()) } fun pp1 =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var lp0, Arg.var pp1.fst, ()) } fun pp2 =>
                                 Expr.let_ { sig := [i64], code := OpCode.trunc 64 32,
                                             args := (Arg.var mpv.fst, ()) } fun trPv =>
                                 Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                             args := (Arg.var pp2.fst, Arg.imm 20, ()) } fun pp3 =>
                                 Expr.store (t := i32) (Arg.var trPv.fst) (Arg.var pp3.fst)
                                 (cpHe src.fst 24
                                  (stHe 28 (Arg.imm 0) (Expr.jump Jh.fst ()))))))))))))))
            (ldHe i 4 fun sns =>
             Expr.let_ { sig := [i32], code := OpCode.zext 32 64,
                         args := (Arg.var sns, ()) } fun zSns =>
             Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                         args := (Arg.var zSns.fst, Arg.imm 1, ()) } fun cSns =>
             Expr.jnz (Arg.var cSns.fst) (Expr.ret (Arg.imm 3, ()))
               (cpHe0 i (stHe 4 (Arg.var sns) (cpHe i 8 (cpHe i 12 (cpHe i 16 (cpHe i 20
                 (cpHe i 24 (stHe 28 (Arg.imm 0) (Expr.jump Jh.fst ())))))))))))) m := by
  dsimp only
  have hdsSlt : ds.slt 0 = decide (vkaxMatDetSign mat < 0) := by
    rw [BitVec.slt_eq_decide, hdsEq]; rfl
  have hnheMax : sh.hdr.nHes ≤ vkabMaxCount := hHdrOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnheLen : sh.hes.length = sh.hdr.nHes := hHdrOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  have liHe := hInBRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hiHe := hInArr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hiM' : i * 32 = BitVec.ofNat 64 (32 * i.toNat) := vkax_bv64_mul_stride_var i 32 (by decide)
  let bp := outP.hes + BitVec.ofNat 64 (32 * i.toNat)
  let heOkI : Prop :=
    if vkaxMatDetSign mat < 0 then
      ∃ src, vkaxMirrorHeIdx? sh i.toNat = some src ∧
        let he := sh.hes.getD src default
        he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
        (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
        (vkaxMirrorHeIdx? sh he.next).isSome = true
    else (sh.hes[i.toNat]'hiLt).sense ≤ 1
  apply wp_join_group (ts := [])
    (P := fun () mH => heOkI ∧ (VkaxStepHeAt bp (vkaxXformStepHeAt mat sh i.toNat) ⋆ P ⋆ Eq mR0) mH)
  · rintro _Jh ⟨⟩ mH ⟨hOkH, hmH⟩; exact hk mH hOkH hmH
  · intro _Jh _hJh
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
    refine ⟨fun hNeg => ?_, fun hPos => ?_⟩
    · dsimp only [Arg.val] at hNeg; rw [hdsSlt, decide_eq_true_iff] at hNeg
      apply wp_call_of_spec; apply hMir; dsimp only [vals, Arg.val, vkaxMirrorHeIdxSpec]
      refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr (fperm% hMem) hHdrRo0,
        vkax_frame_eq_shellBufs (fperm% hMem) hInBRo0,
        vkax_frame_eq_shellArrs (fperm% hMem) hInArr0, ?_⟩
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      cases hSrc : vkaxMirrorHeIdx? sh i.toNat with
      | none =>
          have hGe : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (0#64 - 1#64) = true := by
            rw [BitVec.ule_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnhe64,
                show (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
            unfold vkabMaxCount at hnheMax; omega
          rw [hGe, wp_jnz]
          refine ⟨fun _ => hFail fun h => (by
            simp only [hNeg, ite_true] at h
            obtain ⟨_, hS, _⟩ := h; rw [hSrc] at hS; cases hS),
            fun h => absurd h (by decide)⟩
      | some srcIdx =>
          have hSrcLtN : srcIdx < sh.hdr.nHes := vkax_mirrorHeIdx_lt_nhes_m hSrc
          have hSrcLt : srcIdx < sh.hes.length := hnheLen.symm ▸ hSrcLtN
          have hSrc64 : srcIdx < 2 ^ 64 := by omega
          have hLtS : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (BitVec.ofNat 64 srcIdx) = false :=
            by rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnhe64,
                   vkax_bv64_ofNat_toNat hSrc64]; omega
          rw [hLtS, wp_jnz]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          let heSrc := sh.hes[srcIdx]'hSrcLt
          have hGetSrc : sh.hes.getD srcIdx default = heSrc := by
            simp [heSrc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hSrcLt]
          have hSrcM : BitVec.ofNat 64 srcIdx * 32#64 = BitVec.ofNat 64 (32 * srcIdx) := by
            rw [vkax_bv64_mul_stride_var _ 32 (by decide), vkax_bv64_ofNat_toNat hSrc64]
          rcases hiHe srcIdx hSrcLt with ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6,
            lh0, lh1, lh2, lh3, lh4, lh5, lh6⟩
          apply vkax_wp_load64_off (fperm% hMem) liHe
          apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
          rw [show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) =
                BitVec.ofNat 64 (32 * srcIdx) from hSrcM,
              show (inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 4 : BitVec 64) =
                inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 4#64 from rfl]
          apply vkax_wp_load32 (vkax_load_from_eq (fperm% hMem) lh1)
          have hSnsZ := vkax_bv32_zext64_toNat heSrc.sense hh1
          apply vkax_wp_zext32_64; apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
          rw [BitVec.ult_eq_decide, hSnsZ, show (1 : BitVec 64).toNat = 1 from rfl, wp_jnz]
          refine ⟨fun hBadS => ?_, fun hOkS => ?_⟩
          · dsimp only [Arg.val] at hBadS; rw [decide_eq_true_iff] at hBadS
            exact hFail fun h => by
              simp only [hNeg, ite_true] at h
              obtain ⟨s0, hS0, hLe1, _⟩ := h; rw [hSrc] at hS0; cases hS0
              rw [hGetSrc] at hLe1; omega
          · dsimp only [Arg.val] at hOkS; rw [decide_eq_false_iff_not] at hOkS
            have hSnsLe1 : heSrc.sense ≤ 1 := by omega
            apply vkax_wp_load64_off (fperm% hMem) liHe
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) =
                  BitVec.ofNat 64 (32 * srcIdx) from hSrcM,
                show (inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 12 : BitVec 64) =
                  inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 12#64 from rfl]
            apply vkax_wp_load32 (vkax_load_from_eq (fperm% hMem) lh3)
            apply vkax_wp_zext32_64
            apply wp_call_of_spec; apply hMir; dsimp only [vals, Arg.val, vkaxMirrorHeIdxSpec]
            refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr (fperm% hMem) hHdrRo0,
              vkax_frame_eq_shellBufs (fperm% hMem) hInBRo0,
              vkax_frame_eq_shellArrs (fperm% hMem) hInArr0, ?_⟩
            rw [vkax_bv32_zext64_toNat heSrc.twin hh3]
            apply vkax_wp_load64_off (fperm% hMem) liHe
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) =
                  BitVec.ofNat 64 (32 * srcIdx) from hSrcM,
                show (inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 20 : BitVec 64) =
                  inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 20#64 from rfl]
            apply vkax_wp_load32 (vkax_load_from_eq (fperm% hMem) lh5)
            apply vkax_wp_zext32_64
            apply wp_call_of_spec; apply hMir; dsimp only [vals, Arg.val, vkaxMirrorHeIdxSpec]
            refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr (fperm% hMem) hHdrRo0,
              vkax_frame_eq_shellBufs (fperm% hMem) hInBRo0,
              vkax_frame_eq_shellArrs (fperm% hMem) hInArr0, ?_⟩
            rw [vkax_bv32_zext64_toNat heSrc.prev hh5]
            apply vkax_wp_load64_off (fperm% hMem) liHe
            apply vkax_wp_mul64; apply vkax_wp_add64; apply vkax_wp_add64; dsimp only [Arg.val]
            rw [show (BitVec.ofNat 64 srcIdx * 32 : BitVec 64) =
                  BitVec.ofNat 64 (32 * srcIdx) from hSrcM,
                show (inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 16 : BitVec 64) =
                  inP.hes + BitVec.ofNat 64 (32 * srcIdx) + 16#64 from rfl]
            apply vkax_wp_load32 (vkax_load_from_eq (fperm% hMem) lh4)
            apply vkax_wp_zext32_64
            apply wp_call_of_spec; apply hMir; dsimp only [vals, Arg.val, vkaxMirrorHeIdxSpec]
            refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr (fperm% hMem) hHdrRo0,
              vkax_frame_eq_shellBufs (fperm% hMem) hInBRo0,
              vkax_frame_eq_shellArrs (fperm% hMem) hInArr0, ?_⟩
            rw [vkax_bv32_zext64_toNat heSrc.next hh4]
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
            cases hMtw : vkaxMirrorHeIdx? sh heSrc.twin with
            | none =>
                have hGe : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (0#64 - 1#64) = true := by
                  rw [BitVec.ule_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnhe64,
                      show (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
                  unfold vkabMaxCount at hnheMax; omega
                rw [hGe, wp_jnz]
                refine ⟨fun _ => hFail fun h => (by
                  simp only [hNeg, ite_true] at h
                  obtain ⟨s0, hS0, _, hTwS, _⟩ := h; rw [hSrc] at hS0; cases hS0
                  rw [hGetSrc, hMtw] at hTwS; cases hTwS), fun h => absurd h (by decide)⟩
            | some twIdx =>
                have hTwLt : twIdx < sh.hdr.nHes := vkax_mirrorHeIdx_lt_nhes_m hMtw
                have hTw64 : twIdx < 2 ^ 64 := by omega
                have hLt1 : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (BitVec.ofNat 64 twIdx) =
                    false := by
                  rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnhe64,
                      vkax_bv64_ofNat_toNat hTw64]; omega
                rw [hLt1, wp_jnz]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                cases hMnx : vkaxMirrorHeIdx? sh heSrc.prev with
                | none =>
                    have hGe : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (0#64 - 1#64) = true := by
                      rw [BitVec.ule_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnhe64,
                          show (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
                      unfold vkabMaxCount at hnheMax; omega
                    rw [hGe, wp_jnz]
                    refine ⟨fun _ => hFail fun h => (by
                      simp only [hNeg, ite_true] at h
                      obtain ⟨s0, hS0, _, _, hPvS, _⟩ := h; rw [hSrc] at hS0; cases hS0
                      rw [hGetSrc, hMnx] at hPvS; cases hPvS), fun h => absurd h (by decide)⟩
                | some nxIdx =>
                    have hNxLt : nxIdx < sh.hdr.nHes := vkax_mirrorHeIdx_lt_nhes_m hMnx
                    have hNx64 : nxIdx < 2 ^ 64 := by omega
                    have hLt2 : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (BitVec.ofNat 64 nxIdx) =
                        false := by
                      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not,
                          vkax_bv64_ofNat_toNat hnhe64, vkax_bv64_ofNat_toNat hNx64]; omega
                    rw [hLt2, wp_jnz]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
                    cases hMpv : vkaxMirrorHeIdx? sh heSrc.next with
                    | none =>
                        have hGe : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes) (0#64 - 1#64) =
                            true := by
                          rw [BitVec.ule_eq_decide, decide_eq_true_iff,
                              vkax_bv64_ofNat_toNat hnhe64,
                              show (0#64 - 1#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
                          unfold vkabMaxCount at hnheMax; omega
                        rw [hGe, wp_jnz]
                        refine ⟨fun _ => hFail fun h => (by
                          simp only [hNeg, ite_true] at h
                          obtain ⟨s0, hS0, _, _, _, hNxS⟩ := h; rw [hSrc] at hS0; cases hS0
                          rw [hGetSrc, hMpv] at hNxS; cases hNxS), fun h => absurd h (by decide)⟩
                    | some pvIdx =>
                        have hPvLt : pvIdx < sh.hdr.nHes := vkax_mirrorHeIdx_lt_nhes_m hMpv
                        have hPv64 : pvIdx < 2 ^ 64 := by omega
                        have hLt3 : BitVec.ule (BitVec.ofNat 64 sh.hdr.nHes)
                            (BitVec.ofNat 64 pvIdx) = false := by
                          rw [BitVec.ule_eq_decide, decide_eq_false_iff_not,
                              vkax_bv64_ofNat_toNat hnhe64, vkax_bv64_ofNat_toNat hPv64]; omega
                        rw [hLt3, wp_jnz]; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                        exact vkax_wp_shell_he_neg_stores hNeg hnheMax hSrc hGetSrc hMtw hMnx hMpv
                          hTwLt hNxLt hPvLt hSnsLe1 hiM' hSrcM loHe liHe (hiHe srcIdx hSrcLt) hMem
                          fun m8 hm8 => _hJh () m8 ⟨by
                            dsimp only [heOkI]; simp only [hNeg, ite_true]
                            refine ⟨srcIdx, hSrc, ?_⟩; rw [hGetSrc, hMtw, hMnx, hMpv]
                            exact ⟨hSnsLe1, rfl, rfl, rfl⟩, hm8⟩
    · dsimp only [Arg.val] at hPos; rw [hdsSlt, decide_eq_false_iff_not] at hPos
      exact vkax_wp_shell_he_pos_branch hPos hiLt loHe liHe (hiHe i.toNat hiLt) hMem
        (fun hN => hFail fun h => by simp only [hPos, ite_false] at h; exact hN h)
        fun m8 hSnsLe1 hm8 =>
          _hJh () m8 ⟨by dsimp only [heOkI]; simp only [hPos, ite_false]; exact hSnsLe1, hm8⟩

/-- 12a. `brep_vkax_xform_shell_hes`: transform half-edges array (with mirror loop reversal). -/
public theorem vkax_xform_shell_hes_wp (Γ : Env)
    (hMir : Γ.Has "brep_vkax_mirror_he_idx" vkaxMirrorHeIdxSpec) :
    ∀ xs m Q X, vkaxXformShellHesSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_shell_hes.body xs m Q X := by
  dsimp only [brep_vkax_xform_shell_hes, vkaxXformShellHesSpec]
  rintro ⟨ds, inHPtr, inBPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨mat, sh, inP, outP, inC, outC, R, hdsEq, hHdrOk, hInC, hOutC, hMem, hR, hPost⟩
  dsimp only at hdsEq hMem hR hPost
  let fHe := vkaxXformStepHeAt mat sh
  let heCondAt : ∀ (j : Nat), j < sh.hes.length → Prop := fun j hj =>
    if vkaxMatDetSign mat < 0 then
      ∃ src, vkaxMirrorHeIdx? sh j = some src ∧
        let he := sh.hes.getD src default
        he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
        (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
        (vkaxMirrorHeIdx? sh he.next).isSome = true
    else (sh.hes[j]'hj).sense ≤ 1
  let hesOk : Prop :=
    if vkaxMatDetSign mat < 0 then
      ∀ (i : Nat), i < sh.hes.length →
        ∃ src, vkaxMirrorHeIdx? sh i = some src ∧
          let he := sh.hes.getD src default
          he.sense ≤ 1 ∧ (vkaxMirrorHeIdx? sh he.twin).isSome = true ∧
          (vkaxMirrorHeIdx? sh he.prev).isSome = true ∧
          (vkaxMirrorHeIdx? sh he.next).isSome = true
    else ∀ he ∈ sh.hes, he.sense ≤ 1
  have hHold : VkaxHoldPost (∀ rc m',
      (rc = 1#64 ↔ hesOk) →
      (rc = 1#64 → let outSh := vkaxXformShell mat sh
        ((VkaxArrayAt 32 VkaxStepHeAt outP.hes outSh.hes ⋆
          VkaxSlotArray 32 VkaxStepHeSlot
            (outP.hes + BitVec.ofNat 64 (32 * outSh.hes.length))
            (outC.hesCap - outSh.hes.length)) ⋆ R) m') →
      (rc ≠ 1#64 → (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ R) m') →
      Q (rc, ()) m') := ⟨hPost⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hHdrRo0 := (hR mR0 hR0).1
  have hInBRo0 := (hR mR0 hR0).2.1
  have hInArr0 := (hR mR0 hR0).2.2.1
  have hOutBRo0 := (hR mR0 hR0).2.2.2
  have hnheMax : sh.hdr.nHes ≤ vkabMaxCount := hHdrOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnheLen : sh.hes.length = sh.hdr.nHes := hHdrOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnhe64 : sh.hdr.nHes < 2 ^ 64 := by unfold vkabMaxCount at hnheMax; omega
  have hoHeCap : sh.hdr.nHes ≤ outC.hesCap := hOutC.2.2.2.2.2.2.2.1
  have lhNHe := hHdrRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have loHe := hOutBRo0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Func.wp brep_vkax_xform_shell_hes_body
  apply vkax_wp_load64_off hMem0 lhNHe
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.hes.length ∧
      (∀ (j : Nat) (hj : j < sh.hes.length), j < i.toNat → heCondAt j hj) ∧
      (VkaxArrayAt 32 VkaxStepHeAt outP.hes ((List.range i.toNat).map fHe) ⋆
       VkaxSlotArray 32 VkaxStepHeSlot (outP.hes + BitVec.ofNat 64 (32 * i.toNat))
        (outC.hesCap - i.toNat) ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.hes.length - i.toNat)
  · fjump
    have h0n : (0 : BitVec 64).toNat = 0 := rfl
    refine ⟨by rw [h0n]; exact Nat.zero_le _, fun _ _ hj => by rw [h0n] at hj; omega, ?_⟩
    simp only [h0n, List.range_zero, List.map_nil, VkaxArrayAt, Nat.mul_zero, Nat.sub_zero,
      show outP.hes + BitVec.ofNat 64 0 = outP.hes by simp]; fperm hMem0
  rename_i ml1 hIH1 hi1Le hHePrev hml1
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt1 => ?_, fun hGe1 => ?_⟩
  · dsimp only [Arg.val] at hLt1
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnhe64] at hLt1
    have hiLt : i.toNat < sh.hes.length := hnheLen.symm ▸ hLt1
    have hiCap : i.toNat < outC.hesCap := by omega
    rw [vkax_slotArray_cons_at 32 VkaxStepHeSlot outP.hes hiCap] at hml1
    refine vkax_wp_shell_he_body hMir hdsEq hHdrOk hHdrRo0 hInBRo0 hInArr0 loHe hiLt
      (by fperm hml1) (fun hNotI => ?_) fun m8 hOkI hm8 => ?_
    · have hR0' := vkax_slotArray_uncons_at 32 VkaxStepHeSlot outP.hes hiCap (fperm% hml1)
      have hR1 := vkax_array_restore_slot (k := i.toNat) (cap := outC.hesCap) (R := Eq mR0)
        (fun _ _ _ hx => vkax_stepHeAt_to_slot hx) (xs := (List.range i.toNat).map fHe)
        (by simp) (by omega) (by fperm hR0')
      exact hHold.val 3#64 ml1
        (vkax_fail_rc_iff (by decide) fun hAll => by
          dsimp only [hesOk] at hAll
          by_cases hN : vkaxMatDetSign mat < 0
          · simp only [hN, ite_true] at hAll hNotI; exact hNotI (hAll i.toNat hiLt)
          · simp only [hN, ite_false] at hAll hNotI
            exact hNotI (hAll _ (List.getElem_mem hiLt)))
        (fun h => absurd h (by decide)) (fun _ => vkax_eq_to_frame hR0 (by fperm hR1))
    · apply vkax_wp_add64; dsimp only [Arg.val]
      have hi1 := vkax_hdr_succ_lt hnheMax i hLt1
      rw [wp_jump]; apply hIH1 (i + 1, ()) m8 (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, fun j hj hjl => ?_, ?_⟩
      · rw [hi1] at hjl; by_cases hje : j < i.toNat
        · exact hHePrev j hj hje
        · have hjEq : j = i.toNat := by omega
          subst hjEq; exact hOkI
      · rw [hi1, List.range_succ, List.map_append, List.map_singleton,
            vkax_arrayAt_append 32 VkaxStepHeAt outP.hes]
        simp only [List.length_map, List.length_range]; fperm hm8
  · dsimp only [Arg.val] at hGe1
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnhe64] at hGe1
    have hiEq : i.toNat = sh.hes.length := by omega
    rw [hiEq] at hml1
    have hAllHe : hesOk := by
      dsimp only [hesOk]; by_cases hN : vkaxMatDetSign mat < 0
      · simp only [hN, ite_true]; intro j hj
        have h := hHePrev j hj (hiEq ▸ hj); simpa only [heCondAt, hN, ite_true] using h
      · simp only [hN, ite_false]; intro he hhe
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hhe
        have h := hHePrev j hj (hiEq ▸ hj); simpa only [heCondAt, hN, ite_false] using h
    have hW : ((VkaxArrayAt 32 VkaxStepHeAt outP.hes (vkaxXformShell mat sh).hes ⋆
        VkaxSlotArray 32 VkaxStepHeSlot
          (outP.hes + BitVec.ofNat 64 (32 * (vkaxXformShell mat sh).hes.length))
          (outC.hesCap - (vkaxXformShell mat sh).hes.length)) ⋆ Eq mR0) ml1 := by
      dsimp only [vkaxXformShell]; simp only [List.length_map, List.length_range]; fperm hml1
    exact hHold.val 1#64 ml1 ⟨fun _ => hAllHe, fun _ => rfl⟩
      (fun _ => vkax_eq_to_frame hR0 hW) (fun h => absurd rfl h)

/-- 12b. `brep_vkax_xform_shell_tail`: copy `loops..solids` and write `out_hdr`. -/
public theorem vkax_xform_shell_tail_wp (Γ : Env) :
    ∀ xs m Q X, vkaxXformShellTailSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_shell_tail.body xs m Q X := by
  dsimp only [brep_vkax_xform_shell_tail, vkaxXformShellTailSpec]
  rintro ⟨inHPtr, inBPtr, outBPtr, outHPtr, ⟨⟩⟩ m Q X
    ⟨sh, inP, outP, inC, outC, R, hHdrOk, _, hOutC, hMem, hR, hPost⟩
  dsimp only at hMem hR hPost
  have hHold : VkaxHoldPost (∀ m',
      ((VkaxShellTailWritten outP sh outC ⋆ VkaxShellHdrAt outHPtr sh.hdr) ⋆ R) m' →
      Q (1#64, ()) m') := ⟨hPost⟩
  obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
  have hMem0 : ((VkaxShellTailSlots outP outC ⋆ VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) m :=
    sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
  have hHdrRo0 := (hR mR0 hR0).1
  have hInBRo0 := (hR mR0 hR0).2.1
  have hInArr0 := (hR mR0 hR0).2.2.1
  have hOutBRo0 := (hR mR0 hR0).2.2.2
  rcases hHdrOk with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hnlMax, hnlLen, _, hnfMax, hnfLen, _, hnshMax, hnshLen, _, hnsoMax, hnsoLen, _, _⟩
  rcases hHdrRo0 with ⟨_, _, _, _, _, _, _, _, hnl64, hnf64, hnsh64, hnso64, _, _,
    _, _, _, _, _, _, _, _, lhNL, lhNF, lhNSh, lhNSo, _, _⟩
  rcases hInBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, liL, _, liF, _, liSh, _, liSo, _⟩
  rcases hOutBRo0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, loL, _, loF, _, loSh, _, loSo, _⟩
  rcases hInArr0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hiL, hiF, hiSh, hiSo⟩
  have hoLCap : sh.hdr.nLoops ≤ outC.loopsCap := hOutC.2.2.2.2.2.2.2.2.1
  have hoFCap : sh.hdr.nFaces ≤ outC.facesCap := hOutC.2.2.2.2.2.2.2.2.2.1
  have hoShCap : sh.hdr.nShells ≤ outC.shellsCap := hOutC.2.2.2.2.2.2.2.2.2.2.1
  have hoSoCap : sh.hdr.nSolids ≤ outC.solidsCap := hOutC.2.2.2.2.2.2.2.2.2.2.2
  unfold Func.wp brep_vkax_xform_shell_tail_body
  apply vkax_wp_load64_off hMem0 lhNL; apply vkax_wp_load64_off hMem0 lhNF
  apply vkax_wp_load64_off hMem0 lhNSh; apply vkax_wp_load64_off hMem0 lhNSo
  -- Loop 1: loops
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ sh.loops.length ∧
      (VkaxArrayAt 16 VkaxStepLoopAt outP.loops (sh.loops.take i.toNat) ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot (outP.loops + BitVec.ofNat 64 (16 * i.toNat))
        (outC.loopsCap - i.toNat) ⋆
       VkaxArraySlots 8 outP.faces outC.facesCap ⋆
       VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap ⋆
       VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆
       VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) ml)
    (μ := fun (i, ()) => sh.loops.length - i.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkaxArrayAt,
      Nat.mul_zero, Nat.sub_zero, show outP.loops + BitVec.ofNat 64 0 = outP.loops by simp]
    unfold VkaxShellTailSlots at hMem0; fperm hMem0
  rename_i ml2 hIH2 hi2Le hml2
  apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
  rw [wp_jnz]; refine ⟨fun hLt2 => ?_, fun hGe2 => ?_⟩
  · dsimp only [Arg.val] at hLt2
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnl64] at hLt2
    have hiLt : i.toNat < sh.loops.length := hnlLen.symm ▸ hLt2
    have hiM' : i * 16 = BitVec.ofNat 64 (16 * i.toNat) :=
      vkax_bv64_mul_stride_var i 16 (by decide)
    let bp := outP.loops + BitVec.ofNat 64 (16 * i.toNat)
    rcases hiL i.toNat hiLt with ⟨hl0, hl1, hl2, hl3, ll0, ll1, ll2, ll3⟩
    rw [vkax_slotArray_cons_at 16 VkaxStepLoopSlot outP.loops (by omega)] at hml2
    obtain ⟨w0, w1, w2, w3, hmL⟩ :=
      vkax_stepLoopSlot_unpack (fperm% hml2 : (VkaxStepLoopSlot bp ⋆ _) ml2)
    refine vkax_wp_copy32_0 hiM' (fperm% hmL) loL liL ll0 fun m1 hm1 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm1) loL liL ll1 fun m2 hm2 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm2) loL liL ll2 fun m3 hm3 => ?_
    refine vkax_wp_copy32 hiM' (fperm% hm3) loL liL ll3 fun m4 hm4 => ?_
    have hAt := vkax_stepLoopAt_of_stores hl0 hl1 hl2 hl3 (by fperm hm4)
    apply vkax_wp_add64; dsimp only [Arg.val]; have hi1 := vkax_hdr_succ_lt hnlMax i hLt2
    rw [wp_jump]; apply hIH2 (i + 1, ()) m4 (by rw [hi1]; omega)
    refine ⟨by rw [hi1]; omega, ?_⟩
    rw [hi1, List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some,
      vkax_arrayAt_append 16 VkaxStepLoopAt outP.loops]
    simp only [List.length_take, Nat.min_eq_left hi2Le]; fperm hAt
  · dsimp only [Arg.val] at hGe2
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnl64] at hGe2
    have hiEq : i.toNat = sh.loops.length := by omega
    rw [hiEq, List.take_length] at hml2; clear hIH2 hi2Le hiEq hGe2
    -- Loop 2: faces
    floop_inv
      (inv := fun (i, ()) ml =>
        i.toNat ≤ sh.faces.length ∧
        (VkaxArrayAt 16 VkaxStepLoopAt outP.loops sh.loops ⋆
         VkaxSlotArray 16 VkaxStepLoopSlot (outP.loops + BitVec.ofNat 64 (16 * sh.loops.length))
          (outC.loopsCap - sh.loops.length) ⋆
         VkaxArrayAt 64 VkaxFaceAt outP.faces (sh.faces.take i.toNat) ⋆
         VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * i.toNat))
          (outC.facesCap - i.toNat) ⋆
         VkaxSlotArray 32 VkaxStepShellSlot outP.shells outC.shellsCap ⋆
         VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆
         VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) ml)
      (μ := fun (i, ()) => sh.faces.length - i.toNat)
    · fjump; refine ⟨Nat.zero_le _, ?_⟩
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkaxArrayAt,
        Nat.mul_zero, Nat.sub_zero, show outP.faces + BitVec.ofNat 64 0 = outP.faces by simp]
      fperm hml2
    rename_i ml3 hIH3 hi3Le hml3
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hLt3 => ?_, fun hGe3 => ?_⟩
    · dsimp only [Arg.val] at hLt3
      rw [BitVec.ult_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnf64] at hLt3
      have hiLt : i.toNat < sh.faces.length := hnfLen.symm ▸ hLt3
      rw [vkax_arraySlots_cons_at 8 outP.faces (by omega)] at hml3
      refine vkax_wp_copy_face8 (fperm% hml3) loF liF (hiF i.toNat hiLt) fun m8 hm8 => ?_
      apply vkax_wp_add64; dsimp only [Arg.val]; have hi1 := vkax_hdr_succ_lt hnfMax i hLt3
      rw [wp_jump]; apply hIH3 (i + 1, ()) m8 (by rw [hi1]; omega)
      refine ⟨by rw [hi1]; omega, ?_⟩
      rw [hi1, List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some,
        vkax_arrayAt_append 64 VkaxFaceAt outP.faces]
      simp only [List.length_take, Nat.min_eq_left hi3Le]; fperm hm8
    · dsimp only [Arg.val] at hGe3
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnf64] at hGe3
      have hiEq : i.toNat = sh.faces.length := by omega
      rw [hiEq, List.take_length] at hml3; clear hIH3 hi3Le hiEq hGe3
      -- Loop 3: shells
      floop_inv
        (inv := fun (i, ()) ml =>
          i.toNat ≤ sh.shells.length ∧
          (VkaxArrayAt 16 VkaxStepLoopAt outP.loops sh.loops ⋆
           VkaxSlotArray 16 VkaxStepLoopSlot (outP.loops + BitVec.ofNat 64 (16 * sh.loops.length))
            (outC.loopsCap - sh.loops.length) ⋆
           VkaxArrayAt 64 VkaxFaceAt outP.faces sh.faces ⋆
           VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * sh.faces.length))
            (outC.facesCap - sh.faces.length) ⋆
           VkaxArrayAt 32 VkaxStepShellAt outP.shells (sh.shells.take i.toNat) ⋆
           VkaxSlotArray 32 VkaxStepShellSlot (outP.shells + BitVec.ofNat 64 (32 * i.toNat))
            (outC.shellsCap - i.toNat) ⋆
           VkaxSlotArray 16 VkaxStepLoopSlot outP.solids outC.solidsCap ⋆
           VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) ml)
        (μ := fun (i, ()) => sh.shells.length - i.toNat)
      · fjump; refine ⟨Nat.zero_le _, ?_⟩
        simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkaxArrayAt,
          Nat.mul_zero, Nat.sub_zero, show outP.shells + BitVec.ofNat 64 0 = outP.shells by simp]
        fperm hml3
      rename_i ml4 hIH4 hi4Le hml4
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
      rw [wp_jnz]; refine ⟨fun hLt4 => ?_, fun hGe4 => ?_⟩
      · dsimp only [Arg.val] at hLt4
        rw [BitVec.ult_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnsh64] at hLt4
        have hiLt : i.toNat < sh.shells.length := hnshLen.symm ▸ hLt4
        rw [vkax_slotArray_cons_at 32 VkaxStepShellSlot outP.shells (by omega)] at hml4
        refine vkax_wp_copy_shell7 (fperm% hml4) loSh liSh (hiSh i.toNat hiLt) fun m7 hm7 => ?_
        apply vkax_wp_add64; dsimp only [Arg.val]; have hi1 := vkax_hdr_succ_lt hnshMax i hLt4
        rw [wp_jump]; apply hIH4 (i + 1, ()) m7 (by rw [hi1]; omega)
        refine ⟨by rw [hi1]; omega, ?_⟩
        rw [hi1, List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some,
          vkax_arrayAt_append 32 VkaxStepShellAt outP.shells]
        simp only [List.length_take, Nat.min_eq_left hi4Le]; fperm hm7
      · dsimp only [Arg.val] at hGe4
        rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnsh64] at hGe4
        have hiEq : i.toNat = sh.shells.length := by omega
        rw [hiEq, List.take_length] at hml4; clear hIH4 hi4Le hiEq hGe4
        -- Loop 4: solids
        floop_inv
          (inv := fun (i, ()) ml =>
            i.toNat ≤ sh.solids.length ∧
            (VkaxArrayAt 16 VkaxStepLoopAt outP.loops sh.loops ⋆
             VkaxSlotArray 16 VkaxStepLoopSlot (outP.loops + BitVec.ofNat 64 (16 * sh.loops.length))
              (outC.loopsCap - sh.loops.length) ⋆
             VkaxArrayAt 64 VkaxFaceAt outP.faces sh.faces ⋆
             VkaxArraySlots 8 (outP.faces + BitVec.ofNat 64 (64 * sh.faces.length))
              (outC.facesCap - sh.faces.length) ⋆
             VkaxArrayAt 32 VkaxStepShellAt outP.shells sh.shells ⋆
             VkaxSlotArray 32 VkaxStepShellSlot
              (outP.shells + BitVec.ofNat 64 (32 * sh.shells.length))
              (outC.shellsCap - sh.shells.length) ⋆
             VkaxArrayAt 16 VkaxStepSolidAt outP.solids (sh.solids.take i.toNat) ⋆
             VkaxSlotArray 16 VkaxStepLoopSlot (outP.solids + BitVec.ofNat 64 (16 * i.toNat))
              (outC.solidsCap - i.toNat) ⋆
             VkaxWord64Slots outHPtr 14 ⋆ Eq mR0) ml)
          (μ := fun (i, ()) => sh.solids.length - i.toNat)
        · fjump; refine ⟨Nat.zero_le _, ?_⟩
          simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, VkaxArrayAt,
            Nat.mul_zero, Nat.sub_zero, show outP.solids + BitVec.ofNat 64 0 = outP.solids by simp]
          fperm hml4
        rename_i ml5 hIH5 hi5Le hml5
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
        rw [wp_jnz]; refine ⟨fun hLt5 => ?_, fun hGe5 => ?_⟩
        · dsimp only [Arg.val] at hLt5
          rw [BitVec.ult_eq_decide, decide_eq_true_iff, vkax_bv64_ofNat_toNat hnso64] at hLt5
          have hiLt : i.toNat < sh.solids.length := hnsoLen.symm ▸ hLt5
          rw [vkax_slotArray_cons_at 16 VkaxStepLoopSlot outP.solids (by omega)] at hml5
          refine vkax_wp_copy_solid4 (fperm% hml5) loSo liSo (hiSo i.toNat hiLt) fun m4 hm4 => ?_
          apply vkax_wp_add64; dsimp only [Arg.val]; have hi1 := vkax_hdr_succ_lt hnsoMax i hLt5
          rw [wp_jump]; apply hIH5 (i + 1, ()) m4 (by rw [hi1]; omega)
          refine ⟨by rw [hi1]; omega, ?_⟩
          rw [hi1, List.take_add_one, List.getElem?_eq_getElem hiLt, Option.toList_some,
            vkax_arrayAt_append 16 VkaxStepSolidAt outP.solids]
          simp only [List.length_take, Nat.min_eq_left hi5Le]; fperm hm4
        · dsimp only [Arg.val] at hGe5
          rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, vkax_bv64_ofNat_toNat hnso64] at hGe5
          have hiEq : i.toNat = sh.solids.length := by omega
          rw [hiEq, List.take_length] at hml5; clear hIH5 hi5Le hiEq hGe5
          refine vkax_wp_store_shell_hdr (fperm% hml5) (hR mR0 hR0).1 fun mh14 hmh14 => ?_
          have hOut : ((VkaxShellTailWritten outP sh outC ⋆ VkaxShellHdrAt outHPtr sh.hdr) ⋆
              Eq mR0) mh14 := by unfold VkaxShellTailWritten; fperm hmh14
          exact hHold.val mh14 (vkax_eq_to_frame hR0 hOut)

/-- 12c. `brep_vkax_check_shell_in_bufs`: read-only input buffer pointer & capacity validator. -/
public theorem vkax_check_shell_in_bufs_wp (Γ : Env) :
    ∀ xs m Q X, vkaxCheckShellInBufsSpec xs m Q X →
      Func.wp Γ brep_vkax_check_shell_in_bufs.body xs m Q X := by
  dsimp only [brep_vkax_check_shell_in_bufs, vkaxCheckShellInBufsSpec]
  rintro ⟨hdrPtr, inBPtr, ⟨⟩⟩ m Q X ⟨sh, inP, inC, hHdrOk, hHdr, hInB, hInArr, hQ⟩
  rcases hHdrOk with ⟨_, _, _, _, _, _, _, hncpLen, _, hnkLen, _, hnppLen, _, hnpcLen, _⟩
  rcases hInArr with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hiCpNe, hiKNe, hiPpNe, hiPcNe, _⟩
  unfold Func.wp brep_vkax_check_shell_in_bufs_body
  apply vkax_wp_ptr_block12 hHdr hInB
    ⟨fun h => hiCpNe (hncpLen.symm ▸ h), fun h => hiKNe (hnkLen.symm ▸ h),
     fun h => hiPpNe (hnppLen.symm ▸ h), fun h => hiPcNe (hnpcLen.symm ▸ h)⟩
  apply vkax_wp_cap_block12 hHdr hInB
    (fun hBad => hQ 5#64 (vkax_fail_rc_iff (by decide) hBad))
  intro hOk; exact hQ 1#64 ⟨fun _ => hOk, fun _ => rfl⟩

/-- 12d. `brep_vkax_check_shell_out_bufs`: read-only output buffer pointer & capacity validator. -/
public theorem vkax_check_shell_out_bufs_wp (Γ : Env) :
    ∀ xs m Q X, vkaxCheckShellOutBufsSpec xs m Q X →
      Func.wp Γ brep_vkax_check_shell_out_bufs.body xs m Q X := by
  dsimp only [brep_vkax_check_shell_out_bufs, vkaxCheckShellOutBufsSpec]
  rintro ⟨hdrPtr, outBPtr, ⟨⟩⟩ m Q X
    ⟨sh, outP, outC, hHdrOk, hHdr, hOutB, hoCpNe, hoKNe, hoPpNe, hoPcNe, hQ⟩
  rcases hHdrOk with ⟨_, _, _, _, _, _, _, hncpLen, _, hnkLen, _, hnppLen, _, hnpcLen, _⟩
  unfold Func.wp brep_vkax_check_shell_out_bufs_body
  apply vkax_wp_ptr_block12 hHdr hOutB
    ⟨fun h => hoCpNe (hncpLen.symm ▸ h), fun h => hoKNe (hnkLen.symm ▸ h),
     fun h => hoPpNe (hnppLen.symm ▸ h), fun h => hoPcNe (hnpcLen.symm ▸ h)⟩
  apply vkax_wp_cap_block12 hHdr hOutB
    (fun hBad => hQ 5#64 (vkax_fail_rc_iff (by decide) hBad))
  intro hOk; exact hQ 1#64 ⟨fun _ => hOk, fun _ => rfl⟩

/-- **[EXPORT 4]** `brep_vkax_xform_shell` total-correctness FrameCalc V2.10 WP proof. -/
public theorem vkax_xform_shell_wp (Γ : Env)
    (hDet : Γ.Has "brep_vkax_mat_det_sign" vkaxMatDetSignSpec)
    (hChkIn : Γ.Has "brep_vkax_check_shell_in_bufs" vkaxCheckShellInBufsSpec)
    (hChkOut : Γ.Has "brep_vkax_check_shell_out_bufs" vkaxCheckShellOutBufsSpec)
    (hGeom : Γ.Has "brep_vkax_xform_shell_geom" vkaxXformShellGeomSpec)
    (hHes : Γ.Has "brep_vkax_xform_shell_hes" vkaxXformShellHesSpec)
    (hTail : Γ.Has "brep_vkax_xform_shell_tail" vkaxXformShellTailSpec) :
    ∀ xs m Q X, vkaxXformShellSpec xs m Q X →
      Func.wp Γ brep_vkax_xform_shell.body xs m Q X := by
  dsimp only [brep_vkax_xform_shell]
  intro ⟨matPtr, inHPtr, inBPtr, outBPtr, outHPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_vkax_xform_shell_body
  dsimp only [vkaxXformShellSpec] at hPre
  rcases hPre with ⟨hNull, hQ3⟩ | ⟨mat, sh, inP, outP, inC, outC, R, hMNe, hIHNe, hIBNe, hOBNe,
      hOHNe, hoCpNe, hoKNe, hoPpNe, hoPcNe, hMem, hR, hPost⟩
  · exact vkax_wp_shell_null5_fail hNull hQ3
  · have hHold : VkaxHoldPost (∀ rc m',
        (rc = 1#64 ↔ VkaxXformShellOk mat sh inC outC) →
        (rc = 1#64 → ((VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆
          VkaxShellTopoWritten outP (vkaxXformShell mat sh) outC ⋆ VkaxShellHdrAt outHPtr sh.hdr) ⋆
            R) m') →
        (rc ≠ 1#64 → ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
          VkaxWord64Slots outHPtr 14) ⋆ R) m') → Q (rc, ()) m') := ⟨hPost⟩
    obtain ⟨mW0, mR0, hu0, hdj0, hW0, hR0⟩ := sep_iff.mp hMem
    have hEqR : ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
        VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mW0, mR0, hu0, hdj0, hW0, rfl⟩
    rcases hR mR0 hR0 with ⟨hMatRo0, hHdrRo0, hInBRo0, hInArr0, hOutBRo0⟩
    rcases hHdrRo0 with ⟨hnv64, hnsu64, hncp64, hnk64, hnpp64, hnpc64, hne64, hnhe64,
      hnl64, hnf64, hnsh64, hnso64, hcs64, _,
      lhNV, lhNSu, lhNCp, lhNK, lhNPp, lhNPc, lhNE, lhNHe, lhNL, lhNF, lhNSh, lhNSo, lhCS, _⟩
    rcases hInArr0 with ⟨hnvLen, hnsuLen, hncpLen, hnkLen, hnppLen, hnpcLen, hneLen, hnheLen,
      hnlLen, hnfLen, hnshLen, hnsoLen, _⟩
    have hFail : ∀ (rc : BitVec 64), rc ≠ 1#64 → ¬ VkaxXformShellOk mat sh inC outC →
      Q (rc, ()) m :=
      fun rc hNe hNot =>
        hHold.val rc m (vkax_fail_rc_iff hNe hNot) (fun h => absurd h hNe) (fun _ => hMem)
    apply vkax_wp_shell_null5_ok hMNe hIHNe hIBNe hOBNe hOHNe
    apply wp_call_of_spec; apply hDet; dsimp only [vals, Arg.val, vkaxMatDetSignSpec]
    right; refine ⟨mat, hMNe, vkax_frame_eq_mat3 hEqR hMatRo0, fun ds hDsOk hDsBad => ?_⟩
    apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]
    rw [wp_jnz]; refine ⟨fun hDs0 => ?_, fun hDsNe0 => ?_⟩
    · dsimp only [Arg.val] at hDs0; rw [decide_eq_true_iff] at hDs0
      have hNotMat : ¬ VkaxRigidMatOk mat := fun h => by
        have h1 := hDsOk h; rw [hDs0] at h1
        have hSign := (vkax_rigid_mat_det_sign h).1
        have hI : (BitVec.ofInt 64 (vkaxMatDetSign mat)).toInt = vkaxMatDetSign mat :=
          vkax_bv64_ofInt_toInt (by rcases hSign with hs | hs <;> (unfold vkabInI64; omega))
        rw [← h1] at hI; rcases hSign with hs | hs <;> simp at hI <;> omega
      exact hFail 3#64 (by decide) fun h => hNotMat h.1
    · dsimp only [Arg.val] at hDsNe0; rw [decide_eq_false_iff_not] at hDsNe0
      have hMatOk : VkaxRigidMatOk mat := Classical.byContradiction fun h => hDsNe0 (hDsBad h)
      have hdsVal : ds = BitVec.ofInt 64 (vkaxMatDetSign mat) := hDsOk hMatOk
      have hdsEq : ds.toInt = vkaxMatDetSign mat := by
        rw [hdsVal]; apply vkax_bv64_ofInt_toInt
        rcases (vkax_rigid_mat_det_sign hMatOk).1 with hs | hs <;> (unfold vkabInI64; omega)
      apply vkax_wp_load64 (vkax_load_from_eq hEqR lhNV)
      apply vkax_wp_load64_off hEqR lhNSu; apply vkax_wp_load64_off hEqR lhNCp
      apply vkax_wp_load64_off hEqR lhNK; apply vkax_wp_load64_off hEqR lhNPp
      apply vkax_wp_load64_off hEqR lhNPc; apply vkax_wp_load64_off hEqR lhNE
      apply vkax_wp_load64_off hEqR lhNHe; apply vkax_wp_load64_off hEqR lhNL
      apply vkax_wp_load64_off hEqR lhNF; apply vkax_wp_load64_off hEqR lhNSh
      apply vkax_wp_load64_off hEqR lhNSo; apply vkax_wp_load64_off hEqR lhCS
      have hMC : vkabMaxCount < 2 ^ 64 := by unfold vkabMaxCount; omega
      have hMS : vkabMaxScaleMul < 2 ^ 64 := by unfold vkabMaxScaleMul; omega
      apply vkax_wp_hdr_range (lo := 1) hnv64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb1
      apply vkax_wp_hdr_range (lo := 1) hnsu64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb2
      apply vkax_wp_hdr_max hncp64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb3
      apply vkax_wp_hdr_max hnk64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb4
      apply vkax_wp_hdr_max hnpp64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb5
      apply vkax_wp_hdr_max hnpc64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb6
      apply vkax_wp_hdr_range (lo := 1) hne64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb7
      apply vkax_wp_hdr_range (lo := 1) hnhe64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb8
      apply vkax_wp_hdr_range (lo := 1) hnl64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb9
      apply vkax_wp_hdr_range (lo := 1) hnf64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb10
      apply vkax_wp_hdr_range (lo := 1) hnsh64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb11
      apply vkax_wp_hdr_range (lo := 1) hnso64 hMC (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb12
      apply vkax_wp_hdr_range (lo := 1) hcs64 hMS (fun h => hFail 3#64 (by decide) fun hO =>
        by have := hO.2.1; unfold VkaxShellHdrOk at this; omega); intro hb13
      have hHdrOk : VkaxShellHdrOk sh := vkax_hdr_bounds_check
        ⟨hnvLen, hnsuLen, hncpLen, hnkLen, hnppLen, hnpcLen, hneLen, hnheLen, hnlLen, hnfLen,
         hnshLen, hnsoLen⟩
        ⟨hb1.1, hb1.2, hb2.1, hb2.2, hb3, hb4, hb5, hb6, hb7.1, hb7.2, hb8.1, hb8.2, hb9.1, hb9.2,
         hb10.1, hb10.2, hb11.1, hb11.2, hb12.1, hb12.2, hb13.1, hb13.2⟩
      -- Call brep_vkax_check_shell_in_bufs
      apply wp_call_of_spec; apply hChkIn; dsimp only [vals, Arg.val, vkaxCheckShellInBufsSpec]
      refine ⟨sh, inP, inC, hHdrOk, vkax_frame_eq_shellHdr hEqR (hR mR0 hR0).2.1,
        vkax_frame_eq_shellBufs hEqR (hR mR0 hR0).2.2.1,
        vkax_frame_eq_shellArrs hEqR (hR mR0 hR0).2.2.2.1, fun irc hIrcIff => ?_⟩
      apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
      refine ⟨fun hINe => ?_, fun hIEq => ?_⟩
      · dsimp only [Arg.val] at hINe; rw [decide_eq_true_iff] at hINe
        exact hFail irc hINe fun hO => hINe (hIrcIff.mpr hO.2.2.1)
      · dsimp only [Arg.val] at hIEq; rw [decide_eq_false_iff_not, Classical.not_not] at hIEq
        have hInCapsOk := hIrcIff.mp hIEq
        -- Call brep_vkax_check_shell_out_bufs
        apply wp_call_of_spec; apply hChkOut; dsimp only [vals, Arg.val, vkaxCheckShellOutBufsSpec]
        refine ⟨sh, outP, outC, hHdrOk, vkax_frame_eq_shellHdr hEqR (hR mR0 hR0).2.1,
          vkax_frame_eq_shellBufs hEqR (hR mR0 hR0).2.2.2.2, hoCpNe, hoKNe, hoPpNe, hoPcNe,
          fun orc hOrcIff => ?_⟩
        apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
        refine ⟨fun hONe => ?_, fun hOEq => ?_⟩
        · dsimp only [Arg.val] at hONe; rw [decide_eq_true_iff] at hONe
          exact hFail orc hONe fun hO => hONe (hOrcIff.mpr hO.2.2.2.1)
        · dsimp only [Arg.val] at hOEq; rw [decide_eq_false_iff_not, Classical.not_not] at hOEq
          have hOutCapsOk := hOrcIff.mp hOEq
          -- Call brep_vkax_xform_shell_geom
          apply wp_call_of_spec; apply hGeom; dsimp only [vals, Arg.val, vkaxXformShellGeomSpec]
          refine ⟨mat, sh, inP, outP, inC, outC, _, hMNe, hMatOk, hdsEq, hHdrOk, hInCapsOk,
            hOutCapsOk, hoCpNe, hoKNe, hoPpNe, hoPcNe, by fperm hEqR, by
              intro mF hmF; exact
                ⟨vkax_frame_eq_mat3 (fperm% hmF) hMatRo0,
                 vkax_frame_eq_shellHdr (fperm% hmF) (hR mR0 hR0).2.1,
                 vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.2.1,
                 vkax_frame_eq_shellArrs (fperm% hmF) (hR mR0 hR0).2.2.2.1,
                 vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.2.2.2⟩,
            fun grc mG hGrcIff hGrcOk hGrcBad => ?_⟩
          apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
          refine ⟨fun hGNe => ?_, fun hGEq => ?_⟩
          · dsimp only [Arg.val] at hGNe; rw [decide_eq_true_iff] at hGNe
            have hNotGeom : ¬ VkaxXformShellOk mat sh inC outC := fun hO => by
              apply hGNe; apply hGrcIff.mpr
              exact ⟨hO.2.2.2.2.1, hO.2.2.2.2.2.1, hO.2.2.2.2.2.2.1,
                     fun hd => hO.2.2.2.2.2.2.2.1 (hdsEq ▸ hd),
                     fun ed hed => ⟨fun hd => (hO.2.2.2.2.2.2.2.2.1 ed hed).1 (hdsEq ▸ hd),
                       fun hck => by simpa only [hdsEq] using (hO.2.2.2.2.2.2.2.2.1 ed hed).2 hck⟩⟩
            exact hHold.val grc mG (vkax_fail_rc_iff hGNe hNotGeom) (fun h => absurd h hGNe)
              (fun _ => vkax_eq_to_frame hR0 (by fperm (hGrcBad hGNe)))
          · dsimp only [Arg.val] at hGEq; rw [decide_eq_false_iff_not, Classical.not_not] at hGEq
            have hGeomOk := hGrcIff.mp hGEq
            have hmG := hGrcOk hGEq
            have hGeomLen := vkax_xform_geom_len (mat := mat)
              ⟨hnvLen, hnsuLen, hncpLen, hnkLen, hnppLen, hnpcLen, hneLen⟩ hOutCapsOk
            have hmG' : (VkaxSlotArray 32 VkaxStepHeSlot outP.hes outC.hesCap ⋆
                (VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆
                 VkaxShellTailSlots outP outC ⋆ VkaxWord64Slots outHPtr 14 ⋆ Eq mR0)) mG := by
              unfold VkaxShellTopoSlots at hmG; unfold VkaxShellTailSlots; fperm hmG
            -- Call brep_vkax_xform_shell_hes
            apply wp_call_of_spec; apply hHes; dsimp only [vals, Arg.val, vkaxXformShellHesSpec]
            refine ⟨mat, sh, inP, outP, inC, outC, _, hdsEq, hHdrOk, hInCapsOk, hOutCapsOk,
              hmG', by intro mF hmF; exact
                ⟨vkax_frame_eq_shellHdr (fperm% hmF) (hR mR0 hR0).2.1,
                 vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.2.1,
                 vkax_frame_eq_shellArrs (fperm% hmF) (hR mR0 hR0).2.2.2.1,
                 vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.2.2.2⟩,
              fun hrc mH hHrcIff hHrcOk hHrcBad => ?_⟩
            apply vkax_wp_cmp64; dsimp only [CmpOp.evalBits, Arg.val]; rw [wp_jnz]
            refine ⟨fun hHNe => ?_, fun hHEq => ?_⟩
            · dsimp only [Arg.val] at hHNe; rw [decide_eq_true_iff] at hHNe
              have hmHb := hHrcBad hHNe
              have hR2 := vkax_shellGeomWritten_to_slots hGeomLen (by fperm hmHb)
              have hSlots : ((VkaxShellGeomSlots outP outC ⋆ VkaxShellTopoSlots outP outC ⋆
                  VkaxWord64Slots outHPtr 14) ⋆ Eq mR0) mH := by
                unfold VkaxShellTailSlots at hR2; unfold VkaxShellTopoSlots; fperm hR2
              exact hHold.val hrc mH
                (vkax_fail_rc_iff hHNe fun hO => hHNe (hHrcIff.mpr hO.2.2.2.2.2.2.2.2.2))
                (fun h => absurd h hHNe) (fun _ => vkax_eq_to_frame hR0 hSlots)
            · dsimp only [Arg.val] at hHEq
              rw [decide_eq_false_iff_not, Classical.not_not] at hHEq
              have hAllHe := hHrcIff.mp hHEq
              have hmH := hHrcOk hHEq
              -- Call brep_vkax_xform_shell_tail
              apply wp_call_of_spec; apply hTail; dsimp only [vals, Arg.val, vkaxXformShellTailSpec]
              refine ⟨sh, inP, outP, inC, outC, _, hHdrOk, hInCapsOk, hOutCapsOk, by fperm hmH,
                by intro mF hmF; exact
                  ⟨vkax_frame_eq_shellHdr (fperm% hmF) (hR mR0 hR0).2.1,
                   vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.2.1,
                   vkax_frame_eq_shellArrs (fperm% hmF) (hR mR0 hR0).2.2.2.1,
                   vkax_frame_eq_shellBufs (fperm% hmF) (hR mR0 hR0).2.2.2.2⟩,
                fun mT hmT => ?_⟩
              have hShOk : VkaxXformShellOk mat sh inC outC :=
                ⟨hMatOk, hHdrOk, hInCapsOk, hOutCapsOk, hGeomOk.1, hGeomOk.2.1, hGeomOk.2.2.1,
                 fun hd => hGeomOk.2.2.2.1 (hdsEq.symm ▸ hd),
                 fun ed hed => ⟨fun hd => (hGeomOk.2.2.2.2 ed hed).1 (hdsEq.symm ▸ hd),
                   fun hck => by simpa only [hdsEq] using (hGeomOk.2.2.2.2 ed hed).2 hck⟩,
                 hAllHe⟩
              have hFinal : ((VkaxShellGeomWritten outP (vkaxXformShell mat sh) outC ⋆
                  VkaxShellTopoWritten outP (vkaxXformShell mat sh) outC ⋆
                  VkaxShellHdrAt outHPtr sh.hdr) ⋆ Eq mR0) mT := by
                unfold VkaxShellTailWritten at hmT; unfold VkaxShellTopoWritten
                dsimp only [vkaxXformShell] at hmT ⊢
                simp only [List.length_map, List.length_range] at hmT ⊢
                fperm hmT
              exact hHold.val 1#64 mT ⟨fun _ => hShOk, fun _ => rfl⟩
                (fun _ => vkax_eq_to_frame hR0 hFinal) (fun h => absurd rfl h)

/-! ## 3. Axiom Guards (`100% #assert_std3`) -/

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_shell_hes_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_shell_tail_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_check_shell_in_bufs_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_check_shell_out_bufs_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.vkax_xform_shell_wp

end LeanQbe.T.Examples.BRep.Proofs
