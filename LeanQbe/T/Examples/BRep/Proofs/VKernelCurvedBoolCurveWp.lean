/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelCurvedBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCurvedBoolCoreMath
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
# FrameCalc V2.10 Layer 2 WP Proofs (`7`–`10`, 100% Tier-1)
  (`BRep/Proofs/VKernelCurvedBoolCurveWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for Layer 2:
7. `vkcb_eval_surf_val_q_wp`
8. `vkcb_eval_surf_sign_q_wp`
9. `vkcb_surf_tol_ok_q_wp`
10. `vkcb_certify_curve_on_pair_wp`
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

/-! ## 1. Shared Sign, Scaled-Coordinate, & 5-Surface Local Helpers -/

public theorem vkcb_bv64_sign_of_slt {v : Int} (hv : vkcbInI64 v) :
    (if (BitVec.ofInt 64 v).slt (0 : BitVec 64) then (0 : BitVec 64) - 1
     else if (0 : BitVec 64).slt (BitVec.ofInt 64 v) then (1 : BitVec 64) else 0) =
    BitVec.ofInt 64 (vkcbIntSign v) := by
  dsimp only [vkcbIntSign]
  have hlt : (BitVec.ofInt 64 v).slt (0 : BitVec 64) = true ↔ v < 0 := by
    rw [BitVec.slt_iff_toInt_lt, vkcb_bv64_ofInt_toInt hv]; rfl
  have hgt : (0 : BitVec 64).slt (BitVec.ofInt 64 v) = true ↔ 0 < v := by
    rw [BitVec.slt_iff_toInt_lt, vkcb_bv64_ofInt_toInt hv]; rfl
  rcases h1 : (BitVec.ofInt 64 v).slt (0 : BitVec 64)
  · rcases h2 : (0 : BitVec 64).slt (BitVec.ofInt 64 v)
    · have h1' : ¬ v < 0 := fun h => by have := hlt.mpr h; rw [h1] at this; cases this
      have h2' : ¬ 0 < v := fun h => by have := hgt.mpr h; rw [h2] at this; cases this
      simp only [Bool.false_eq_true, h1', h2', ↓reduceIte]; rfl
    · have h1' : ¬ v < 0 := fun h => by have := hlt.mpr h; rw [h1] at this; cases this
      have h2' : 0 < v := hgt.mp h2
      simp only [Bool.false_eq_true, h1', h2', ↓reduceIte]; rfl
  · have h1' : v < 0 := hlt.mp h1
    simp only [h1', ↓reduceIte]; rfl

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

public theorem vkcb_scaled_shift_ok {x : BitVec 64} {q : Nat} (hq : 1 ≤ q) (hqMax : q ≤ 4096)
    (h : ¬ BitVec.toNat (16384#64) * q % 2 ^ 64 * BitVec.toNat (2#64) % 2 ^ 64 <
      (x.toNat + BitVec.toNat (16384#64) * q) % 2 ^ 64) :
    vkcbInScaledQ q x.toInt := by
  have hB : 16384 * q < 2 ^ 60 := by omega
  have hIn : vkcbInI64 x.toInt := ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩
  have hBvEq : BitVec.ofInt 64 x.toInt = x := BitVec.ofInt_toInt
  have h16 : BitVec.toNat (16384#64) = 16384 := rfl
  have h2 : BitVec.toNat (2#64) = 2 := rfl
  rw [h16, h2, Nat.mod_eq_of_lt (by omega : 16384 * q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * q * 2 < 2 ^ 64), ← hBvEq] at h
  have h' : ¬ BitVec.toNat (BitVec.ofNat 64 (2 * (16384 * q))) <
      ((BitVec.ofInt 64 x.toInt).toNat + BitVec.toNat (BitVec.ofNat 64 (16384 * q))) % 2 ^ 64 := by
    rw [vkcb_bv64_ofNat_toNat (by omega), vkcb_bv64_ofNat_toNat (by omega)]; omega
  have hRes := vkcb_bv64_shift_ok hIn hB h'
  unfold vkcbInScaledQ vkcbCoordBound; omega

public theorem vkcb_scaled_shift_fail {x : BitVec 64} {q : Nat} (hq : 1 ≤ q) (hqMax : q ≤ 4096)
    (h : BitVec.toNat (16384#64) * q % 2 ^ 64 * BitVec.toNat (2#64) % 2 ^ 64 <
      (x.toNat + BitVec.toNat (16384#64) * q) % 2 ^ 64) :
    ¬ vkcbInScaledQ q x.toInt := by
  have hB : 16384 * q < 2 ^ 60 := by omega
  have hIn : vkcbInI64 x.toInt := ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩
  have hBvEq : BitVec.ofInt 64 x.toInt = x := BitVec.ofInt_toInt
  have h16 : BitVec.toNat (16384#64) = 16384 := rfl
  have h2 : BitVec.toNat (2#64) = 2 := rfl
  rw [h16, h2, Nat.mod_eq_of_lt (by omega : 16384 * q < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 16384 * q * 2 < 2 ^ 64), ← hBvEq] at h
  have h' : BitVec.toNat (BitVec.ofNat 64 (2 * (16384 * q))) <
      ((BitVec.ofInt 64 x.toInt).toNat + BitVec.toNat (BitVec.ofNat 64 (16384 * q))) % 2 ^ 64 := by
    rw [vkcb_bv64_ofNat_toNat (by omega), vkcb_bv64_ofNat_toNat (by omega)]; omega
  have hRes := vkcb_bv64_shift_fail hIn hB h'
  intro hSc; unfold vkcbInScaledQ vkcbCoordBound at hSc
  exact hRes ⟨by omega, by omega⟩

private theorem vkcb_evalOutSlot_split (p : BitVec 64) :
    VkcbEvalOutSlot p =
      (VkcbI128Slot p ⋆ VkcbWord64Slots (p + 16#64) 1 ⋆ VkcbWord64Slots (p + 24#64) 1) := by
  have h4 : (4 : Nat) = 2 + (1 + 1) := rfl
  have hEq : VkcbEvalOutSlot p = VkcbWord64Slots p 4 := rfl
  have hI : VkcbI128Slot p = VkcbWord64Slots p 2 := rfl
  rw [hEq, hI, h4]
  repeat rw [vkcb_word64Slots_append]
  have hp1 : p + BitVec.ofNat 64 (8 * 2) = p + 16#64 := by congr 1
  have hp2 : p + 16#64 + BitVec.ofNat 64 (8 * 1) = p + 24#64 := by rw [BitVec.add_assoc]; congr 1
  rw [hp1, hp2]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkcb_qScale_lt64 (kind q : Nat) (hq : q ≤ 4096) :
    vkcbQScale kind q < 2 ^ 64 := by
  have hq2 : q * q ≤ 4096 * 4096 := Nat.mul_le_mul hq hq
  have hq4 : (q * q) * (q * q) ≤ (4096 * 4096) * (4096 * 4096) := Nat.mul_le_mul hq2 hq2
  unfold vkcbQScale
  split
  · omega
  · split <;> omega

private theorem vkcb_wp_passthru1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64]}
    {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ())) Blocks.nil) body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkcb_wp_passthru2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64, i64]}
    {body : Tup Cont [[i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64, i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64]])
      (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, Arg.var p.2.1, ())) Blocks.nil)
      body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkcb_wp_passthru5 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {J P : Cont [i64, i64, i64, i64, i64]}
    {body : Tup Cont [[i64, i64, i64, i64, i64]] → Expr Val Cont rs}
    (hJ : ∀ xs ml, P xs ml → J xs ml)
    (hB : ∀ J2 : Cont [i64, i64, i64, i64, i64], (∀ xs ml, P xs ml → J2 xs ml) →
      wp Γ Q X (body (J2, ())) m) :
    wp Γ Q X (.group (sig := [[i64, i64, i64, i64, i64]])
      (fun _ => Blocks.cons (fun p =>
        Expr.jump J (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
          Arg.var p.2.2.2.2.1, ())) Blocks.nil)
      body) m :=
  wp_join_group P (fun _ xs ml hP => hJ xs ml hP) hB

private theorem vkcb_sign_if_group_wp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs} {vBv : BitVec 64} {vInt sgnRaw : Int}
    (hvEq : vBv = BitVec.ofInt 64 vInt) (hvR : vkcbInI64 vInt)
    (hSgn : sgnRaw = vkcbIntSign vInt)
    (hk : ∀ sg : BitVec 64, sg = BitVec.ofInt 64 sgnRaw → wp Γ Q X (k (sg, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun _Js' => Blocks.cons k Blocks.nil)
        (fun Js' =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool (by decide),
                      args := (Arg.var vBv, Arg.imm 0, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                         args := (Arg.imm 0, Arg.imm 1, ()) } fun p =>
              Expr.jump Js'.fst (Arg.var p.fst, ()))
            (Expr.group (sig := [[i64]])
              (fun _Js2 => Blocks.cons (fun p => Expr.jump Js'.fst (Arg.var p.fst, ())) Blocks.nil)
              (fun Js2 =>
                Expr.let_ { sig := [i64, i64],
                            code := OpCode.cmp CmpOp.sgt i64 Ty.bool (by decide),
                            args := (Arg.var vBv, Arg.imm 0, ()) } fun p =>
                Expr.jnz (Arg.var p.fst)
                  (Expr.jump Js2.fst (Arg.imm 1, ()))
                  (Expr.jump Js2.fst (Arg.imm 0, ())))))) m := by
  subst hvEq
  have hS := vkcb_bv64_sign_of_slt hvR
  apply wp_join_group (ts := [i64])
    (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
  · rintro _Jp ⟨sg, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk _ rfl
  · intro _Jp _hJp
    sym =>
      fsteps_nogrp
      · ftactic =>
          rw [hc] at hS; simp only [↓reduceIte] at hS
          exact ⟨rfl, by rw [hSgn, ← hS]⟩
      · ftactic =>
          have h1f := hc
          apply wp_join_group (ts := [i64])
            (P := fun (sg, ()) ml => m = ml ∧ sg = BitVec.ofInt 64 sgnRaw)
          · rintro _Jp2 ⟨sg, ⟨⟩⟩ m ⟨rfl, rfl⟩; exact _hJp (BitVec.ofInt 64 sgnRaw, ()) m ⟨rfl, rfl⟩
          · intro _Jp2 _hJp2
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [h1f, hc] at hS; simp only [Bool.false_eq_true, ↓reduceIte] at hS
                  exact ⟨rfl, by rw [hSgn, ← hS]⟩
              · ftactic =>
                  rw [h1f, hc] at hS; simp only [Bool.false_eq_true, ↓reduceIte] at hS
                  exact ⟨rfl, by rw [hSgn, ← hS]⟩

private theorem vkcb_surf_i64_bounds {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hV : VkcbSurfEvalQValid s px py pz q) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx
    let dy := py - qi * s.cy
    let dz := pz - qi * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    let qsr1 := qi * (s.frameScale : Int) * s.r1
    let qsr2 := qi * (s.frameScale : Int) * s.r2
    vkcbInI64 lz ∧
    vkcbInI64 (lx * lx + ly * ly) ∧
    vkcbInI64 (lz * lz) ∧
    vkcbInI64 (lx * lx + ly * ly + lz * lz) ∧
    vkcbInI64 (lx * lx + ly * ly + lz * lz + qsr1 * qsr1 - qsr2 * qsr2) ∧
    vkcbInI64 qsr1 ∧
    vkcbInI64 (4 * (qsr1 * qsr1)) ∧
    vkcbInI64 (s.r1 * s.r1) ∧
    vkcbInI64 (s.r2 * s.r2) ∧
    vkcbInI64 ((lx * lx + ly * ly) - qsr1 * qsr1) ∧
    vkcbInI64 ((lx * lx + ly * ly + lz * lz) - qsr1 * qsr1) := by
  have hB := vkcb_surf_local_q_bounds hV
  dsimp only [vkcbSurfLocalQ] at hB
  rcases hB with ⟨_, _, _, _, _, hLz, _, hQsr1, hQsr2, hRho2, hLz2, hD2, hQv, _, _⟩
  have hR1B := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR2B := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_2 := vkcb_surf_prod_bound hR1B hR1B
  have hR2_2 := vkcb_surf_prod_bound hR2B hR2B
  have hQsr1_2 := vkcb_surf_prod_bound hQsr1 hQsr1
  unfold vkabCoordBound at hR1_2 hR2_2
  unfold vkcbInI64
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩

private theorem vkcb_evalRawQ_plane {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hk : s.kind = vkabSurfPlane) :
    vkcbSurfEvalRawQ s px py pz q =
      (px - (q : Int) * s.cx) * s.wx + (py - (q : Int) * s.cy) * s.wy +
      (pz - (q : Int) * s.cz) * s.wz := by
  unfold vkcbSurfEvalRawQ vkcbSurfLocalQ; simp [hk]

private theorem vkcb_evalRawQ_cyl {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hk : s.kind = vkabSurfCylinder) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx; let dy := py - qi * s.cy; let dz := pz - qi * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let qsr1 := qi * (s.frameScale : Int) * s.r1
    vkcbSurfEvalRawQ s px py pz q = (lx * lx + ly * ly) - qsr1 * qsr1 := by
  unfold vkcbSurfEvalRawQ vkcbSurfLocalQ; simp [hk, vkabSurfPlane, vkabSurfCylinder]

private theorem vkcb_evalRawQ_cone {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hk : s.kind = vkabSurfCone) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx; let dy := py - qi * s.cy; let dz := pz - qi * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    vkcbSurfEvalRawQ s px py pz q =
      (s.r2 * s.r2) * (lx * lx + ly * ly) - (s.r1 * s.r1) * (lz * lz) := by
  unfold vkcbSurfEvalRawQ vkcbSurfLocalQ; simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone]

private theorem vkcb_evalRawQ_sph {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hk : s.kind = vkabSurfSphere) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx; let dy := py - qi * s.cy; let dz := pz - qi * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    let qsr1 := qi * (s.frameScale : Int) * s.r1
    vkcbSurfEvalRawQ s px py pz q = (lx * lx + ly * ly + lz * lz) - qsr1 * qsr1 := by
  unfold vkcbSurfEvalRawQ vkcbSurfLocalQ
  simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere]

private theorem vkcb_evalRawQ_tor {s : VkabSurfModel} {px py pz : Int} {q : Nat}
    (hk : s.kind = vkabSurfTorus) :
    let qi : Int := (q : Int)
    let dx := px - qi * s.cx; let dy := py - qi * s.cy; let dz := pz - qi * s.cz
    let lx := dx * s.ux + dy * s.uy + dz * s.uz
    let ly := dx * s.vx + dy * s.vy + dz * s.vz
    let lz := dx * s.wx + dy * s.wy + dz * s.wz
    let qsr1 := qi * (s.frameScale : Int) * s.r1
    let qsr2 := qi * (s.frameScale : Int) * s.r2
    let qv := lx * lx + ly * ly + lz * lz + qsr1 * qsr1 - qsr2 * qsr2
    vkcbSurfEvalRawQ s px py pz q = qv * qv - (4 * (qsr1 * qsr1)) * (lx * lx + ly * ly) := by
  unfold vkcbSurfEvalRawQ vkcbSurfLocalQ
  simp [hk, vkabSurfPlane, vkabSurfCylinder, vkabSurfCone, vkabSurfSphere, vkabSurfTorus]

/-! ## 2. Exact 5-Surface Rational Evaluator WP Proofs (`7`–`8`) -/

private theorem vkcb_curve_jnz_eq_zext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {x : BitVec 64} {imm : BitVec 32} {t e : Expr Val Cont rs}
    (hT : x = BitVec.setWidth 64 imm → wp Γ Q X t m)
    (hF : x ≠ BitVec.setWidth 64 imm → wp Γ Q X e m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.zext 32 64) (.imm imm, ())) fun z =>
       .let_ (Op.mk (OpCode.cmp .eq i64 .bool rfl) (.var x, .var z.1, ())) fun p =>
       .jnz (.var p.1) t e) m := by
  dsimp only [wp, Op.wp, OpCode.wp, vals, liftCmp, CmpOp.evalBits, Arg.val]
  exact ⟨fun h => hT (of_decide_eq_true h), fun h => hF (of_decide_eq_false h)⟩

private theorem vkcb_kind_torus_of_ne {k : Nat} (hkLe : k ≤ vkabSurfTorus)
    (hkZ : (BitVec.setWidth 64 (BitVec.ofNat 32 k)).toNat = k)
    (h0 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 0#64)
    (h1 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 1#64)
    (h2 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 2#64)
    (h3 : BitVec.setWidth 64 (BitVec.ofNat 32 k) ≠ 3#64) : k = vkabSurfTorus := by
  have hn0 : k ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  have hn1 : k ≠ 1 := fun e => h1 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  have hn2 : k ≠ 2 := fun e => h2 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  have hn3 : k ≠ 3 := fun e => h3 (BitVec.eq_of_toNat_eq (by rw [hkZ, e]; rfl))
  unfold vkabSurfTorus at hkLe ⊢; omega

/-- 7. `brep_vkcb_eval_surf_val_q`: exact signed 128-bit rational implicit value & sign. -/
public theorem vkcb_eval_surf_val_q_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec)
    (hSub : Γ.Has "brep_vkcb_store_sub_mul128" vkcbStoreSubMul128Spec)
    (hCmp : Γ.Has "brep_vkcb_cmp_mul128" vkcbCmpMul128Spec) :
    ∀ xs m Q X, vkcbEvalSurfValQSpec xs m Q X →
      Func.wp Γ brep_vkcb_eval_surf_val_q.body xs m Q X := by
  dsimp [brep_vkcb_eval_surf_val_q, vkcbEvalSurfValQSpec]
  rintro ⟨sPtr, px, py, pz, qBv, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSNe, hONe, s, R, mR, hRmR, hSRo, hMem0, hQ⟩)
  · delta Func.wp brep_vkcb_eval_surf_val_q_body
    rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  · have hHold : VkcbHold (∀ rc m',
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrDegenerate) →
        (rc = 1#64 ↔ VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat) →
        (if rc = 1#64 then
            (VkcbEvalOutAt outPtr (vkcbSurfEvalOutQ s px.toInt py.toInt pz.toInt qBv.toNat) ⋆ R) m'
          else m' = m) → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : VkcbHold (¬ VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat →
        Q (3#64, ()) m) :=
      ⟨fun hN => hHold.val 3#64 m (Or.inr rfl)
        (vkcb_fail_iff (k := 3) (by decide) (by decide) hN) (by simp)⟩
    have hSM := vkcb_surfRoAt_of_eq hMem0 hSRo
    delta Func.wp brep_vkcb_eval_surf_val_q_body
    sym =>
      fsteps_nogrp
      · ftactic => exact hF3.val fun hV => by have := hV.2.1; subst hc; simp at this
      · ftactic =>
          exact hF3.val fun hV => by
            have := hV.2.2.1; unfold vkcbMaxQ at this
            have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl; rw [h4096] at hc; omega
      · ftactic =>
          rename_i hqNe0
          have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl
          have hq1 : 1 ≤ qBv.toNat := by
            have : qBv.toNat ≠ 0 := fun h0 => hqNe0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
            omega
          have hqMax : qBv.toNat ≤ 4096 := by rw [h4096] at hc; omega
          apply wp_call_of_spec; apply hChk
          dsimp only [vals, Arg.val, vkcbCheckSurfSpec]
          refine Or.inr ⟨hSNe, s, hSM, fun rc1 hrc1 hIff1 => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hF3.val fun hV => hc (hIff1.mpr hV.1)
            · ftactic =>
                have hSV : VkabSurfValid s := hIff1.mp hc
                rcases hSM with ⟨⟨_, hk32, hsc64, _⟩, _, lk, lsc, lcx, lcy, lcz,
                  lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
                have hscN := vkcb_bv64_ofNat_toNat hsc64
                have hscHi : s.frameScale ≤ 1024 := hSV.2.2.2.1
                have hqBvEq : qBv = BitVec.ofNat 64 qBv.toNat :=
                  (BitVec.eq_of_toNat_eq (by simp)).symm
                have h8192 : (8192 : BitVec 64).toNat = 8192 := rfl
                sym =>
                  fsteps_nogrp; ftactic => apply vkcb_wp_load64 lsc
                  fsteps_nogrp
                  · ftactic =>
                      exact hF3.val fun hV => by
                        have := hV.2.2.2.1; unfold vkcbMaxQS at this
                        have hqs64 : qBv.toNat * s.frameScale < 2 ^ 64 := by
                          have := Nat.mul_le_mul hqMax hscHi; omega
                        rw [h8192, Nat.mod_eq_of_lt hsc64, Nat.mod_eq_of_lt hqs64] at hc; omega
                  · ftactic => exact hF3.val fun hV =>
                      vkcb_scaled_shift_fail hq1 hqMax hc hV.2.2.2.2.1
                  · ftactic => exact hF3.val fun hV =>
                      vkcb_scaled_shift_fail hq1 hqMax hc hV.2.2.2.2.2.1
                  · ftactic => exact hF3.val fun hV =>
                      vkcb_scaled_shift_fail hq1 hqMax hc hV.2.2.2.2.2.2
                  · ftactic =>
                      rename_i hqsO hpxO hpyO
                      have hqsLe : qBv.toNat * s.frameScale ≤ vkcbMaxQS := by
                        unfold vkcbMaxQS
                        have hqs64 : qBv.toNat * s.frameScale < 2 ^ 64 := by
                          have := Nat.mul_le_mul hqMax hscHi; omega
                        rw [h8192, Nat.mod_eq_of_lt hsc64, Nat.mod_eq_of_lt hqs64] at hqsO; omega
                      have hpxB := vkcb_scaled_shift_ok hq1 hqMax hpxO
                      have hpyB := vkcb_scaled_shift_ok hq1 hqMax hpyO
                      have hpzB := vkcb_scaled_shift_ok hq1 hqMax hc
                      have hValid : VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat :=
                        ⟨hSV, hq1, hqMax, hqsLe, hpxB, hpyB, hpzB⟩
                      have hBnds := vkcb_surf_local_q_bounds hValid
                      have hkZ := vkcb_bv32_zext64_toNat s.kind hk32
                      let ev := vkcbSurfEvalOutQ s px.toInt py.toInt pz.toInt qBv.toNat
                      have hpxEq : px = BitVec.ofInt 64 px.toInt := BitVec.ofInt_toInt.symm
                      have hpyEq : py = BitVec.ofInt 64 py.toInt := BitVec.ofInt_toInt.symm
                      have hpzEq : pz = BitVec.ofInt 64 pz.toInt := BitVec.ofInt_toInt.symm
                      have hqIntEq : qBv = BitVec.ofInt 64 (qBv.toNat : Int) := by
                        rw [BitVec.ofInt_natCast]; exact hqBvEq
                      have hscIntEq : BitVec.ofNat 64 s.frameScale =
                          BitVec.ofInt 64 (s.frameScale : Int) := rfl
                      have hq2Bv : qBv * qBv = BitVec.ofNat 64 (qBv.toNat * qBv.toNat) := by
                        rw [hqBvEq]; apply BitVec.eq_of_toNat_eq
                        have hq2Le : qBv.toNat * qBv.toNat ≤ 4096 * 4096 :=
                          Nat.mul_le_mul hqMax hqMax
                        rw [BitVec.toNat_mul, vkcb_bv64_ofNat_toNat (by omega),
                          vkcb_bv64_ofNat_toNat (by omega),
                          Nat.mod_eq_of_lt (by omega)]
                      have hq4Bv : (qBv * qBv) * (qBv * qBv) =
                          BitVec.ofNat 64 ((qBv.toNat * qBv.toNat) * (qBv.toNat * qBv.toNat)) := by
                        rw [hq2Bv]; apply BitVec.eq_of_toNat_eq
                        have hq2Le : qBv.toNat * qBv.toNat ≤ 4096 * 4096 :=
                          Nat.mul_le_mul hqMax hqMax
                        have hq4Le : (qBv.toNat * qBv.toNat) * (qBv.toNat * qBv.toNat) ≤
                            (4096 * 4096) * (4096 * 4096) := Nat.mul_le_mul hq2Le hq2Le
                        rw [BitVec.toNat_mul, vkcb_bv64_ofNat_toNat (by omega),
                          vkcb_bv64_ofNat_toNat (by omega),
                          Nat.mod_eq_of_lt (by omega)]
                      sym =>
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcx
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lux
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 luy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 luz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvx
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwx
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load32 lk
                        fsteps_nogrp
                        ftactic =>
                          rw [vkcb_evalOutSlot_split] at hMem0
                          apply wp_join_group (ts := [i64, i64])
                            (P := fun (sgBv, qsBv, ()) ml =>
                              sgBv = BitVec.ofInt 64 ev.sign ∧
                              qsBv = BitVec.ofNat 64 ev.qScale ∧
                              (VkcbI128At outPtr ev.val ⋆
                               VkcbWord64Slots (outPtr + 16#64) 1 ⋆
                               VkcbWord64Slots (outPtr + 24#64) 1 ⋆ Eq mR) ml)
                          · rintro _J ⟨sgBv, qsBv, ⟨⟩⟩ ml ⟨rfl, rfl, hMl⟩
                            have hSgIn : vkcbInI64 ev.sign := by
                              dsimp [ev, vkcbSurfEvalOutQ, vkcbIntSign, vkcbInI64]
                              split <;> (try split) <;> omega
                            have hQsLt : ev.qScale < 2 ^ 64 :=
                              vkcb_qScale_lt64 s.kind qBv.toNat hqMax
                            obtain ⟨hOk16, hSt16⟩ := vkcb_word64Slots_one_store
                              (BitVec.ofInt 64 ev.sign) (fperm% hMl :
                                (VkcbWord64Slots (outPtr + 16#64) 1 ⋆ _) ml)
                            obtain ⟨hOk24, hSt24⟩ := vkcb_word64Slots_one_store
                              (BitVec.ofNat 64 ev.qScale) (fperm% hSt16 :
                                (VkcbWord64Slots (outPtr + 24#64) 1 ⋆ _) _)
                            sym =>
                              fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOk16
                              fsteps_nogrp; ftactic => apply vkcb_wp_store64 hOk24
                              fsteps_nogrp
                              ftactic =>
                                apply hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => hValid, fun _ => rfl⟩
                                simp only [↓reduceIte]
                                have hFin := vkcb_sep_eq_weaken (fperm% hSt24 :
                                  ((VkcbI128At outPtr ev.val ⋆
                                    cell64 (outPtr + 16#64) (BitVec.ofInt 64 ev.sign) ⋆
                                    cell64 (outPtr + 24#64) (BitVec.ofNat 64 ev.qScale)) ⋆
                                    Eq mR) _) hRmR
                                obtain ⟨ma, mb, hua, hdja, hRec, hRb⟩ := sep_iff.mp hFin
                                exact sep_iff.mpr ⟨ma, mb, hua, hdja, ⟨hSgIn, hQsLt, hRec⟩, hRb⟩
                          · intro _J _hJ
                            rcases vkcb_surf_i64_bounds hValid with
                              ⟨hLzIn, hRho2In, hLz2In, hD2In, hQvIn, hQsr1In, h4Qsr1_2In,
                               hR1_2In, hR2_2In, _, _⟩
                            have hRawLo := hBnds.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            have hRawHi := hBnds.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                            have h1toI : (1 : BitVec 64).toInt = 1 := rfl
                            have h0toI : (0 : BitVec 64).toInt = 0 := rfl
                            have h4I : (4 : BitVec 64) = BitVec.ofInt 64 4 := rfl
                            have h1m : ∀ x : Int, 1 * x - 0 * 0 = x := fun x => by omega
                            apply vkcb_curve_jnz_eq_zext
                            · intro hc
                              -- PLANE (s.kind = 0)
                              have hk0 : s.kind = vkabSurfPlane := by
                                have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                              have hRawEq := vkcb_evalRawQ_plane (px := px.toInt) (py := py.toInt)
                                (pz := pz.toInt) (q := qBv.toNat) hk0
                              rw [hRawEq] at hRawLo hRawHi
                              rw [hpxEq, hpyEq, hpzEq, hqIntEq]
                              simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                vkcb_bv64_ofInt_add]
                              apply wp_call_of_spec; apply hSub
                              dsimp only [vals, Arg.val, vkcbStoreSubMul128Spec]
                              rw [h1toI, vkcb_bv64_ofInt_toInt hLzIn, h0toI, h1m]
                              refine ⟨_, hRawLo, hRawHi, (fperm% hMem0 : (VkcbI128Slot outPtr ⋆
                                _) m),
                                fun m1 hm1 => ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply vkcb_sign_if_group_wp (sgnRaw := ev.sign) rfl hLzIn
                                    (by dsimp [ev, vkcbSurfEvalOutQ]; rw [hRawEq])
                                  intro sg hsg
                                  exact _hJ (sg, BitVec.ofInt 64 (qBv.toNat : Int), ()) m1
                                    ⟨hsg,
                                     by dsimp [ev, vkcbSurfEvalOutQ, vkcbQScale]
                                        simp only [hk0, ↓reduceIte],
                                     by dsimp [ev, vkcbSurfEvalOutQ]; rw [hRawEq]; fperm hm1⟩
                            · intro hne0
                              apply vkcb_wp_passthru2 _hJ; intro _J1 _hJ1
                              apply vkcb_curve_jnz_eq_zext
                              · intro hc
                                -- CYLINDER (s.kind = 1)
                                have hk1 : s.kind = vkabSurfCylinder := by
                                  have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                have hRawEq := vkcb_evalRawQ_cyl (px := px.toInt) (py := py.toInt)
                                  (pz := pz.toInt) (q := qBv.toNat) hk1
                                rw [hRawEq] at hRawLo hRawHi
                                sym =>
                                  fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                  fsteps_nogrp
                                  ftactic =>
                                    rw [hpxEq, hpyEq, hpzEq, hqIntEq, hscIntEq]
                                    simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                      vkcb_bv64_ofInt_add]
                                    apply wp_call_of_spec; apply hSub
                                    dsimp only [vals, Arg.val, vkcbStoreSubMul128Spec]
                                    rw [h1toI, vkcb_bv64_ofInt_toInt hRho2In,
                                        vkcb_bv64_ofInt_toInt hQsr1In, Int.one_mul]
                                    refine ⟨_, hRawLo, hRawHi,
                                      (fperm% hMem0 : (VkcbI128Slot outPtr ⋆ _) m),
                                      fun m1 hm1 => ?_⟩
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hCmp
                                        dsimp only [vals, Arg.val, vkcbCmpMul128Spec]
                                        rw [h1toI, vkcb_bv64_ofInt_toInt hRho2In,
                                            vkcb_bv64_ofInt_toInt hQsr1In]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            refine ⟨?_, ?_, ?_⟩
                                            · dsimp [ev, vkcbSurfEvalOutQ, vkcbCmpMul128]
                                              rw [Int.one_mul, hRawEq]
                                            · dsimp [ev, vkcbSurfEvalOutQ, vkcbQScale]
                                              simp only [hk1, vkabSurfPlane, vkabSurfTorus,
                                                Nat.reduceEqDiff, ↓reduceIte]
                                              rw [← hqBvEq, hq2Bv]
                                            · dsimp [ev, vkcbSurfEvalOutQ]; rw [hRawEq]; fperm hm1
                              · intro hne1
                                apply vkcb_wp_passthru2 _hJ1; intro _J2 _hJ2
                                apply vkcb_curve_jnz_eq_zext
                                · intro hc
                                  -- CONE (s.kind = 2)
                                  have hk2 : s.kind = vkabSurfCone := by
                                    have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                  have hRawEq := vkcb_evalRawQ_cone (px := px.toInt)
                                    (py := py.toInt) (pz := pz.toInt) (q := qBv.toNat) hk2
                                  rw [hRawEq] at hRawLo hRawHi
                                  sym =>
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr2
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr2
                                    fsteps_nogrp
                                    ftactic =>
                                      rw [hpxEq, hpyEq, hpzEq, hqIntEq]
                                      simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                        vkcb_bv64_ofInt_add]
                                      apply wp_call_of_spec; apply hSub
                                      dsimp only [vals, Arg.val, vkcbStoreSubMul128Spec]
                                      rw [vkcb_bv64_ofInt_toInt hR2_2In,
                                        vkcb_bv64_ofInt_toInt hRho2In,
                                          vkcb_bv64_ofInt_toInt hR1_2In,
                                            vkcb_bv64_ofInt_toInt hLz2In]
                                      refine ⟨_, hRawLo, hRawHi,
                                        (fperm% hMem0 : (VkcbI128Slot outPtr ⋆ _) m),
                                        fun m1 hm1 => ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hCmp
                                          dsimp only [vals, Arg.val, vkcbCmpMul128Spec]
                                          rw [vkcb_bv64_ofInt_toInt hR2_2In,
                                            vkcb_bv64_ofInt_toInt hRho2In,
                                              vkcb_bv64_ofInt_toInt hR1_2In,
                                                vkcb_bv64_ofInt_toInt hLz2In]
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              refine ⟨?_, ?_, ?_⟩
                                              · dsimp [ev, vkcbSurfEvalOutQ, vkcbCmpMul128]
                                                rw [hRawEq]
                                              · dsimp [ev, vkcbSurfEvalOutQ, vkcbQScale]
                                                simp only [hk2, vkabSurfPlane, vkabSurfTorus,
                                                  Nat.reduceEqDiff, ↓reduceIte]
                                                rw [← hqBvEq, hq2Bv]
                                              · dsimp [ev, vkcbSurfEvalOutQ]
                                                rw [hRawEq]; fperm hm1
                                · intro hne2
                                  apply vkcb_wp_passthru2 _hJ2; intro _J3 _hJ3
                                  apply vkcb_curve_jnz_eq_zext
                                  · intro hc
                                    -- SPHERE (s.kind = 3)
                                    have hk3 : s.kind = vkabSurfSphere := by
                                      have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                    have hRawEq := vkcb_evalRawQ_sph (px := px.toInt)
                                      (py := py.toInt) (pz := pz.toInt) (q := qBv.toNat) hk3
                                    rw [hRawEq] at hRawLo hRawHi
                                    sym =>
                                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [hpxEq, hpyEq, hpzEq, hqIntEq, hscIntEq]
                                        simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                          vkcb_bv64_ofInt_add]
                                        apply wp_call_of_spec; apply hSub
                                        dsimp only [vals, Arg.val, vkcbStoreSubMul128Spec]
                                        rw [h1toI, vkcb_bv64_ofInt_toInt hD2In,
                                            vkcb_bv64_ofInt_toInt hQsr1In, Int.one_mul]
                                        refine ⟨_, hRawLo, hRawHi,
                                          (fperm% hMem0 : (VkcbI128Slot outPtr ⋆ _) m),
                                          fun m1 hm1 => ?_⟩
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_call_of_spec; apply hCmp
                                            dsimp only [vals, Arg.val, vkcbCmpMul128Spec]
                                            rw [h1toI, vkcb_bv64_ofInt_toInt hD2In,
                                                vkcb_bv64_ofInt_toInt hQsr1In]
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine ⟨?_, ?_, ?_⟩
                                                · dsimp [ev, vkcbSurfEvalOutQ, vkcbCmpMul128]
                                                  rw [Int.one_mul, hRawEq]
                                                · dsimp [ev, vkcbSurfEvalOutQ, vkcbQScale]
                                                  simp only [hk3, vkabSurfPlane, vkabSurfTorus,
                                                    Nat.reduceEqDiff, ↓reduceIte]
                                                  rw [← hqBvEq, hq2Bv]
                                                · dsimp [ev, vkcbSurfEvalOutQ]
                                                  rw [hRawEq]; fperm hm1
                                  · intro hc
                                    -- TORUS (s.kind = 4)
                                    have hk4 := vkcb_kind_torus_of_ne hSV.2.1 hkZ hne0 hne1 hne2 hc
                                    have hRawEq := vkcb_evalRawQ_tor (px := px.toInt)
                                      (py := py.toInt) (pz := pz.toInt) (q := qBv.toNat) hk4
                                    rw [hRawEq] at hRawLo hRawHi
                                    have hdxBv : px - qBv * BitVec.ofInt 64 s.cx =
                                        BitVec.ofInt 64 (px.toInt - (qBv.toNat : Int) * s.cx) := by
                                      rw [← vkcb_bv64_ofInt_sub, ← vkcb_bv64_ofInt_mul, ← hpxEq,
                                        ← hqIntEq]
                                    have hdyBv : py - qBv * BitVec.ofInt 64 s.cy =
                                        BitVec.ofInt 64 (py.toInt - (qBv.toNat : Int) * s.cy) := by
                                      rw [← vkcb_bv64_ofInt_sub, ← vkcb_bv64_ofInt_mul, ← hpyEq,
                                        ← hqIntEq]
                                    have hdzBv : pz - qBv * BitVec.ofInt 64 s.cz =
                                        BitVec.ofInt 64 (pz.toInt - (qBv.toNat : Int) * s.cz) := by
                                      rw [← vkcb_bv64_ofInt_sub, ← vkcb_bv64_ofInt_mul, ← hpzEq,
                                        ← hqIntEq]
                                    have hlxBv : ∀ dx dy dz : Int,
                                        BitVec.ofInt 64 dx * BitVec.ofInt 64 s.ux +
                                        BitVec.ofInt 64 dy * BitVec.ofInt 64 s.uy +
                                        BitVec.ofInt 64 dz * BitVec.ofInt 64 s.uz =
                                        BitVec.ofInt 64 (dx * s.ux + dy * s.uy + dz * s.uz) :=
                                      fun _ _ _ => by
                                        simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                    have hlyBv : ∀ dx dy dz : Int,
                                        BitVec.ofInt 64 dx * BitVec.ofInt 64 s.vx +
                                        BitVec.ofInt 64 dy * BitVec.ofInt 64 s.vy +
                                        BitVec.ofInt 64 dz * BitVec.ofInt 64 s.vz =
                                        BitVec.ofInt 64 (dx * s.vx + dy * s.vy + dz * s.vz) :=
                                      fun _ _ _ => by
                                        simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                    have hlzBv : ∀ dx dy dz : Int,
                                        BitVec.ofInt 64 dx * BitVec.ofInt 64 s.wx +
                                        BitVec.ofInt 64 dy * BitVec.ofInt 64 s.wy +
                                        BitVec.ofInt 64 dz * BitVec.ofInt 64 s.wz =
                                        BitVec.ofInt 64 (dx * s.wx + dy * s.wy + dz * s.wz) :=
                                      fun _ _ _ => by
                                        simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                    rw [hdxBv, hdyBv, hdzBv, hlxBv, hlyBv, hlzBv]
                                    dsimp only at hRawEq hRawLo hRawHi
                                    generalize hlxE : (px.toInt - (qBv.toNat : Int) * s.cx) * s.ux +
                                      (py.toInt - (qBv.toNat : Int) * s.cy) * s.uy +
                                      (pz.toInt - (qBv.toNat : Int) * s.cz) * s.uz = lx
                                      at hRho2In hQvIn hRawEq hRawLo hRawHi ⊢
                                    generalize hlyE : (px.toInt - (qBv.toNat : Int) * s.cx) * s.vx +
                                      (py.toInt - (qBv.toNat : Int) * s.cy) * s.vy +
                                      (pz.toInt - (qBv.toNat : Int) * s.cz) * s.vz = ly
                                      at hRho2In hQvIn hRawEq hRawLo hRawHi ⊢
                                    generalize hlzE : (px.toInt - (qBv.toNat : Int) * s.cx) * s.wx +
                                      (py.toInt - (qBv.toNat : Int) * s.cy) * s.wy +
                                      (pz.toInt - (qBv.toNat : Int) * s.cz) * s.wz = lz
                                      at hQvIn hRawEq hRawLo hRawHi ⊢
                                    dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                    refine ⟨_, lr1, _, lr2, ?_⟩
                                    have hqscBv : qBv * BitVec.ofNat 64 s.frameScale =
                                        BitVec.ofInt 64 ((qBv.toNat : Int) * (s.frameScale : Int))
                                        := by
                                      rw [← vkcb_bv64_ofInt_mul, ← hqIntEq, ← hscIntEq]
                                    rw [hqscBv, h4I]
                                    simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                      vkcb_bv64_ofInt_add]
                                    refine ⟨fun _ m1 => (VkcbI128At outPtr
                                        (vkabI128OfInt (vkcbSurfEvalRawQ s px.toInt py.toInt
                                          pz.toInt qBv.toNat)) ⋆
                                        (VkcbWord64Slots (outPtr + 16#64) 1 ⋆
                                         VkcbWord64Slots (outPtr + 24#64) 1 ⋆ Eq mR)) m1,
                                      fun _ _ _ _ => False,
                                      hSub _ _ _ _ ⟨_, by
                                          rw [vkcb_bv64_ofInt_toInt hQvIn,
                                            vkcb_bv64_ofInt_toInt h4Qsr1_2In,
                                            vkcb_bv64_ofInt_toInt hRho2In]; exact hRawLo,
                                        by
                                          rw [vkcb_bv64_ofInt_toInt hQvIn,
                                            vkcb_bv64_ofInt_toInt h4Qsr1_2In,
                                            vkcb_bv64_ofInt_toInt hRho2In]; exact hRawHi,
                                        (fperm% hMem0 : (VkcbI128Slot outPtr ⋆ _) m),
                                        fun m1 hm1 => by
                                          rw [vkcb_bv64_ofInt_toInt hQvIn,
                                            vkcb_bv64_ofInt_toInt h4Qsr1_2In,
                                            vkcb_bv64_ofInt_toInt hRho2In, ← hRawEq] at hm1
                                          fperm hm1⟩,
                                      ?_, fun _ _ _ _ h => h.elim⟩
                                    intro _ m1 hm1
                                    refine ⟨fun r m2 => m1 = m2 ∧
                                        r.1 = BitVec.ofInt 64 ev.sign,
                                      fun _ _ _ _ => False,
                                      hCmp _ _ _ _ ⟨rfl, by
                                        rw [vkcb_bv64_ofInt_toInt hQvIn,
                                          vkcb_bv64_ofInt_toInt h4Qsr1_2In,
                                          vkcb_bv64_ofInt_toInt hRho2In]
                                        dsimp [ev, vkcbSurfEvalOutQ, vkcbCmpMul128]; rw [hRawEq]⟩,
                                      ?_, fun _ _ _ _ h => h.elim⟩
                                    rintro ⟨sgBv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                                    apply _hJ3 (BitVec.ofInt 64 ev.sign,
                                      (qBv * qBv) * (qBv * qBv), ()) m1
                                    refine ⟨rfl, ?_, ?_⟩
                                    · dsimp [ev, vkcbSurfEvalOutQ, vkcbQScale]
                                      simp only [hk4, vkabSurfPlane, vkabSurfTorus,
                                        Nat.reduceEqDiff, ↓reduceIte]
                                      rw [hq4Bv]
                                    · dsimp [ev, vkcbSurfEvalOutQ]; fperm hm1

/-- 8. `brep_vkcb_eval_surf_sign_q`: exact sign `{-1, 0, +1}` with optional inward flip. -/
public theorem vkcb_eval_surf_sign_q_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec)
    (hCmp : Γ.Has "brep_vkcb_cmp_mul128" vkcbCmpMul128Spec) :
    ∀ xs m Q X, vkcbEvalSurfSignQSpec xs m Q X →
      Func.wp Γ brep_vkcb_eval_surf_sign_q.body xs m Q X := by
  dsimp [brep_vkcb_eval_surf_sign_q, vkcbEvalSurfSignQSpec]
  rintro ⟨sPtr, px, py, pz, qBv, inwBv, ⟨⟩⟩ m Q X (⟨rfl, hQ0⟩ | ⟨hSNe, s, hSM, hQ⟩)
  · unfold Func.wp brep_vkcb_eval_surf_sign_q_body; sym => fsteps_nogrp
  · have hHold : VkcbHold (∀ rc : BitVec 64,
        (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1 →
          rc = BitVec.ofInt 64
            (vkcbSurfEvalSignQ s px.toInt py.toInt pz.toInt qBv.toNat inwBv.toNat)) →
        (¬ (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧ inwBv.toNat ≤ 1) →
          rc = BitVec.ofInt 64 vkcbEvalErr) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hErr : VkcbHold (¬ (VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat ∧
        inwBv.toNat ≤ 1) → Q (2#64, ()) m) :=
      ⟨fun hN => hHold.val 2#64 (fun h => absurd h hN) (fun _ => rfl)⟩
    unfold Func.wp brep_vkcb_eval_surf_sign_q_body
    sym =>
      fsteps_nogrp
      · ftactic => exact hErr.val fun h => by have := h.1.2.1; subst hc; simp at this
      · ftactic =>
          exact hErr.val fun h => by
            have := h.1.2.2.1; unfold vkcbMaxQ at this
            have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl; rw [h4096] at hc; omega
      · ftactic =>
          exact hErr.val fun h => by
            have := h.2; have h1n : (1 : BitVec 64).toNat = 1 := rfl; rw [h1n] at hc; omega
      · ftactic =>
          rename_i hqNe0 hqLe
          have h4096 : (4096 : BitVec 64).toNat = 4096 := rfl
          have h1n : (1 : BitVec 64).toNat = 1 := rfl
          have hq1 : 1 ≤ qBv.toNat := by
            have : qBv.toNat ≠ 0 := fun h0 => hqNe0 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
            omega
          have hqMax : qBv.toNat ≤ 4096 := by rw [h4096] at hqLe; omega
          have hInw : inwBv.toNat ≤ 1 := by rw [h1n] at hc; omega
          apply wp_call_of_spec; apply hChk
          dsimp only [vals, Arg.val, vkcbCheckSurfSpec]
          refine Or.inr ⟨hSNe, s, hSM, fun rc1 hrc1 hIff1 => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hErr.val fun h => hc (hIff1.mpr h.1.1)
            · ftactic =>
                have hSV : VkabSurfValid s := hIff1.mp hc
                rcases hSM with ⟨⟨_, hk32, hsc64, _⟩, _, lk, lsc, lcx, lcy, lcz,
                  lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
                have hscN := vkcb_bv64_ofNat_toNat hsc64
                have hscHi : s.frameScale ≤ 1024 := hSV.2.2.2.1
                have hqBvEq : qBv = BitVec.ofNat 64 qBv.toNat :=
                  (BitVec.eq_of_toNat_eq (by simp)).symm
                have h8192 : (8192 : BitVec 64).toNat = 8192 := rfl
                sym =>
                  fsteps_nogrp; ftactic => apply vkcb_wp_load64 lsc
                  fsteps_nogrp
                  · ftactic =>
                      exact hErr.val fun h => by
                        have := h.1.2.2.2.1; unfold vkcbMaxQS at this
                        have hqs64 : qBv.toNat * s.frameScale < 2 ^ 64 := by
                          have := Nat.mul_le_mul hqMax hscHi; omega
                        rw [h8192, Nat.mod_eq_of_lt hsc64, Nat.mod_eq_of_lt hqs64] at hc; omega
                  · ftactic => exact hErr.val fun h =>
                      vkcb_scaled_shift_fail hq1 hqMax hc h.1.2.2.2.2.1
                  · ftactic => exact hErr.val fun h =>
                      vkcb_scaled_shift_fail hq1 hqMax hc h.1.2.2.2.2.2.1
                  · ftactic => exact hErr.val fun h =>
                      vkcb_scaled_shift_fail hq1 hqMax hc h.1.2.2.2.2.2.2
                  · ftactic =>
                      rename_i hqsO hpxO hpyO
                      have hqsLe : qBv.toNat * s.frameScale ≤ vkcbMaxQS := by
                        unfold vkcbMaxQS
                        have hqs64 : qBv.toNat * s.frameScale < 2 ^ 64 := by
                          have := Nat.mul_le_mul hqMax hscHi; omega
                        rw [h8192, Nat.mod_eq_of_lt hsc64, Nat.mod_eq_of_lt hqs64] at hqsO; omega
                      have hValid : VkcbSurfEvalQValid s px.toInt py.toInt pz.toInt qBv.toNat :=
                        ⟨hSV, hq1, hqMax, hqsLe, vkcb_scaled_shift_ok hq1 hqMax hpxO,
                         vkcb_scaled_shift_ok hq1 hqMax hpyO, vkcb_scaled_shift_ok hq1 hqMax hc⟩
                      have hBnds := vkcb_surf_local_q_bounds hValid
                      have hkZ := vkcb_bv32_zext64_toNat s.kind hk32
                      have hpxEq : px = BitVec.ofInt 64 px.toInt := BitVec.ofInt_toInt.symm
                      have hpyEq : py = BitVec.ofInt 64 py.toInt := BitVec.ofInt_toInt.symm
                      have hpzEq : pz = BitVec.ofInt 64 pz.toInt := BitVec.ofInt_toInt.symm
                      have hqIntEq : qBv = BitVec.ofInt 64 (qBv.toNat : Int) := by
                        rw [BitVec.ofInt_natCast]; exact hqBvEq
                      have hscIntEq : BitVec.ofNat 64 s.frameScale =
                          BitVec.ofInt 64 (s.frameScale : Int) := rfl
                      let sgnRaw :=
                        vkcbIntSign (vkcbSurfEvalRawQ s px.toInt py.toInt pz.toInt qBv.toNat)
                      sym =>
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcx
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lux
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 luy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 luz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvx
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwx
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwy
                        fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwz
                        fsteps_nogrp; ftactic => apply vkcb_wp_load32 lk
                        fsteps_nogrp
                        ftactic =>
                          apply wp_join_group (ts := [i64])
                            (P := fun (sgBv, ()) ml => ml = m ∧ sgBv = BitVec.ofInt 64 sgnRaw)
                          · rintro _J ⟨sgBv, ⟨⟩⟩ ml ⟨rfl, rfl⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hinwNe : inwBv.toNat ≠ 0 := fun h0 =>
                                    hc (BitVec.eq_of_toNat_eq h0)
                                  apply hHold.val _ (fun _ => ?_) (fun hN =>
                                    absurd ⟨hValid, hInw⟩ hN)
                                  rw [vkcb_bv64_neg_ofInt]
                                  unfold vkcbSurfEvalSignQ; simp [hinwNe, sgnRaw]
                              · ftactic =>
                                  have hinw0 : inwBv.toNat = 0 := by rw [hc]; rfl
                                  apply hHold.val _ (fun _ => ?_) (fun hN =>
                                    absurd ⟨hValid, hInw⟩ hN)
                                  unfold vkcbSurfEvalSignQ; simp [hinw0, sgnRaw]
                          · intro _J _hJ
                            rcases vkcb_surf_i64_bounds hValid with
                              ⟨hLzIn, hRho2In, hLz2In, _, hQvIn, _, h4Qsr1_2In,
                               hR1_2In, hR2_2In, hCylIn, hSphIn⟩
                            have h4I : (4 : BitVec 64) = BitVec.ofInt 64 4 := rfl
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hk0 : s.kind = vkabSurfPlane := by
                                    have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                  rw [hpxEq, hpyEq, hpzEq, hqIntEq]
                                  simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                    vkcb_bv64_ofInt_add]
                                  apply vkcb_sign_if_group_wp (sgnRaw := sgnRaw) rfl hLzIn
                                    (by dsimp [sgnRaw]; rw [vkcb_evalRawQ_plane hk0])
                                  intro sg hsg; exact _hJ (sg, ()) m ⟨rfl, hsg⟩
                              · ftactic =>
                                  have hne0 := hc
                                  apply vkcb_wp_passthru1 _hJ; intro _J1 _hJ1
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        have hk1 : s.kind = vkabSurfCylinder := by
                                          have := congrArg BitVec.toNat hc; rw [hkZ] at this
                                          exact this
                                        sym =>
                                          fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                          fsteps_nogrp
                                          ftactic =>
                                            rw [hpxEq, hpyEq, hpzEq, hqIntEq, hscIntEq]
                                            simp only [vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                              vkcb_bv64_ofInt_add]
                                            apply vkcb_sign_if_group_wp (sgnRaw :=
                                              sgnRaw) rfl hCylIn
                                              (by dsimp [sgnRaw]; rw [vkcb_evalRawQ_cyl hk1])
                                            intro sg hsg; exact _hJ1 (sg, ()) m ⟨rfl, hsg⟩
                                    · ftactic =>
                                        have hne1 := hc
                                        apply vkcb_wp_passthru1 _hJ1; intro _J2 _hJ2
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hk2 : s.kind = vkabSurfCone := by
                                                have := congrArg BitVec.toNat hc; rw [hkZ] at this
                                                exact this
                                              sym =>
                                                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr2
                                                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr2
                                                fsteps_nogrp
                                                ftactic =>
                                                  rw [hpxEq, hpyEq, hpzEq, hqIntEq]
                                                  simp only [vkcb_bv64_ofInt_sub,
                                                    vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                                  apply wp_call_of_spec; apply hCmp
                                                  dsimp only [vals, Arg.val, vkcbCmpMul128Spec]
                                                  rw [vkcb_bv64_ofInt_toInt hR2_2In,
                                                    vkcb_bv64_ofInt_toInt hRho2In,
                                                      vkcb_bv64_ofInt_toInt hR1_2In,
                                                        vkcb_bv64_ofInt_toInt hLz2In]
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      refine ⟨rfl, ?_⟩
                                                      dsimp [sgnRaw, vkcbCmpMul128]
                                                      rw [vkcb_evalRawQ_cone hk2]
                                          · ftactic =>
                                              have hne2 := hc
                                              apply vkcb_wp_passthru1 _hJ2; intro _J3 _hJ3
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hk3 : s.kind = vkabSurfSphere := by
                                                      have := congrArg BitVec.toNat hc
                                                      rw [hkZ] at this; exact this
                                                    sym =>
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_load64 lr1
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        rw [hpxEq, hpyEq, hpzEq, hqIntEq, hscIntEq]
                                                        simp only [vkcb_bv64_ofInt_sub,
                                                          vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                                        have hRawS := vkcb_evalRawQ_sph
                                                          (px := px.toInt) (py := py.toInt)
                                                          (pz := pz.toInt) (q := qBv.toNat) hk3
                                                        apply vkcb_sign_if_group_wp (sgnRaw :=
                                                          sgnRaw) rfl hSphIn
                                                          (by dsimp [sgnRaw]; rw [hRawS])
                                                        intro sg hsg; exact _hJ3 (sg, ()) m ⟨rfl,
                                                          hsg⟩
                                                · ftactic =>
                                                    have hk4 := vkcb_kind_torus_of_ne hSV.2.1 hkZ
                                                      hne0 hne1 hne2 hc
                                                    sym =>
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_load64 lr1
                                                      fsteps_nogrp; ftactic =>
                                                        apply vkcb_wp_load64 lr2
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        rw [hpxEq, hpyEq, hpzEq, hqIntEq, hscIntEq,
                                                          h4I]
                                                        simp only [vkcb_bv64_ofInt_sub,
                                                          vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                                        apply wp_call_of_spec; apply hCmp
                                                        dsimp only [vals, Arg.val,
                                                          vkcbCmpMul128Spec]
                                                        rw [vkcb_bv64_ofInt_toInt hQvIn,
                                                          vkcb_bv64_ofInt_toInt h4Qsr1_2In,
                                                            vkcb_bv64_ofInt_toInt hRho2In]
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            refine ⟨rfl, ?_⟩
                                                            dsimp [sgnRaw, vkcbCmpMul128]
                                                            rw [vkcb_evalRawQ_tor hk4]

/-! ## 3. Exact Tolerance Helper & 25-Pair Curve Certifier WP Proofs (`9`–`10`) -/

/-- 9. `brep_vkcb_surf_tol_ok_q`: exact cross-multiplied integer tolerance check. -/
public theorem vkcb_surf_tol_ok_q_wp (Γ : Env)
    (hUmul : Γ.Has "brep_vkcb_umul64_hi" vkcbUmul64HiSpec)
    (hMulHi : Γ.Has "brep_vkcb_mul128_hi" vkcbMul128HiSpec) :
    ∀ xs m Q X, vkcbSurfTolOkQSpec xs m Q X →
      Func.wp Γ brep_vkcb_surf_tol_ok_q.body xs m Q X := by
  dsimp [brep_vkcb_surf_tol_ok_q, vkcbSurfTolOkQSpec]
  rintro ⟨sPtr, ptPtr, tolNumBv, tolDenBv, ⟨⟩⟩ m Q X
    ⟨s, pt, hSM, hPtM, hSV, hTolN, hTolD1, hTolDM, hQ⟩
  change tolNumBv.toNat ≤ 1048576 at hTolN
  change 1 ≤ tolDenBv.toNat at hTolD1
  change tolDenBv.toNat ≤ 1048576 at hTolDM
  have hHold : VkcbHold (∀ rc : BitVec 64,
      (rc = 1#64 ∨ rc = 0#64) →
      (rc = 1#64 ↔ VkcbSurfTolOkQ s pt tolNumBv.toNat tolDenBv.toNat) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF0 : VkcbHold (¬ VkcbSurfTolOkQ s pt tolNumBv.toNat tolDenBv.toNat → Q (0#64, ()) m) :=
    ⟨fun hN => hHold.val 0#64 (Or.inr rfl)
      (vkcb_fail_iff (k := 0) (by decide) (by decide) hN)⟩
  rcases hSM with ⟨⟨_, hk32, hsc64, _⟩, _, lk, lsc, lcx, lcy, lcz,
    lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, lr1, lr2⟩
  rcases hPtM with ⟨hpxR, hpyR, hpzR, hq64, lpx, lpy, lpz, lq⟩
  have hqN := vkcb_bv64_ofNat_toNat hq64
  have hscN := vkcb_bv64_ofNat_toNat hsc64
  have hscHi : s.frameScale ≤ 1024 := hSV.2.2.2.1
  have hkZ := vkcb_bv32_zext64_toNat s.kind hk32
  unfold Func.wp brep_vkcb_surf_tol_ok_q_body
  sym =>
    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lq
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => by
          have := h.1; have hq0 : pt.q = 0 := by
            have := congrArg BitVec.toNat hc; rw [hqN] at this; exact this
          omega
    · ftactic =>
        exact hF0.val fun h => by
          have := h.2.1; unfold vkcbCurveMaxQ at this
          have h256 : (256 : BitVec 64).toNat = 256 := rfl
          rw [h256, Nat.mod_eq_of_lt hq64] at hc; omega
    · ftactic =>
        rename_i hqNe0
        have h256 : (256 : BitVec 64).toNat = 256 := rfl
        have h8192 : (8192 : BitVec 64).toNat = 8192 := rfl
        have hq1 : 1 ≤ pt.q := by
          have : pt.q ≠ 0 := fun h0 => hqNe0 (by rw [h0]; rfl)
          omega
        have hqMax : pt.q ≤ 256 := by rw [h256, Nat.mod_eq_of_lt hq64] at hc; omega
        have hscHi : s.frameScale ≤ 1024 := hSV.2.2.2.1
        sym =>
          fsteps_nogrp; ftactic => apply vkcb_wp_load64 lsc
          fsteps_nogrp
          · ftactic =>
              exact hF0.val fun h => by
                have := h.2.2.1; unfold vkcbMaxQS at this
                have hqs64 : pt.q * s.frameScale < 2 ^ 64 := by
                  have := Nat.mul_le_mul hqMax hscHi; omega
                rw [h8192, Nat.mod_eq_of_lt hq64, Nat.mod_eq_of_lt hsc64,
                  Nat.mod_eq_of_lt hqs64] at hc; omega
          · ftactic =>
              have hqsLe : pt.q * s.frameScale ≤ vkcbMaxQS := by
                unfold vkcbMaxQS
                have hqs64 : pt.q * s.frameScale < 2 ^ 64 := by
                  have := Nat.mul_le_mul hqMax hscHi; omega
                rw [h8192, Nat.mod_eq_of_lt hq64, Nat.mod_eq_of_lt hsc64,
                  Nat.mod_eq_of_lt hqs64] at hc; omega
              sym =>
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lpx
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lpy
                fsteps_nogrp; ftactic => apply vkcb_wp_load64 lpz
                fsteps_nogrp
                · ftactic =>
                    exact hF0.val fun h => by
                      rw [Nat.mod_eq_of_lt hq64] at hc
                      have hFail := vkcb_scaled_shift_fail (x :=
                        BitVec.ofInt 64 pt.xQ) hq1 (by omega) hc
                      rw [vkcb_bv64_ofInt_toInt hpxR] at hFail; exact hFail h.2.2.2.1
                · ftactic =>
                    exact hF0.val fun h => by
                      rw [Nat.mod_eq_of_lt hq64] at hc
                      have hFail := vkcb_scaled_shift_fail (x :=
                        BitVec.ofInt 64 pt.yQ) hq1 (by omega) hc
                      rw [vkcb_bv64_ofInt_toInt hpyR] at hFail; exact hFail h.2.2.2.2.1
                · ftactic =>
                    exact hF0.val fun h => by
                      rw [Nat.mod_eq_of_lt hq64] at hc
                      have hFail := vkcb_scaled_shift_fail (x :=
                        BitVec.ofInt 64 pt.zQ) hq1 (by omega) hc
                      rw [vkcb_bv64_ofInt_toInt hpzR] at hFail; exact hFail h.2.2.2.2.2.1
                · ftactic =>
                    rename_i hpxO hpyO
                    rw [Nat.mod_eq_of_lt hq64] at hpxO hpyO hc
                    have hpxB : vkcbInScaledQ pt.q pt.xQ := by
                      have h := vkcb_scaled_shift_ok (x := BitVec.ofInt 64 pt.xQ)
                        hq1 (by omega) hpxO
                      rwa [vkcb_bv64_ofInt_toInt hpxR] at h
                    have hpyB : vkcbInScaledQ pt.q pt.yQ := by
                      have h := vkcb_scaled_shift_ok (x := BitVec.ofInt 64 pt.yQ)
                        hq1 (by omega) hpyO
                      rwa [vkcb_bv64_ofInt_toInt hpyR] at h
                    have hpzB : vkcbInScaledQ pt.q pt.zQ := by
                      have h := vkcb_scaled_shift_ok (x := BitVec.ofInt 64 pt.zQ) hq1 (by omega) hc
                      rwa [vkcb_bv64_ofInt_toInt hpzR] at h
                    have hEvalV : VkcbSurfEvalQValid s pt.xQ pt.yQ pt.zQ pt.q :=
                      ⟨hSV, hq1, by unfold vkcbMaxQ; omega, hqsLe, hpxB, hpyB, hpzB⟩
                    have hBnds := vkcb_surf_local_q_bounds hEvalV
                    have ⟨hRawLo, hRawHi⟩ := hBnds.2.2.2.2.2.2.2.2.2.2.2.2.2
                    have hqIntEq : BitVec.ofNat 64 pt.q = BitVec.ofInt 64 (pt.q : Int) := rfl
                    have hscIntEq :
                        BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
                    sym =>
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcx
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcy
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lcz
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lux
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 luy
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 luz
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvx
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvy
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lvz
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwx
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwy
                      fsteps_nogrp; ftactic => apply vkcb_wp_load64 lwz
                      fsteps_nogrp; ftactic => apply vkcb_wp_load32 lk
                      fsteps_nogrp; ftactic =>
                        let raw := vkcbSurfEvalRawQ s pt.xQ pt.yQ pt.zQ pt.q
                        apply wp_join_group (ts := [i64, i64, i64, i64, i64])
                          (P := fun (aBv, bBv, cBv, dBv, qsBv, ()) ml => ml = m ∧
                            aBv.toInt * bBv.toInt - cBv.toInt * dBv.toInt = raw ∧
                            qsBv = BitVec.ofNat 64 (vkcbQScale s.kind pt.q))
                        · rintro _J ⟨aBv, bBv, cBv, dBv, qsBv, ⟨⟩⟩ m ⟨rfl, hProdEq, rfl⟩
                          have hSubEx := vkcb_sub_mul128_exact aBv bBv cBv dBv
                            (by rw [hProdEq]; exact hRawLo) (by rw [hProdEq]; exact hRawHi)
                          rw [hProdEq] at hSubEx
                          have hqScLe : vkcbQScale s.kind pt.q ≤ 256 * 256 * 256 * 256 := by
                            have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqMax hqMax
                            have h4 : (pt.q * pt.q) * (pt.q * pt.q) ≤ (256 * 256) * (256 * 256) :=
                              Nat.mul_le_mul h2 h2
                            unfold vkcbQScale; split
                            · omega
                            · split <;> omega
                          have hRhsLt : tolNumBv.toNat * vkcbQScale s.kind pt.q < 2 ^ 64 := by
                            have := Nat.mul_le_mul hTolN hqScLe; omega
                          have hRhsBv : tolNumBv * BitVec.ofNat 64 (vkcbQScale s.kind pt.q) =
                              BitVec.ofNat 64 (tolNumBv.toNat * vkcbQScale s.kind pt.q) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_mul,
                              vkcb_bv64_ofNat_toNat (by omega : vkcbQScale s.kind pt.q < 2 ^ 64),
                                vkcb_bv64_ofNat_toNat hRhsLt, Nat.mod_eq_of_lt hRhsLt]
                          have hAbsIff := vkcb_abs_i128_le_rhs_iff raw tolDenBv.toNat
                            (tolNumBv.toNat *
                              vkcbQScale s.kind pt.q) hRawLo hRawHi hTolD1 (by omega) hRhsLt
                          have hRhsN : (tolNumBv.toNat *
                            (vkcbQScale s.kind pt.q % 2 ^ 64)) % 2 ^ 64 =
                              tolNumBv.toNat * vkcbQScale s.kind pt.q := by
                            rw [Nat.mod_eq_of_lt (by omega : vkcbQScale s.kind pt.q < 2 ^ 64),
                              Nat.mod_eq_of_lt hRhsLt]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hMulHi
                              dsimp only [vals, Arg.val, vkcbMul128HiSpec]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wp_call_of_spec; apply hMulHi
                                  dsimp only [vals, Arg.val, vkcbMul128HiSpec]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_join_group (ts := [i64])
                                        (P := fun (brw, ()) ml1 =>
                                          ml1 = m ∧ brw = if aBv * bBv < cBv * dBv then 1#64 else
                                            0#64)
                                      · rintro _Jb ⟨brw, ⟨⟩⟩ m ⟨rfl, rfl⟩
                                        let r128 := vkabI128OfInt raw
                                        let aloE : BitVec 64 :=
                                          if (BitVec.ofInt 64 r128.hi).slt 0#64
                                          then 0#64 - BitVec.ofNat 64 r128.lo else BitVec.ofNat 64
                                            r128.lo
                                        let ahiE : BitVec 64 :=
                                          if (BitVec.ofInt 64 r128.hi).slt 0#64
                                          then (0#64 - BitVec.ofInt 64 r128.hi) -
                                            (if BitVec.ofNat 64 r128.lo ≠ 0#64 then 1#64 else 0#64)
                                          else BitVec.ofInt 64 r128.hi
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            apply wp_join_group (ts := [i64, i64])
                                              (P := fun (aloBv, ahiBv, ()) ml2 =>
                                                ml2 = m ∧ aloBv = aloE ∧ ahiBv = ahiE)
                                            · rintro _Ja ⟨aloBv, ahiBv, ⟨⟩⟩ m ⟨rfl, rfl, rfl⟩
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    exact hF0.val fun hOk => by
                                                      have ⟨h1, _, _, _⟩ :=
                                                        hAbsIff.mpr hOk.2.2.2.2.2.2
                                                      exact hc h1
                                                · ftactic =>
                                                    exact hF0.val fun hOk => by
                                                      have ⟨_, h2, _, _⟩ :=
                                                        hAbsIff.mpr hOk.2.2.2.2.2.2
                                                      dsimp only [aloE, r128] at hc
                                                      rw [hRhsN] at hc; omega
                                                · ftactic =>
                                                    rename_i hAhi0
                                                    have hAloLe := hc
                                                    rw [hRhsN] at hAloLe
                                                    apply wp_call_of_spec; apply hUmul
                                                    dsimp only [vals, Arg.val, vkcbUmul64HiSpec]
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          exact hF0.val fun hOk => by
                                                            have ⟨_, _, h3, _⟩ :=
                                                              hAbsIff.mpr hOk.2.2.2.2.2.2
                                                            exact hc (by rw [h3]; rfl)
                                                      · ftactic =>
                                                          exact hF0.val fun hOk => by
                                                            have ⟨_, _, _, h4⟩ :=
                                                              hAbsIff.mpr hOk.2.2.2.2.2.2
                                                            have hEqD : BitVec.ofNat 64
                                                              tolDenBv.toNat = tolDenBv :=
                                                                BitVec.eq_of_toNat_eq (by simp)
                                                            rw [hEqD, BitVec.toNat_mul] at h4
                                                            dsimp only [aloE, r128] at hc
                                                            rw [hRhsN] at hc; omega
                                                      · ftactic =>
                                                          rename_i hUm0
                                                          rw [hRhsN] at hc
                                                          have hUm0N : vkcbUmul64Hi aloE.toNat
                                                            tolDenBv.toNat = 0 := by
                                                            have hLt : vkcbUmul64Hi aloE.toNat
                                                              tolDenBv.toNat < 2 ^ 64 := by
                                                              unfold vkcbUmul64Hi
                                                              have := Nat.mul_lt_mul'' aloE.isLt
                                                                tolDenBv.isLt; omega
                                                            have := congrArg BitVec.toNat hUm0
                                                            rwa [vkcb_bv64_ofNat_toNat hLt] at this
                                                          have hMulLe : (aloE *
                                                            BitVec.ofNat 64 tolDenBv.toNat).toNat ≤
                                                              tolNumBv.toNat *
                                                                vkcbQScale s.kind pt.q := by
                                                            have hEqD : BitVec.ofNat 64
                                                              tolDenBv.toNat = tolDenBv :=
                                                                BitVec.eq_of_toNat_eq (by simp)
                                                            rw [hEqD, BitVec.toNat_mul]; omega
                                                          have hAloLe' : (if (BitVec.ofInt 64
                                                            (vkabI128OfInt raw).hi).slt 0#64 =
                                                              true then 0#64 -
                                                                BitVec.ofNat 64 (vkabI128OfInt
                                                                  raw).lo else BitVec.ofNat 64
                                                                    (vkabI128OfInt raw).lo).toNat ≤
                                                              tolNumBv.toNat *
                                                                vkcbQScale s.kind pt.q := by
                                                            dsimp only [aloE, r128] at hAloLe; omega
                                                          have hOk : VkcbSurfTolOkQ s pt
                                                            tolNumBv.toNat tolDenBv.toNat :=
                                                            ⟨hq1, hqMax, hqsLe, hpxB, hpyB, hpzB,
                                                             hAbsIff.mp ⟨hAhi0, hAloLe', hUm0N,
                                                               hMulLe⟩⟩
                                                          exact hHold.val 1#64 (Or.inl rfl) ⟨fun
                                                            _ => hOk, fun _ => rfl⟩
                                            · intro _Ja _hJa
                                              rw [hSubEx.1, hSubEx.2.1]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hSlt : (BitVec.ofInt 64 r128.hi).slt 0#64 =
                                                      true := hc
                                                    apply wp_join_group (ts := [i64])
                                                      (P := fun (cn, ()) ml2 =>
                                                        ml2 = m ∧ cn = if BitVec.ofNat 64 r128.lo ≠
                                                          0#64 then 1#64 else 0#64)
                                                    · rintro _Jc ⟨cn, ⟨⟩⟩ m ⟨rfl, rfl⟩
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine ⟨rfl, ?_, ?_⟩
                                                          · dsimp [aloE]
                                                            simp only [hSlt, ↓reduceIte]; rfl
                                                          · dsimp [ahiE]
                                                            simp only [hSlt, ↓reduceIte]; rfl
                                                    · intro _Jc _hJc
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            refine ⟨rfl, ?_⟩
                                                            dsimp only [r128]; split
                                                            · rfl
                                                            · rename_i h0; exact absurd hc h0
                                                        · ftactic =>
                                                            refine ⟨rfl, ?_⟩
                                                            dsimp only [r128]; split
                                                            · rename_i hne; exact absurd hc hne
                                                            · rfl
                                                · ftactic =>
                                                    have hSlt : (BitVec.ofInt 64 r128.hi).slt 0#64 =
                                                      false := hc
                                                    refine ⟨rfl, ?_, ?_⟩
                                                    · dsimp [aloE]
                                                      simp only [hSlt, Bool.false_eq_true,
                                                        ↓reduceIte]; rfl
                                                    · dsimp [ahiE]
                                                      simp only [hSlt, Bool.false_eq_true,
                                                        ↓reduceIte]; rfl
                                      · intro _Jb _hJb
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hlt : aBv * bBv < cBv * dBv := by
                                                rw [BitVec.lt_def, BitVec.toNat_mul,
                                                  BitVec.toNat_mul]; exact hc
                                              exact ⟨rfl, by simp [hlt]⟩
                                          · ftactic =>
                                              have hnl : ¬ aBv * bBv < cBv * dBv := fun h =>
                                                hc (by rw [← BitVec.toNat_mul,
                                                  ← BitVec.toNat_mul]; exact BitVec.lt_def.mp h)
                                              exact ⟨rfl, by simp [hnl]⟩
                        · intro _J _hJ
                          rcases vkcb_surf_i64_bounds hEvalV with
                            ⟨hLzIn, hRho2In, hLz2In, hD2In, hQvIn, hQsr1In, h4Qsr1_2In,
                             hR1_2In, hR2_2In, _, _⟩
                          have h1toI : (1 : BitVec 64).toInt = 1 := rfl
                          have h0toI : (0 : BitVec 64).toInt = 0 := rfl
                          have h4I : (4 : BitVec 64) = BitVec.ofInt 64 4 := rfl
                          have hq2Bv : BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q =
                              BitVec.ofNat 64 (pt.q * pt.q) := by
                            apply BitVec.eq_of_toNat_eq
                            have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqMax hqMax
                            rw [BitVec.toNat_mul, hqN, vkcb_bv64_ofNat_toNat (by omega),
                              Nat.mod_eq_of_lt (by omega)]
                          have hq4Bv : (BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q) *
                              (BitVec.ofNat 64 pt.q * BitVec.ofNat 64 pt.q) =
                              BitVec.ofNat 64 ((pt.q * pt.q) * (pt.q * pt.q)) := by
                            rw [hq2Bv]; apply BitVec.eq_of_toNat_eq
                            have h2 : pt.q * pt.q ≤ 256 * 256 := Nat.mul_le_mul hqMax hqMax
                            have h4 : (pt.q * pt.q) * (pt.q * pt.q) ≤ (256 * 256) * (256 * 256) :=
                              Nat.mul_le_mul h2 h2
                            rw [BitVec.toNat_mul, vkcb_bv64_ofNat_toNat (by omega),
                              vkcb_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                          have hSkLe : s.kind ≤ vkabSurfTorus := hSV.2.1
                          clear hBnds hEvalV hSV hpxB hpyB hpzB hqsLe
                          have hdxBv : BitVec.ofInt 64 pt.xQ - BitVec.ofNat 64 pt.q *
                              BitVec.ofInt 64 s.cx =
                              BitVec.ofInt 64 (pt.xQ - (pt.q : Int) * s.cx) := by
                            rw [hqIntEq, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_sub]
                          have hdyBv : BitVec.ofInt 64 pt.yQ - BitVec.ofNat 64 pt.q *
                              BitVec.ofInt 64 s.cy =
                              BitVec.ofInt 64 (pt.yQ - (pt.q : Int) * s.cy) := by
                            rw [hqIntEq, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_sub]
                          have hdzBv : BitVec.ofInt 64 pt.zQ - BitVec.ofNat 64 pt.q *
                              BitVec.ofInt 64 s.cz =
                              BitVec.ofInt 64 (pt.zQ - (pt.q : Int) * s.cz) := by
                            rw [hqIntEq, vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_sub]
                          rw [hdxBv, hdyBv, hdzBv]
                          simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                          generalize hlxE : (pt.xQ - (pt.q : Int) * s.cx) * s.ux +
                            (pt.yQ - (pt.q : Int) * s.cy) * s.uy +
                            (pt.zQ - (pt.q : Int) * s.cz) * s.uz = lx at hRho2In hD2In hQvIn ⊢
                          generalize hlyE : (pt.xQ - (pt.q : Int) * s.cx) * s.vx +
                            (pt.yQ - (pt.q : Int) * s.cy) * s.vy +
                            (pt.zQ - (pt.q : Int) * s.cz) * s.vz = ly at hRho2In hD2In hQvIn ⊢
                          generalize hlzE : (pt.xQ - (pt.q : Int) * s.cx) * s.wx +
                            (pt.yQ - (pt.q : Int) * s.cy) * s.wy +
                            (pt.zQ - (pt.q : Int) * s.cz) * s.wz = lz at hLzIn hLz2In hD2In hQvIn ⊢
                          apply vkcb_curve_jnz_eq_zext
                          · intro hc
                            have hk0 : s.kind = vkabSurfPlane := by
                              have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                            dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val]
                            apply _hJ ((1 : BitVec 64), BitVec.ofInt 64 lz, (0 : BitVec 64),
                              (0 : BitVec 64), BitVec.ofNat 64 pt.q, ()) m
                            refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk0]⟩
                            rw [h1toI, vkcb_bv64_ofInt_toInt hLzIn, h0toI, Int.one_mul,
                              Int.zero_mul, Int.sub_zero, ← hlzE]
                            exact (vkcb_evalRawQ_plane hk0).symm
                          · intro hne0
                            apply vkcb_wp_passthru5 _hJ; intro _J1 _hJ1
                            apply vkcb_curve_jnz_eq_zext
                            · intro hc
                              have hk1 : s.kind = vkabSurfCylinder := by
                                have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                              apply vkcb_wp_ld64_off lr1
                              dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                              apply _hJ1
                              refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk1,
                                vkabSurfPlane, vkabSurfCylinder, vkabSurfTorus, hq2Bv]⟩
                              rw [hqIntEq, hscIntEq]
                              simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                              rw [h1toI, vkcb_bv64_ofInt_toInt hRho2In,
                                vkcb_bv64_ofInt_toInt hQsr1In, Int.one_mul, ← hlxE, ← hlyE]
                              exact (vkcb_evalRawQ_cyl hk1).symm
                            · intro hne1
                              apply vkcb_wp_passthru5 _hJ1; intro _J2 _hJ2
                              apply vkcb_curve_jnz_eq_zext
                              · intro hc
                                have hk2 : s.kind = vkabSurfCone := by
                                  have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                apply vkcb_wp_ld64_off lr2; apply vkcb_wp_ld64_off lr2
                                sym =>
                                  fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                  fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr1
                                  fsteps_nogrp
                                  ftactic =>
                                    refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk2,
                                      vkabSurfPlane, vkabSurfTorus, hq2Bv]⟩
                                    simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                    rw [vkcb_bv64_ofInt_toInt hR2_2In,
                                      vkcb_bv64_ofInt_toInt hRho2In,
                                        vkcb_bv64_ofInt_toInt hR1_2In,
                                          vkcb_bv64_ofInt_toInt hLz2In, ← hlxE, ← hlyE, ← hlzE]
                                    exact (vkcb_evalRawQ_cone hk2).symm
                              · intro hne2
                                apply vkcb_wp_passthru5 _hJ2; intro _J3 _hJ3
                                apply vkcb_curve_jnz_eq_zext
                                · intro hc
                                  have hk3 : s.kind = vkabSurfSphere := by
                                    have := congrArg BitVec.toNat hc; rw [hkZ] at this; exact this
                                  apply vkcb_wp_ld64_off lr1
                                  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2, Arg.val]
                                  apply _hJ3
                                  refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk3,
                                    vkabSurfPlane, vkabSurfSphere, vkabSurfTorus, hq2Bv]⟩
                                  rw [hqIntEq, hscIntEq]
                                  simp only [vkcb_bv64_ofInt_mul, vkcb_bv64_ofInt_add]
                                  rw [h1toI, vkcb_bv64_ofInt_toInt hD2In,
                                    vkcb_bv64_ofInt_toInt hQsr1In, Int.one_mul,
                                    ← hlxE, ← hlyE, ← hlzE]
                                  exact (vkcb_evalRawQ_sph hk3).symm
                                · intro hc
                                  have hk4 := vkcb_kind_torus_of_ne hSkLe hkZ hne0 hne1 hne2 hc
                                  apply vkcb_wp_ld64_off lr1
                                  sym =>
                                    fsteps_nogrp; ftactic => apply vkcb_wp_load64 lr2
                                    fsteps_nogrp
                                    ftactic =>
                                      refine ⟨rfl, ?_, by unfold vkcbQScale; simp [hk4,
                                        vkabSurfPlane, vkabSurfTorus, hq4Bv]⟩
                                      rw [hqIntEq, hscIntEq, h4I]
                                      simp only [lift2, vkcb_bv64_ofInt_sub, vkcb_bv64_ofInt_mul,
                                        vkcb_bv64_ofInt_add]
                                      rw [vkcb_bv64_ofInt_toInt hQvIn,
                                        vkcb_bv64_ofInt_toInt h4Qsr1_2In,
                                        vkcb_bv64_ofInt_toInt hRho2In, ← hlxE, ← hlyE, ← hlzE]
                                      exact (vkcb_evalRawQ_tor hk4).symm

/-- 10. `brep_vkcb_certify_curve_on_pair`: exact biconditional 25-pair curve certifier WP proof. -/
public theorem vkcb_certify_curve_on_pair_wp (Γ : Env)
    (hChk : Γ.Has "brep_vkcb_check_surf" vkcbCheckSurfSpec)
    (hTol : Γ.Has "brep_vkcb_surf_tol_ok_q" vkcbSurfTolOkQSpec) :
    ∀ xs m Q X, vkcbCertifyCurveOnPairSpec xs m Q X →
      Func.wp Γ brep_vkcb_certify_curve_on_pair.body xs m Q X := by
  dsimp [brep_vkcb_certify_curve_on_pair, vkcbCertifyCurveOnPairSpec]
  rintro ⟨saPtr, sbPtr, ptsPtr, nPtsBv, tolNumBv, tolDenBv, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hSaNe, hSbNe, hPtsNe, sa, sb, pts, hSaRo, hSbRo, hnPts, hLen58, hPtsRo, hQ⟩)
  · unfold Func.wp brep_vkcb_certify_curve_on_pair_body
    rcases hNull with rfl | rfl | rfl <;> (sym => fsteps_nogrp)
  · change nPtsBv.toNat = pts.length at hnPts
    have hHold : VkcbHold (∀ rc : BitVec 64,
        (rc = 1#64 ∨ rc = BitVec.ofNat 64 vkcbErrCertFail) →
        (rc = 1#64 ↔ VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat) →
        Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF6 : VkcbHold (¬ VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat tolDenBv.toNat →
        Q (6#64, ()) m) :=
      ⟨fun hN => hHold.val 6#64 (Or.inr rfl)
        (vkcb_fail_iff (k := 6) (by decide) (by decide) hN)⟩
    unfold Func.wp brep_vkcb_certify_curve_on_pair_body
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hF6.val fun h => by
            have := h.1; have h2n : (2 : BitVec 64).toNat = 2 := rfl; rw [h2n] at hc; omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.1; unfold vkcbMaxSamples at this
            have h4n : (4096 : BitVec 64).toNat = 4096 := rfl; rw [h4n] at hc; omega
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.1; unfold vkcbMaxTol at this
            have htn : (1048576 : BitVec 64).toNat = 1048576 := rfl; rw [htn] at hc; omega
      · ftactic => exact hF6.val fun h => by have := h.2.2.2.1; subst hc; simp at this
      · ftactic =>
          exact hF6.val fun h => by
            have := h.2.2.2.2.1; unfold vkcbMaxTol at this
            have htn : (1048576 : BitVec 64).toNat = 1048576 := rfl; rw [htn] at hc; omega
      · ftactic =>
          rename_i hnGe2 hnLe htnLe htdNe
          have h2n : (2 : BitVec 64).toNat = 2 := rfl
          have h4n : (4096 : BitVec 64).toNat = 4096 := rfl
          have htn : (1048576 : BitVec 64).toNat = 1048576 := rfl
          rw [h2n] at hnGe2; rw [h4n] at hnLe; rw [htn] at htnLe hc
          have hGe2 : 2 ≤ pts.length := by omega
          have hLeMax : pts.length ≤ vkcbMaxSamples := by unfold vkcbMaxSamples; omega
          have hTn : tolNumBv.toNat ≤ vkcbMaxTol := by unfold vkcbMaxTol; omega
          have hTd1 : 1 ≤ tolDenBv.toNat := by
            have : tolDenBv.toNat ≠ 0 := fun h0 => htdNe (BitVec.eq_of_toNat_eq (by simpa using h0))
            omega
          have hTdM : tolDenBv.toNat ≤ vkcbMaxTol := by unfold vkcbMaxTol; omega
          apply wp_call_of_spec; apply hChk
          dsimp only [vals, Arg.val, vkcbCheckSurfSpec]
          refine Or.inr ⟨hSaNe, sa, hSaRo, fun rc1 _ hIff1 => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact hF6.val fun h => hc (hIff1.mpr h.2.2.2.2.2.1)
            · ftactic =>
                have hSaV : VkabSurfValid sa := hIff1.mp hc
                apply wp_call_of_spec; apply hChk
                dsimp only [vals, Arg.val, vkcbCheckSurfSpec]
                refine Or.inr ⟨hSbNe, sb, hSbRo, fun rc2 _ hIff2 => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic => exact hF6.val fun h => hc (hIff2.mpr h.2.2.2.2.2.2.1)
                  · ftactic =>
                      have hSbV : VkabSurfValid sb := hIff2.mp hc
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_while_nat (ts := [i64])
                            (I := fun (kBv, ()) ml =>
                              ml = m ∧ kBv.toNat ≤ pts.length ∧
                              (∀ (j : Nat) (hj : j < kBv.toNat) (hjL : j < pts.length),
                                VkcbSurfTolOkQ sa (pts[j]'hjL) tolNumBv.toNat tolDenBv.toNat ∧
                                VkcbSurfTolOkQ sb (pts[j]'hjL) tolNumBv.toNat tolDenBv.toNat) ∧
                              (∀ (j : Nat) (hj : j + 1 < kBv.toNat) (hj1 : j + 1 < pts.length),
                                VkcbSampleDistinct (pts[j]'(by omega)) (pts[j + 1]'hj1)))
                            (V := fun (kBv, ()) _ => pts.length - kBv.toNat)
                          · exact ⟨rfl, by simp [Arg.val], fun _ hj _ =>
                              by simp [Arg.val] at hj, fun _ hj _ => by simp [Arg.val] at hj⟩
                          · rintro _Jl ⟨kBv, ⟨⟩⟩ m ⟨rfl, hkLe, hPreTol, hPreDist⟩ _hJl
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hkLt : kBv.toNat < pts.length := by omega
                                  have hAddr := vkcb_bv64_mul_off ptsPtr kBv 32
                                  have hPtK := hPtsRo kBv.toNat hkLt
                                  rw [← hAddr] at hPtK
                                  apply wp_call_of_spec; apply hTol
                                  dsimp only [vals, Arg.val, vkcbSurfTolOkQSpec]
                                  refine ⟨sa, pts[kBv.toNat]'hkLt, hSaRo, hPtK, hSaV, hTn, hTd1,
                                    hTdM,
                                    fun rca hrca hIffa => ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                        exact hF6.val fun hCert => by
                                          have h1 := (hIffa.mpr (hCert.2.2.2.2.2.2.2.1 kBv.toNat
                                            hkLt).1)
                                          rw [h1] at hc; cases hc
                                    · ftactic =>
                                        have hOkA : VkcbSurfTolOkQ sa (pts[kBv.toNat]'hkLt)
                                            tolNumBv.toNat tolDenBv.toNat := by
                                          rcases hrca with h1 | h0
                                          · exact hIffa.mp h1
                                          · exact absurd h0 hc
                                        apply wp_call_of_spec; apply hTol
                                        dsimp only [vals, Arg.val, vkcbSurfTolOkQSpec]
                                        refine ⟨sb, pts[kBv.toNat]'hkLt, hSbRo, hPtK, hSbV, hTn,
                                          hTd1, hTdM,
                                          fun rcb hrcb hIffb => ?_⟩
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              exact hF6.val fun hCert => by
                                                have h1 := hIffb.mpr (hCert.2.2.2.2.2.2.2.1
                                                  kBv.toNat hkLt).2
                                                rw [h1] at hc; cases hc
                                          · ftactic =>
                                              have hOkB : VkcbSurfTolOkQ sb (pts[kBv.toNat]'hkLt)
                                                  tolNumBv.toNat tolDenBv.toNat := by
                                                rcases hrcb with h1 | h0
                                                · exact hIffb.mp h1
                                                · exact absurd h0 hc
                                              apply wp_join_group (ts := [])
                                                (P := fun () ml1 => ml1 = m ∧
                                                  (∀ (hPos : 0 < kBv.toNat),
                                                    VkcbSampleDistinct (pts[kBv.toNat -
                                                      1]'(by omega))
                                                      (pts[kBv.toNat]'hkLt)))
                                              · rintro _Jd ⟨⟩ ml1 ⟨rfl, hDistK⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    have hk1 := vkcb_bv64_add1_toNat (x :=
                                                      kBv) (by omega)
                                                    refine ⟨⟨rfl, by omega, ?_, ?_⟩, by omega⟩
                                                    · intro j hj hjL
                                                      by_cases hjeq : j = kBv.toNat
                                                      · subst hjeq; exact ⟨hOkA, hOkB⟩
                                                      · exact hPreTol j (by omega) hjL
                                                    · intro j hj hj1
                                                      by_cases hjeq : j + 1 = kBv.toNat
                                                      · have hjEq : j = kBv.toNat - 1 := by omega
                                                        have hPos : 0 < kBv.toNat := by omega
                                                        subst hjEq
                                                        have hNext : kBv.toNat - 1 + 1 =
                                                          kBv.toNat := by omega
                                                        simpa only [hNext] using hDistK hPos
                                                      · exact hPreDist j (by omega) hj1
                                              · intro _Jd _hJd
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hkPos : 0 < kBv.toNat := by omega
                                                      have hPrev : (kBv - 1#64).toNat = kBv.toNat -
                                                        1 := by
                                                        rw [BitVec.toNat_sub]
                                                        change (2 ^ 64 - 1 + kBv.toNat) % 2 ^ 64 =
                                                          _; omega
                                                      have hAddrP :=
                                                        vkcb_bv64_mul_off ptsPtr (kBv - 1#64) 32
                                                      rw [hPrev] at hAddrP
                                                      have hPtP := hPtsRo (kBv.toNat - 1) (by omega)
                                                      rw [← hAddrP] at hPtP
                                                      have hOkPrev :=
                                                        (hPreTol (kBv.toNat -
                                                          1) (by omega) (by omega)).1
                                                      rcases hPtP with ⟨_, _, _, _, lpx0, lpy0,
                                                        lpz0, lq0⟩
                                                      rcases hPtK with ⟨_, _, _, _, lpx1, lpy1,
                                                        lpz1, lq1⟩
                                                      have hProdIn : ∀ (x : Int) (q0 q1 : Nat),
                                                          1 ≤ q0 → q0 ≤ 256 → 1 ≤ q1 → q1 ≤ 256 →
                                                          vkcbInScaledQ q0 x →
                                                            vkcbInI64 (x * (q1 : Int)) := by
                                                        intro x q0 q1 _ hq0 _ hq1 hx
                                                        unfold vkcbInScaledQ vkcbCoordBound at hx
                                                        have m1 := vkcb_surf_prod_bound (A :=
                                                          16384 * 256) (B := 256)
                                                          (a := x) (b := (q1 : Int)) ⟨by omega,
                                                            by omega⟩ ⟨by omega, by omega⟩
                                                        unfold vkcbInI64; omega
                                                      have hq0I : BitVec.ofNat 64 (pts[kBv.toNat -
                                                        1]'(by omega)).q =
                                                          BitVec.ofInt 64 ((pts[kBv.toNat -
                                                            1]'(by omega)).q : Int) := rfl
                                                      have hq1I : BitVec.ofNat 64
                                                        (pts[kBv.toNat]'hkLt).q =
                                                          BitVec.ofInt 64 ((pts[kBv.toNat]'hkLt).q :
                                                            Int) := rfl
                                                      have hx01 :=
                                                        hProdIn _ _ _ hOkPrev.1 hOkPrev.2.1 hOkA.1
                                                          hOkA.2.1 hOkPrev.2.2.2.1
                                                      have hx10 :=
                                                        hProdIn _ _ _ hOkA.1 hOkA.2.1 hOkPrev.1
                                                          hOkPrev.2.1 hOkA.2.2.2.1
                                                      have hy01 :=
                                                        hProdIn _ _ _ hOkPrev.1 hOkPrev.2.1 hOkA.1
                                                          hOkA.2.1 hOkPrev.2.2.2.2.1
                                                      have hy10 :=
                                                        hProdIn _ _ _ hOkA.1 hOkA.2.1 hOkPrev.1
                                                          hOkPrev.2.1 hOkA.2.2.2.2.1
                                                      have hz01 :=
                                                        hProdIn _ _ _ hOkPrev.1 hOkPrev.2.1 hOkA.1
                                                          hOkA.2.1 hOkPrev.2.2.2.2.2.1
                                                      have hz10 :=
                                                        hProdIn _ _ _ hOkA.1 hOkA.2.1 hOkPrev.1
                                                          hOkPrev.2.1 hOkA.2.2.2.2.2.1
                                                      sym =>
                                                        fsteps_nogrp; ftactic =>
                                                          apply vkcb_wp_load64 lq0
                                                        fsteps_nogrp; ftactic =>
                                                          apply vkcb_wp_load64 lq1
                                                        fsteps_nogrp; ftactic =>
                                                          apply vkcb_wp_load64 lpx0
                                                        fsteps_nogrp; ftactic =>
                                                          apply vkcb_wp_load64 lpx1
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            have hxEq : (pts[kBv.toNat -
                                                              1]'(by omega)).xQ *
                                                                ((pts[kBv.toNat]'hkLt).q : Int) =
                                                                (pts[kBv.toNat]'hkLt).xQ *
                                                                  ((pts[kBv.toNat -
                                                                    1]'(by omega)).q : Int) := by
                                                              rw [hq0I, hq1I] at hc
                                                              simp only [vkcb_bv64_ofInt_mul] at hc
                                                              exact (vkcb_bv64_ofInt_eq_iff hx01
                                                                hx10).mp hc
                                                            sym =>
                                                              fsteps_nogrp; ftactic =>
                                                                apply vkcb_wp_load64 lpy0
                                                              fsteps_nogrp; ftactic =>
                                                                apply vkcb_wp_load64 lpy1
                                                              fsteps_nogrp
                                                              · ftactic =>
                                                                  have hyEq : (pts[kBv.toNat -
                                                                    1]'(by omega)).yQ *
                                                                      ((pts[kBv.toNat]'hkLt).q :
                                                                        Int) =
                                                                      (pts[kBv.toNat]'hkLt).yQ *
                                                                        ((pts[kBv.toNat -
                                                                          1]'(by omega)).q : Int) :=
                                                                            by
                                                                    rw [hq0I, hq1I] at hc
                                                                    simp only [
                                                                      vkcb_bv64_ofInt_mul] at hc
                                                                    exact (vkcb_bv64_ofInt_eq_iff
                                                                      hy01 hy10).mp hc
                                                                  sym =>
                                                                    fsteps_nogrp; ftactic =>
                                                                      apply vkcb_wp_load64 lpz0
                                                                    fsteps_nogrp; ftactic =>
                                                                      apply vkcb_wp_load64 lpz1
                                                                    fsteps_nogrp
                                                                    · ftactic =>
                                                                        have hzEq : (pts[kBv.toNat -
                                                                          1]'(by omega)).zQ *
                                                                            ((pts[kBv.toNat]'hkLt).q
                                                                              : Int) =
                                                                            (pts[kBv.toNat]'hkLt).zQ
                                                                              * ((pts[kBv.toNat -
                                                                                1]'(by omega)).q :
                                                                                  Int) := by
                                                                          rw [hq0I, hq1I] at hc
                                                                          simp only [
                                                                            vkcb_bv64_ofInt_mul
                                                                          ] at hc
                                                                          exact
                                                                            (vkcb_bv64_ofInt_eq_iff
                                                                              hz01 hz10).mp hc
                                                                        exact hF6.val fun hCert =>
                                                                          by
                                                                          have hD :=
                                                                            hCert.2.2.2.2.2.2.2.2
                                                                              (kBv.toNat - 1) (by
                                                                                omega)
                                                                          have hN : kBv.toNat - 1 +
                                                                            1 = kBv.toNat := by
                                                                              omega
                                                                          simp only [hN,
                                                                            VkcbSampleDistinct]
                                                                            at hD
                                                                          rcases hD with h | h | h
                                                                          · exact h hxEq
                                                                          · exact h hyEq
                                                                          · exact h hzEq
                                                                    · ftactic =>
                                                                        have hzNe : _ ≠ _ :=
                                                                          fun h => by
                                                                          apply hc
                                                                          rw [hq0I, hq1I]
                                                                          simp only [
                                                                            vkcb_bv64_ofInt_mul]
                                                                          exact
                                                                            (vkcb_bv64_ofInt_eq_iff
                                                                              hz01 hz10).mpr h
                                                                        exact ⟨rfl, fun _ =>
                                                                          Or.inr (Or.inr hzNe)⟩
                                                              · ftactic =>
                                                                  have hyNe : _ ≠ _ := fun h => by
                                                                    apply hc
                                                                    rw [hq0I, hq1I]
                                                                    simp only [vkcb_bv64_ofInt_mul]
                                                                    exact (vkcb_bv64_ofInt_eq_iff
                                                                      hy01 hy10).mpr h
                                                                  exact ⟨rfl, fun _ =>
                                                                    Or.inr (Or.inl hyNe)⟩
                                                        · ftactic =>
                                                            have hxNe : _ ≠ _ := fun h => by
                                                              apply hc
                                                              rw [hq0I, hq1I]
                                                              simp only [vkcb_bv64_ofInt_mul]
                                                              exact (vkcb_bv64_ofInt_eq_iff hx01
                                                                hx10).mpr h
                                                            exact ⟨rfl, fun _ => Or.inl hxNe⟩
                                                  · ftactic =>
                                                      have h0n : (0 : BitVec 64).toNat = 0 := rfl
                                                      rw [h0n] at hc; exact ⟨rfl, fun hPos =>
                                                        by omega⟩
                              · ftactic =>
                                  have hkEq : kBv.toNat = pts.length := by rw [hnPts] at hc; omega
                                  have hCert : VkcbCurveOnPairCertOk sa sb pts tolNumBv.toNat
                                    tolDenBv.toNat :=
                                    ⟨hGe2, hLeMax, hTn, hTd1, hTdM, hSaV, hSbV,
                                     fun k hk => hPreTol k (by omega) hk,
                                     fun k hk => hPreDist k (by omega) hk⟩
                                  exact hHold.val 1#64 (Or.inl rfl) ⟨fun _ => hCert, fun _ => rfl⟩

#assert_std3 vkcb_bv64_sign_of_slt
#assert_std3 vkcb_scaled_shift_ok
#assert_std3 vkcb_scaled_shift_fail
#assert_std3 vkcb_eval_surf_val_q_wp
#assert_std3 vkcb_eval_surf_sign_q_wp
#assert_std3 vkcb_surf_tol_ok_q_wp
#assert_std3 vkcb_certify_curve_on_pair_wp

end LeanQbe.T.Examples.BRep.Proofs
