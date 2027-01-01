/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Keyword Classification, Framing & Binary Search
  (`StepImportIdxWp.lean`)

100% Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for Tier B functions `11..15` of `BRep/Src/StepImport.lean`:
* `brep_stepimp_classify_geom_kw_wp` (`11`)
* `brep_stepimp_classify_kw_wp` (`12`)
* `brep_stepimp_classify_complex_wp` (`13`)
* `brep_stepimp_check_framing_wp` (`14`)
* `brep_stepimp_find_entity_wp` (`15`)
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
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Call Combinators (Tier B) -/

public theorem wp_call_stepimp_classify_geom_kw {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aKl : Arg Val i64} {bufPtr stBv klBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_classify_geom_kw" brepStepimpClassifyGeomKwSpec)
    (hBuf : StepImpBufAt bufPtr raw m) (hBnd : stBv.toNat + klBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hK : aKl.val = klBv := by rfl)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stepImpClassifyGeomKw raw stBv.toNat klBv.toNat),
        PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_classify_geom_kw" (aBuf, aSt, aKl, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = BitVec.ofNat 64 (stepImpClassifyGeomKw raw stBv.toNat klBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpClassifyGeomKwSpec, vals]; rw [hB, hS, hK]
  exact ⟨raw, hBuf, hBnd, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_classify_kw {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aKl : Arg Val i64} {bufPtr stBv klBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_classify_kw" brepStepimpClassifyKwSpec)
    (hBuf : StepImpBufAt bufPtr raw m) (hBnd : stBv.toNat + klBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hK : aKl.val = klBv := by rfl)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stepImpClassifyKw raw stBv.toNat klBv.toNat),
        PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_classify_kw" (aBuf, aSt, aKl, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = BitVec.ofNat 64 (stepImpClassifyKw raw stBv.toNat klBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpClassifyKwSpec, vals]; rw [hB, hS, hK]
  exact ⟨raw, hBuf, hBnd, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_classify_complex {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aSt aEn : Arg Val i64} {bufPtr lenBv stBv enBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_classify_complex" brepStepimpClassifyComplexSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hBnd : stBv.toNat + 2 ≤ enBv.toNat) (hEn : enBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hS : aSt.val = stBv := by rfl) (hE : aEn.val = enBv := by rfl)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stepImpClassifyComplex raw stBv.toNat enBv.toNat),
        PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_classify_complex" (aBuf, aLen, aSt, aEn, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = BitVec.ofNat 64 (stepImpClassifyComplex raw stBv.toNat enBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpClassifyComplexSpec, vals]; rw [hB, hL, hS, hE]
  exact ⟨raw, hLen, hBuf, hBnd, hEn, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_check_framing {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen : Arg Val i64} {bufPtr lenBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_check_framing" brepStepimpCheckFramingSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpCheckFraming raw), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64])
      "brep_stepimp_check_framing" (aBuf, aLen, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = stepImpOptOffBv (stepImpCheckFraming raw),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpCheckFramingSpec, vals]; rw [hB, hL]
  exact ⟨raw, hLen, hBuf, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_find_entity {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aEnts aN aEid : Arg Val i64} {entsPtr nBv eidBv : BitVec 64}
    {ents : List StepImpEntModel} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_find_entity" brepStepimpFindEntitySpec)
    (hN : nBv.toNat = ents.length) (hEnts : StepImpEntsRoAt entsPtr ents m)
    (hE : aEnts.val = entsPtr := by rfl) (hLen : aN.val = nBv := by rfl)
    (hId : aEid.val = eidBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpFindEntity ents eidBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_find_entity" (aEnts, aN, aEid, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = stepImpOptOffBv (stepImpFindEntity ents eidBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpFindEntitySpec, vals]; rw [hE, hLen, hId]
  exact ⟨ents, hN, hEnts, ⟨rfl, rfl⟩⟩

/-! ## 2. Pure Helpers for Keyword Chains, Framing & Complex Entities -/

private theorem packKwAux_lt {raw : List UInt8} {base : Nat} :
    ∀ k rem acc, k + rem ≤ 8 → acc < 2 ^ (8 * k) →
      stepImpPackKwAux raw base k rem acc < 2 ^ (8 * (k + rem))
  | _, 0, _, _, hAcc => hAcc
  | k, rem + 1, acc, hLe, hAcc =>
    by
    unfold stepImpPackKwAux
    have hByte : stepImpByteAt raw (base + k) < 256 := by
      unfold stepImpByteAt; exact (raw.getD (base + k) 0).toNat_lt
    have hOr : acc ||| (stepImpByteAt raw (base + k) <<< (k * 8)) < 2 ^ (8 * (k + 1)) := by
      have hSh : stepImpByteAt raw (base + k) <<< (k * 8) < 2 ^ (8 * (k + 1)) := by
        rw [Nat.shiftLeft_eq]
        have hP : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (k * 8) := by
          rw [show 8 * (k + 1) = 8 + k * 8 by omega, Nat.pow_add]
        rw [hP]; exact Nat.mul_lt_mul_of_pos_right hByte (Nat.pow_pos (by decide))
      have hA : acc < 2 ^ (8 * (k + 1)) :=
        Nat.lt_of_lt_of_le hAcc (Nat.pow_le_pow_right (by decide) (by omega))
      exact Nat.or_lt_two_pow hA hSh
    have hRec := packKwAux_lt (raw := raw) (base := base) (k + 1) rem _ (by omega) hOr
    simpa [show k + 1 + rem = k + (rem + 1) by omega] using hRec

public theorem stepImpPackKw_lt64 (raw : List UInt8) (st kl widx : Nat) :
    stepImpPackKw raw st kl widx < 2 ^ 64 := by
  unfold stepImpPackKw; dsimp only
  split
  · decide
  · have hRem : min 8 (kl - widx * 8) ≤ 8 := Nat.min_le_left _ _
    have h := packKwAux_lt (raw := raw) (base := st + widx * 8) 0 (min 8 (kl - widx * 8)) 0
      (by omega) (by decide)
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

public theorem stepImpClassifyGeomKw_lt64 (raw : List UInt8) (st kl : Nat) :
    stepImpClassifyGeomKw raw st kl < 2 ^ 64 := by
  unfold stepImpClassifyGeomKw; dsimp only; repeat (split <;> try decide)

public theorem stepImpClassifyKw_lt64 (raw : List UInt8) (st kl : Nat) :
    stepImpClassifyKw raw st kl < 2 ^ 64 := by
  unfold stepImpClassifyKw; dsimp only
  split
  · exact stepImpClassifyGeomKw_lt64 raw st kl
  · repeat (split <;> try decide)

private theorem bv_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h; have h1 := congrArg BitVec.toNat h
    rwa [si_bv64_ofNat_toNat ha, si_bv64_ofNat_toNat hb] at h1
  · intro h; subst h; rfl

private theorem bv_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b) : a ≠ b :=
  fun heq => h ((bv_ofNat_eq_iff ha hb).mpr heq)

private theorem wp_step_guard {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {P : Prop} {k : Tup Val [] → Expr Val Cont [i64]}
    {body : Tup Cont [[]] → Expr Val Cont [i64]}
    (hBody : ∀ (Js : Tup Cont [[]]), (¬ P → Js.1 () m) → wp Γ Q X (body Js) m)
    (hCont : ¬ P → wp Γ Q X (k ()) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) body) m :=
  fun Js ⟨hJs, _⟩ => hBody Js (fun hnp => hJs () m (hCont hnp))

private theorem bv_eq_const_to_nat {x : BitVec 64} {c : Nat} (hc : c < 2 ^ 64)
    (h : x = BitVec.ofNat 64 c) : x.toNat = c := by
  rw [h, si_bv64_ofNat_toNat hc]

private theorem si_kw_hit_nat {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 c) : a = c :=
  (bv_ofNat_eq_iff ha hc).mp h

private theorem si_kw_bv_ne {x : BitVec 64} {c : Nat}
    (hNe : x ≠ BitVec.ofNat 64 c) (hEq : x.toNat = c) (hc : c < 2 ^ 64) : False :=
  hNe (BitVec.eq_of_toNat_eq (by rw [si_bv64_ofNat_toNat hc]; exact hEq))

private theorem si_kw_miss_nat {a c : Nat}
    (hNe : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 c) (hEq : a = c) : False :=
  hNe (hEq ▸ rfl)

local macro "si_kw_hit" hq:ident "," cond:term : tactic =>
  `(tactic| (
    have hHit : $cond = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      repeat (first
        | constructor
        | exact bv_eq_const_to_nat (by decide) (by assumption)
        | exact si_kw_hit_nat (by assumption) (by decide) (by assumption))
    simp only [hHit, ↓reduceIte] at $hq:ident; exact $hq))

local macro "si_kw_miss" hJs:ident : tactic =>
  `(tactic| (
    apply $hJs; intro hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
    repeat (rcases hC with ⟨hC, _⟩)
    first
    | exact si_kw_bv_ne (by assumption) (by assumption) (by decide)
    | exact si_kw_miss_nat (by assumption) (by assumption)))

local macro "si_kw_step" hq:ident "," cond:term "," _ktag:ident : tactic =>
  `(tactic| (
    apply wp_step_guard (P := $cond = true)
    · intro Js hJs
      sym =>
        fsteps_nogrp
        · ftactic => si_kw_hit $hq, $cond
        all_goals (ftactic => si_kw_miss hJs)
    intro hMiss
    simp only [Bool.eq_false_iff.mpr hMiss, Bool.false_eq_true, ↓reduceIte] at $hq:ident))

/-! ## 3. Functions 11 & 12 (`classify_geom_kw`, `classify_kw`) -/

/-- 11. `brep_stepimp_classify_geom_kw_wp` -/
public theorem brep_stepimp_classify_geom_kw_wp (Γ : Env)
    (hPack : Γ.Has "brep_stepimp_pack_kw" brepStepimpPackKwSpec) :
    ∀ xs m Q X, brepStepimpClassifyGeomKwSpec xs m Q X →
      Func.wp Γ brep_stepimp_classify_geom_kw.body xs m Q X := by
  dsimp [brep_stepimp_classify_geom_kw]
  rintro ⟨bufPtr, stBv, klBv, ⟨⟩⟩ m Q X ⟨raw, hBuf, hBnd, hQ⟩
  unfold Func.wp brep_stepimp_classify_geom_kw_body
  apply wp_call_stepimp_pack_kw (wiBv := 0) hPack hBuf hBnd (by decide)
  apply wp_call_stepimp_pack_kw (wiBv := 1) hPack hBuf hBnd (by decide)
  apply wp_call_stepimp_pack_kw (wiBv := 2) hPack hBuf hBnd (by decide)
  apply wp_call_stepimp_pack_kw (wiBv := 3) hPack hBuf hBnd (by decide)
  dsimp only [Arg.val]
  simp only [show (0 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
    show (2 : BitVec 64).toNat = 2 from rfl, show (3 : BitVec 64).toNat = 3 from rfl]
  generalize hW0 : stepImpPackKw raw stBv.toNat klBv.toNat 0 = w0 at *
  generalize hW1 : stepImpPackKw raw stBv.toNat klBv.toNat 1 = w1 at *
  generalize hW2 : stepImpPackKw raw stBv.toNat klBv.toNat 2 = w2 at *
  generalize hW3 : stepImpPackKw raw stBv.toNat klBv.toNat 3 = w3 at *
  have hw0 : w0 < 2 ^ 64 := hW0 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 0
  have hw1 : w1 < 2 ^ 64 := hW1 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 1
  have hw2 : w2 < 2 ^ 64 := hW2 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 2
  have hw3 : w3 < 2 ^ 64 := hW3 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 3
  unfold stepImpClassifyGeomKw at hQ
  dsimp only at hQ; rw [hW0, hW1, hW2, hW3] at hQ
  si_kw_step hQ, (klBv.toNat == 15 && w0 == 0x4149534554524143 && w1 == 0x00544E494F505F4E),
    stepImpKCartesianPoint
  si_kw_step hQ, (klBv.toNat == 9 && w0 == 0x4F49544345524944 && w1 == 0x000000000000004E),
    stepImpKDirection
  si_kw_step hQ, (klBv.toNat == 6 && w0 == 0x0000524F54434556), stepImpKVector
  si_kw_step hQ, (klBv.toNat == 18 && w0 == 0x4C505F3253495841 && w1 == 0x5F544E454D454341 &&
    w2 == 0x0000000000004433), stepImpKAxis2Placement3D
  si_kw_step hQ, (klBv.toNat == 12 && w0 == 0x505F584554524556 && w1 == 0x00000000544E494F),
    stepImpKVertexPoint
  si_kw_step hQ, (klBv.toNat == 4 && w0 == 0x00000000454E494C), stepImpKLine
  si_kw_step hQ, (klBv.toNat == 6 && w0 == 0x0000454C43524943), stepImpKCircle
  si_kw_step hQ, (klBv.toNat == 7 && w0 == 0x00455350494C4C45), stepImpKEllipse
  si_kw_step hQ, (klBv.toNat == 25 && w0 == 0x454E494C50535F42 && w1 == 0x575F45565255435F &&
    w2 == 0x544F4E4B5F485449 && w3 == 0x0000000000000053), stepImpKBSplineCurve
  si_kw_step hQ, (klBv.toNat == 13 && w0 == 0x5F45434146525553 && w1 == 0x0000004556525543),
    stepImpKSurfaceCurve
  si_kw_step hQ, (klBv.toNat == 10 && w0 == 0x5255435F4D414553 && w1 == 0x0000000000004556),
    stepImpKSurfaceCurve
  si_kw_step hQ, (klBv.toNat == 14 && w0 == 0x595241444E554F42 && w1 == 0x000045565255435F),
    stepImpKSurfaceCurve
  si_kw_step hQ, (klBv.toNat == 5 && w0 == 0x000000454E414C50), stepImpKPlane
  si_kw_step hQ, (klBv.toNat == 19 && w0 == 0x4952444E494C5943 && w1 == 0x465255535F4C4143 &&
    w2 == 0x0000000000454341), stepImpKCylindricalSurface
  si_kw_step hQ, (klBv.toNat == 15 && w0 == 0x5F4C4143494E4F43 && w1 == 0x0045434146525553),
    stepImpKConicalSurface
  si_kw_step hQ, (klBv.toNat == 17 && w0 == 0x4143495245485053 && w1 == 0x4341465255535F4C &&
    w2 == 0x0000000000000045), stepImpKSphericalSurface
  si_kw_step hQ, (klBv.toNat == 16 && w0 == 0x4C4144494F524F54 && w1 == 0x454341465255535F),
    stepImpKToroidalSurface
  si_kw_step hQ, (klBv.toNat == 27 && w0 == 0x454E494C50535F42 && w1 == 0x454341465255535F &&
    w2 == 0x4E4B5F485449575F && w3 == 0x000000000053544F), stepImpKBSplineSurface
  si_kw_step hQ, (klBv.toNat == 27 && w0 == 0x5F45434146525553 && w1 == 0x41454E494C5F464F &&
    w2 == 0x5355525458455F52 && w3 == 0x00000000004E4F49), stepImpKSurfaceOther
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hHit : (klBv.toNat == 21 && w0 == 0x5F45434146525553 && w1 == 0x4C4F5645525F464F &&
          w2 == 0x0000004E4F495455) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨bv_eq_const_to_nat (by decide) (by assumption),
          si_kw_hit_nat hw0 (by decide) (by assumption)⟩,
          si_kw_hit_nat hw1 (by decide) (by assumption)⟩,
          si_kw_hit_nat hw2 (by decide) (by assumption)⟩
      simp only [hHit, ↓reduceIte] at hQ; exact hQ
    all_goals (ftactic =>
      have hMiss : ¬ (klBv.toNat == 21 && w0 == 0x5F45434146525553 && w1 == 0x4C4F5645525F464F &&
          w2 == 0x0000004E4F495455) = true := by
        intro hC; simp only [Bool.and_eq_true, beq_iff_eq] at hC
        rcases hC with ⟨⟨⟨_, _⟩, _⟩, _⟩
        first
        | exact si_kw_bv_ne (by assumption) (by assumption) (by decide)
        | exact si_kw_miss_nat (by assumption) (by assumption)
      simp only [Bool.eq_false_iff.mpr hMiss, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ)

/-- 12. `brep_stepimp_classify_kw_wp` -/
public theorem brep_stepimp_classify_kw_wp (Γ : Env)
    (hGeom : Γ.Has "brep_stepimp_classify_geom_kw" brepStepimpClassifyGeomKwSpec)
    (hPack : Γ.Has "brep_stepimp_pack_kw" brepStepimpPackKwSpec) :
    ∀ xs m Q X, brepStepimpClassifyKwSpec xs m Q X →
      Func.wp Γ brep_stepimp_classify_kw.body xs m Q X := by
  dsimp [brep_stepimp_classify_kw]
  rintro ⟨bufPtr, stBv, klBv, ⟨⟩⟩ m Q X ⟨raw, hBuf, hBnd, hQ⟩
  unfold Func.wp brep_stepimp_classify_kw_body
  apply wp_call_stepimp_classify_geom_kw hGeom hBuf hBnd
  dsimp only [Arg.val]
  have hGkLt := stepImpClassifyGeomKw_lt64 raw stBv.toNat klBv.toNat
  unfold stepImpClassifyKw at hQ; dsimp only at hQ
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNe : stepImpClassifyGeomKw raw stBv.toNat klBv.toNat ≠ 0 :=
        bv_ofNat_ne hGkLt (by decide) (by assumption)
      simpa [hNe] using hQ
    · ftactic =>
      have hEq0 : stepImpClassifyGeomKw raw stBv.toNat klBv.toNat = 0 :=
        (bv_ofNat_eq_iff hGkLt (by decide)).mp (by assumption)
      simp only [hEq0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hQ
      apply wp_call_stepimp_pack_kw (wiBv := 0) hPack hBuf hBnd (by decide)
      apply wp_call_stepimp_pack_kw (wiBv := 1) hPack hBuf hBnd (by decide)
      apply wp_call_stepimp_pack_kw (wiBv := 2) hPack hBuf hBnd (by decide)
      apply wp_call_stepimp_pack_kw (wiBv := 3) hPack hBuf hBnd (by decide)
      apply wp_call_stepimp_pack_kw (wiBv := 4) hPack hBuf hBnd (by decide)
      apply wp_call_stepimp_pack_kw (wiBv := 5) hPack hBuf hBnd (by decide)
      dsimp only [Arg.val]
      simp only [show (0 : BitVec 64).toNat = 0 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
        show (2 : BitVec 64).toNat = 2 from rfl, show (3 : BitVec 64).toNat = 3 from rfl,
        show (4 : BitVec 64).toNat = 4 from rfl, show (5 : BitVec 64).toNat = 5 from rfl]
      generalize hW0 : stepImpPackKw raw stBv.toNat klBv.toNat 0 = w0 at *
      generalize hW1 : stepImpPackKw raw stBv.toNat klBv.toNat 1 = w1 at *
      generalize hW2 : stepImpPackKw raw stBv.toNat klBv.toNat 2 = w2 at *
      generalize hW3 : stepImpPackKw raw stBv.toNat klBv.toNat 3 = w3 at *
      generalize hW4 : stepImpPackKw raw stBv.toNat klBv.toNat 4 = w4 at *
      generalize hW5 : stepImpPackKw raw stBv.toNat klBv.toNat 5 = w5 at *
      have hw0 : w0 < 2 ^ 64 := hW0 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 0
      have hw1 : w1 < 2 ^ 64 := hW1 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 1
      have hw2 : w2 < 2 ^ 64 := hW2 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 2
      have hw3 : w3 < 2 ^ 64 := hW3 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 3
      have hw4 : w4 < 2 ^ 64 := hW4 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 4
      have hw5 : w5 < 2 ^ 64 := hW5 ▸ stepImpPackKw_lt64 raw stBv.toNat klBv.toNat 5
      si_kw_step hQ, (klBv.toNat == 10 && w0 == 0x5255435F45474445 && w1 == 0x0000000000004556),
        stepImpKEdgeCurve
      si_kw_step hQ, (klBv.toNat == 13 && w0 == 0x4445544E4549524F && w1 == 0x000000454744455F),
        stepImpKOrientedEdge
      si_kw_step hQ, (klBv.toNat == 9 && w0 == 0x4F4F4C5F45474445 && w1 == 0x0000000000000050),
        stepImpKEdgeLoop
      si_kw_step hQ, (klBv.toNat == 16 && w0 == 0x54554F5F45434146 && w1 == 0x444E554F425F5245),
        stepImpKFaceOuterBound
      si_kw_step hQ, (klBv.toNat == 10 && w0 == 0x554F425F45434146 && w1 == 0x000000000000444E),
        stepImpKFaceBound
      si_kw_step hQ, (klBv.toNat == 13 && w0 == 0x4445434E41564441 && w1 == 0x000000454341465F),
        stepImpKAdvancedFace
      si_kw_step hQ, (klBv.toNat == 12 && w0 == 0x535F4445534F4C43 && w1 == 0x000000004C4C4548),
        stepImpKClosedShell
      si_kw_step hQ, (klBv.toNat == 21 && w0 == 0x4445544E4549524F && w1 == 0x5F4445534F4C435F &&
        w2 == 0x0000004C4C454853), stepImpKOrientedClosedShell
      si_kw_step hQ, (klBv.toNat == 10 && w0 == 0x4548535F4E45504F && w1 == 0x0000000000004C4C),
        stepImpKOpenShell
      si_kw_step hQ, (klBv.toNat == 19 && w0 == 0x444C4F46494E414D && w1 == 0x425F44494C4F535F &&
        w2 == 0x0000000000504552), stepImpKManifoldSolidBrep
      si_kw_step hQ, (klBv.toNat == 15 && w0 == 0x5449575F50455242 && w1 == 0x005344494F565F48),
        stepImpKBrepWithVoids
      si_kw_step hQ, (klBv.toNat == 27 && w0 == 0x4645445F4D455449 && w1 == 0x4152545F44454E49 &&
        w2 == 0x54414D524F46534E && w3 == 0x00000000004E4F49), stepImpKItemDefinedXform
      si_kw_step hQ, (klBv.toNat == 30 && w0 == 0x5353415F5458454E && w1 == 0x53555F594C424D45 &&
        w2 == 0x5543434F5F454741 && w3 == 0x000045434E455252), stepImpKNauo
      si_kw_step hQ, (klBv.toNat == 47 && w0 == 0x4E45534552504552 && w1 == 0x525F4E4F49544154 &&
        w2 == 0x534E4F4954414C45 && w3 == 0x485449575F504948 && w4 == 0x4F46534E4152545F &&
        w5 == 0x004E4F4954414D52), stepImpKRepRelXform
      si_kw_step hQ, (klBv.toNat == 18 && w0 == 0x5F544355444F5250 && w1 == 0x4954494E49464544 &&
        w2 == 0x0000000000004E4F), stepImpKProductDefinition
      si_kw_step hQ, (klBv.toNat == 11 && w0 == 0x495F44454C595453 && w1 == 0x00000000004D4554),
        stepImpKStyledItem
      si_kw_step hQ, (klBv.toNat == 10 && w0 == 0x525F52554F4C4F43 && w1 == 0x0000000000004247),
        stepImpKColourRgb
      sym => fsteps_nogrp

/-! ## 4. Function 13 (`classify_complex`) -/

private theorem skipWs_bounds_idx {raw : List UInt8} {pos q : Nat}
    (hLe : pos ≤ raw.length) (h : stepImpSkipWs raw pos = some q) :
    pos ≤ q ∧ q ≤ raw.length := by
  have aux : ∀ fuel p, p ≤ raw.length → stepImpSkipWsFuel raw fuel p = some q →
      p ≤ q ∧ q ≤ raw.length := by
    intro fuel; induction fuel with
    | zero => intro p hP hE; simp [stepImpSkipWsFuel] at hE; omega
    | succ f ih =>
      intro p hP hE; unfold stepImpSkipWsFuel at hE; dsimp only at hE
      split at hE
      · split at hE
        · have hR := ih (p + 1) (by omega) hE; omega
        · split at hE
          · cases hC : stepImpSkipCmtFuel raw (raw.length - (p + 2)) (p + 2) with
            | none => rw [hC] at hE; cases hE
            | some pc' =>
              rw [hC] at hE; dsimp only at hE
              have hCmt : ∀ cf pc, stepImpSkipCmtFuel raw cf pc = some pc' →
                  pc + 2 ≤ pc' ∧ pc' ≤ raw.length := by
                intro cf; induction cf with
                | zero => intro _ hc; cases hc
                | succ cf' ihc =>
                  intro pc hc; unfold stepImpSkipCmtFuel at hc
                  split at hc
                  · split at hc
                    · injection hc with hEq; omega
                    · have := ihc (pc + 1) hc; omega
                  · cases hc
              have h1 := hCmt _ _ hC
              have h2 := ih pc' h1.2 hE; omega
          · injection hE with hEq; omega
      · injection hE with hEq; omega
  exact aux (raw.length - pos) pos hLe h

private theorem kwEnd_bounds {raw : List UInt8} {pos q : Nat}
    (h : stepImpKwEnd raw pos = some q) :
    pos < q ∧ q ≤ raw.length := by
  unfold stepImpKwEnd at h; dsimp only at h
  split at h
  · split at h
    · injection h with hEq
      have aux : ∀ f p, p ≤ raw.length → p ≤ stepImpKwEndFuel raw f p ∧
          stepImpKwEndFuel raw f p ≤ raw.length := by
        intro f; induction f with
        | zero => intro p hp; exact ⟨Nat.le_refl _, hp⟩
        | succ f' ih =>
          intro p hp; unfold stepImpKwEndFuel; dsimp only
          split
          · split
            · have := ih (p + 1) (by omega); omega
            · exact ⟨Nat.le_refl _, hp⟩
          · exact ⟨Nat.le_refl _, hp⟩
      have := aux (raw.length - (pos + 1)) (pos + 1) (by omega); omega
    · cases h
  · cases h

private theorem skipStr_bounds_idx {raw : List UInt8} {pos q : Nat}
    (h : stepImpSkipStr raw pos = some q) : pos < q ∧ q ≤ raw.length := by
  unfold stepImpSkipStr at h
  split at h
  · rename_i hC
    have aux : ∀ f p, p ≤ raw.length → stepImpSkipStrFuel raw f p = some q →
        p < q ∧ q ≤ raw.length := by
      intro f; induction f with
      | zero => intro _ _ hc; cases hc
      | succ f' ih =>
        intro p hp hc; unfold stepImpSkipStrFuel at hc
        split at hc
        · split at hc
          · split at hc
            · rename_i h2; have := ih (p + 2) (by simp at h2; omega) hc; omega
            · injection hc with hEq; omega
          · have := ih (p + 1) (by omega) hc; omega
        · cases hc
    have := aux (raw.length - (pos + 1)) (pos + 1) (by simp at hC; omega) h; omega
  · cases h

private theorem skipParens_bounds_idx {raw : List UInt8} {pos q : Nat}
    (h : stepImpSkipParens raw pos = some q) :
    pos + 2 ≤ q ∧ q ≤ raw.length := by
  unfold stepImpSkipParens at h
  split at h
  · rename_i hC
    have hLt : pos < raw.length := by simp at hC; omega
    have aux : ∀ f p d, p ≤ raw.length → d ≥ 1 →
        stepImpSkipParensFuel raw f p d = some q → p + 1 ≤ q ∧ q ≤ raw.length := by
      intro f; induction f with
      | zero => intro _ _ _ _ hc; cases hc
      | succ f' ih =>
        intro p d hp hd hc; unfold stepImpSkipParensFuel at hc; dsimp only at hc
        split at hc
        · rename_i hd0; simp at hd0; omega
        · split at hc
          · split at hc
            · cases hS : stepImpSkipStr raw p with
              | none => rw [hS] at hc; cases hc
              | some p' =>
                rw [hS] at hc; dsimp only at hc
                have hs := skipStr_bounds_idx hS; have hr := ih p' d hs.2 hd hc; omega
            · split at hc
              · cases hW : stepImpSkipWs raw p with
                | none => rw [hW] at hc; cases hc
                | some p' =>
                  rw [hW] at hc; dsimp only at hc
                  have hw := skipWs_bounds_idx hp hW; have hr := ih p' d hw.2 hd hc; omega
              · split at hc
                · have hr := ih (p + 1) (d + 1) (by omega) (by omega) hc; omega
                · split at hc
                  · split at hc
                    · injection hc with hEq; omega
                    · rename_i hDne
                      have hNe1 : d ≠ 1 := fun h1 => hDne (by simp [h1])
                      have hr := ih (p + 1) (d - 1) (by omega) (by omega) hc; omega
                  · have hr := ih (p + 1) d (by omega) hd hc; omega
          · cases hc
    have := aux (raw.length - (pos + 1) + 1) (pos + 1) 1 (by omega) (by omega) h; omega
  · cases h

private theorem classifyComplexFuel_add {raw : List UInt8} {lim : Nat} (hLimLe : lim ≤ raw.length) :
    ∀ fuel extra pos kind, lim - pos ≤ fuel →
      stepImpClassifyComplexFuel raw lim (fuel + extra) pos kind =
        stepImpClassifyComplexFuel raw lim fuel pos kind
  | 0, extra, pos, kind, hLe =>
    by
    have hGe : ¬ (pos < lim) := by omega
    cases extra with
    | zero => rfl
    | succ e' => unfold stepImpClassifyComplexFuel; simp [hGe]
  | fuel + 1, extra, pos, kind, hLe =>
    by
    rw [Nat.succ_add]
    conv => lhs; unfold stepImpClassifyComplexFuel
    conv => rhs; unfold stepImpClassifyComplexFuel
    dsimp only
    split
    · rename_i hPosLt
      cases hW : stepImpSkipWs raw pos with
      | none => rfl
      | some p =>
        dsimp only; split
        · rfl
        · rename_i hPLt
          cases hKw : stepImpKwEnd raw p with
          | none => rfl
          | some kwEn =>
            dsimp only; split
            · rfl
            · rename_i hKwLe
              cases hW2 : stepImpSkipWs raw kwEn with
              | none => rfl
              | some ap =>
                dsimp only; split
                · rfl
                · cases hP : stepImpSkipParens raw ap with
                  | none => rfl
                  | some apEn =>
                    dsimp only; split
                    · rfl
                    · have h1 := skipWs_bounds_idx (by omega) hW
                      have h2 := kwEnd_bounds hKw
                      have h3 := skipWs_bounds_idx (by omega) hW2
                      have h4 := skipParens_bounds_idx hP
                      exact classifyComplexFuel_add hLimLe fuel extra apEn _ (by omega)
    · rfl

/-- 13. `brep_stepimp_classify_complex_wp` -/
public theorem brep_stepimp_classify_complex_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hKwEnd : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec)
    (hClsKw : Γ.Has "brep_stepimp_classify_kw" brepStepimpClassifyKwSpec)
    (hPack : Γ.Has "brep_stepimp_pack_kw" brepStepimpPackKwSpec)
    (hSkipPar : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec) :
    ∀ xs m Q X, brepStepimpClassifyComplexSpec xs m Q X →
      Func.wp Γ brep_stepimp_classify_complex.body xs m Q X := by
  dsimp [brep_stepimp_classify_complex]
  rintro ⟨bufPtr, lenBv, stBv, enBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hBnd, hEn, hQ⟩
  have hMax := hBuf.1; have hLt64 := si_maxLen_lt
  have hSt1 := si_bv64_add1 (x := stBv) (by omega)
  have hLim : (enBv - 1).toNat = enBv.toNat - 1 := by c0_grind
  unfold Func.wp brep_stepimp_classify_complex_body
  sym => fsteps_nogrp; ftactic =>
      floop_inv
        (inv := fun (p, kd, dn, ()) ml =>
          ml = m ∧ (dn = 0 → p.toNat ≤ raw.length) ∧ (dn = 0 ∨ dn = 1) ∧
          (dn = 0 → stepImpClassifyComplex raw stBv.toNat enBv.toNat =
            stepImpClassifyComplexFuel raw (enBv.toNat - 1) (enBv.toNat - 1 - p.toNat + 1)
              p.toNat kd.toNat) ∧
          (dn = 1 → stepImpClassifyComplex raw stBv.toNat enBv.toNat = kd.toNat))
        (μ := fun (p, _, dn, ()) => if dn = 0 then (enBv.toNat - p.toNat) * 2 + 1 else 0)
      · fjump
        refine ⟨rfl, fun _ => by rw [hSt1]; omega, Or.inl rfl, fun _ => ?_,
          fun h => absurd h (by decide)⟩
        unfold stepImpClassifyComplex; rw [hSt1]
        have hF : enBv.toNat - stBv.toNat = (enBv.toNat - 1 - (stBv.toNat + 1) + 1) + 1 := by omega
        rw [hF]; exact classifyComplexFuel_add (by omega) _ 1 _ _ (by omega)
      · rename_i hM hPLe hDn hE0 hE1
        sym =>
          fsteps
          · ftactic =>
            have hPLt : p.toNat < enBv.toNat - 1 := by rw [← hLim]; c0_grind
            have hd0 : dn = 0 := by assumption
            have hPLe0 := hPLe hd0
            have hPne := si_bv64_ne_err hPLe0 hMax
            apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr hPLe0)
            dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]
            cases hW : stepImpSkipWs raw p.toNat with
            | none =>
              simp only [stepImpOptOffBv, stepImpErr]
              sym =>
                fsteps
                · ftactic => rw [hd0]; change 0 < (enBv.toNat - p.toNat) * 2 + 1; omega
                · ftactic =>
                  refine ⟨rfl, fun h => absurd h (by decide), Or.inr rfl,
                    fun h => absurd h (by decide), fun _ => ?_⟩
                  rw [hE0 hd0]; unfold stepImpClassifyComplexFuel; simp [hPLt, hW]
            | some p1 =>
              simp only [stepImpOptOffBv]
              have hP1b := skipWs_bounds_idx hPLe0 hW
              have hP1ne := si_bv64_ofNat_ne_err hP1b.2 hMax
              have hP1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
              sym =>
                fsteps
                all_goals (ftactic =>
                  first
                  | (exfalso; exact hP1ne (by simpa [stepImpErr] using (by assumption)))
                  | (rw [hd0]; change 0 < (enBv.toNat - p.toNat) * 2 + 1; omega)
                  | (have hGe : p1 ≥ enBv.toNat - 1 := by rw [← hLim, ← hP1nat]; c0_grind
                     refine ⟨rfl, fun h => absurd h (by decide), Or.inr rfl,
                       fun h => absurd h (by decide), fun _ => ?_⟩
                     rw [hE0 hd0]; unfold stepImpClassifyComplexFuel; simp [hPLt, hW, hGe])
                  | (have hP1lt : p1 < enBv.toNat - 1 := by rw [← hLim, ← hP1nat]; c0_grind
                     apply wp_call_stepimp_kw_end hKwEnd hLen hBuf (posBv := BitVec.ofNat 64 p1)
                     dsimp only [Arg.val]; rw [hP1nat]
                     cases hKw : stepImpKwEnd raw p1 with
                     | none =>
                       simp only [stepImpOptOffBv, stepImpErr]
                       sym => fsteps; ftactic =>
                           have hNone : stepImpClassifyComplex raw stBv.toNat enBv.toNat =
                               stepImpKNone := by
                             rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                             simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw]
                           simpa [hNone, stepImpKNone] using hQ
                     | some kwEn =>
                       simp only [stepImpOptOffBv]
                       have hKwb := kwEnd_bounds hKw
                       have hKwNe := si_bv64_ofNat_ne_err hKwb.2 hMax
                       have hKwNat := si_bv64_ofNat_toNat (n := kwEn) (by omega)
                       sym =>
                         fsteps
                         all_goals (ftactic =>
                           first
                           | (exfalso; exact hKwNe (by simpa [stepImpErr] using (by assumption)))
                           | (have hGt : kwEn > enBv.toNat - 1 := by rw [← hLim, ← hKwNat]; c0_grind
                              have hNone : stepImpClassifyComplex raw stBv.toNat enBv.toNat =
                                  stepImpKNone := by
                                rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                                simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw, hGt]
                              simpa [hNone, stepImpKNone] using hQ)
                           | (
                           have hKwLe : kwEn ≤ enBv.toNat - 1 := by rw [← hLim, ← hKwNat]; c0_grind
                           have hKlNat : (BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1).toNat =
                               kwEn - p1 := by
                             rw [BitVec.toNat_sub_of_le
                               (BitVec.le_def.mpr (by rw [hP1nat, hKwNat]; omega)),
                               hP1nat, hKwNat]
                           have hBnd1 : p1 + (kwEn - p1) ≤ raw.length := by omega
                           apply wp_call_stepimp_classify_kw hClsKw hBuf
                             (stBv := BitVec.ofNat 64 p1)
                             (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                             (by rw [hP1nat, hKlNat]; exact hBnd1)
                           dsimp only [Arg.val]; rw [hP1nat, hKlNat]
                           let ck := stepImpClassifyKw raw p1 (kwEn - p1)
                           have hCkLt := stepImpClassifyKw_lt64 raw p1 (kwEn - p1)
                           let kd' : Nat :=
                             if ck == stepImpKBSplineCurve || ck == stepImpKBSplineSurface ||
                                ck == stepImpKRepRelXform then ck
                             else if kwEn - p1 == 14 &&
                                     stepImpPackKw raw p1 (kwEn - p1) 0 == 0x454E494C50535F42 &&
                                     stepImpPackKw raw p1 (kwEn - p1) 1 == 0x000045565255435F then
                               if kd.toNat == stepImpKOther then stepImpKBSplineCurve else kd.toNat
                             else if kwEn - p1 == 16 &&
                                     stepImpPackKw raw p1 (kwEn - p1) 0 == 0x454E494C50535F42 &&
                                     stepImpPackKw raw p1 (kwEn - p1) 1 == 0x454341465255535F then
                               if kd.toNat == stepImpKOther then stepImpKBSplineSurface else
                                 kd.toNat
                             else kd.toNat
                           apply wp_join_group (ts := [i64])
                             (P := fun (kdBv', ()) ml1 => ml1 = m ∧ kdBv'.toNat = kd')
                           · rintro _ ⟨kdBv', ⟨⟩⟩ ml1 ⟨hml1, hKd'⟩; rw [hml1]
                             apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf
                               (Or.inr (by rw [hKwNat]; exact hKwb.2))
                             dsimp only [Arg.val]; simp only [hKwNe, ↓reduceIte]; rw [hKwNat]
                             cases hW2 : stepImpSkipWs raw kwEn with
                             | none =>
                               simp only [stepImpOptOffBv, stepImpErr]
                               sym => fsteps; ftactic =>
                                   have hNone : stepImpClassifyComplex raw stBv.toNat enBv.toNat =
                                       stepImpKNone := by
                                     rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                                     simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                       show ¬ (kwEn > enBv.toNat - 1) by omega, hW2]
                                   simpa [hNone, stepImpKNone] using hQ
                             | some ap =>
                               simp only [stepImpOptOffBv]
                               have hApb := skipWs_bounds_idx hKwb.2 hW2
                               have hApNe := si_bv64_ofNat_ne_err hApb.2 hMax
                               have hApNat := si_bv64_ofNat_toNat (n := ap) (by omega)
                               sym =>
                                 fsteps
                                 all_goals (ftactic =>
                                   first
                                   | (exfalso; exact hApNe
                                       (by simpa [stepImpErr] using (by assumption)))
                                   | (have hGe : ap ≥ enBv.toNat -
                                       1 := by rw [← hLim, ← hApNat]; c0_grind
                                      have hNone : stepImpClassifyComplex raw stBv.toNat enBv.toNat
                                        = stepImpKNone := by
                                        rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                                        simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                          show ¬ (kwEn > enBv.toNat - 1) by omega, hW2, hGe]
                                      simpa [hNone, stepImpKNone] using hQ)
                                   | (
                                   have hApLt : ap < enBv.toNat - 1 := by
                                     rw [← hLim, ← hApNat]; c0_grind
                                   apply wp_load_buf_byte hBuf (by rw [hApNat]; omega)
                                   sym =>
                                     fsteps
                                     · ftactic =>
                                       have hNe40 : stepImpByteAt raw ap ≠ 40 := by
                                         intro heq
                                         apply (by assumption : ¬ BitVec.setWidth 64 _ = 40)
                                         apply BitVec.eq_of_toNat_eq
                                         rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)]
                                         exact heq
                                       have hNone : stepImpClassifyComplex raw stBv.toNat enBv.toNat
                                         = stepImpKNone := by
                                         rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                                         simp [hPLt, hW, show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                           show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                           show ¬ (ap ≥ enBv.toNat - 1) by omega, hNe40]
                                       simpa [hNone, stepImpKNone] using hQ
                                     · ftactic =>
                                       have h40 : stepImpByteAt raw ap = 40 := by
                                         have h := congrArg BitVec.toNat
                                           (by assumption : BitVec.setWidth 64 _ = 40)
                                         rw [si_bv64_byte_load, Nat.mod_eq_of_lt (by omega)] at h
                                         exact h
                                       apply wp_call_stepimp_skip_parens hSkipPar hLen hBuf
                                         (posBv := BitVec.ofNat 64 ap)
                                       dsimp only [Arg.val]; rw [hApNat]
                                       cases hP : stepImpSkipParens raw ap with
                                       | none =>
                                         simp only [stepImpOptOffBv, stepImpErr]
                                         sym => fsteps; ftactic =>
                                             have hNone : stepImpClassifyComplex raw stBv.toNat
                                               enBv.toNat = stepImpKNone := by
                                               rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                                               simp [hPLt, hW,
                                                 show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                                 show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                                 show ¬ (ap ≥ enBv.toNat - 1) by omega, h40, hP]
                                             simpa [hNone, stepImpKNone] using hQ
                                       | some apEn =>
                                         simp only [stepImpOptOffBv]
                                         have hApEnb := skipParens_bounds_idx hP
                                         have hApEnNe := si_bv64_ofNat_ne_err hApEnb.2 hMax
                                         have hApEnNat := si_bv64_ofNat_toNat (n := apEn) (by omega)
                                         sym =>
                                           fsteps
                                           all_goals (ftactic =>
                                             first
                                             | (exfalso; exact hApEnNe
                                                 (by simpa [stepImpErr] using (by assumption)))
                                             | (have hGt : apEn > enBv.toNat - 1 := by
                                                  rw [← hLim, ← hApEnNat]; c0_grind
                                                have hNone : stepImpClassifyComplex raw stBv.toNat
                                                  enBv.toNat = stepImpKNone := by
                                                  rw [hE0 hd0]; unfold stepImpClassifyComplexFuel
                                                  simp [hPLt, hW,
                                                    show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                                    show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                                    show ¬ (ap ≥ enBv.toNat - 1) by omega, h40, hP,
                                                      hGt]
                                                simpa [hNone, stepImpKNone] using hQ)
                                             | (rw [hApEnNat, hd0]; simp; omega)
                                             | (have hApEnLe : apEn ≤ enBv.toNat - 1 := by
                                                  rw [← hLim, ← hApEnNat]; c0_grind
                                                refine ⟨rfl,
                                                  fun _ => by rw [hApEnNat]; exact hApEnb.2,
                                                  Or.inl hd0, fun _ => ?_,
                                                  fun h => absurd (hd0.symm.trans h) (by decide)⟩
                                                rw [hE0 hd0]
                                                conv =>
                                                  lhs; unfold stepImpClassifyComplexFuel
                                                simp only [hPLt, ↓reduceIte, hW,
                                                  show ¬ (p1 ≥ enBv.toNat - 1) by omega, hKw,
                                                  show ¬ (kwEn > enBv.toNat - 1) by omega, hW2,
                                                  show ¬ (ap ≥ enBv.toNat - 1) by omega, h40,
                                                  bne_self_eq_false, Bool.or_false,
                                                  hP, show ¬ (apEn > enBv.toNat - 1) by omega,
                                                    hApEnNat, hKd']
                                                have hF : enBv.toNat - 1 - p.toNat =
                                                    (enBv.toNat - 1 - apEn + 1) +
                                                      (apEn - p.toNat - 1) := by
                                                  omega
                                                rw [hF]
                                                exact classifyComplexFuel_add (by omega) _ _ _ _
                                                  (by omega)))))
                           · intro Jkd hJkd
                             -- Update `kind` for B_SPLINE_CURVE / B_SPLINE_SURFACE / REP_REL_XFORM
                             sym =>
                               fsteps_nogrp
                               · ftactic =>
                                 have h := (bv_ofNat_eq_iff hCkLt (b :=
                                   stepImpKBSplineCurve) (by decide)).mp (by assumption)
                                 have hHit : (ck == stepImpKBSplineCurve ||
                                   ck == stepImpKBSplineSurface ||
                                     ck == stepImpKRepRelXform) = true := by
                                       dsimp only [ck]; rw [h]; rfl
                                 refine ⟨rfl, ?_⟩; change (BitVec.ofNat 64 ck).toNat = kd'
                                 rw [si_bv64_ofNat_toNat hCkLt]; dsimp only [kd']
                                 simp only [hHit, ↓reduceIte]; rfl
                               · ftactic =>
                                 have h := (bv_ofNat_eq_iff hCkLt (b :=
                                   stepImpKBSplineSurface) (by decide)).mp (by assumption)
                                 have hHit : (ck == stepImpKBSplineCurve ||
                                   ck == stepImpKBSplineSurface ||
                                     ck == stepImpKRepRelXform) = true := by
                                       dsimp only [ck]; rw [h]; rfl
                                 refine ⟨rfl, ?_⟩; change (BitVec.ofNat 64 ck).toNat = kd'
                                 rw [si_bv64_ofNat_toNat hCkLt]; dsimp only [kd']
                                 simp only [hHit, ↓reduceIte]; rfl
                               · ftactic =>
                                 have h := (bv_ofNat_eq_iff hCkLt (b :=
                                   stepImpKRepRelXform) (by decide)).mp (by assumption)
                                 have hHit : (ck == stepImpKBSplineCurve ||
                                   ck == stepImpKBSplineSurface ||
                                     ck == stepImpKRepRelXform) = true := by
                                       dsimp only [ck]; rw [h]; rfl
                                 refine ⟨rfl, ?_⟩; change (BitVec.ofNat 64 ck).toNat = kd'
                                 rw [si_bv64_ofNat_toNat hCkLt]; dsimp only [kd']
                                 simp only [hHit, ↓reduceIte]; rfl
                               · ftactic =>
                                 have hCne1 := bv_ofNat_ne hCkLt (b :=
                                     stepImpKBSplineCurve) (by decide) (by assumption)
                                 have hCne2 := bv_ofNat_ne hCkLt (b :=
                                     stepImpKBSplineSurface) (by decide) (by assumption)
                                 have hCne3 := bv_ofNat_ne hCkLt (b :=
                                     stepImpKRepRelXform) (by decide) (by assumption)
                                 have hCkF : (ck == stepImpKBSplineCurve ||
                                     ck == stepImpKBSplineSurface ||
                                     ck == stepImpKRepRelXform) = false := by
                                   dsimp only [ck]
                                   rw [beq_eq_false_iff_ne.mpr hCne1, beq_eq_false_iff_ne.mpr hCne2,
                                     beq_eq_false_iff_ne.mpr hCne3]; rfl
                                 apply wp_join_group (ts := [i64])
                                   (P := fun (kdBv', ()) ml1 => ml1 = m ∧ kdBv'.toNat = kd')
                                 · rintro _ ⟨kdBv', ⟨⟩⟩ ml1 hOk; exact hJkd (kdBv', ()) ml1 hOk
                                 · intro Jkd2 hJkd2
                                   apply wp_join_group (ts := [])
                                     (P := fun () ml => ml = m ∧ (kwEn - p1 == 14 &&
                                        stepImpPackKw raw p1 (kwEn - p1) 0 == 0x454E494C50535F42 &&
                                        stepImpPackKw raw p1 (kwEn - p1) 1 == 0x000045565255435F) =
                                          false)
                                   · rintro _ ⟨⟩ ml ⟨hml, hNot14⟩; rw [hml]
                                     apply wp_join_group (ts := [i64])
                                       (P := fun (kdBv', ()) ml1 => ml1 = m ∧ kdBv'.toNat = kd')
                                     · rintro _ ⟨kdBv', ⟨⟩⟩ ml1 hOk; exact hJkd2 (kdBv', ()) ml1 hOk
                                     · intro Jkd3 hJkd3
                                       sym =>
                                         fsteps_nogrp
                                         · ftactic =>
                                           have hKl16 : kwEn - p1 = 16 := by rw [← hKlNat]; c0_grind
                                           apply wp_call_stepimp_pack_kw
                                             (stBv := BitVec.ofNat 64 p1)
                                             (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                             (wiBv := 0) hPack hBuf
                                             (by rw [hP1nat, hKlNat]; exact hBnd1) (by decide)
                                           dsimp only [Arg.val]; rw [hP1nat, hKlNat]
                                           simp only [show (0 : BitVec 64).toNat = 0 from rfl]
                                           sym =>
                                             fsteps_nogrp
                                             · ftactic =>
                                               have hW0e :=
                                                 (bv_ofNat_eq_iff (stepImpPackKw_lt64 raw p1 (kwEn -
                                                   p1) 0) (b := 0x454E494C50535F42) (by decide)).mp
                                                       (by assumption)
                                               apply wp_call_stepimp_pack_kw
                                                 (stBv := BitVec.ofNat 64 p1)
                                                 (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                                 (wiBv := 1) hPack hBuf
                                                 (by rw [hP1nat, hKlNat]; exact hBnd1) (by decide)
                                               dsimp only [Arg.val]; rw [hP1nat, hKlNat]
                                               simp only [show (1 : BitVec 64).toNat = 1 from rfl]
                                               sym =>
                                                 fsteps
                                                 · ftactic =>
                                                   have hW1e := (bv_ofNat_eq_iff
                                                       (stepImpPackKw_lt64 raw p1 (kwEn -
                                                         p1) 1) (b :=
                                                           0x454341465255535F) (by decide)).mp
                                                             (by assumption)
                                                   have hKo : kd.toNat = stepImpKOther := by
                                                     unfold stepImpKOther; c0_grind
                                                   refine ⟨rfl, ?_⟩; dsimp only [kd']
                                                   rw [hCkF, hNot14, hW0e, hW1e, hKl16, hKo]; rfl
                                                 · ftactic =>
                                                   have hW1e := (bv_ofNat_eq_iff
                                                       (stepImpPackKw_lt64 raw p1 (kwEn -
                                                         p1) 1) (b :=
                                                           0x454341465255535F) (by decide)).mp
                                                             (by assumption)
                                                   have hKo : kd.toNat ≠ stepImpKOther := by
                                                     unfold stepImpKOther; c0_grind
                                                   refine ⟨rfl, ?_⟩; dsimp only [kd']
                                                   rw [hCkF, hNot14, hW0e, hW1e, hKl16,
                                                     beq_eq_false_iff_ne.mpr hKo]; rfl
                                                 · ftactic =>
                                                   have hW1ne :=
                                                     bv_ofNat_ne (stepImpPackKw_lt64 raw p1 (kwEn -
                                                       p1) 1) (b := 0x454341465255535F) (by decide)
                                                           (by assumption)
                                                   refine ⟨rfl, ?_⟩; dsimp only [kd']
                                                   rw [hCkF, hNot14, beq_eq_false_iff_ne.mpr hW1ne]
                                                   simp
                                             · ftactic =>
                                               have hW0ne :=
                                                 bv_ofNat_ne (stepImpPackKw_lt64 raw p1 (kwEn -
                                                   p1) 0) (b :=
                                                     0x454E494C50535F42) (by decide) (by assumption)
                                               refine ⟨rfl, ?_⟩; dsimp only [kd']
                                               rw [hCkF, hNot14, beq_eq_false_iff_ne.mpr hW0ne]
                                               simp
                                         · ftactic =>
                                           have hKlNe16 : kwEn - p1 ≠ 16 := by
                                             rw [← hKlNat]; c0_grind
                                           refine ⟨rfl, ?_⟩; dsimp only [kd']
                                           rw [hCkF, hNot14, beq_eq_false_iff_ne.mpr hKlNe16]; rfl
                                   · intro J16 hJ16
                                     sym =>
                                       fsteps_nogrp
                                       · ftactic =>
                                         have hKl14 : kwEn - p1 = 14 := by rw [← hKlNat]; c0_grind
                                         apply wp_call_stepimp_pack_kw
                                           (stBv := BitVec.ofNat 64 p1)
                                           (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                           (wiBv := 0) hPack hBuf
                                           (by rw [hP1nat, hKlNat]; exact hBnd1) (by decide)
                                         dsimp only [Arg.val]; rw [hP1nat, hKlNat]
                                         simp only [show (0 : BitVec 64).toNat = 0 from rfl]
                                         sym =>
                                           fsteps_nogrp
                                           · ftactic =>
                                             have hW0e :=
                                               (bv_ofNat_eq_iff (stepImpPackKw_lt64 raw p1 (kwEn -
                                                 p1) 0) (b := 0x454E494C50535F42) (by decide)).mp
                                                     (by assumption)
                                             apply wp_call_stepimp_pack_kw
                                               (stBv := BitVec.ofNat 64 p1)
                                               (klBv := BitVec.ofNat 64 kwEn - BitVec.ofNat 64 p1)
                                               (wiBv := 1) hPack hBuf
                                               (by rw [hP1nat, hKlNat]; exact hBnd1) (by decide)
                                             dsimp only [Arg.val]; rw [hP1nat, hKlNat]
                                             simp only [show (1 : BitVec 64).toNat = 1 from rfl]
                                             sym =>
                                               fsteps
                                               · ftactic =>
                                                 have hW1e := (bv_ofNat_eq_iff
                                                     (stepImpPackKw_lt64 raw p1 (kwEn - p1) 1) (b :=
                                                       0x000045565255435F) (by decide)).mp
                                                         (by assumption)
                                                 have hKo : kd.toNat = stepImpKOther := by
                                                   unfold stepImpKOther; c0_grind
                                                 refine ⟨rfl, ?_⟩; dsimp only [kd']
                                                 rw [hCkF, hW0e, hW1e, hKl14, hKo]; rfl
                                               · ftactic =>
                                                 have hW1e := (bv_ofNat_eq_iff
                                                     (stepImpPackKw_lt64 raw p1 (kwEn - p1) 1) (b :=
                                                       0x000045565255435F) (by decide)).mp
                                                         (by assumption)
                                                 have hKo : kd.toNat ≠ stepImpKOther := by
                                                   unfold stepImpKOther; c0_grind
                                                 refine ⟨rfl, ?_⟩; dsimp only [kd']
                                                 rw [hCkF, hW0e, hW1e, hKl14,
                                                   beq_eq_false_iff_ne.mpr hKo]; rfl
                                               · ftactic =>
                                                 have hW1ne :=
                                                   bv_ofNat_ne (stepImpPackKw_lt64 raw p1 (kwEn -
                                                     p1) 1) (b := 0x000045565255435F) (by decide)
                                                         (by assumption)
                                                 refine ⟨rfl, ?_⟩
                                                 rw [beq_eq_false_iff_ne.mpr hW1ne]; simp
                                           · ftactic =>
                                             have hW0ne :=
                                               bv_ofNat_ne (stepImpPackKw_lt64 raw p1 (kwEn -
                                                 p1) 0) (b :=
                                                   0x454E494C50535F42) (by decide) (by assumption)
                                             refine ⟨rfl, ?_⟩; rw [beq_eq_false_iff_ne.mpr hW0ne]
                                             simp
                                       · ftactic =>
                                         have hKlNe14 : kwEn - p1 ≠ 14 := by rw [← hKlNat]; c0_grind
                                         refine ⟨rfl, ?_⟩; rw [beq_eq_false_iff_ne.mpr hKlNe14]
                                         rfl))))
          all_goals (ftactic =>
            have hFin : stepImpClassifyComplex raw stBv.toNat enBv.toNat = kd.toNat := by
              by_cases hd0 : dn = 0
              · have hNotLt : ¬ (p.toNat < enBv.toNat - 1) := by rw [← hLim]; c0_grind
                rw [hE0 hd0]; unfold stepImpClassifyComplexFuel; simp [hNotLt]
              · exact hE1 (hDn.resolve_left hd0)
            have hKeq : BitVec.ofNat 64 kd.toNat = kd := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            simpa [hFin, hKeq] using hQ)

/-! ## 5. Function 14 (`check_framing`) & Function 15 (`find_entity`) -/

private theorem matchChunk_bounds {raw : List UInt8} {pos pk n q : Nat}
    (h : stepImpMatchChunk raw pos pk n = some q) :
    q = pos + n ∧ q ≤ raw.length := by
  unfold stepImpMatchChunk at h
  split at h
  · injection h with hEq
    rename_i hC; simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    omega
  · cases h

private theorem hdrLoopFuel_add {raw : List UInt8} :
    ∀ fuel extra pos, pos ≤ raw.length → raw.length - pos + 1 ≤ fuel →
      stepImpHdrLoopFuel raw (fuel + extra) pos = stepImpHdrLoopFuel raw fuel pos
  | 0, _, _, _, hLe => by omega
  | fuel + 1, extra, pos, hPosLe, hLe =>
    by
    rw [Nat.succ_add]
    conv => lhs; unfold stepImpHdrLoopFuel
    conv => rhs; unfold stepImpHdrLoopFuel
    cases hW : stepImpSkipWs raw pos with
    | none => rfl
    | some p =>
      dsimp only; split
      · rfl
      · cases hEnd : stepImpMatchChunk raw p 0x003B434553444E45 7 with
        | some pEnd => rfl
        | none =>
          dsimp only
          cases hKw : stepImpKwEnd raw p with
          | none => rfl
          | some kwEn =>
            dsimp only
            cases hW1 : stepImpSkipWs raw kwEn with
            | none => rfl
            | some p1 =>
              dsimp only
              cases hPar : stepImpSkipParens raw p1 with
              | none => rfl
              | some p2 =>
                dsimp only
                cases hW2 : stepImpSkipWs raw p2 with
                | none => rfl
                | some p3 =>
                  dsimp only
                  cases hSemi : stepImpMatchChunk raw p3 59 1 with
                  | none => rfl
                  | some p4 =>
                    dsimp only
                    have h1 := skipWs_bounds_idx hPosLe hW
                    have h2 := kwEnd_bounds hKw
                    have h3 := skipWs_bounds_idx h2.2 hW1
                    have h4 := skipParens_bounds_idx hPar
                    have h5 := skipWs_bounds_idx h4.2 hW2
                    have h6 := matchChunk_bounds hSemi
                    exact hdrLoopFuel_add fuel extra p4 h6.2 (by omega)

/-- 14. `brep_stepimp_check_framing_wp` -/
public theorem brep_stepimp_check_framing_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hKwEnd : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec)
    (hSkipPar : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec) :
    ∀ xs m Q X, brepStepimpCheckFramingSpec xs m Q X →
      Func.wp Γ brep_stepimp_check_framing.body xs m Q X := by
  dsimp [brep_stepimp_check_framing]
  rintro ⟨bufPtr, lenBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hQ⟩
  have hMax := hBuf.1; have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_check_framing_body
  have hZeroNe := si_bv64_ne_err (p := 0#64) (n := raw.length) (by simp) hMax
  apply wp_call_stepimp_skip_ws (posBv := 0#64) hSkipWs hLen hBuf (Or.inr (by simp))
  dsimp only [Arg.val]; simp only [hZeroNe, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod]
  unfold stepImpCheckFraming at hQ
  cases h0 : stepImpSkipWs raw 0 with
  | none =>
    simp only [stepImpOptOffBv]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
    dsimp only [Arg.val]; simp only [↓reduceIte]
    sym => fsteps_nogrp; ftactic =>
    simpa [h0, stepImpOptOffBv, stepImpErr] using hQ
  | some p0 =>
    simp only [stepImpOptOffBv]
    have h0b := skipWs_bounds_idx (by simp) h0
    have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
    have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
    apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p0)
    dsimp only [Arg.val]; simp only [h0ne, ↓reduceIte]; rw [h0nat]
    simp only [show (0x303330312D4F5349 : BitVec 64).toNat = 0x303330312D4F5349 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl]
    cases h1 : stepImpMatchChunk raw p0 0x303330312D4F5349 8 with
    | none =>
      simp only [stepImpOptOffBv]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
      dsimp only [Arg.val]; simp only [↓reduceIte]
      sym => fsteps_nogrp; ftactic =>
      simpa [h0, h1, stepImpOptOffBv, stepImpErr] using hQ
    | some p1 =>
      simp only [stepImpOptOffBv]
      have h1b := matchChunk_bounds h1
      have h1ne := si_bv64_ofNat_ne_err h1b.2 hMax
      have h1nat := si_bv64_ofNat_toNat (n := p1) (by omega)
      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p1)
      dsimp only [Arg.val]; simp only [h1ne, ↓reduceIte]; rw [h1nat]
      simp only [show (0x0000003B31322D33 : BitVec 64).toNat = 0x0000003B31322D33 from rfl,
        show (5 : BitVec 64).toNat = 5 from rfl]
      cases h2 : stepImpMatchChunk raw p1 0x0000003B31322D33 5 with
      | none =>
        simp only [stepImpOptOffBv]
        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inl rfl)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
        dsimp only [Arg.val]; simp only [↓reduceIte]
        sym => fsteps_nogrp; ftactic =>
        simpa [h0, h1, h2, stepImpOptOffBv, stepImpErr] using hQ
      | some p2 =>
        simp only [stepImpOptOffBv]
        have h2b := matchChunk_bounds h2
        have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
        have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr (by rw [h2nat]; exact h2b.2))
        dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
        cases h3 : stepImpSkipWs raw p2 with
        | none =>
          simp only [stepImpOptOffBv]
          apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
          dsimp only [Arg.val]; simp only [↓reduceIte]
          sym => fsteps_nogrp; ftactic =>
          simpa [h0, h1, h2, h3, stepImpOptOffBv, stepImpErr] using hQ
        | some p3 =>
          simp only [stepImpOptOffBv]
          have h3b := skipWs_bounds_idx h2b.2 h3
          have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
          have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
          apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := BitVec.ofNat 64 p3)
          dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
          simp only [show (0x003B524544414548 : BitVec 64).toNat = 0x003B524544414548 from rfl,
            show (7 : BitVec 64).toNat = 7 from rfl]
          cases h4 : stepImpMatchChunk raw p3 0x003B524544414548 7 with
          | none =>
            simp only [stepImpOptOffBv]
            sym => fsteps_nogrp; ftactic =>
            simpa [h0, h1, h2, h3, h4, stepImpOptOffBv, stepImpErr] using hQ
          | some p4 =>
            simp only [stepImpOptOffBv]
            have h4b := matchChunk_bounds h4
            have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
            have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
            sym =>
              fsteps_nogrp
              ftactic =>
                floop_inv
                  (inv := fun (p, hd, ()) ml =>
                    ml = m ∧ p.toNat ≤ raw.length ∧ (hd = 0 ∨ hd = 1) ∧
                    (hd = 0 → stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 =
                      stepImpHdrLoopFuel raw (raw.length - p.toNat + 1) p.toNat) ∧
                    (hd = 1 → stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 = some p.toNat))
                  (μ := fun (p, hd, ()) =>
                    (raw.length - p.toNat) * 2 + (if hd = 0 then 1 else 0))
                · fjump
                  refine ⟨rfl, by rw [h4nat]; exact h4b.2, Or.inl rfl,
                    fun _ => by rw [h4nat], fun h => absurd h (by decide)⟩
                · rename_i hM hPLe hHd hE0 hE1
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      have hd0 : hd = 0 := by assumption
                      have hPne := si_bv64_ne_err hPLe hMax
                      apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr hPLe)
                      dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]
                      cases hW : stepImpSkipWs raw p.toNat with
                      | none =>
                        simp only [stepImpOptOffBv, stepImpErr]
                        sym => fsteps_nogrp; ftactic =>
                        have hNone : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 = none := by
                          rw [hE0 hd0]; unfold stepImpHdrLoopFuel; simp [hW]
                        simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv, stepImpErr] using hQ
                      | some pA =>
                        simp only [stepImpOptOffBv]
                        have hAb := skipWs_bounds_idx hPLe hW
                        have hAne := si_bv64_ofNat_ne_err hAb.2 hMax
                        have hAnat := si_bv64_ofNat_toNat (n := pA) (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hGe : pA ≥ raw.length := by rw [← hAnat]; c0_grind
                            have hNone : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 =
                              none := by
                              rw [hE0 hd0]; unfold stepImpHdrLoopFuel; simp [hW, hGe]
                            simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv, stepImpErr] using hQ
                          · ftactic =>
                            have hAlt : pA < raw.length := by rw [← hAnat]; c0_grind
                            apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv :=
                              BitVec.ofNat 64 pA)
                            dsimp only [Arg.val]; simp only [hAne, ↓reduceIte]; rw [hAnat]
                            simp only [show (0x003B434553444E45 : BitVec 64).toNat =
                              0x003B434553444E45 from rfl,
                              show (7 : BitVec 64).toNat = 7 from rfl]
                            cases hEnd : stepImpMatchChunk raw pA 0x003B434553444E45 7 with
                            | some pEnd =>
                              simp only [stepImpOptOffBv]
                              have hEb := matchChunk_bounds hEnd
                              have hEne := si_bv64_ofNat_ne_err hEb.2 hMax
                              have hEnat := si_bv64_ofNat_toNat (n := pEnd) (by omega)
                              sym =>
                                fsteps
                                · ftactic =>
                                  rw [hEnat, hd0]
                                  change ((raw.length - pEnd) * 2 + 0) < (raw.length -
                                    p.toNat) * 2 + 1; omega
                                · ftactic =>
                                  refine ⟨rfl, by rw [hEnat]; exact hEb.2, Or.inr rfl,
                                    fun h => absurd h (by decide), fun _ => ?_⟩
                                  rw [hE0 hd0]; unfold stepImpHdrLoopFuel
                                  simp [hW, show ¬ (pA ≥ raw.length) by omega, hEnd, hEnat]
                            | none =>
                              simp only [stepImpOptOffBv, stepImpErr]
                              sym => fsteps; ftactic =>
                              apply wp_call_stepimp_kw_end hKwEnd hLen hBuf (posBv :=
                                BitVec.ofNat 64 pA)
                              dsimp only [Arg.val]; rw [hAnat]
                              cases hKw : stepImpKwEnd raw pA with
                              | none =>
                                simp only [stepImpOptOffBv, stepImpErr]
                                sym => fsteps_nogrp; ftactic =>
                                have hNone : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 =
                                  none := by
                                  rw [hE0 hd0]; unfold stepImpHdrLoopFuel
                                  simp [hW, show ¬ (pA ≥ raw.length) by omega, hEnd, hKw]
                                simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv,
                                  stepImpErr] using hQ
                              | some kwEn =>
                                simp only [stepImpOptOffBv]
                                have hKwb := kwEnd_bounds hKw
                                have hKwNe := si_bv64_ofNat_ne_err hKwb.2 hMax
                                have hKwNat := si_bv64_ofNat_toNat (n := kwEn) (by omega)
                                sym => fsteps_nogrp; ftactic =>
                                apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf
                                  (Or.inr (by rw [hKwNat]; exact hKwb.2))
                                dsimp only [Arg.val]; simp only [hKwNe, ↓reduceIte]; rw [hKwNat]
                                cases hW1 : stepImpSkipWs raw kwEn with
                                | none =>
                                  simp only [stepImpOptOffBv, stepImpErr]
                                  sym => fsteps_nogrp; ftactic =>
                                  have hNone : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 =
                                    none := by
                                    rw [hE0 hd0]; unfold stepImpHdrLoopFuel
                                    simp [hW, show ¬ (pA ≥ raw.length) by omega, hEnd, hKw, hW1]
                                  simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv,
                                    stepImpErr] using hQ
                                | some pB =>
                                  simp only [stepImpOptOffBv]
                                  have hBb := skipWs_bounds_idx hKwb.2 hW1
                                  have hBne := si_bv64_ofNat_ne_err hBb.2 hMax
                                  have hBnat := si_bv64_ofNat_toNat (n := pB) (by omega)
                                  sym => fsteps_nogrp; ftactic =>
                                  apply wp_call_stepimp_skip_parens hSkipPar hLen hBuf
                                    (posBv := BitVec.ofNat 64 pB)
                                  dsimp only [Arg.val]; rw [hBnat]
                                  cases hPar : stepImpSkipParens raw pB with
                                  | none =>
                                    simp only [stepImpOptOffBv, stepImpErr]
                                    sym => fsteps_nogrp; ftactic =>
                                    have hNone : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 =
                                      none := by
                                      rw [hE0 hd0]; unfold stepImpHdrLoopFuel
                                      simp [hW, show ¬ (pA ≥ raw.length) by omega, hEnd, hKw, hW1,
                                        hPar]
                                    simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv,
                                      stepImpErr] using hQ
                                  | some pC =>
                                    simp only [stepImpOptOffBv]
                                    have hCb := skipParens_bounds_idx hPar
                                    have hCne := si_bv64_ofNat_ne_err hCb.2 hMax
                                    have hCnat := si_bv64_ofNat_toNat (n := pC) (by omega)
                                    sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf
                                      (Or.inr (by rw [hCnat]; exact hCb.2))
                                    dsimp only [Arg.val]; simp only [hCne, ↓reduceIte]; rw [hCnat]
                                    cases hW2 : stepImpSkipWs raw pC with
                                    | none =>
                                      simp only [stepImpOptOffBv]
                                      apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv :=
                                        stepImpErr)
                                      dsimp only [Arg.val]; simp only [↓reduceIte]
                                      sym => fsteps_nogrp; ftactic =>
                                      have hNone : stepImpHdrLoopFuel raw (raw.length - p4 + 1) p4 =
                                        none := by
                                        rw [hE0 hd0]; unfold stepImpHdrLoopFuel
                                        simp [hW, show ¬ (pA ≥ raw.length) by omega, hEnd, hKw, hW1,
                                          hPar, hW2]
                                      simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv,
                                        stepImpErr] using hQ
                                    | some pD =>
                                      simp only [stepImpOptOffBv]
                                      have hDb := skipWs_bounds_idx hCb.2 hW2
                                      have hDne := si_bv64_ofNat_ne_err hDb.2 hMax
                                      have hDnat := si_bv64_ofNat_toNat (n := pD) (by omega)
                                      apply wp_call_stepimp_match_chunk hMatch hLen hBuf
                                        (posBv := BitVec.ofNat 64 pD)
                                      dsimp only [Arg.val]; simp only [hDne, ↓reduceIte]; rw [hDnat]
                                      simp only [show (59 : BitVec 64).toNat = 59 from rfl,
                                        show (1 : BitVec 64).toNat = 1 from rfl]
                                      cases hSm : stepImpMatchChunk raw pD 59 1 with
                                      | none =>
                                        simp only [stepImpOptOffBv, stepImpErr]
                                        sym => fsteps_nogrp; ftactic =>
                                        have hNone : stepImpHdrLoopFuel raw (raw.length - p4 +
                                          1) p4 = none := by
                                          rw [hE0 hd0]; unfold stepImpHdrLoopFuel
                                          simp [hW, show ¬ (pA ≥ raw.length) by omega, hEnd, hKw,
                                            hW1,
                                            hPar, hW2, hSm]
                                        simpa [h0, h1, h2, h3, h4, hNone, stepImpOptOffBv,
                                          stepImpErr] using hQ
                                      | some pN =>
                                        simp only [stepImpOptOffBv]
                                        have hNb := matchChunk_bounds hSm
                                        have hNne := si_bv64_ofNat_ne_err hNb.2 hMax
                                        have hNnat := si_bv64_ofNat_toNat (n := pN) (by omega)
                                        sym =>
                                          fsteps
                                          · ftactic => rw [hNnat, hd0]; simp; omega
                                          · ftactic =>
                                            refine ⟨rfl, by rw [hNnat]; exact hNb.2, Or.inl hd0,
                                              fun _ => ?_,
                                              fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
                                            rw [hE0 hd0]; conv => lhs; unfold stepImpHdrLoopFuel
                                            simp only [hW, show ¬ (pA ≥ raw.length) by omega,
                                              ↓reduceIte, hEnd, hKw, hW1, hPar, hW2, hSm, hNnat]
                                            have hF : raw.length - p.toNat =
                                                (raw.length - pN + 1) + (pN - p.toNat - 1) := by
                                                  omega
                                            rw [hF]; exact hdrLoopFuel_add _ _ _ hNb.2 (by omega)
                    · ftactic =>
                      have hd1 : hd = 1 := hHd.resolve_left (by assumption)
                      have h5 := hE1 hd1
                      have hPne := si_bv64_ne_err hPLe hMax
                      apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr hPLe)
                      dsimp only [Arg.val]; simp only [hPne, ↓reduceIte]
                      cases h6 : stepImpSkipWs raw p.toNat with
                      | none =>
                        simp only [stepImpOptOffBv]
                        apply wp_call_stepimp_match_chunk hMatch hLen hBuf (posBv := stepImpErr)
                        dsimp only [Arg.val]; simp only [↓reduceIte]
                        sym => fsteps_nogrp; ftactic =>
                        simpa [h0, h1, h2, h3, h4, h5, h6, stepImpOptOffBv, stepImpErr] using hQ
                      | some p6 =>
                        simp only [stepImpOptOffBv]
                        have h6b := skipWs_bounds_idx hPLe h6
                        have h6ne := si_bv64_ofNat_ne_err h6b.2 hMax
                        have h6nat := si_bv64_ofNat_toNat (n := p6) (by omega)
                        apply wp_call_stepimp_match_chunk hMatch hLen hBuf
                          (posBv := BitVec.ofNat 64 p6)
                        dsimp only [Arg.val]; simp only [h6ne, ↓reduceIte]; rw [h6nat]
                        simp only [show (0x0000003B41544144 : BitVec 64).toNat =
                          0x0000003B41544144 from rfl,
                          show (5 : BitVec 64).toNat = 5 from rfl]
                        sym => fsteps_nogrp; ftactic =>
                        simpa [h0, h1, h2, h3, h4, h5, h6] using hQ

private theorem findEntityFuel_add {ents : List StepImpEntModel} {eid : Nat} :
    ∀ fuel extra lo hi, hi - lo + 1 ≤ fuel →
      stepImpFindEntityFuel ents eid (fuel + extra) lo hi =
        stepImpFindEntityFuel ents eid fuel lo hi
  | 0, _, _, _, h => by omega
  | fuel + 1, extra, lo, hi, h =>
    by
    rw [Nat.succ_add]
    conv => lhs; unfold stepImpFindEntityFuel
    conv => rhs; unfold stepImpFindEntityFuel
    dsimp only
    split
    · split
      · rfl
      · split
        · exact findEntityFuel_add fuel extra _ hi (by omega)
        · exact findEntityFuel_add fuel extra lo _ (by omega)
    · rfl

/-- 15. `brep_stepimp_find_entity_wp` -/
public theorem brep_stepimp_find_entity_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpFindEntitySpec xs m Q X →
      Func.wp Γ brep_stepimp_find_entity.body xs m Q X := by
  dsimp [brep_stepimp_find_entity]
  rintro ⟨entsPtr, nBv, eidBv, ⟨⟩⟩ m Q X ⟨ents, hN, hEnts, hQ⟩
  have hMax := hEnts.1; have hLt64 := si_maxEnts_lt
  unfold Func.wp brep_stepimp_find_entity_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (lo, hi, ()) ml =>
          ml = m ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ ents.length ∧
          stepImpFindEntity ents eidBv.toNat =
            stepImpFindEntityFuel ents eidBv.toNat (hi.toNat - lo.toNat + 1) lo.toNat hi.toNat)
        (μ := fun (lo, hi, ()) => hi.toNat - lo.toNat)
      · fjump
        refine ⟨rfl, by simp, by rw [hN]; exact Nat.le_refl _, ?_⟩
        rw [hN]; unfold stepImpFindEntity; simp
      · rename_i hM hLoLe hHiLe hEq
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hLt : lo.toNat < hi.toNat := by c0_grind
            have hDiff : (hi - lo).toNat = hi.toNat - lo.toNat := by c0_grind
            have hHalf : ((hi - lo) >>> 1).toNat = (hi.toNat - lo.toNat) / 2 := by
              rw [BitVec.toNat_ushiftRight, hDiff]; rfl
            have hMidNat : (lo + ((hi - lo) >>> 1)).toNat =
                lo.toNat + (hi.toNat - lo.toNat) / 2 := by
              rw [BitVec.toNat_add, hHalf, Nat.mod_eq_of_lt (by omega)]
            have hMidLt : (lo + ((hi - lo) >>> 1)).toNat < ents.length := by omega
            have hEntMid := hEnts.2 (lo + ((hi - lo) >>> 1)).toNat hMidLt
            have hAddr : entsPtr + (lo + ((hi - lo) >>> 1)) * (16 : BitVec 64) =
                entsPtr + BitVec.ofNat 64 (16 * (lo + ((hi - lo) >>> 1)).toNat) := by
              congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, si_bv64_ofNat_toNat (by unfold stepImpMaxEnts at hMax; omega)]
              change ((lo + ((hi - lo) >>> 1)).toNat * 16) % 2 ^ 64 = _
              rw [Nat.mod_eq_of_lt (by unfold stepImpMaxEnts at hMax; omega), Nat.mul_comm]
            have hLoadMid : loadVal m i32 (entsPtr + (lo + ((hi - lo) >>> 1)) * (16 : BitVec 64)) =
                some (BitVec.ofNat 32 (ents[(lo + ((hi - lo) >>> 1)).toNat]'hMidLt).entityId) := by
              rw [hAddr]; exact hEntMid.2.2.2.2.1
            have hGetD : (ents.getD (lo.toNat + (hi.toNat - lo.toNat) / 2) default).entityId =
                (ents[(lo + ((hi - lo) >>> 1)).toNat]'hMidLt).entityId := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact congrArg (fun x : StepImpEntModel => x.entityId)
                (by simp only [hMidNat])
            have hMidIdNat : (BitVec.setWidth 64
                (BitVec.ofNat 32 (ents[(lo + ((hi - lo) >>> 1)).toNat]'hMidLt).entityId)).toNat =
                (ents.getD (lo.toNat + (hi.toNat - lo.toNat) / 2) default).entityId := by
              rw [si_bv32_zext64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hEntMid.1, hGetD]
            refine ⟨BitVec.ofNat 32 (ents[(lo + ((hi - lo) >>> 1)).toNat]'hMidLt).entityId,
              hLoadMid, ?_⟩
            sym =>
              fsteps
              · ftactic =>
                have hEqId : (ents.getD (lo.toNat + (hi.toNat - lo.toNat) / 2) default).entityId =
                    eidBv.toNat := by
                  rw [← hMidIdNat]; exact congrArg BitVec.toNat (by assumption)
                have hSome : stepImpFindEntity ents eidBv.toNat =
                    some (lo.toNat + (hi.toNat - lo.toNat) / 2) := by
                  rw [hEq]; unfold stepImpFindEntityFuel
                  simp only [hLt, ↓reduceIte, hEqId, beq_self_eq_true]
                have hMeq : BitVec.ofNat 64 (lo.toNat + (hi.toNat - lo.toNat) / 2) =
                    lo + ((hi - lo) >>> 1) := by
                  apply BitVec.eq_of_toNat_eq; rw [si_bv64_ofNat_toNat (by omega), hMidNat]
                simpa [hSome, stepImpOptOffBv, hMeq] using hQ
              · ftactic =>
                have hMid1 := si_bv64_add1 (x := lo + ((hi - lo) >>> 1)) (by omega)
                rw [hMid1, hMidNat]; omega
              · ftactic =>
                have hNeId : (ents.getD (lo.toNat + (hi.toNat - lo.toNat) / 2) default).entityId ≠
                    eidBv.toNat := by
                  intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = eidBv)
                  apply BitVec.eq_of_toNat_eq
                  simpa [BitVec.toNat_add] using hMidIdNat.trans h
                have hLtId : (ents.getD (lo.toNat + (hi.toNat - lo.toNat) / 2) default).entityId <
                    eidBv.toNat := by
                  have h1 : (BitVec.setWidth 64
                      (BitVec.ofNat 32 (ents[(lo +
                        ((hi - lo) >>> 1)).toNat]'hMidLt).entityId)).toNat <
                      eidBv.toNat := by c0_grind
                  rwa [hMidIdNat] at h1
                have hMid1 := si_bv64_add1 (x := lo + ((hi - lo) >>> 1)) (by omega)
                refine ⟨rfl, by rw [hMid1, hMidNat]; omega, hHiLe, ?_⟩
                rw [hEq]; conv => lhs; unfold stepImpFindEntityFuel
                simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr hNeId, Bool.false_eq_true,
                  hLtId, hMid1, hMidNat]
                have hF : hi.toNat - lo.toNat =
                    (hi.toNat - (lo.toNat + (hi.toNat - lo.toNat) / 2 + 1) + 1) +
                    ((hi.toNat - lo.toNat) / 2) := by omega
                conv => lhs; arg 3; rw [hF]
                apply findEntityFuel_add; omega
              · ftactic =>
                rw [hMidNat]; omega
              · ftactic =>
                have hNeId : (ents.getD (lo.toNat + (hi.toNat - lo.toNat) / 2) default).entityId ≠
                    eidBv.toNat := by
                  intro h; apply (by assumption : ¬ BitVec.setWidth 64 _ = eidBv)
                  apply BitVec.eq_of_toNat_eq
                  simpa [BitVec.toNat_add] using hMidIdNat.trans h
                have hNotLt : ¬ ((ents.getD (lo.toNat +
                  (hi.toNat - lo.toNat) / 2) default).entityId <
                    eidBv.toNat) := by
                  have h1 : ¬ ((BitVec.setWidth 64
                      (BitVec.ofNat 32 (ents[(lo +
                        ((hi - lo) >>> 1)).toNat]'hMidLt).entityId)).toNat <
                      eidBv.toNat) := by c0_grind
                  rwa [hMidIdNat] at h1
                refine ⟨rfl, by rw [hMidNat]; omega, by rw [hMidNat]; omega, ?_⟩
                rw [hEq]; conv => lhs; unfold stepImpFindEntityFuel
                simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr hNeId, Bool.false_eq_true,
                  hNotLt, hMidNat]
                have hF : hi.toNat - lo.toNat =
                    (lo.toNat + (hi.toNat - lo.toNat) / 2 - lo.toNat + 1) +
                    (hi.toNat - lo.toNat - (hi.toNat - lo.toNat) / 2 - 1) := by omega
                conv => lhs; arg 3; rw [hF]
                apply findEntityFuel_add; omega
          · ftactic =>
            have hGe : ¬ (lo.toNat < hi.toNat) := by c0_grind
            have hNone : stepImpFindEntity ents eidBv.toNat = none := by
              rw [hEq]; unfold stepImpFindEntityFuel; simp [hGe]
            simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ

#assert_std3 wp_call_stepimp_classify_geom_kw
#assert_std3 wp_call_stepimp_classify_kw
#assert_std3 wp_call_stepimp_classify_complex
#assert_std3 wp_call_stepimp_check_framing
#assert_std3 wp_call_stepimp_find_entity
#assert_std3 stepImpPackKw_lt64
#assert_std3 stepImpClassifyGeomKw_lt64
#assert_std3 stepImpClassifyKw_lt64
#assert_std3 brep_stepimp_classify_geom_kw_wp
#assert_std3 brep_stepimp_classify_kw_wp
#assert_std3 brep_stepimp_classify_complex_wp
#assert_std3 brep_stepimp_check_framing_wp
#assert_std3 brep_stepimp_find_entity_wp

end LeanQbe.T.Examples.BRep.Proofs
