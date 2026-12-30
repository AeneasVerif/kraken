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
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Tier A Lexical Primitives (`StepImportLexWp.lean`)

100% Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for lexical functions `1..6, 9, 10` of `BRep/Src/StepImport.lean`:
* `brep_stepimp_skip_ws_wp` (`1`)
* `brep_stepimp_skip_str_wp` (`2`)
* `brep_stepimp_skip_parens_wp` (`3`)
* `brep_stepimp_match_chunk_wp` (`4`)
* `brep_stepimp_u64_end_wp` (`5`)
* `brep_stepimp_u64_val_wp` (`6`)
* `brep_stepimp_pack_kw_wp` (`9`)
* `brep_stepimp_kw_end_wp` (`10`)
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

/-! ## 1. Reusable Call Combinators (Tier A) -/

public theorem wp_call_stepimp_skip_ws {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hPos : posBv = stepImpErr ∨ posBv.toNat ≤ raw.length)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (if posBv = stepImpErr then stepImpErr
        else stepImpOptOffBv (stepImpSkipWs raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_skip_ws" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = (if posBv = stepImpErr then stepImpErr
      else stepImpOptOffBv (stepImpSkipWs raw posBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpSkipWsSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, hPos, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_skip_str {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_skip_str" brepStepimpSkipStrSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpSkipStr raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_skip_str" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = stepImpOptOffBv (stepImpSkipStr raw posBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpSkipStrSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_skip_parens {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_skip_parens" brepStepimpSkipParensSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpSkipParens raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_skip_parens" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = stepImpOptOffBv (stepImpSkipParens raw posBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpSkipParensSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_match_chunk {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aPk aN : Arg Val i64} {bufPtr lenBv posBv pkBv nBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hPk : aPk.val = pkBv := by rfl)
    (hN : aN.val = nBv := by rfl)
    (hk : wp Γ Q X (k (if posBv = stepImpErr then stepImpErr
        else stepImpOptOffBv (stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat),
        PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_match_chunk" (aBuf, aLen, aPos, aPk, aN, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = (if posBv = stepImpErr then stepImpErr
      else stepImpOptOffBv (stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpMatchChunkSpec, vals]; rw [hB, hL, hP, hPk, hN]
  exact ⟨raw, hLen, hBuf, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_u64_end {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_u64_end" brepStepimpU64EndSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpU64End raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_u64_end" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = stepImpOptOffBv (stepImpU64End raw posBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpU64EndSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_u64_val {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aEn : Arg Val i64} {bufPtr stBv enBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_u64_val" brepStepimpU64ValSpec)
    (hBuf : StepImpBufAt bufPtr raw m) (hLe : stBv.toNat ≤ enBv.toNat)
    (hEn : enBv.toNat ≤ raw.length) (h18 : enBv.toNat - stBv.toNat ≤ 18)
    (hDigs : ∀ j, stBv.toNat ≤ j → j < enBv.toNat → 48 ≤ stepImpByteAt raw j)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hE : aEn.val = enBv := by rfl)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stepImpU64Val raw stBv.toNat enBv.toNat),
        PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_u64_val" (aBuf, aSt, aEn, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = BitVec.ofNat 64 (stepImpU64Val raw stBv.toNat enBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpU64ValSpec, vals]; rw [hB, hS, hE]
  exact ⟨raw, hBuf, hLe, hEn, h18, hDigs, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_pack_kw {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aKl aWi : Arg Val i64} {bufPtr stBv klBv wiBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_pack_kw" brepStepimpPackKwSpec)
    (hBuf : StepImpBufAt bufPtr raw m) (hBnd : stBv.toNat + klBv.toNat ≤ raw.length)
    (hW : wiBv.toNat ≤ 8)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hK : aKl.val = klBv := by rfl) (hWi : aWi.val = wiBv := by rfl)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (stepImpPackKw raw stBv.toNat klBv.toNat wiBv.toNat),
        PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_pack_kw" (aBuf, aSt, aKl, aWi, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = BitVec.ofNat 64 (stepImpPackKw raw stBv.toNat klBv.toNat wiBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpPackKwSpec, vals]; rw [hB, hS, hK, hWi]
  exact ⟨raw, hBuf, hBnd, hW, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_kw_end {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {m : Mem 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec)
    (hLen : lenBv.toNat = raw.length) (hBuf : StepImpBufAt bufPtr raw m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpKwEnd raw posBv.toNat), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepimp_kw_end" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧ res.1 = stepImpOptOffBv (stepImpKwEnd raw posBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpKwEndSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, hLen, hBuf, ⟨rfl, rfl⟩⟩

/-! ## 2. Pure Fuel-Step & Byte-Compare Helpers -/

private theorem byte_eq_of_sw {raw : List UInt8} {i : Nat} (hi : i < raw.length) {v : Nat}
    (hv : v < 256) (h : BitVec.setWidth 64 (raw[i]'hi).toBitVec = BitVec.ofNat 64 v) :
    stepImpByteAt raw i = v := by
  rw [← si_bv64_byte_load hi, h, si_bv64_ofNat_toNat (by omega)]

private theorem byte_ne_of_sw {raw : List UInt8} {i : Nat} (hi : i < raw.length) {v : Nat}
    (hv : v < 256) (h : BitVec.setWidth 64 (raw[i]'hi).toBitVec ≠ BitVec.ofNat 64 v) :
    stepImpByteAt raw i ≠ v := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  rw [si_bv64_byte_load hi, si_bv64_ofNat_toNat (by omega), heq]

private theorem skipCmt_step_hit {raw : List UInt8} {pc : Nat}
    (hlt : pc + 1 < raw.length)
    (h42 : stepImpByteAt raw pc = 42) (h47 : stepImpByteAt raw (pc + 1) = 47) :
    stepImpSkipCmtFuel raw (raw.length - pc) pc = some (pc + 2) := by
  have h1 : raw.length - pc = (raw.length - (pc + 1)) + 1 := by omega
  rw [h1]; unfold stepImpSkipCmtFuel; simp [hlt, h42, h47]

private theorem skipCmt_step_miss {raw : List UInt8} {pc : Nat}
    (hlt : pc + 1 < raw.length)
    (hNe : ¬ (stepImpByteAt raw pc = 42 ∧ stepImpByteAt raw (pc + 1) = 47)) :
    stepImpSkipCmtFuel raw (raw.length - pc) pc =
      stepImpSkipCmtFuel raw (raw.length - (pc + 1)) (pc + 1) := by
  have h1 : raw.length - pc = (raw.length - (pc + 1)) + 1 := by omega
  rw [h1]; conv => lhs; unfold stepImpSkipCmtFuel
  have hF : (stepImpByteAt raw pc == 42 && stepImpByteAt raw (pc + 1) == 47) = false := by
    by_cases h42 : stepImpByteAt raw pc = 42
    · simp [h42, beq_eq_false_iff_ne.mpr (fun h47 => hNe ⟨h42, h47⟩)]
    · simp [beq_eq_false_iff_ne.mpr h42]
  simp only [hlt, ↓reduceIte, hF, Bool.false_eq_true]

private theorem skipCmt_stop_none {raw : List UInt8} {pc : Nat} (hge : ¬ (pc + 1 < raw.length)) :
    stepImpSkipCmtFuel raw (raw.length - pc) pc = none := by
  cases hf : raw.length - pc with
  | zero => rfl
  | succ f => unfold stepImpSkipCmtFuel; simp [hge]

private theorem skipCmt_bounds {raw : List UInt8} {f a b : Nat}
    (h : stepImpSkipCmtFuel raw f a = some b) : a ≤ b ∧ b ≤ raw.length := by
  induction f generalizing a with
  | zero => simp [stepImpSkipCmtFuel] at h
  | succ f ih =>
    unfold stepImpSkipCmtFuel at h
    by_cases hlt : a + 1 < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases he : (stepImpByteAt raw a == 42 && stepImpByteAt raw (a + 1) == 47) = true
      · simp only [he, ↓reduceIte, Option.some.injEq] at h; omega
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        have := ih h; omega
    · simp [hlt] at h

private theorem skipWsFuel_bounds {raw : List UInt8} {f a b : Nat} (ha : a ≤ raw.length)
    (h : stepImpSkipWsFuel raw f a = some b) : a ≤ b ∧ b ≤ raw.length := by
  induction f generalizing a with
  | zero => simp only [stepImpSkipWsFuel, Option.some.injEq] at h; omega
  | succ f ih =>
    unfold stepImpSkipWsFuel at h
    by_cases hlt : a < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases hws : (stepImpByteAt raw a == 32 || stepImpByteAt raw a == 9 ||
          stepImpByteAt raw a == 13 || stepImpByteAt raw a == 10) = true
      · simp only [hws, ↓reduceIte] at h
        have := ih (by omega) h; omega
      · simp only [hws, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hc : (stepImpByteAt raw a == 47 && decide (a + 1 < raw.length) &&
            stepImpByteAt raw (a + 1) == 42) = true
        · simp only [hc, ↓reduceIte] at h
          cases hC : stepImpSkipCmtFuel raw (raw.length - (a + 2)) (a + 2) with
          | none => rw [hC] at h; cases h
          | some q =>
            rw [hC] at h; dsimp only at h
            have h1 := skipCmt_bounds hC
            have h2 := ih h1.2 h; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; omega

private theorem skipWsFuel_add {raw : List UInt8} {f1 f2 pos : Nat}
    (hF : raw.length - pos ≤ f1) :
    stepImpSkipWsFuel raw (f1 + f2) pos = stepImpSkipWsFuel raw f1 pos := by
  induction f1 generalizing pos with
  | zero =>
    have hGe : ¬ (pos < raw.length) := by omega
    cases f2 with
    | zero => rfl
    | succ f2' => unfold stepImpSkipWsFuel; simp [hGe]
  | succ f1 ih =>
    rw [Nat.succ_add]; unfold stepImpSkipWsFuel
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte]
      split
      · exact ih (by omega)
      · split
        · cases hC : stepImpSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
          | none => rfl
          | some pc' =>
            have hB := skipCmt_bounds hC
            exact ih (by omega)
        · rfl
    · simp [hlt]

private theorem skipWs_step_ws {raw : List UInt8} {p : Nat} (hlt : p < raw.length)
    (hWs : stepImpByteAt raw p = 32 ∨ stepImpByteAt raw p = 9 ∨
      stepImpByteAt raw p = 13 ∨ stepImpByteAt raw p = 10) :
    stepImpSkipWs raw p = stepImpSkipWs raw (p + 1) := by
  unfold stepImpSkipWs
  have h1 : raw.length - p = (raw.length - (p + 1)) + 1 := by omega
  rw [h1]; conv => lhs; unfold stepImpSkipWsFuel
  have hB : (stepImpByteAt raw p == 32 || stepImpByteAt raw p == 9 ||
      stepImpByteAt raw p == 13 || stepImpByteAt raw p == 10) = true := by
    rcases hWs with h | h | h | h <;> simp [h]
  simp only [hlt, ↓reduceIte, hB]

private theorem skipWs_step_cmt {raw : List UInt8} {p : Nat} (hlt : p + 1 < raw.length)
    (h47 : stepImpByteAt raw p = 47) (h42 : stepImpByteAt raw (p + 1) = 42) :
    stepImpSkipWs raw p =
      match stepImpSkipCmtFuel raw (raw.length - (p + 2)) (p + 2) with
      | none => none
      | some pc' => stepImpSkipWs raw pc' := by
  unfold stepImpSkipWs
  have h1 : raw.length - p = (raw.length - (p + 1)) + 1 := by omega
  rw [h1]; conv => lhs; unfold stepImpSkipWsFuel
  have hL : p < raw.length := by omega
  have hNoWs : (stepImpByteAt raw p == 32 || stepImpByteAt raw p == 9 ||
      stepImpByteAt raw p == 13 || stepImpByteAt raw p == 10) = false := by
    rw [h47]; rfl
  have hCmt : (stepImpByteAt raw p == 47 && decide (p + 1 < raw.length) &&
      stepImpByteAt raw (p + 1) == 42) = true := by
    rw [h47, h42]; simp [hlt]
  simp only [hL, ↓reduceIte, hNoWs, Bool.false_eq_true, hCmt]
  cases hC : stepImpSkipCmtFuel raw (raw.length - (p + 2)) (p + 2) with
  | none => rfl
  | some pc' =>
    have hB := skipCmt_bounds hC
    have hSub : raw.length - (p + 1) = (raw.length - pc') + (pc' - (p + 1)) := by omega
    rw [hSub]; exact skipWsFuel_add (Nat.le_refl _)

private theorem skipWs_stop {raw : List UInt8} {p : Nat} (hLe : p ≤ raw.length)
    (hStop : p < raw.length →
      stepImpByteAt raw p ≠ 32 ∧ stepImpByteAt raw p ≠ 9 ∧
      stepImpByteAt raw p ≠ 13 ∧ stepImpByteAt raw p ≠ 10 ∧
      ¬ (stepImpByteAt raw p = 47 ∧ p + 1 < raw.length ∧ stepImpByteAt raw (p + 1) = 42)) :
    stepImpSkipWs raw p = some p := by
  unfold stepImpSkipWs
  by_cases hlt : p < raw.length
  · have h1 : raw.length - p = (raw.length - (p + 1)) + 1 := by omega
    rw [h1]; unfold stepImpSkipWsFuel
    rcases hStop hlt with ⟨h32, h9, h13, h10, hCmt⟩
    have hWsF : (stepImpByteAt raw p == 32 || stepImpByteAt raw p == 9 ||
        stepImpByteAt raw p == 13 || stepImpByteAt raw p == 10) = false := by
      simp [beq_eq_false_iff_ne.mpr h32, beq_eq_false_iff_ne.mpr h9,
        beq_eq_false_iff_ne.mpr h13, beq_eq_false_iff_ne.mpr h10]
    have hCF : (stepImpByteAt raw p == 47 && decide (p + 1 < raw.length) &&
        stepImpByteAt raw (p + 1) == 42) = false := by
      by_cases h47 : stepImpByteAt raw p = 47
      · by_cases h1 : p + 1 < raw.length
        · simp [h47, h1, beq_eq_false_iff_ne.mpr (fun h42 => hCmt ⟨h47, h1, h42⟩)]
        · simp [h47, h1]
      · simp [beq_eq_false_iff_ne.mpr h47]
    simp [hlt, hWsF, hCF]
  · have hEq : raw.length - p = 0 := by omega
    rw [hEq]; rfl

private theorem skipStrFuel_bounds {raw : List UInt8} {f a b : Nat}
    (h : stepImpSkipStrFuel raw f a = some b) : a ≤ b ∧ b ≤ raw.length := by
  induction f generalizing a with
  | zero => simp [stepImpSkipStrFuel] at h
  | succ f ih =>
    unfold stepImpSkipStrFuel at h
    by_cases hlt : a < raw.length
    · simp only [hlt, ↓reduceIte] at h
      by_cases hq : (stepImpByteAt raw a == 39) = true
      · simp only [hq, ↓reduceIte] at h
        by_cases he : (decide (a + 1 < raw.length) && stepImpByteAt raw (a + 1) == 39) = true
        · simp only [he, ↓reduceIte] at h; have := ih h; omega
        · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h; have := ih h; omega
    · simp [hlt] at h

private theorem skipStrFuel_add {raw : List UInt8} {f1 f2 pos : Nat}
    (hF : raw.length - pos ≤ f1) :
    stepImpSkipStrFuel raw (f1 + f2) pos = stepImpSkipStrFuel raw f1 pos := by
  induction f1 generalizing pos with
  | zero =>
    have hGe : ¬ (pos < raw.length) := by omega
    cases f2 with
    | zero => rfl
    | succ f2' => unfold stepImpSkipStrFuel; simp [hGe]
  | succ f1 ih =>
    rw [Nat.succ_add]; unfold stepImpSkipStrFuel
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte]
      split
      · split
        · exact ih (by omega)
        · rfl
      · exact ih (by omega)
    · simp [hlt]

private theorem skipStr_bounds {raw : List UInt8} {pos q : Nat}
    (h : stepImpSkipStr raw pos = some q) : pos < q ∧ q ≤ raw.length := by
  unfold stepImpSkipStr at h
  by_cases hc : (decide (pos < raw.length) && stepImpByteAt raw pos == 39) = true
  · simp only [hc, ↓reduceIte] at h
    have := skipStrFuel_bounds h; omega
  · simp [hc] at h

private theorem skipParensFuel_add {raw : List UInt8} {f1 f2 pos depth : Nat}
    (hF : raw.length - pos + 1 ≤ f1) :
    stepImpSkipParensFuel raw (f1 + f2) pos depth = stepImpSkipParensFuel raw f1 pos depth := by
  induction f1 generalizing pos depth with
  | zero => omega
  | succ f1 ih =>
    rw [Nat.succ_add]; unfold stepImpSkipParensFuel
    by_cases hd0 : (depth == 0) = true
    · simp [hd0]
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : pos < raw.length
      · simp only [hlt, ↓reduceIte]
        by_cases hq : (stepImpByteAt raw pos == 39) = true
        · simp only [hq, ↓reduceIte]
          cases hS : stepImpSkipStr raw pos with
          | none => rfl
          | some p' =>
            have hB := skipStr_bounds hS
            exact ih (by omega)
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : (stepImpByteAt raw pos == 47 && decide (pos + 1 < raw.length) &&
              stepImpByteAt raw (pos + 1) == 42) = true
          · simp only [hc, ↓reduceIte]
            cases hW : stepImpSkipWs raw pos with
            | none => rfl
            | some p' =>
              have h47 : stepImpByteAt raw pos = 47 :=
                beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
              have hP1 : pos + 1 < raw.length :=
                of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
              have h42 : stepImpByteAt raw (pos + 1) = 42 :=
                beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
              rw [skipWs_step_cmt hP1 h47 h42] at hW
              cases hCm : stepImpSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
              | none => rw [hCm] at hW; cases hW
              | some pc' =>
                rw [hCm] at hW; dsimp only at hW
                have hB1 := skipCmt_bounds hCm
                have hB2 := skipWsFuel_bounds hB1.2 hW
                exact ih (by omega)
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            split
            · exact ih (by omega)
            · split
              · split
                · rfl
                · exact ih (by omega)
              · exact ih (by omega)
      · simp [hlt]

/-! ## 3. Tier A WP Proofs (`1..6, 9, 10`) -/

/-- 1. `brep_stepimp_skip_ws_wp` -/
public theorem brep_stepimp_skip_ws_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpSkipWsSpec xs m Q X →
      Func.wp Γ brep_stepimp_skip_ws.body xs m Q X := by
  dsimp [brep_stepimp_skip_ws]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hPosIn, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_skip_ws_body
  sym => fsteps_nogrp; ftactic =>
  rcases hPosIn with rfl | hStart
  · floop_inv
      (inv := fun (p, d, ()) ml => ml = m ∧ p = stepImpErr ∧ d = 0)
      (μ := fun (_, _, ()) => 0)
    · fjump; exact ⟨rfl, rfl, rfl⟩
    · rename_i hM hPe hDe; subst hPe hDe
      sym =>
        fsteps
        · ftactic =>
          have hErr : stepImpErr.toNat = 2 ^ 64 - 1 := by decide
          omega
        all_goals (ftactic => simpa using hQ)
  · have hPosNe : posBv ≠ stepImpErr := si_bv64_ne_err hStart hMax
    floop_inv
      (inv := fun (p, d, ()) ml =>
        ml = m ∧ p.toNat ≤ raw.length ∧ (d = 0 ∨ d = 1) ∧
        stepImpSkipWs raw posBv.toNat = stepImpSkipWs raw p.toNat ∧
        (d = 1 → stepImpSkipWs raw p.toNat = some p.toNat))
      (μ := fun (p, d, ()) => (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
    · fjump
      exact ⟨rfl, hStart, Or.inl rfl, rfl, fun h => absurd h (by decide)⟩
    · rename_i hM hLe hD hEq hStopD
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hLt : p.toNat < raw.length := by omega
          have hd0 : d = 0 := by assumption
          apply wp_load_buf_byte hBuf hLt
          sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64, i64])
            (P := fun (p', d', ()) ml' =>
              ml' = m ∧ p'.toNat ≤ raw.length ∧ (d' = 0 ∨ d' = 1) ∧
              stepImpSkipWs raw posBv.toNat = stepImpSkipWs raw p'.toNat ∧
              (d' = 1 → stepImpSkipWs raw p'.toNat = some p'.toNat) ∧
              (raw.length - p'.toNat) * 2 + (if d' = 0 then 1 else 0) <
                (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
          · rintro _ ⟨p', d', ⟨⟩⟩ ml' ⟨hml', hL', hD', hEq', hSt', hDec⟩
            dsimp only [Blocks.get]
            exact hM (p', d', ()) ml' hDec ⟨hml', hL', hD', hEq', hSt'⟩
          · intro Jout hJout
            sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [])
              (P := fun () ml1 => ml1 = m ∧
                (stepImpByteAt raw p.toNat = 32 ∨ stepImpByteAt raw p.toNat = 9 ∨
                 stepImpByteAt raw p.toNat = 13 ∨ stepImpByteAt raw p.toNat = 10))
            · intro _ _ ml1 ⟨hml1, hWs⟩; rw [hml1]
              dsimp only [Blocks.get]
              sym => fsteps_nogrp; ftactic =>
              have hp1 := si_bv64_add1 (x := p) (by omega)
              refine ⟨rfl, by omega, Or.inl hd0, ?_, fun h => absurd (hd0 ▸ h) (by decide), ?_⟩
              · rw [hEq, skipWs_step_ws hLt hWs, hp1]
              · rw [hp1, hd0]; simp; omega
            · intro Jws hJws
              sym =>
                fsteps_nogrp
                · ftactic =>
                  exact ⟨rfl, Or.inl (byte_eq_of_sw hLt (by decide) (by assumption))⟩
                · ftactic =>
                  exact ⟨rfl, Or.inr (Or.inl (byte_eq_of_sw hLt (by decide) (by assumption)))⟩
                · ftactic =>
                  exact ⟨rfl, Or.inr (Or.inr (Or.inl
                    (byte_eq_of_sw hLt (by decide) (by assumption))))⟩
                · ftactic =>
                  exact ⟨rfl, Or.inr (Or.inr (Or.inr
                    (byte_eq_of_sw hLt (by decide) (by assumption))))⟩
                · ftactic =>
                  have h32 := byte_ne_of_sw hLt (v := 32) (by decide) (by assumption)
                  have h9 := byte_ne_of_sw hLt (v := 9) (by decide) (by assumption)
                  have h13 := byte_ne_of_sw hLt (v := 13) (by decide) (by assumption)
                  have h10 := byte_ne_of_sw hLt (v := 10) (by decide) (by assumption)
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (p', d', ()) ml' =>
                      ml' = m ∧ p'.toNat ≤ raw.length ∧ (d' = 0 ∨ d' = 1) ∧
                      stepImpSkipWs raw posBv.toNat = stepImpSkipWs raw p'.toNat ∧
                      (d' = 1 → stepImpSkipWs raw p'.toNat = some p'.toNat) ∧
                      (raw.length - p'.toNat) * 2 + (if d' = 0 then 1 else 0) <
                        (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
                  · rintro _ ⟨p', d', ⟨⟩⟩ ml' hP
                    dsimp only [Blocks.get]
                    exact hJout (p', d', ()) ml' hP
                  · intro Jc hJc
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h47 := byte_eq_of_sw hLt (v := 47) (by decide) (by assumption)
                        have hp1 := si_bv64_add1 (x := p) (by omega)
                        have hLt1 : (p + 1).toNat < raw.length := by c0_grind
                        apply wp_load_buf_byte hBuf hLt1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have h42 : stepImpByteAt raw (p.toNat + 1) = 42 := by
                              have h := byte_eq_of_sw hLt1 (v := 42) (by decide) (by assumption)
                              rwa [hp1] at h
                            have hp2 := si_bv64_add2 (x := p) (by omega)
                            floop_inv
                              (inv := fun (pc, cl, ()) mlc =>
                                mlc = m ∧ p.toNat + 2 ≤ pc.toNat ∧ pc.toNat ≤ raw.length ∧
                                (cl = 0 ∨ cl = 1) ∧
                                (cl = 0 → stepImpSkipCmtFuel raw (raw.length - (p.toNat + 2))
                                    (p.toNat + 2) =
                                  stepImpSkipCmtFuel raw (raw.length - pc.toNat) pc.toNat) ∧
                                (cl = 1 → stepImpSkipCmtFuel raw (raw.length - (p.toNat + 2))
                                    (p.toNat + 2) = some pc.toNat))
                              (μ := fun (pc, cl, ()) =>
                                (raw.length - pc.toNat) * 2 + (if cl = 0 then 1 else 0))
                            · fjump
                              exact ⟨rfl, by omega, by omega, Or.inl rfl,
                                fun _ => by rw [hp2], fun h => absurd h (by decide)⟩
                            · rename_i hMc hPcGe hPcLe hCl hC0 hC1
                              sym =>
                                fsteps
                                · ftactic =>
                                  have hcl0 : cl = 0 := by assumption
                                  have hpc1 := si_bv64_add1 (x := pc) (by omega)
                                  have hPcLt1 : (pc + 1).toNat < raw.length := by c0_grind
                                  have hPcLt : pc.toNat < raw.length := by omega
                                  apply wp_load_buf_byte hBuf hPcLt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have hBc42 := byte_eq_of_sw hPcLt (v := 42) (by decide)
                                        (by assumption)
                                      apply wp_load_buf_byte hBuf hPcLt1
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                          have hpc2 := si_bv64_add2 (x := pc) (by omega)
                                          change (raw.length - (pc + 2).toNat) * 2 + _ < _
                                          rw [hpc2, hcl0]; simp; omega
                                        · ftactic =>
                                          have hBc47 : stepImpByteAt raw (pc.toNat + 1) = 47 := by
                                            have h := byte_eq_of_sw hPcLt1 (v := 47)
                                              (by decide) (by assumption)
                                            rwa [hpc1] at h
                                          have hpc2 := si_bv64_add2 (x := pc) (by omega)
                                          have hHit := skipCmt_step_hit (by omega) hBc42 hBc47
                                          refine ⟨rfl, by omega, by omega, Or.inr rfl,
                                            fun h => absurd h (by decide),
                                            fun _ => by rw [hC0 hcl0, hHit, hpc2]⟩
                                        · ftactic =>
                                          change (raw.length - (pc + 1).toNat) * 2 + _ < _
                                          rw [hpc1, hcl0]; simp; omega
                                        · ftactic =>
                                          have hNe47 : stepImpByteAt raw (pc.toNat + 1) ≠ 47 := by
                                            have h := byte_ne_of_sw hPcLt1 (v := 47)
                                              (by decide) (by assumption)
                                            rwa [hpc1] at h
                                          have hMiss := skipCmt_step_miss (by omega)
                                            (fun ⟨_, h⟩ => hNe47 h)
                                          refine ⟨rfl, by omega, by omega, Or.inl hcl0,
                                            fun _ => by rw [hC0 hcl0, hMiss, hpc1],
                                            fun h => absurd (hcl0 ▸ h) (by decide)⟩
                                    · ftactic =>
                                      change (raw.length - (pc + 1).toNat) * 2 + _ < _
                                      rw [hpc1, hcl0]; simp; omega
                                    · ftactic =>
                                      have hNe42 := byte_ne_of_sw hPcLt (v := 42) (by decide)
                                        (by assumption)
                                      have hMiss := skipCmt_step_miss (by omega)
                                        (fun ⟨h, _⟩ => hNe42 h)
                                      refine ⟨rfl, by omega, by omega, Or.inl hcl0,
                                        fun _ => by rw [hC0 hcl0, hMiss, hpc1],
                                        fun h => absurd (hcl0 ▸ h) (by decide)⟩
                                all_goals (ftactic =>
                                  first
                                  | (have hcl0 : cl = 0 := by assumption
                                     have hNone : stepImpSkipCmtFuel raw (raw.length -
                                       (p.toNat + 2))
                                         (p.toNat + 2) = none := by
                                       rw [hC0 hcl0]; exact skipCmt_stop_none (by
                                         have hpc1 := si_bv64_add1 (x := pc) (by omega)
                                         c0_grind)
                                     have hWsNone : stepImpSkipWs raw posBv.toNat = none := by
                                       rw [hEq, skipWs_step_cmt (by omega) h47 h42, hNone]
                                     simpa [hPosNe, hWsNone, stepImpOptOffBv, stepImpErr] using hQ)
                                  | (have hcl1 : cl = 1 := hCl.resolve_left (by assumption)
                                     have hSome := hC1 hcl1
                                     refine ⟨rfl, hPcLe, Or.inl hd0, ?_,
                                       fun h => by rw [hd0] at h; exact absurd h (by decide), ?_⟩
                                     · rw [hEq, skipWs_step_cmt (by omega) h47 h42, hSome]
                                     · rw [hd0]; simp; omega))
                          · ftactic =>
                            have hNe42 : stepImpByteAt raw (p.toNat + 1) ≠ 42 := by
                              have h := byte_ne_of_sw hLt1 (v := 42) (by decide) (by assumption)
                              rwa [hp1] at h
                            refine ⟨rfl, hLe, Or.inr rfl, hEq, fun _ => skipWs_stop hLe
                              (fun _ => ⟨h32, h9, h13, h10, fun ⟨_, _, h⟩ => hNe42 h⟩), ?_⟩
                            rw [hd0]; simp
                      · ftactic =>
                        have hp1 := si_bv64_add1 (x := p) (by omega)
                        refine ⟨rfl, hLe, Or.inr rfl, hEq, fun _ => skipWs_stop hLe
                          (fun _ => ⟨h32, h9, h13, h10, fun ⟨_, h1, _⟩ => by c0_grind⟩), ?_⟩
                        rw [hd0]; simp
                      · ftactic =>
                        have hNe47 := byte_ne_of_sw hLt (v := 47) (by decide) (by assumption)
                        refine ⟨rfl, hLe, Or.inr rfl, hEq, fun _ => skipWs_stop hLe
                          (fun _ => ⟨h32, h9, h13, h10, fun ⟨h, _, _⟩ => hNe47 h⟩), ?_⟩
                        rw [hd0]; simp
        all_goals (ftactic =>
          have hFin : stepImpSkipWs raw posBv.toNat = some p.toNat := by
            by_cases hd0 : d = 0
            · have hGe : p.toNat = raw.length := by c0_grind
              rw [hEq]; exact skipWs_stop hLe (fun h => by omega)
            · have hd1 : d = 1 := hD.resolve_left hd0
              rw [hEq]; exact hStopD hd1
          have hPeq : BitVec.ofNat 64 p.toNat = p := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          simpa [hPosNe, hFin, stepImpOptOffBv, hPeq] using hQ)

/-- 2. `brep_stepimp_skip_str_wp` -/
public theorem brep_stepimp_skip_str_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpSkipStrSpec xs m Q X →
      Func.wp Γ brep_stepimp_skip_str.body xs m Q X := by
  dsimp [brep_stepimp_skip_str]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_skip_str_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNone : stepImpSkipStr raw posBv.toNat = none := by
        unfold stepImpSkipStr; simp [show ¬ (posBv.toNat < raw.length) by omega]
      simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load_buf_byte hBuf hPosLt
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hNe39 := byte_ne_of_sw hPosLt (v := 39) (by decide) (by assumption)
          have hNone : stepImpSkipStr raw posBv.toNat = none := by
            unfold stepImpSkipStr; simp [hPosLt, beq_eq_false_iff_ne.mpr hNe39]
          simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
        · ftactic =>
          have hQ0 := byte_eq_of_sw hPosLt (v := 39) (by decide) (by assumption)
          have hp1 := si_bv64_add1 (x := posBv) (by omega)
          have hStrInit : stepImpSkipStr raw posBv.toNat =
              stepImpSkipStrFuel raw (raw.length - (posBv.toNat + 1)) (posBv.toNat + 1) := by
            unfold stepImpSkipStr; simp [hPosLt, hQ0]
          floop_inv
            (inv := fun (p, ()) ml =>
              ml = m ∧ p.toNat ≤ raw.length ∧
              stepImpSkipStr raw posBv.toNat =
                stepImpSkipStrFuel raw (raw.length - p.toNat) p.toNat)
            (μ := fun (p, ()) => raw.length - p.toNat)
          · fjump; exact ⟨rfl, by omega, by rw [hp1, hStrInit]⟩
          · rename_i hM hLe hEq
            sym =>
              fsteps_nogrp
              · ftactic =>
                apply wp_peel_fwd1; intro Js hJs
                sym => fsteps_nogrp; ftactic =>
                have hLt : p.toNat < raw.length := by c0_grind
                have hSub : raw.length - p.toNat = (raw.length - (p.toNat + 1)) + 1 := by omega
                apply wp_load_buf_byte hBuf hLt
                sym =>
                  fsteps
                  · ftactic =>
                    have hQp := byte_eq_of_sw hLt (v := 39) (by decide) (by assumption)
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have hLt1 : (p + 1).toNat < raw.length := by c0_grind
                    apply wp_load_buf_byte hBuf hLt1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hQp1 : stepImpByteAt raw (p.toNat + 1) = 39 := by
                          have h := byte_eq_of_sw hLt1 (v := 39) (by decide) (by assumption)
                          rwa [hpp1] at h
                        have hpp2 := si_bv64_add2 (x := p) (by omega)
                        apply hJs; apply hM (p + 2, ()) m (by dsimp only; rw [hpp2]; omega)
                        dsimp only
                        refine ⟨rfl, by omega, ?_⟩
                        rw [hEq, hSub]; conv => lhs; unfold stepImpSkipStrFuel
                        simp only [hLt, hQp, show p.toNat + 1 < raw.length by omega, hQp1,
                          ↓reduceIte, show (39 == 39) = true from rfl,
                          show (decide True && true) = true from rfl]
                        have hF2 : raw.length - (p.toNat + 1) =
                            (raw.length - (p.toNat + 2)) + 1 := by omega
                        rw [hpp2, hF2]; exact skipStrFuel_add (Nat.le_refl _)
                      · ftactic =>
                        have hNe1 : stepImpByteAt raw (p.toNat + 1) ≠ 39 := by
                          have h := byte_ne_of_sw hLt1 (v := 39) (by decide) (by assumption)
                          rwa [hpp1] at h
                        have hFin : stepImpSkipStr raw posBv.toNat = some (p.toNat + 1) := by
                          rw [hEq, hSub]; unfold stepImpSkipStrFuel
                          simp [hLt, hQp, show p.toNat + 1 < raw.length by omega,
                            beq_eq_false_iff_ne.mpr hNe1]
                        have hPeq : BitVec.ofNat 64 (p.toNat + 1) = p + 1 := by
                          apply BitVec.eq_of_toNat_eq
                          rw [si_bv64_ofNat_toNat (by omega), hpp1]
                        simpa [hFin, stepImpOptOffBv, hPeq] using hQ
                  · ftactic =>
                    have hQp := byte_eq_of_sw hLt (v := 39) (by decide) (by assumption)
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have hNot1 : ¬ (p.toNat + 1 < raw.length) := by c0_grind
                    have hFin : stepImpSkipStr raw posBv.toNat = some (p.toNat + 1) := by
                      rw [hEq, hSub]; unfold stepImpSkipStrFuel; simp [hLt, hQp, hNot1]
                    have hPeq : BitVec.ofNat 64 (p.toNat + 1) = p + 1 := by
                      apply BitVec.eq_of_toNat_eq
                      rw [si_bv64_ofNat_toNat (by omega), hpp1]
                    simpa [hFin, stepImpOptOffBv, hPeq] using hQ
                  · ftactic =>
                    have hNe := byte_ne_of_sw hLt (v := 39) (by decide) (by assumption)
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    apply hJs; apply hM (p + 1, ()) m (by dsimp only; rw [hpp1]; omega)
                    dsimp only
                    refine ⟨rfl, by omega, ?_⟩
                    rw [hEq, hSub, hpp1]; conv => lhs; unfold stepImpSkipStrFuel
                    simp [hLt, beq_eq_false_iff_ne.mpr hNe]
              · ftactic =>
                have hNone : stepImpSkipStr raw posBv.toNat = none := by
                  rw [hEq, show raw.length - p.toNat = 0 by omega]; rfl
                simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ

/-- 3. `brep_stepimp_skip_parens_wp` -/
public theorem brep_stepimp_skip_parens_wp (Γ : Env)
    (hSkipStr : Γ.Has "brep_stepimp_skip_str" brepStepimpSkipStrSpec)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec) :
    ∀ xs m Q X, brepStepimpSkipParensSpec xs m Q X →
      Func.wp Γ brep_stepimp_skip_parens.body xs m Q X := by
  dsimp [brep_stepimp_skip_parens]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_skip_parens_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNone : stepImpSkipParens raw posBv.toNat = none := by
        unfold stepImpSkipParens; simp [show ¬ (posBv.toNat < raw.length) by omega]
      simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load_buf_byte hBuf hPosLt
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hNe40 := byte_ne_of_sw hPosLt (v := 40) (by decide) (by assumption)
          have hNone : stepImpSkipParens raw posBv.toNat = none := by
            unfold stepImpSkipParens; simp [hPosLt, beq_eq_false_iff_ne.mpr hNe40]
          simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
        · ftactic =>
          have hO0 := byte_eq_of_sw hPosLt (v := 40) (by decide) (by assumption)
          have hp1 := si_bv64_add1 (x := posBv) (by omega)
          have hParInit : stepImpSkipParens raw posBv.toNat =
              stepImpSkipParensFuel raw (raw.length - (posBv.toNat + 1) + 1) (posBv.toNat +
                1) 1 := by
            unfold stepImpSkipParens; simp [hPosLt, hO0]
          floop_inv
            (inv := fun (p, dp, ()) ml =>
              ml = m ∧ p.toNat ≤ raw.length ∧ dp.toNat ≤ p.toNat + 1 ∧
              stepImpSkipParens raw posBv.toNat =
                stepImpSkipParensFuel raw (raw.length - p.toNat + 1) p.toNat dp.toNat)
            (μ := fun (p, _, ()) => raw.length - p.toNat)
          · fjump
            refine ⟨rfl, by rw [hp1]; omega, by rw [hp1]; change 1 ≤ posBv.toNat + 1 + 1; omega, ?_⟩
            rw [hp1, hParInit]; rfl
          · rename_i hM hLe hDpLe hEq
            sym =>
              fsteps
              · ftactic =>
                have hLt : p.toNat < raw.length := by c0_grind
                have hDpPos : dp.toNat > 0 := by c0_grind
                have hSub : raw.length - p.toNat + 1 = (raw.length - (p.toNat + 1) + 1) + 1 := by
                  omega
                have hDpNe0 : (dp.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
                apply wp_load_buf_byte hBuf hLt
                sym => fsteps_nogrp; ftactic =>
                apply wp_peel_fwd2; intro Js hJs
                sym =>
                  fsteps
                  · ftactic =>
                    have hQp := byte_eq_of_sw hLt (v := 39) (by decide) (by assumption)
                    apply wp_call_stepimp_skip_str hSkipStr hLen hBuf
                    dsimp only [Arg.val]
                    cases hS : stepImpSkipStr raw p.toNat with
                    | none =>
                      simp only [stepImpOptOffBv, stepImpErr]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hNone : stepImpSkipParens raw posBv.toNat = none := by
                            rw [hEq, hSub]; unfold stepImpSkipParensFuel
                            simp [hDpNe0, hLt, hQp, hS]
                          simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
                    | some q =>
                      simp only [stepImpOptOffBv]
                      have hQb := skipStr_bounds hS
                      have hQne := si_bv64_ofNat_ne_err hQb.2 hMax
                      have hQnat := si_bv64_ofNat_toNat (n := q) (by omega)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply hJs; apply hM (BitVec.ofNat 64 q, dp, ()) m
                            (by dsimp only; rw [hQnat]; omega)
                          dsimp only
                          refine ⟨rfl, by rw [hQnat]; exact hQb.2, by rw [hQnat]; omega, ?_⟩
                          rw [hEq, hSub]; conv => lhs; unfold stepImpSkipParensFuel
                          simp only [hDpNe0, Bool.false_eq_true, ↓reduceIte, hLt, hQp,
                            show (39 == 39) = true from rfl, hS, hQnat]
                          have hF : raw.length - (p.toNat + 1) + 1 =
                              (raw.length - q + 1) + (q - (p.toNat + 1)) := by omega
                          rw [hF]; exact skipParensFuel_add (Nat.le_refl _)
                  · ftactic =>
                    have h47 := byte_eq_of_sw hLt (v := 47) (by decide) (by assumption)
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have hLt1 : (p + 1).toNat < raw.length := by c0_grind
                    apply wp_load_buf_byte hBuf hLt1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h42 : stepImpByteAt raw (p.toNat + 1) = 42 := by
                          have h := byte_eq_of_sw hLt1 (v := 42) (by decide) (by assumption)
                          rwa [hpp1] at h
                        have hpNe := si_bv64_ne_err hLe hMax
                        apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf (Or.inr hLe)
                        dsimp only; simp only [hpNe, ↓reduceIte]
                        cases hW : stepImpSkipWs raw p.toNat with
                        | none =>
                          simp only [stepImpOptOffBv, stepImpErr]
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hNone : stepImpSkipParens raw posBv.toNat = none := by
                                rw [hEq, hSub]; unfold stepImpSkipParensFuel
                                simp [hDpNe0, hLt, h47, show p.toNat + 1 < raw.length by omega,
                                  h42, hW]
                              simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
                        | some q =>
                          simp only [stepImpOptOffBv]
                          have hQb : p.toNat + 2 ≤ q ∧ q ≤ raw.length := by
                            rw [skipWs_step_cmt (by omega) h47 h42] at hW
                            cases hC : stepImpSkipCmtFuel raw (raw.length - (p.toNat + 2))
                                (p.toNat + 2) with
                            | none => rw [hC] at hW; cases hW
                            | some pc' =>
                              rw [hC] at hW; dsimp only at hW
                              have h1 := skipCmt_bounds hC
                              have h2 := skipWsFuel_bounds h1.2 hW; omega
                          have hQne := si_bv64_ofNat_ne_err hQb.2 hMax
                          have hQnat := si_bv64_ofNat_toNat (n := q) (by omega)
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply hJs; apply hM (BitVec.ofNat 64 q, dp, ()) m
                                (by dsimp only; rw [hQnat]; omega)
                              dsimp only
                              refine ⟨rfl, by rw [hQnat]; exact hQb.2, by rw [hQnat]; omega, ?_⟩
                              rw [hEq, hSub]; conv => lhs; unfold stepImpSkipParensFuel
                              simp only [hDpNe0, Bool.false_eq_true, ↓reduceIte, hLt, h47,
                                show p.toNat + 1 < raw.length by omega, h42,
                                show (47 == 39) = false from rfl,
                                show (47 == 47 && decide True && 42 == 42) = true from rfl,
                                hW, hQnat]
                              have hF : raw.length - (p.toNat + 1) + 1 =
                                  (raw.length - q + 1) + (q - (p.toNat + 1)) := by omega
                              rw [hF]; exact skipParensFuel_add (Nat.le_refl _)
                      · ftactic =>
                        have hNe42 : stepImpByteAt raw (p.toNat + 1) ≠ 42 := by
                          have h := byte_ne_of_sw hLt1 (v := 42) (by decide) (by assumption)
                          rwa [hpp1] at h
                        sym =>
                          fsteps
                          ftactic =>
                            apply hJs; apply hM (p + 1, dp, ()) m (by dsimp only; rw [hpp1]; omega)
                            dsimp only
                            refine ⟨rfl, by omega, by omega, ?_⟩
                            rw [hEq, hSub, hpp1]; conv => lhs; unfold stepImpSkipParensFuel
                            simp [hDpNe0, hLt, h47, show p.toNat + 1 < raw.length by omega,
                              beq_eq_false_iff_ne.mpr hNe42]
                  · ftactic =>
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have h47 := byte_eq_of_sw hLt (v := 47) (by decide) (by assumption)
                    have hNot1 : ¬ (p.toNat + 1 < raw.length) := by c0_grind
                    apply hJs; apply hM (p + 1, dp, ()) m (by dsimp only; rw [hpp1]; omega)
                    dsimp only
                    refine ⟨rfl, by omega, by omega, ?_⟩
                    rw [hEq, hSub, hpp1]; conv => lhs; unfold stepImpSkipParensFuel
                    simp [hDpNe0, hLt, h47, hNot1]
                  · ftactic =>
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have h40 := byte_eq_of_sw hLt (v := 40) (by decide) (by assumption)
                    have hdp1 := si_bv64_add1 (x := dp) (by omega)
                    apply hJs; apply hM (p + 1, dp + 1, ()) m (by dsimp only; rw [hpp1]; omega)
                    dsimp only
                    refine ⟨rfl, by omega, by omega, ?_⟩
                    rw [hEq, hSub, hpp1, hdp1]; conv => lhs; unfold stepImpSkipParensFuel
                    simp [hDpNe0, hLt, h40]
                  · ftactic =>
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have h41 := byte_eq_of_sw hLt (v := 41) (by decide) (by assumption)
                    have hdpSub : (dp - 1).toNat = dp.toNat - 1 := by c0_grind
                    apply hJs; apply hM (p + 1, dp - 1, ()) m (by dsimp only; rw [hpp1]; omega)
                    dsimp only
                    refine ⟨rfl, by omega, by omega, ?_⟩
                    rw [hEq, hSub, hpp1, hdpSub]; conv => lhs; unfold stepImpSkipParensFuel
                    simp only [hDpNe0, Bool.false_eq_true, ↓reduceIte, hLt, h41,
                      show (41 == 39) = false from rfl, show (41 == 47) = false from rfl,
                      Bool.false_and, show (41 == 40) = false from rfl,
                      show (41 == 41) = true from rfl]
                    by_cases hd1 : dp.toNat = 1
                    · simp [hd1]; unfold stepImpSkipParensFuel; simp
                    · simp [beq_eq_false_iff_ne.mpr hd1]
                  · ftactic =>
                    have hpp1 := si_bv64_add1 (x := p) (by omega)
                    have hNe39 := byte_ne_of_sw hLt (v := 39) (by decide) (by assumption)
                    have hNe47 := byte_ne_of_sw hLt (v := 47) (by decide) (by assumption)
                    have hNe40 := byte_ne_of_sw hLt (v := 40) (by decide) (by assumption)
                    have hNe41 := byte_ne_of_sw hLt (v := 41) (by decide) (by assumption)
                    apply hJs; apply hM (p + 1, dp, ()) m (by dsimp only; rw [hpp1]; omega)
                    dsimp only
                    refine ⟨rfl, by omega, by omega, ?_⟩
                    rw [hEq, hSub, hpp1]; conv => lhs; unfold stepImpSkipParensFuel
                    simp [hDpNe0, hLt, beq_eq_false_iff_ne.mpr hNe39,
                      beq_eq_false_iff_ne.mpr hNe47,
                      beq_eq_false_iff_ne.mpr hNe40, beq_eq_false_iff_ne.mpr hNe41]
              all_goals (ftactic =>
                first
                | (have hDpNe0 : (dp.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by c0_grind)
                   have hNotLt : ¬ (p.toNat < raw.length) := by c0_grind
                   have hNone : stepImpSkipParens raw posBv.toNat = none := by
                     rw [hEq]; unfold stepImpSkipParensFuel; simp [hDpNe0, hNotLt]
                   simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
                | (have hDp0 : dp.toNat = 0 := by c0_grind
                   have hFin : stepImpSkipParens raw posBv.toNat = some p.toNat := by
                     rw [hEq]; unfold stepImpSkipParensFuel; simp [hDp0]
                   have hPeq : BitVec.ofNat 64 p.toNat = p := by
                     rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                   simpa [hFin, stepImpOptOffBv, hPeq] using hQ))

/-- 4. `brep_stepimp_match_chunk_wp` -/
public theorem brep_stepimp_match_chunk_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpMatchChunkSpec xs m Q X →
      Func.wp Γ brep_stepimp_match_chunk.body xs m Q X := by
  dsimp [brep_stepimp_match_chunk]
  rintro ⟨bufPtr, lenBv, posBv, pkBv, nBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_match_chunk_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hEq : posBv = stepImpErr := by assumption
      simpa [hEq, stepImpErr] using hQ
    · ftactic =>
      have hPosNe : posBv ≠ stepImpErr := by assumption
      have hN8 : ¬ (nBv.toNat ≤ 8) := by c0_grind
      have hNone : stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat = none := by
        unfold stepImpMatchChunk; simp [hN8]
      simpa [hPosNe, hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hPosNe : posBv ≠ stepImpErr := by assumption
      have hNLen : ¬ (nBv.toNat ≤ raw.length) := by c0_grind
      have hNone : stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat = none := by
        unfold stepImpMatchChunk; simp [hNLen]
      simpa [hPosNe, hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hPosNe : posBv ≠ stepImpErr := by assumption
      have hNLen : nBv.toNat ≤ raw.length := by c0_grind
      have hSub : (lenBv - nBv).toNat = raw.length - nBv.toNat := by c0_grind
      have hPosGt : ¬ (posBv.toNat ≤ raw.length - nBv.toNat) := by c0_grind
      have hNone : stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat = none := by
        unfold stepImpMatchChunk; simp [hPosGt]
      simpa [hPosNe, hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hPosNe : posBv ≠ stepImpErr := by assumption
      have hN8 : nBv.toNat ≤ 8 := by c0_grind
      have hNLen : nBv.toNat ≤ raw.length := by c0_grind
      have hSub : (lenBv - nBv).toNat = raw.length - nBv.toNat := by c0_grind
      have hPosLe : posBv.toNat ≤ raw.length - nBv.toNat := by c0_grind
      floop_inv
        (inv := fun (k, v, ()) ml =>
          ml = m ∧ k.toNat ≤ nBv.toNat ∧
          stepImpMatchChunkAux raw posBv.toNat pkBv.toNat 0 nBv.toNat =
            stepImpMatchChunkAux raw posBv.toNat v.toNat k.toNat (nBv.toNat - k.toNat))
        (μ := fun (k, _, ()) => nBv.toNat - k.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, by simp⟩
      · rename_i hM hkLe hAuxEq
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hkLt : k.toNat < nBv.toNat := by c0_grind
            have hIdx : (posBv + k).toNat = posBv.toNat + k.toNat := by c0_grind
            have hRemEq : nBv.toNat - k.toNat = (nBv.toNat - (k.toNat + 1)) + 1 := by omega
            apply wp_load_buf_byte hBuf (by omega)
            have hB : (BitVec.setWidth 64 (raw[(posBv + k).toNat]'(by omega)).toBitVec).toNat =
                stepImpByteAt raw (posBv.toNat + k.toNat) := by
              rw [si_bv64_byte_load (hi := (by omega : (posBv + k).toNat < raw.length)), hIdx]
            have hAnd : (v &&& 0xFF).toNat = v.toNat % 256 := by c0_grind
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hNeBv : BitVec.setWidth 64 (raw[(posBv + k).toNat]'(by omega)).toBitVec ≠
                    (v &&& 0xFF) := by assumption
                have hNe : stepImpByteAt raw (posBv.toNat + k.toNat) ≠ v.toNat % 256 := by
                  intro heq; apply hNeBv; apply BitVec.eq_of_toNat_eq; rw [hB, hAnd, heq]
                have hFalse : stepImpMatchChunkAux raw posBv.toNat pkBv.toNat 0 nBv.toNat =
                  false := by
                  rw [hAuxEq, hRemEq]; unfold stepImpMatchChunkAux
                  simp [beq_eq_false_iff_ne.mpr hNe]
                have hNone : stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat = none := by
                  unfold stepImpMatchChunk; simp [hFalse]
                simpa [hPosNe, hNone, stepImpOptOffBv, stepImpErr] using hQ
              · ftactic =>
                have hk1 := si_bv64_add1 (x := k) (by omega)
                change nBv.toNat - (k + 1).toNat < nBv.toNat - k.toNat
                rw [hk1]; omega
              · ftactic =>
                have hEqBv : BitVec.setWidth 64 (raw[(posBv + k).toNat]'(by omega)).toBitVec =
                    (v &&& 0xFF) := by assumption
                have hEqB : stepImpByteAt raw (posBv.toNat + k.toNat) = v.toNat % 256 := by
                  rw [← hB, hEqBv, hAnd]
                have hShr : (v >>> 8).toNat = v.toNat / 256 := by c0_grind
                have hk1 := si_bv64_add1 (x := k) (by omega)
                refine ⟨rfl, by omega, ?_⟩
                rw [hk1, hShr, hAuxEq, hRemEq]; conv => lhs; unfold stepImpMatchChunkAux
                simp [hEqB]
          · ftactic =>
            have hkEq : k.toNat = nBv.toNat := by c0_grind
            have hTrue : stepImpMatchChunkAux raw posBv.toNat pkBv.toNat 0 nBv.toNat = true := by
              rw [hAuxEq, hkEq, Nat.sub_self]; rfl
            have hSome : stepImpMatchChunk raw posBv.toNat pkBv.toNat nBv.toNat =
                some (posBv.toNat + nBv.toNat) := by
              unfold stepImpMatchChunk; simp [hN8, hNLen, hPosLe, hTrue]
            have hSum : BitVec.ofNat 64 (posBv.toNat + nBv.toNat) = posBv + nBv := by
              apply BitVec.eq_of_toNat_eq
              rw [si_bv64_ofNat_toNat (by omega)]; c0_grind
            simpa [hPosNe, hSome, stepImpOptOffBv, hSum] using hQ

/-- 5. `brep_stepimp_u64_end_wp` -/
public theorem brep_stepimp_u64_end_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpU64EndSpec xs m Q X →
      Func.wp Γ brep_stepimp_u64_end.body xs m Q X := by
  dsimp [brep_stepimp_u64_end]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_u64_end_body
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (p, d, ()) ml =>
      ml = m ∧ posBv.toNat ≤ p.toNat ∧ p.toNat - posBv.toNat ≤ 18 ∧ (d = 0 ∨ d = 1) ∧
      (d = 0 → stepImpU64End raw posBv.toNat =
        stepImpU64EndFuel raw posBv.toNat (19 - (p.toNat - posBv.toNat)) p.toNat) ∧
      (d = 1 → stepImpU64End raw posBv.toNat =
        if p.toNat = posBv.toNat then none else some p.toNat))
    (μ := fun (p, d, ()) => (19 - (p.toNat - posBv.toNat)) * 2 + (if d = 0 then 1 else 0))
  · fjump
    exact ⟨rfl, Nat.le_refl _, by omega, Or.inl rfl, fun _ => by simp [stepImpU64End],
      fun h => absurd h (by decide)⟩
  · rename_i hM hGe hDiff18 hD hEq0 hEq1
    sym =>
      fsteps
      · ftactic =>
        have hLt : p.toNat < raw.length := by c0_grind
        have hd0 : d = 0 := by assumption
        have hF : 19 - (p.toNat - posBv.toNat) = (19 - (p.toNat + 1 - posBv.toNat)) + 1 := by omega
        apply wp_load_buf_byte hBuf hLt
        have hBp := si_bv64_byte_load hLt
        sym =>
          fsteps
          · ftactic =>
            have hDigP : 48 ≤ stepImpByteAt raw p.toNat ∧ stepImpByteAt raw p.toNat ≤ 57 := by
              rw [← hBp]
              have h1 : ¬ (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat <
                  (48 : BitVec 64).toNat := by c0_grind
              have h2 : ¬ (57 : BitVec 64).toNat <
                  (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat := by c0_grind
              have h48 : (48 : BitVec 64).toNat = 48 := rfl
              have h57 : (57 : BitVec 64).toNat = 57 := rfl
              omega
            have hp1 := si_bv64_add1 (x := p) (by omega)
            have hSub1 : (p + 1 - posBv).toNat = p.toNat + 1 - posBv.toNat := by c0_grind
            have hGt18 : p.toNat + 1 - posBv.toNat > 18 := by c0_grind
            have hNone : stepImpU64End raw posBv.toNat = none := by
              rw [hEq0 hd0, hF]; unfold stepImpU64EndFuel
              simp [hLt, hDigP.1, hDigP.2, hGt18]
            simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
          · ftactic =>
            have hp1 := si_bv64_add1 (x := p) (by omega)
            change (19 - ((p + 1).toNat - posBv.toNat)) * 2 + _ < _
            rw [hp1, hd0]; simp; omega
          · ftactic =>
            have hDigP : 48 ≤ stepImpByteAt raw p.toNat ∧ stepImpByteAt raw p.toNat ≤ 57 := by
              rw [← hBp]
              have h1 : ¬ (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat <
                  (48 : BitVec 64).toNat := by c0_grind
              have h2 : ¬ (57 : BitVec 64).toNat <
                  (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat := by c0_grind
              have h48 : (48 : BitVec 64).toNat = 48 := rfl
              have h57 : (57 : BitVec 64).toNat = 57 := rfl
              omega
            have hp1 := si_bv64_add1 (x := p) (by omega)
            have hSub1 : (p + 1 - posBv).toNat = p.toNat + 1 - posBv.toNat := by c0_grind
            have hLe18 : p.toNat + 1 - posBv.toNat ≤ 18 := by c0_grind
            refine ⟨rfl, by omega, by omega, Or.inl hd0, fun _ => ?_,
              fun h => absurd (hd0 ▸ h) (by decide)⟩
            rw [hp1, hEq0 hd0, hF]; conv => lhs; unfold stepImpU64EndFuel
            simp [hLt, hDigP.1, hDigP.2, show ¬ (p.toNat + 1 - posBv.toNat > 18) by omega]
          · ftactic =>
            change _ + (if (1 : BitVec 64) = 0 then 1 else 0) < _ + (if d = 0 then 1 else 0)
            rw [hd0]; simp
          · ftactic =>
            have hGt57 : ¬ (stepImpByteAt raw p.toNat ≤ 57) := by
              have h2 : (57 : BitVec 64).toNat <
                  (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat := by c0_grind
              have h57 : (57 : BitVec 64).toNat = 57 := rfl
              rw [hBp] at h2; omega
            refine ⟨rfl, hGe, hDiff18, Or.inr rfl, fun h => absurd h (by decide), fun _ => ?_⟩
            rw [hEq0 hd0, hF]; unfold stepImpU64EndFuel
            simp only [hLt, hGt57, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hEqP : p.toNat = posBv.toNat
            · simp [hEqP]
            · simp [beq_eq_false_iff_ne.mpr hEqP, hEqP]
          · ftactic =>
            change _ + (if (1 : BitVec 64) = 0 then 1 else 0) < _ + (if d = 0 then 1 else 0)
            rw [hd0]; simp
          · ftactic =>
            have hLt48 : ¬ (48 ≤ stepImpByteAt raw p.toNat) := by
              have h1 : (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat <
                  (48 : BitVec 64).toNat := by c0_grind
              have h48 : (48 : BitVec 64).toNat = 48 := rfl
              rw [hBp] at h1; omega
            refine ⟨rfl, hGe, hDiff18, Or.inr rfl, fun h => absurd h (by decide), fun _ => ?_⟩
            rw [hEq0 hd0, hF]; unfold stepImpU64EndFuel
            simp only [hLt, hLt48, decide_false, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            by_cases hEqP : p.toNat = posBv.toNat
            · simp [hEqP]
            · simp [beq_eq_false_iff_ne.mpr hEqP, hEqP]
      all_goals (ftactic =>
        first
        | (have hEqP : p.toNat = posBv.toNat := by
             have : p = posBv := by assumption
             rw [this]
           have hNone : stepImpU64End raw posBv.toNat = none := by
             by_cases hd0 : d = 0
             · have hNotLt : ¬ (p.toNat < raw.length) := by c0_grind
               have hF : 19 - (p.toNat - posBv.toNat) = 18 + 1 := by omega
               rw [hEq0 hd0, hF]; unfold stepImpU64EndFuel
               simp [hNotLt]; simp [hEqP]
             · have hd1 : d = 1 := hD.resolve_left hd0
               rw [hEq1 hd1]; simp [hEqP]
           simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
        | (have hNeP : p.toNat ≠ posBv.toNat := by
             intro h; exact absurd (BitVec.eq_of_toNat_eq h) (by assumption)
           have hSome : stepImpU64End raw posBv.toNat = some p.toNat := by
             by_cases hd0 : d = 0
             · have hNotLt : ¬ (p.toNat < raw.length) := by c0_grind
               have hF : 19 - (p.toNat - posBv.toNat) = (18 - (p.toNat - posBv.toNat)) + 1 := by
                 omega
               rw [hEq0 hd0, hF]; unfold stepImpU64EndFuel
               simp [hNotLt, beq_eq_false_iff_ne.mpr hNeP]
             · have hd1 : d = 1 := hD.resolve_left hd0
               rw [hEq1 hd1]; simp [hNeP]
           have hPeq : BitVec.ofNat 64 p.toNat = p := by
             rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
           simpa [hSome, stepImpOptOffBv, hPeq] using hQ))

/-- 6. `brep_stepimp_u64_val_wp` -/
public theorem brep_stepimp_u64_val_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpU64ValSpec xs m Q X →
      Func.wp Γ brep_stepimp_u64_val.body xs m Q X := by
  dsimp [brep_stepimp_u64_val]
  rintro ⟨bufPtr, stBv, enBv, ⟨⟩⟩ m Q X ⟨raw, hBuf, hLe, hEn, h18, hDigs, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_u64_val_body
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (acc, i, ()) ml =>
      ml = m ∧ stBv.toNat ≤ i.toNat ∧ i.toNat ≤ enBv.toNat ∧
      BitVec.ofNat 64 (stepImpU64Val raw stBv.toNat enBv.toNat) =
        BitVec.ofNat 64 (stepImpU64ValAux raw (enBv.toNat - i.toNat) i.toNat acc.toNat))
    (μ := fun (_, i, ()) => enBv.toNat - i.toNat)
  · fjump; exact ⟨rfl, Nat.le_refl _, hLe, rfl⟩
  · rename_i hM hiGe hiLe hAccEq
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiLt : i.toNat < enBv.toNat := by c0_grind
        have hiRaw : i.toNat < raw.length := by omega
        have hSub : enBv.toNat - i.toNat = (enBv.toNat - (i.toNat + 1)) + 1 := by omega
        apply wp_load_buf_byte hBuf hiRaw
        have hBi := si_bv64_byte_load hiRaw
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hi1 := si_bv64_add1 (x := i) (by omega)
            change enBv.toNat - (i + 1).toNat < enBv.toNat - i.toNat
            rw [hi1]; omega
          · ftactic =>
            have hi1 := si_bv64_add1 (x := i) (by omega)
            refine ⟨rfl, by omega, by omega, ?_⟩
            rw [hAccEq, hSub]; conv => lhs; unfold stepImpU64ValAux
            have hModAcc : ∀ n a b,
                BitVec.ofNat 64 (stepImpU64ValAux raw n a b) =
                BitVec.ofNat 64 (stepImpU64ValAux raw n a (b % 2 ^ 64)) := by
              intro n
              induction n with
              | zero =>
                intro a b; unfold stepImpU64ValAux
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
              | succ n ihn =>
                intro a b; unfold stepImpU64ValAux
                rw [ihn (a + 1), ihn (a + 1) (b % 2 ^ 64 * 10 + (stepImpByteAt raw a - 48))]
                congr 1; congr 1
                have hM1 : (b * 10 + (stepImpByteAt raw a - 48)) % 2 ^ 64 =
                    (b % 2 ^ 64 * 10 + (stepImpByteAt raw a - 48)) % 2 ^ 64 := by
                  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (b % 2 ^ 64 * 10),
                    Nat.mul_mod (b % 2 ^ 64), Nat.mod_mod]
                rw [hM1]
            have hStepEq : (acc * 10 +
                (BitVec.setWidth 64 (raw[i.toNat]'hiRaw).toBitVec - 48)).toNat =
                (acc.toNat * 10 + (stepImpByteAt raw i.toNat - 48)) % 2 ^ 64 := by
              have hGe48 : 48 ≤ stepImpByteAt raw i.toNat := hDigs i.toNat hiGe hiLt
              have hSub48 : (BitVec.setWidth 64 (raw[i.toNat]'hiRaw).toBitVec - 48).toNat =
                  stepImpByteAt raw i.toNat - 48 := by
                rw [BitVec.toNat_sub_of_le (by
                  change (48 : BitVec 64).toNat ≤
                    (BitVec.setWidth 64 (raw[i.toNat]'hiRaw).toBitVec).toNat
                  rw [hBi]; exact hGe48), hBi]; rfl
              rw [BitVec.toNat_add, BitVec.toNat_mul, hSub48]
              have h10 : (10 : BitVec 64).toNat = 10 := rfl
              rw [h10, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [hi1, hStepEq, ← hModAcc]
      · ftactic =>
        have hiEq : i.toNat = enBv.toNat := by c0_grind
        have hFin : BitVec.ofNat 64 (stepImpU64Val raw stBv.toNat enBv.toNat) = acc := by
          rw [hAccEq, hiEq, Nat.sub_self]; unfold stepImpU64ValAux
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        simpa [hFin] using hQ

/-- 9. `brep_stepimp_pack_kw_wp` -/
public theorem brep_stepimp_pack_kw_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpPackKwSpec xs m Q X →
      Func.wp Γ brep_stepimp_pack_kw.body xs m Q X := by
  dsimp [brep_stepimp_pack_kw]
  rintro ⟨bufPtr, stBv, klBv, wiBv, ⟨⟩⟩ m Q X ⟨raw, hBuf, hBnd, hW, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_pack_kw_body
  have hBase : (wiBv * 8).toNat = wiBv.toNat * 8 := by c0_grind
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hGe : wiBv.toNat * 8 ≥ klBv.toNat := by c0_grind
      have hZero : stepImpPackKw raw stBv.toNat klBv.toNat wiBv.toNat = 0 := by
        unfold stepImpPackKw; simp [hGe]
      simpa [hZero] using hQ
    · ftactic =>
      have hLtBase : wiBv.toNat * 8 < klBv.toNat := by c0_grind
      have hSub : (klBv - wiBv * 8).toNat = klBv.toNat - wiBv.toNat * 8 := by c0_grind
      apply wp_join_state1 (fun rem : BitVec 64 => rem)
        (fun rem ml => ml = m ∧ rem.toNat = min 8 (klBv.toNat - wiBv.toNat * 8))
      · intro _ rem ml ⟨hml, hRemEq⟩; rw [hml]
        sym => fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (acc, k, ()) ml2 =>
            ml2 = m ∧ k.toNat ≤ rem.toNat ∧
            BitVec.ofNat 64 (stepImpPackKw raw stBv.toNat klBv.toNat wiBv.toNat) =
              BitVec.ofNat 64 (stepImpPackKwAux raw (stBv.toNat + wiBv.toNat * 8)
                k.toNat (rem.toNat - k.toNat) acc.toNat))
          (μ := fun (_, k, ()) => rem.toNat - k.toNat)
        · fjump
          refine ⟨rfl, Nat.zero_le _, ?_⟩
          unfold stepImpPackKw
          simp [show ¬ (wiBv.toNat * 8 ≥ klBv.toNat) by omega, hRemEq]
        · rename_i hM hkLe hAccEq
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hkLt : k.toNat < rem.toNat := by c0_grind
              have hkLt8 : k.toNat < 8 := by omega
              have hIdx : (stBv + wiBv * 8 + k).toNat =
                  stBv.toNat + wiBv.toNat * 8 + k.toNat := by c0_grind
              have hSubR : rem.toNat - k.toNat = (rem.toNat - (k.toNat + 1)) + 1 := by omega
              apply wp_load_buf_byte hBuf (by omega)
              have hBk : (BitVec.setWidth 64
                  (raw[(stBv + wiBv * 8 + k).toNat]'(by omega)).toBitVec).toNat =
                  stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 + k.toNat) := by
                rw [si_bv64_byte_load
                  (hi := (by omega : (stBv + wiBv * 8 + k).toNat < raw.length)), hIdx]
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hk1 := si_bv64_add1 (x := k) (by omega)
                  change rem.toNat - (k + 1).toNat < rem.toNat - k.toNat
                  rw [hk1]; omega
                · ftactic =>
                  have hk1 := si_bv64_add1 (x := k) (by omega)
                  have hSh : (k * 8).toNat = k.toNat * 8 := by c0_grind
                  have hOrEq : (acc ||| (BitVec.setWidth 64
                      (raw[(stBv + wiBv * 8 + k).toNat]'(by omega)).toBitVec <<<
                        ((k * 8).toNat % 64))).toNat =
                      acc.toNat ||| (stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 + k.toNat) <<<
                        (k.toNat * 8)) := by
                    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, hSh,
                      Nat.mod_eq_of_lt (by omega : k.toNat * 8 < 64), hBk]
                    have hSmall : stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 + k.toNat) <<<
                        (k.toNat * 8) < 2 ^ 64 := by
                      have hb256 : stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 +
                        k.toNat) < 256 :=
                        UInt8.toNat_lt _
                      rw [Nat.shiftLeft_eq]
                      have hP : 2 ^ (k.toNat * 8) ≤ 2 ^ 56 :=
                        Nat.pow_le_pow_right (by decide) (by omega)
                      have hM2 : stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 + k.toNat) *
                          2 ^ (k.toNat * 8) < 256 * 2 ^ 56 := by
                        calc stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 + k.toNat) *
                              2 ^ (k.toNat * 8)
                            ≤ stepImpByteAt raw (stBv.toNat + wiBv.toNat * 8 + k.toNat) * 2 ^ 56 :=
                              Nat.mul_le_mul_left _ hP
                          _ < 256 * 2 ^ 56 := Nat.mul_lt_mul_of_pos_right hb256 (by decide)
                      omega
                    rw [Nat.mod_eq_of_lt hSmall]
                  refine ⟨rfl, by omega, ?_⟩
                  rw [hk1, hOrEq, hAccEq, hSubR]; conv => lhs; unfold stepImpPackKwAux
            · ftactic =>
              have hkEq : k.toNat = rem.toNat := by c0_grind
              have hFin : BitVec.ofNat 64 (stepImpPackKw raw stBv.toNat klBv.toNat wiBv.toNat) =
                  acc := by
                rw [hAccEq, hkEq, Nat.sub_self]; unfold stepImpPackKwAux
                rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
              simpa [hFin] using hQ
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by c0_grind⟩
          · ftactic => exact ⟨rfl, by c0_grind⟩

/-- 10. `brep_stepimp_kw_end_wp` -/
public theorem brep_stepimp_kw_end_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpKwEndSpec xs m Q X →
      Func.wp Γ brep_stepimp_kw_end.body xs m Q X := by
  dsimp [brep_stepimp_kw_end]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, hLen, hBuf, hQ⟩
  have hMax := hBuf.1
  have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_kw_end_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNone : stepImpKwEnd raw posBv.toNat = none := by
        unfold stepImpKwEnd; simp [show ¬ (posBv.toNat < raw.length) by c0_grind]
      simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by c0_grind
      apply wp_load_buf_byte hBuf hPosLt
      have hB0 := si_bv64_byte_load hPosLt
      sym =>
        fsteps
        all_goals try (ftactic =>
          have hNone : stepImpKwEnd raw posBv.toNat = none := by
            unfold stepImpKwEnd
            have hNotA : ¬ ((65 ≤ stepImpByteAt raw posBv.toNat ∧
                stepImpByteAt raw posBv.toNat ≤ 90) ∨ stepImpByteAt raw posBv.toNat = 95) := by
              rw [← hB0]; c0_grind
            have hBF : (decide (65 ≤ stepImpByteAt raw posBv.toNat) &&
                decide (stepImpByteAt raw posBv.toNat ≤ 90) ||
                stepImpByteAt raw posBv.toNat == 95) = false := by
              by_cases h65 : 65 ≤ stepImpByteAt raw posBv.toNat
              · simp [h65, show ¬ (stepImpByteAt raw posBv.toNat ≤ 90) by omega,
                  beq_eq_false_iff_ne.mpr (by omega : stepImpByteAt raw posBv.toNat ≠ 95)]
              · simp [h65, beq_eq_false_iff_ne.mpr (by omega : stepImpByteAt raw posBv.toNat ≠ 95)]
            simp [hPosLt, hBF]
          simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ)
        all_goals (ftactic =>
          have hOk0 : (decide (65 ≤ stepImpByteAt raw posBv.toNat) &&
              decide (stepImpByteAt raw posBv.toNat ≤ 90) ||
              stepImpByteAt raw posBv.toNat == 95) = true := by
            have hOr : (65 ≤ stepImpByteAt raw posBv.toNat ∧
                stepImpByteAt raw posBv.toNat ≤ 90) ∨ stepImpByteAt raw posBv.toNat = 95 := by
              rw [← hB0]; c0_grind
            rcases hOr with ⟨h65, h90⟩ | h95
            · simp [h65, h90]
            · simp [h95]
          have hp1 := si_bv64_add1 (x := posBv) (by omega)
          have hKwInit : stepImpKwEnd raw posBv.toNat =
              some (stepImpKwEndFuel raw (raw.length - (posBv.toNat + 1)) (posBv.toNat + 1)) := by
            unfold stepImpKwEnd; simp [hPosLt, hOk0]
          floop_inv
            (inv := fun (p, d, ()) ml =>
              ml = m ∧ p.toNat ≤ raw.length ∧ (d = 0 ∨ d = 1) ∧
              stepImpKwEnd raw posBv.toNat =
                some (stepImpKwEndFuel raw (raw.length - p.toNat) p.toNat) ∧
              (d = 1 → stepImpKwEndFuel raw (raw.length - p.toNat) p.toNat = p.toNat))
            (μ := fun (p, d, ()) =>
              (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
          · fjump
            exact ⟨rfl, by omega, Or.inl rfl, by rw [hp1, hKwInit], fun h => absurd h (by decide)⟩
          · rename_i hM hLe hD hEq hSt1
            sym =>
              fsteps
              · ftactic =>
                have hpLt : p.toNat < raw.length := by c0_grind
                have hd0 : d = 0 := by assumption
                have hSub : raw.length - p.toNat = (raw.length - (p.toNat + 1)) + 1 := by omega
                apply wp_load_buf_byte hBuf hpLt
                have hBp := si_bv64_byte_load hpLt
                sym =>
                  fsteps
                  all_goals (ftactic =>
                    first
                    | (have h1 := si_bv64_add1 (x := p) (by omega)
                       change (raw.length - (p + 1).toNat) * 2 + _ < _; rw [h1]; omega)
                    | (have h1 := si_bv64_add1 (x := p) (by omega)
                       have hOk : (65 ≤ stepImpByteAt raw p.toNat ∧
                           stepImpByteAt raw p.toNat ≤ 90) ∨
                           (48 ≤ stepImpByteAt raw p.toNat ∧
                           stepImpByteAt raw p.toNat ≤ 57) ∨
                           stepImpByteAt raw p.toNat = 95 := by
                         rw [← hBp]; c0_grind
                       refine ⟨rfl, by rw [h1]; omega, Or.inl hd0, ?_,
                         fun h => absurd (hd0 ▸ h) (by decide)⟩
                       rw [h1, hEq, hSub]; conv => lhs; unfold stepImpKwEndFuel
                       have hOkB : ((decide (65 ≤ stepImpByteAt raw p.toNat) &&
                           decide (stepImpByteAt raw p.toNat ≤ 90)) ||
                           (decide (48 ≤ stepImpByteAt raw p.toNat) &&
                           decide (stepImpByteAt raw p.toNat ≤ 57)) ||
                           stepImpByteAt raw p.toNat == 95) = true := by
                         rcases hOk with ⟨ha, hb⟩ | ⟨ha, hb⟩ | h95 <;> simp [*]
                       simp [hpLt, hOkB])
                    | (change _ + (if (1 : BitVec 64) = 0 then 1 else 0) <
                         _ + (if d = 0 then 1 else 0)
                       rw [hd0]; simp)
                    | (have hNoP : ¬ ((65 ≤ stepImpByteAt raw p.toNat ∧
                           stepImpByteAt raw p.toNat ≤ 90) ∨
                           (48 ≤ stepImpByteAt raw p.toNat ∧
                           stepImpByteAt raw p.toNat ≤ 57) ∨
                           stepImpByteAt raw p.toNat = 95) := by
                         rw [← hBp]; c0_grind
                       refine ⟨rfl, hLe, Or.inr rfl, hEq, fun _ => ?_⟩
                       rw [hSub]; unfold stepImpKwEndFuel
                       have hNo : ((decide (65 ≤ stepImpByteAt raw p.toNat) &&
                           decide (stepImpByteAt raw p.toNat ≤ 90)) ||
                           (decide (48 ≤ stepImpByteAt raw p.toNat) &&
                           decide (stepImpByteAt raw p.toNat ≤ 57)) ||
                           stepImpByteAt raw p.toNat == 95) = false := by
                         have h1 : (decide (65 ≤ stepImpByteAt raw p.toNat) &&
                             decide (stepImpByteAt raw p.toNat ≤ 90)) = false := by
                           by_cases h : 65 ≤ stepImpByteAt raw p.toNat
                           · simp [h, show ¬ (stepImpByteAt raw p.toNat ≤ 90) by omega]
                           · simp [h]
                         have h2 : (decide (48 ≤ stepImpByteAt raw p.toNat) &&
                             decide (stepImpByteAt raw p.toNat ≤ 57)) = false := by
                           by_cases h : 48 ≤ stepImpByteAt raw p.toNat
                           · simp [h, show ¬ (stepImpByteAt raw p.toNat ≤ 57) by omega]
                           · simp [h]
                         simp [h1, h2, beq_eq_false_iff_ne.mpr
                           (by omega : stepImpByteAt raw p.toNat ≠ 95)]
                       simp [hpLt, hNo]))
              all_goals (ftactic =>
                have hFin : stepImpKwEnd raw posBv.toNat = some p.toNat := by
                  by_cases hd0 : d = 0
                  · have hGe : raw.length - p.toNat = 0 := by c0_grind
                    rw [hEq, hGe]; rfl
                  · have hd1 : d = 1 := hD.resolve_left hd0
                    rw [hEq, hSt1 hd1]
                have hPeq : BitVec.ofNat 64 p.toNat = p := by
                  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                simpa [hFin, stepImpOptOffBv, hPeq] using hQ))

#assert_std3 wp_call_stepimp_skip_ws
#assert_std3 wp_call_stepimp_skip_str
#assert_std3 wp_call_stepimp_skip_parens
#assert_std3 wp_call_stepimp_match_chunk
#assert_std3 wp_call_stepimp_u64_end
#assert_std3 wp_call_stepimp_u64_val
#assert_std3 wp_call_stepimp_pack_kw
#assert_std3 wp_call_stepimp_kw_end
#assert_std3 brep_stepimp_skip_ws_wp
#assert_std3 brep_stepimp_skip_str_wp
#assert_std3 brep_stepimp_skip_parens_wp
#assert_std3 brep_stepimp_match_chunk_wp
#assert_std3 brep_stepimp_u64_end_wp
#assert_std3 brep_stepimp_u64_val_wp
#assert_std3 brep_stepimp_pack_kw_wp
#assert_std3 brep_stepimp_kw_end_wp

end LeanQbe.T.Examples.BRep.Proofs
