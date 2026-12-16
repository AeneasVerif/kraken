/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepVerify
public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyMath
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyLexWp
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
# FrameCalc V2.10 WP Proofs — Tier B Parsing, Classification & Header (`StepVerifyCoreWp.lean`)

Verifies functions `11`–`19` of `BRep/Src/StepVerify.lean` (`<= std3`, `0` `sorry`,
`100%` `#assert_std3`, FrameCalc V2.10 — zero `maxHeartbeats`):
* `brep_stepv_skip_parens_wp` (`11`)
* `brep_stepv_classify_topo_wp` (`12`)
* `brep_stepv_classify_geom_wp` (`13`)
* `brep_stepv_check_pos_reals_wp` (`14`)
* `brep_stepv_scan_complex_wp` (`15`)
* `brep_stepv_check_schema_str_wp` (`16`)
* `brep_stepv_check_header_wp` (`17`)
* `brep_stepv_skip_name_comma_wp` (`18`)
* `brep_stepv_parse_ref_wp` (`19`)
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
open LeanQbe.T.Examples.BRep.Src.StepVerify
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem bv64_add1_c {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by c0_grind

private theorem bv64_maxLen_lt_c : stepVMaxLen + 1024 < 2 ^ 64 := by
  unfold stepVMaxLen; omega

private theorem byteSlice_chunk_str {raw : List UInt8} {pos pk n : Nat} (s : String)
    (h : stepvChunkMatches raw pos pk n)
    (hl : (stepAsciiOfStr s).length = n)
    (hb : ∀ k (hk : k < n),
      ((stepAsciiOfStr s)[k]'(hl ▸ hk)).toNat = (pk >>> (8 * k)) % 256) :
    byteSlice raw pos (pos + n) = stepAsciiOfStr s :=
  byteSlice_eq_of_chunkMatches h s hl hb

private theorem byteSlice_single_byte {raw : List UInt8} {pos b : Nat}
    (hlt : pos < raw.length) (heq : (raw[pos]'hlt).toNat = b) (c : Char)
    (hc : c.toNat = b) :
    byteSlice raw pos (pos + 1) = stepAsciiOfStr (String.ofList [c]) := by
  apply List.ext_getElem
  · rw [byteSlice_length raw pos (pos + 1) (by omega) (by omega)]; simp [stepAsciiOfStr]
  · intro k hk1 hk2
    have hk0 : k = 0 := by simp [stepAsciiOfStr] at hk2; omega
    subst hk0
    rw [byteSlice_getElem raw pos (pos + 1) 0 hk1 (by omega)]
    simp only [Nat.add_zero, stepAsciiOfStr, String.toList_ofList, List.map_cons,
      List.getElem_cons_zero]
    have hlt256 : c.toNat < 256 := by
      have := UInt8.toNat_lt (raw[pos]'hlt); omega
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
      change (raw[pos]'hlt).toNat = (BitVec.ofNat 8 c.toNat).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]; omega))

private theorem bv64_packn_shr_c {s : Nat} (hs : s < 64) (x b : BitVec 64)
    (hx : x.toNat < 2 ^ (64 - s)) (hb : b.toNat < 2 ^ s) :
    ((x <<< s ||| b) >>> BitVec.ofNat 64 s).toNat = x.toNat := by
  have hMod : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hL : x <<< s = x <<< BitVec.ofNat 64 s := by
    change x <<< s = x <<< (BitVec.ofNat 64 s).toNat; rw [hMod]
  rw [hL]
  exact bv64_pack_shr_eq hs x b hx hb

private theorem bv64_pack_lo_c {s : Nat} (_hs : s < 64) (p kd : BitVec 64)
    (hk : kd.toNat < 2 ^ s) :
    ((p <<< s ||| kd) &&& BitVec.ofNat 64 (2 ^ s - 1)).toNat = kd.toNat := by
  have hEq : (p <<< s ||| kd) &&& BitVec.ofNat 64 (2 ^ s - 1) = kd := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hMask : (BitVec.ofNat 64 (2 ^ s - 1)).getLsbD i = decide (i < s) := by
      rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]
    by_cases hlt : i < s
    · simp [hlt, hMask]
    · have hk0 : kd.getLsbD i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hlt, hMask, hk0]
  rw [hEq]

private theorem bv64_pack8_lo_c (p kd : BitVec 64) (hk : kd.toNat < 256) :
    ((p <<< (8 : Nat) ||| kd) &&& 0xFF#64).toNat = kd.toNat :=
  bv64_pack_lo_c (s := 8) (by decide) p kd hk

private theorem bv64_pack32_lo_c (en idBv : BitVec 64) (hid : idBv.toNat < 2 ^ 32) :
    ((en <<< (32 : Nat) ||| idBv) &&& 0xFFFFFFFF#64).toNat = idBv.toNat :=
  bv64_pack_lo_c (s := 32) (by decide) en idBv hid

/-! ## 1. Reusable Call Combinators for Tier B (`11`–`19`) -/

public theorem wp_call_stepv_skip_parens {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hLen : lenBv.toNat = raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = stepVErr ∨ (posBv.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_skip_parens" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = stepVErr ∨
      (posBv.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvSkipParensSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_classify_topo {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aKl : Arg Val i64} {bufPtr stBv klBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_classify_topo" brepStepvClassifyTopoSpec)
    (hBnd : stBv.toNat + klBv.toNat ≤ raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hK : aKl.val = klBv := by rfl)
    (hk : ∀ r : BitVec 64, r.toNat ≤ stepKCtx3d → wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_classify_topo" (aBuf, aSt, aKl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ r.toNat ≤ stepKCtx3d, X, ?_,
    fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvClassifyTopoSpec, vals]; rw [hB, hS, hK]
  exact ⟨raw, R, hBnd, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_classify_geom {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aKl : Arg Val i64} {bufPtr stBv klBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_classify_geom" brepStepvClassifyGeomSpec)
    (hBnd : stBv.toNat + klBv.toNat ≤ raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hK : aKl.val = klBv := by rfl)
    (hk : ∀ r : BitVec 64, 1 ≤ r.toNat ∧ r.toNat ≤ stepKCtx3d → wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_classify_geom" (aBuf, aSt, aKl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ 1 ≤ r.toNat ∧ r.toNat ≤ stepKCtx3d, X, ?_,
    fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvClassifyGeomSpec, vals]; rw [hB, hS, hK]
  exact ⟨raw, R, hBnd, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_check_pos_reals {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aSt aEn aFl : Arg Val i64} {bufPtr lenBv stBv enBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_check_pos_reals" brepStepvCheckPosRealsSpec)
    (hLen : lenBv.toNat = raw.length) (hLe : stBv.toNat ≤ enBv.toNat)
    (hEn : enBv.toNat ≤ raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hS : aSt.val = stBv := by rfl) (hE : aEn.val = enBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_check_pos_reals" (aBuf, aLen, aSt, aEn, aFl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = 0#64 ∨ r = 1#64), X, ?_,
    fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvCheckPosRealsSpec, vals]; rw [hB, hL, hS, hE]
  exact ⟨raw, R, hLen, hLe, hEn, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_scan_complex {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aFl : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_scan_complex" brepStepvScanComplexSpec)
    (hLen : lenBv.toNat = raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = 0#64 ∨ (let en := (r >>> 8#64).toNat; let k0 := (r &&& 0xFF#64).toNat;
        posBv.toNat < en ∧ en ≤ raw.length ∧
        (k0 = stepKOther ∨ k0 = stepKSurfOther ∨ k0 = stepKCrvOther ∨ k0 = stepKCtx3d) ∧
        StepVComplexSortedRange raw posBv.toNat en)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_scan_complex" (aBuf, aLen, aPos, aFl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = 0#64 ∨
      (let en := (r >>> 8#64).toNat; let k0 := (r &&& 0xFF#64).toNat;
        posBv.toNat < en ∧ en ≤ raw.length ∧
        (k0 = stepKOther ∨ k0 = stepKSurfOther ∨ k0 = stepKCrvOther ∨ k0 = stepKCtx3d) ∧
        StepVComplexSortedRange raw posBv.toNat en)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvScanComplexSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_check_schema_str {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aEn aFl : Arg Val i64} {bufPtr stBv enBv flBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_check_schema_str" brepStepvCheckSchemaStrSpec)
    (hLe : stBv.toNat ≤ enBv.toNat) (hEn : enBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hE : aEn.val = enBv := by rfl) (hF : aFl.val = flBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → StepVSchemaStrOk raw stBv.toNat enBv.toNat flBv.toNat) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_check_schema_str" (aBuf, aSt, aEn, aFl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = 0#64 ∨ r = 1#64) ∧
      (r = 1#64 → StepVSchemaStrOk raw stBv.toNat enBv.toNat flBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hD, hOk⟩ => hm' ▸ hk r hD hOk, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvCheckSchemaStrSpec, vals]; rw [hB, hS, hE, hF]
  exact ⟨raw, R, hLe, hEn, hm, fun r hD hOk => ⟨rfl, hD, hOk⟩⟩

public theorem wp_call_stepv_check_header {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aFl : Arg Val i64} {bufPtr lenBv flBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_check_header" brepStepvCheckHeaderSpec)
    (hLen : lenBv.toNat = raw.length) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hF : aFl.val = flBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = stepVErr ∨ StepVHeaderOk raw flBv.toNat r.toNat) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_check_header" (aBuf, aLen, aFl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = stepVErr ∨ StepVHeaderOk raw flBv.toNat r.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvCheckHeaderSpec, vals]; rw [hB, hL, hF]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_skip_name_comma {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_skip_name_comma" brepStepvSkipNameCommaSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_skip_name_comma" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvSkipNameCommaSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hPos, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_parse_ref_det {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aMs : Arg Val i64} {bufPtr lenBv posBv msBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hMs : msBv.toNat ≤ stepVMaxSlots) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hM : aMs.val = msBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (posBv ≠ stepVErr → r = stepVParseRefFn raw msBv.toNat posBv.toNat) →
      (r = 0#64 ∨ (let en := (r >>> 32#64).toNat; let id := (r &&& 0xFFFFFFFF#64).toNat;
        posBv.toNat < en ∧ en ≤ raw.length ∧ 1 ≤ id ∧ id < msBv.toNat)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_parse_ref" (aBuf, aLen, aPos, aMs, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧
      (posBv ≠ stepVErr → r = stepVParseRefFn raw msBv.toNat posBv.toNat) ∧
      (r = 0#64 ∨ (let en := (r >>> 32#64).toNat; let id := (r &&& 0xFFFFFFFF#64).toNat;
        posBv.toNat < en ∧ en ≤ raw.length ∧ 1 ≤ id ∧ id < msBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hDet, hr⟩ => hm' ▸ hk r hDet hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvParseRefSpec, vals]; rw [hB, hL, hP, hM]
  exact ⟨raw, R, hLen, hPos, hMs, hm, fun r hDet hr => ⟨rfl, hDet, hr⟩⟩

public theorem wp_call_stepv_parse_ref {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aMs : Arg Val i64} {bufPtr lenBv posBv msBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_parse_ref" brepStepvParseRefSpec)
    (hLen : lenBv.toNat = raw.length) (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hMs : msBv.toNat ≤ stepVMaxSlots) (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hM : aMs.val = msBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = 0#64 ∨ (let en := (r >>> 32#64).toNat; let id := (r &&& 0xFFFFFFFF#64).toNat;
        posBv.toNat < en ∧ en ≤ raw.length ∧ 1 ≤ id ∧ id < msBv.toNat)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_parse_ref" (aBuf, aLen, aPos, aMs, PUnit.unit) k) m :=
  wp_call_stepv_parse_ref_det hHas hLen hPos hMs hm hB hL hP hM (fun r _ hr => hk r hr)

/-! ## 2. Clean Tier B WP Proofs (`11`, `12`, `13`, `14`, `18`, `19`) -/

/-- 11. `brep_stepv_skip_parens_wp`. -/
public theorem brep_stepv_skip_parens_wp (Γ : Env)
    (hSkipStr : Γ.Has "brep_stepv_skip_str" brepStepvSkipStrSpec)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec) :
    ∀ xs m Q X, brepStepvSkipParensSpec xs m Q X →
      Func.wp Γ brep_stepv_skip_parens.body xs m Q X := by
  dsimp [brep_stepv_skip_parens]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_skip_parens_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load8_buf hBuf hPosLt
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inl rfl
        · ftactic =>
          have hp1 := bv64_add1_c (x := posBv) (by omega)
          floop_inv
            (inv := fun (p, dep, ()) ml =>
              ml = m ∧ posBv.toNat + 1 ≤ p.toNat ∧ p.toNat ≤ raw.length ∧
              (dep = 0 → posBv.toNat + 2 ≤ p.toNat))
            (μ := fun (p, _, ()) => raw.length - p.toNat)
          · fjump; exact ⟨rfl, by omega, by omega, fun h => absurd h (by decide)⟩
          · rename_i hM hGe hLe hDep0
            sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := []) (P := fun () mle => mle = m)
            · intro _ _ mle hmle; rw [hmle]
              try dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                  have hd0 : dep = 0 := by assumption
                  exact Or.inr ⟨hDep0 hd0, hLe⟩
            · intro Je hJe
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hpLt : p.toNat < raw.length := by omega
                  have hdepNz : dep ≠ 0 := by
                    intro h0
                    have hgt : (0 : BitVec 64).toNat < dep.toNat := by assumption
                    rw [h0] at hgt; omega
                  apply wp_load8_buf hBuf hpLt
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_join_group (ts := [i64, i64])
                        (P := fun (p', d', ()) ml' =>
                          ml' = m ∧ p.toNat < p'.toNat ∧ p'.toNat ≤ raw.length ∧
                          (d' = 0 → posBv.toNat + 2 ≤ p'.toNat))
                      · rintro _ ⟨p', d', ⟨⟩⟩ ml' ⟨hml', hGt', hLe', hD'⟩
                        try dsimp only [Blocks.get]
                        exact hM (p', d', ()) ml' (by dsimp only; omega)
                          ⟨hml', by dsimp only; omega, hLe', hD'⟩
                      · intro Jp hJp
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            apply wp_call_stepv_skip_str hSkipStr hLen hm
                            intro r hr
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inl rfl
                              · ftactic =>
                                rcases hr with hE | ⟨hG, hL⟩
                                · exact absurd hE (by assumption)
                                · dsimp only [Arg.val] at hG
                                  exact ⟨rfl, by omega, hL, fun h => absurd h hdepNz⟩
                          · ftactic =>
                            apply wp_join_group (ts := [i64, i64])
                              (P := fun (p', d', ()) ml' =>
                                ml' = m ∧ p.toNat < p'.toNat ∧ p'.toNat ≤ raw.length ∧
                                (d' = 0 → posBv.toNat + 2 ≤ p'.toNat))
                            · rintro _ ⟨p', d', ⟨⟩⟩ ml' hP
                              try dsimp only [Blocks.get]
                              exact hJp (p', d', ()) ml' hP
                            · intro J2 hJ2
                              apply wp_join_group (ts := []) (P := fun () ml3 => ml3 = m)
                              · intro _ _ ml3 hml3; rw [hml3]; try dsimp only [Blocks.get]
                                sym =>
                                  fsteps
                                  all_goals (ftactic =>
                                    have h1 := bv64_add1_c (x := p) (by omega)
                                    exact ⟨rfl, by omega, by omega, fun _ => by omega⟩)
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have h1 := bv64_add1_c (x := p) (by omega)
                                    have h1Lt : (p + 1).toNat < raw.length := by c0_grind
                                    apply wp_load8_buf hBuf h1Lt
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        apply wp_call_stepv_skip_ws hSkipWs hLen
                                          (Or.inr (by omega)) hm
                                        intro r hr
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact Or.inl rfl
                                          · ftactic =>
                                            rcases hr with hE | ⟨hGeW, hLeW, hStrict⟩
                                            · exact absurd hE (by assumption)
                                            · have h47 : raw.getD p.toNat 0 = 47 := by
                                                have hc : BitVec.setWidth 64
                                                    (raw[p.toNat]'hpLt).toBitVec =
                                                    47 := by assumption
                                                have hgd : raw.getD p.toNat 0 =
                                                    raw[p.toNat]'hpLt := by
                                                  rw [List.getD_eq_getElem?_getD,
                                                    List.getElem?_eq_getElem hpLt]
                                                  rfl
                                                rw [hgd]
                                                have ht := congrArg BitVec.toNat hc
                                                rw [BitVec.toNat_setWidth,
                                                  Nat.mod_eq_of_lt (by
                                                    have := (raw[p.toNat]'hpLt).toBitVec.isLt
                                                    omega),
                                                  UInt8.toNat_toBitVec] at ht
                                                exact UInt8.toBitVec_inj.mp
                                                  (BitVec.eq_of_toNat_eq (by
                                                    rw [UInt8.toNat_toBitVec]
                                                    exact ht))
                                              have h42 : raw.getD (p.toNat + 1) 0 =
                                                  42 := by
                                                have hc : BitVec.setWidth 64
                                                    (raw[(p.toNat +
                                                      (1 : BitVec 64).toNat) % 2 ^ 64]'(by
                                                      c0_grind)).toBitVec = 42 := by
                                                  assumption
                                                have hlt1 : p.toNat + 1 <
                                                    raw.length := by omega
                                                have hgd : raw.getD (p.toNat + 1) 0 =
                                                    raw[p.toNat + 1]'hlt1 := by
                                                  rw [List.getD_eq_getElem?_getD,
                                                    List.getElem?_eq_getElem hlt1]
                                                  rfl
                                                rw [hgd]
                                                have ht := congrArg BitVec.toNat hc
                                                have hidx : (p.toNat +
                                                    (1 : BitVec 64).toNat) % 2 ^ 64 =
                                                    p.toNat + 1 := by c0_grind
                                                simp only [hidx] at ht
                                                rw [BitVec.toNat_setWidth,
                                                  Nat.mod_eq_of_lt (by
                                                    have := (raw[p.toNat + 1]'hlt1).toBitVec.isLt
                                                    omega),
                                                  UInt8.toNat_toBitVec] at ht
                                                exact UInt8.toBitVec_inj.mp
                                                  (BitVec.eq_of_toNat_eq (by
                                                    rw [UInt8.toNat_toBitVec]
                                                    exact ht))
                                              have hGtW := hStrict (by omega) h47 h42
                                              exact ⟨rfl, hGtW, hLeW,
                                                fun h => absurd h hdepNz⟩
                                      · ftactic => exact rfl
                                  · ftactic => exact rfl
                                  · ftactic => exact rfl
                all_goals (ftactic => exact rfl)

private theorem wp_peel_pure {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [i64]}
    {body : Tup Cont [[]] → Expr Val Cont [i64]}
    (hBody : ∀ (Js : Tup Cont [[]]), Js.1 () m → wp Γ Q X (body Js) m)
    (hCont : wp Γ Q X (k ()) m) :
    wp Γ Q X (Expr.group (fun _ => Blocks.cons k Blocks.nil) body) m :=
  fun Js ⟨hJs, _⟩ => hBody Js (hJs () m hCont)

private theorem wp_let_cmp_pure {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {h : Ty.bool = i64.mask} {a b : Arg Val i64}
    {k : Tup Val [Ty.bool] → Expr Val Cont rs}
    (hk : ∀ v : Bool, wp Γ Q X (k (v, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp op i64 Ty.bool h) (a, b, ())) k) m :=
  hk _

private theorem wp_jnz_pure {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {c : Arg Val Ty.bool} {t e : Expr Val Cont rs}
    (ht : wp Γ Q X t m) (he : wp Γ Q X e m) :
    wp Γ Q X (Expr.jnz c t e) m :=
  ⟨fun _ => ht, fun _ => he⟩

private theorem wp_let_zext32_ret {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {v : BitVec 32} (h : Q (BitVec.zeroExtend 64 v, ()) m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i32]) (OpCode.zext 32 64) (Arg.imm v, ()))
      fun p => Expr.ret (Arg.var p.1, ())) m :=
  h

/-- 12. `brep_stepv_classify_topo_wp`. -/
public theorem brep_stepv_classify_topo_wp (Γ : Env)
    (hPack : Γ.Has "brep_stepv_pack_kw" brepStepvPackKwSpec) :
    ∀ xs m Q X, brepStepvClassifyTopoSpec xs m Q X →
      Func.wp Γ brep_stepv_classify_topo.body xs m Q X := by
  rintro ⟨bufPtr, stBv, klBv, ⟨⟩⟩ m Q X ⟨raw, R, hBnd, hm, hQ⟩
  change wp Γ Q X (brep_stepv_classify_topo_body Val Cont (bufPtr, stBv, klBv, ())) m
  unfold brep_stepv_classify_topo_body
  apply wp_call_stepv_pack_kw (wiBv := 0) hPack hBnd (by decide) hm; intro w0
  apply wp_call_stepv_pack_kw (wiBv := 1) hPack hBnd (by decide) hm; intro w1
  apply wp_call_stepv_pack_kw (wiBv := 2) hPack hBnd (by decide) hm; intro w2
  apply wp_call_stepv_pack_kw (wiBv := 3) hPack hBnd (by decide) hm; intro w3
  apply wp_call_stepv_pack_kw (wiBv := 4) hPack hBnd (by decide) hm; intro w4
  repeat (
    first
    | exact hQ _ (by decide)
    | (apply wp_let_zext32_ret; exact hQ _ (by decide))
    | assumption
    | (apply wp_peel_pure; intro _ _)
    | (apply wp_let_cmp_pure; intro _)
    | apply wp_jnz_pure)

/-- 13. `brep_stepv_classify_geom_wp`. -/
public theorem brep_stepv_classify_geom_wp (Γ : Env)
    (hPack : Γ.Has "brep_stepv_pack_kw" brepStepvPackKwSpec) :
    ∀ xs m Q X, brepStepvClassifyGeomSpec xs m Q X →
      Func.wp Γ brep_stepv_classify_geom.body xs m Q X := by
  rintro ⟨bufPtr, stBv, klBv, ⟨⟩⟩ m Q X ⟨raw, R, hBnd, hm, hQ⟩
  change wp Γ Q X (brep_stepv_classify_geom_body Val Cont (bufPtr, stBv, klBv, ())) m
  unfold brep_stepv_classify_geom_body
  apply wp_call_stepv_pack_kw (wiBv := 0) hPack hBnd (by decide) hm; intro w0
  apply wp_call_stepv_pack_kw (wiBv := 1) hPack hBnd (by decide) hm; intro w1
  apply wp_call_stepv_pack_kw (wiBv := 2) hPack hBnd (by decide) hm; intro w2
  apply wp_call_stepv_pack_kw (wiBv := 3) hPack hBnd (by decide) hm; intro w3
  repeat (
    first
    | exact hQ _ (by decide)
    | (apply wp_let_zext32_ret; exact hQ _ (by decide))
    | assumption
    | (apply wp_peel_pure; intro _ _)
    | (apply wp_let_cmp_pure; intro _)
    | apply wp_jnz_pure)

/-- 14. `brep_stepv_check_pos_reals_wp`. -/
public theorem brep_stepv_check_pos_reals_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hReal : Γ.Has "brep_stepv_real_info" brepStepvRealInfoSpec) :
    ∀ xs m Q X, brepStepvCheckPosRealsSpec xs m Q X →
      Func.wp Γ brep_stepv_check_pos_reals.body xs m Q X := by
  dsimp [brep_stepv_check_pos_reals]
  rintro ⟨bufPtr, lenBv, stBv, enBv, flBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hLe, hEn, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_check_pos_reals_body
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (p, _cnt, ()) ml => ml = m ∧ p.toNat ≤ raw.length)
    (μ := fun (p, _, ()) => enBv.toNat - p.toNat)
  · fjump; exact ⟨rfl, by omega⟩
  · rename_i hM hpLe
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hpLt : p.toNat < enBv.toNat := by omega
        apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hpLe) hm
        intro p1 hp1
        sym =>
          fsteps
          all_goals try (ftactic =>
            first
            | exact (Or.inl rfl : (0 : BitVec 64) = 0#64 ∨ (0 : BitVec 64) = 1#64)
            | exact (Or.inr rfl : (1 : BitVec 64) = 0#64 ∨ (1 : BitVec 64) = 1#64))
          · ftactic =>
            rcases hp1 with hE | ⟨hGe1, hLe1, _⟩
            · exact absurd hE (by assumption)
            · have hp1Lt : p1.toNat < enBv.toNat := by omega
              apply wp_load8_buf hBuf (by omega)
              sym =>
                fsteps
                · ftactic =>
                  have h1 := bv64_add1_c (x := p1) (by omega)
                  change enBv.toNat - (p1 + 1).toNat < enBv.toNat - p.toNat
                  rw [h1]; omega
                · ftactic =>
                  have h1 := bv64_add1_c (x := p1) (by omega)
                  exact ⟨rfl, by omega⟩
                · ftactic =>
                  have h1 := bv64_add1_c (x := p1) (by omega)
                  change enBv.toNat - (p1 + 1).toNat < enBv.toNat - p.toNat
                  rw [h1]; omega
                · ftactic =>
                  have h1 := bv64_add1_c (x := p1) (by omega)
                  exact ⟨rfl, by omega⟩
                · ftactic =>
                  have h1 := bv64_add1_c (x := p1) (by omega)
                  change enBv.toNat - (p1 + 1).toNat < enBv.toNat - p.toNat
                  rw [h1]; omega
                · ftactic =>
                  have h1 := bv64_add1_c (x := p1) (by omega)
                  exact ⟨rfl, by omega⟩
                · ftactic =>
                  apply wp_call_stepv_real_info hReal hLen hm
                  intro ri hri
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inl rfl
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                      rcases hri with h0 | ⟨hGtR, hLeR⟩
                      · exact absurd h0 (by assumption)
                      · dsimp only [Arg.val] at hGtR
                        change enBv.toNat - (ri >>> 32#64).toNat < enBv.toNat - p.toNat
                        omega
                    · ftactic =>
                      rcases hri with h0 | ⟨_, hLeR⟩
                      · exact absurd h0 (by assumption)
                      · exact ⟨rfl, hLeR⟩
      · ftactic => exact Or.inl rfl
      · ftactic => exact Or.inr rfl

private theorem wp_hdr_add1 {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a.val + 1#64, PUnit.unit)) m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.add i64)
      (a, Arg.imm 1#64, PUnit.unit)) k) m := hk

private theorem wp_peel_fwd1_c {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hBody : ∀ (Js : Tup Cont [[i64]]),
      (∀ (v : BitVec 64) (m' : Mem 64), J (v, PUnit.unit) m' → Js.1 (v, PUnit.unit) m') →
      wp Γ Q X (body Js) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump J (Arg.var p.1, PUnit.unit))
        Blocks.nil) body) m :=
  fun Js ⟨hJs, _⟩ => hBody Js (fun v m' h => hJs (v, PUnit.unit) m' h)

private def ScanCxInv (raw : List UInt8) (posBv : BitVec 64)
    (p pst pkl nc kd dn : BitVec 64) : Prop :=
  posBv.toNat < p.toNat ∧ p.toNat ≤ raw.length ∧ nc.toNat ≤ p.toNat ∧
  (kd.toNat = stepKOther ∨ kd.toNat = stepKSurfOther ∨
    kd.toNat = stepKCrvOther ∨ kd.toNat = stepKCtx3d) ∧
  (dn = 0 ∨ dn = 1) ∧
  ∃ kws : List (Nat × Nat),
    kws.length = nc.toNat ∧
    (∀ x ∈ kws, posBv.toNat ≤ x.1 ∧ x.2 ≥ 1 ∧ x.1 + x.2 ≤ p.toNat) ∧
    (∀ i (hi : i + 1 < kws.length),
      let a := kws[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)
      let b := kws[i + 1]'hi
      stepAsciiBytesLt (byteSlice raw a.1 (a.1 + a.2)) (byteSlice raw b.1 (b.1 + b.2)) = true) ∧
    (∀ (_hnc : nc.toNat > 0) (hlt : nc.toNat - 1 < kws.length),
      kws[nc.toNat - 1]'hlt = (pst.toNat, pkl.toNat))

/-- 15. `brep_stepv_scan_complex_wp`: proves `StepVComplexSortedRange` (strict ASCII order!). -/
public theorem brep_stepv_scan_complex_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hKwEnd : Γ.Has "brep_stepv_kw_end" brepStepvKwEndSpec)
    (hCmpLex : Γ.Has "brep_stepv_cmp_lex" brepStepvCmpLexSpec)
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hPack : Γ.Has "brep_stepv_pack_kw" brepStepvPackKwSpec)
    (hPosR : Γ.Has "brep_stepv_check_pos_reals" brepStepvCheckPosRealsSpec) :
    ∀ xs m Q X, brepStepvScanComplexSpec xs m Q X →
      Func.wp Γ brep_stepv_scan_complex.body xs m Q X := by
  dsimp [brep_stepv_scan_complex]
  rintro ⟨bufPtr, lenBv, posBv, flBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_scan_complex_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load8_buf hBuf hPosLt
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inl rfl
        · ftactic =>
          have hp1 := bv64_add1_c (x := posBv) (by omega)
          floop_inv
            (inv := fun (p, pst, pkl, nc, kd, dn, ()) ml =>
              ml = m ∧ ScanCxInv raw posBv p pst pkl nc kd dn)
            (μ := fun (p, _, _, _, _, dn, ()) =>
              (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
          · fjump
            exact ⟨rfl, by omega, by omega, by have : (0 : BitVec 64).toNat = 0 := rfl; omega,
              Or.inl rfl, Or.inl rfl,
              ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun _ hi => by simp at hi,
                fun h _ => by have : (0 : BitVec 64).toNat = 0 := rfl; omega⟩⟩
          · rename_i hM hInv
            rcases hInv with ⟨hGtP, hLeP, hNcLe, hKd, hDn, kws, hKLen, hKMem, hKOrd, hKLast⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hdn0 : dn = 0 := by assumption
                apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hLeP) hm
                intro p1 hp1
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inl rfl
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                    rcases hp1 with hE | ⟨hGe1, hLe1, _⟩
                    · exact absurd hE (by assumption)
                    · have hp1Lt : p1.toNat < raw.length := by omega
                      apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
                        (P := fun (p', pst', pkl', nc', kd', dn', ()) ml' =>
                          (raw.length - p'.toNat) * 2 + (if dn' = 0 then 1 else 0) <
                            (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0) ∧
                          ml' = m ∧ ScanCxInv raw posBv p' pst' pkl' nc' kd' dn')
                      · rintro _ ⟨p', pst', pkl', nc', kd', dn', ⟨⟩⟩ ml' ⟨hDec, hInv⟩
                        try dsimp only [Blocks.get]
                        exact hM (p', pst', pkl', nc', kd', dn', ()) ml' hDec hInv
                      · intro Jback hJback
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_load8_buf hBuf hp1Lt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have h1 := bv64_add1_c (x := p1) (by omega)
                            refine ⟨by rw [h1, hdn0]; simp; omega,
                              rfl, by omega, by omega, by omega, hKd, Or.inr rfl,
                              ⟨kws, hKLen,
                                fun x hx => let h := hKMem x hx; ⟨h.1, h.2.1, by omega⟩,
                                hKOrd, hKLast⟩⟩
                          · ftactic =>
                            apply wp_call_stepv_kw_end hKwEnd hLen hm
                            intro kwe hkwe
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact Or.inl rfl
                              · ftactic =>
                                rcases hkwe with hEk | ⟨hGtK, hLeK⟩
                                · exact absurd hEk (by assumption)
                                · dsimp only [Arg.val] at hGtK
                                  have hKl : (kwe - p1).toNat = kwe.toNat - p1.toNat := by
                                    c0_grind
                                  apply wp_join_group (ts := [])
                                    (P := fun () mlc =>
                                      mlc = m ∧
                                      (nc.toNat > 0 →
                                        stepAsciiBytesLt
                                          (byteSlice raw pst.toNat (pst.toNat + pkl.toNat))
                                          (byteSlice raw p1.toNat (p1.toNat + (kwe - p1).toNat)) =
                                            true))
                                  · intro _ _ mlc ⟨hmlc, hCmpOk⟩; rw [hmlc]
                                    try dsimp only [Blocks.get]
                                    sym => fsteps_nogrp; ftactic =>
                                    apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hLeK) hm
                                    intro ap hap
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact Or.inl rfl
                                      · ftactic => exact Or.inl rfl
                                      · ftactic =>
                                        rcases hap with hEa | ⟨hGeA, hLeA, _⟩
                                        · exact absurd hEa (by assumption)
                                        · have hApLt : ap.toNat < raw.length := by omega
                                          apply wp_load8_buf hBuf hApLt
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact Or.inl rfl
                                            · ftactic =>
                                              apply wp_call_stepv_skip_parens hSkipPar hLen hm
                                              intro ape hape
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => exact Or.inl rfl
                                                · ftactic =>
                                                  rcases hape with hEp | ⟨hGtAp, hLeAp⟩
                                                  · exact absurd hEp (by assumption)
                                                  · dsimp only [Arg.val] at hGtAp
                                                    have hBndK : p1.toNat + (kwe - p1).toNat ≤
                                                      raw.length := by omega
                                                    apply wp_call_stepv_pack_kw (wiBv :=
                                                      0) hPack hBndK (by decide) hm; intro w0
                                                    apply wp_call_stepv_pack_kw (wiBv :=
                                                      1) hPack hBndK (by decide) hm; intro w1
                                                    apply wp_call_stepv_pack_kw (wiBv :=
                                                      2) hPack hBndK (by decide) hm; intro w2
                                                    apply wp_call_stepv_pack_kw (wiBv :=
                                                      3) hPack hBndK (by decide) hm; intro w3
                                                    apply wp_join_group (ts := [i64])
                                                      (P := fun (kd', ()) mlk =>
                                                        mlk = m ∧ (kd'.toNat = stepKOther ∨
                                                          kd'.toNat = stepKSurfOther ∨
                                                            kd'.toNat = stepKCrvOther ∨
                                                            kd'.toNat = stepKCtx3d))
                                                    · rintro _ ⟨kd', ⟨⟩⟩ mlk ⟨hmlk, hKd'⟩; rw [hmlk]
                                                      try dsimp only [Blocks.get]
                                                      have hDec : (raw.length - ape.toNat) * 2 +
                                                          (if dn = 0 then 1 else 0) <
                                                          (raw.length - p.toNat) * 2 +
                                                          (if dn = 0 then 1 else 0) := by
                                                        rw [hdn0]; simp; omega
                                                      have hnc1 : (nc + 1).toNat = nc.toNat + 1 :=
                                                        bv64_add1_c (x := nc) (by omega)
                                                      refine hJback (ape, p1, kwe - p1, nc + 1,
                                                        kd', dn, ()) m
                                                        ⟨hDec, rfl, by omega, hLeAp, by omega,
                                                          hKd', hDn,
                                                          ⟨kws ++ [(p1.toNat, (kwe - p1).toNat)],
                                                            (by simp [hKLen]; exact hnc1.symm),
                                                            ?_, ?_, ?_⟩⟩
                                                      · intro x hx
                                                        simp only [List.mem_append,
                                                          List.mem_singleton] at hx
                                                        rcases hx with hm1 | rfl
                                                        · let h := hKMem x hm1; exact ⟨h.1, h.2.1,
                                                            by omega⟩
                                                        · exact ⟨by omega, by omega, by omega⟩
                                                      · intro i hi
                                                        simp only [List.length_append,
                                                          List.length_singleton] at hi
                                                        by_cases hlt : i + 1 < kws.length
                                                        · simp only [List.getElem_append_left
                                                            (Nat.lt_trans (Nat.lt_succ_self i) hlt),
                                                            List.getElem_append_left hlt]
                                                          exact hKOrd i hlt
                                                        · have hiEq : i = kws.length - 1 := by omega
                                                          have hPosNc : nc.toNat > 0 := by omega
                                                          have hLast := hKLast hPosNc (by omega)
                                                          have hGt0 : i < kws.length := by omega
                                                          simp only [List.getElem_append_left hGt0,
                                                            List.getElem_append_right
                                                              (Nat.le_of_not_lt hlt)]
                                                          have hIdx0 : i + 1 - kws.length = 0 := by
                                                            omega
                                                          simp only [hIdx0, List.getElem_cons_zero]
                                                          have hPrevEq : kws[i]'hGt0 = (pst.toNat,
                                                            pkl.toNat) := by
                                                            simpa [hiEq, hKLen] using hLast
                                                          rw [hPrevEq]
                                                          exact hCmpOk hPosNc
                                                      · intro _ hlt
                                                        rw [List.getElem_append_right (by
                                                          omega : kws.length ≤ (nc + 1).toNat - 1)]
                                                        simp [hKLen]
                                                    · intro Jk hJk
                                                      clear hM hJback hKMem hKOrd hKLast hCmpOk
                                                        hKLen hGtP hLeP hNcLe
                                                      let Pk : Tup Val [i64] → Mem 64 → Prop :=
                                                        fun (kd', ()) mlk => mlk = m ∧
                                                          (kd'.toNat = stepKOther ∨
                                                            kd'.toNat = stepKSurfOther ∨
                                                            kd'.toNat = stepKCrvOther ∨
                                                            kd'.toNat = stepKCtx3d)
                                                      apply wp_join_group (ts := []) (P :=
                                                        fun () ml1 => ml1 = m)
                                                      · intro _ _ ml1 hml1; rw [hml1]; try dsimp
                                                          only [Blocks.get]
                                                        apply wp_join_group (ts := [i64]) (P := Pk)
                                                        · rintro _ ⟨kd',
                                                            ⟨⟩⟩ ml' hP; exact hJk (kd', ()) ml' hP
                                                        · intro Jk1 hJk1
                                                          apply wp_join_group (ts := []) (P :=
                                                            fun () ml2 => ml2 = m)
                                                          · intro _ _ ml2 hml2; rw [hml2]; try
                                                              dsimp only [Blocks.get]
                                                            apply wp_join_group (ts := [i64]) (P :=
                                                              Pk)
                                                            · rintro _ ⟨kd',
                                                                ⟨⟩⟩ ml' hP;
                                                                exact hJk1 (kd', ()) ml' hP
                                                            · intro Jk2 hJk2
                                                              apply wp_join_group (ts := []) (P :=
                                                                fun () ml3 => ml3 = m)
                                                              · intro _ _ ml3 hml3; rw [hml3]; try
                                                                  dsimp only [Blocks.get]
                                                                apply wp_join_group (ts :=
                                                                  [i64]) (P := Pk)
                                                                · rintro _ ⟨kd',
                                                                    ⟨⟩⟩ ml' hP;
                                                                    exact hJk2 (kd', ()) ml' hP
                                                                · intro Jk3 hJk3
                                                                  apply wp_join_group (ts := [])
                                                                    (P := fun () ml4 => ml4 = m)
                                                                  · intro _ _ ml4 hml4; rw [hml4]
                                                                    try dsimp only [Blocks.get]
                                                                    apply wp_join_group
                                                                      (ts := [i64]) (P := Pk)
                                                                    · rintro _ ⟨kd', ⟨⟩⟩ ml' hP
                                                                      exact hJk3 (kd', ()) ml' hP
                                                                    · intro Jk4 hJk4
                                                                      have hSkipKd :
                                                                          Jk4 (kd, ()) m :=
                                                                        hJk4 (kd, ()) m ⟨rfl, hKd⟩
                                                                      have hK38 :
                                                                          Jk4 (38#64, ()) m :=
                                                                        hJk4 (38#64, ()) m ⟨rfl,
                                                                          Or.inr (Or.inr (Or.inr
                                                                            rfl))⟩
                                                                      repeat (
                                                                        first
                                                                        | exact hSkipKd
                                                                        | (apply wp_let_cmp_pure;
                                                                            intro _)
                                                                        | apply wp_jnz_pure)
                                                                      all_goals try exact hSkipKd
                                                                      have hAp1 : (ap + 1#64).toNat
                                                                          = ap.toNat + 1 :=
                                                                        bv64_add1_c (x := ap)
                                                                          (by omega)
                                                                      let wsC :=
                                                                        @wp_call_stepv_skip_ws
                                                                      apply wp_hdr_add1
                                                                      apply wp_call_stepv_skip_ws
                                                                        (posBv := ap + 1#64)
                                                                        hSkipWs hLen
                                                                        (Or.inr (by omega)) hm
                                                                      intro gp hgp
                                                                      apply wp_peel_fwd1_c
                                                                      intro Jg1 hJg1
                                                                      have hSk1 := hJg1 _ _ hSkipKd
                                                                      sym =>
                                                                        fsteps_nogrp
                                                                        · ftactic =>
                                                                          have ⟨_, hLeG, _⟩ :=
                                                                            hgp.resolve_left
                                                                              (by assumption)
                                                                          have hGpLt : gp.toNat <
                                                                              raw.length := by omega
                                                                          apply wp_load8_buf hBuf
                                                                            hGpLt
                                                                          sym =>
                                                                            fsteps_nogrp
                                                                            · ftactic =>
                                                                              have hGp1 :=
                                                                                bv64_add1_c
                                                                                  (x := gp)
                                                                                  (by omega)
                                                                              apply wsC
                                                                                (posBv := gp + 1)
                                                                                hSkipWs hLen
                                                                                (Or.inr (by omega))
                                                                                hm rfl rfl rfl
                                                                              intro gp2 hgp2
                                                                              apply wp_peel_fwd1_c
                                                                              intro Jg2 hJg2
                                                                              have hSk2 :=
                                                                                hJg2 _ _ hSk1
                                                                              have hOk2 :=
                                                                                hJg2 _ _
                                                                                  (hJg1 _ _ hK38)
                                                                              sym =>
                                                                                fsteps_nogrp
                                                                                · ftactic =>
                                                                                  have ⟨_, hL2, _⟩
                                                                                    :=
                                                                                    Or.resolve_left
                                                                                      hgp2
                                                                                      (by
                                                                                        assumption)
                                                                                  have h2Lt :
                                                                                      gp2.toNat <
                                                                                      raw.length :=
                                                                                    by omega
                                                                                  apply wp_load8_buf
                                                                                    hBuf h2Lt
                                                                                  sym =>
                                                                                    fsteps_nogrp
                                                                                    · ftactic =>
                                                                                      intro Jg3 hJg3
                                                                                      have hJ3 :=
                                                                                        hJg3.1
                                                                                      sym =>
                                                                                        fsteps_nogrp
                                                                                        · ftactic =>
                                                                                          exact
                                                                                            hJ3 _ _
                                                                                              hOk2
                                                                                        · ftactic =>
                                                                                          exact
                                                                                            hJ3 _ _
                                                                                              hSk2
                                                                                    all_goals (
                                                                                      ftactic =>
                                                                                      exact hSk2)
                                                                                all_goals (
                                                                                  ftactic =>
                                                                                  exact hSk2)
                                                                            all_goals (ftactic =>
                                                                              exact hSk1)
                                                                        all_goals (ftactic =>
                                                                          exact hSk1)
                                                                  · intro Jelse4 hJelse4
                                                                    have hE4 : Jelse4 () m :=
                                                                      hJelse4 () m rfl
                                                                    have hKd3 : Jk3 (kd, ()) m :=
                                                                      hJk3 (kd, ()) m ⟨rfl, hKd⟩
                                                                    have hCrv3 :
                                                                        Jk3 (31#64, ()) m :=
                                                                      hJk3 (31#64, ()) m ⟨rfl,
                                                                        Or.inr (Or.inr (Or.inl
                                                                          rfl))⟩
                                                                    repeat (
                                                                      first
                                                                      | exact hE4
                                                                      | exact hKd3
                                                                      | exact hCrv3
                                                                      | (apply wp_let_cmp_pure;
                                                                          intro _)
                                                                      | (apply wp_peel_fwd1_c;
                                                                          intro Jt hJt;
                                                                          repeat (first
                                                                            | exact hJt _ _ hKd3
                                                                            | exact hJt _ _ hCrv3
                                                                            | (apply
                                                                                wp_let_cmp_pure;
                                                                                intro _)
                                                                            | apply wp_jnz_pure))
                                                                      | apply wp_jnz_pure)
                                                              · intro Jelse3 hJelse3
                                                                have hE3 : Jelse3 () m :=
                                                                  hJelse3 () m rfl
                                                                have hKd2 : Jk2 (kd, ()) m :=
                                                                  hJk2 (kd, ()) m ⟨rfl, hKd⟩
                                                                have hSrf2 : Jk2 (26#64, ()) m :=
                                                                  hJk2 (26#64, ()) m
                                                                    ⟨rfl, Or.inr (Or.inl rfl)⟩
                                                                repeat (
                                                                  first
                                                                  | exact hE3
                                                                  | exact hKd2
                                                                  | exact hSrf2
                                                                  | (apply wp_let_cmp_pure;
                                                                      intro _)
                                                                  | (apply wp_peel_fwd1_c;
                                                                      intro Jt hJt;
                                                                      repeat (first
                                                                        | exact hJt _ _ hKd2
                                                                        | exact hJt _ _ hSrf2
                                                                        | (apply wp_let_cmp_pure;
                                                                            intro _)
                                                                        | apply wp_jnz_pure))
                                                                  | apply wp_jnz_pure)
                                                          · intro _ _
                                                            sym =>
                                                              fsteps_nogrp
                                                              all_goals try (ftactic => exact rfl)
                                                              all_goals (ftactic =>
                                                                apply wp_call_stepv_check_pos_reals
                                                                  (stBv := ap) (enBv := ape)
                                                                  hPosR hLen (by omega) hLeAp hm
                                                                intro rpr _
                                                                sym =>
                                                                  fsteps_nogrp
                                                                  · ftactic => exact Or.inl rfl
                                                                  · ftactic => exact ⟨rfl,
                                                                      Or.inr (Or.inr
                                                                        (Or.inl rfl))⟩)
                                                      · intro _ _
                                                        sym =>
                                                          fsteps_nogrp
                                                          all_goals try (ftactic => exact rfl)
                                                          all_goals (ftactic =>
                                                            apply wp_call_stepv_check_pos_reals
                                                              (stBv := ap) (enBv := ape)
                                                              hPosR hLen (by omega) hLeAp hm
                                                            intro rpr _
                                                            sym =>
                                                              fsteps_nogrp
                                                              · ftactic => exact Or.inl rfl
                                                              · ftactic => exact ⟨rfl,
                                                                  Or.inr (Or.inl rfl)⟩)
                                  · intro Jc hJc
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        have hPosNc : nc.toNat > 0 := by
                                          have h : (0 : BitVec 64).toNat < nc.toNat := by assumption
                                          exact h
                                        have hPrevMem := hKMem _ (hKLast hPosNc (by
                                          omega) ▸ List.getElem_mem (by omega))
                                        apply wp_call_stepv_cmp_lex (s1Bv := pst) (l1Bv := pkl)
                                          (s2Bv := p1) (l2Bv := kwe - p1) hCmpLex (by omega) (by
                                            omega) hm
                                        intro rcmp _ hIff
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact Or.inl rfl
                                          · ftactic => exact ⟨rfl, fun _ => hIff.mp (by assumption)⟩
                                      · ftactic =>
                                        have hnc0 : nc.toNat = 0 := by
                                          have h : ¬ (0 : BitVec 64).toNat < nc.toNat := by
                                            assumption
                                          have h0 : (0 : BitVec 64).toNat = 0 := rfl; omega
                                        exact ⟨rfl, fun h => by omega⟩
              · ftactic => exact Or.inl rfl
              · ftactic =>
                have hNc2 : 2 ≤ nc.toNat := by c0_grind
                have hPLt56 : p.toNat < 2 ^ 56 := by unfold stepVMaxLen at hMax; omega
                have hKLt8 : kd.toNat < 2 ^ 8 := by
                  rcases hKd with h | h | h | h <;> (rw [h]; decide)
                have hShr := bv64_packn_shr_c (s := 8) (by decide) p kd hPLt56 hKLt8
                have hLo := bv64_pack8_lo_c p kd hKLt8
                refine Or.inr ⟨by rw [hShr]; exact hGtP, by rw [hShr]; exact hLeP,
                  by rw [hLo]; exact hKd, ?_⟩
                rw [hShr]
                exact ⟨hGtP, hLeP, kws, by omega, hKMem, hKOrd⟩

private theorem schema_ap242_prefix_eq {raw : List UInt8} {st en : Nat}
    (h47 : st + 47 ≤ en) (_hEn : en ≤ raw.length)
    (hM0 : stepvChunkMatches (raw.take en) st 0x414D5F3234325041 8)
    (hM1 : stepvChunkMatches (raw.take en) (st + 8) 0x4F4D5F444547414E 8)
    (hM2 : stepvChunkMatches (raw.take en) (st + 16) 0x455341425F4C4544 8)
    (hM3 : stepvChunkMatches (raw.take en) (st + 24) 0x474E455F44335F44 8)
    (hM4 : stepvChunkMatches (raw.take en) (st + 32) 0x474E495245454E49 8)
    (hM5 : stepvChunkMatches (raw.take en) (st + 40) 0x00464C5F4D494D5F 7) :
    byteSlice raw st (st + 47) =
      stepAsciiOfStr "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF" := by
  have hTake : ∀ a b, b ≤ en → byteSlice (raw.take en) a b = byteSlice raw a b := by
    intro a b hb; unfold byteSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have s0 := byteSlice_chunk_str "AP242_MA" hM0 rfl (by decide)
  have s1 := byteSlice_chunk_str "NAGED_MO" hM1 rfl (by decide)
  have s2 := byteSlice_chunk_str "DEL_BASE" hM2 rfl (by decide)
  have s3 := byteSlice_chunk_str "D_3D_ENG" hM3 rfl (by decide)
  have s4 := byteSlice_chunk_str "INEERING" hM4 rfl (by decide)
  have s5 := byteSlice_chunk_str "_MIM_LF" hM5 rfl (by decide)
  rw [hTake _ _ (by omega)] at s0 s1 s2 s3 s4 s5
  have hJoin : byteSlice raw st (st + 47) =
      byteSlice raw st (st + 8) ++ byteSlice raw (st + 8) (st + 16) ++
      byteSlice raw (st + 16) (st + 24) ++ byteSlice raw (st + 24) (st + 32) ++
      byteSlice raw (st + 32) (st + 40) ++ byteSlice raw (st + 40) (st + 47) := by
    repeat rw [byteSlice_append raw (by omega) (by omega)]
  rw [hJoin, s0, s1, s2, s3, s4, s5]; decide

private theorem schema_ap242_oid_eq {raw : List UInt8} {st en : Nat}
    (h71 : st + 71 ≤ en) (_hEn : en ≤ raw.length)
    (h47 : byteSlice raw st (st + 47) =
      stepAsciiOfStr "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF")
    (hM6 : stepvChunkMatches (raw.take en) (st + 47) 0x3120302031207B20 8)
    (hM7 : stepvChunkMatches (raw.take en) (st + 55) 0x3234342033303330 8)
    (hM8 : stepvChunkMatches (raw.take en) (st + 63) 0x7D20342031203120 8 ∨
           stepvChunkMatches (raw.take en) (st + 63) 0x7D20342031203320 8) :
    byteSlice raw st (st + 71) =
      stepAsciiOfStr "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }" ∨
    byteSlice raw st (st + 71) =
      stepAsciiOfStr "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 3 1 4 }" := by
  have hTake : ∀ a b, b ≤ en → byteSlice (raw.take en) a b = byteSlice raw a b := by
    intro a b hb; unfold byteSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have s6 := byteSlice_chunk_str " { 1 0 1" hM6 rfl (by decide)
  have s7 := byteSlice_chunk_str "0303 442" hM7 rfl (by decide)
  rw [hTake _ _ (by omega)] at s6 s7
  have hJoin : byteSlice raw st (st + 71) =
      byteSlice raw st (st + 47) ++ byteSlice raw (st + 47) (st + 55) ++
      byteSlice raw (st + 55) (st + 63) ++ byteSlice raw (st + 63) (st + 71) := by
    repeat rw [byteSlice_append raw (by omega) (by omega)]
  rcases hM8 with hE1 | hE3
  · left
    have s8 := byteSlice_chunk_str " 1 1 4 }" hE1 rfl (by decide)
    rw [hTake _ _ (by omega)] at s8
    rw [hJoin, h47, s6, s7, s8]; decide
  · right
    have s8 := byteSlice_chunk_str " 3 1 4 }" hE3 rfl (by decide)
    rw [hTake _ _ (by omega)] at s8
    rw [hJoin, h47, s6, s7, s8]; decide

/-- 16. `brep_stepv_check_schema_str_wp`: proves `StepVSchemaStrOk`. -/
public theorem brep_stepv_check_schema_str_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec) :
    ∀ xs m Q X, brepStepvCheckSchemaStrSpec xs m Q X →
      Func.wp Γ brep_stepv_check_schema_str.body xs m Q X := by
  dsimp [brep_stepv_check_schema_str]
  rintro ⟨bufPtr, stBv, enBv, flBv, ⟨⟩⟩ m Q X ⟨raw, R, hLe, hEn, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  have hBufEn : (StepVBufAt bufPtr (raw.take enBv.toNat) ⋆ R) m := by
    refine sep_mono (fun _ ⟨_, hAt⟩ => ⟨by simp; omega, fun i hi => ?_⟩) hm
    have hi' : i < raw.length := by simp at hi; omega
    simpa [List.getElem_take] using hAt i hi'
  have hLenTake : enBv.toNat = (raw.take enBv.toNat).length := by simp [hEn]
  have hSliceTake : ∀ a b, b ≤ enBv.toNat →
      byteSlice (raw.take enBv.toNat) a b = byteSlice raw a b := by
    intro a b hb
    unfold byteSlice
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  unfold Func.wp brep_stepv_check_schema_str_body
  have hSub : (enBv - stBv).toNat = enBv.toNat - stBv.toNat := by c0_grind
  sym => fsteps_nogrp; ftactic =>
  -- Join `J1` between AP242 check and AP214 check
  apply wp_join_group (ts := []) (P := fun () ml1 => ml1 = m)
  · intro _ _ ml1 hml1; rw [hml1]
    try dsimp only [Blocks.get]
    sym => fsteps_nogrp; ftactic =>
    -- Join `J2` at final `return 0;`
    apply wp_join_group (ts := []) (P := fun () ml2 => ml2 = m)
    · intro _ _ ml2 hml2; rw [hml2]
      try dsimp only [Blocks.get]
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inl rfl
        · ftactic => intro h; cases h
    · intro J2 hJ2
      sym =>
        fsteps_nogrp
        · ftactic =>
          have h17 : stBv.toNat + 17 ≤ enBv.toNat := by c0_grind
          apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro ra hra
          sym =>
            fsteps_nogrp
            · ftactic =>
              rcases hra with hE | ⟨_, _, hMa⟩
              · exact absurd hE (by assumption)
              · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro rb hrb
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    rcases hrb with hE | ⟨_, _, hMb⟩
                    · exact absurd hE (by assumption)
                    · have hAdd16 : (stBv + (16 : BitVec 64)).toNat = stBv.toNat + 16 := by
                        c0_grind
                      have h16Lt : (stBv + (16 : BitVec 64)).toNat < raw.length := by omega
                      apply wp_load8_buf hBuf h16Lt
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                          intro _
                          dsimp only [Arg.val] at hMa hMb
                          have sa := byteSlice_chunk_str "AUTOMOTI" hMa rfl (by decide)
                          have sb := byteSlice_chunk_str "VE_DESIG" hMb rfl (by decide)
                          have hEq8 : (stBv + (8 : BitVec 64)).toNat = stBv.toNat + 8 := by
                            c0_grind
                          have hN8 : (8 : BitVec 64).toNat = 8 := rfl
                          rw [hN8] at sa sb; rw [hEq8] at sb
                          rw [hSliceTake _ _ (by omega)] at sa sb
                          have hB16 : (raw[stBv.toNat + 16]'(by omega)).toNat = 78 := by
                            have hLoad : BitVec.setWidth 64
                                (raw[(stBv + (16 : BitVec 64)).toNat]'h16Lt).toBitVec =
                                (78 : BitVec 64) := by assumption
                            have hToN := congrArg BitVec.toNat hLoad
                            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                              (by have :=
                                (raw[(stBv + (16 : BitVec 64)).toNat]'h16Lt).toBitVec.isLt; omega),
                              UInt8.toNat_toBitVec] at hToN
                            have hIdx : (stBv + (16 : BitVec 64)).toNat =
                                stBv.toNat + 16 := hAdd16
                            simp only [hIdx] at hToN; exact hToN
                          have sc := byteSlice_single_byte (pos := stBv.toNat + 16)
                            (by omega) hB16 'N' (by decide)
                          have h17Str : byteSlice raw stBv.toNat (stBv.toNat + 17) =
                              stepAsciiOfStr "AUTOMOTIVE_DESIGN" := by
                            have hJ : byteSlice raw stBv.toNat (stBv.toNat + 17) =
                                byteSlice raw stBv.toNat (stBv.toNat + 8) ++
                                byteSlice raw (stBv.toNat + 8) (stBv.toNat + 16) ++
                                byteSlice raw (stBv.toNat + 16) (stBv.toNat + 17) := by
                              repeat rw [byteSlice_append raw (by omega) (by omega)]
                            rw [hJ, sa, sb, sc]; decide
                          have hEv : flBv.toNat % 2 = 0 := by
                            have hAnd : (flBv &&& (1 : BitVec 64)) = 0 := by assumption
                            c0_grind
                          exact ⟨hLe, hEn, Or.inr ⟨h17Str, h17, Or.inl hEv⟩⟩
                        · ftactic =>
                          have h41 : enBv.toNat = stBv.toNat + 41 := by c0_grind
                          have hAdd17 : (stBv + (17 : BitVec 64)).toNat = stBv.toNat + 17 := by
                            c0_grind
                          have h17Lt : (stBv + (17 : BitVec 64)).toNat < raw.length := by omega
                          apply wp_load8_buf hBuf h17Lt
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn
                              intro rc hrc
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  rcases hrc with hE | ⟨_, _, hMc⟩
                                  · exact absurd hE (by assumption)
                                  · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn
                                    intro rd hrd
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        rcases hrd with hE | ⟨_, _, hMd⟩
                                        · exact absurd hE (by assumption)
                                        · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn
                                          intro re hre
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic => exact Or.inr rfl
                                            · ftactic =>
                                              intro _
                                              rcases hre with hE | ⟨_, _, hMe⟩
                                              · exact absurd hE (by assumption)
                                              · dsimp only [Arg.val] at hMa hMb hMc hMd hMe
                                                have sa :=
                                                  byteSlice_chunk_str "AUTOMOTI" hMa rfl (by decide)
                                                have sb :=
                                                  byteSlice_chunk_str "VE_DESIG" hMb rfl (by decide)
                                                have hEq8 : (stBv + (8 : BitVec 64)).toNat =
                                                  stBv.toNat + 8 := by c0_grind
                                                have hN8 : (8 : BitVec 64).toNat = 8 := rfl
                                                have hN7 : (7 : BitVec 64).toNat = 7 := rfl
                                                rw [hN8] at sa sb; rw [hEq8] at sb
                                                rw [hSliceTake _ _ (by omega)] at sa sb
                                                have hB16 : (raw[stBv.toNat + 16]'(by
                                                  omega)).toNat = 78 := by
                                                  have hLoad : BitVec.setWidth 64
                                                      (raw[(stBv + (16 : BitVec
                                                        64)).toNat]'h16Lt).toBitVec =
                                                      (78 : BitVec 64) := by assumption
                                                  have hToN := congrArg BitVec.toNat hLoad
                                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                                                    (by have :=
                                                      (raw[(stBv + (16 : BitVec
                                                      64)).toNat]'h16Lt).toBitVec.isLt; omega),
                                                    UInt8.toNat_toBitVec] at hToN
                                                  have hIdx : (stBv + (16 : BitVec 64)).toNat =
                                                    stBv.toNat + 16 := hAdd16
                                                  simp only [hIdx] at hToN; exact hToN
                                                have sc16 := byteSlice_single_byte (pos :=
                                                  stBv.toNat + 16)
                                                  (by omega) hB16 'N' (by decide)
                                                have h17Str : byteSlice raw stBv.toNat (stBv.toNat
                                                  + 17) =
                                                    stepAsciiOfStr "AUTOMOTIVE_DESIGN" := by
                                                  have hJ : byteSlice raw stBv.toNat (stBv.toNat +
                                                    17) =
                                                      byteSlice raw stBv.toNat (stBv.toNat + 8) ++
                                                      byteSlice raw (stBv.toNat + 8) (stBv.toNat +
                                                        16) ++
                                                      byteSlice raw (stBv.toNat + 16) (stBv.toNat +
                                                        17) := by
                                                    repeat rw [byteSlice_append raw (by omega) (by
                                                      omega)]
                                                  rw [hJ, sa, sb, sc16]; decide
                                                refine ⟨hLe, hEn, Or.inr ⟨h17Str, h17,
                                                  Or.inr ⟨h41, ?_⟩⟩⟩
                                                have hB17 : (raw[stBv.toNat + 17]'(by
                                                  omega)).toNat = 32 := by
                                                  have hLoad : BitVec.setWidth 64
                                                      (raw[(stBv + (17 : BitVec
                                                        64)).toNat]'h17Lt).toBitVec =
                                                      (32 : BitVec 64) := by assumption
                                                  have hToN := congrArg BitVec.toNat hLoad
                                                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
                                                    (by have :=
                                                      (raw[(stBv + (17 : BitVec
                                                      64)).toNat]'h17Lt).toBitVec.isLt; omega),
                                                    UInt8.toNat_toBitVec] at hToN
                                                  have hIdx : (stBv + (17 : BitVec 64)).toNat =
                                                    stBv.toNat + 17 := hAdd17
                                                  simp only [hIdx] at hToN; exact hToN
                                                have sSp := byteSlice_single_byte (pos :=
                                                  stBv.toNat + 17)
                                                  (by omega) hB17 ' ' (by decide)
                                                have sc :=
                                                  byteSlice_chunk_str "{ 1 0 10" hMc rfl (by decide)
                                                have sd :=
                                                  byteSlice_chunk_str "303 214 " hMd rfl (by decide)
                                                have se :=
                                                  byteSlice_chunk_str "3 1 1 }" hMe rfl (by decide)
                                                have hEq18 : (stBv + (18 : BitVec 64)).toNat =
                                                  stBv.toNat + 18 := by c0_grind
                                                have hEq26 : (stBv + (26 : BitVec 64)).toNat =
                                                  stBv.toNat + 26 := by c0_grind
                                                have hEq34 : (stBv + (34 : BitVec 64)).toNat =
                                                  stBv.toNat + 34 := by c0_grind
                                                rw [hN8, hEq18] at sc; rw [hN8, hEq26] at sd;
                                                rw [hN7, hEq34] at se
                                                rw [hSliceTake _ _ (by omega)] at sc sd se
                                                have hJ41 : byteSlice raw stBv.toNat (stBv.toNat +
                                                  41) =
                                                    byteSlice raw stBv.toNat (stBv.toNat + 17) ++
                                                    byteSlice raw (stBv.toNat + 17) (stBv.toNat +
                                                      18) ++
                                                    byteSlice raw (stBv.toNat + 18) (stBv.toNat +
                                                      26) ++
                                                    byteSlice raw (stBv.toNat + 26) (stBv.toNat +
                                                      34) ++
                                                    byteSlice raw (stBv.toNat + 34) (stBv.toNat +
                                                      41) := by
                                                  repeat rw [byteSlice_append raw (by omega) (by
                                                    omega)]
                                                rw [hJ41, h17Str, sSp, sc, sd, se]; decide
                                            · ftactic => exact rfl
                                      · ftactic => exact rfl
                                · ftactic => exact rfl
                            · ftactic => exact rfl
                        · ftactic => exact rfl
                        · ftactic => exact rfl
                  · ftactic => exact rfl
            · ftactic => exact rfl
        · ftactic => exact rfl
  · intro J1 hJ1
    sym =>
      fsteps_nogrp
      · ftactic =>
        have h47 : stBv.toNat + 47 ≤ enBv.toNat := by c0_grind
        apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro r0 hr0
        sym =>
          fsteps_nogrp
          · ftactic =>
            rcases hr0 with hE | ⟨_, _, hM0⟩
            · exact absurd hE (by assumption)
            · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro r1 hr1
              sym =>
                fsteps_nogrp
                · ftactic =>
                  rcases hr1 with hE | ⟨_, _, hM1⟩
                  · exact absurd hE (by assumption)
                  · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro r2 hr2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        rcases hr2 with hE | ⟨_, _, hM2⟩
                        · exact absurd hE (by assumption)
                        · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro r3 hr3
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              rcases hr3 with hE | ⟨_, _, hM3⟩
                              · exact absurd hE (by assumption)
                              · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro r4 hr4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    rcases hr4 with hE | ⟨_, _, hM4⟩
                                    · exact absurd hE (by assumption)
                                    · apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn; intro
                                        r5 hr5
                                      have hN8 : (8 : BitVec 64).toNat = 8 := rfl
                                      have hN7 : (7 : BitVec 64).toNat = 7 := rfl
                                      have h47Of : r5 ≠ stepVErr →
                                          byteSlice raw stBv.toNat (stBv.toNat + 47) =
                                            stepAsciiOfStr
                                              "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF" :=
                                        by
                                        intro hr5Ne
                                        rcases hr5 with hE | ⟨_, _, hM5⟩
                                        · exact absurd hE hr5Ne
                                        · dsimp only [Arg.val] at hM0 hM1 hM2 hM3 hM4 hM5
                                          rw [hN8] at hM0 hM1 hM2 hM3 hM4; rw [hN7] at hM5
                                          rw [show (stBv + (8 : BitVec 64)).toNat = stBv.toNat + 8
                                            by c0_grind] at hM1
                                          rw [show (stBv + (16 : BitVec 64)).toNat = stBv.toNat + 16
                                            by c0_grind] at hM2
                                          rw [show (stBv + (24 : BitVec 64)).toNat = stBv.toNat + 24
                                            by c0_grind] at hM3
                                          rw [show (stBv + (32 : BitVec 64)).toNat = stBv.toNat + 32
                                            by c0_grind] at hM4
                                          rw [show (stBv + (40 : BitVec 64)).toNat = stBv.toNat + 40
                                            by c0_grind] at hM5
                                          exact schema_ap242_prefix_eq h47 hEn hM0 hM1 hM2 hM3 hM4
                                            hM5
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                          intro _
                                          have hEv : flBv.toNat % 2 = 0 := by
                                            have hAnd : (flBv &&& (1 : BitVec 64)) = 0 :=
                                              by assumption
                                            c0_grind
                                          exact ⟨hLe, hEn,
                                            Or.inl ⟨h47Of (by assumption), h47, Or.inl hEv⟩⟩
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                          intro _
                                          have hEq47 : enBv.toNat = stBv.toNat + 47 := by c0_grind
                                          exact ⟨hLe, hEn,
                                            Or.inl ⟨h47Of (by assumption), h47,
                                              Or.inr (Or.inl hEq47)⟩⟩
                                        · ftactic =>
                                          have h47Str := h47Of (by assumption)
                                          have hEq71 : enBv.toNat = stBv.toNat + 71 := by c0_grind
                                          apply wp_call_stepv_match_chunk hChunk hLenTake hBufEn
                                          intro r6 hr6
                                          sym =>
                                            fsteps_nogrp
                                            · ftactic =>
                                              rcases hr6 with hE | ⟨_, _, hM6⟩
                                              · exact absurd hE (by assumption)
                                              · apply wp_call_stepv_match_chunk hChunk hLenTake
                                                  hBufEn; intro r7 hr7
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    rcases hr7 with hE | ⟨_, _, hM7⟩
                                                    · exact absurd hE (by assumption)
                                                    · apply wp_call_stepv_match_chunk hChunk
                                                        hLenTake hBufEn; intro r8 hr8
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => exact Or.inr rfl
                                                        · ftactic =>
                                                          intro _
                                                          rcases hr8 with hE | ⟨_, _, hM8⟩
                                                          · exact absurd hE (by assumption)
                                                          · dsimp only [Arg.val] at hM6 hM7 hM8
                                                            rw [hN8, show (stBv + (47 :
                                                              BitVec 64)).toNat = stBv.toNat + 47
                                                              by c0_grind] at hM6
                                                            rw [hN8, show (stBv + (55 :
                                                              BitVec 64)).toNat = stBv.toNat + 55
                                                              by c0_grind] at hM7
                                                            rw [hN8, show (stBv + (63 :
                                                              BitVec 64)).toNat = stBv.toNat + 63
                                                              by c0_grind] at hM8
                                                            exact ⟨hLe, hEn, Or.inl ⟨h47Str, h47,
                                                              Or.inr (Or.inr ⟨hEq71,
                                                                schema_ap242_oid_eq (by omega) hEn
                                                                  h47Str hM6 hM7 (Or.inl hM8)⟩)⟩⟩
                                                        · ftactic =>
                                                          apply wp_call_stepv_match_chunk hChunk
                                                            hLenTake hBufEn; intro r9 hr9
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic => exact Or.inr rfl
                                                            · ftactic =>
                                                              intro _
                                                              rcases hr9 with hE | ⟨_, _, hM9⟩
                                                              · exact absurd hE (by assumption)
                                                              · dsimp only [Arg.val] at hM6 hM7 hM9
                                                                rw [hN8, show (stBv + (47 :
                                                                  BitVec 64)).toNat = stBv.toNat
                                                                  + 47 by c0_grind] at hM6
                                                                rw [hN8, show (stBv + (55 :
                                                                  BitVec 64)).toNat = stBv.toNat
                                                                  + 55 by c0_grind] at hM7
                                                                rw [hN8, show (stBv + (63 :
                                                                  BitVec 64)).toNat = stBv.toNat
                                                                  + 63 by c0_grind] at hM9
                                                                exact ⟨hLe, hEn, Or.inl ⟨h47Str,
                                                                  h47, Or.inr (Or.inr ⟨hEq71,
                                                                    schema_ap242_oid_eq (by omega)
                                                                      hEn h47Str hM6 hM7
                                                                      (Or.inr hM9)⟩)⟩⟩
                                                            · ftactic => exact rfl
                                                  · ftactic => exact rfl
                                            · ftactic => exact rfl
                                        · ftactic => exact rfl
                                        · ftactic => exact rfl
                                  · ftactic => exact rfl
                            · ftactic => exact rfl
                      · ftactic => exact rfl
                · ftactic => exact rfl
          · ftactic => exact rfl
      · ftactic => exact rfl

private theorem stepv_in_of_ws {raw : List UInt8} {p r : BitVec 64}
    (h : r = stepVErr ∨ (p.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length ∧
      (p.toNat + 1 < raw.length → raw.getD p.toNat 0 = 47 →
        raw.getD (p.toNat + 1) 0 = 42 → p.toNat < r.toNat))) :
    r = stepVErr ∨ r.toNat ≤ raw.length :=
  h.elim Or.inl fun h1 => Or.inr h1.2.1

private theorem stepv_in_of_chunk {raw : List UInt8} {p n r : BitVec 64} {pk : Nat}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p ≠ stepVErr ∧ r = BitVec.ofNat 64 (p.toNat + n.toNat) ∧
      stepvChunkMatches raw p.toNat pk n.toNat)) :
    r = stepVErr ∨ r.toNat ≤ raw.length := by
  rcases h with rfl | ⟨_, rfl, hm⟩
  · exact Or.inl rfl
  · right
    have hLt := bv64_maxLen_lt_c
    rw [bv64_ofNat_toNat_sv (by have := hm.2.1; omega)]
    exact hm.2.1

private theorem stepv_ne_err_of_ws {raw : List UInt8} {p r : BitVec 64}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length ∧
      (p.toNat + 1 < raw.length → raw.getD p.toNat 0 = 47 →
        raw.getD (p.toNat + 1) 0 = 42 → p.toNat < r.toNat)))
    (hne : r ≠ stepVErr) :
    p ≠ stepVErr ∧ p.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length := by
  rcases h with rfl | ⟨hGe, hLe, _⟩
  · exact absurd rfl hne
  · refine ⟨fun hE => ?_, hGe, hLe⟩
    subst hE
    have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
    have := bv64_maxLen_lt_c
    omega

private theorem stepv_ne_err_of_chunk {raw : List UInt8} {p n r : BitVec 64} {pk : Nat}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p ≠ stepVErr ∧ r = BitVec.ofNat 64 (p.toNat + n.toNat) ∧
      stepvChunkMatches raw p.toNat pk n.toNat))
    (hne : r ≠ stepVErr) :
    p ≠ stepVErr ∧ r.toNat = p.toNat + n.toNat ∧ stepvChunkMatches raw p.toNat pk n.toNat := by
  rcases h with rfl | ⟨hp, rfl, hm⟩
  · exact absurd rfl hne
  · have hLt := bv64_maxLen_lt_c
    exact ⟨hp, bv64_ofNat_toNat_sv (by have := hm.2.1; omega), hm⟩

private theorem stepv_ne_err_of_parens {raw : List UInt8} {p r : BitVec 64}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length))
    (hne : r ≠ stepVErr) :
    p ≠ stepVErr ∧ p.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length := by
  rcases h with rfl | ⟨hGe, hLe⟩
  · exact absurd rfl hne
  · refine ⟨fun hE => ?_, hGe, hLe⟩
    subst hE
    have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
    have := bv64_maxLen_lt_c
    omega

private theorem stepv_hdr_skip_entity_inv {raw : List UInt8} {p w0 k0 k1 k2 k3 k4 : BitVec 64}
    (hMax : raw.length ≤ stepVMaxLen) (_hP : p.toNat ≤ raw.length)
    (hw0 : w0 = stepVErr ∨ (p.toNat ≤ w0.toNat ∧ w0.toNat ≤ raw.length ∧
      (p.toNat + 1 < raw.length → raw.getD p.toNat 0 = 47 →
        raw.getD (p.toNat + 1) 0 = 42 → p.toNat < w0.toNat)))
    (hk0 : k0 = stepVErr ∨ (w0.toNat < k0.toNat ∧ k0.toNat ≤ raw.length))
    (hk1 : k1 = stepVErr ∨ (k0.toNat ≤ k1.toNat ∧ k1.toNat ≤ raw.length ∧
      (k0.toNat + 1 < raw.length → raw.getD k0.toNat 0 = 47 →
        raw.getD (k0.toNat + 1) 0 = 42 → k0.toNat < k1.toNat)))
    (hk2 : k2 = stepVErr ∨ (k1.toNat + 2 ≤ k2.toNat ∧ k2.toNat ≤ raw.length))
    (hk3 : k3 = stepVErr ∨ (k2.toNat ≤ k3.toNat ∧ k3.toNat ≤ raw.length ∧
      (k2.toNat + 1 < raw.length → raw.getD k2.toNat 0 = 47 →
        raw.getD (k2.toNat + 1) 0 = 42 → k2.toNat < k3.toNat)))
    (hk4 : k4 = stepVErr ∨ (k3 ≠ stepVErr ∧ k4 = BitVec.ofNat 64 (k3.toNat + 1) ∧
      stepvChunkMatches raw k3.toNat 59 1)) :
    k4 = stepVErr ∨ (p.toNat < k4.toNat ∧ k4.toNat ≤ raw.length) := by
  have hLt64 := bv64_maxLen_lt_c
  rcases hk4 with rfl | ⟨hk3Ne, rfl, hMk4⟩
  · exact Or.inl rfl
  · right
    have ⟨hk2Ne, hk3Ge, _⟩ := stepv_ne_err_of_ws hMax hk3 hk3Ne
    have ⟨hk1Ne, hk2Ge, _⟩ := stepv_ne_err_of_parens hMax hk2 hk2Ne
    have ⟨hk0Ne, hk1Ge, _⟩ := stepv_ne_err_of_ws hMax hk1 hk1Ne
    rcases hk0 with hE0 | ⟨hk0Gt, _⟩
    · exact absurd hE0 hk0Ne
    · rcases hw0 with hEw | ⟨hw0Ge, _, _⟩
      · subst hEw
        have hE : stepVErr.toNat = 2 ^ 64 - 1 := by decide
        omega
      · rw [bv64_ofNat_toNat_sv (by have := hMk4.2.1; omega)]
        exact ⟨by omega, hMk4.2.1⟩

private theorem wp_hdr_if_eq_err {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {a b : Arg Val i64} {rest : Expr Val Cont [i64]}
    (hErr : Q (stepVErr, PUnit.unit) m) (hOk : a.val ≠ b.val → wp Γ Q X rest m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.eq i64 Ty.bool h)
      (a, b, PUnit.unit)) fun p =>
      Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm stepVErr, PUnit.unit)) rest) m :=
  ⟨fun _ => hErr, fun hF => hOk (by
    dsimp only [liftCmp, CmpOp.evalBits] at hF
    simpa [beq_iff_eq] using hF)⟩

private theorem wp_hdr_if_ne_err {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {a b : Arg Val i64} {rest : Expr Val Cont [i64]}
    (hErr : Q (stepVErr, PUnit.unit) m) (hOk : a.val = b.val → wp Γ Q X rest m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.ne i64 Ty.bool h)
      (a, b, PUnit.unit)) fun p =>
      Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm stepVErr, PUnit.unit)) rest) m :=
  ⟨fun _ => hErr, fun hF => hOk (by
    dsimp only [liftCmp, CmpOp.evalBits] at hF
    simpa [bne_iff_ne] using hF)⟩

private theorem wp_hdr_if_uge_err {Γ : Env} {Q : Cont [i64]} {X : XPost} {m : Mem 64}
    {h : Ty.bool = i64.mask} {a b : Arg Val i64} {rest : Expr Val Cont [i64]}
    (hErr : Q (stepVErr, PUnit.unit) m) (hOk : a.val.toNat < b.val.toNat → wp Γ Q X rest m) :
    wp Γ Q X (Expr.let_ (Op.mk (sig := [i64, i64]) (OpCode.cmp CmpOp.uge i64 Ty.bool h)
      (a, b, PUnit.unit)) fun p =>
      Expr.jnz (Arg.var p.1) (Expr.ret (Arg.imm stepVErr, PUnit.unit)) rest) m :=
  ⟨fun _ => hErr, fun hF => hOk (by
    dsimp only [liftCmp, CmpOp.evalBits] at hF
    have hNl : ¬ (b.val.toNat ≤ a.val.toNat) := by
      intro hle
      have ht : b.val.ule a.val = true := BitVec.ule_iff_le.mpr hle
      exact Bool.noConfusion (ht.symm.trans hF)
    omega)⟩

/-- 17. `brep_stepv_check_header_wp`: proves `StepVHeaderOk`. -/
public theorem brep_stepv_check_header_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hSkipPar : Γ.Has "brep_stepv_skip_parens" brepStepvSkipParensSpec)
    (hSkipStr : Γ.Has "brep_stepv_skip_str" brepStepvSkipStrSpec)
    (hSchema : Γ.Has "brep_stepv_check_schema_str" brepStepvCheckSchemaStrSpec)
    (hKwEnd : Γ.Has "brep_stepv_kw_end" brepStepvKwEndSpec) :
    ∀ xs m Q X, brepStepvCheckHeaderSpec xs m Q X →
      Func.wp Γ brep_stepv_check_header.body xs m Q X := by
  dsimp [brep_stepv_check_header]
  rintro ⟨bufPtr, lenBv, flBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  have hErrQ : Q (stepVErr, PUnit.unit) m := hQ stepVErr (Or.inl rfl)
  unfold Func.wp brep_stepv_check_header_body
  apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr (Nat.zero_le _)) hm; intro p0 hp0
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p1 hp1
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p2 hp2
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp2) hm; intro p3 hp3
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p4 hp4
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp4) hm; intro p5 hp5
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p6 hp6
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p7 hp7
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp7) hm; intro p8 hp8
  apply wp_call_stepv_skip_parens hSkipPar hLen hm; intro p9 hp9
  apply wp_hdr_if_eq_err hErrQ; intro h9Ne
  have ⟨h8Ne, h8Le, h9Le⟩ := stepv_ne_err_of_parens hMax hp9 h9Ne
  have ⟨h7Ne, h7Le, _⟩ := stepv_ne_err_of_ws hMax hp8 h8Ne
  have ⟨h6Ne, h7Eq, hM7⟩ := stepv_ne_err_of_chunk hMax hp7 h7Ne
  have ⟨h5Ne, h6Eq, hM6⟩ := stepv_ne_err_of_chunk hMax hp6 h6Ne
  have ⟨h4Ne, h4Le, _⟩ := stepv_ne_err_of_ws hMax hp5 h5Ne
  have ⟨h3Ne, h4Eq, hM4⟩ := stepv_ne_err_of_chunk hMax hp4 h4Ne
  have ⟨h2Ne, h2Le, _⟩ := stepv_ne_err_of_ws hMax hp3 h3Ne
  have ⟨h1Ne, h2Eq, hM2⟩ := stepv_ne_err_of_chunk hMax hp2 h2Ne
  have ⟨_, h1Eq, hM1⟩ := stepv_ne_err_of_chunk hMax hp1 h1Ne
  dsimp only [Arg.val] at *
  have hN8 : (8 : BitVec 64).toNat = 8 := rfl
  have hN5 : (5 : BitVec 64).toNat = 5 := rfl
  have hN7 : (7 : BitVec 64).toNat = 7 := rfl
  have hIsoStr : byteSlice raw p0.toNat (p0.toNat + 13) = stepAsciiOfStr "ISO-10303-21;" := by
    have s1 := byteSlice_chunk_str "ISO-1030" hM1 rfl (by decide)
    have s2 := byteSlice_chunk_str "3-21;" hM2 rfl (by decide)
    rw [hN8] at s1; rw [h1Eq, hN8, hN5] at s2
    rw [← byteSlice_append raw (b := p0.toNat + 8) (by omega) (by omega), s1, s2]; decide
  have hHdrStr : byteSlice raw p3.toNat (p3.toNat + 7) = stepAsciiOfStr "HEADER;" := by
    have s := byteSlice_chunk_str "HEADER;" hM4 rfl (by decide); rwa [hN7] at s
  have hFdStr : byteSlice raw p5.toNat (p5.toNat + 16) = stepAsciiOfStr "FILE_DESCRIPTION" := by
    have s1 := byteSlice_chunk_str "FILE_DES" hM6 rfl (by decide)
    have s2 := byteSlice_chunk_str "CRIPTION" hM7 rfl (by decide)
    rw [hN8] at s1; rw [h6Eq, hN8] at s2
    rw [← byteSlice_append raw (b := p5.toNat + 8) (by omega) (by omega), s1, s2]; decide
  have hOrd1 : p0.toNat + 13 ≤ p3.toNat ∧ p3.toNat + 7 ≤ p5.toNat ∧
      p5.toNat + 16 ≤ p9.toNat := by omega
  clear h9Ne h8Ne h7Ne h7Le h6Ne h7Eq hM7 h5Ne h6Eq hM6 h4Ne h4Le h3Ne h4Eq hM4
    h2Ne h2Le h1Ne h2Eq hM2 h1Eq hM1 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9
  have h8Add1 : (p8 + 1#64).toNat = p8.toNat + 1 := bv64_add1_c (x := p8) (by omega)
  apply wp_hdr_add1
  apply wp_call_stepv_skip_ws (posBv := p8 + 1#64) hSkipWs hLen (Or.inr (by omega)) hm
  intro fdp0 hfdp0
  apply wp_call_stepv_skip_parens hSkipPar hLen hm; intro fdp1 hfdp1
  apply wp_call_stepv_skip_ws hSkipWs hLen (hfdp1.elim Or.inl fun h => Or.inr h.2) hm
  intro fdp2 hfdp2
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro fdp3 hfdp3
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hfdp3) hm; intro fdp4 hfdp4
  apply wp_call_stepv_skip_str hSkipStr hLen hm; intro fdp5 hfdp5
  apply wp_call_stepv_skip_ws hSkipWs hLen (hfdp5.elim Or.inl fun h => Or.inr h.2) hm
  intro fdp6 hfdp6
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro fdp7 hfdp7
  apply wp_hdr_if_ne_err hErrQ; intro hFdpEq
  clear hFdpEq hfdp0 hfdp1 hfdp2 hfdp3 hfdp4 hfdp5 hfdp6 hfdp7 fdp0 fdp1 fdp2 fdp3 fdp4 fdp5 fdp6
    fdp7 h8Add1 h8Le
  apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr h9Le) hm; intro p10 hp10
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p11 hp11
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp11) hm; intro p12 hp12
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p13 hp13
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p14 hp14
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp14) hm; intro p15 hp15
  apply wp_call_stepv_skip_parens hSkipPar hLen hm; intro p16 hp16
  apply wp_hdr_if_eq_err hErrQ; intro h16Ne
  have ⟨h15Ne, h15Le, h16Le⟩ := stepv_ne_err_of_parens hMax hp16 h16Ne
  have ⟨h14Ne, h14Le, _⟩ := stepv_ne_err_of_ws hMax hp15 h15Ne
  have ⟨h13Ne, h14Eq, hM14⟩ := stepv_ne_err_of_chunk hMax hp14 h14Ne
  have ⟨h12Ne, h13Eq, hM13⟩ := stepv_ne_err_of_chunk hMax hp13 h13Ne
  have ⟨h11Ne, h11Le, _⟩ := stepv_ne_err_of_ws hMax hp12 h12Ne
  have ⟨h10Ne, h11Eq, _⟩ := stepv_ne_err_of_chunk hMax hp11 h11Ne
  have ⟨_, h9LeW, _⟩ := stepv_ne_err_of_ws hMax hp10 h10Ne
  dsimp only [Arg.val] at *
  have hN1 : (1 : BitVec 64).toNat = 1 := rfl
  have hFnStr : byteSlice raw p12.toNat (p12.toNat + 9) = stepAsciiOfStr "FILE_NAME" := by
    have s1 := byteSlice_chunk_str "FILE_NAM" hM13 rfl (by decide)
    have s2 := byteSlice_chunk_str "E" hM14 rfl (by decide)
    rw [hN8] at s1; rw [h13Eq, hN8, hN1] at s2
    rw [← byteSlice_append raw (b := p12.toNat + 8) (by omega) (by omega), s1, s2]; decide
  have hOrd2 : p5.toNat + 16 ≤ p12.toNat ∧ p12.toNat + 9 ≤ p16.toNat := by omega
  clear h16Ne h15Ne h14Ne h14Le h13Ne h14Eq hM14 h12Ne h13Eq hM13 h11Ne h11Le
    h10Ne h11Eq h9LeW hp10 hp11 hp12 hp13 hp14 hp15 hp16 h9Le
  have h15Add1 : (p15 + 1#64).toNat = p15.toNat + 1 := bv64_add1_c (x := p15) (by omega)
  apply wp_hdr_add1
  apply wp_call_stepv_skip_ws (posBv := p15 + 1#64) hSkipWs hLen (Or.inr (by omega)) hm
  intro fnp0 hfnp0
  apply wp_call_stepv_skip_str hSkipStr hLen hm; intro fnp1 hfnp1
  apply wp_call_stepv_skip_ws hSkipWs hLen (hfnp1.elim Or.inl fun h => Or.inr h.2) hm
  intro fnp2 hfnp2
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro fnp3 hfnp3
  apply wp_hdr_if_eq_err hErrQ; intro hFnp1
  apply wp_hdr_if_uge_err hErrQ; intro hFnp2
  clear hFnp1 hFnp2 hfnp0 hfnp1 hfnp2 hfnp3 fnp0 fnp1 fnp2 fnp3 h15Add1 h15Le
  apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr h16Le) hm; intro p17 hp17
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p18 hp18
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp18) hm; intro p19 hp19
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p20 hp20
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p21 hp21
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hp21) hm; intro fsOpen hfsOpen
  apply wp_call_stepv_skip_parens hSkipPar hLen hm; intro fsEnd hfsEnd
  apply wp_hdr_if_eq_err hErrQ; intro hFsEndNe
  have ⟨hFsOpenNe, hFsOpenLe, hFsEndLe⟩ := stepv_ne_err_of_parens hMax hfsEnd hFsEndNe
  have ⟨h21Ne, h21Le, _⟩ := stepv_ne_err_of_ws hMax hfsOpen hFsOpenNe
  have ⟨h20Ne, h21Eq, hM21⟩ := stepv_ne_err_of_chunk hMax hp21 h21Ne
  have ⟨h19Ne, h20Eq, hM20⟩ := stepv_ne_err_of_chunk hMax hp20 h20Ne
  have ⟨h18Ne, h18Le, _⟩ := stepv_ne_err_of_ws hMax hp19 h19Ne
  have ⟨h17Ne, h18Eq, _⟩ := stepv_ne_err_of_chunk hMax hp18 h18Ne
  have ⟨_, h16LeW, _⟩ := stepv_ne_err_of_ws hMax hp17 h17Ne
  dsimp only [Arg.val] at *
  have hN3 : (3 : BitVec 64).toNat = 3 := rfl
  have hFsStr : byteSlice raw p19.toNat (p19.toNat + 11) = stepAsciiOfStr "FILE_SCHEMA" := by
    have s1 := byteSlice_chunk_str "FILE_SCH" hM20 rfl (by decide)
    have s2 := byteSlice_chunk_str "EMA" hM21 rfl (by decide)
    rw [hN8] at s1; rw [h20Eq, hN8, hN3] at s2
    rw [← byteSlice_append raw (b := p19.toNat + 8) (by omega) (by omega), s1, s2]; decide
  have hPOrd : p0.toNat + 13 ≤ p3.toNat ∧ p3.toNat + 7 ≤ p5.toNat ∧
      p5.toNat + 16 ≤ p12.toNat ∧ p12.toNat + 9 ≤ p19.toNat ∧
      p19.toNat + 11 ≤ fsOpen.toNat ∧ fsOpen.toNat + 2 ≤ fsEnd.toNat := by omega
  clear hFsEndNe hFsOpenNe h21Ne h21Le h20Ne h21Eq hM21 h19Ne h20Eq hM20 h18Ne h18Le
    h17Ne h18Eq h16LeW hOrd1 hOrd2 h16Le hp17 hp18 hp19 hp20 hp21 hfsOpen hfsEnd
  have hFsO1 : (fsOpen + 1#64).toNat = fsOpen.toNat + 1 := bv64_add1_c (x := fsOpen) (by omega)
  apply wp_hdr_add1
  apply wp_call_stepv_skip_ws (posBv := fsOpen + 1#64) hSkipWs hLen (Or.inr (by omega)) hm
  intro sp0 hsp0
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro sp1 hsp1
  apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hsp1) hm; intro sp hsp
  apply wp_hdr_if_eq_err hErrQ; intro hSpNe
  apply wp_hdr_if_uge_err hErrQ; intro hSpLtFs
  have ⟨hSp1Ne, hSpGe1, _⟩ := stepv_ne_err_of_ws hMax hsp hSpNe
  have ⟨hSp0Ne, hSp1Eq, _⟩ := stepv_ne_err_of_chunk hMax hsp1 hSp1Ne
  have ⟨_, hSp0Ge, _⟩ := stepv_ne_err_of_ws hMax hsp0 hSp0Ne
  dsimp only [Arg.val] at hSpLtFs hSpGe1 hSp1Eq hSp0Ge
  rw [hFsO1] at hSp0Ge
  have hSpLt : sp.toNat < raw.length := by omega
  sym => fsteps_nogrp; ftactic =>
  apply wp_load8_buf hBuf hSpLt
  sym =>
    fsteps_nogrp
    · ftactic => exact hErrQ
    ftactic =>
      apply wp_call_stepv_skip_str hSkipStr hLen hm; intro strEnd hstrEnd
      sym =>
        fsteps_nogrp
        · ftactic => exact hErrQ
        · ftactic => exact hErrQ
        · ftactic => exact hErrQ
        ftactic =>
          rcases hstrEnd with hE | ⟨hStrGe, hStrLe⟩
          · exact absurd hE (by assumption)
          · have hSp1 : (sp + (1 : BitVec 64)).toNat = sp.toNat + 1 :=
              bv64_add1_c (x := sp) (by omega)
            have hSe1 : (strEnd - (1 : BitVec 64)).toNat = strEnd.toNat - 1 := by c0_grind
            dsimp only [Arg.val] at hStrGe ⊢
            apply wp_call_stepv_check_schema_str (stBv := sp + 1)
              (enBv := strEnd - 1) hSchema (by omega) (by omega) hm
            intro schRes _ hSchOk
            apply wp_hdr_if_eq_err hErrQ; intro hSchNe
            have hSch : StepVSchemaStrOk raw (sp.toNat + 1) (strEnd.toNat - 1) flBv.toNat := by
              rw [← hSp1, ← hSe1]
              exact hSchOk (by
                rcases (by assumption : schRes = 0 ∨ schRes = 1) with h0 | h1
                · exact absurd h0 hSchNe
                · exact h1)
            clear hsp0 hsp1 hsp hSp1Ne hSp0Ne hSpNe hSchNe hSchOk hSp1 hSe1 hFsO1
            apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hStrLe) hm; intro sp20 hsp20
            floop_inv
              (inv := fun (sp2, ()) ml =>
                ml = m ∧ (sp2 = stepVErr ∨ sp2.toNat ≤ raw.length))
              (μ := fun (sp2, ()) =>
                if sp2 = stepVErr then 0 else raw.length - sp2.toNat)
            · fjump; exact ⟨rfl, stepv_in_of_ws hsp20⟩
            · rename_i hM2 hSp2In
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := []) (P := fun () mle2 => mle2 = m)
                  · intro _ _ mle2 hmle2; rw [hmle2]; try dsimp only [Blocks.get]
                    apply wp_call_stepv_match_chunk hChunk hLen hm; intro sp2a hsp2a
                    apply wp_call_stepv_skip_ws hSkipWs hLen (stepv_in_of_chunk hMax hsp2a) hm
                    intro sp2b _
                    apply wp_call_stepv_match_chunk hChunk hLen hm; intro sp2c _
                    apply wp_hdr_if_ne_err hErrQ; intro _
                    apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hFsEndLe) hm
                    intro q0 hq0
                    apply wp_call_stepv_match_chunk hChunk hLen hm; intro q1 hq1
                    have hq1Inv : q1 = stepVErr ∨
                        (fsEnd.toNat < q1.toNat ∧ q1.toNat ≤ raw.length) := by
                      dsimp only [Arg.val] at hq0 hq1
                      rcases hq1 with rfl | ⟨hq0Ne, rfl, hMq1⟩
                      · exact Or.inl rfl
                      · have ⟨_, hq0Ge, _⟩ := stepv_ne_err_of_ws hMax hq0 hq0Ne
                        have h1 : (1 : BitVec 64).toNat = 1 := rfl
                        right
                        rw [bv64_ofNat_toNat_sv (by have := hMq1.2.1; omega)]
                        exact ⟨by omega, hMq1.2.1⟩
                    sym => fsteps_nogrp; ftactic =>
                    floop_inv
                      (inv := fun (p, fe, ()) ml =>
                        ml = m ∧
                        (p = stepVErr ∨ (fsEnd.toNat < p.toNat ∧ p.toNat ≤ raw.length)) ∧
                        (fe = 0 ∨ (fe = 1 ∧ ∃ pEs, fsEnd.toNat < pEs ∧ pEs + 7 = p.toNat ∧
                          p ≠ stepVErr ∧
                          byteSlice raw pEs (pEs + 7) = stepAsciiOfStr "ENDSEC;")))
                      (μ := fun (p, fe, ()) =>
                        if p = stepVErr ∨ fe ≠ 0 then 0
                        else (raw.length - p.toNat) * 2 + 1)
                    · fjump; exact ⟨rfl, hq1Inv, Or.inl rfl⟩
                    · rename_i hM hPInv hFeInv
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_join_group (ts := []) (P := fun () mle => mle = m)
                          · intro _ _ mle hmle; rw [hmle]; try dsimp only [Blocks.get]
                            apply wp_hdr_if_eq_err hErrQ; intro hFeNe0
                            have hFe1 : fe = 1 ∧ ∃ pEs, fsEnd.toNat < pEs ∧ pEs + 7 = p.toNat ∧
                                p ≠ stepVErr ∧
                                byteSlice raw pEs (pEs + 7) = stepAsciiOfStr "ENDSEC;" :=
                              hFeInv.resolve_left hFeNe0
                            rcases hFe1 with ⟨_, pEs, hpEsGt, hpEsEq, hpNe, hEsStr⟩
                            have hpLe : p.toNat ≤ raw.length :=
                              hPInv.elim (fun h => absurd h hpNe) fun h => h.2
                            apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hpLe) hm
                            intro d0 hd0
                            apply wp_call_stepv_match_chunk hChunk hLen hm; intro d1 hd1
                            apply wp_call_stepv_skip_ws hSkipWs hLen
                              (stepv_in_of_chunk hMax hd1) hm; intro d2 hd2
                            apply wp_join_group (ts := [i64])
                              (P := fun (d3, ()) mld =>
                                mld = m ∧ (d3 = stepVErr ∨
                                  (d2 ≠ stepVErr ∧ d2.toNat ≤ d3.toNat ∧ d3.toNat ≤ raw.length)))
                            · rintro _ ⟨d3, ⟨⟩⟩ mld ⟨hmld, hd3⟩; rw [hmld]
                              try dsimp only [Blocks.get]
                              apply wp_call_stepv_match_chunk (posBv := d3) hChunk hLen hm
                              intro d4 hd4
                              try dsimp only [Arg.val] at hd0 hd1 hd2 hd3 hd4 ⊢
                              apply hQ d4
                              rcases hd4 with rfl | ⟨hd3Ne, rfl, hMd4⟩
                              · exact Or.inl rfl
                              · right
                                rcases hd3 with hE | ⟨hd2Ne, hd3Ge, _⟩
                                · exact absurd hE hd3Ne
                                · have ⟨hd1Ne, hd2Ge, _⟩ := stepv_ne_err_of_ws hMax hd2 hd2Ne
                                  have ⟨hd0Ne, hd1Eq, hMd1⟩ := stepv_ne_err_of_chunk hMax hd1 hd1Ne
                                  have ⟨_, hd0Ge, _⟩ := stepv_ne_err_of_ws hMax hd0 hd0Ne
                                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                                  have h4 : (4 : BitVec 64).toNat = 4 := rfl
                                  have hD4ToN : (BitVec.ofNat 64
                                      (d3.toNat + (1 : BitVec 64).toNat)).toNat = d3.toNat + 1 := by
                                    rw [bv64_ofNat_toNat_sv (by have := hMd4.2.1; omega), h1]
                                  have hDataStr : byteSlice raw d0.toNat (d0.toNat + 4) =
                                      stepAsciiOfStr "DATA" := by
                                    have s := byteSlice_chunk_str "DATA" hMd1 rfl (by decide)
                                    rwa [h4] at s
                                  refine ⟨by rw [hD4ToN]; have := hMd4.2.1; omega,
                                    p0.toNat, p3.toNat, p5.toNat, p12.toNat, p19.toNat,
                                    sp.toNat + 1, strEnd.toNat - 1, pEs, d0.toNat,
                                    hPOrd.1, hPOrd.2.1, hPOrd.2.2.1, hPOrd.2.2.2.1,
                                    by omega, by omega, by omega, by omega,
                                    by rw [hD4ToN]; omega,
                                    hIsoStr, hHdrStr, hFdStr, hFnStr, hFsStr, hSch,
                                    hEsStr, hDataStr⟩
                            · intro Jd hJd
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hd2Ne : d2 ≠ stepVErr := by assumption
                                  have hd2Lt : d2.toNat < raw.length := by omega
                                  apply wp_load8_buf hBuf hd2Lt
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      apply wp_call_stepv_skip_parens (posBv := d2) hSkipPar hLen hm
                                      intro dp hdp
                                      apply wp_call_stepv_skip_ws (posBv := dp) hSkipWs hLen
                                        (hdp.elim Or.inl fun h => Or.inr h.2) hm; intro dpw hdpw
                                      apply hJd (dpw, ()) m
                                      refine ⟨rfl, ?_⟩
                                      rcases hdpw with rfl | ⟨hGeW, hLeW, _⟩
                                      · exact Or.inl rfl
                                      · rcases hdp with rfl | ⟨hGeP, _⟩
                                        · have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                                          omega
                                        · exact Or.inr ⟨hd2Ne, by omega, hLeW⟩
                                    · ftactic =>
                                      exact ⟨rfl, Or.inr ⟨hd2Ne, Nat.le_refl _, by omega⟩⟩
                                · ftactic =>
                                  exact ⟨rfl, (stepv_in_of_ws hd2).elim Or.inl fun hLe2 =>
                                    Or.inr ⟨by assumption, Nat.le_refl _, hLe2⟩⟩
                                · ftactic =>
                                  have hE : d2 = stepVErr := by assumption
                                  exact ⟨rfl, Or.inl hE⟩
                          · intro Je hJe
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hpNe : p ≠ stepVErr := by assumption
                                have hfe0 : fe = 0 := by assumption
                                have hpBnd : fsEnd.toNat < p.toNat ∧ p.toNat ≤ raw.length :=
                                  hPInv.elim (fun h => absurd h hpNe) id
                                apply wp_call_stepv_skip_ws (posBv := p) hSkipWs hLen
                                  (Or.inr hpBnd.2) hm; intro w0 hw0
                                apply wp_call_stepv_match_chunk (posBv := w0) hChunk hLen hm
                                intro tryEs htryEs
                                apply wp_join_group (ts := [i64, i64])
                                  (P := fun (p', fe', ()) ml' =>
                                    (if p' = stepVErr ∨ fe' ≠ 0 then 0
                                      else (raw.length - p'.toNat) * 2 + 1) <
                                    (if p = stepVErr ∨ fe ≠ 0 then 0
                                      else (raw.length - p.toNat) * 2 + 1) ∧
                                    ml' = m ∧
                                    (p' = stepVErr ∨ (fsEnd.toNat < p'.toNat ∧
                                      p'.toNat ≤ raw.length)) ∧
                                    (fe' = 0 ∨ (fe' = 1 ∧ ∃ pEs, fsEnd.toNat < pEs ∧
                                      pEs + 7 = p'.toNat ∧ p' ≠ stepVErr ∧
                                      byteSlice raw pEs (pEs + 7) = stepAsciiOfStr "ENDSEC;")))
                                · rintro _ ⟨p', fe', ⟨⟩⟩ ml' ⟨hDec, hInv⟩
                                  try dsimp only [Blocks.get]
                                  exact hM (p', fe', ()) ml' hDec hInv
                                · intro Jlp hJlp
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      try dsimp only [Arg.val] at hw0 htryEs
                                      have ⟨hw0Ne, hEsEq, hMEs⟩ :=
                                        stepv_ne_err_of_chunk hMax htryEs (by assumption)
                                      have ⟨_, hw0Ge, _⟩ := stepv_ne_err_of_ws hMax hw0 hw0Ne
                                      have h7 : (7 : BitVec 64).toNat = 7 := rfl
                                      have hEsStr : byteSlice raw w0.toNat (w0.toNat + 7) =
                                          stepAsciiOfStr "ENDSEC;" := by
                                        have s := byteSlice_chunk_str "ENDSEC;" hMEs rfl (by decide)
                                        rwa [h7] at s
                                      refine ⟨by simp [hpNe, hfe0], rfl,
                                        Or.inr ⟨by omega, by have := hMEs.2.1; omega⟩,
                                        Or.inr ⟨rfl, w0.toNat, by omega, by omega,
                                          by assumption, hEsStr⟩⟩
                                    · ftactic =>
                                      apply wp_call_stepv_kw_end (posBv := w0) hKwEnd hLen hm
                                      intro k0 hk0
                                      apply wp_call_stepv_skip_ws (posBv := k0) hSkipWs hLen
                                        (hk0.elim Or.inl fun h => Or.inr h.2) hm; intro k1 hk1
                                      apply wp_call_stepv_skip_parens (posBv := k1) hSkipPar hLen hm
                                      intro k2 hk2
                                      apply wp_call_stepv_skip_ws (posBv := k2) hSkipWs hLen
                                        (hk2.elim Or.inl fun h => Or.inr h.2) hm; intro k3 hk3
                                      apply wp_call_stepv_match_chunk (posBv := k3) hChunk hLen hm
                                      intro k4 hk4
                                      try dsimp only [Arg.val] at hw0 hk0 hk1 hk2 hk3 hk4
                                      have hK4Inv := stepv_hdr_skip_entity_inv hMax hpBnd.2 hw0 hk0
                                        hk1 hk2 hk3 hk4
                                      refine hJlp (k4, fe, ()) m ⟨?_, rfl,
                                        hK4Inv.elim Or.inl fun h => Or.inr ⟨by omega, h.2⟩,
                                        Or.inl hfe0⟩
                                      rcases hK4Inv with rfl | ⟨hGt, _⟩
                                      · simp [hpNe, hfe0]
                                      · by_cases hE4 : k4 = stepVErr
                                        · simp [hE4, hpNe, hfe0]
                                        · simp [hE4, hpNe, hfe0]; omega
                              all_goals (ftactic => exact rfl)
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hSp2Ne : sp2 ≠ stepVErr := by assumption
                        have hSp2Lt : sp2.toNat < raw.length := by omega
                        apply wp_load8_buf hBuf hSp2Lt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hSp21 := bv64_add1_c (x := sp2) (by omega)
                            apply wp_call_stepv_skip_ws (posBv := sp2 + 1) hSkipWs hLen
                              (Or.inr (by omega)) hm; intro sp2n hsp2n
                            apply wp_call_stepv_skip_str hSkipStr hLen hm; intro s2e hs2e
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hErrQ
                              · ftactic => exact hErrQ
                              · ftactic => exact hErrQ
                              · ftactic =>
                                rcases hs2e with hE | ⟨hS2Ge, hS2Le⟩
                                · exact absurd hE (by assumption)
                                · rcases hsp2n with hEn | ⟨hGeN, _, _⟩
                                  · subst hEn
                                    dsimp only [Arg.val] at hS2Ge hS2Le
                                    have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                                    omega
                                  · apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hS2Le) hm
                                    intro sp2w hsp2w
                                    dsimp only [Arg.val] at hS2Ge hS2Le hGeN
                                    rcases hsp2w with rfl | ⟨hGeW, hLeW, _⟩
                                    · exact hM2 (stepVErr, ()) m (by simp [hSp2Ne]; omega)
                                        ⟨rfl, Or.inl rfl⟩
                                    · have hWNe : sp2w ≠ stepVErr := by
                                        intro heq; subst heq
                                        have : stepVErr.toNat = 2 ^ 64 - 1 := by decide
                                        omega
                                      exact hM2 (sp2w, ()) m (by simp [hWNe, hSp2Ne]; omega)
                                        ⟨rfl, Or.inr hLeW⟩
                          · ftactic => exact rfl
                      · ftactic => exact rfl
                      · ftactic => exact rfl
public theorem brep_stepv_skip_name_comma_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hSkipStr : Γ.Has "brep_stepv_skip_str" brepStepvSkipStrSpec)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec) :
    ∀ xs m Q X, brepStepvSkipNameCommaSpec xs m Q X →
      Func.wp Γ brep_stepv_skip_name_comma.body xs m Q X := by
  dsimp [brep_stepv_skip_name_comma]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hIn, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_skip_name_comma_body
  apply wp_call_stepv_skip_ws hSkipWs hLen hIn hm; intro p1 hp1
  apply wp_call_stepv_skip_str hSkipStr hLen hm; intro p2 hp2
  have hp2In : p2 = stepVErr ∨ p2.toNat ≤ raw.length :=
    hp2.elim Or.inl fun h => Or.inr h.2
  apply wp_call_stepv_skip_ws hSkipWs hLen hp2In hm; intro p3 hp3
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p4 hp4
  have hp4In : p4 = stepVErr ∨ p4.toNat ≤ raw.length :=
    hp4.elim Or.inl fun ⟨_, hEq, _, hLe, _⟩ => Or.inr (by
      rw [hEq, bv64_ofNat_toNat_sv (by
        have : (1 : BitVec 64).toNat = 1 := rfl; omega)]; exact hLe)
  apply wp_call_stepv_skip_ws hSkipWs hLen hp4In hm; intro p5 hp5
  dsimp only [Arg.val] at hp1 hp2 hp3 hp4 hp5
  apply hQ p5
  rcases hp5 with rfl | ⟨hGe5, hLe5, _⟩
  · exact Or.inl rfl
  · rcases hp4 with rfl | ⟨hp3Ne, hp4Eq, _, hLe4, _⟩
    · have hE : stepVErr.toNat = 2 ^ 64 - 1 := by decide
      omega
    · rcases hp3 with hE3 | ⟨hGe3, hLe3, _⟩
      · exact absurd hE3 hp3Ne
      · rcases hp2 with rfl | ⟨hGe2, hLe2⟩
        · have hE : stepVErr.toNat = 2 ^ 64 - 1 := by decide
          omega
        · rcases hp1 with rfl | ⟨hGe1, hLe1, _⟩
          · have hE : stepVErr.toNat = 2 ^ 64 - 1 := by decide
            omega
          · have h1 : (1 : BitVec 64).toNat = 1 := rfl
            have h4n : p4.toNat = p3.toNat + 1 := by
              rw [hp4Eq, bv64_ofNat_toNat_sv (by omega), h1]
            exact Or.inr ⟨by omega, hLe5⟩

/-- 19. `brep_stepv_parse_ref_wp`. -/
public theorem brep_stepv_parse_ref_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hEnd : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hVal : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec) :
    ∀ xs m Q X, brepStepvParseRefSpec xs m Q X →
      Func.wp Γ brep_stepv_parse_ref.body xs m Q X := by
  dsimp [brep_stepv_parse_ref]
  rintro ⟨bufPtr, lenBv, posBv, msBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hIn, hMs, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_parse_ref_body
  apply wp_call_stepv_skip_ws_det hSkipWs hLen hIn hm; intro p1 hDetWs hp1
  sym =>
    fsteps_nogrp
    · ftactic =>
      intro hNeP
      have hWs := hDetWs hNeP
      have hP1E : p1 = stepVErr := by assumption
      unfold stepVParseRefFn; simp only [← hWs, hP1E, true_or, ↓reduceIte]; rfl
    · ftactic => exact Or.inl rfl
    · ftactic =>
      intro hNeP
      have hWs := hDetWs hNeP
      have hGe : p1.toNat ≥ raw.length := by omega
      unfold stepVParseRefFn; simp only [← hWs, hGe, or_true, true_or, ↓reduceIte]; rfl
    · ftactic => exact Or.inl rfl
    · ftactic =>
      rcases hp1 with hE | ⟨hGe1, hLe1, _⟩
      · exact absurd hE (by assumption)
      · have hp1Lt : p1.toNat < raw.length := by omega
        have hp1Ne : p1 ≠ stepVErr := by assumption
        apply wp_load8_buf hBuf hp1Lt
        sym =>
          fsteps_nogrp
          · ftactic =>
            intro hNeP
            have hWs := hDetWs hNeP
            have hNe35 : raw.getD p1.toNat 0 ≠ 35 := by
              have h : BitVec.setWidth 64 (raw[p1.toNat]'hp1Lt).toBitVec ≠ 35 := by assumption
              intro heq; apply h
              have hgd : raw.getD p1.toNat 0 = raw[p1.toNat]'hp1Lt := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1Lt]; rfl
              rw [hgd] at heq; rw [heq]; decide
            have hBad35 : p1 = stepVErr ∨ p1.toNat ≥ raw.length ∨ raw.getD p1.toNat 0 ≠ 35 :=
              Or.inr (Or.inr hNe35)
            unfold stepVParseRefFn; simp only [← hWs, hBad35, ↓reduceIte]; rfl
          · ftactic => exact Or.inl rfl
          · ftactic =>
            have hEq35 : raw.getD p1.toNat 0 = 35 := by
              have h : BitVec.setWidth 64 (raw[p1.toNat]'hp1Lt).toBitVec = 35 := by assumption
              have hgd : raw.getD p1.toNat 0 = raw[p1.toNat]'hp1Lt := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1Lt]; rfl
              rw [hgd]
              have hTn := congrArg BitVec.toNat h
              rw [bv8_zext64_toNat_sv, UInt8.toNat_toBitVec] at hTn
              exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq
                (by rw [UInt8.toNat_toBitVec, hTn]; rfl))
            have hNotBadP : ¬ (p1 = stepVErr ∨ p1.toNat ≥ raw.length ∨ raw.getD p1.toNat 0 ≠ 35) :=
              by intro h; rcases h with h | h | h; exact hp1Ne h; omega; exact h hEq35
            have hp11 := bv64_add1_c (x := p1) (by omega)
            apply wp_call_stepv_u64_end_det hEnd hLen hm; intro en hDetEn hen
            sym =>
              fsteps_nogrp
              · ftactic =>
                intro hNeP
                have hWs := hDetWs hNeP
                have hEnE : en = stepVErr := by assumption
                unfold stepVParseRefFn
                dsimp only [Arg.val] at hDetEn
                rw [hp11] at hDetEn
                simp only [← hWs, hNotBadP, ↓reduceIte, ← hDetEn, hEnE]; rfl
              · ftactic => exact Or.inl rfl
              · ftactic =>
                rcases hen with hEe | ⟨hGtE, hLeE, h18E, hDigsE⟩
                · exact absurd hEe (by assumption)
                · dsimp only [Arg.val] at hDetEn hGtE h18E hDigsE ⊢
                  rw [hp11] at hDetEn hGtE h18E hDigsE
                  have hEnNe : en ≠ stepVErr := by assumption
                  apply wp_call_stepv_u64_val_det (stBv := p1 + 1) hVal (by omega) hLeE hm
                  intro idBv hDetVal
                  have hIdVal : idBv.toNat = stepvU64ValPure raw (p1.toNat + 1) en.toNat := by
                    rw [hp11] at hDetVal; exact hDetVal h18E hDigsE
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                      intro hNeP
                      have hWs := hDetWs hNeP
                      have hId0 : idBv.toNat = 0 :=
                        congrArg BitVec.toNat (by assumption : idBv = 0)
                      unfold stepVParseRefFn
                      simp only [← hWs, hNotBadP, ↓reduceIte, ← hDetEn, hEnNe, ← hIdVal, hId0,
                        true_or]; rfl
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                      intro hNeP
                      have hWs := hDetWs hNeP
                      have hIdGe : idBv.toNat ≥ msBv.toNat := by omega
                      unfold stepVParseRefFn
                      simp only [← hWs, hNotBadP, ↓reduceIte, ← hDetEn, hEnNe, ← hIdVal, hIdGe,
                        or_true]; rfl
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                      intro hNeP
                      have hWs := hDetWs hNeP
                      have hidPos : 1 ≤ idBv.toNat := by
                        have hne : idBv ≠ 0 := by assumption
                        exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                      have hidLt : idBv.toNat < msBv.toNat := by omega
                      unfold stepVParseRefFn
                      simp only [← hWs, hNotBadP, ↓reduceIte, ← hDetEn, hEnNe, ← hIdVal,
                        show ¬ (idBv.toNat = 0 ∨ idBv.toNat ≥ msBv.toNat) by omega]
                      have hIdBv : BitVec.ofNat 64 idBv.toNat = idBv :=
                        BitVec.eq_of_toNat_eq
                          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt idBv.isLt])
                      rw [hIdBv]; rfl
                    · ftactic =>
                      have hidPos : 1 ≤ idBv.toNat := by
                        have hne : idBv ≠ 0 := by assumption
                        exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                      have hidLt : idBv.toNat < msBv.toNat := by omega
                      have hEnLt32 : en.toNat < 2 ^ 32 := by unfold stepVMaxLen at hMax; omega
                      have hIdLt32 : idBv.toNat < 2 ^ 32 := by unfold stepVMaxSlots at hMs; omega
                      have hShr := bv64_packn_shr_c (s := 32) (by decide) en idBv hEnLt32 hIdLt32
                      have hLo := bv64_pack32_lo_c en idBv hIdLt32
                      exact Or.inr ⟨by rw [hShr]; omega, by rw [hShr]; exact hLeE,
                        by rw [hLo]; exact hidPos, by rw [hLo]; exact hidLt⟩

#assert_std3 wp_call_stepv_skip_parens
#assert_std3 wp_call_stepv_classify_topo
#assert_std3 wp_call_stepv_classify_geom
#assert_std3 wp_call_stepv_check_pos_reals
#assert_std3 wp_call_stepv_scan_complex
#assert_std3 wp_call_stepv_check_schema_str
#assert_std3 wp_call_stepv_check_header
#assert_std3 wp_call_stepv_skip_name_comma
#assert_std3 wp_call_stepv_parse_ref_det
#assert_std3 wp_call_stepv_parse_ref
#assert_std3 brep_stepv_skip_parens_wp
#assert_std3 brep_stepv_classify_topo_wp
#assert_std3 brep_stepv_classify_geom_wp
#assert_std3 brep_stepv_check_pos_reals_wp
#assert_std3 brep_stepv_scan_complex_wp
#assert_std3 brep_stepv_check_schema_str_wp
#assert_std3 brep_stepv_check_header_wp
#assert_std3 brep_stepv_skip_name_comma_wp
#assert_std3 brep_stepv_parse_ref_wp

end LeanQbe.T.Examples.BRep.Proofs
