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
open LeanQbe.T.Examples.BRep.Proofs.StepVerifyKit
  (bv64_add1_c bv64_maxLen_lt_c bv64_maxSlots_lt_f raw_getD_eq_of_load wp_peel_fwd1_c)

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
  · rw [byteSlice_length raw pos (pos + 1) (Nat.le_succ pos) hlt]; simp [stepAsciiOfStr]
  · intro k hk1 hk2
    have hk0 : k = 0 := Nat.lt_one_iff.mp (by simpa [stepAsciiOfStr] using hk2)
    subst hk0
    rw [byteSlice_getElem raw pos (pos + 1) 0 hk1 hlt]
    simp only [Nat.add_zero, stepAsciiOfStr, String.toList_ofList, List.map_cons,
      List.getElem_cons_zero]
    have hlt256 : c.toNat < 256 := hc.symm ▸ heq ▸ UInt8.toNat_lt (raw[pos]'hlt)
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]
      change (raw[pos]'hlt).toNat = (BitVec.ofNat 8 c.toNat).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256, heq, hc]))

private theorem bv64_packn_shr_c {s : Nat} (hs : s < 64) (x b : BitVec 64)
    (hx : x.toNat < 2 ^ (64 - s)) (hb : b.toNat < 2 ^ s) :
    ((x <<< s ||| b) >>> BitVec.ofNat 64 s).toNat = x.toNat := by
  have hMod : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hs (by decide))]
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
        (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt)))
      simp [hlt, hMask, hk0]
  rw [hEq]

private theorem bv64_pack8_lo_c (p kd : BitVec 64) (hk : kd.toNat < 256) :
    ((p <<< (8 : Nat) ||| kd) &&& 0xFF#64).toNat = kd.toNat :=
  bv64_pack_lo_c (s := 8) (by decide) p kd hk

private theorem bv64_pack32_lo_c (en idBv : BitVec 64) (hid : idBv.toNat < 2 ^ 32) :
    ((en <<< (32 : Nat) ||| idBv) &&& 0xFFFFFFFF#64).toNat = idBv.toNat :=
  bv64_pack_lo_c (s := 32) (by decide) en idBv hid

private theorem sv_lt_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Nat.lt_of_lt_of_le h1 h2

private theorem sv_lt64 {a n : Nat} (ha : a ≤ n) (hMax : n ≤ stepVMaxLen) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans ha hMax)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bv64_maxLen_lt_c)

private theorem sv_add1_lt64 {a n : Nat} (ha : a ≤ n) (hMax : n ≤ stepVMaxLen) : a + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans ha hMax) 1)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) bv64_maxLen_lt_c)

private theorem sv_ne_err {p : BitVec 64} {n : Nat}
    (hp : p.toNat ≤ n) (hMax : n ≤ stepVMaxLen) : p ≠ stepVErr := by
  intro hE; subst hE; exact absurd (Nat.le_trans hp hMax) (by decide)

private theorem sv_err_absurd {n : Nat}
    (h : stepVErr.toNat ≤ n) (hMax : n ≤ stepVMaxLen) {P : Prop} : P :=
  absurd (Nat.le_trans h hMax) (by decide)

private theorem sv_lt_of_add2_le {a b : Nat} (h : a + 2 ≤ b) : a < b :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h

private theorem sv_le_of_add2_le {a b : Nat} (h : a + 2 ≤ b) : a ≤ b :=
  Nat.le_of_lt (sv_lt_of_add2_le h)

private theorem sv_add1_le_of_add2 {a b : Nat} (h : a + 2 ≤ b) : a + 1 ≤ b :=
  Nat.le_trans (Nat.le_succ _) h

private theorem sv_meas2_step {L a b : Nat} (hLt : a < L) (hGt : a < b) :
    (L - b) * 2 + 1 < (L - a) * 2 + 1 :=
  Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt_sub_left hLt hGt) (by decide)) 1

private theorem sv_meas2_done {L a b : Nat} (hLe : a ≤ b) :
    (L - b) * 2 < (L - a) * 2 + 1 :=
  Nat.lt_succ_of_le (Nat.mul_le_mul_right 2 (Nat.sub_le_sub_left hLe L))

private theorem sv_byte_toNat_of_load {raw : List UInt8} {i j : Nat} (hi : i < raw.length)
    (hij : i = j) {v : Nat} (hv : v < 256)
    (h : BitVec.setWidth 64 (raw[i]'hi).toBitVec = BitVec.ofNat 64 v) :
    (raw[j]'(hij ▸ hi)).toNat = v := by
  subst hij
  have hn := congrArg BitVec.toNat h
  rw [bv8_zext64_toNat_sv, UInt8.toNat_toBitVec,
    bv64_ofNat_toNat_sv (Nat.lt_trans hv (by decide))] at hn
  exact hn

private theorem sv_raw_getD_of_load_eq {raw : List UInt8} {i j : Nat} (hi : i < raw.length)
    (hij : i = j) {v : Nat} (hv : v < 256)
    (h : BitVec.setWidth 64 (raw[i]'hi).toBitVec = BitVec.ofNat 64 v) :
    raw.getD j 0 = UInt8.ofNat v := by
  subst hij; exact raw_getD_eq_of_load hi hv h

private theorem sv_byteSlice_take (raw : List UInt8) {a b en : Nat} (hb : b ≤ en) :
    byteSlice (raw.take en) a b = byteSlice raw a b := by
  unfold byteSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (Nat.sub_le_sub_right hb a)]

private theorem sv_byteSlice_split0 (raw : List UInt8) (st b c : Nat) (hbc : b ≤ c) :
    byteSlice raw st (st + c) =
      byteSlice raw st (st + b) ++ byteSlice raw (st + b) (st + c) :=
  (byteSlice_append raw (Nat.le_add_right st b) (Nat.add_le_add_left hbc st)).symm

private theorem sv_add_le_of_le {st k m en : Nat} (hm : st + m ≤ en) (hk : k ≤ m) :
    st + k ≤ en := Nat.le_trans (Nat.add_le_add_left hk st) hm

private theorem sv_add_lt_of_le {st k m en L : Nat} (hm : st + m ≤ en) (hEn : en ≤ L)
    (hk : k < m) : st + k < L :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk st) (Nat.le_trans hm hEn)

private theorem sv_chunk_take {raw : List UInt8} {st a b c m en pk : Nat} (s : String)
    (hm : st + m ≤ en) (h : stepvChunkMatches (raw.take en) (st + a) pk b)
    (hl : (stepAsciiOfStr s).length = b)
    (hb : ∀ k (hk : k < b), ((stepAsciiOfStr s)[k]'(hl ▸ hk)).toNat = (pk >>> (8 * k)) % 256)
    (hc : a + b = c) (hcm : c ≤ m) :
    byteSlice raw (st + a) (st + c) = stepAsciiOfStr s := by
  have h1 := byteSlice_chunk_str s h hl hb
  rw [Nat.add_assoc, hc, sv_byteSlice_take raw (sv_add_le_of_le hm hcm)] at h1
  exact h1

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
  dsimp only [Func.wp, brep_stepv_skip_parens_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := hLen ▸ Nat.lt_of_not_le (by assumption)
      apply wp_load8_buf hBuf hPosLt
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inl rfl
        · ftactic =>
          have hp1 := bv64_add1_c (x := posBv) (sv_lt64 hPosLt hMax)
          floop_inv
            (inv := fun (p, dep, ()) ml =>
              ml = m ∧ posBv.toNat + 1 ≤ p.toNat ∧ p.toNat ≤ raw.length ∧
              (dep = 0 → posBv.toNat + 2 ≤ p.toNat))
            (μ := fun (p, _, ()) => raw.length - p.toNat)
          · fjump
            exact ⟨rfl, Nat.le_of_eq hp1.symm, hp1 ▸ hPosLt, fun h => absurd h (by decide)⟩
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
                  have hpLt : p.toNat < raw.length := hLen ▸ (by assumption)
                  have hdepNz : dep ≠ 0 := by
                    intro h0
                    have hgt : (0 : BitVec 64).toNat < dep.toNat := by assumption
                    rw [h0] at hgt; exact Nat.lt_irrefl 0 hgt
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
                        exact hM (p', d', ()) ml' (Nat.sub_lt_sub_left hpLt hGt')
                          ⟨hml', Nat.le_trans hGe (Nat.le_of_lt hGt'), hLe', hD'⟩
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
                                  exact ⟨rfl, sv_lt_of_add2_le hG, hL,
                                    fun h => absurd h hdepNz⟩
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
                                have h1 := bv64_add1_c (x := p) (sv_lt64 hpLt hMax)
                                sym =>
                                  fsteps
                                  all_goals (ftactic =>
                                    exact ⟨rfl, h1 ▸ Nat.lt_succ_self _, h1 ▸ hpLt,
                                      fun _ => h1 ▸ Nat.add_le_add_right hGe 1⟩)
                              · intro J3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have h1 := bv64_add1_c (x := p) (sv_lt64 hpLt hMax)
                                    have h1Lt : (p + 1).toNat < raw.length := by c0_grind
                                    apply wp_load8_buf hBuf h1Lt
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                        apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hLe) hm
                                        intro r hr
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact Or.inl rfl
                                          · ftactic =>
                                            rcases hr with hE | ⟨hGeW, hLeW, hStrict⟩
                                            · exact absurd hE (by assumption)
                                            · have h47 : raw.getD p.toNat 0 = 47 :=
                                                raw_getD_eq_of_load hpLt (v := 47) (by decide)
                                                  (by assumption)
                                              have hidx : (p.toNat +
                                                  (1 : BitVec 64).toNat) % 2 ^ 64 =
                                                  p.toNat + 1 := by c0_grind
                                              have h42 : raw.getD (p.toNat + 1) 0 = 42 :=
                                                sv_raw_getD_of_load_eq (by c0_grind) hidx
                                                  (v := 42) (by decide) (by assumption)
                                              have hGtW := hStrict (h1 ▸ h1Lt) h47 h42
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
  dsimp only [Func.wp, brep_stepv_check_pos_reals_body]
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (p, _cnt, ()) ml => ml = m ∧ p.toNat ≤ raw.length)
    (μ := fun (p, _, ()) => enBv.toNat - p.toNat)
  · fjump; exact ⟨rfl, Nat.le_trans hLe hEn⟩
  · rename_i hM hpLe
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hpLt : p.toNat < enBv.toNat := by assumption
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
            · have hp1Lt : p1.toNat < enBv.toNat := Nat.lt_of_not_le (by assumption)
              have hp1LtRaw : p1.toNat < raw.length := Nat.lt_of_lt_of_le hp1Lt hEn
              have h1 := bv64_add1_c (x := p1) (sv_lt64 hp1LtRaw hMax)
              have hDec1 : enBv.toNat - (p1 + 1).toNat < enBv.toNat - p.toNat :=
                h1 ▸ Nat.sub_lt_sub_left hpLt (Nat.lt_succ_of_le hGe1)
              have hInv1 : m = m ∧ (p1 + 1).toNat ≤ raw.length := ⟨rfl, h1 ▸ hp1LtRaw⟩
              apply wp_load8_buf hBuf hp1LtRaw
              sym =>
                fsteps
                · ftactic => exact hDec1
                · ftactic => exact hInv1
                · ftactic => exact hDec1
                · ftactic => exact hInv1
                · ftactic => exact hDec1
                · ftactic => exact hInv1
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
                        exact Nat.sub_lt_sub_left hpLt (Nat.lt_of_le_of_lt hGe1 hGtR)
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

private theorem scanCx_push_inv {raw : List UInt8}
    {posBv p pst pkl nc dn p1 kwe ap ape kd' : BitVec 64}
    (hMax : raw.length ≤ stepVMaxLen)
    (hGtP : posBv.toNat < p.toNat) (hLeP : p.toNat ≤ raw.length) (hNcLe : nc.toNat ≤ p.toNat)
    (hDn : dn = 0 ∨ dn = 1) (hdn0 : dn = 0)
    {kws : List (Nat × Nat)} (hKLen : kws.length = nc.toNat)
    (hKMem : ∀ x ∈ kws, posBv.toNat ≤ x.1 ∧ x.2 ≥ 1 ∧ x.1 + x.2 ≤ p.toNat)
    (hKOrd : ∀ i (hi : i + 1 < kws.length),
      let a := kws[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)
      let b := kws[i + 1]'hi
      stepAsciiBytesLt (byteSlice raw a.1 (a.1 + a.2)) (byteSlice raw b.1 (b.1 + b.2)) = true)
    (hKLast : ∀ (_hnc : nc.toNat > 0) (hlt : nc.toNat - 1 < kws.length),
      kws[nc.toNat - 1]'hlt = (pst.toNat, pkl.toNat))
    (hGe1 : p.toNat ≤ p1.toNat) (hGtK : p1.toNat < kwe.toNat)
    (hKl : (kwe - p1).toNat = kwe.toNat - p1.toNat)
    (hGeA : kwe.toNat ≤ ap.toNat) (hGtAp : ap.toNat + 2 ≤ ape.toNat)
    (hLeAp : ape.toNat ≤ raw.length)
    (hCmpOk : nc.toNat > 0 →
      stepAsciiBytesLt (byteSlice raw pst.toNat (pst.toNat + pkl.toNat))
        (byteSlice raw p1.toNat (p1.toNat + (kwe - p1).toNat)) = true)
    (hKd' : kd'.toNat = stepKOther ∨ kd'.toNat = stepKSurfOther ∨
      kd'.toNat = stepKCrvOther ∨ kd'.toNat = stepKCtx3d) :
    (raw.length - ape.toNat) * 2 + (if dn = 0 then 1 else 0) <
      (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0) ∧
    ScanCxInv raw posBv ape p1 (kwe - p1) (nc + 1) kd' dn := by
  have hPLtApe : p.toNat < ape.toNat :=
    Nat.lt_of_le_of_lt hGe1 (Nat.lt_of_lt_of_le hGtK (Nat.le_trans hGeA (sv_le_of_add2_le hGtAp)))
  have hPLt : p.toNat < raw.length := Nat.lt_of_lt_of_le hPLtApe hLeAp
  have hDec : (raw.length - ape.toNat) * 2 + (if dn = 0 then 1 else 0) <
      (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0) := by
    rw [hdn0]; simp only [↓reduceIte]; exact sv_meas2_step hPLt hPLtApe
  have hnc1 : (nc + 1).toNat = nc.toNat + 1 :=
    bv64_add1_c (x := nc) (sv_add1_lt64 (Nat.le_trans hNcLe hLeP) hMax)
  refine ⟨hDec, Nat.lt_trans hGtP hPLtApe, hLeAp,
    hnc1 ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hNcLe hPLtApe), hKd', hDn,
    ⟨kws ++ [(p1.toNat, (kwe - p1).toNat)],
      by rw [List.length_append, List.length_singleton, hKLen, hnc1], ?_, ?_, ?_⟩⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hm1 | rfl
    · let h := hKMem x hm1; exact ⟨h.1, h.2.1, Nat.le_trans h.2.2 (Nat.le_of_lt hPLtApe)⟩
    · refine ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hGtP hGe1), hKl ▸ Nat.sub_pos_of_lt hGtK, ?_⟩
      rw [hKl, Nat.add_sub_of_le (Nat.le_of_lt hGtK)]
      exact Nat.le_trans hGeA (sv_le_of_add2_le hGtAp)
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < kws.length
    · simp only [List.getElem_append_left (Nat.lt_trans (Nat.lt_succ_self i) hlt),
        List.getElem_append_left hlt]
      exact hKOrd i hlt
    · have hiSucc : i + 1 = kws.length :=
        Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hlt)
      have hiEq : i = kws.length - 1 := by rw [← hiSucc]; exact (Nat.add_sub_cancel i 1).symm
      have hPosNc : nc.toNat > 0 := hKLen ▸ hiSucc ▸ Nat.succ_pos i
      have hGt0 : i < kws.length := hiSucc ▸ Nat.lt_succ_self i
      have hLast := hKLast hPosNc (by rw [← hKLen, ← hiEq]; exact hGt0)
      simp only [List.getElem_append_left hGt0,
        List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hIdx0 : i + 1 - kws.length = 0 := by rw [hiSucc, Nat.sub_self]
      simp only [hIdx0, List.getElem_cons_zero]
      have hPrevEq : kws[i]'hGt0 = (pst.toNat, pkl.toNat) := by simpa [hiEq, hKLen] using hLast
      rw [hPrevEq]; exact hCmpOk hPosNc
  · intro _ _
    have hSubEq : (nc + 1).toNat - 1 = kws.length := by rw [hnc1, Nat.add_sub_cancel, hKLen]
    rw [List.getElem_append_right (Nat.le_of_eq hSubEq.symm)]
    simp only [hSubEq, Nat.sub_self, List.getElem_cons_zero]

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
  dsimp only [Func.wp, brep_stepv_scan_complex_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := hLen ▸ Nat.lt_of_not_le (by assumption)
      apply wp_load8_buf hBuf hPosLt
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inl rfl
        · ftactic =>
          have hp1 := bv64_add1_c (x := posBv) (sv_lt64 hPosLt hMax)
          floop_inv
            (inv := fun (p, pst, pkl, nc, kd, dn, ()) ml =>
              ml = m ∧ ScanCxInv raw posBv p pst pkl nc kd dn)
            (μ := fun (p, _, _, _, _, dn, ()) =>
              (raw.length - p.toNat) * 2 + (if dn = 0 then 1 else 0))
          · fjump
            exact ⟨rfl, hp1 ▸ Nat.lt_succ_self _, hp1 ▸ hPosLt, Nat.zero_le _,
              Or.inl rfl, Or.inl rfl,
              ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun _ hi => by simp at hi,
                fun h _ => absurd h (Nat.lt_irrefl 0)⟩⟩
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
                    · have hp1Lt : p1.toNat < raw.length := hLen ▸ Nat.lt_of_not_le (by assumption)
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
                            have h1 := bv64_add1_c (x := p1) (sv_lt64 hp1Lt hMax)
                            have hPLe1 : p.toNat ≤ (p1 + 1).toNat :=
                              h1 ▸ Nat.le_succ_of_le hGe1
                            refine ⟨by
                                rw [h1, hdn0]
                                simp only [↓reduceIte, show (1 : BitVec 64) ≠ 0 by decide,
                                  Nat.add_zero]
                                exact sv_meas2_done (Nat.le_succ_of_le hGe1),
                              rfl, Nat.lt_of_lt_of_le hGtP hPLe1, h1 ▸ hp1Lt,
                              Nat.le_trans hNcLe hPLe1, hKd, Or.inr rfl,
                              ⟨kws, hKLen,
                                fun x hx => let h := hKMem x hx;
                                  ⟨h.1, h.2.1, Nat.le_trans h.2.2 hPLe1⟩,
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
                                        · have hApLt : ap.toNat < raw.length :=
                                            hLen ▸ Nat.lt_of_not_le (by assumption)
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
                                                        raw.length := by
                                                      rw [hKl, Nat.add_sub_of_le
                                                        (Nat.le_of_lt hGtK)]
                                                      exact hLeK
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
                                                      have ⟨hDec, hInv'⟩ := scanCx_push_inv hMax
                                                        hGtP hLeP hNcLe hDn hdn0 hKLen hKMem hKOrd
                                                        hKLast hGe1 hGtK hKl hGeA hGtAp hLeAp
                                                        hCmpOk hKd'
                                                      exact hJback (ape, p1, kwe - p1, nc + 1,
                                                        kd', dn, ()) m ⟨hDec, rfl, hInv'⟩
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
                                                                          (sv_lt64 hApLt hMax)
                                                                      let wsC :=
                                                                        @wp_call_stepv_skip_ws
                                                                      apply wp_hdr_add1
                                                                      apply wp_call_stepv_skip_ws
                                                                        (posBv := ap + 1#64)
                                                                        hSkipWs hLen
                                                                        (Or.inr (hAp1 ▸ hApLt)) hm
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
                                                                              raw.length :=
                                                                            Nat.lt_of_lt_of_le
                                                                              (by assumption) hLeAp
                                                                          apply wp_load8_buf hBuf
                                                                            hGpLt
                                                                          sym =>
                                                                            fsteps_nogrp
                                                                            · ftactic =>
                                                                              have hGp1 :=
                                                                                bv64_add1_c
                                                                                  (x := gp)
                                                                                  (sv_lt64 hGpLt
                                                                                    hMax)
                                                                              apply wsC
                                                                                (posBv := gp + 1)
                                                                                hSkipWs hLen
                                                                                (Or.inr
                                                                                  (hGp1 ▸ hGpLt))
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
                                                                                    sv_lt_le
                                                                                      (by
                                                                                        assumption)
                                                                                      hLeAp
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
                                                                  hPosR hLen
                                                                  (sv_le_of_add2_le hGtAp) hLeAp hm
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
                                                              hPosR hLen
                                                              (sv_le_of_add2_le hGtAp) hLeAp hm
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
                                        have hM1Lt : nc.toNat - 1 < kws.length :=
                                          hKLen.symm ▸ Nat.sub_lt hPosNc (by decide)
                                        have hPrevMem :=
                                          hKMem _ (hKLast hPosNc hM1Lt ▸ List.getElem_mem hM1Lt)
                                        have hBnd2 : p1.toNat + (kwe - p1).toNat ≤ raw.length := by
                                          rw [hKl, Nat.add_sub_of_le (Nat.le_of_lt hGtK)]
                                          exact hLeK
                                        apply wp_call_stepv_cmp_lex (s1Bv := pst) (l1Bv := pkl)
                                          (s2Bv := p1) (l2Bv := kwe - p1) hCmpLex
                                          (Nat.le_trans hPrevMem.2.2 hLeP) hBnd2 hm
                                        intro rcmp _ hIff
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => exact Or.inl rfl
                                          · ftactic => exact ⟨rfl, fun _ => hIff.mp (by assumption)⟩
                                      · ftactic =>
                                        exact ⟨rfl, fun h => absurd h (by assumption)⟩
              · ftactic => exact Or.inl rfl
              · ftactic =>
                have hNc2 : 2 ≤ nc.toNat := by c0_grind
                have hPLt56 : p.toNat < 2 ^ 56 :=
                  Nat.lt_of_le_of_lt (Nat.le_trans hLeP hMax) (by decide)
                have hKLt8 : kd.toNat < 2 ^ 8 := by
                  rcases hKd with h | h | h | h <;> (rw [h]; decide)
                have hShr := bv64_packn_shr_c (s := 8) (by decide) p kd hPLt56 hKLt8
                have hLo := bv64_pack8_lo_c p kd hKLt8
                refine Or.inr ⟨by rw [hShr]; exact hGtP, by rw [hShr]; exact hLeP,
                  by rw [hLo]; exact hKd, ?_⟩
                rw [hShr]
                exact ⟨hGtP, hLeP, kws, hKLen.symm ▸ hNc2, hKMem, hKOrd⟩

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
  have s0 := byteSlice_chunk_str "AP242_MA" hM0 rfl (by decide)
  rw [sv_byteSlice_take raw (sv_add_le_of_le h47 (by decide))] at s0
  have s1 := sv_chunk_take (c := 16) "NAGED_MO" h47 hM1 rfl (by decide) rfl (by decide)
  have s2 := sv_chunk_take (c := 24) "DEL_BASE" h47 hM2 rfl (by decide) rfl (by decide)
  have s3 := sv_chunk_take (c := 32) "D_3D_ENG" h47 hM3 rfl (by decide) rfl (by decide)
  have s4 := sv_chunk_take (c := 40) "INEERING" h47 hM4 rfl (by decide) rfl (by decide)
  have s5 := sv_chunk_take (c := 47) "_MIM_LF" h47 hM5 rfl (by decide) rfl (by decide)
  rw [sv_byteSlice_split0 raw st 40 47 (by decide), sv_byteSlice_split0 raw st 32 40 (by decide),
    sv_byteSlice_split0 raw st 24 32 (by decide), sv_byteSlice_split0 raw st 16 24 (by decide),
    sv_byteSlice_split0 raw st 8 16 (by decide), s0, s1, s2, s3, s4, s5]
  decide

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
  have s6 := sv_chunk_take (c := 55) " { 1 0 1" h71 hM6 rfl (by decide) rfl (by decide)
  have s7 := sv_chunk_take (c := 63) "0303 442" h71 hM7 rfl (by decide) rfl (by decide)
  have hJoin : byteSlice raw st (st + 71) =
      byteSlice raw st (st + 47) ++ byteSlice raw (st + 47) (st + 55) ++
      byteSlice raw (st + 55) (st + 63) ++ byteSlice raw (st + 63) (st + 71) := by
    rw [sv_byteSlice_split0 raw st 63 71 (by decide), sv_byteSlice_split0 raw st 55 63 (by decide),
      sv_byteSlice_split0 raw st 47 55 (by decide)]
  rcases hM8 with hE1 | hE3
  · left
    have s8 := sv_chunk_take (c := 71) " 1 1 4 }" h71 hE1 rfl (by decide) rfl (by decide)
    rw [hJoin, h47, s6, s7, s8]; decide
  · right
    have s8 := sv_chunk_take (c := 71) " 3 1 4 }" h71 hE3 rfl (by decide) rfl (by decide)
    rw [hJoin, h47, s6, s7, s8]; decide

private theorem schema_ap214_prefix_eq {raw : List UInt8} {st en : Nat}
    (h17 : st + 17 ≤ en) (hEn : en ≤ raw.length)
    (hMa : stepvChunkMatches (raw.take en) st 0x49544F4D4F545541 8)
    (hMb : stepvChunkMatches (raw.take en) (st + 8) 0x47495345445F4556 8)
    (hB16 : (raw[st + 16]'(sv_add_lt_of_le h17 hEn (by decide))).toNat = 78) :
    byteSlice raw st (st + 17) = stepAsciiOfStr "AUTOMOTIVE_DESIGN" := by
  have sa := byteSlice_chunk_str "AUTOMOTI" hMa rfl (by decide)
  rw [sv_byteSlice_take raw (sv_add_le_of_le h17 (by decide))] at sa
  have sb := sv_chunk_take (c := 16) "VE_DESIG" h17 hMb rfl (by decide) rfl (by decide)
  have sc := byteSlice_single_byte (pos := st + 16) (sv_add_lt_of_le h17 hEn (by decide))
    hB16 'N' (by decide)
  rw [sv_byteSlice_split0 raw st 16 17 (by decide), sv_byteSlice_split0 raw st 8 16 (by decide),
    sa, sb, sc]
  decide

private theorem schema_ap214_oid_eq {raw : List UInt8} {st en : Nat}
    (h41 : st + 41 ≤ en) (hEn : en ≤ raw.length)
    (h17Str : byteSlice raw st (st + 17) = stepAsciiOfStr "AUTOMOTIVE_DESIGN")
    (hB17 : (raw[st + 17]'(sv_add_lt_of_le h41 hEn (by decide))).toNat = 32)
    (hMc : stepvChunkMatches (raw.take en) (st + 18) 0x303120302031207B 8)
    (hMd : stepvChunkMatches (raw.take en) (st + 26) 0x2034313220333033 8)
    (hMe : stepvChunkMatches (raw.take en) (st + 34) 0x007D203120312033 7) :
    byteSlice raw st (st + 41) =
      stepAsciiOfStr "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }" := by
  have sSp := byteSlice_single_byte (pos := st + 17) (sv_add_lt_of_le h41 hEn (by decide))
    hB17 ' ' (by decide)
  have sc := sv_chunk_take (c := 26) "{ 1 0 10" h41 hMc rfl (by decide) rfl (by decide)
  have sd := sv_chunk_take (c := 34) "303 214 " h41 hMd rfl (by decide) rfl (by decide)
  have se := sv_chunk_take (c := 41) "3 1 1 }" h41 hMe rfl (by decide) rfl (by decide)
  rw [sv_byteSlice_split0 raw st 34 41 (by decide), sv_byteSlice_split0 raw st 26 34 (by decide),
    sv_byteSlice_split0 raw st 18 26 (by decide), sv_byteSlice_split0 raw st 17 18 (by decide),
    h17Str, sSp, sc, sd, se]
  decide

/-- 16. `brep_stepv_check_schema_str_wp`: proves `StepVSchemaStrOk`. -/
public theorem brep_stepv_check_schema_str_wp (Γ : Env)
    (hChunk : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec) :
    ∀ xs m Q X, brepStepvCheckSchemaStrSpec xs m Q X →
      Func.wp Γ brep_stepv_check_schema_str.body xs m Q X := by
  dsimp [brep_stepv_check_schema_str]
  rintro ⟨bufPtr, stBv, enBv, flBv, ⟨⟩⟩ m Q X ⟨raw, R, hLe, hEn, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hBufEn : (StepVBufAt bufPtr (raw.take enBv.toNat) ⋆ R) m := by
    refine sep_mono (fun _ ⟨_, hAt⟩ =>
      ⟨by rw [List.length_take, Nat.min_eq_left hEn]; exact Nat.le_trans hEn hMax,
        fun i hi => ?_⟩) hm
    have hi' : i < raw.length :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi (List.length_take_le _ _)) hEn
    simpa [List.getElem_take] using hAt i hi'
  have hLenTake : enBv.toNat = (raw.take enBv.toNat).length := by simp [hEn]
  dsimp only [Func.wp, brep_stepv_check_schema_str_body]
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
                      have h16Lt : (stBv + (16 : BitVec 64)).toNat < raw.length :=
                        hAdd16 ▸ sv_add_lt_of_le h17 hEn (by decide)
                      apply wp_load8_buf hBuf h16Lt
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                          intro _
                          dsimp only [Arg.val] at hMa hMb
                          have hEq8 : (stBv + (8 : BitVec 64)).toNat = stBv.toNat + 8 := by
                            c0_grind
                          have hN8 : (8 : BitVec 64).toNat = 8 := rfl
                          rw [hN8] at hMa hMb; rw [hEq8] at hMb
                          have hB16 : (raw[stBv.toNat + 16]'(
                              sv_add_lt_of_le h17 hEn (by decide))).toNat = 78 :=
                            sv_byte_toNat_of_load h16Lt hAdd16 (v := 78) (by decide) (by assumption)
                          have h17Str := schema_ap214_prefix_eq h17 hEn hMa hMb hB16
                          have hEv : flBv.toNat % 2 = 0 := by
                            have hAnd : (flBv &&& (1 : BitVec 64)) = 0 := by assumption
                            c0_grind
                          exact ⟨hLe, hEn, Or.inr ⟨h17Str, h17, Or.inl hEv⟩⟩
                        · ftactic =>
                          have h41 : enBv.toNat = stBv.toNat + 41 := by c0_grind
                          have h41Le : stBv.toNat + 41 ≤ enBv.toNat := Nat.le_of_eq h41.symm
                          have hAdd17 : (stBv + (17 : BitVec 64)).toNat = stBv.toNat + 17 := by
                            c0_grind
                          have h17Lt : (stBv + (17 : BitVec 64)).toNat < raw.length :=
                            hAdd17 ▸ sv_add_lt_of_le h41Le hEn (by decide)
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
                                                have hEq8 : (stBv + (8 : BitVec 64)).toNat =
                                                  stBv.toNat + 8 := by c0_grind
                                                have hN8 : (8 : BitVec 64).toNat = 8 := rfl
                                                have hN7 : (7 : BitVec 64).toNat = 7 := rfl
                                                rw [hN8] at hMa hMb hMc hMd
                                                rw [hN7] at hMe
                                                rw [hEq8] at hMb
                                                rw [show (stBv + (18 : BitVec 64)).toNat =
                                                  stBv.toNat + 18 by c0_grind] at hMc
                                                rw [show (stBv + (26 : BitVec 64)).toNat =
                                                  stBv.toNat + 26 by c0_grind] at hMd
                                                rw [show (stBv + (34 : BitVec 64)).toNat =
                                                  stBv.toNat + 34 by c0_grind] at hMe
                                                have hB16 : (raw[stBv.toNat + 16]'(
                                                    sv_add_lt_of_le h17 hEn (by decide))).toNat =
                                                    78 :=
                                                  sv_byte_toNat_of_load h16Lt hAdd16 (v := 78)
                                                    (by decide) (by assumption)
                                                have h17Str :=
                                                  schema_ap214_prefix_eq h17 hEn hMa hMb hB16
                                                have hB17 : (raw[stBv.toNat + 17]'(
                                                    sv_add_lt_of_le h41Le hEn (by decide))).toNat =
                                                    32 :=
                                                  sv_byte_toNat_of_load h17Lt hAdd17 (v := 32)
                                                    (by decide) (by assumption)
                                                exact ⟨hLe, hEn, Or.inr ⟨h17Str, h17,
                                                  Or.inr ⟨h41, schema_ap214_oid_eq h41Le hEn h17Str
                                                    hB17 hMc hMd hMe⟩⟩⟩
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
                                                                schema_ap242_oid_eq
                                                                  (Nat.le_of_eq hEq71.symm) hEn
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
                                                                    schema_ap242_oid_eq
                                                                      (Nat.le_of_eq hEq71.symm)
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
    rw [bv64_ofNat_toNat_sv (sv_lt64 hm.2.1 hMax)]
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
  · exact ⟨sv_ne_err (Nat.le_trans hGe hLe) hMax, hGe, hLe⟩

private theorem stepv_ne_err_of_chunk {raw : List UInt8} {p n r : BitVec 64} {pk : Nat}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p ≠ stepVErr ∧ r = BitVec.ofNat 64 (p.toNat + n.toNat) ∧
      stepvChunkMatches raw p.toNat pk n.toNat))
    (hne : r ≠ stepVErr) :
    p ≠ stepVErr ∧ r.toNat = p.toNat + n.toNat ∧ stepvChunkMatches raw p.toNat pk n.toNat := by
  rcases h with rfl | ⟨hp, rfl, hm⟩
  · exact absurd rfl hne
  · exact ⟨hp, bv64_ofNat_toNat_sv (sv_lt64 hm.2.1 hMax), hm⟩

private theorem stepv_ne_err_of_parens {raw : List UInt8} {p r : BitVec 64}
    (hMax : raw.length ≤ stepVMaxLen)
    (h : r = stepVErr ∨ (p.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length))
    (hne : r ≠ stepVErr) :
    p ≠ stepVErr ∧ p.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length := by
  rcases h with rfl | ⟨hGe, hLe⟩
  · exact absurd rfl hne
  · exact ⟨sv_ne_err (Nat.le_trans (sv_le_of_add2_le hGe) hLe) hMax, hGe, hLe⟩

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
  rcases hk4 with rfl | ⟨hk3Ne, rfl, hMk4⟩
  · exact Or.inl rfl
  · right
    have ⟨hk2Ne, hk3Ge, _⟩ := stepv_ne_err_of_ws hMax hk3 hk3Ne
    have ⟨hk1Ne, hk2Ge, _⟩ := stepv_ne_err_of_parens hMax hk2 hk2Ne
    have ⟨hk0Ne, hk1Ge, _⟩ := stepv_ne_err_of_ws hMax hk1 hk1Ne
    rcases hk0 with hE0 | ⟨hk0Gt, hk0Le⟩
    · exact absurd hE0 hk0Ne
    · rcases hw0 with hEw | ⟨hw0Ge, _, _⟩
      · exact sv_err_absurd (hEw ▸ Nat.le_trans (Nat.le_of_lt hk0Gt) hk0Le) hMax
      · rw [bv64_ofNat_toNat_sv (sv_lt64 hMk4.2.1 hMax)]
        have hLt3 : p.toNat < k3.toNat :=
          Nat.lt_of_le_of_lt hw0Ge (Nat.lt_of_lt_of_le hk0Gt
            (Nat.le_trans hk1Ge (Nat.le_trans (sv_le_of_add2_le hk2Ge) hk3Ge)))
        exact ⟨Nat.lt_succ_of_lt hLt3, hMk4.2.1⟩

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
    exact Nat.lt_of_not_le hNl)⟩

private theorem stepv_hdr_data_ok {raw : List UInt8} {fl : Nat}
    {p0 p3 p5 p12 p19 fsOpen fsEnd sp strEnd p d0 d1 d2 d3 d4 : BitVec 64} {pEs : Nat}
    (hMax : raw.length ≤ stepVMaxLen)
    (hPOrd : p0.toNat + 13 ≤ p3.toNat ∧ p3.toNat + 7 ≤ p5.toNat ∧
      p5.toNat + 16 ≤ p12.toNat ∧ p12.toNat + 9 ≤ p19.toNat ∧
      p19.toNat + 11 ≤ fsOpen.toNat ∧ fsOpen.toNat + 2 ≤ fsEnd.toNat)
    (hFsLeSp : fsOpen.toNat ≤ sp.toNat) (hStrGe : sp.toNat + 2 ≤ strEnd.toNat)
    (hStrLeFs : strEnd.toNat ≤ fsEnd.toNat)
    (hpEsGt : fsEnd.toNat < pEs) (hpEsEq : pEs + 7 = p.toNat)
    (hIsoStr : byteSlice raw p0.toNat (p0.toNat + 13) = stepAsciiOfStr "ISO-10303-21;")
    (hHdrStr : byteSlice raw p3.toNat (p3.toNat + 7) = stepAsciiOfStr "HEADER;")
    (hFdStr : byteSlice raw p5.toNat (p5.toNat + 16) = stepAsciiOfStr "FILE_DESCRIPTION")
    (hFnStr : byteSlice raw p12.toNat (p12.toNat + 9) = stepAsciiOfStr "FILE_NAME")
    (hFsStr : byteSlice raw p19.toNat (p19.toNat + 11) = stepAsciiOfStr "FILE_SCHEMA")
    (hSch : StepVSchemaStrOk raw (sp.toNat + 1) (strEnd.toNat - 1) fl)
    (hEsStr : byteSlice raw pEs (pEs + 7) = stepAsciiOfStr "ENDSEC;")
    (hd0 : d0 = stepVErr ∨ (p.toNat ≤ d0.toNat ∧ d0.toNat ≤ raw.length ∧
      (p.toNat + 1 < raw.length → raw.getD p.toNat 0 = 47 →
        raw.getD (p.toNat + 1) 0 = 42 → p.toNat < d0.toNat)))
    (hd1 : d1 = stepVErr ∨ (d0 ≠ stepVErr ∧
      d1 = BitVec.ofNat 64 (d0.toNat + (4 : BitVec 64).toNat) ∧
      stepvChunkMatches raw d0.toNat 1096040772 (4 : BitVec 64).toNat))
    (hd2 : d2 = stepVErr ∨ (d1.toNat ≤ d2.toNat ∧ d2.toNat ≤ raw.length ∧
      (d1.toNat + 1 < raw.length → raw.getD d1.toNat 0 = 47 →
        raw.getD (d1.toNat + 1) 0 = 42 → d1.toNat < d2.toNat)))
    (hd3 : d3 = stepVErr ∨ (d2 ≠ stepVErr ∧ d2.toNat ≤ d3.toNat ∧ d3.toNat ≤ raw.length))
    (hd4 : d4 = stepVErr ∨ (d3 ≠ stepVErr ∧
      d4 = BitVec.ofNat 64 (d3.toNat + (1 : BitVec 64).toNat) ∧
      stepvChunkMatches raw d3.toNat 59 (1 : BitVec 64).toNat)) :
    d4 = stepVErr ∨ StepVHeaderOk raw fl d4.toNat := by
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
      have hD4ToN : (BitVec.ofNat 64 (d3.toNat + (1 : BitVec 64).toNat)).toNat = d3.toNat + 1 := by
        rw [bv64_ofNat_toNat_sv (sv_lt64 hMd4.2.1 hMax), h1]
      have hDataStr : byteSlice raw d0.toNat (d0.toNat + 4) = stepAsciiOfStr "DATA" := by
        have s := byteSlice_chunk_str "DATA" hMd1 rfl (by decide); rwa [h4] at s
      refine ⟨by rw [hD4ToN]; exact hMd4.2.1,
        p0.toNat, p3.toNat, p5.toNat, p12.toNat, p19.toNat,
        sp.toNat + 1, strEnd.toNat - 1, pEs, d0.toNat,
        hPOrd.1, hPOrd.2.1, hPOrd.2.2.1, hPOrd.2.2.2.1,
        Nat.le_trans hPOrd.2.2.2.2.1 (Nat.le_succ_of_le hFsLeSp),
        Nat.le_sub_of_add_le hStrGe,
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hStrLeFs) hpEsGt,
        hpEsEq.symm ▸ hd0Ge,
        by rw [hD4ToN]; exact Nat.lt_succ_of_le (Nat.le_trans ((h4 ▸ hd1Eq) ▸ hd2Ge) hd3Ge),
        hIsoStr, hHdrStr, hFdStr, hFnStr, hFsStr, hSch, hEsStr, hDataStr⟩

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
  have hErrQ : Q (stepVErr, PUnit.unit) m := hQ stepVErr (Or.inl rfl)
  dsimp only [Func.wp, brep_stepv_check_header_body]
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
    rw [sv_byteSlice_split0 raw p0.toNat 8 13 (by decide), s1, s2]; decide
  have hHdrStr : byteSlice raw p3.toNat (p3.toNat + 7) = stepAsciiOfStr "HEADER;" := by
    have s := byteSlice_chunk_str "HEADER;" hM4 rfl (by decide); rwa [hN7] at s
  have hFdStr : byteSlice raw p5.toNat (p5.toNat + 16) = stepAsciiOfStr "FILE_DESCRIPTION" := by
    have s1 := byteSlice_chunk_str "FILE_DES" hM6 rfl (by decide)
    have s2 := byteSlice_chunk_str "CRIPTION" hM7 rfl (by decide)
    rw [hN8] at s1; rw [h6Eq, hN8] at s2
    rw [sv_byteSlice_split0 raw p5.toNat 8 16 (by decide), s1, s2]; decide
  rw [h1Eq, hN8, hN5] at h2Eq; rw [hN7] at h4Eq; rw [h6Eq, hN8] at h7Eq
  have hOrd1 : p0.toNat + 13 ≤ p3.toNat ∧ p3.toNat + 7 ≤ p5.toNat ∧
      p5.toNat + 16 ≤ p9.toNat :=
    ⟨h2Eq ▸ h2Le, h4Eq ▸ h4Le, Nat.le_trans (h7Eq ▸ h7Le) (sv_le_of_add2_le h8Le)⟩
  clear h9Ne h8Ne h7Ne h7Le h6Ne h7Eq hM7 h5Ne h6Eq hM6 h4Ne h4Le h3Ne h4Eq hM4
    h2Ne h2Le h1Ne h2Eq hM2 h1Eq hM1 hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9
  have h81Le : p8.toNat + 1 ≤ raw.length := Nat.le_trans (sv_add1_le_of_add2 h8Le) h9Le
  have h8Add1 : (p8 + 1#64).toNat = p8.toNat + 1 := bv64_add1_c (x := p8) (sv_lt64 h81Le hMax)
  apply wp_hdr_add1
  apply wp_call_stepv_skip_ws (posBv := p8 + 1#64) hSkipWs hLen (Or.inr (h8Add1 ▸ h81Le)) hm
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
    fdp7 h8Add1 h81Le h8Le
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
    rw [sv_byteSlice_split0 raw p12.toNat 8 9 (by decide), s1, s2]; decide
  rw [h13Eq, hN8, hN1] at h14Eq
  have hOrd2 : p5.toNat + 16 ≤ p12.toNat ∧ p12.toNat + 9 ≤ p16.toNat :=
    ⟨Nat.le_trans hOrd1.2.2
      (Nat.le_trans h9LeW (Nat.le_trans (Nat.le_add_right _ _) (h11Eq ▸ h11Le))),
     Nat.le_trans (h14Eq ▸ h14Le) (sv_le_of_add2_le h15Le)⟩
  clear h16Ne h15Ne h14Ne h14Le h13Ne h14Eq hM14 h12Ne h13Eq hM13 h11Ne h11Le
    h10Ne h11Eq h9LeW hp10 hp11 hp12 hp13 hp14 hp15 hp16 h9Le
  have h151Le : p15.toNat + 1 ≤ raw.length := Nat.le_trans (sv_add1_le_of_add2 h15Le) h16Le
  have h15Add1 : (p15 + 1#64).toNat = p15.toNat + 1 := bv64_add1_c (x := p15) (sv_lt64 h151Le hMax)
  apply wp_hdr_add1
  apply wp_call_stepv_skip_ws (posBv := p15 + 1#64) hSkipWs hLen (Or.inr (h15Add1 ▸ h151Le)) hm
  intro fnp0 hfnp0
  apply wp_call_stepv_skip_str hSkipStr hLen hm; intro fnp1 hfnp1
  apply wp_call_stepv_skip_ws hSkipWs hLen (hfnp1.elim Or.inl fun h => Or.inr h.2) hm
  intro fnp2 hfnp2
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro fnp3 hfnp3
  apply wp_hdr_if_eq_err hErrQ; intro hFnp1
  apply wp_hdr_if_uge_err hErrQ; intro hFnp2
  clear hFnp1 hFnp2 hfnp0 hfnp1 hfnp2 hfnp3 fnp0 fnp1 fnp2 fnp3 h15Add1 h151Le h15Le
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
    rw [sv_byteSlice_split0 raw p19.toNat 8 11 (by decide), s1, s2]; decide
  rw [h20Eq, hN8, hN3] at h21Eq
  have hPOrd : p0.toNat + 13 ≤ p3.toNat ∧ p3.toNat + 7 ≤ p5.toNat ∧
      p5.toNat + 16 ≤ p12.toNat ∧ p12.toNat + 9 ≤ p19.toNat ∧
      p19.toNat + 11 ≤ fsOpen.toNat ∧ fsOpen.toNat + 2 ≤ fsEnd.toNat :=
    ⟨hOrd1.1, hOrd1.2.1, hOrd2.1,
     Nat.le_trans hOrd2.2
       (Nat.le_trans h16LeW (Nat.le_trans (Nat.le_add_right _ _) (h18Eq ▸ h18Le))),
     h21Eq ▸ h21Le, hFsOpenLe⟩
  clear hFsEndNe hFsOpenNe h21Ne h21Le h20Ne h21Eq hM21 h19Ne h20Eq hM20 h18Ne h18Le
    h17Ne h18Eq h16LeW hOrd1 hOrd2 h16Le hp17 hp18 hp19 hp20 hp21 hfsOpen hfsEnd
  have hFsO1Le : fsOpen.toNat + 1 ≤ raw.length :=
    Nat.le_trans (sv_add1_le_of_add2 hFsOpenLe) hFsEndLe
  have hFsO1 : (fsOpen + 1#64).toNat = fsOpen.toNat + 1 :=
    bv64_add1_c (x := fsOpen) (sv_lt64 hFsO1Le hMax)
  apply wp_hdr_add1
  apply wp_call_stepv_skip_ws (posBv := fsOpen + 1#64) hSkipWs hLen (Or.inr (hFsO1 ▸ hFsO1Le)) hm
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
  have hFsLeSp : fsOpen.toNat ≤ sp.toNat :=
    Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans hSp0Ge (Nat.le_trans (Nat.le_add_right _ _) (hSp1Eq ▸ hSpGe1)))
  have hSpLt : sp.toNat < raw.length := Nat.lt_of_lt_of_le hSpLtFs hFsEndLe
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
          · have hStrLeFs : strEnd.toNat ≤ fsEnd.toNat := Nat.le_of_not_lt (by assumption)
            have hSp1 : (sp + (1 : BitVec 64)).toNat = sp.toNat + 1 :=
              bv64_add1_c (x := sp) (sv_lt64 hSpLt hMax)
            have hSe1 : (strEnd - (1 : BitVec 64)).toNat = strEnd.toNat - 1 := by c0_grind
            dsimp only [Arg.val] at hStrGe ⊢
            apply wp_call_stepv_check_schema_str (stBv := sp + 1) (enBv := strEnd - 1) hSchema
              (by rw [hSp1, hSe1]; exact Nat.le_sub_of_add_le hStrGe)
              (by rw [hSe1]; exact Nat.le_trans (Nat.sub_le _ _) hStrLe) hm
            intro schRes _ hSchOk
            apply wp_hdr_if_eq_err hErrQ; intro hSchNe
            have hSch : StepVSchemaStrOk raw (sp.toNat + 1) (strEnd.toNat - 1) flBv.toNat := by
              rw [← hSp1, ← hSe1]
              exact hSchOk (by
                rcases (by assumption : schRes = 0 ∨ schRes = 1) with h0 | h1
                · exact absurd h0 hSchNe
                · exact h1)
            clear hsp0 hsp1 hsp hSp1Ne hSp0Ne hSpNe hSchNe hSchOk hSp1 hSe1 hFsO1 hFsO1Le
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
                        right
                        rw [bv64_ofNat_toNat_sv (sv_lt64 hMq1.2.1 hMax)]
                        exact ⟨Nat.lt_succ_of_le hq0Ge, hMq1.2.1⟩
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
                              exact stepv_hdr_data_ok hMax hPOrd hFsLeSp hStrGe hStrLeFs hpEsGt
                                hpEsEq hIsoStr hHdrStr hFdStr hFnStr hFsStr hSch hEsStr hd0 hd1
                                hd2 hd3 hd4
                            · intro Jd hJd
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hd2Ne : d2 ≠ stepVErr := by assumption
                                  have hd2Lt : d2.toNat < raw.length := hLen ▸ (by assumption)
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
                                        · exact sv_err_absurd (Nat.le_trans hGeW hLeW) hMax
                                        · exact Or.inr ⟨hd2Ne,
                                            Nat.le_trans (sv_le_of_add2_le hGeP) hGeW, hLeW⟩
                                    · ftactic =>
                                      exact ⟨rfl, Or.inr ⟨hd2Ne, Nat.le_refl _, Nat.le_of_lt hd2Lt⟩⟩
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
                                      have hFsLtW0 : fsEnd.toNat < w0.toNat :=
                                        Nat.lt_of_lt_of_le hpBnd.1 hw0Ge
                                      refine ⟨by simp [hpNe, hfe0], rfl,
                                        Or.inr ⟨hEsEq ▸ Nat.lt_of_lt_of_le hFsLtW0
                                            (Nat.le_add_right _ _),
                                          hEsEq ▸ hMEs.2.1⟩,
                                        Or.inr ⟨rfl, w0.toNat, hFsLtW0, (h7 ▸ hEsEq).symm,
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
                                        hK4Inv.elim Or.inl fun h =>
                                          Or.inr ⟨Nat.lt_trans hpBnd.1 h.1, h.2⟩,
                                        Or.inl hfe0⟩
                                      rcases hK4Inv with rfl | ⟨hGt, hK4Le⟩
                                      · simp [hpNe, hfe0]
                                      · by_cases hE4 : k4 = stepVErr
                                        · simp [hE4, hpNe, hfe0]
                                        · simp [hE4, hpNe, hfe0]
                                          exact Nat.sub_lt_sub_left
                                            (Nat.lt_of_lt_of_le hGt hK4Le) hGt
                              all_goals (ftactic => exact rfl)
                  · intro _ _
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hSp2Ne : sp2 ≠ stepVErr := by assumption
                        have hSp2Lt : sp2.toNat < raw.length :=
                          Nat.lt_of_lt_of_le (by assumption) hFsEndLe
                        apply wp_load8_buf hBuf hSp2Lt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hSp21 := bv64_add1_c (x := sp2) (sv_lt64 hSp2Lt hMax)
                            apply wp_call_stepv_skip_ws (posBv := sp2 + 1) hSkipWs hLen
                              (Or.inr (hSp21 ▸ hSp2Lt)) hm; intro sp2n hsp2n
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
                                    exact sv_err_absurd
                                      (Nat.le_trans (sv_le_of_add2_le hS2Ge) hS2Le) hMax
                                  · apply wp_call_stepv_skip_ws hSkipWs hLen (Or.inr hS2Le) hm
                                    intro sp2w hsp2w
                                    dsimp only [Arg.val] at hS2Ge hS2Le hGeN
                                    rcases hsp2w with rfl | ⟨hGeW, hLeW, _⟩
                                    · exact hM2 (stepVErr, ()) m
                                        (by simp [hSp2Ne]; exact Nat.sub_pos_of_lt hSp2Lt)
                                        ⟨rfl, Or.inl rfl⟩
                                    · have hWNe : sp2w ≠ stepVErr := sv_ne_err hLeW hMax
                                      have hSp2LtW : sp2.toNat < sp2w.toNat :=
                                        Nat.lt_of_lt_of_le (hSp21 ▸ Nat.lt_succ_self _)
                                          (Nat.le_trans hGeN
                                            (Nat.le_trans (sv_le_of_add2_le hS2Ge) hGeW))
                                      exact hM2 (sp2w, ()) m
                                        (by simp [hWNe, hSp2Ne]
                                            exact Nat.sub_lt_sub_left hSp2Lt hSp2LtW)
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
  dsimp only [Func.wp, brep_stepv_skip_name_comma_body]
  apply wp_call_stepv_skip_ws hSkipWs hLen hIn hm; intro p1 hp1
  apply wp_call_stepv_skip_str hSkipStr hLen hm; intro p2 hp2
  have hp2In : p2 = stepVErr ∨ p2.toNat ≤ raw.length :=
    hp2.elim Or.inl fun h => Or.inr h.2
  apply wp_call_stepv_skip_ws hSkipWs hLen hp2In hm; intro p3 hp3
  apply wp_call_stepv_match_chunk hChunk hLen hm; intro p4 hp4
  have hp4In : p4 = stepVErr ∨ p4.toNat ≤ raw.length := stepv_in_of_chunk hMax hp4
  apply wp_call_stepv_skip_ws hSkipWs hLen hp4In hm; intro p5 hp5
  dsimp only [Arg.val] at hp1 hp2 hp3 hp4 hp5
  apply hQ p5
  rcases hp5 with rfl | ⟨hGe5, hLe5, _⟩
  · exact Or.inl rfl
  · rcases hp4 with rfl | ⟨hp3Ne, hp4Eq, _, hLe4, _⟩
    · exact sv_err_absurd (Nat.le_trans hGe5 hLe5) hMax
    · rcases hp3 with hE3 | ⟨hGe3, hLe3, _⟩
      · exact absurd hE3 hp3Ne
      · rcases hp2 with rfl | ⟨hGe2, hLe2⟩
        · exact sv_err_absurd (Nat.le_trans hGe3 hLe3) hMax
        · rcases hp1 with rfl | ⟨hGe1, hLe1, _⟩
          · exact sv_err_absurd (Nat.le_trans (sv_le_of_add2_le hGe2) hLe2) hMax
          · have h1 : (1 : BitVec 64).toNat = 1 := rfl
            have h4n : p4.toNat = p3.toNat + 1 := by
              rw [hp4Eq, bv64_ofNat_toNat_sv (sv_lt64 hLe4 hMax), h1]
            exact Or.inr ⟨Nat.lt_of_le_of_lt hGe1
              (Nat.lt_of_lt_of_le (sv_lt_of_add2_le hGe2)
                (Nat.le_trans hGe3 (Nat.le_trans (Nat.le_add_right _ 1) (h4n ▸ hGe5)))), hLe5⟩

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
  dsimp only [Func.wp, brep_stepv_parse_ref_body]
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
      have hGe : p1.toNat ≥ raw.length := hLen ▸ (by assumption)
      unfold stepVParseRefFn; simp only [← hWs, hGe, or_true, true_or, ↓reduceIte]; rfl
    · ftactic => exact Or.inl rfl
    · ftactic =>
      rcases hp1 with hE | ⟨hGe1, hLe1, _⟩
      · exact absurd hE (by assumption)
      · have hp1Lt : p1.toNat < raw.length := hLen ▸ Nat.lt_of_not_le (by assumption)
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
            have hEq35 : raw.getD p1.toNat 0 = 35 :=
              raw_getD_eq_of_load hp1Lt (v := 35) (by decide) (by assumption)
            have hNotBadP : ¬ (p1 = stepVErr ∨ p1.toNat ≥ raw.length ∨ raw.getD p1.toNat 0 ≠ 35) :=
              fun h => h.elim hp1Ne (fun h => h.elim (Nat.not_le_of_lt hp1Lt) (fun h => h hEq35))
            have hp11 := bv64_add1_c (x := p1) (sv_lt64 hp1Lt hMax)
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
                  apply wp_call_stepv_u64_val_det (stBv := p1 + 1) hVal
                    (hp11 ▸ Nat.le_of_lt hGtE) hLeE hm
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
                      have hIdGe : idBv.toNat ≥ msBv.toNat := by assumption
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
                      have hidLt : idBv.toNat < msBv.toNat := Nat.lt_of_not_le (by assumption)
                      unfold stepVParseRefFn
                      simp only [← hWs, hNotBadP, ↓reduceIte, ← hDetEn, hEnNe, ← hIdVal,
                        show ¬ (idBv.toNat = 0 ∨ idBv.toNat ≥ msBv.toNat) from
                          fun h => h.elim (Nat.ne_of_gt hidPos) (Nat.not_le_of_lt hidLt)]
                      have hIdBv : BitVec.ofNat 64 idBv.toNat = idBv :=
                        BitVec.eq_of_toNat_eq
                          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt idBv.isLt])
                      rw [hIdBv]; rfl
                    · ftactic =>
                      have hidPos : 1 ≤ idBv.toNat := by
                        have hne : idBv ≠ 0 := by assumption
                        exact Nat.pos_of_ne_zero fun h0 => hne (BitVec.eq_of_toNat_eq h0)
                      have hidLt : idBv.toNat < msBv.toNat := Nat.lt_of_not_le (by assumption)
                      have hEnLt32 : en.toNat < 2 ^ 32 :=
                        Nat.lt_of_le_of_lt (Nat.le_trans hLeE hMax) (by decide)
                      have hIdLt32 : idBv.toNat < 2 ^ 32 :=
                        Nat.lt_of_lt_of_le hidLt (Nat.le_trans hMs (by decide))
                      have hShr := bv64_packn_shr_c (s := 32) (by decide) en idBv hEnLt32 hIdLt32
                      have hLo := bv64_pack32_lo_c en idBv hIdLt32
                      exact Or.inr ⟨by
                          rw [hShr]
                          exact Nat.lt_of_le_of_lt hGe1 (Nat.lt_trans (Nat.lt_succ_self _) hGtE),
                        by rw [hShr]; exact hLeE,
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
