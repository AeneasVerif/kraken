/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaFieldCore
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import Init.Grind.Ordered.Rat

/-!
# FrameCalc WP Proofs for Calcium `ca` Layer 1 Constructors & Coercions (`1`–`13`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `1`–`13` of `Flint/Src/Ca.lean`:
* `ca_zero`, `ca_one`, `ca_set`, `ca_set_si`, `ca_set_fmpz`, `ca_set_fmpq`
* `ca_get_fmpq`, `ca_get_acb`
* `ca_set_ext_gen`, `ca_set_qqbar`, `ca_i`, `ca_pi`, `ca_log2_const`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Helpers -/

private theorem caInitAt_set_rat {st : PoolState} {p qn qd : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hqn : BigInt.Denotes st qn (BigRat.ofRat q).num)
    (hqd : BigInt.Denotes st qd (BigRat.ofRat q).den)
    (hm : (CaInitAt st p ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    storeOk (storeMem m i64 (p + 16#64) qn) i64 (p + 24#64) ∧
    (CaFullAt st p (.rat q) ⋆ R)
      (storeMem (storeMem m i64 (p + 16#64) qn) i64 (p + 24#64) qd) := by
  have hr0 := sep_mono (P' := CaFullAt st p (.rat 0)) (fun _ h => caInitAt_to_rat0 h) hm
  dsimp only [CaFullAt] at hr0 ⊢
  obtain ⟨mQ, mRest, rfl, hd, ⟨w0, w1, hq, _, _⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hr0 : (BigRat.AtRat st (p + 16#64) 0 ⋆
      (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 112 ⋆ R)) m)
  rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at hq
  have hm0 : (cell64 (p + 16#64) w0 ⋆ (cell64 (p + 24#64) w1 ⋆
      (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 112 ⋆ R)))
      (mQ.union mRest) := by
    have h0 := sep_iff.mpr ⟨mQ, mRest, rfl, hd, hq, hRest⟩; framecalc using h0
  obtain ⟨hok0, hst0⟩ := store_cell64 qn hm0
  obtain ⟨hok1, hst1⟩ := store_cell64 qd
    (by framecalc using hst0 :
      (cell64 (p + 24#64) w1 ⋆ (cell64 (p + 16#64) qn ⋆
        (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 112 ⋆ R)))
      (storeMem (mQ.union mRest) i64 (p + 16#64) qn))
  refine ⟨hok0, hok1, ?_⟩
  have hbr : (BigRat.AtRat st (p + 16#64) q ⋆
      (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 112 ⋆ R))
      (storeMem (storeMem (mQ.union mRest) i64 (p + 16#64) qn) i64 (p + 24#64) qd) := by
    have h0 : ((cell64 (p + 16#64) qn ⋆ cell64 (p + 16#64 + 8#64) qd) ⋆
        (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ region (p + 32#64) 112 ⋆ R))
        (storeMem (storeMem (mQ.union mRest) i64 (p + 16#64) qn) i64 (p + 24#64) qd) := by
      rw [show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
      framecalc using hst1
    exact sep_mono (P' := BigRat.AtRat st (p + 16#64) q) (fun _ h => ⟨qn, qd, h, hqn, hqd⟩) h0
  framecalc using hbr

private theorem caCtxFullAt_alloc8 {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ F : Mem 64 → Prop,
      (FlintArenaAt L.arenaPtr ar ⋆ F ⋆ R) m ∧
      ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
        (FlintArenaAt L.arenaPtr ar' ⋆ F ⋆ R') m' → (CaCtxFullAt L ctxPtr st ar' cs ⋆ R') m' :=
  caCtxFullAt_split_arena hm

private theorem caCtxFullAt_retire_cell64 {L : CaCtxLayout} {ctxPtr a w : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ cell64 a w ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  have hreg := sep_mono (P' := region a 8) (fun _ h => cell64_to_region h)
    (by framecalc using hm : (cell64 a w ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  exact caCtxFullAt_retire_region (n := 8) har (by decide) (by framecalc using hreg)

private theorem caCtxFullAt_retire_array64 {L : CaCtxLayout} {ctxPtr a : BitVec 64}
    {ws : List (BitVec 64)} {st : PoolState} {ar : ArenaState} {cs : CaCtxState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hlen : 8 * ws.length ≤ 2 ^ 64)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ array64 a ws ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  have hreg := sep_mono (P' := region a (8 * ws.length)) (fun _ h => array64_to_region hlen h)
    (by framecalc using hm : (array64 a ws ⋆ (CaCtxFullAt L ctxPtr st ar cs ⋆ R)) m)
  exact caCtxFullAt_retire_region har hlen (by framecalc using hreg)

private theorem caCtxFullAt_load_ext_kind {L : CaCtxLayout} {ctxPtr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {i : Nat} (hi : i < cs.exts.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    loadVal m i64 (L.extsPtr + BitVec.ofNat 64 (224 * i)) =
      some (caExtTag (cs.exts[i]'hi).kind) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caExtArrayAt_split_idx hi
    (by framecalc using hu : (CaExtArrayAt st L.extsPtr cs.exts ⋆ _) m)
  obtain ⟨m1, m2, rfl, hd, ⟨h1, h2, hmE⟩, hF⟩ := sep_iff.mp hSp
  have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hmE, hF⟩
  exact loadVal_cell64 (by framecalc using h0)

private theorem caFieldScale_zero {L : CaCtxLayout} {cs : CaCtxState} (hwf : cs.Wf L) :
    caFieldScale cs 0 = 1 := by
  simp only [caFieldScale, hwf.2.2.2.2.1, Option.map_some, CaFieldEntry.scale, Option.getD_some]

private theorem caFieldScale_nf {cs : CaCtxState} {fi e : Nat} {nfMod : FmpqPoly}
    (h : cs.fields[fi]? = some (.nf e nfMod)) : caFieldScale cs fi = 1 := by
  simp only [caFieldScale, h, Option.map_some, CaFieldEntry.scale, Option.getD_some]

private theorem caFieldScale_of_some {cs : CaCtxState} {fi : Nat} {f : CaFieldEntry}
    (h : cs.fields[fi]? = some f) (hs : f.scale = 1) : caFieldScale cs fi = 1 := by
  simp only [caFieldScale, h, Option.map_some, hs, Option.getD_some]

private theorem caCtxFullAt_retire_qqbarQSep {L : CaCtxLayout} {ctxPtr qPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {P : FmpzPoly} {z : CComplex}
    {R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ QqbarQSepAt st qPtr P z ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaCtxFullAt L ctxPtr st ar' cs ⋆ R) m := by
  obtain ⟨F, hSp, hRe⟩ := caCtxFullAt_split_arena (R := QqbarQSepAt st qPtr P z ⋆ R)
    (by framecalc using hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ (QqbarQSepAt st qPtr P z ⋆ R)) m)
  obtain ⟨mQ, mRest, rfl, hd, hQ, hRest⟩ := sep_iff.mp
    (by framecalc using hSp : (QqbarQSepAt st qPtr P z ⋆ (FlintArenaAt L.arenaPtr ar ⋆ F ⋆ R)) m)
  obtain ⟨D, hD⟩ := withDom_intro (R := FlintArenaAt L.arenaPtr ar ⋆ F ⋆ R)
    (sep_iff.mpr ⟨mQ, mRest, rfl, hd, hQ, hRest⟩)
  have hDD := withDom_toMemDom hD
  have ha := arena_absorb_memDom
    (by framecalc using hDD : (FlintArenaAt L.arenaPtr ar ⋆ MemDom D ⋆ (F ⋆ R)) (mQ.union mRest))
  exact ⟨ar.retire D, ArenaState.Wf.retire har, ArenaState.Extends.retire ar D,
    hRe _ R _ (by framecalc using ha)⟩

private theorem caCtxFullAt_load_field_extIdx {L : CaCtxLayout} {ctxPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {fi : Nat} (hi : fi < cs.fields.length)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (CaCtxFullAt L ctxPtr st ar cs ⋆ R) m) :
    ∃ extPtr : BitVec 64,
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 8#64) =
        some (BitVec.ofNat 64 (cs.fields[fi]'hi).extIdxs.length) ∧
      loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 (96 * fi) + 16#64) = some extPtr ∧
      ∀ (k : Nat) (hk : k < (cs.fields[fi]'hi).extIdxs.length),
        loadVal m i64 (extPtr + BitVec.ofNat 64 k * 8#64) =
          some (BitVec.ofNat 64 ((cs.fields[fi]'hi).extIdxs[k]'hk)) := by
  obtain ⟨_, hu⟩ := caCtxFullAt_unpack hm
  obtain ⟨F, hSp, _, _⟩ := caFieldArrayAt_split_idx hi
    (by framecalc using hu : (CaFieldArrayAt st L.fieldsPtr cs.fields ⋆ _) m)
  obtain ⟨extPtr, hldP, _, hldK⟩ := caFieldFullAt_load_extIdx hSp
  exact ⟨extPtr, caFieldFullAt_load_len hSp, hldP, hldK⟩

private theorem ca_evalQPolyC_x (z : CComplex) : evalQPolyC [0, 1] z = z := by
  simp only [evalQPolyC, CReal.ofRat_zero, CReal.ofRat_one]
  rcases z with ⟨x, y⟩
  simp only [CComplex.cAdd, CComplex.cMul]
  apply Prod.ext <;> grind

private theorem ca_evalMpolyC_single_unit {nv pos : Nat} (hpos : pos < nv)
    (env : Nat → CComplex) :
    evalMpolyC ⟨nv, [⟨1, List.ofFn (fun v : Fin nv => if v.1 = pos then 1 else 0)⟩]⟩ env =
      env pos := by
  unfold evalMpolyC
  simp only [List.foldl_cons, List.foldl_nil]
  rw [evalMonomialCAux_single_var env nv pos 1 hpos]
  simp only [caComplexPow]
  rcases env pos with ⟨rx, ry⟩
  simp only [CComplex.cAdd, CComplex.cMul, show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one]
  apply Prod.ext <;> grind

private theorem ca_evalMpolyC_one (nv : Nat) (env : Nat → CComplex) :
    evalMpolyC ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ env = (1, 0) := by
  unfold evalMpolyC
  simp only [List.foldl_cons, List.foldl_nil, evalMonomialCAux_zeros,
    show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one, CComplex.cAdd, CComplex.cMul]
  apply Prod.ext <;> grind

private theorem ca_mpoly_single_canonical {nv pos : Nat} (_hpos : pos < nv) :
    mpolyIsCanonical ⟨nv, [⟨1, List.ofFn (fun v : Fin nv => if v.1 = pos then 1 else 0)⟩]⟩ ∧
    mpolyExpsU32 [⟨1, List.ofFn (fun v : Fin nv => if v.1 = pos then 1 else 0)⟩] ∧
    mpolyQIsCanonical ⟨⟨nv, [⟨1, List.ofFn (fun v : Fin nv => if v.1 = pos then 1 else 0)⟩]⟩,
      ⟨nv, [⟨1, List.replicate nv 0⟩]⟩⟩ := by
  have hCan1 : mpolyIsCanonical
      ⟨nv, [⟨1, List.ofFn (fun v : Fin nv => if v.1 = pos then 1 else 0)⟩]⟩ :=
    ⟨fun t ht => by simp at ht; subst ht; exact ⟨by simp, by simp⟩, trivial⟩
  have hCanOne : mpolyIsCanonical ⟨nv, [⟨1, List.replicate nv 0⟩]⟩ :=
    ⟨fun t ht => by simp at ht; subst ht; exact ⟨by simp, by simp⟩, trivial⟩
  have hU32 : mpolyExpsU32 [⟨1, List.ofFn (fun v : Fin nv => if v.1 = pos then 1 else 0)⟩] := by
    intro t ht e he
    simp only [List.mem_singleton] at ht; subst ht
    simp only [List.mem_ofFn] at he
    obtain ⟨v, rfl⟩ := he
    split <;> decide
  exact ⟨hCan1, hU32, ⟨rfl, hCan1, hCanOne, by simp, fun h => by simp at h, by simp⟩⟩

private theorem ca_linear_root_eq {c0 c1 : Int} {z : CComplex}
    (hc1 : c1 ≠ 0) (hev : evalZPolyC [c0, c1] z = (0, 0)) :
    z = (CReal.ofRat ((-c0 : Rat) / (c1 : Rat)), 0) := by
  rcases z with ⟨zx, zy⟩
  simp only [evalZPolyC, CComplex.cAdd, CComplex.cMul] at hev
  have hre : CReal.ofRat (c0 : Rat) + zx * CReal.ofRat (c1 : Rat) = 0 := by
    have h0 := congrArg Prod.fst hev; grind
  have him : zy * CReal.ofRat (c1 : Rat) = 0 := by
    have h0 := congrArg Prod.snd hev; grind
  have hc1Q : (c1 : Rat) ≠ 0 := by
    intro h0; exact hc1 (by exact_mod_cast h0)
  have hc1R : CReal.ofRat (c1 : Rat) ≠ 0 := by
    intro h0
    have hq : (c1 : Rat) = 0 :=
      CReal.ofRat_inj.mp (by simpa only [CReal.ofRat_zero] using h0)
    exact hc1Q hq
  have hzy : zy = 0 := by
    rcases CReal.mul_eq_zero_iff.mp him with h | h
    · exact h
    · exact absurd h hc1R
  have hzx : zx = CReal.ofRat ((-c0 : Rat) / (c1 : Rat)) := by
    have hmul : zx * CReal.ofRat (c1 : Rat) = -CReal.ofRat (c0 : Rat) := by grind
    have hdiv := congrArg (fun a => a * (CReal.ofRat (c1 : Rat))⁻¹) hmul
    rw [CReal.mul_assoc, CReal.mul_inv_cancel hc1R, CReal.mul_one] at hdiv
    rw [hdiv, ← CReal.ofRat_neg, ← CReal.ofRat_inv (c1 : Rat), ← CReal.ofRat_mul, ← Rat.div_def]
  exact Prod.ext hzx hzy

private theorem bigRat_mkNorm_eq_ofRat_div (n d : Int) (hd : d ≠ 0) :
    BigRat.mkNorm n d hd = BigRat.ofRat ((n : Rat) / (d : Rat)) := by
  have h1 := BigRat.toRat_mkNorm n d hd
  have h2 : Rat.divInt n d = (n : Rat) / (d : Rat) := Rat.divInt_eq_div n d
  rw [h2] at h1
  have h3 : BigRat.ofRat (BigRat.mkNorm n d hd).toRat = BigRat.mkNorm n d hd := by
    cases BigRat.mkNorm n d hd; rfl
  rw [← h1, h3]

public section

/-! ## 1–8. `ca_zero` .. `ca_get_acb` -/

theorem ca_zero_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec) :
    ∀ xs m Q X, caZeroFullSpec xs m Q X → Func.wp Γ ca_zero.body xs m Q X := by
  rintro ⟨ctx, res, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  dsimp only [Func.wp, ca_zero, ca_zero_body]
  obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har hm
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
  dsimp only; wp_unfold
  have hr0 := sep_mono (P' := CaFullAt st res (.rat 0)) (fun _ h => caInitAt_to_rat0 h) hm1
  exact hQ ar1 m1 har1 hExt1 (by framecalc using hr0)

theorem ca_one_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec) :
    ∀ xs m Q X, caOneFullSpec xs m Q X → Func.wp Γ ca_one.body xs m Q X := by
  rintro ⟨ctx, res, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  dsimp only [Func.wp, ca_one, ca_one_body]
  obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har hm
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
  dsimp only
  obtain ⟨hok0, hok1, hrat1⟩ := caInitAt_set_rat (q := 1)
    (BigInt.Denotes.one st) (BigInt.Denotes.one st) hm1
  wp_unfold; refine ⟨hok0, hok1, ?_⟩
  exact hQ ar1 _ har1 hExt1 (by framecalc using hrat1)

theorem ca_set_wp (Γ : Env)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec) :
    ∀ xs m Q X, caSetFullSpec xs m Q X → Func.wp Γ ca_set.body xs m Q X := by
  rintro ⟨ctx, res, x, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, ca_set, ca_set_body]
  refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]; exact Or.inl hPre

theorem ca_set_si_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hBiI64 : Γ.Has "bi_from_i64" biFromI64OomSpec) :
    ∀ xs m Q X, caSetSiFullSpec xs m Q X → Func.wp Γ ca_set_si.body xs m Q X := by
  rintro ⟨ctx, res, v, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  dsimp only [Func.wp, ca_set_si, ca_set_si_body]
  obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har hm
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
  dsimp only
  have hldP : loadVal m1 i64 ctx = some L.polyPtr :=
    caCtxFullAt_load_poly (by framecalc using hm1)
  have hldPool : loadVal m1 i64 L.polyPtr = some L.poolPtr :=
    caCtxFullAt_load_pool (by framecalc using hm1)
  obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool (m := m1)
    (R := CaInitAt st res ⋆ R) (by framecalc using hm1)
  wp_unfold; refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, ?_⟩
  refine wp_call_spec hBiI64 ?_; dsimp only [vals, Arg.val]
  refine ⟨st, FP st ⋆ CaInitAt st res ⋆ R, hst, by framecalc using hSpP,
    fun h st' m2 hst' hExtSt hCase hm2 => ?_⟩
  dsimp only
  rcases hCase with rfl | hDen
  · fbranch _h hbad
    · have hFP' := sep_mono (P' := FP st') (fun _ hx => hMonoP st st' _ hExtSt hx)
        (by framecalc using hm2 : (FP st ⋆ _) m2)
      have hSl := sep_mono (P' := CaFullSlot res)
        (fun _ hx => caFullAt_to_caFullSlot (caInitAt_to_rat0 hx))
        (by framecalc using hFP' : (CaInitAt st res ⋆ _) m2)
      have hCtx2 := hReP st' (CaFullSlot res ⋆ R) m2 (by framecalc using hSl)
      exact (hQ 0#64 st' ar1 m2 (Or.inl rfl) ⟨hst', hExtSt, har1, hExt1⟩).2 rfl
        (by framecalc using hCtx2)
    · exact absurd rfl hbad
  · fbranch hOom _h
    · have hFP' := sep_mono (P' := FP st') (fun _ hx => hMonoP st st' _ hExtSt hx)
        (by framecalc using hm2 : (FP st ⋆ _) m2)
      have hSl := sep_mono (P' := CaFullSlot res)
        (fun _ hx => caFullAt_to_caFullSlot (caInitAt_to_rat0 hx))
        (by framecalc using hFP' : (CaInitAt st res ⋆ _) m2)
      have hCtx2 := hReP st' (CaFullSlot res ⋆ R) m2 (by framecalc using hSl)
      exact (hQ 0#64 st' ar1 m2 (Or.inl rfl) ⟨hst', hExtSt, har1, hExt1⟩).2 rfl
        (by framecalc using hCtx2)
    · have hFP' := sep_mono (P' := FP st') (fun _ hx => hMonoP st st' _ hExtSt hx)
        (by framecalc using hm2 : (FP st ⋆ _) m2)
      have hInit' := sep_mono (P' := CaInitAt st' res)
        (fun m0 hx => by
          unfold CaInitAt at hx ⊢
          have h0 := sep_mono (P' := BigRat.AtRat st' (res + 16#64) 0)
            (fun _ hb => BigRat.AtRat.mono hExtSt hb)
            (by framecalc using hx : (BigRat.AtRat st (res + 16#64) 0 ⋆ _) m0)
          framecalc using h0)
        (by framecalc using hFP' : (CaInitAt st res ⋆ _) m2)
      have hCtx2 := hReP st' (CaInitAt st' res ⋆ R) m2 (by framecalc using hInit')
      obtain ⟨hok0, hok1, hrat⟩ := caInitAt_set_rat (m := m2) (q := (v.toInt : Rat))
        hDen (BigInt.Denotes.one st') (by framecalc using hCtx2)
      wp_unfold; refine ⟨hok0, hok1, ?_⟩
      exact (hQ 1#64 st' ar1 _ (Or.inr rfl) ⟨hst', hExtSt, har1, hExt1⟩).1 rfl
        (by rw [show (16 : BitVec 64) = 16#64 from rfl, show (24 : BitVec 64) = 24#64 from rfl,
                show (3 : BitVec 64) = 3#64 from rfl]
            framecalc using hrat)

theorem ca_set_fmpz_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec) :
    ∀ xs m Q X, caSetFmpzFullSpec xs m Q X → Func.wp Γ ca_set_fmpz.body xs m Q X := by
  rintro ⟨ctx, res, zH, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, z, R, hst, har, hzDen, hm, hQ⟩
  dsimp only [Func.wp, ca_set_fmpz, ca_set_fmpz_body]
  obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har hm
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ R, hst, by framecalc using hmH, fun m1 hm1 => ?_⟩
  dsimp only
  obtain ⟨hok0, hok1, hrat⟩ := caInitAt_set_rat (q := (z : Rat))
    hzDen (BigInt.Denotes.one st) hm1
  wp_unfold; refine ⟨hok0, hok1, ?_⟩
  exact hQ ar1 _ har1 hExt1 (by framecalc using hrat)

private def bigRatReadFrame (st : PoolState) (qPtr : BitVec 64) (q : Rat)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  fun mR => BigRatReads st mR qPtr q ∧ R mR

theorem ca_set_fmpq_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec) :
    ∀ xs m Q X, caSetFmpqFullSpec xs m Q X → Func.wp Γ ca_set_fmpq.body xs m Q X := by
  rintro ⟨ctx, res, qPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, q, R, hst, har, hm, hQ⟩
  dsimp only [Func.wp, ca_set_fmpq, ca_set_fmpq_body]
  have hmF : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ bigRatReadFrame st qPtr q R) m := hm
  obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har hmF
  refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
  refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ bigRatReadFrame st qPtr q R, hst,
    by framecalc using hmH, fun m1 hm1 => ?_⟩
  dsimp only
  obtain ⟨mI, mRest, hu1, hd1, hI, hRest⟩ := sep_iff.mp hm1
  obtain ⟨_, mR0, huR, _, _, ⟨mSub, hsub, qn, qd, hqAt, hqnD, hqdD⟩, _⟩ := sep_iff.mp hRest
  have hldQn0 : loadVal mR0 i64 qPtr = some qn :=
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hqAt))
  have hldQd0 : loadVal mR0 i64 (qPtr + 8#64) = some qd :=
    loadVal_of_memSub hsub (loadVal_cell64 (by framecalc using hqAt))
  have hsubR : memSub mR0 mRest := by rw [← huR]; exact memSub_union_right
  have hr0 := caInitAt_to_rat0 hI
  dsimp only [CaFullAt] at hr0
  obtain ⟨mQ, mIT, huI, hdI, ⟨w0, w1, hq0, _, _⟩, hIT⟩ := sep_iff.mp
    (by framecalc using hr0 : (BigRat.AtRat st (res + 16#64) 0 ⋆
      (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112)) mI)
  rw [show res + 16#64 + 8#64 = res + 24#64 by rw [BitVec.add_assoc]; rfl] at hq0
  have hI0 : (cell64 (res + 16#64) w0 ⋆ (cell64 (res + 24#64) w1 ⋆
      (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112))) mI := by
    have h0 := sep_iff.mpr ⟨mQ, mIT, huI, hdI, hq0, hIT⟩; framecalc using h0
  obtain ⟨hok0, hst0⟩ := store_cell64 qn hI0
  obtain ⟨hok1, hst1⟩ := store_cell64 qd
    (by framecalc using hst0 : (cell64 (res + 24#64) w1 ⋆ (cell64 (res + 16#64) qn ⋆
      (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112)))
      (storeMem mI i64 (res + 16#64) qn))
  have hEq0 : (Eq mI ⋆ Eq mRest) m1 := sep_iff.mpr ⟨mI, mRest, hu1, hd1, rfl, rfl⟩
  have hEq1 := storeMem_frame hEq0 hok0 qn
  have hEq2 := storeMem_frame hEq1 hok1 qd
  have hsubEq : ∀ {mX M : Mem 64}, (Eq mX ⋆ Eq mRest) M → memSub mRest M := fun h => by
    obtain ⟨_, _, hu, _, _, rfl⟩ := sep_iff.mp h; rw [← hu]; exact memSub_union_right
  wp_unfold
  refine ⟨qn, loadVal_of_memSub (memSub_trans hsubR (hsubEq hEq0)) hldQn0,
    storeOk_frame hEq0 hok0,
    qd, loadVal_of_memSub (memSub_trans hsubR (hsubEq hEq1)) hldQd0,
    storeOk_frame hEq1 hok1, ?_⟩
  obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp hEq2
  have hRatI : CaFullAt st res (.rat q)
      (storeMem (storeMem mI i64 (res + 16#64) qn) i64 (res + 24#64) qd) := by
    dsimp only [CaFullAt]
    have h0 : ((cell64 (res + 16#64) qn ⋆ cell64 (res + 16#64 + 8#64) qd) ⋆
        (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112))
        (storeMem (storeMem mI i64 (res + 16#64) qn) i64 (res + 24#64) qd) := by
      rw [show res + 16#64 + 8#64 = res + 24#64 by rw [BitVec.add_assoc]; rfl]
      framecalc using hst1
    have hbr := sep_mono (P' := BigRat.AtRat st (res + 16#64) q)
      (fun _ h => ⟨qn, qd, h, hqnD, hqdD⟩) h0
    framecalc using hbr
  have hRest' : (CaCtxFullAt L ctx st ar1 cs ⋆ R) mRest :=
    sep_mono (P' := R) (fun _ h => h.2)
      (by framecalc using hRest : (bigRatReadFrame st qPtr q R ⋆
        CaCtxFullAt L ctx st ar1 cs) mRest) |> fun h => by framecalc using h
  have hTot := sep_iff.mpr ⟨_, mRest, hu2, hd2, hRatI, hRest'⟩
  exact hQ ar1 _ har1 hExt1 (by framecalc using hTot)

theorem ca_get_fmpq_wp (Γ : Env) :
    ∀ xs m Q X, caGetFmpqFullSpec xs m Q X → Func.wp Γ ca_get_fmpq.body xs m Q X := by
  rintro ⟨ctx, res, xPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, x, R, hst, har, hxwf, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨mS, mRest, hu, hd, hS, hRest⟩ := sep_iff.mp
    (by framecalc using hm :
      (BigRat.Slot res ⋆ (CaCtxFullAt L ctx st ar cs ⋆ CaReadPre L st cs xPtr x R)) m)
  have hRxRest : CaReads st mRest xPtr x := caReadable_to_caReads_full hRest
  have hSubRest : memSub mRest m := by rw [← hu]; exact memSub_union_right
  have hRestClean : (CaCtxFullAt L ctx st ar cs ⋆ R) mRest :=
    sep_mono (P' := R) (fun _ h => h.2)
      (by framecalc using hRest :
        (CaReadPre L st cs xPtr x R ⋆ CaCtxFullAt L ctx st ar cs) mRest) |>
      fun h => by framecalc using h
  dsimp only [Func.wp, ca_get_fmpq, ca_get_fmpq_body]
  cases x with
  | special tag =>
    have htagNe : BitVec.ofNat 64 tag ≠ 0#64 := by
      intro h0; have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxwf.2,
        show (0#64 : BitVec 64).toNat = 0 from rfl] at this
      have := hxwf.1; omega
    wp_unfold; refine ⟨BitVec.ofNat 64 tag, loadVal_of_memSub hSubRest hRxRest.2.1, ?_⟩
    fbranch _h hbad
    · have hm0 : (CaCtxFullAt L ctx st ar cs ⋆ BigRat.Slot res ⋆ R) m := by
        have h0 := sep_iff.mpr ⟨mS, mRest, hu, hd, hS, hRestClean⟩; framecalc using h0
      exact (hQ 0#64 0 m (Or.inl rfl)).2 rfl hm0
    · exact absurd hbad htagNe
  | nf fi poly =>
    have hfiLt : fi < cs.fields.length := hxwf.1
    obtain ⟨e, fm, hget⟩ := hxwf.2.1
    have hnf : cs.fields[fi]'hfiLt = .nf e fm :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hget)
    have hldFk : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 1#64 := by
      have h0 := loadVal_of_memSub hSubRest (caCtxFullAt_load_field_kind hfiLt hRestClean)
      rw [bv64_mul_nat_ofNat 96 fi]; simpa [hnf, caFieldKindBv] using h0
    wp_unfold; refine ⟨0#64, loadVal_of_memSub hSubRest hRxRest.2.1, ?_⟩
    fbranch hbad _h; · exact absurd rfl hbad
    refine ⟨L.fieldsPtr, loadVal_of_memSub hSubRest (caCtxFullAt_load_fields hRestClean),
      BitVec.ofNat 64 fi, loadVal_of_memSub hSubRest hRxRest.1, 1#64, hldFk, ?_⟩
    fbranch _h1 hbad1
    · have hm0 : (CaCtxFullAt L ctx st ar cs ⋆ BigRat.Slot res ⋆ R) m := by
        have h0 := sep_iff.mpr ⟨mS, mRest, hu, hd, hS, hRestClean⟩; framecalc using h0
      exact (hQ 0#64 0 m (Or.inl rfl)).2 rfl hm0
    · exact absurd hbad1 (by decide)
  | mpolyQ fi num den =>
    have hfiLt : fi < cs.fields.length := (caElemWf_field_lt hctxWf hxwf).1
    obtain ⟨es, id, iv, sc, vp, hget, _⟩ := hxwf
    have hmp : cs.fields[fi]'hfiLt = .mpoly es id iv sc vp :=
      Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hget)
    have hldFk : loadVal m i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64) = some 2#64 := by
      have h0 := loadVal_of_memSub hSubRest (caCtxFullAt_load_field_kind hfiLt hRestClean)
      rw [bv64_mul_nat_ofNat 96 fi]; simpa [hmp, caFieldKindBv] using h0
    wp_unfold; refine ⟨0#64, loadVal_of_memSub hSubRest hRxRest.2.1, ?_⟩
    fbranch hbad _h; · exact absurd rfl hbad
    refine ⟨L.fieldsPtr, loadVal_of_memSub hSubRest (caCtxFullAt_load_fields hRestClean),
      BitVec.ofNat 64 fi, loadVal_of_memSub hSubRest hRxRest.1, 2#64, hldFk, ?_⟩
    fbranch _h1 hbad1
    · have hm0 : (CaCtxFullAt L ctx st ar cs ⋆ BigRat.Slot res ⋆ R) m := by
        have h0 := sep_iff.mpr ⟨mS, mRest, hu, hd, hS, hRestClean⟩; framecalc using h0
      exact (hQ 0#64 0 m (Or.inl rfl)).2 rfl hm0
    · exact absurd hbad1 (by decide)
  | rat q =>
    have h0lt : 0 < cs.fields.length := (caElemWf_field_lt hctxWf hxwf).1
    have hqq : cs.fields[0]'h0lt = .qq :=
      Option.some.inj ((List.getElem?_eq_getElem h0lt).symm.trans hctxWf.2.2.2.2.1)
    have hldFk : loadVal m i64 (L.fieldsPtr + 0#64 * 96#64) = some 0#64 := by
      have h0 := loadVal_of_memSub hSubRest (caCtxFullAt_load_field_kind h0lt hRestClean)
      simpa [hqq, caFieldKindBv] using h0
    obtain ⟨mSub, hsubQ, qn, qd, hqAt, hqnD, hqdD⟩ := hRxRest.2.2
    have hldQn0 : loadVal mRest i64 (xPtr + 16#64) = some qn :=
      loadVal_of_memSub hsubQ (loadVal_cell64 (by framecalc using hqAt))
    have hldQd0 : loadVal mRest i64 (xPtr + 24#64) = some qd := by
      have h1 : loadVal mSub i64 (xPtr + 16#64 + 8#64) = some qd :=
        loadVal_cell64 (by framecalc using hqAt)
      rw [show xPtr + 16#64 + 8#64 = xPtr + 24#64 by rw [BitVec.add_assoc]; rfl] at h1
      exact loadVal_of_memSub hsubQ h1
    obtain ⟨w0, w1, hScells⟩ := hS
    obtain ⟨hok0, hst0⟩ := store_cell64 qn hScells
    obtain ⟨hok1, hst1⟩ := store_cell64 qd
      (by framecalc using hst0 : (cell64 (res + 8#64) w1 ⋆ cell64 res qn)
        (storeMem mS i64 res qn))
    have hEq0 : (Eq mS ⋆ Eq mRest) m := sep_iff.mpr ⟨mS, mRest, hu, hd, rfl, rfl⟩
    have hEq1 := storeMem_frame hEq0 hok0 qn
    have hEq2 := storeMem_frame hEq1 hok1 qd
    have hsubEq : ∀ {mX M : Mem 64}, (Eq mX ⋆ Eq mRest) M → memSub mRest M := fun h => by
      obtain ⟨_, _, hu0, _, _, rfl⟩ := sep_iff.mp h; rw [← hu0]; exact memSub_union_right
    wp_unfold; refine ⟨0#64, loadVal_of_memSub hSubRest hRxRest.2.1, ?_⟩
    fbranch hbad _h; · exact absurd rfl hbad
    refine ⟨L.fieldsPtr, loadVal_of_memSub hSubRest (caCtxFullAt_load_fields hRestClean),
      0#64, loadVal_of_memSub hSubRest hRxRest.1, 0#64, hldFk, ?_⟩
    fbranch hbad1 _h1; · exact absurd rfl hbad1
    refine ⟨qn, loadVal_of_memSub (hsubEq hEq0) hldQn0, storeOk_frame hEq0 hok0,
      qd, loadVal_of_memSub (hsubEq hEq1) hldQd0, storeOk_frame hEq1 hok1, ?_⟩
    obtain ⟨_, _, hu2, hd2, rfl, rfl⟩ := sep_iff.mp hEq2
    have hAt : BigRat.AtRat st res q (storeMem (storeMem mS i64 res qn) i64 (res + 8#64) qd) :=
      ⟨qn, qd, by framecalc using hst1, hqnD, hqdD⟩
    have hTot := sep_iff.mpr ⟨_, mRest, hu2, hd2, hAt, hRestClean⟩
    exact (hQ 1#64 q _ (Or.inr rfl)).1 rfl rfl (by framecalc using hTot)

theorem ca_get_acb_wp (Γ : Env)
    (hEval : Γ.Has "ca_eval_acb" caEvalAcbFullSpec) :
    ∀ xs m Q X, caGetAcbFullSpec xs m Q X → Func.wp Γ ca_get_acb.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, ca_get_acb, ca_get_acb_body]
  refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]; exact hPre

/-! ## 12–13. `ca_pi_wp` & `ca_log2_const_wp` -/

theorem ca_pi_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFindConst : Γ.Has "ca_ctx_ext_find_or_add_const" caCtxExtFindOrAddConstFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec) :
    ∀ xs m Q X, caPiFullSpec xs m Q X → Func.wp Γ ca_pi.body xs m Q X := by
  rintro ⟨ctx, res, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaFullSlot res ⋆ R)
    (by framecalc using hm)
  dsimp only [Func.wp, ca_pi, ca_pi_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaFullSlot res ⋆ R, har, by framecalc using hSpA, fun eslot m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaFullSlot res ⋆ R) m1 (by framecalc using hm1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hCtx1)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA (ar.bump 8) (region eslot 8 ⋆ CaFullSlot res ⋆ R) m1 (by framecalc using hm1)
    obtain ⟨mE, mRest1, rfl, hdE, hRegE, hRest1⟩ := sep_iff.mp
      (by framecalc using hCtx1 :
        (region eslot 8 ⋆ (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ CaFullSlot res ⋆ R)) m1)
    obtain ⟨w0, hw0⟩ := region8_to_cell64 hRegE
    have hm1' : (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ cell64 eslot w0 ⋆ (CaFullSlot res ⋆ R))
        (mE.union mRest1) := by
      have h0 := sep_iff.mpr ⟨mE, mRest1, rfl, hdE, hw0, hRest1⟩; framecalc using h0
    refine wp_call_spec hFindConst ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar.bump 8, cs, w0, CaFullSlot res ⋆ R, hst, har1, Or.inl rfl, hm1',
      fun rc cs1 idx m2 hrc hStep1 => ?_⟩
    dsimp only; refine ⟨fun h1 hExtIdx hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hldIdx : loadVal m2 i64 eslot = some (BitVec.ofNat 64 idx) :=
        loadVal_cell64 (by framecalc using hm2)
      obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_cell64 har1
        (by framecalc using hm2 :
          (CaCtxFullAt L ctx st _ cs1 ⋆ cell64 eslot (BitVec.ofNat 64 idx) ⋆
            (CaFullSlot res ⋆ R)) m2)
      refine ⟨BitVec.ofNat 64 idx, hldIdx, ?_⟩
      refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar2, cs1, R, hst, har2, by framecalc using hm2',
        fun rc2 st2 ar3 cs2 xr m3 hrc2 hStep2 _hExts2 => ?_⟩
      have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
        CaStep.trans ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hExt1 hExt2,
          hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩ hStep2
      dsimp only; refine ⟨fun h1' hxwf hsc hden hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        obtain ⟨e, heGet, heKind⟩ := hExtIdx
        have hidxLt : idx < cs1.exts.length := by
          apply Classical.byContradiction; intro h
          rw [List.getElem?_eq_none (by omega)] at heGet; cases heGet
        have hidx64 : idx < 2 ^ 64 := by
          have hwf1 := (caCtxFullAt_unpack (by framecalc using hm2 :
            (CaCtxFullAt L ctx st _ cs1 ⋆ _) m2)).1
          have := hwf1.2.1; have := hwf1.1.2.2.2.2.1; omega
        have hidxEq : (BitVec.ofNat 64 idx).toNat = idx := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64]
        obtain ⟨e1, e2, he1, he2, hkeq, _, _, _⟩ := hStep2.2.2.2.2.1.2.2.2.1 idx hidxLt
        have he1eq : e1 = e := Option.some.inj (he1.symm.trans heGet)
        have hdenC : caDen cs2.toRef xr = some (cPi, 0) := by
          have h0 := hden e2 (by rwa [hidxEq])
          rw [h0, hkeq, he1eq, heKind]; rfl
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxwf hsc hdenC hm3
      · subst h0'; wp_unfold
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl hm3
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_cell64 har1
          (by framecalc using hm2 :
            (CaCtxFullAt L ctx st _ cs ⋆ cell64 eslot w0 ⋆ (CaFullSlot res ⋆ R)) m2)
        have hStep0 : CaStep st st ar ar2 cs cs :=
          ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hExt1 hExt2,
            CaCtxState.Extends.refl cs, id, id⟩
        exact (hQ 0#64 st ar2 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hm2')
      · exact absurd rfl hbad0

theorem ca_log2_const_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFindConst : Γ.Has "ca_ctx_ext_find_or_add_const" caCtxExtFindOrAddConstFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec) :
    ∀ xs m Q X, caLog2ConstFullSpec xs m Q X → Func.wp Γ ca_log2_const.body xs m Q X := by
  rintro ⟨ctx, res, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaFullSlot res ⋆ R)
    (by framecalc using hm)
  dsimp only [Func.wp, ca_log2_const, ca_log2_const_body]
  wp_unfold
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, FA ⋆ CaFullSlot res ⋆ R, har, by framecalc using hSpA, fun eslot m1 hA => ?_⟩
  dsimp only
  rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
  · fbranch _h hbad
    · have hCtx1 := hReA ar (CaFullSlot res ⋆ R) m1 (by framecalc using hm1)
      exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
        (by framecalc using hCtx1)
    · exact absurd rfl hbad
  · fbranch hbad _h; · exact absurd hbad hne0
    have hCtx1 := hReA (ar.bump 8) (region eslot 8 ⋆ CaFullSlot res ⋆ R) m1 (by framecalc using hm1)
    obtain ⟨mE, mRest1, rfl, hdE, hRegE, hRest1⟩ := sep_iff.mp
      (by framecalc using hCtx1 :
        (region eslot 8 ⋆ (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ CaFullSlot res ⋆ R)) m1)
    obtain ⟨w0, hw0⟩ := region8_to_cell64 hRegE
    have hm1' : (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ cell64 eslot w0 ⋆ (CaFullSlot res ⋆ R))
        (mE.union mRest1) := by
      have h0 := sep_iff.mpr ⟨mE, mRest1, rfl, hdE, hw0, hRest1⟩; framecalc using h0
    refine wp_call_spec hFindConst ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar.bump 8, cs, w0, CaFullSlot res ⋆ R, hst, har1, Or.inr rfl, hm1',
      fun rc cs1 idx m2 hrc hStep1 => ?_⟩
    dsimp only; refine ⟨fun h1 hExtIdx hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
      have hldIdx : loadVal m2 i64 eslot = some (BitVec.ofNat 64 idx) :=
        loadVal_cell64 (by framecalc using hm2)
      obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_cell64 har1
        (by framecalc using hm2 :
          (CaCtxFullAt L ctx st _ cs1 ⋆ cell64 eslot (BitVec.ofNat 64 idx) ⋆
            (CaFullSlot res ⋆ R)) m2)
      refine ⟨BitVec.ofNat 64 idx, hldIdx, ?_⟩
      refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar2, cs1, R, hst, har2, by framecalc using hm2',
        fun rc2 st2 ar3 cs2 xr m3 hrc2 hStep2 _hExts2 => ?_⟩
      have hStepAll : CaStep st st2 ar ar3 cs cs2 :=
        CaStep.trans ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hExt1 hExt2,
          hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩ hStep2
      dsimp only; refine ⟨fun h1' hxwf hsc hden hm3 => ?_, fun h0' hm3 => ?_⟩
      · subst h1'; wp_unfold
        obtain ⟨e, heGet, heKind⟩ := hExtIdx
        have hidxLt : idx < cs1.exts.length := by
          apply Classical.byContradiction; intro h
          rw [List.getElem?_eq_none (by omega)] at heGet; cases heGet
        have hidx64 : idx < 2 ^ 64 := by
          have hwf1 := (caCtxFullAt_unpack (by framecalc using hm2 :
            (CaCtxFullAt L ctx st _ cs1 ⋆ _) m2)).1
          have := hwf1.2.1; have := hwf1.1.2.2.2.2.1; omega
        have hidxEq : (BitVec.ofNat 64 idx).toNat = idx := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64]
        obtain ⟨e1, e2, he1, he2, hkeq, _, _, _⟩ := hStep2.2.2.2.2.1.2.2.2.1 idx hidxLt
        have he1eq : e1 = e := Option.some.inj (he1.symm.trans heGet)
        have hdenC : caDen cs2.toRef xr = some (cLog2, 0) := by
          have h0 := hden e2 (by rwa [hidxEq])
          rw [h0, hkeq, he1eq, heKind]; rfl
        exact (hQ 1#64 st2 ar3 cs2 xr m3 (Or.inr rfl) hStepAll).1 rfl hxwf hsc hdenC hm3
      · subst h0'; wp_unfold
        exact (hQ 0#64 st2 ar3 cs2 (.rat 0) m3 (Or.inl rfl) hStepAll).2 rfl hm3
    · subst h0; fbranch _h0 hbad0
      · obtain ⟨ar2, har2, hExt2, hm2'⟩ := caCtxFullAt_retire_cell64 har1
          (by framecalc using hm2 :
            (CaCtxFullAt L ctx st _ cs ⋆ cell64 eslot w0 ⋆ (CaFullSlot res ⋆ R)) m2)
        have hStep0 : CaStep st st ar ar2 cs cs :=
          ⟨hst, PoolState.Extends.refl st, har2, ArenaState.Extends.trans hExt1 hExt2,
            CaCtxState.Extends.refl cs, id, id⟩
        exact (hQ 0#64 st ar2 cs (.rat 0) m2 (Or.inl rfl) hStep0).2 rfl (by framecalc using hm2')
      · exact absurd rfl hbad0

/-! ## 10–11. `ca_set_qqbar_wp` & `ca_i_wp` -/

theorem ca_set_qqbar_wp (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hFindQ : Γ.Has "ca_ctx_ext_find_or_add_qqbar" caCtxExtFindOrAddQqbarFullSpec)
    (hSetGen : Γ.Has "ca_set_ext_gen" caSetExtGenFullSpec) :
    ∀ xs m Q X, caSetQqbarFullSpec xs m Q X → Func.wp Γ ca_set_qqbar.body xs m Q X := by
  rintro ⟨ctx, res, qPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, P, z, R, hst, har, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨mQ, mRest, huQ, hdQ, ⟨enc, hlen2, hevP, hsepP, hQsep⟩, hRest⟩ := sep_iff.mp
    (by framecalc using hm : (QqbarQSepAt st qPtr P z ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ R)) m)
  obtain ⟨mZp, mAcb, huQp, hdQp, ⟨hPnorm, cPtr, hs, tail, hhsLen, htotLt, hDenL, hZp⟩, hAcb⟩ :=
    sep_iff.mp hQsep
  have hPlenLt : P.length < 2 ^ 58 := by omega
  have hPlenNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsubQ : memSub mQ m := by rw [← huQ]; exact memSub_union_left hdQ
  have hsubZp : memSub mZp m := memSub_trans (by rw [← huQp]; exact memSub_union_left hdQp) hsubQ
  have hldLen : loadVal m i64 (qPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_of_memSub hsubZp (loadVal_cell64 (by framecalc using hZp))
  dsimp only [Func.wp, ca_set_qqbar, ca_set_qqbar_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hbadLt hge2
  · exfalso; rw [hPlenNat, show (2 : BitVec 64).toNat = 2 from rfl] at hbadLt; omega
  · have hldP : loadVal m i64 ctx = some L.polyPtr := caCtxFullAt_load_poly (by framecalc using hm)
    have hldPool : loadVal m i64 L.polyPtr = some L.poolPtr :=
      caCtxFullAt_load_pool (by framecalc using hm)
    refine ⟨L.polyPtr, hldP, L.poolPtr, hldPool, BitVec.ofNat 64 P.length, hldLen, ?_⟩
    fbranch hdeg1 hdegGe2
    · have hlenEq2 : P.length = 2 := by
        have := congrArg BitVec.toNat hdeg1
        rw [hPlenNat, show (2 : BitVec 64).toNat = 2 from rfl] at this; exact this
      rcases P with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
      all_goals first | simp at hlenEq2 | skip
      rcases hs with _ | ⟨h0, _ | ⟨h1, _ | _⟩⟩
      all_goals first | simp at hhsLen | skip
      have hDen0 : BigInt.Denotes st h0 c0 := hDenL.1
      have hDen1 : BigInt.Denotes st h1 c1 := hDenL.2.1
      have hc1Ne : c1 ≠ 0 := by
        unfold zPolyIsNormal at hPnorm
        by_cases h : c1 = 0
        · subst h; simp only [zPolyNormalise, ↓reduceIte] at hPnorm
          split at hPnorm <;> cases hPnorm
        · exact h
      obtain ⟨ar1, har1, hExt1, hmH⟩ := caCtxFullAt_retire_slot har
        (by framecalc using hm :
          (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ (QqbarQSepAt st qPtr [c0, c1] z ⋆ R)) m)
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨st, CaCtxFullAt L ctx st ar1 cs ⋆ QqbarQSepAt st qPtr [c0, c1] z ⋆ R, hst,
        by framecalc using hmH, fun m1 hm1 => ?_⟩
      dsimp only
      obtain ⟨mQ1, mRest1, huQ1, hdQ1, ⟨enc1, _, _, _, hQsep1⟩, hRest1⟩ := sep_iff.mp
        (by framecalc using hm1 : (QqbarQSepAt st qPtr [c0, c1] z ⋆
          (CaCtxFullAt L ctx st ar1 cs ⋆ CaInitAt st res ⋆ R)) m1)
      obtain ⟨mZp1, mAcb1, huQp1, hdQp1,
          ⟨_, cPtr1, hs1, tail1, hhs1Len, _, hDenL1, hZp1⟩, _⟩ := sep_iff.mp hQsep1
      rcases hs1 with _ | ⟨h0', _ | ⟨h1', _ | _⟩⟩
      all_goals first | simp at hhs1Len | skip
      have hsubZp1 : memSub mZp1 m1 :=
        memSub_trans (m2 := mQ1) (by rw [← huQp1]; exact memSub_union_left hdQp1)
          (by rw [← huQ1]; exact memSub_union_left hdQ1)
      have hldCptr : loadVal m1 i64 qPtr = some cPtr1 :=
        loadVal_of_memSub hsubZp1 (loadVal_cell64 (by framecalc using hZp1))
      have hldH0 : loadVal m1 i64 (cPtr1 + 0#64 * 8#64) = some h0' := by
        have h0 := loadVal_array64 (i := 0) (by simp)
          (by framecalc using hZp1 : (array64 cPtr1 ([h0', h1'] ++ tail1) ⋆ _) mZp1)
        simpa using loadVal_of_memSub hsubZp1 h0
      obtain ⟨FP, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool (m := m1)
        (R := CaInitAt st res ⋆ QqbarQSepAt st qPtr [c0, c1] z ⋆ R) (by framecalc using hm1)
      wp_unfold; refine ⟨cPtr1, hldCptr, h0', hldH0, ?_⟩
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, c0, FP st ⋆ CaInitAt st res ⋆ QqbarQSepAt st qPtr [c0, c1] z ⋆ R, hst,
        hDenL1.1, by framecalc using hSpP, fun hNeg st1 m2 hst1 hExtSt1 hCase hm2 => ?_⟩
      dsimp only
      have hFail2 : (BiPool.At L.poolPtr st1 ⋆ FP st ⋆ CaInitAt st res ⋆
          QqbarQSepAt st qPtr [c0, c1] z ⋆ R) m2 → Q (0#64, ()) m2 := by
        intro hm2'
        have hFP' := sep_mono (P' := FP st1) (fun _ hx => hMonoP st st1 _ hExtSt1 hx)
          (by framecalc using hm2' : (FP st ⋆ _) m2)
        have hSl := sep_mono (P' := CaFullSlot res)
          (fun _ hx => caFullAt_to_caFullSlot (caInitAt_to_rat0 hx))
          (by framecalc using hFP' : (CaInitAt st res ⋆ _) m2)
        have hQq' := sep_mono (P' := QqbarQSepAt st1 qPtr [c0, c1] z)
          (fun _ hx => CaDeps.QqbarQSepAt.mono hExtSt1 hx)
          (by framecalc using hSl : (QqbarQSepAt st qPtr [c0, c1] z ⋆ _) m2)
        have hCtx2 := hReP st1 (CaFullSlot res ⋆ QqbarQSepAt st1 qPtr [c0, c1] z ⋆ R) m2
          (by framecalc using hQq')
        exact (hQ 0#64 st1 ar1 cs (.rat 0) m2 (Or.inl rfl) ⟨hst1, hExtSt1, har1, hExt1⟩
          (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).2 rfl (by framecalc using hCtx2)
      rcases hCase with rfl | hDenNeg
      · fbranch _h hbad
        · exact hFail2 (by framecalc using hm2)
        · exact absurd rfl hbad
      · fbranch hOom _h
        · exact hFail2 (by framecalc using hm2)
        · have hFP' := sep_mono (P' := FP st1) (fun _ hx => hMonoP st st1 _ hExtSt1 hx)
            (by framecalc using hm2 : (FP st ⋆ _) m2)
          have hQq' := sep_mono (P' := QqbarQSepAt st1 qPtr [c0, c1] z)
            (fun _ hx => CaDeps.QqbarQSepAt.mono hExtSt1 hx)
            (by framecalc using hFP' : (QqbarQSepAt st qPtr [c0, c1] z ⋆ _) m2)
          obtain ⟨mQ2, mRest2, huQ2, hdQ2, ⟨_, _, _, _, hQsep2⟩, _⟩ := sep_iff.mp
            (by framecalc using hQq' : (QqbarQSepAt st1 qPtr [c0, c1] z ⋆ _) m2)
          obtain ⟨mZp2, _, huQp2, hdQp2,
              ⟨_, cPtr2, hs2, tail2, hhs2Len, _, hDenL2, hZp2⟩, _⟩ := sep_iff.mp hQsep2
          rcases hs2 with _ | ⟨_, _ | ⟨h1'', _ | _⟩⟩
          all_goals first | simp at hhs2Len | skip
          have hsubZp2 : memSub mZp2 m2 :=
            memSub_trans (m2 := mQ2) (by rw [← huQp2]; exact memSub_union_left hdQp2)
              (by rw [← huQ2]; exact memSub_union_left hdQ2)
          have hldCptr2 : loadVal m2 i64 qPtr = some cPtr2 :=
            loadVal_of_memSub hsubZp2 (loadVal_cell64 (by framecalc using hZp2))
          have hldH1 : loadVal m2 i64 (cPtr2 + 8#64) = some h1'' := by
            have h1 := loadVal_array64 (i := 1) (by simp)
              (by framecalc using hZp2 : (array64 cPtr2 ([_, h1''] ++ tail2) ⋆ _) mZp2)
            simpa using loadVal_of_memSub hsubZp2 h1
          have hInitSlot := sep_mono
            (P' := cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
              region (res + 32#64) 112)
            (fun m0 hx => by
              have h0 := caInitAt_to_rat0 hx; dsimp only [CaFullAt] at h0
              have h1 := sep_mono (P' := BigRat.Slot (res + 16#64))
                (fun _ hb => bigRatAtRat_to_slot hb)
                (by framecalc using h0 : (BigRat.AtRat st (res + 16#64) 0 ⋆ _) m0)
              framecalc using h1)
            (by framecalc using hQq' : (CaInitAt st res ⋆ _) m2)
          wp_unfold; refine ⟨cPtr2, hldCptr2, h1'', hldH1, ?_⟩
          refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
          refine ⟨st1, -c0, c1,
            FP st1 ⋆ cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ region (res + 32#64) 112 ⋆
              QqbarQSepAt st1 qPtr [c0, c1] z ⋆ R,
            hst1, hDenNeg, hDenL2.2.1, by framecalc using hInitSlot,
            fun rc st2 m3 hrc hst2 hExtSt2 => ?_⟩
          dsimp only; refine ⟨fun h1r hzd hm3 => ?_, fun h0r hm3 => ?_⟩
          · subst h1r; wp_unfold
            have hm3' := hm3
            rw [bigRat_mkNorm_eq_ofRat_div (-c0) c1 hzd] at hm3'
            have hFP2 := sep_mono (P' := FP st2) (fun _ hx => hMonoP st1 st2 _ hExtSt2 hx)
              (by framecalc using hm3' : (FP st1 ⋆ _) m3)
            have hQq2 := sep_mono (P' := QqbarQSepAt st2 qPtr [c0, c1] z)
              (fun _ hx => CaDeps.QqbarQSepAt.mono hExtSt2 hx)
              (by framecalc using hFP2 : (QqbarQSepAt st1 qPtr [c0, c1] z ⋆ _) m3)
            have hCtx3 := hReP st2 (CaFullAt st2 res (.rat ((-c0 : Rat) / (c1 : Rat))) ⋆
                QqbarQSepAt st2 qPtr [c0, c1] z ⋆ R) m3
              (by dsimp only [CaFullAt, BigRat.AtRat]; framecalc using hQq2)
            have hdenEq : caDen cs.toRef (.rat ((-c0 : Rat) / (c1 : Rat))) = some z := by
              simp only [caDen, ca_linear_root_eq hc1Ne hevP]
            exact (hQ 1#64 st2 ar1 cs (.rat ((-c0 : Rat) / (c1 : Rat))) m3 (Or.inr rfl)
              ⟨hst2, PoolState.Extends.trans hExtSt1 hExtSt2, har1, hExt1⟩
              (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).1 rfl trivial
              (caFieldScale_zero hctxWf) hdenEq (by framecalc using hCtx3)
          · subst h0r; wp_unfold
            have hFP2 := sep_mono (P' := FP st2) (fun _ hx => hMonoP st1 st2 _ hExtSt2 hx)
              (by framecalc using hm3 : (FP st1 ⋆ _) m3)
            have hQq2 := sep_mono (P' := QqbarQSepAt st2 qPtr [c0, c1] z)
              (fun _ hx => CaDeps.QqbarQSepAt.mono hExtSt2 hx)
              (by framecalc using hFP2 : (QqbarQSepAt st1 qPtr [c0, c1] z ⋆ _) m3)
            have hSl3 := sep_mono (P' := CaFullSlot res)
              (fun m0 h0 => by
                have r0 := sep_mono (P' := region res 8) (fun _ h => cell64_to_region h)
                  (by framecalc using h0 : (cell64 res 0#64 ⋆ _) m0)
                have r1 := sep_mono (P' := region (res + 8#64) 8) (fun _ h => cell64_to_region h)
                  (by framecalc using r0 : (cell64 (res + 8#64) 0#64 ⋆ _) m0)
                have r2 := sep_mono (P' := region (res + 16#64) 16)
                  (fun _ h => bigRatSlot_to_region16 h)
                  (by framecalc using r1 : (BigRat.Slot (res + 16#64) ⋆ _) m0)
                have rm1 := region_merge_step (p := res) (a := 8) (b := 8) (m := m0) (by decide)
                  (by framecalc using r2)
                have rm2 := region_merge_step (p := res) (a := 16) (b := 16) (m := m0) (by decide)
                  (by framecalc using rm1)
                have rm3 := region_merge_step (p := res) (a := 32) (b := 112) (m := m0) (by decide)
                  (by framecalc using rm2)
                exact caHdrSlot_to_caFullSlot (by unfold CaHdrSlot; framecalc using rm3))
              (by framecalc using hQq2 :
                ((cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
                  region (res + 32#64) 112) ⋆ _) m3)
            have hCtx3 := hReP st2 (CaFullSlot res ⋆ QqbarQSepAt st2 qPtr [c0, c1] z ⋆ R) m3
              (by framecalc using hSl3)
            exact (hQ 0#64 st2 ar1 cs (.rat 0) m3 (Or.inl rfl)
              ⟨hst2, PoolState.Extends.trans hExtSt1 hExtSt2, har1, hExt1⟩
              (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).2 rfl (by framecalc using hCtx3)
    · obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m)
        (R := CaFullSlot res ⋆ QqbarQSepAt st qPtr P z ⋆ R) (by framecalc using hm)
      have hldAr : loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr :=
        caCtxFullAt_load_arena (by framecalc using hm)
      refine ⟨L.polyPtr, hldP, L.arenaPtr, hldAr, ?_⟩
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, FA ⋆ CaFullSlot res ⋆ QqbarQSepAt st qPtr P z ⋆ R, har,
        by framecalc using hSpA, fun eslot m1 hA => ?_⟩
      dsimp only
      rcases hA with ⟨rfl, hm1⟩ | ⟨_, hne0, _, har1, hExt1, hm1⟩
      · fbranch _h hbad
        · have hCtx1 := hReA ar (CaFullSlot res ⋆ QqbarQSepAt st qPtr P z ⋆ R) m1
            (by framecalc using hm1)
          exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl)
            ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar⟩
            (CaCtxState.Extends.refl cs) id (fun hc _ => hc)).2 rfl (by framecalc using hCtx1)
        · exact absurd rfl hbad
      · fbranch hbad _h; · exact absurd hbad hne0
        have hCtx1 := hReA (ar.bump 8)
          (region eslot 8 ⋆ CaFullSlot res ⋆ QqbarQSepAt st qPtr P z ⋆ R) m1
          (by framecalc using hm1)
        obtain ⟨mE, mRest1, rfl, hdE, hRegE, hRest1⟩ := sep_iff.mp
          (by framecalc using hCtx1 :
            (region eslot 8 ⋆
              (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ CaFullSlot res ⋆
                QqbarQSepAt st qPtr P z ⋆ R)) m1)
        obtain ⟨w0, hw0⟩ := region8_to_cell64 hRegE
        have hm1' : (CaCtxFullAt L ctx st (ar.bump 8) cs ⋆ cell64 eslot w0 ⋆
            QqbarQSepAt st qPtr P z ⋆ (CaFullSlot res ⋆ R)) (mE.union mRest1) := by
          have h0 := sep_iff.mpr ⟨mE, mRest1, rfl, hdE, hw0, hRest1⟩; framecalc using h0
        refine wp_call_spec hFindQ ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, ar.bump 8, cs, w0, P, z, CaFullSlot res ⋆ R, hst, har1, hm1',
          fun rc st1 ar2 cs1 idx m2 hrc hPoly1 hCsExt1 hLog1 hQuad1 => ?_⟩
        dsimp only; refine ⟨fun h1 hExtIdx hm2 => ?_, fun h0 hm2 => ?_⟩
        · subst h1; fbranch hbad1 _h1; · exact absurd hbad1 (by decide)
          have hldIdx : loadVal m2 i64 eslot = some (BitVec.ofNat 64 idx) :=
            loadVal_cell64 (by framecalc using hm2)
          obtain ⟨ar3, har3, hExt3, hm2'⟩ := caCtxFullAt_retire_cell64 hPoly1.2.2.1
            (by framecalc using hm2 :
              (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ cell64 eslot (BitVec.ofNat 64 idx) ⋆
                (CaFullSlot res ⋆ QqbarQSepAt st1 qPtr P z ⋆ R)) m2)
          wp_unfold; refine ⟨BitVec.ofNat 64 idx, hldIdx, ?_⟩
          refine wp_call_spec hSetGen ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st1, ar3, cs1, QqbarQSepAt st1 qPtr P z ⋆ R, hPoly1.1, har3,
            by framecalc using hm2', fun rc2 st2 ar4 cs2 xr m3 hrc2 hStep2 _hExts2 => ?_⟩
          have hPolyAll : CaPolyStep st st2 ar ar4 :=
            ⟨hStep2.1, PoolState.Extends.trans hPoly1.2.1 hStep2.2.1,
              hStep2.2.2.1, ArenaState.Extends.trans hExt1
                (ArenaState.Extends.trans hPoly1.2.2.2
                  (ArenaState.Extends.trans hExt3 hStep2.2.2.2.1))⟩
          have hCsAll : cs.Extends cs2 := CaCtxState.Extends.trans hCsExt1 hStep2.2.2.2.2.1
          have hLogAll : cs.LogNonzero → cs2.LogNonzero := fun hl =>
            hStep2.2.2.2.2.2.2 (hLog1 hl)
          have hQuadAll : cs.CanonQuad →
              ((P = [1, 0, 1] → z = (0, 1)) ∧
               (∀ d : Int, 0 < d → P = [-d, 0, 1] → z = (cSqrt (CReal.ofRat (d : Rat)), 0))) →
              cs2.CanonQuad := fun hq hp => hStep2.2.2.2.2.2.1 (hQuad1 hq hp)
          dsimp only; refine ⟨fun h1' hxwf hsc hden hm3 => ?_, fun h0' hm3 => ?_⟩
          · subst h1'; wp_unfold
            obtain ⟨e, heGet, heKind⟩ := hExtIdx
            have hidxLt : idx < cs1.exts.length := by
              apply Classical.byContradiction; intro h
              rw [List.getElem?_eq_none (by omega)] at heGet; cases heGet
            have hidx64 : idx < 2 ^ 64 := by
              have hwf1 := (caCtxFullAt_unpack (by framecalc using hm2 :
                (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ _) m2)).1
              have := hwf1.2.1; have := hwf1.1.2.2.2.2.1; omega
            have hidxEq : (BitVec.ofNat 64 idx).toNat = idx := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64]
            obtain ⟨e1, e2, he1, he2, hkeq, _, _, _⟩ := hStep2.2.2.2.2.1.2.2.2.1 idx hidxLt
            have he1eq : e1 = e := Option.some.inj (he1.symm.trans heGet)
            have hdenZ : caDen cs2.toRef xr = some z := by
              have h0 := hden e2 (by rwa [hidxEq])
              rw [h0, hkeq, he1eq, heKind]; rfl
            have hQq3 := sep_mono (P' := QqbarQSepAt st2 qPtr P z)
              (fun _ hx => CaDeps.QqbarQSepAt.mono hStep2.2.1 hx)
              (by framecalc using hm3 : (QqbarQSepAt st1 qPtr P z ⋆ _) m3)
            exact (hQ 1#64 st2 ar4 cs2 xr m3 (Or.inr rfl) hPolyAll hCsAll hLogAll hQuadAll).1
              rfl hxwf hsc hdenZ (by framecalc using hQq3)
          · subst h0'; wp_unfold
            have hQq3 := sep_mono (P' := QqbarQSepAt st2 qPtr P z)
              (fun _ hx => CaDeps.QqbarQSepAt.mono hStep2.2.1 hx)
              (by framecalc using hm3 : (QqbarQSepAt st1 qPtr P z ⋆ _) m3)
            exact (hQ 0#64 st2 ar4 cs2 (.rat 0) m3 (Or.inl rfl) hPolyAll hCsAll hLogAll hQuadAll).2
              rfl (by framecalc using hQq3)
        · subst h0; fbranch _h0 hbad0
          · obtain ⟨ar3, har3, hExt3, hm2'⟩ := caCtxFullAt_retire_cell64 hPoly1.2.2.1
              (by framecalc using hm2 :
                (CaCtxFullAt L ctx st1 ar2 cs1 ⋆ cell64 eslot w0 ⋆
                  (CaFullSlot res ⋆ QqbarQSepAt st1 qPtr P z ⋆ R)) m2)
            exact (hQ 0#64 st1 ar3 cs1 (.rat 0) m2 (Or.inl rfl)
              ⟨hPoly1.1, hPoly1.2.1, har3, ArenaState.Extends.trans hExt1
                (ArenaState.Extends.trans hPoly1.2.2.2 hExt3)⟩
              hCsExt1 hLog1 hQuad1).2 rfl (by framecalc using hm2')
          · exact absurd rfl hbad0

private def caArenaRollbackInv (L : CaCtxLayout) (ar : ArenaState) (res : BitVec 64)
    (FA R : Mem 64 → Prop) : Cont [] := fun _ ml =>
  ∃ (arF : ArenaState) (dDead : BitVec 64 → Prop),
    arF.Wf ∧ arF.bufPtr = ar.bufPtr ∧ arF.cap = ar.cap ∧ ar.top ≤ arF.top ∧
    (∀ k, (dDead k ∨ arF.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF.top - ar.top) k) ∧
    (FlintArenaAt L.arenaPtr arF ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆ FA ⋆
      CaFullSlot res ⋆ R) ml

private theorem region104_to_qi_parts {qi : BitVec 64} {m0 : Mem 64} (hr : region qi 104 m0) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 qi w0 ⋆ cell64 (qi + 8#64) w1 ⋆ cell64 (qi + 16#64) w2 ⋆
       AcbSlot (qi + 24#64)) m0 := by
  rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)] at hr
  obtain ⟨mA, mB, rfl, hd, hA, hB⟩ := sep_iff.mp hr
  obtain ⟨ws, hlen, harr⟩ := region_to_array64C 3 qi (by decide) hA
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩
  all_goals first | simp at hlen | skip
  simp only [array64] at harr
  have hArb : ∀ q : BitVec 64, ∀ ma : Mem 64, region q 40 ma → ArbSlot q ma := by
    intro q ma hra
    obtain ⟨wa, hla, hara⟩ := region_to_array64C 5 q (by decide) hra
    rcases wa with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩
    all_goals first | simp at hla | skip
    simp only [array64] at hara
    have h0 : ((cell64 q a0 ⋆ cell64 (q + 8#64) a1 ⋆ cell64 (q + 16#64) a2) ⋆
        (cell64 (q + 24#64) a3 ⋆ cell64 (q + 24#64 + 8#64) a4)) ma := by
      rw [show q + 24#64 + 8#64 = q + 32#64 by rw [BitVec.add_assoc]; rfl]
      framecalc using hara
    obtain ⟨m1a, m2a, rfl, hda, h1a, h2a⟩ := sep_iff.mp h0
    exact sep_iff.mpr ⟨m1a, m2a, rfl, hda, ⟨a0, a1, a2, h1a⟩, ⟨a3, a4, h2a⟩⟩
  have hAcb : AcbSlot (qi + 24#64) mB := by
    rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hB
    obtain ⟨mr, mi, rfl, hri, hmr, hmi⟩ := sep_iff.mp hB
    exact sep_iff.mpr ⟨mr, mi, rfl, hri, hArb _ _ hmr, hArb _ _ hmi⟩
  have h0 := sep_iff.mpr ⟨mA, mB, rfl, hd, harr, hAcb⟩
  exact ⟨w0, w1, w2, by framecalc using h0⟩

private theorem ca_split_qi_cs {qi csPtr : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region qi 104 ⋆ (region csPtr 24 ⋆ F)) m) :
    ∃ q0 q1 q2 c0 c1 c2 : BitVec 64,
      (cell64 csPtr c0 ⋆ cell64 (csPtr + 8#64) c1 ⋆ cell64 (csPtr + 16#64) c2 ⋆
       cell64 qi q0 ⋆ cell64 (qi + 8#64) q1 ⋆ cell64 (qi + 16#64) q2 ⋆
       AcbSlot (qi + 24#64) ⋆ F) m := by
  obtain ⟨mQ0, mRestQ, huQ0, hdQ0, hRegQ0, hRestQ⟩ := sep_iff.mp hm
  obtain ⟨q0, q1, q2, hQcells⟩ := region104_to_qi_parts hRegQ0
  obtain ⟨mC0, mRestC, huC0, hdC0, hRegC0, hRestC⟩ := sep_iff.mp hRestQ
  obtain ⟨wsC, hlenC, harrC⟩ := region_to_array64C 3 csPtr (by decide) hRegC0
  rcases wsC with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩⟩
  all_goals first | simp at hlenC | skip
  simp only [array64] at harrC
  have h0 := sep_iff.mpr ⟨mQ0, mRestQ, huQ0, hdQ0, hQcells,
    sep_iff.mpr ⟨mC0, mRestC, huC0, hdC0, harrC, hRestC⟩⟩
  exact ⟨q0, q1, q2, c0, c1, c2, by framecalc using h0⟩

private theorem ca_split_two_reg8 {fslot eslot : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region fslot 8 ⋆ (region eslot 8 ⋆ F)) m) :
    ∃ wf0 we0 : BitVec 64, (cell64 fslot wf0 ⋆ cell64 eslot we0 ⋆ F) m := by
  obtain ⟨mF0, mR0, huF0, hdF0, hRegF0, hR0⟩ := sep_iff.mp hm
  obtain ⟨wf0, hwf0⟩ := region8_to_cell64 hRegF0
  obtain ⟨mE0, mR1, huE0, hdE0, hRegE0, hR1⟩ := sep_iff.mp hR0
  obtain ⟨we0, hwe0⟩ := region8_to_cell64 hRegE0
  have h0 := sep_iff.mpr ⟨mF0, mR0, huF0, hdF0, hwf0,
    sep_iff.mpr ⟨mE0, mR1, huE0, hdE0, hwe0, hR1⟩⟩
  exact ⟨wf0, we0, by framecalc using h0⟩

private theorem ca_split_reg16_nf {csPtr res : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region csPtr 16 ⋆ (FmpqPolyEmptySlot (res + 32#64) ⋆ F)) m) :
    ∃ c0 c1 cp0 hd0 : BitVec 64,
      (cell64 csPtr c0 ⋆ cell64 (csPtr + 8#64) c1 ⋆
       cell64 (res + 32#64) cp0 ⋆ cell64 (res + 40#64) hd0 ⋆
       cell64 (res + 48#64) 0#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F) m := by
  obtain ⟨mCs, mRest5, huCs, hdCs, hRegCs, hRest5⟩ := sep_iff.mp hm
  obtain ⟨wsC, hlenC, harrC⟩ := region_to_array64C 2 csPtr (by decide) hRegCs
  rcases wsC with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩
  all_goals first | simp at hlenC | skip
  simp only [array64] at harrC
  obtain ⟨mNf, mRest5b, huNf, hdNf, ⟨cp0, hd0, hNf4⟩, hRest5b⟩ := sep_iff.mp hRest5
  have h0 := sep_iff.mpr ⟨mCs, mRest5, huCs, hdCs, harrC,
    sep_iff.mpr ⟨mNf, mRest5b, huNf, hdNf, hNf4, hRest5b⟩⟩
  exact ⟨c0, c1, cp0, hd0, by framecalc using h0⟩

theorem ca_i_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hOnei : Γ.Has "acb_onei" acbOneiSpec)
    (hSetQ : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec) :
    ∀ xs m Q X, caIFullSpec xs m Q X → Func.wp Γ ca_i.body xs m Q X := by
  rintro ⟨ctx, res, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaFullSlot res ⋆ R)
    (by framecalc using hm)
  have hldP : loadVal m i64 ctx = some L.polyPtr := caCtxFullAt_load_poly (by framecalc using hm)
  have hldAr : loadVal m i64 (L.polyPtr + 8#64) = some L.arenaPtr :=
    caCtxFullAt_load_arena (by framecalc using hm)
  have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hSpA; framecalc using hSpA)
  dsimp only [Func.wp, ca_i, ca_i_body]
  wp_unfold; refine ⟨L.polyPtr, hldP, L.arenaPtr, hldAr, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
  have hEnter := arena_enter_frame (by framecalc using hSpA :
    (FlintArenaAt L.arenaPtr ar ⋆ (FA ⋆ CaFullSlot res ⋆ R)) m)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ CaFullSlot res ⋆ R,
    ArenaState.Wf.clearRetired har, by framecalc using hEnter, fun qi m1 hA1 => ?_⟩
  dsimp only
  rcases hA1 with ⟨rfl, hm1⟩ | ⟨hqiEq, hqiNe, hle1, har1, hExt1, hm1⟩
  · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ CaFullSlot res ⋆ R,
      ArenaState.Wf.clearRetired har, by framecalc using hm1, fun csPtr m2 hA2 => ?_⟩
    dsimp only
    refine wp_join_group (caArenaRollbackInv L ar res FA R)
      (fun _ _ ml ⟨arF, dDead, harF, hbuf, hcap, htop, hcov, hml⟩ => by
        obtain ⟨hokT, hm3⟩ := arena_release_frame (ar0 := ar) (dDead := dDead)
          (R := FA ⋆ CaFullSlot res ⋆ R) (m := ml) harF hbuf hcap htop hcov (by framecalc using hml)
        wp_unfold; refine ⟨hokT, ?_⟩
        have hCtx3 := hReA ar (CaFullSlot res ⋆ R)
          (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hm3)
        exact (hQ 0#64 st ar cs (.rat 0) _ (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
          (by framecalc using hCtx3)) ?_
    intro J hJ
    rcases hA2 with ⟨rfl, hm2⟩ | ⟨hcsEq, hcsNe, hle2, har2, hExt2, hm2⟩
    · fbranch _h hbad
      · exact hJ () m2 ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired har,
          rfl, rfl, Nat.le_refl _, fun k => by simp [ArenaState.clearRetired, inRange],
          by rw [memDom_empty]; framecalc using hm2⟩
      · exact absurd rfl hbad
    · fbranch _h hbad
      · dsimp only [ArenaState.clearRetired] at hcsEq
        have hDead : (MemDom (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) 24) ⋆
            FlintArenaAt L.arenaPtr (ar.clearRetired.bump 24) ⋆ MemDom ar.retired ⋆
            FA ⋆ CaFullSlot res ⋆ R) m2 := by
          rw [← region_eq_memDom (by decide), ← hcsEq]; framecalc using hm2
        exact hJ () m2 ⟨ar.clearRetired.bump 24,
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) 24, har2, rfl, rfl,
          by simp [ArenaState.clearRetired, ArenaState.bump],
          fun k => by simp [ArenaState.clearRetired, ArenaState.bump],
          by framecalc using hDead⟩
      · exact absurd rfl hbad
  · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.clearRetired.bump 104, region qi 104 ⋆ MemDom ar.retired ⋆ FA ⋆
      CaFullSlot res ⋆ R, har1, by framecalc using hm1, fun csPtr m2 hA2 => ?_⟩
    dsimp only
    refine wp_join_group (caArenaRollbackInv L ar res FA R)
      (fun _ _ ml ⟨arF, dDead, harF, hbuf, hcap, htop, hcov, hml⟩ => by
        obtain ⟨hokT, hm3⟩ := arena_release_frame (ar0 := ar) (dDead := dDead)
          (R := FA ⋆ CaFullSlot res ⋆ R) (m := ml) harF hbuf hcap htop hcov (by framecalc using hml)
        wp_unfold; refine ⟨hokT, ?_⟩
        have hCtx3 := hReA ar (CaFullSlot res ⋆ R)
          (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hm3)
        exact (hQ 0#64 st ar cs (.rat 0) _ (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
          (by framecalc using hCtx3)) ?_
    intro J hJ
    rcases hA2 with ⟨rfl, hm2⟩ | ⟨hcsEq, hcsNe, hle2, har2, hExt2, hm2⟩
    · fbranch hbad _h; · exact absurd hbad hqiNe
      fbranch _h1 hbad1
      · dsimp only [ArenaState.clearRetired] at hqiEq
        have hDead : (MemDom (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) 104) ⋆
            FlintArenaAt L.arenaPtr (ar.clearRetired.bump 104) ⋆ MemDom ar.retired ⋆
            FA ⋆ CaFullSlot res ⋆ R) m2 := by
          rw [← region_eq_memDom (by decide), ← hqiEq]; framecalc using hm2
        exact hJ () m2 ⟨ar.clearRetired.bump 104,
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) 104, har1, rfl, rfl,
          by simp [ArenaState.clearRetired, ArenaState.bump],
          fun k => by simp [ArenaState.clearRetired, ArenaState.bump],
          by framecalc using hDead⟩
      · exact absurd rfl hbad1
    · fbranch hbad1 _h1; · exact absurd hbad1 hqiNe
      fbranch hbad2 _h2; · exact absurd hbad2 hcsNe
      have har2' : ((ar.bump 104).bump 24).Wf := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := har2
        dsimp only [ArenaState.clearRetired, ArenaState.bump] at h1 h2 h3 h4 h5 ⊢
        exact ⟨h1, h2, h3, h4, h5⟩
      have hExtAr2' : ar.Extends ((ar.bump 104).bump 24) :=
        ArenaState.Extends.trans (ArenaState.Extends.bump ar 104)
          (ArenaState.Extends.bump (ar.bump 104) 24)
      have hm2Ar : (FlintArenaAt L.arenaPtr ((ar.bump 104).bump 24) ⋆ region qi 104 ⋆
          region csPtr 24 ⋆ FA ⋆ CaFullSlot res ⋆ R) m2 := by
        unfold FlintArenaAt at hm2 ⊢
        dsimp only [ArenaState.clearRetired, ArenaState.bump] at hm2 ⊢
        rw [memDom_empty] at hm2; framecalc using hm2
      obtain ⟨q0, q1, q2, c0, c1, c2, hReady⟩ := ca_split_qi_cs
        (by framecalc using hm2Ar : (region qi 104 ⋆ (region csPtr 24 ⋆
          (FlintArenaAt L.arenaPtr ((ar.bump 104).bump 24) ⋆ FA ⋆ CaFullSlot res ⋆ R))) m2)
      clear hm2 hm2Ar hJ J
      sym =>
        fsteps
        ftactic =>
          refine wp_call_spec hOnei ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cell64 csPtr 3#64 ⋆ cell64 (csPtr + 8#64) 1#64 ⋆
            cell64 (csPtr + 16#64) 3#64 ⋆ cell64 qi csPtr ⋆ cell64 (qi + 8#64) 3#64 ⋆
            cell64 (qi + 16#64) 3#64 ⋆ FlintArenaAt L.arenaPtr ((ar.bump 104).bump 24) ⋆ FA ⋆
            CaFullSlot res ⋆ R, hst, by framecalc, fun m3 hm3 => ?_⟩
          dsimp only
          have hQqI : (QqbarQSepAt st qi [1, 0, 1] (0, 1) ⋆
              (FlintArenaAt L.arenaPtr ((ar.bump 104).bump 24) ⋆ FA ⋆ CaFullSlot res ⋆ R)) m3 := by
            have hZpI : ((cell64 qi csPtr ⋆ cell64 (qi + 8#64) 3#64 ⋆ cell64 (qi + 16#64) 3#64 ⋆
                array64 csPtr ([3#64, 1#64, 3#64] ++ [])) ⋆
                (AcbAt st (qi + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1)) ⋆
                 FlintArenaAt L.arenaPtr ((ar.bump 104).bump 24) ⋆ FA ⋆
                 CaFullSlot res ⋆ R)) m3 := by
              simp only [List.append_nil, array64]; framecalc using hm3
            have hZpAt := sep_mono (P' := FmpzPolyAt st qi [1, 0, 1])
              (fun _ h => ⟨by simp [zPolyIsNormal, zPolyNormalise], csPtr, [3#64, 1#64, 3#64],
                [], rfl, by decide,
                ⟨BigInt.Denotes.one st, BigInt.Denotes.zero st, BigInt.Denotes.one st, trivial⟩,
                h⟩) hZpI
            have hEvI : evalZPolyC [1, 0, 1] (0, 1) = (0, 0) := by
              simp only [evalZPolyC, CComplex.cAdd, CComplex.cMul,
                show ((1 : Int) : Rat) = 1 from rfl, show ((0 : Int) : Rat) = 0 from rfl,
                CReal.ofRat_one, CReal.ofRat_zero]
              apply Prod.ext <;> grind
            have hSepI : CaQqbarQSep [1, 0, 1] (0, 1)
                (.ball (RatBall.point 0), .ball (RatBall.point 1)) := by
              have h0s : (0 : Rat) - 0 = 0 := by grind
              have h0a : (0 : Rat) + 0 = 0 := by grind
              have h1s : (1 : Rat) - 0 = 1 := by grind
              have h1a : (1 : Rat) + 0 = 1 := by grind
              refine ⟨⟨by simp only [ArbVal.contains, RatBall.point, CReal.inBall, h0s, h0a,
                  CReal.ofRat_zero]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩,
                by simp only [ArbVal.contains, RatBall.point, CReal.inBall, h1s, h1a,
                  CReal.ofRat_one]; exact ⟨CReal.le_refl _, CReal.le_refl _⟩⟩, fun w hw _ => ?_⟩
              have hw1 : w.1 = 0 := by
                have := hw.1; simp only [ArbVal.contains, RatBall.point, CReal.inBall, h0s, h0a,
                  CReal.ofRat_zero] at this; exact CReal.le_antisymm this.2 this.1
              have hw2 : w.2 = 1 := by
                have := hw.2; simp only [ArbVal.contains, RatBall.point, CReal.inBall, h1s, h1a,
                  CReal.ofRat_one] at this; exact CReal.le_antisymm this.2 this.1
              exact Prod.ext hw1 hw2
            have hPair : ((FmpzPolyAt st qi [1, 0, 1] ⋆
                AcbAt st (qi + 24#64) (.ball (RatBall.point 0), .ball (RatBall.point 1))) ⋆
                (FlintArenaAt L.arenaPtr ((ar.bump 104).bump 24) ⋆ FA ⋆
                 CaFullSlot res ⋆ R)) m3 := by
              framecalc using hZpAt
            exact sep_mono (P' := QqbarQSepAt st qi [1, 0, 1] (0, 1))
              (fun _ h => ⟨_, by decide, hEvI, hSepI, h⟩) hPair
          have hCtx3 := hReA ((ar.bump 104).bump 24)
            (CaFullSlot res ⋆ QqbarQSepAt st qi [1, 0, 1] (0, 1) ⋆ R) m3 (by framecalc using hQqI)
          refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, (ar.bump 104).bump 24, cs, [1, 0, 1], (0, 1), R, hst, har2',
            by framecalc using hCtx3, fun rc st2 ar3 cs2 xr m4 hrc hPoly2 hCs2 hLog2 hQuad2 => ?_⟩
          have hQuadPres : cs.CanonQuad → cs2.CanonQuad := fun hq =>
            hQuad2 hq ⟨fun _ => rfl, fun d hd hEq => by have := (List.cons.inj hEq).1; omega⟩
          dsimp only; refine ⟨fun h1 hxwf hsc hden hm4 => ?_, fun h0 hm4 => ?_⟩
          · subst h1; wp_unfold
            obtain ⟨ar4, har4, hExt4, hm4'⟩ := caCtxFullAt_retire_qqbarQSep hPoly2.2.2.1
              (by framecalc using hm4 :
                (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ QqbarQSepAt st2 qi [1, 0, 1] (0, 1) ⋆
                  (CaFullAt st2 res xr ⋆ R)) m4)
            have hStepAll : CaStep st st2 ar ar4 cs cs2 :=
              ⟨hPoly2.1, hPoly2.2.1, har4,
                ArenaState.Extends.trans hExtAr2' (ArenaState.Extends.trans hPoly2.2.2.2 hExt4),
                hCs2, hQuadPres, hLog2⟩
            exact (hQ 1#64 st2 ar4 cs2 xr m4 (Or.inr rfl) hStepAll).1 rfl hxwf hsc hden
              (by framecalc using hm4')
          · subst h0; wp_unfold
            obtain ⟨ar4, har4, hExt4, hm4'⟩ := caCtxFullAt_retire_qqbarQSep hPoly2.2.2.1
              (by framecalc using hm4 :
                (CaCtxFullAt L ctx st2 ar3 cs2 ⋆ QqbarQSepAt st2 qi [1, 0, 1] (0, 1) ⋆
                  (CaFullSlot res ⋆ R)) m4)
            have hStepAll : CaStep st st2 ar ar4 cs cs2 :=
              ⟨hPoly2.1, hPoly2.2.1, har4,
                ArenaState.Extends.trans hExtAr2' (ArenaState.Extends.trans hPoly2.2.2.2 hExt4),
                hCs2, hQuadPres, hLog2⟩
            exact (hQ 0#64 st2 ar4 cs2 (.rat 0) m4 (Or.inl rfl) hStepAll).2 rfl
              (by framecalc using hm4')

/-! ## 9. `ca_set_ext_gen_wp` -/

private theorem ca_init_to_nf_parts {st st1 : PoolState} {res : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st1) (hm : (CaInitAt st res ⋆ F) m) :
    (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
     FmpqPolyEmptySlot (res + 32#64) ⋆ region (res + 64#64) 80 ⋆ F) m := by
  have h1 := sep_mono
    (P' := cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      FmpqPolyEmptySlot (res + 32#64) ⋆ region (res + 64#64) 80)
    (fun m0 hx => by
      unfold CaInitAt at hx
      have h0 := sep_mono (P' := BigRat.Slot (res + 16#64))
        (fun _ hb => bigRatAtRat_to_slot (BigRat.AtRat.mono hExt hb))
        (by framecalc using hx : (BigRat.AtRat st (res + 16#64) 0 ⋆ _) m0)
      have ha : (array64 (res + 64#64)
          [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64] ⋆
          (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
           FmpqPolyEmptySlot (res + 32#64))) m0 := by
        simp only [array64]; framecalc using h0
      have hr := sep_mono (P' := region (res + 64#64) 80)
        (fun _ h => array64_to_region (by decide) h) ha
      framecalc using hr) hm
  framecalc using h1

private theorem ca_nf_empty_to_fullSlot {res w0 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 res w0 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      FmpqPolyEmptySlot (res + 32#64) ⋆ region (res + 64#64) 80) ⋆ F) m) :
    (CaFullSlot res ⋆ F) m :=
  sep_mono (P' := CaFullSlot res)
    (fun m0 hx => by
      have h1 := sep_mono (P' := FmpqPolySlot (res + 32#64))
        (fun _ ⟨cp, hd, hf⟩ => ⟨0, cp, hd, 0, [], Nat.le_refl 0, rfl, by decide,
          by simp only [array64]; framecalc using hf⟩)
        (by framecalc using hx : (FmpqPolyEmptySlot (res + 32#64) ⋆ _) m0)
      exact ca_nf_slot_to_fullSlot (by framecalc using h1)) hm

private theorem ca_store_nf_x {st1 : PoolState} {csPtr res c0 c1 cp0 hd0 : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 csPtr c0 ⋆ cell64 (csPtr + 8#64) c1 ⋆
      cell64 (res + 32#64) cp0 ⋆ cell64 (res + 40#64) hd0 ⋆
      cell64 (res + 48#64) 0#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F) m) :
    let m1 := storeMem m i64 (csPtr + 0#64 * 8#64) 1#64
    let m2 := storeMem m1 i64 (csPtr + 1#64 * 8#64) 3#64
    let m3 := storeMem m2 i64 (res + 32#64) csPtr
    let m4 := storeMem m3 i64 (res + 40#64) 3#64
    let m5 := storeMem m4 i64 (res + 48#64) 2#64
    let m6 := storeMem m5 i64 (res + 56#64) 2#64
    storeOk m i64 (csPtr + 0#64 * 8#64) ∧ storeOk m1 i64 (csPtr + 1#64 * 8#64) ∧
    storeOk m2 i64 (res + 32#64) ∧ storeOk m3 i64 (res + 40#64) ∧
    storeOk m4 i64 (res + 48#64) ∧ storeOk m5 i64 (res + 56#64) ∧
    (FmpqPolyAt st1 (res + 32#64) [0, 1] ⋆ F) m6 := by
  have hc0 : csPtr + 0#64 * 8#64 = csPtr := by simp
  have hc1 : csPtr + 1#64 * 8#64 = csPtr + 8#64 := by simp
  dsimp only; rw [hc0, hc1]
  obtain ⟨h1, hm1⟩ := store_cell64 1#64 (by framecalc using hm :
    (cell64 csPtr c0 ⋆ (cell64 (csPtr + 8#64) c1 ⋆ cell64 (res + 32#64) cp0 ⋆
      cell64 (res + 40#64) hd0 ⋆ cell64 (res + 48#64) 0#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F)) m)
  obtain ⟨h2, hm2⟩ := store_cell64 3#64 (by framecalc using hm1 :
    (cell64 (csPtr + 8#64) c1 ⋆ (cell64 csPtr 1#64 ⋆ cell64 (res + 32#64) cp0 ⋆
      cell64 (res + 40#64) hd0 ⋆ cell64 (res + 48#64) 0#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F))
    (storeMem m i64 csPtr 1#64))
  obtain ⟨h3, hm3⟩ := store_cell64 csPtr (by framecalc using hm2 :
    (cell64 (res + 32#64) cp0 ⋆ (cell64 csPtr 1#64 ⋆ cell64 (csPtr + 8#64) 3#64 ⋆
      cell64 (res + 40#64) hd0 ⋆ cell64 (res + 48#64) 0#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F))
    (storeMem (storeMem m i64 csPtr 1#64) i64 (csPtr + 8#64) 3#64))
  obtain ⟨h4, hm4⟩ := store_cell64 3#64 (by framecalc using hm3 :
    (cell64 (res + 40#64) hd0 ⋆ (cell64 csPtr 1#64 ⋆ cell64 (csPtr + 8#64) 3#64 ⋆
      cell64 (res + 32#64) csPtr ⋆ cell64 (res + 48#64) 0#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F))
    (storeMem (storeMem (storeMem m i64 csPtr 1#64) i64 (csPtr + 8#64) 3#64) i64 (res + 32#64)
      csPtr))
  obtain ⟨h5, hm5⟩ := store_cell64 2#64 (by framecalc using hm4 :
    (cell64 (res + 48#64) 0#64 ⋆ (cell64 csPtr 1#64 ⋆ cell64 (csPtr + 8#64) 3#64 ⋆
      cell64 (res + 32#64) csPtr ⋆ cell64 (res + 40#64) 3#64 ⋆ cell64 (res + 56#64) 0#64 ⋆ F))
    (storeMem (storeMem (storeMem (storeMem m i64 csPtr 1#64) i64 (csPtr + 8#64) 3#64) i64
      (res + 32#64) csPtr) i64 (res + 40#64) 3#64))
  obtain ⟨h6, hm6⟩ := store_cell64 2#64 (by framecalc using hm5 :
    (cell64 (res + 56#64) 0#64 ⋆ (cell64 csPtr 1#64 ⋆ cell64 (csPtr + 8#64) 3#64 ⋆
      cell64 (res + 32#64) csPtr ⋆ cell64 (res + 40#64) 3#64 ⋆ cell64 (res + 48#64) 2#64 ⋆ F))
    (storeMem (storeMem (storeMem (storeMem (storeMem m i64 csPtr 1#64) i64 (csPtr + 8#64) 3#64)
      i64 (res + 32#64) csPtr) i64 (res + 40#64) 3#64) i64 (res + 48#64) 2#64))
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  have ha1 : res + 32#64 + 8#64 = res + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : res + 32#64 + 16#64 = res + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : res + 32#64 + 24#64 = res + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hraw : ((cell64 (res + 32#64) csPtr ⋆ cell64 (res + 32#64 + 8#64) 3#64 ⋆
      cell64 (res + 32#64 + 16#64) 2#64 ⋆ cell64 (res + 32#64 + 24#64) 2#64 ⋆
      array64 csPtr ([1#64, 3#64] ++ [])) ⋆ F)
      (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m i64 csPtr 1#64) i64
        (csPtr + 8#64) 3#64) i64 (res + 32#64) csPtr) i64 (res + 40#64) 3#64) i64
        (res + 48#64) 2#64) i64 (res + 56#64) 2#64) := by
    rw [ha1, ha2, ha3]; simp only [List.append_nil, array64]; framecalc using hm6
  have hqp : [0, 1] = qPolyOfZPoly [0, 1] 1 := by
    have h0 : ((0 : Int) : Rat) / ((1 : Nat) : Rat) = 0 := by
      rw [show ((0 : Int) : Rat) = 0 from rfl, show ((1 : Nat) : Rat) = 1 from rfl]; grind
    have h1 : ((1 : Int) : Rat) / ((1 : Nat) : Rat) = 1 := by
      rw [show ((1 : Int) : Rat) = 1 from rfl, show ((1 : Nat) : Rat) = 1 from rfl]; grind
    simp only [qPolyOfZPoly, qPolyNormalise, List.map, h0, h1]
    decide
  exact sep_mono (P' := FmpqPolyAt st1 (res + 32#64) [0, 1])
    (fun _ h => ⟨[0, 1], 1, by decide, by simp [zPolyIsNormal, zPolyNormalise],
      (fun h0 => by cases h0), (fun _ => by simp), hqp,
      csPtr, 3#64, [1#64, 3#64], [], by decide, rfl, by decide,
      ⟨BigInt.Denotes.zero st1, BigInt.Denotes.one st1, trivial⟩,
      BigInt.Denotes.one st1, h⟩) hraw

private theorem ca_init_to_mq_parts {st st1 : PoolState} {res : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st1) (hm : (CaInitAt st res ⋆ F) m) :
    (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
     region (res + 32#64) 32 ⋆ cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
     cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 96#64) 0#64 ⋆
     cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆
     cell64 (res + 128#64) 0#64 ⋆ cell64 (res + 136#64) 0#64 ⋆ F) m := by
  have h1 := sep_mono
    (P' := cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      region (res + 32#64) 32 ⋆ cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
      cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 96#64) 0#64 ⋆
      cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆
      cell64 (res + 128#64) 0#64 ⋆ cell64 (res + 136#64) 0#64)
    (fun m0 hx => by
      unfold CaInitAt at hx
      have h0 := sep_mono (P' := BigRat.Slot (res + 16#64))
        (fun _ hb => bigRatAtRat_to_slot (BigRat.AtRat.mono hExt hb))
        (by framecalc using hx : (BigRat.AtRat st (res + 16#64) 0 ⋆ _) m0)
      have h2 := sep_mono (P' := region (res + 32#64) 32)
        (fun ma ⟨cp, hd, hf⟩ => by
          have ha : array64 (res + 32#64) [cp, hd, 0#64, 0#64] ma := by
            simp only [array64]; framecalc using hf
          exact array64_to_region (by simp) ha)
        (by framecalc using h0 : (FmpqPolyEmptySlot (res + 32#64) ⋆ _) m0)
      framecalc using h2) hm
  framecalc using h1

private theorem ca_mpoly_emp_pack {arPtr p nv : BitVec 64} {ar : ArenaState}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (FlintArenaAt arPtr ar ⋆ cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
      cell64 (p + 16#64) 0#64 ⋆ cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) nv ⋆ F) m) :
    ((FlintArenaAt arPtr ar ⋆ fun m0 => ∃ c e : BitVec 64,
      (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
       cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) nv) m0) ⋆ F) m := by
  have h1 := sep_mono
    (P' := fun m0 => ∃ c e : BitVec 64,
      (cell64 p c ⋆ cell64 (p + 8#64) e ⋆ cell64 (p + 16#64) 0#64 ⋆
       cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) nv) m0)
    (fun _ h => ⟨0#64, 0#64, h⟩)
    (by framecalc using hm :
      ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
        cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) nv) ⋆ (FlintArenaAt arPtr ar ⋆ F)) m)
  rw [← sep_assoc, sep_comm (fun m0 => ∃ c e : BitVec 64, _)] at h1
  exact h1

private theorem ca_mq_fit_oom_to_fullSlot {res fi : BitVec 64} {nv : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : ((cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      region (res + 32#64) 32 ⋆ FmpzMpolySlot (res + 64#64) ⋆ cell64 (res + 104#64) 0#64 ⋆
      cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆
      cell64 (res + 128#64) 0#64 ⋆ cell64 (res + 136#64) (BitVec.ofNat 64 nv)) ⋆ F) m) :
    (CaFullSlot res ⋆ F) m :=
  sep_mono (P' := CaFullSlot res)
    (fun m0 h0 => by
      have hraw : ((cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 104#64 + 8#64) 0#64 ⋆
          cell64 (res + 104#64 + 16#64) 0#64 ⋆ cell64 (res + 104#64 + 24#64) 0#64 ⋆
          cell64 (res + 104#64 + 32#64) (BitVec.ofNat 64 nv)) ⋆
          (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
           region (res + 32#64) 32 ⋆ FmpzMpolySlot (res + 64#64))) m0 := by
        framecalc using h0
      have hD := sep_mono (P' := FmpzMpolySlot (res + 104#64))
        (fun _ hd => ⟨0, 0#64, 0#64, BitVec.ofNat 64 nv, 0, [], [],
          Nat.le_refl 0, rfl, by decide, by simp,
          by simp only [array64, array]; framecalc using hd⟩) hraw
      have hQ : (FmpzMpolyQSlot (res + 64#64) ⋆
          (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
           region (res + 32#64) 32)) m0 := by
        unfold FmpzMpolyQSlot
        rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using hD
      exact ca_mq_slot_to_fullSlot (by framecalc using hQ)) hm

private theorem ca_mq_one_oom_to_fullSlot {res fi cPtr ePtr : BitVec 64} {alloc nv : Nat}
    {csArr : List (BitVec 64)} {esArr : List (BitVec 32)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hallocLt : alloc < 2 ^ 28) (hcsLen : csArr.length = alloc)
    (hnvNat : (BitVec.ofNat 64 nv).toNat = nv) (hesLen : esArr.length = alloc * nv)
    (hm : ((cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      region (res + 32#64) 32 ⋆ cell64 (res + 64#64) cPtr ⋆ cell64 (res + 72#64) ePtr ⋆
      cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (res + 96#64) (BitVec.ofNat 64 nv) ⋆ array64 cPtr csArr ⋆
      array (t := i32) ePtr esArr ⋆ FmpzMpolySlot (res + 104#64)) ⋆ F) m) :
    (CaFullSlot res ⋆ F) m :=
  sep_mono (P' := CaFullSlot res)
    (fun m0 h0 => by
      have hraw : ((cell64 (res + 64#64) cPtr ⋆ cell64 (res + 64#64 + 8#64) ePtr ⋆
          cell64 (res + 64#64 + 16#64) 0#64 ⋆
          cell64 (res + 64#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆
          cell64 (res + 64#64 + 32#64) (BitVec.ofNat 64 nv) ⋆
          array64 cPtr csArr ⋆ array (t := i32) ePtr esArr) ⋆
          (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
           region (res + 32#64) 32 ⋆ FmpzMpolySlot (res + 104#64))) m0 := by
        framecalc using h0
      have hN := sep_mono (P' := FmpzMpolySlot (res + 64#64))
        (fun _ hn => ⟨alloc, cPtr, ePtr, BitVec.ofNat 64 nv, 0, csArr, esArr,
          Nat.zero_le _, hcsLen, by omega, by rw [hnvNat]; exact hesLen, hn⟩) hraw
      have hQ : (FmpzMpolyQSlot (res + 64#64) ⋆
          (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
           region (res + 32#64) 32)) m0 := by
        unfold FmpzMpolyQSlot
        rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl]
        framecalc using hN
      exact ca_mq_slot_to_fullSlot (by framecalc using hQ)) hm

private theorem ca_set_ext_gen_mpoly_finish {st1 : PoolState} {cs1 : CaCtxState}
    {res cPtr ePtr : BitVec 64} {fi alloc pos extNat : Nat}
    {es : List Nat} {id : List FmpzMpoly} {iv : Bool} {vp : List Int}
    {csArr : List (BitVec 64)} {esCur : List (BitVec 32)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hposLt : pos < es.length) (hfiGet : cs1.fields[fi]? = some (.mpoly es id iv 1 vp))
    (hespEq : es[pos]'hposLt = extNat) (h1le : 1 ≤ alloc) (hallocLt : alloc < 2 ^ 28)
    (hcsLen : csArr.length = alloc) (hesCurLen : esCur.length = alloc * es.length)
    (hesPrev : ∀ k, k < es.length → esCur[k]? = some (if k = pos then 1#32 else 0#32))
    (hm : (cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
      BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
      cell64 (res + 64#64) cPtr ⋆ cell64 (res + 72#64) ePtr ⋆
      cell64 (res + 80#64) 1#64 ⋆ cell64 (res + 88#64) (BitVec.ofNat 64 alloc) ⋆
      cell64 (res + 96#64) (BitVec.ofNat 64 es.length) ⋆
      array64 cPtr (csArr.set 0 3#64) ⋆ array (t := i32) ePtr esCur ⋆
      FmpzMpolyAt st1 (res + 104#64) ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩ ⋆ F) m) :
    ∃ numP denP : FmpzMpoly,
      (CaFullAt st1 res (.mpolyQ fi numP denP) ⋆ F) m ∧
      CaElemWf cs1 (.mpolyQ fi numP denP) ∧
      ∀ e : CaExtEntry, cs1.exts[extNat]? = some e →
        caDen cs1.toRef (.mpolyQ fi numP denP) = some e.kind.denote := by
  let uExp := List.ofFn (fun v : Fin es.length => if v.1 = pos then 1 else 0)
  let numP : FmpzMpoly := ⟨es.length, [⟨1, uExp⟩]⟩
  let denP : FmpzMpoly := ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩
  have hcsSplit : csArr.set 0 3#64 = [3#64] ++ csArr.drop 1 := by
    rcases csArr with _ | ⟨_, rest⟩
    · simp at hcsLen; omega
    · rfl
  have hesLe : es.length ≤ esCur.length := by
    have := Nat.mul_le_mul_right es.length h1le; omega
  have hesSplit : esCur = mpolyEncodeExps numP.terms ++ esCur.drop es.length := by
    have htak : esCur.take es.length = mpolyEncodeExps numP.terms := by
      apply List.ext_getElem
      · simp [numP, mpolyEncodeExps, uExp, Nat.min_eq_left hesLe]
      · intro k hk1 hk2
        have hke : k < es.length := by
          simp [numP, mpolyEncodeExps, uExp] at hk2; exact hk2
        have hget := hesPrev k hke
        rw [List.getElem?_eq_getElem (by omega)] at hget
        rw [List.getElem_take]
        have h2 : (mpolyEncodeExps numP.terms)[k]'hk2 = (if k = pos then 1#32 else 0#32) := by
          simp only [numP, mpolyEncodeExps, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            uExp, List.getElem_map, List.getElem_ofFn]
          split <;> rfl
        rw [h2]; exact Option.some.inj hget
    rw [← htak, List.take_append_drop]
  obtain ⟨hCanN, hU32N, hCanQ⟩ := ca_mpoly_single_canonical hposLt
  have hNumAt : (FmpzMpolyAt st1 (res + 64#64) numP ⋆
      (cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
       region (res + 32#64) 32 ⋆ FmpzMpolyAt st1 (res + 104#64) denP ⋆ F)) m := by
    have hraw : ((cell64 (res + 64#64) cPtr ⋆ cell64 (res + 64#64 + 8#64) ePtr ⋆
        cell64 (res + 64#64 + 16#64) (BitVec.ofNat 64 numP.terms.length) ⋆
        cell64 (res + 64#64 + 24#64) (BitVec.ofNat 64 ([3#64].length + (csArr.drop 1).length)) ⋆
        cell64 (res + 64#64 + 32#64) (BitVec.ofNat 64 numP.nvars) ⋆
        array64 cPtr ([3#64] ++ csArr.drop 1) ⋆
        array (t := i32) ePtr (mpolyEncodeExps numP.terms ++ esCur.drop es.length)) ⋆
        (cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
         region (res + 32#64) 32 ⋆ FmpzMpolyAt st1 (res + 104#64) denP ⋆ F)) m := by
      have hlenEq : [3#64].length + (csArr.drop 1).length = alloc := by simp [hcsLen]; omega
      rw [hlenEq, ← hcsSplit, ← hesSplit]; dsimp only [numP, denP]; framecalc using hm
    exact sep_mono (P' := FmpzMpolyAt st1 (res + 64#64) numP)
      (fun _ h => ⟨cPtr, ePtr, [3#64], csArr.drop 1, esCur.drop es.length, hCanN, hU32N, rfl,
        by simp [hcsLen]; omega,
        by simp [hesCurLen, hcsLen]; rw [Nat.sub_mul, Nat.one_mul],
        ⟨BigInt.Denotes.one st1, trivial⟩, h⟩) hraw
  have hMqAt : (FmpzMpolyQAt st1 (res + 64#64) ⟨numP, denP⟩ ⋆
      (cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
       region (res + 32#64) 32 ⋆ F)) m := by
    have hpair : ((FmpzMpolyAt st1 (res + 64#64) numP ⋆
        FmpzMpolyAt st1 (res + 64#64 + 40#64) denP) ⋆
        (cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
         region (res + 32#64) 32 ⋆ F)) m := by
      rw [show res + 64#64 + 40#64 = res + 104#64 by rw [BitVec.add_assoc]; rfl]
      framecalc using hNumAt
    exact sep_mono (P' := FmpzMpolyQAt st1 (res + 64#64) ⟨numP, denP⟩)
      (fun _ h => ⟨hCanQ, h⟩) hpair
  refine ⟨numP, denP, by dsimp only [CaFullAt]; framecalc using hMqAt, ?_, ?_⟩
  · exact ⟨es, id, iv, 1, vp, hfiGet, rfl, rfl, hCanQ, hU32N, fun t ht e he => by
      simp only [denP, List.mem_singleton] at ht; subst ht
      simp only [List.mem_replicate] at he; rw [he.2]; decide⟩
  · intro e he
    simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some]
    have hden1 := ca_evalMpolyC_one es.length
      ((CaFieldEntry.mpoly es id iv 1 vp).toRef cs1.exts).env
    have hnum1 := ca_evalMpolyC_single_unit hposLt
      ((CaFieldEntry.mpoly es id iv 1 vp).toRef cs1.exts).env
    dsimp only [numP, denP] at hnum1 hden1 ⊢
    rw [hden1, hnum1]
    have h1ne0 : ((1 : CReal), (0 : CReal)) ≠ (0, 0) := fun h =>
      CReal.one_ne_zero (congrArg Prod.fst h)
    simp only [h1ne0, ↓reduceIte]
    have hdiv1 : ∀ w : CComplex, caComplexDiv w (1, 0) = w := fun ⟨rx, ry⟩ => by
      simp only [caComplexDiv, caComplexInv, CComplex.cMul]
      have h1 : (1 : CReal) * 1 + 0 * 0 = 1 := by grind
      rw [h1, CReal.inv_one]; apply Prod.ext <;> grind
    rw [hdiv1]
    have henv : ((CaFieldEntry.mpoly es id iv 1 vp).toRef cs1.exts).env pos = e.kind.denote := by
      cases iv
      · simp only [CaFieldEntry.toRef, Bool.false_eq_true, ↓reduceIte, CaFieldRef.env,
          List.getElem?_map, List.getElem?_eq_getElem hposLt, hespEq, he, Option.map_some]
      · simp only [CaFieldEntry.toRef, ↓reduceIte, CaFieldRef.env, List.getElem?_map,
          List.getElem?_eq_getElem hposLt, hespEq, he, Option.map_some, CaExtKind.denote,
          show ((1 : Int) : Rat) = 1 from rfl, CReal.ofRat_one]
        rcases e.kind.denote with ⟨rx, ry⟩
        simp only [CComplex.cMul]; apply Prod.ext <;> grind
    rw [henv]

private theorem ca_mpoly_field_of_non_qqbar {L : CaCtxLayout} {cs cs1 : CaCtxState}
    {extIdx : BitVec 64} {fi : Nat} {f : CaFieldEntry}
    (hInb : extIdx.toNat < cs.exts.length)
    (hNotQ : caExtTag (cs.exts[extIdx.toNat]'hInb).kind ≠ 0#64)
    (hExtCs : cs.Extends cs1) (hwf1 : cs1.Wf L)
    (hfiGet : cs1.fields[fi]? = some f) (hfScale : f.scale = 1)
    (heInF : extIdx.toNat ∈ f.extIdxs) :
    ∃ es id iv vp, f = .mpoly es id iv 1 vp := by
  cases f with
  | qq => simp [CaFieldEntry.extIdxs] at heInF
  | nf e0 nfMod =>
    exfalso
    simp only [CaFieldEntry.extIdxs, List.mem_singleton] at heInF
    subst heInF
    have hfwf := hwf1.2.2.2.2.2.2.1 (.nf extIdx.toNat nfMod) (List.mem_of_getElem? hfiGet)
    obtain ⟨P0, z0, ent1, hent1, hkind1, _⟩ := hfwf.2
    obtain ⟨e0', e1', he0', he1', hkeq, _, _, _⟩ := hExtCs.2.2.2.1 extIdx.toNat hInb
    have he0eq : e0' = cs.exts[extIdx.toNat]'hInb :=
      Option.some.inj (he0'.symm.trans (List.getElem?_eq_getElem hInb))
    have he1eq : e1' = ent1 := Option.some.inj (he1'.symm.trans hent1)
    have hqKind : (cs.exts[extIdx.toNat]'hInb).kind = .qqbar P0 z0 := by
      rw [← he0eq, ← hkeq, he1eq, hkind1]
    exact hNotQ (by rw [hqKind]; rfl)
  | mpoly es id iv sc vp =>
    cases iv
    · have hsc1 : sc = 1 :=
        (hwf1.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfiGet)).2.2.2.2.1 rfl
      subst hsc1; exact ⟨es, id, false, vp, rfl⟩
    · simp only [CaFieldEntry.scale] at hfScale; subst hfScale
      exact ⟨es, id, true, vp, rfl⟩

private theorem ca_set_ext_gen_prep {L : CaCtxLayout} {ctx res fslot eslot : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {FA R : Mem 64 → Prop} {m2 : Mem 64}
    (har2 : ((ar.clearRetired.bump 8).bump
      (((if BitVec.toNat 8#64 = 0 then 8 else BitVec.toNat 8#64) + 7) / 8 * 8)).Wf)
    (hReA : ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
      (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' → (CaCtxFullAt L ctx st ar' cs ⋆ R') m')
    (hm2 : (FlintArenaAt L.arenaPtr ((ar.clearRetired.bump 8).bump
      (((if BitVec.toNat 8#64 = 0 then 8 else BitVec.toNat 8#64) + 7) / 8 * 8)) ⋆
      region eslot (((if BitVec.toNat 8#64 = 0 then 8 else BitVec.toNat 8#64) + 7) / 8 * 8) ⋆
      (region fslot 8 ⋆ MemDom ar.retired ⋆ FA ⋆ CaFullSlot res ⋆ R)) m2) :
    ∃ (ar3 : ArenaState) (wf0 we0 : BitVec 64),
      ar3.Wf ∧ ar.Extends ar3 ∧
      (CaHdrSlot res ⋆ (CaCtxFullAt L ctx st ar3 cs ⋆
        cell64 fslot wf0 ⋆ cell64 eslot we0 ⋆ R)) m2 := by
  have har2' : ((ar.bump 8).bump 8).Wf := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := har2
    dsimp only [ArenaState.clearRetired, ArenaState.bump] at h1 h2 h3 h4 h5 ⊢
    exact ⟨h1, h2, h3, h4, h5⟩
  have hExtAr2 : ar.Extends ((ar.bump 8).bump 8) :=
    ArenaState.Extends.trans (ArenaState.Extends.bump ar 8)
      (ArenaState.Extends.bump (ar.bump 8) 8)
  have hm2Ar : (FlintArenaAt L.arenaPtr ((ar.bump 8).bump 8) ⋆ region fslot 8 ⋆
      region eslot 8 ⋆ FA ⋆ CaFullSlot res ⋆ R) m2 := by
    unfold FlintArenaAt at hm2 ⊢
    dsimp only [ArenaState.clearRetired, ArenaState.bump] at hm2 ⊢
    rw [memDom_empty] at hm2; framecalc using hm2
  have hCtx2 := hReA ((ar.bump 8).bump 8)
    (region fslot 8 ⋆ region eslot 8 ⋆ CaFullSlot res ⋆ R) m2 (by framecalc using hm2Ar)
  obtain ⟨ar3, har3, hExtAr3, hmH⟩ := caCtxFullAt_retire_slot har2'
    (by framecalc using hCtx2 :
      (CaCtxFullAt L ctx st ((ar.bump 8).bump 8) cs ⋆ CaFullSlot res ⋆
        (region fslot 8 ⋆ region eslot 8 ⋆ R)) m2)
  obtain ⟨wf0, we0, hmH0⟩ := ca_split_two_reg8
    (by framecalc using hmH :
      (region fslot 8 ⋆ (region eslot 8 ⋆ (CaCtxFullAt L ctx st ar3 cs ⋆ CaHdrSlot res ⋆ R))) m2)
  exact ⟨ar3, wf0, we0, har3, ArenaState.Extends.trans hExtAr2 hExtAr3, by framecalc using hmH0⟩

private theorem ca_rollback_bump8 {L : CaCtxLayout} {ar : ArenaState} {res p : BitVec 64}
    {FA R : Mem 64 → Prop} {m : Mem 64}
    (hpEq : p = ar.clearRetired.bufPtr + BitVec.ofNat 64 ar.clearRetired.top)
    (har1 : (ar.clearRetired.bump 8).Wf)
    (hm : (FlintArenaAt L.arenaPtr (ar.clearRetired.bump 8) ⋆ region p 8 ⋆
      MemDom ar.retired ⋆ FA ⋆ CaFullSlot res ⋆ R) m) :
    caArenaRollbackInv L ar res FA R () m := by
  dsimp only [ArenaState.clearRetired] at hpEq
  have hDead : (MemDom (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) 8) ⋆
      FlintArenaAt L.arenaPtr (ar.clearRetired.bump 8) ⋆ MemDom ar.retired ⋆
      FA ⋆ CaFullSlot res ⋆ R) m := by
    rw [← region_eq_memDom (by decide), ← hpEq]; framecalc using hm
  exact ⟨ar.clearRetired.bump 8, inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) 8, har1, rfl, rfl,
    by simp [ArenaState.clearRetired, ArenaState.bump],
    fun k => by simp [ArenaState.clearRetired, ArenaState.bump], by framecalc using hDead⟩

private theorem ca_store_mq_hdrs {res fi nv : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 res 0#64 ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      region (res + 32#64) 32 ⋆ cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
      cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 96#64) 0#64 ⋆
      cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆
      cell64 (res + 128#64) 0#64 ⋆ cell64 (res + 136#64) 0#64 ⋆ F) m) :
    let m1 := storeMem m i64 res fi
    let m2 := storeMem m1 i64 (res + 96#64) nv
    let m3 := storeMem m2 i64 (res + 136#64) nv
    storeOk m i64 res ∧ storeOk m1 i64 (res + 96#64) ∧ storeOk m2 i64 (res + 136#64) ∧
    (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
     region (res + 32#64) 32 ⋆ cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
     cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 96#64) nv ⋆
     cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆
     cell64 (res + 128#64) 0#64 ⋆ cell64 (res + 136#64) nv ⋆ F) m3 := by
  dsimp only
  obtain ⟨h0, hm0⟩ := store_cell64 fi (by framecalc using hm : (cell64 res 0#64 ⋆
    (cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
     cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆ cell64 (res + 80#64) 0#64 ⋆
     cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 96#64) 0#64 ⋆ cell64 (res + 104#64) 0#64 ⋆
     cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆ cell64 (res + 128#64) 0#64 ⋆
     cell64 (res + 136#64) 0#64 ⋆ F)) m)
  obtain ⟨h1, hm1⟩ := store_cell64 nv (by framecalc using hm0 : (cell64 (res + 96#64) 0#64 ⋆
    (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
     region (res + 32#64) 32 ⋆ cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
     cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 104#64) 0#64 ⋆
     cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆ cell64 (res + 128#64) 0#64 ⋆
     cell64 (res + 136#64) 0#64 ⋆ F)) (storeMem m i64 res fi))
  obtain ⟨h2, hm2⟩ := store_cell64 nv (by framecalc using hm1 : (cell64 (res + 136#64) 0#64 ⋆
    (cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
     region (res + 32#64) 32 ⋆ cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
     cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆ cell64 (res + 96#64) nv ⋆
     cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆ cell64 (res + 120#64) 0#64 ⋆
     cell64 (res + 128#64) 0#64 ⋆ F)) (storeMem (storeMem m i64 res fi) i64 (res + 96#64) nv))
  exact ⟨h0, h1, h2, by framecalc using hm2⟩

private theorem ca_retire_two_cells {L : CaCtxLayout} {ctx a b wa wb : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 a wa ⋆ cell64 b wb ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_cell64 har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 a wa ⋆ (cell64 b wb ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_cell64 (m := m) har1 (by framecalc using hm1)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

private theorem ca_retire_cell_arr1 {L : CaCtxLayout} {ctx a b wa wb : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (har : ar.Wf) (hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 a wa ⋆ array64 b [wb] ⋆ R) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaCtxFullAt L ctx st ar' cs ⋆ R) m := by
  obtain ⟨ar1, har1, h1, hm1⟩ := caCtxFullAt_retire_cell64 har
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ cell64 a wa ⋆ (array64 b [wb] ⋆ R)) m)
  obtain ⟨ar2, har2, h2, hm2⟩ := caCtxFullAt_retire_array64 (m := m) har1 (ws := [wb]) (by simp)
    (by framecalc using hm1)
  exact ⟨ar2, har2, ArenaState.Extends.trans h1 h2, hm2⟩

private theorem ca_rollback_empty {L : CaCtxLayout} {ar : ArenaState} {res : BitVec 64}
    {FA R : Mem 64 → Prop} {m : Mem 64} (har : ar.Wf)
    (hm : (FlintArenaAt L.arenaPtr ar.clearRetired ⋆ MemDom ar.retired ⋆ FA ⋆
      CaFullSlot res ⋆ R) m) : caArenaRollbackInv L ar res FA R () m :=
  ⟨ar.clearRetired, fun _ => False, ArenaState.Wf.clearRetired har, rfl, rfl, Nat.le_refl _,
    fun _ => by simp [ArenaState.clearRetired, inRange], by rw [memDom_empty]; framecalc using hm⟩

private theorem ca_rollback_release {L : CaCtxLayout} {ctx res : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cs : CaCtxState} {FA R : Mem 64 → Prop} {ml : Mem 64}
    (hReA : ∀ (ar' : ArenaState) (R' : Mem 64 → Prop) (m' : Mem 64),
      (FlintArenaAt L.arenaPtr ar' ⋆ FA ⋆ R') m' → (CaCtxFullAt L ctx st ar' cs ⋆ R') m')
    (hinv : caArenaRollbackInv L ar res FA R () ml) :
    storeOk ml i64 (L.arenaPtr + 8#64) ∧
    (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot res ⋆ R)
      (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨_, dDead, harF, hbuf, hcap, htop, hcov, hml⟩ := hinv
  obtain ⟨hokT, hm3⟩ := arena_release_frame (ar0 := ar) (dDead := dDead)
    (R := FA ⋆ CaFullSlot res ⋆ R) (m := ml) harF hbuf hcap htop hcov (by framecalc using hml)
  have hCtx3 := hReA ar (CaFullSlot res ⋆ R)
    (storeMem ml i64 (L.arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hm3)
  exact ⟨hokT, by framecalc using hCtx3⟩

private def caMqFitFrame (FA1 R : Mem 64 → Prop) (res fi nv : BitVec 64) : Mem 64 → Prop :=
  FA1 ⋆ cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
  region (res + 32#64) 32 ⋆ cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆
  cell64 (res + 120#64) 0#64 ⋆ cell64 (res + 128#64) 0#64 ⋆ cell64 (res + 136#64) nv ⋆ R

private def caMqOneFrame (FA1 R : Mem 64 → Prop) (res fi cPtr ePtr alloc nv : BitVec 64)
    (csArr : List (BitVec 64)) (esArr : List (BitVec 32)) : Mem 64 → Prop :=
  FA1 ⋆ cell64 res fi ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
  region (res + 32#64) 32 ⋆ cell64 (res + 64#64) cPtr ⋆ cell64 (res + 72#64) ePtr ⋆
  cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) alloc ⋆ cell64 (res + 96#64) nv ⋆
  array64 cPtr csArr ⋆ array (t := i32) ePtr esArr ⋆ R

private theorem ca_set_ext_gen_nf_ok {L : CaCtxLayout} {ctx res fslot eslot csPtr we0 : BitVec 64}
    {st1 : PoolState} {ar4 : ArenaState} {cs1 : CaCtxState} {fi eidx : Nat} {nfMod : FmpqPoly}
    {R : Mem 64 → Prop} {m5 : Mem 64} (har5 : (ar4.bump 16).Wf)
    (hfiGet : cs1.fields[fi]? = some (.nf eidx nfMod))
    (hCtx5 : (CaCtxFullAt L ctx st1 (ar4.bump 16) cs1 ⋆ region csPtr 16 ⋆
      cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
      FmpqPolyEmptySlot (res + 32#64) ⋆ region (res + 64#64) 80 ⋆
      cell64 fslot (BitVec.ofNat 64 fi) ⋆ cell64 eslot we0 ⋆ R) m5) :
    ∃ (ar5b : ArenaState), ar5b.Wf ∧ (ar4.bump 16).Extends ar5b ∧
      CaElemWf cs1 (.nf fi [0, 1]) ∧ caFieldScale cs1 (caElemFieldIdx (.nf fi [0, 1])) = 1 ∧
      (∀ e : CaExtEntry, cs1.exts[eidx]? = some e →
        caDen cs1.toRef (.nf fi [0, 1]) = some e.kind.denote) ∧
      let m6 := storeMem m5 i64 (csPtr + 0#64 * 8#64) 1#64
      let m7 := storeMem m6 i64 (csPtr + 1#64 * 8#64) 3#64
      let m8 := storeMem m7 i64 (res + 32#64) csPtr
      let m9 := storeMem m8 i64 (res + 40#64) 3#64
      let m10 := storeMem m9 i64 (res + 48#64) 2#64
      let m11 := storeMem m10 i64 (res + 56#64) 2#64
      storeOk m5 i64 (csPtr + 0#64 * 8#64) ∧ storeOk m6 i64 (csPtr + 1#64 * 8#64) ∧
      storeOk m7 i64 (res + 32#64) ∧ storeOk m8 i64 (res + 40#64) ∧
      storeOk m9 i64 (res + 48#64) ∧ storeOk m10 i64 (res + 56#64) ∧
      (CaCtxFullAt L ctx st1 ar5b cs1 ⋆ CaFullAt st1 res (.nf fi [0, 1]) ⋆ R) m11 := by
  obtain ⟨ar5b, har5b, hExt5ab, hC5b⟩ := ca_retire_two_cells har5
    (by framecalc using hCtx5 : (CaCtxFullAt L ctx st1 (ar4.bump 16) cs1 ⋆
      cell64 fslot (BitVec.ofNat 64 fi) ⋆ cell64 eslot we0 ⋆ _) m5)
  obtain ⟨c0, c1, cp0, hd0, hReady⟩ := ca_split_reg16_nf
    (by framecalc using hC5b : (region csPtr 16 ⋆ (FmpqPolyEmptySlot (res + 32#64) ⋆
      (CaCtxFullAt L ctx st1 ar5b cs1 ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆
       cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆ region (res + 64#64) 80 ⋆ R))) m5)
  obtain ⟨s1, s2, s3, s4, s5, s6, hQpAt⟩ := ca_store_nf_x (st1 := st1) hReady
  have hfiLt : fi < cs1.fields.length := by
    apply Classical.byContradiction; intro h
    rw [List.getElem?_eq_none (by omega)] at hfiGet; cases hfiGet
  refine ⟨ar5b, har5b, hExt5ab,
    ⟨hfiLt, ⟨eidx, nfMod, hfiGet⟩, by simp [qPolyIsNormal, qPolyNormalise]⟩,
    caFieldScale_nf hfiGet, fun e he => by
      simp only [caDen, CaCtxState.toRef, List.getElem?_map, hfiGet, Option.map_some,
        ca_evalQPolyC_x, CaFieldEntry.toRef, CaFieldRef.env, List.getElem?_cons_zero, he],
    s1, s2, s3, s4, s5, s6, by dsimp only [CaFullAt]; framecalc using hQpAt⟩

theorem ca_set_ext_gen_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hNfFromExt : Γ.Has "ca_ctx_field_nf_from_ext" caCtxFieldNfFromExtFullSpec)
    (hMpFromExts : Γ.Has "ca_ctx_field_mpoly_from_exts" caCtxFieldMpolyFromExtsFullSpec)
    (hMpFit : Γ.Has "fmpz_mpoly_fit_length" fmpzMpolyFitLengthSpec)
    (hMpOne : Γ.Has "fmpz_mpoly_one" fmpzMpolyOneSpec) :
    ∀ xs m Q X, caSetExtGenFullSpec xs m Q X → Func.wp Γ ca_set_ext_gen.body xs m Q X := by
  rintro ⟨ctx, res, extIdx, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  have hctxWf : cs.Wf L := (caCtxFullAt_unpack (by framecalc using hm :
    (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have helenLt : cs.exts.length < 2 ^ 64 := by
    have := hctxWf.2.1; have := hctxWf.1.2.2.2.2.1; omega
  have helenNat : (BitVec.ofNat 64 cs.exts.length).toNat = cs.exts.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt helenLt]
  dsimp only [Func.wp, ca_set_ext_gen, ca_set_ext_gen_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 cs.exts.length, caCtxFullAt_load_extLen (by framecalc using hm), ?_⟩
  fbranch hOob hInb
  · exact (hQ 0#64 st ar cs (.rat 0) m (Or.inl rfl) (CaStep.refl cs hst har) rfl).2 rfl hm
  · rw [helenNat] at hInb
    obtain ⟨FA, hSpA, hReA⟩ := caCtxFullAt_split_arena (m := m) (R := CaFullSlot res ⋆ R)
      (by framecalc using hm)
    have hldTop : loadVal m i64 (L.arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
      loadVal_cell64 (by unfold FlintArenaAt at hSpA; framecalc using hSpA)
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
      L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm),
      BitVec.ofNat 64 ar.top, hldTop, ?_⟩
    have hEnter := arena_enter_frame (by framecalc using hSpA :
      (FlintArenaAt L.arenaPtr ar ⋆ (FA ⋆ CaFullSlot res ⋆ R)) m)
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ CaFullSlot res ⋆ R,
      ArenaState.Wf.clearRetired har, by framecalc using hEnter, fun fslot m1 hA1 => ?_⟩
    dsimp only
    rcases hA1 with ⟨rfl, hm1⟩ | ⟨hfEq, hfNe, hle1, har1, hExt1, hm1⟩
    · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, MemDom ar.retired ⋆ FA ⋆ CaFullSlot res ⋆ R,
        ArenaState.Wf.clearRetired har, by framecalc using hm1, fun eslot m2 hA2 => ?_⟩
      dsimp only
      refine wp_join_group (caArenaRollbackInv L ar res FA R)
        (fun _ _ ml hinv => by
          obtain ⟨hokT, hCtx3⟩ := ca_rollback_release hReA hinv
          wp_unfold; exact ⟨hokT, (hQ 0#64 st ar cs (.rat 0) _ (Or.inl rfl)
            (CaStep.refl cs hst har) rfl).2 rfl hCtx3⟩) ?_
      intro J hJ
      rcases hA2 with ⟨rfl, hm2⟩ | ⟨heEq, heNe, _, har2, _, hm2⟩
      · fbranch _h hbad
        · exact hJ () m2 (ca_rollback_empty har (by framecalc using hm2))
        · exact absurd rfl hbad
      · fbranch _h hbad
        · exact hJ () m2 (ca_rollback_bump8 heEq har2 (by framecalc using hm2))
        · exact absurd rfl hbad
    · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired.bump 8, region fslot 8 ⋆ MemDom ar.retired ⋆ FA ⋆
        CaFullSlot res ⋆ R, har1, by framecalc using hm1, fun eslot m2 hA2 => ?_⟩
      dsimp only
      refine wp_join_group (caArenaRollbackInv L ar res FA R)
        (fun _ _ ml hinv => by
          obtain ⟨hokT, hCtx3⟩ := ca_rollback_release hReA hinv
          wp_unfold; exact ⟨hokT, (hQ 0#64 st ar cs (.rat 0) _ (Or.inl rfl)
            (CaStep.refl cs hst har) rfl).2 rfl hCtx3⟩) ?_
      intro J hJ
      rcases hA2 with ⟨rfl, hm2⟩ | ⟨heEq, heNe, hle2, har2, hExt2, hm2⟩
      · fbranch hbad _h; · exact absurd hbad hfNe
        fbranch _h1 hbad1
        · exact hJ () m2 (ca_rollback_bump8 hfEq har1 (by framecalc using hm2))
        · exact absurd rfl hbad1
      · fbranch hbad1 _h1; · exact absurd hbad1 hfNe
        fbranch hbad2 _h2; · exact absurd hbad2 heNe
        obtain ⟨ar3, wf0, we0, har3, hExtAr13, hmH'⟩ := ca_set_ext_gen_prep har2 hReA hm2
        clear hfEq heEq hle2 har2 hExt2 hm2 har1 hle1 hExt1 hm1 hSpA hReA hEnter hldTop FA hJ J
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨st, CaCtxFullAt L ctx st ar3 cs ⋆ cell64 fslot wf0 ⋆ cell64 eslot we0 ⋆ R,
          hst, hmH', fun m3 hm3 => ?_⟩
        dsimp only
        have hldExts : loadVal m3 i64 (ctx + 24#64) = some L.extsPtr :=
          caCtxFullAt_load_exts (m := m3) (by framecalc using hm3)
        have hldKind : loadVal m3 i64 (L.extsPtr + extIdx * 224#64) =
            some (caExtTag (cs.exts[extIdx.toNat]'hInb).kind) := by
          have h0 := caCtxFullAt_load_ext_kind (m := m3) hInb (by framecalc using hm3)
          have hmul : extIdx * 224#64 = BitVec.ofNat 64 (224 * extIdx.toNat) :=
            calc extIdx * 224#64 = BitVec.ofNat 64 extIdx.toNat * 224#64 := by
                  rw [bv64_ofNat_toNat_eq]
              _ = BitVec.ofNat 64 (224 * extIdx.toNat) := bv64_mul_nat_ofNat 224 extIdx.toNat
          rw [hmul]; exact h0
        wp_unfold
        refine ⟨L.extsPtr, hldExts, caExtTag (cs.exts[extIdx.toNat]'hInb).kind, hldKind, ?_⟩
        fbranch hIsQ hNotQ
        · refine wp_call_spec hNfFromExt ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar3, cs, wf0, CaInitAt st res ⋆ cell64 eslot we0 ⋆ R, hst, har3,
            by framecalc using hm3, fun rc st1 ar4 cs1 fi m4 hrc hStep1 hExts1 => ?_⟩
          have hExtAr14 : ar.Extends ar4 := ArenaState.Extends.trans hExtAr13 hStep1.2.2.2.1
          dsimp only; refine ⟨fun h1 hNfGet hm4 => ?_, fun h0 hm4 => ?_⟩
          · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
            obtain ⟨nfMod, hfiGet⟩ := hNfGet
            have hldFi : loadVal m4 i64 fslot = some (BitVec.ofNat 64 fi) :=
              loadVal_cell64 (by framecalc using hm4)
            have hNfParts := ca_init_to_nf_parts hStep1.2.1
              (by framecalc using hm4 : (CaInitAt st res ⋆ _) m4)
            obtain ⟨hokFi, hstFi⟩ := store_cell64 (BitVec.ofNat 64 fi)
              (by framecalc using hNfParts : (cell64 res 0#64 ⋆ _) m4)
            obtain ⟨FA1, hSpA1, hReA1⟩ := caCtxFullAt_split_arena
              (m := storeMem m4 i64 res (BitVec.ofNat 64 fi))
              (R := cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                BigRat.Slot (res + 16#64) ⋆ FmpqPolyEmptySlot (res + 32#64) ⋆
                region (res + 64#64) 80 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
                cell64 eslot we0 ⋆ R) (by framecalc using hstFi)
            wp_unfold; refine ⟨BitVec.ofNat 64 fi, hldFi, hokFi, ?_⟩
            refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨ar4, FA1 ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
              BigRat.Slot (res + 16#64) ⋆ FmpqPolyEmptySlot (res + 32#64) ⋆
              region (res + 64#64) 80 ⋆ cell64 fslot (BitVec.ofNat 64 fi) ⋆
              cell64 eslot we0 ⋆ R, hStep1.2.2.1, by framecalc using hSpA1, fun csPtr m5 hA3 => ?_⟩
            dsimp only
            rcases hA3 with ⟨rfl, hm5⟩ | ⟨_, hcsNe, _, har5, hExt5, hm5⟩
            · fbranch _h0 hbad0
              · have hCtx5 := hReA1 ar4 (cell64 res (BitVec.ofNat 64 fi) ⋆
                  cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
                  FmpqPolyEmptySlot (res + 32#64) ⋆ region (res + 64#64) 80 ⋆
                  cell64 fslot (BitVec.ofNat 64 fi) ⋆ cell64 eslot we0 ⋆ R) m5
                  (by framecalc using hm5)
                obtain ⟨ar5b, har5b, hExt5ab, hC5b⟩ := ca_retire_two_cells hStep1.2.2.1
                  (by framecalc using hCtx5 : (CaCtxFullAt L ctx st1 ar4 cs1 ⋆
                    cell64 fslot (BitVec.ofNat 64 fi) ⋆ cell64 eslot we0 ⋆ _) m5)
                have hSl5 := ca_nf_empty_to_fullSlot (by framecalc using hC5b :
                  ((cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                    BigRat.Slot (res + 16#64) ⋆ FmpqPolyEmptySlot (res + 32#64) ⋆
                    region (res + 64#64) 80) ⋆ (CaCtxFullAt L ctx st1 ar5b cs1 ⋆ R)) m5)
                exact (hQ 0#64 st1 ar5b cs1 (.rat 0) m5 (Or.inl rfl)
                  ⟨hStep1.1, hStep1.2.1, har5b, ArenaState.Extends.trans hExtAr14 hExt5ab,
                    hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩ hExts1).2 rfl
                  (by framecalc using hSl5)
              · exact absurd rfl hbad0
            · fbranch hbad0 _h0; · exact absurd hbad0 hcsNe
              have hCtx5 := hReA1 (ar4.bump 16) (region csPtr 16 ⋆ cell64 res (BitVec.ofNat 64 fi) ⋆
                cell64 (res + 8#64) 0#64 ⋆ BigRat.Slot (res + 16#64) ⋆
                FmpqPolyEmptySlot (res + 32#64) ⋆ region (res + 64#64) 80 ⋆
                cell64 fslot (BitVec.ofNat 64 fi) ⋆ cell64 eslot we0 ⋆ R) m5
                (by framecalc using hm5)
              obtain ⟨ar5b, har5b, hExt5ab, hxwf, hsc1, hden, s1, s2, s3, s4, s5, s6, hFin5⟩ :=
                ca_set_ext_gen_nf_ok (m5 := m5) har5 hfiGet (by framecalc using hCtx5)
              wp_unfold; refine ⟨s1, s2, s3, s4, s5, s6, ?_⟩
              exact (hQ 1#64 st1 ar5b cs1 (.nf fi [0, 1]) _ (Or.inr rfl)
                ⟨hStep1.1, hStep1.2.1, har5b,
                  ArenaState.Extends.trans hExtAr14 (ArenaState.Extends.trans hExt5 hExt5ab),
                  hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩ hExts1).1
                rfl hxwf hsc1 hden hFin5
          · subst h0; fbranch _h hbad
            · obtain ⟨ar4b, har4b, hExt4ab, hC4b⟩ := ca_retire_two_cells hStep1.2.2.1
                (by framecalc using hm4 :
                  (CaCtxFullAt L ctx st1 ar4 cs1 ⋆ cell64 fslot wf0 ⋆ cell64 eslot we0 ⋆ _) m4)
              have hSl4 := sep_mono (P' := CaFullSlot res)
                (fun _ hx => caFullAt_to_caFullSlot (caInitAt_to_rat0 hx))
                (by framecalc using hC4b : (CaInitAt st res ⋆ _) m4)
              exact (hQ 0#64 st1 ar4b cs1 (.rat 0) m4 (Or.inl rfl)
                ⟨hStep1.1, hStep1.2.1, har4b, ArenaState.Extends.trans hExtAr14 hExt4ab,
                  hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩ hExts1).2 rfl
                (by framecalc using hSl4)
            · exact absurd rfl hbad
        · obtain ⟨hokE, hstE⟩ := store_cell64 extIdx
            (by framecalc using hm3 :
              (cell64 eslot we0 ⋆ (CaInitAt st res ⋆ CaCtxFullAt L ctx st ar3 cs ⋆
                cell64 fslot wf0 ⋆ R)) m3)
          refine ⟨by simpa using hokE, ?_⟩
          have hArrE : (CaCtxFullAt L ctx st ar3 cs ⋆ cell64 fslot wf0 ⋆ array64 eslot [extIdx] ⋆
              (CaInitAt st res ⋆ R)) (storeMem m3 i64 eslot extIdx) := by
            simp only [array64]; framecalc using hstE
          refine wp_call_spec hMpFromExts ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ar3, cs, wf0, [extIdx], CaInitAt st res ⋆ R, hst, har3, rfl,
            fun w hw => by simp at hw; subst hw; exact hInb, by simpa using hArrE,
            fun rc st1 ar4 cs1 fi m4 hrc hStep1 hExts1 => ?_⟩
          have hExtAr14 : ar.Extends ar4 := ArenaState.Extends.trans hExtAr13 hStep1.2.2.2.1
          dsimp only; refine ⟨fun h1 hFget hm4 => ?_, fun h0 _ hcsEq hm4 => ?_⟩
          · subst h1; fbranch hbad _h; · exact absurd hbad (by decide)
            obtain ⟨f, hfiGet, hfScale, hfMem⟩ := hFget
            have heInF : extIdx.toNat ∈ f.extIdxs := hfMem extIdx (List.mem_singleton_self _)
            have hwf1 : cs1.Wf L := (caCtxFullAt_unpack (by framecalc using hm4 :
              (CaCtxFullAt L ctx st1 ar4 cs1 ⋆ _) m4)).1
            have hfiLt : fi < cs1.fields.length := by
              apply Classical.byContradiction; intro h
              rw [List.getElem?_eq_none (by omega)] at hfiGet; cases hfiGet
            have hfiEq : cs1.fields[fi]'hfiLt = f :=
              Option.some.inj ((List.getElem?_eq_getElem hfiLt).symm.trans hfiGet)
            obtain ⟨es, id, iv, vp, rfl⟩ := ca_mpoly_field_of_non_qqbar hInb hNotQ
              hStep1.2.2.2.2.1 hwf1 hfiGet hfScale heInF
            have hnvLt : es.length < 2 ^ 24 :=
              (hwf1.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfiGet)).2.2.1
            have hnvNat : (BitVec.ofNat 64 es.length).toNat = es.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hldFi : loadVal m4 i64 fslot = some (BitVec.ofNat 64 fi) :=
              loadVal_cell64 (by framecalc using hm4)
            have hldFs : loadVal m4 i64 (ctx + 48#64) = some L.fieldsPtr :=
              caCtxFullAt_load_fields (by framecalc using hm4)
            obtain ⟨extPtr, hldNv0, hldExtP0, hldExtK0⟩ :=
              caCtxFullAt_load_field_extIdx (m := m4) hfiLt (by framecalc using hm4)
            have hldNv : loadVal m4 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 8#64) =
                some (BitVec.ofNat 64 es.length) := by
              rw [bv64_mul_nat_ofNat 96 fi]; simpa [hfiEq, CaFieldEntry.extIdxs] using hldNv0
            have hldExtP : loadVal m4 i64 (L.fieldsPtr + BitVec.ofNat 64 fi * 96#64 + 16#64) =
                some extPtr := by rw [bv64_mul_nat_ofNat 96 fi]; exact hldExtP0
            wp_unfold
            refine ⟨BitVec.ofNat 64 fi, hldFi, L.fieldsPtr, hldFs,
              BitVec.ofNat 64 es.length, hldNv, ?_⟩
            fwhile_vars (μ := fun pos => es.length - pos.toNat)
              (inv := fun pos ml => m4 = ml ∧ pos.toNat ≤ es.length ∧
                ∀ j, j < pos.toNat → ∀ hj : j < es.length, es[j]'hj ≠ extIdx.toNat)
            · rintro ⟨rfl, hposLe, hprev⟩
              refine wp_join_group (fun _ ml => m4 = ml ∧ pos.toNat < es.length ∧
                es[pos.toNat]? = some extIdx.toNat)
                (fun _ _ ml ⟨hm4Eq, hposLt, hposGet⟩ => by
                  subst hm4Eq
                  have hespEq : es[pos.toNat]'hposLt = extIdx.toNat :=
                    Option.some.inj ((List.getElem?_eq_getElem hposLt).symm.trans hposGet)
                  wp_unfold; fbranch hbadPos _hposOk
                  · exfalso; rw [hnvNat] at hbadPos; omega
                  · obtain ⟨ar4b, har4b, hExt4ab, hC4b⟩ := ca_retire_cell_arr1 hStep1.2.2.1
                      (by framecalc using hm4 : (CaCtxFullAt L ctx st1 ar4 cs1 ⋆
                        cell64 fslot (BitVec.ofNat 64 fi) ⋆ array64 eslot [extIdx] ⋆ _) m4)
                    have hMqUnp := ca_init_to_mq_parts hStep1.2.1
                      (by framecalc using hC4b : (CaInitAt st res ⋆ _) m4)
                    obtain ⟨hok0, hok1, hok2, hst2⟩ := ca_store_mq_hdrs
                      (fi := BitVec.ofNat 64 fi) (nv := BitVec.ofNat 64 es.length) hMqUnp
                    obtain ⟨FA1, hSpA1, hReA1⟩ := caCtxFullAt_split_arena
                      (m := storeMem (storeMem (storeMem m4 i64 res (BitVec.ofNat 64 fi))
                        i64 (res + 96#64) (BitVec.ofNat 64 es.length))
                        i64 (res + 136#64) (BitVec.ofNat 64 es.length))
                      (R := cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                        BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
                        cell64 (res + 64#64) 0#64 ⋆ cell64 (res + 72#64) 0#64 ⋆
                        cell64 (res + 80#64) 0#64 ⋆ cell64 (res + 88#64) 0#64 ⋆
                        cell64 (res + 96#64) (BitVec.ofNat 64 es.length) ⋆
                        cell64 (res + 104#64) 0#64 ⋆ cell64 (res + 112#64) 0#64 ⋆
                        cell64 (res + 120#64) 0#64 ⋆ cell64 (res + 128#64) 0#64 ⋆
                        cell64 (res + 136#64) (BitVec.ofNat 64 es.length) ⋆ R)
                      (by framecalc using hst2)
                    refine ⟨hok0, hok1, hok2, ?_⟩
                    have hNumEmp := ca_mpoly_emp_pack (arPtr := L.arenaPtr) (ar := ar4b)
                      (p := res + 64) (nv := BitVec.ofNat 64 es.length)
                      (F := caMqFitFrame FA1 R res (BitVec.ofNat 64 fi) (BitVec.ofNat 64 es.length))
                      (m := storeMem (storeMem (storeMem m4 i64 res (BitVec.ofNat 64 fi))
                        i64 (res + 96#64) (BitVec.ofNat 64 es.length))
                        i64 (res + 136#64) (BitVec.ofNat 64 es.length))
                      (by unfold caMqFitFrame; framecalc using hSpA1)
                    obtain ⟨mAr, mRest0, hu0, hd0, hAr, hRest0⟩ := sep_iff.mp hNumEmp
                    obtain ⟨mAr1, mEmp0, hu1, hd1, hAr1, hEmp0⟩ := sep_iff.mp hAr
                    have hNumEmpD : ((FlintArenaAt L.arenaPtr ar4b ⋆
                        WithDom (fun m0 => ∃ c e : BitVec 64,
                          (cell64 (res + 64#64) c ⋆ cell64 (res + 64#64 + 8#64) e ⋆
                           cell64 (res + 64#64 + 16#64) 0#64 ⋆ cell64 (res + 64#64 + 24#64) 0#64 ⋆
                           cell64 (res + 64#64 + 32#64) (BitVec.ofNat 64 es.length)) m0)
                          (fun k => k ∈ mEmp0)) ⋆
                        caMqFitFrame FA1 R res (BitVec.ofNat 64 fi) (BitVec.ofNat 64 es.length))
                        (storeMem (storeMem (storeMem m4 i64 res (BitVec.ofNat 64 fi))
                          i64 (res + 96#64) (BitVec.ofNat 64 es.length))
                          i64 (res + 136#64) (BitVec.ofNat 64 es.length)) :=
                      sep_iff.mpr ⟨mAr, mRest0, hu0, hd0,
                        sep_iff.mpr ⟨mAr1, mEmp0, hu1, hd1, hAr1, hEmp0, fun _ => Iff.rfl⟩, hRest0⟩
                    refine wp_call_spec hMpFit ?_; dsimp only [vals, Arg.val]
                    refine ⟨ar4b, es.length, (fun k => k ∈ mEmp0),
                      caMqFitFrame FA1 R res (BitVec.ofNat 64 fi) (BitVec.ofNat 64 es.length),
                      har4b, hnvLt, hNumEmpD,
                      fun rcFit ar5 dP' cPtr ePtr alloc csArr esArr m5 hrcFit har5 hExt5 _ => ?_⟩
                    dsimp only [caMqFitFrame]
                    refine ⟨fun h1f hallocGe hallocLt hcsLen hesLen hm5d => ?_, fun h0f hm5d => ?_⟩
                    · subst h1f; fbranch hbadf _hf; · exact absurd hbadf (by decide)
                      have hm5 := sep_mono
                        (P' := cell64 (res + 64#64) cPtr ⋆ cell64 (res + 64#64 + 8#64) ePtr ⋆
                          cell64 (res + 64#64 + 16#64) 0#64 ⋆
                          cell64 (res + 64#64 + 24#64) (BitVec.ofNat 64 alloc) ⋆
                          cell64 (res + 64#64 + 32#64) (BitVec.ofNat 64 es.length) ⋆
                          array64 cPtr csArr ⋆ array (t := i32) ePtr esArr)
                        (fun _ h => h.1) (by framecalc using hm5d : (WithDom _ dP' ⋆ _) m5)
                      wp_unfold
                      have hDenEmp := ca_mpoly_emp_pack (arPtr := L.arenaPtr) (ar := ar5)
                        (p := res + 104) (nv := BitVec.ofNat 64 es.length)
                        (F := caMqOneFrame FA1 R res (BitVec.ofNat 64 fi) cPtr ePtr
                          (BitVec.ofNat 64 alloc) (BitVec.ofNat 64 es.length) csArr esArr)
                        (m := m5) (by unfold caMqOneFrame; framecalc using hm5)
                      refine wp_call_spec hMpOne ?_; dsimp only [vals, Arg.val]
                      refine ⟨st1, ar5, es.length,
                        caMqOneFrame FA1 R res (BitVec.ofNat 64 fi) cPtr ePtr
                          (BitVec.ofNat 64 alloc) (BitVec.ofNat 64 es.length) csArr esArr,
                        hStep1.1, har5, hnvLt, hDenEmp,
                        fun rcO ar6 m6 hrcO har6 hExt6 => ?_⟩
                      dsimp only [caMqOneFrame]; refine ⟨fun h1o hm6 => ?_, fun h0o hm6 => ?_⟩
                      · subst h1o; fbranch hbado _ho; · exact absurd hbado (by decide)
                        have h1le : 1 ≤ alloc := by
                          have : (1 : BitVec 64).toNat = 1 := rfl; omega
                        have hldCptr : loadVal m6 i64 (res + 64#64) = some cPtr :=
                          loadVal_cell64 (by framecalc using hm6)
                        obtain ⟨hokC0, hstC0⟩ := store_array64 (i := 0) 3#64 (by omega)
                          (by framecalc using hm6 : (array64 cPtr csArr ⋆ _) m6)
                        wp_unfold; refine ⟨cPtr, hldCptr, hokC0, ?_⟩
                        fwhile_vars (μ := fun v => es.length - v.toNat)
                          (inv := fun v ml => v.toNat ≤ es.length ∧
                            ∃ esCur : List (BitVec 32), esCur.length = alloc * es.length ∧
                              (∀ k, k < v.toNat → esCur[k]? = some
                                (if k = pos.toNat then 1#32 else 0#32)) ∧
                              (FlintArenaAt L.arenaPtr ar6 ⋆ FA1 ⋆
                               cell64 res (BitVec.ofNat 64 fi) ⋆ cell64 (res + 8#64) 0#64 ⋆
                               BigRat.Slot (res + 16#64) ⋆ region (res + 32#64) 32 ⋆
                               cell64 (res + 64#64) cPtr ⋆ cell64 (res + 72#64) ePtr ⋆
                               cell64 (res + 80#64) 0#64 ⋆
                               cell64 (res + 88#64) (BitVec.ofNat 64 alloc) ⋆
                               cell64 (res + 96#64) (BitVec.ofNat 64 es.length) ⋆
                               array64 cPtr (csArr.set 0 3#64) ⋆ array (t := i32) ePtr esCur ⋆
                               FmpzMpolyAt st1 (res + 104#64)
                                 ⟨es.length, [⟨1, List.replicate es.length 0⟩]⟩ ⋆ R) ml)
                        · rintro ⟨hvLe, esCur, hesCurLen, hesPrev, hml⟩
                          wp_unfold; fbranch hvLt hvGe
                          · rw [hnvNat] at hvLt
                            have hldEp : loadVal ml i64 (res + 72#64) = some ePtr :=
                              loadVal_cell64 (by framecalc using hml)
                            have hvLtArr : v.toNat < esCur.length := by
                              have : 1 * es.length ≤ alloc * es.length :=
                                Nat.mul_le_mul_right _ h1le
                              omega
                            let ev : BitVec 32 := if v.toNat = pos.toNat then 1#32 else 0#32
                            obtain ⟨hokEv, hstEv⟩ := store_array (t := i32) (i := v.toNat) ev
                              (by decide) hvLtArr (by framecalc using hml :
                                (array (t := i32) ePtr esCur ⋆ _) ml)
                            rw [show i32.bytes = 4 from rfl] at hokEv hstEv
                            have hvEq4 : v * (4 : BitVec 64) = BitVec.ofNat 64 (4 * v.toNat) :=
                              calc v * (4 : BitVec 64) = BitVec.ofNat 64 v.toNat * 4#64 := by
                                    rw [bv64_ofNat_toNat_eq]; rfl
                                _ = BitVec.ofNat 64 (4 * v.toNat) := bv64_mul_nat_ofNat 4 v.toNat
                            refine ⟨ePtr, hldEp, ?_⟩
                            fjoin_vars (inv := fun w ml0 => ml = ml0 ∧ w = ev)
                            · rintro ⟨rfl, rfl⟩
                              wp_unfold
                              refine ⟨by rw [show v * 4 = BitVec.ofNat 64 (4 * v.toNat) from hvEq4]
                                         exact hokEv, ?_⟩
                              have hv1 : (v + 1#64).toNat = v.toNat + 1 := by
                                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine hBack (v + 1#64) _ (by omega)
                                ⟨by omega, esCur.set v.toNat ev, by simp [hesCurLen], ?_,
                                  by rw [show v * 4 = BitVec.ofNat 64 (4 * v.toNat) from hvEq4]
                                     framecalc using hstEv⟩
                              intro k hk
                              by_cases hkv : k = v.toNat
                              · subst hkv; simp [List.getElem?_set_self hvLtArr, ev]
                              · rw [List.getElem?_set_ne (by omega)]; exact hesPrev k (by omega)
                            · fbranch hvpEq hvpNe
                              · exact hJ 1#32 ml ⟨rfl, by simp [ev, congrArg BitVec.toNat hvpEq]⟩
                              · exact hJ 0#32 ml ⟨rfl, by
                                  have hne : v.toNat ≠ pos.toNat := fun h =>
                                    hvpNe (BitVec.eq_of_toNat_eq h)
                                  simp [ev, hne]⟩
                          · rw [hnvNat] at hvGe
                            obtain ⟨hokL, hstL⟩ := store_cell64 1#64
                              (by framecalc using hml : (cell64 (res + 80#64) 0#64 ⋆ _) ml)
                            refine ⟨hokL, ?_⟩
                            obtain ⟨numP, denP, hFull, hxwf, hden⟩ :=
                              ca_set_ext_gen_mpoly_finish (m := storeMem ml i64 (res + 80#64) 1#64)
                                hposLt hfiGet hespEq h1le hallocLt hcsLen hesCurLen
                                (fun k hk => hesPrev k (by omega)) (by framecalc using hstL)
                            have hCtx6 := hReA1 ar6 (CaFullAt st1 res (.mpolyQ fi numP denP) ⋆ R)
                              (storeMem ml i64 (res + 80#64) 1#64) (by framecalc using hFull)
                            have hStepAll : CaStep st st1 ar ar6 cs cs1 :=
                              ⟨hStep1.1, hStep1.2.1, har6,
                                ArenaState.Extends.trans hExtAr14 (ArenaState.Extends.trans hExt4ab
                                  (ArenaState.Extends.trans hExt5 hExt6)),
                                hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
                            exact (hQ 1#64 st1 ar6 cs1 (.mpolyQ fi numP denP) _ (Or.inr rfl)
                              hStepAll hExts1).1 rfl hxwf (caFieldScale_of_some hfiGet hfScale) hden
                              (by framecalc using hCtx6)
                        · wp_unfold
                          exact hJ 0#64 _ ⟨Nat.zero_le _, esArr, hesLen,
                            fun _ h => absurd h (Nat.not_lt_zero _), by framecalc using hstC0⟩
                      · subst h0o; fbranch _ho hbado
                        · have hFullSl := ca_mq_one_oom_to_fullSlot (m := m6) hallocLt hcsLen
                            hnvNat hesLen (by framecalc using hm6)
                          have hCtx6 := hReA1 ar6 (CaFullSlot res ⋆ R) m6
                            (by framecalc using hFullSl)
                          have hStep0 : CaStep st st1 ar ar6 cs cs1 :=
                            ⟨hStep1.1, hStep1.2.1, har6,
                              ArenaState.Extends.trans hExtAr14 (ArenaState.Extends.trans hExt4ab
                                (ArenaState.Extends.trans hExt5 hExt6)),
                              hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩
                          exact (hQ 0#64 st1 ar6 cs1 (.rat 0) m6 (Or.inl rfl) hStep0 hExts1).2 rfl
                            (by framecalc using hCtx6)
                        · exact absurd rfl hbado
                    · subst h0f; fbranch _hf hbadf
                      · have hm5 := sep_mono (P' := FmpzMpolySlot (res + 64#64)) (fun _ h => h.1)
                          (by framecalc using hm5d :
                            (WithDom (FmpzMpolySlot (res + 64#64)) dP' ⋆ _) m5)
                        have hFullSl := ca_mq_fit_oom_to_fullSlot (nv := es.length) (m := m5)
                          (by framecalc using hm5)
                        have hCtx5 := hReA1 ar5 (CaFullSlot res ⋆ R) m5 (by framecalc using hFullSl)
                        exact (hQ 0#64 st1 ar5 cs1 (.rat 0) m5 (Or.inl rfl)
                          ⟨hStep1.1, hStep1.2.1, har5,
                            ArenaState.Extends.trans hExtAr14 (ArenaState.Extends.trans hExt4ab
                              hExt5),
                            hStep1.2.2.2.2.1, hStep1.2.2.2.2.2.1, hStep1.2.2.2.2.2.2⟩ hExts1).2 rfl
                          (by framecalc using hCtx5)
                      · exact absurd rfl hbadf)
                (fun Jexit hExit => by
                  wp_unfold; fbranch hposLt hposGe
                  · rw [hnvNat] at hposLt
                    have hposEq : BitVec.ofNat 64 pos.toNat = pos := bv64_ofNat_toNat_eq pos
                    have hldK : loadVal m4 i64 (extPtr + pos * 8#64) =
                        some (BitVec.ofNat 64 (es[pos.toNat]'hposLt)) := by
                      have h0 := hldExtK0 pos.toNat
                        (by simpa [hfiEq, CaFieldEntry.extIdxs] using hposLt)
                      simpa [hposEq, hfiEq, CaFieldEntry.extIdxs] using h0
                    refine ⟨extPtr, hldExtP, BitVec.ofNat 64 (es[pos.toNat]'hposLt), hldK, ?_⟩
                    fbranch hneK heqK
                    · have hneNat : es[pos.toNat]'hposLt ≠ extIdx.toNat := fun h =>
                        hneK (by rw [h, bv64_ofNat_toNat_eq])
                      have hp1 : (pos + 1#64).toNat = pos.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      refine hBack (pos + 1#64) m4 (by omega) ⟨rfl, by omega, fun j hj hjl => ?_⟩
                      by_cases hjp : j = pos.toNat
                      · subst hjp; exact hneNat
                      · exact hprev j (by omega) hjl
                    · have hekLt : es[pos.toNat]'hposLt < 2 ^ 64 := by
                        have h1 := (hwf1.2.2.2.2.2.2.1 _ (List.mem_of_getElem? hfiGet)).2.1
                          _ (List.getElem_mem hposLt)
                        have := hwf1.2.1; have := hwf1.1.2.2.2.2.1; omega
                      have hespEq : es[pos.toNat]'hposLt = extIdx.toNat := by
                        have h1 := congrArg BitVec.toNat heqK
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hekLt] at h1; exact h1
                      exact hExit () m4 ⟨rfl, hposLt,
                        by rw [List.getElem?_eq_getElem hposLt, hespEq]⟩
                  · exfalso; rw [hnvNat] at hposGe
                    simp only [CaFieldEntry.extIdxs] at heInF
                    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem heInF
                    exact hprev j (by omega) hj hjeq)
            · wp_unfold
              exact hJ 0#64 m4 ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          · subst h0; subst hcsEq; fbranch _h hbad
            · obtain ⟨ar4b, har4b, hExt4ab, hC4b⟩ := ca_retire_cell_arr1 hStep1.2.2.1
                (by framecalc using hm4 :
                  (CaCtxFullAt L ctx st1 ar4 cs1 ⋆ cell64 fslot wf0 ⋆ array64 eslot [extIdx] ⋆ _)
                    m4)
              have hSl4 := sep_mono (P' := CaFullSlot res)
                (fun _ hx => caFullAt_to_caFullSlot (caInitAt_to_rat0 hx))
                (by framecalc using hC4b : (CaInitAt st res ⋆ _) m4)
              exact (hQ 0#64 st1 ar4b cs1 (.rat 0) m4 (Or.inl rfl)
                ⟨hStep1.1, hStep1.2.1, har4b, ArenaState.Extends.trans hExtAr14 hExt4ab,
                  CaCtxState.Extends.refl cs1, id, id⟩ rfl).2 rfl (by framecalc using hSl4)
            · exact absurd rfl hbad

end

end LeanQbe.T.Examples.Flint.Proofs
