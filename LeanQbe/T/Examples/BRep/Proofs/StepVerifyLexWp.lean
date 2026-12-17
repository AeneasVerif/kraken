/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepVerify
public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepVerifyMath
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
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# FrameCalc V2.10 WP Proofs — Tier A Lexical Primitives (`1`–`10`) (`StepVerifyLexWp.lean`)

Verifies functions `1`–`10` of `BRep/Src/StepVerify.lean` (`<= std3`, `0` `sorry`,
`100%` `#assert_std3`, FrameCalc V2.10 — zero `maxHeartbeats`):
1. `brep_stepv_skip_ws_wp`
2. `brep_stepv_match_chunk_wp`
3. `brep_stepv_u64_end_wp`
4. `brep_stepv_u64_val_wp`
5. `brep_stepv_skip_str_wp`
6. `brep_stepv_real_info_wp`
7. `brep_stepv_bool_info_wp`
8. `brep_stepv_cmp_lex_wp` (exact biconditional with `stepAsciiBytesLt`)
9. `brep_stepv_pack_kw_wp`
10. `brep_stepv_kw_end_wp`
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
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (ofNat64_toNat_eq)

namespace StepVerifyKit

open LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.BRep.Ref LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit
open scoped LeanQbe.T.FC

public theorem bv64_add1_c {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by c0_grind
public theorem bv64_maxLen_lt_c : stepVMaxLen + 1024 < 2 ^ 64 := by
  unfold stepVMaxLen; omega
public theorem bv64_maxSlots_lt_f : stepVMaxSlots + 1024 < 2 ^ 64 := by
  unfold stepVMaxSlots; omega
public theorem raw_getD_eq_of_load {raw : List UInt8} {i : Nat} (hlt : i < raw.length) {v : Nat}
    (hv : v < 256) (h : BitVec.setWidth 64 (raw[i]'hlt).toBitVec = BitVec.ofNat 64 v) :
    raw.getD i 0 = UInt8.ofNat v := by
  have hN := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (raw[i]'hlt).toBitVec.isLt; omega),
    UInt8.toNat_toBitVec, bv64_ofNat_toNat_sv (by omega)] at hN
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, hN]
  exact (show (UInt8.ofNat v).toNat = v by
    simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt hv]).symm
public theorem slotKind_of_mod64 {ws : List (BitVec 32)} {x : BitVec 32} {k : Nat}
    (h : ws.getD (8 * (x.toNat % 2 ^ 64)) 0#32 = BitVec.ofNat 32 k) (hk : k < 2 ^ 32) :
    slotKind ws x.toNat = k := by
  rw [Nat.mod_eq_of_lt (by have := x.isLt; omega)] at h
  unfold slotKind; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
public theorem wp_peel_fwd1_c {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {J : Cont [i64]} {body : Tup Cont [[i64]] → Expr Val Cont rs}
    (hBody : ∀ (Js : Tup Cont [[i64]]),
      (∀ (v : BitVec 64) (m' : Mem 64), J (v, PUnit.unit) m' → Js.1 (v, PUnit.unit) m') →
      wp Γ Q X (body Js) m) :
    wp Γ Q X (Expr.group (sig := [[i64]])
      (fun _ => Blocks.cons (fun (p : Tup Val [i64]) => Expr.jump J (Arg.var p.1, PUnit.unit))
        Blocks.nil) body) m :=
  fun Js ⟨hJs, _⟩ => hBody Js (fun v m' h => hJs (v, PUnit.unit) m' h)

end StepVerifyKit

open LeanQbe.T.Examples.BRep.Proofs.StepVerifyKit (bv64_add1_c bv64_maxLen_lt_c)

/-! ## 1. Reusable Call Combinators & BitVec Helpers for Tier A (`1`–`10`) -/

private theorem bv64_add2_sv {x : BitVec 64} (h : x.toNat + 2 < 2 ^ 64) :
    (x + 2).toNat = x.toNat + 2 := by c0_grind

private theorem bv64_add3_sv {x : BitVec 64} (h : x.toNat + 3 < 2 ^ 64) :
    (x + 3).toNat = x.toNat + 3 := by c0_grind

private theorem bv64_ushr8_toNat (v : BitVec 64) :
    (v >>> (8 : BitVec 64)).toNat = v.toNat >>> 8 := by c0_grind

public theorem bv64_pack_shr_eq {s : Nat} (hs : s < 64) (x b : BitVec 64)
    (hx : x.toNat < 2 ^ (64 - s)) (hb : b.toNat < 2 ^ s) :
    (((x <<< BitVec.ofNat 64 s) ||| b) >>> BitVec.ofNat 64 s).toNat = x.toNat := by
  have hMod : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEq : ((x <<< BitVec.ofNat 64 s) ||| b) >>> BitVec.ofNat 64 s = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (((x <<< (BitVec.ofNat 64 s).toNat) ||| b) >>> (BitVec.ofNat 64 s).toNat).getLsbD i =
      x.getLsbD i
    rw [hMod, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hlt : s + i < 64
    · have hb0 : b.getLsbD (s + i) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
      have hsub : s + i - s = i := by omega
      have hge : ¬ s + i < s := by omega
      rw [decide_eq_true hlt, decide_eq_false hge, hsub, hb0]; simp
    · have hge2 : 64 - s ≤ i := by omega
      have hx0 : x.getLsbD i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge2))
      have hb0 : b.getLsbD (s + i) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [decide_eq_false hlt, hx0, hb0]; simp
  rw [hEq]

private theorem bv64_and1_le1 (x : BitVec 64) : (x &&& (1 : BitVec 64)).toNat ≤ 1 := by c0_grind

private theorem bv64_pack32n_shr_eq {x b : BitVec 64}
    (hx : x.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((x <<< (32 : Nat) ||| b) >>> 32#64).toNat = x.toNat :=
  bv64_pack_shr_eq (s := 32) (by decide) x b hx hb

private theorem bv64_pack32_shr_eq {x b : BitVec 64}
    (hx : x.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((x <<< 32#64 ||| b) >>> 32#64).toNat = x.toNat :=
  bv64_pack_shr_eq (s := 32) (by decide) x b hx hb

private theorem bv64_pack32o_shr_eq {x b : BitVec 64}
    (hx : x.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    ((x <<< (32 : BitVec 64) ||| b) >>> 32#64).toNat = x.toNat :=
  bv64_pack_shr_eq (s := 32) (by decide) x b hx hb

private theorem byte_toNat_of_sw64 {raw : List UInt8} {i : Nat} (hi : i < raw.length) :
    (BitVec.setWidth 64 (raw[i]'hi).toBitVec).toNat = (raw.getD i 0).toNat := by
  have hgd : raw.getD i 0 = raw[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [hgd, bv8_zext64_toNat_sv, UInt8.toNat_toBitVec]

private theorem byte_toNat_of_sw64_eq {raw : List UInt8} {i j : Nat}
    (hi : i < raw.length) (hij : i = j) :
    (BitVec.setWidth 64 (raw[i]'hi).toBitVec).toNat = (raw.getD j 0).toNat := by
  subst hij; exact byte_toNat_of_sw64 hi

private theorem skipCmt_step_hit {raw : List UInt8} {pc : Nat}
    (hlt : pc + 1 < raw.length) (h42 : raw.getD pc 0 = 42) (h47 : raw.getD (pc + 1) 0 = 47) :
    stepVSkipCmtFuel raw (raw.length - pc) pc = some (pc + 2) := by
  have h1 : raw.length - pc = (raw.length - (pc + 1)) + 1 := by omega
  rw [h1]; unfold stepVSkipCmtFuel; simp only [hlt, ↓reduceIte, h42, h47, and_self]

private theorem skipCmt_step_miss {raw : List UInt8} {pc : Nat}
    (hlt : pc + 1 < raw.length) (hNe : ¬ (raw.getD pc 0 = 42 ∧ raw.getD (pc + 1) 0 = 47)) :
    stepVSkipCmtFuel raw (raw.length - pc) pc =
      stepVSkipCmtFuel raw (raw.length - (pc + 1)) (pc + 1) := by
  have h1 : raw.length - pc = (raw.length - (pc + 1)) + 1 := by omega
  rw [h1]; dsimp only [stepVSkipCmtFuel]; simp only [hlt, ↓reduceIte, hNe]

private theorem skipCmt_stop_none {raw : List UInt8} {pc : Nat} (hge : ¬ (pc + 1 < raw.length)) :
    stepVSkipCmtFuel raw (raw.length - pc) pc = none := by
  cases hf : raw.length - pc with
  | zero => rfl
  | succ f => unfold stepVSkipCmtFuel; simp only [hge, ↓reduceIte]

public theorem wp_call_stepv_skip_ws_det {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hLen : lenBv.toNat = raw.length)
    (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (posBv ≠ stepVErr → r = stepVSkipWsFn raw posBv.toNat) →
      (r = stepVErr ∨ (posBv.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length ∧
        (posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
          raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < r.toNat))) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_skip_ws" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (posBv ≠ stepVErr → r = stepVSkipWsFn raw posBv.toNat) ∧
      (r = stepVErr ∨ (posBv.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length ∧
        (posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
          raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < r.toNat))),
    X, ?_, fun (r, _) _ ⟨hm', hDet, hr⟩ => hm' ▸ hk r hDet hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvSkipWsSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hPos, hm, fun r hDet hr => ⟨rfl, hDet, hr⟩⟩

public theorem wp_call_stepv_skip_ws {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_skip_ws" brepStepvSkipWsSpec)
    (hLen : lenBv.toNat = raw.length)
    (hPos : posBv = stepVErr ∨ posBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = stepVErr ∨ (posBv.toNat ≤ r.toNat ∧ r.toNat ≤ raw.length ∧
        (posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
          raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < r.toNat))) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_skip_ws" (aBuf, aLen, aPos, PUnit.unit) k) m :=
  wp_call_stepv_skip_ws_det hHas hLen hPos hm hB hL hP (fun r _ hr => hk r hr)

public theorem wp_call_stepv_match_chunk {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aPk aN : Arg Val i64} {bufPtr lenBv posBv pkBv nBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_match_chunk" brepStepvMatchChunkSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hPk : aPk.val = pkBv := by rfl)
    (hN : aN.val = nBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = stepVErr ∨ (posBv ≠ stepVErr ∧ r = BitVec.ofNat 64 (posBv.toNat + nBv.toNat) ∧
        stepvChunkMatches raw posBv.toNat pkBv.toNat nBv.toNat)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_match_chunk" (aBuf, aLen, aPos, aPk, aN, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = stepVErr ∨
      (posBv ≠ stepVErr ∧ r = BitVec.ofNat 64 (posBv.toNat + nBv.toNat) ∧
        stepvChunkMatches raw posBv.toNat pkBv.toNat nBv.toNat)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvMatchChunkSpec, vals]; rw [hB, hL, hP, hPk, hN]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_u64_end_det {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      r = stepVU64EndFn raw posBv.toNat →
      (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length ∧
        r.toNat - posBv.toNat ≤ 18 ∧
        ∀ j, posBv.toNat ≤ j → j < r.toNat →
          48 ≤ (raw.getD j 0).toNat ∧ (raw.getD j 0).toNat ≤ 57)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_u64_end" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ r = stepVU64EndFn raw posBv.toNat ∧
      (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length ∧ r.toNat - posBv.toNat ≤ 18 ∧
        ∀ j, posBv.toNat ≤ j → j < r.toNat →
          48 ≤ (raw.getD j 0).toNat ∧ (raw.getD j 0).toNat ≤ 57)),
    X, ?_, fun (r, _) _ ⟨hm', hDet, hr⟩ => hm' ▸ hk r hDet hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvU64EndSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hDet hr => ⟨rfl, hDet, hr⟩⟩

public theorem wp_call_stepv_u64_end {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length ∧
        r.toNat - posBv.toNat ≤ 18)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_u64_end" (aBuf, aLen, aPos, PUnit.unit) k) m :=
  wp_call_stepv_u64_end_det hHas hLen hm hB hL hP fun r _ hr =>
    hk r (hr.imp id fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩)

public theorem wp_call_stepv_u64_val_det {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aEn : Arg Val i64} {bufPtr stBv enBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec)
    (hLe : stBv.toNat ≤ enBv.toNat) (hEn : enBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hE : aEn.val = enBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (enBv.toNat - stBv.toNat ≤ 18 →
        (∀ j, stBv.toNat ≤ j → j < enBv.toNat →
          48 ≤ (raw.getD j 0).toNat ∧ (raw.getD j 0).toNat ≤ 57) →
        r.toNat = stepvU64ValPure raw stBv.toNat enBv.toNat) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_u64_val" (aBuf, aSt, aEn, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧
      (enBv.toNat - stBv.toNat ≤ 18 →
        (∀ j, stBv.toNat ≤ j → j < enBv.toNat →
          48 ≤ (raw.getD j 0).toNat ∧ (raw.getD j 0).toNat ≤ 57) →
        r.toNat = stepvU64ValPure raw stBv.toNat enBv.toNat),
    X, ?_, fun (r, _) _ ⟨hm', hVal⟩ => hm' ▸ hk r hVal, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvU64ValSpec, vals]; rw [hB, hS, hE]
  exact ⟨raw, R, hLe, hEn, hm, fun _ hVal => ⟨rfl, hVal⟩⟩

public theorem wp_call_stepv_u64_val {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aEn : Arg Val i64} {bufPtr stBv enBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec)
    (hLe : stBv.toNat ≤ enBv.toNat) (hEn : enBv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hE : aEn.val = enBv := by rfl)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_u64_val" (aBuf, aSt, aEn, PUnit.unit) k) m :=
  wp_call_stepv_u64_val_det hHas hLe hEn hm hB hS hE (fun r _ => hk r)

public theorem wp_call_stepv_skip_str {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_skip_str" brepStepvSkipStrSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = stepVErr ∨ (posBv.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_skip_str" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = stepVErr ∨
      (posBv.toNat + 2 ≤ r.toNat ∧ r.toNat ≤ raw.length)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvSkipStrSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_real_info {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aFl : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_real_info" brepStepvRealInfoSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = 0#64 ∨ (posBv.toNat < (r >>> 32#64).toNat ∧ (r >>> 32#64).toNat ≤ raw.length)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_real_info" (aBuf, aLen, aPos, aFl, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = 0#64 ∨
      (posBv.toNat < (r >>> 32#64).toNat ∧ (r >>> 32#64).toNat ≤ raw.length)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvRealInfoSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_bool_info {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_bool_info" brepStepvBoolInfoSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64,
      (r = 0#64 ∨ (posBv.toNat + 3 ≤ raw.length ∧ (r >>> 2#64).toNat = posBv.toNat + 3 ∧
        ((r >>> 1#64) &&& 1#64).toNat ≤ 1)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_bool_info" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = 0#64 ∨ (posBv.toNat + 3 ≤ raw.length ∧
      (r >>> 2#64).toNat = posBv.toNat + 3 ∧ ((r >>> 1#64) &&& 1#64).toNat ≤ 1)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvBoolInfoSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

public theorem wp_call_stepv_cmp_lex {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aS1 aL1 aS2 aL2 : Arg Val i64} {bufPtr s1Bv l1Bv s2Bv l2Bv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_cmp_lex" brepStepvCmpLexSpec)
    (h1 : s1Bv.toNat + l1Bv.toNat ≤ raw.length) (h2 : s2Bv.toNat + l2Bv.toNat ≤ raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS1 : aS1.val = s1Bv := by rfl)
    (hL1 : aL1.val = l1Bv := by rfl) (hS2 : aS2.val = s2Bv := by rfl)
    (hL2 : aL2.val = l2Bv := by rfl)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
      (r = 0#64 ↔ stepAsciiBytesLt (byteSlice raw s1Bv.toNat (s1Bv.toNat + l1Bv.toNat))
        (byteSlice raw s2Bv.toNat (s2Bv.toNat + l2Bv.toNat)) = true) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_cmp_lex" (aBuf, aS1, aL1, aS2, aL2, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) ∧
      (r = 0#64 ↔ stepAsciiBytesLt (byteSlice raw s1Bv.toNat (s1Bv.toNat + l1Bv.toNat))
        (byteSlice raw s2Bv.toNat (s2Bv.toNat + l2Bv.toNat)) = true),
    X, ?_, fun (r, _) _ ⟨hm', hD, hIff⟩ => hm' ▸ hk r hD hIff, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvCmpLexSpec, vals]; rw [hB, hS1, hL1, hS2, hL2]
  exact ⟨raw, R, h1, h2, hm, fun r hD hI => ⟨rfl, hD, hI⟩⟩

public theorem wp_call_stepv_pack_kw {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aSt aKl aWi : Arg Val i64} {bufPtr stBv klBv wiBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_pack_kw" brepStepvPackKwSpec)
    (hBnd : stBv.toNat + klBv.toNat ≤ raw.length) (hW : wiBv.toNat ≤ 8)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hS : aSt.val = stBv := by rfl)
    (hK : aKl.val = klBv := by rfl) (hWi : aWi.val = wiBv := by rfl)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepv_pack_kw" (aBuf, aSt, aKl, aWi, PUnit.unit) k) m := by
  refine ⟨fun (_, _) m' => m' = m, X, ?_, fun (r, _) _ hm' => hm' ▸ hk r, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvPackKwSpec, vals]; rw [hB, hS, hK, hWi]
  exact ⟨raw, R, hBnd, hW, hm, fun _ => rfl⟩

public theorem wp_call_stepv_kw_end {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos : Arg Val i64} {bufPtr lenBv posBv : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepv_kw_end" brepStepvKwEndSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (StepVBufAt bufPtr raw ⋆ R) m)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl)
    (hk : ∀ r : BitVec 64, (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length)) →
      wp Γ Q X (k (r, PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64])
      "brep_stepv_kw_end" (aBuf, aLen, aPos, PUnit.unit) k) m := by
  refine ⟨fun (r, _) m' => m' = m ∧ (r = stepVErr ∨ (posBv.toNat < r.toNat ∧ r.toNat ≤ raw.length)),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => hm' ▸ hk r hr, fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepvKwEndSpec, vals]; rw [hB, hL, hP]
  exact ⟨raw, R, hLen, hm, fun r hr => ⟨rfl, hr⟩⟩

/-! ## 2. Tier A WP Proofs (`1`–`10`) -/

/-- 1. `brep_stepv_skip_ws_wp`. -/
public theorem brep_stepv_skip_ws_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvSkipWsSpec xs m Q X → Func.wp Γ brep_stepv_skip_ws.body xs m Q X := by
  dsimp [brep_stepv_skip_ws]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hPosIn, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_skip_ws_body
  sym => fsteps_nogrp; ftactic =>
  rcases hPosIn with rfl | hStart
  · floop_inv
      (inv := fun (p, d, ()) ml => ml = m ∧ p = stepVErr ∧ d = 0)
      (μ := fun (_, _, ()) => 0)
    · fjump; exact ⟨rfl, rfl, rfl⟩
    · rename_i hM hPe hDe; subst hPe hDe
      sym =>
        fsteps
        · ftactic =>
          have hErr : stepVErr.toNat = 2 ^ 64 - 1 := by decide
          omega
        all_goals (ftactic => first | exact fun h => absurd rfl h | exact Or.inl rfl)
  · floop_inv
      (inv := fun (p, d, ()) ml =>
        ml = m ∧ posBv.toNat ≤ p.toNat ∧ p.toNat ≤ raw.length ∧ (d = 0 ∨ d = 1) ∧
        stepVSkipWsFn raw posBv.toNat = stepVSkipWsFn raw p.toNat ∧
        (d = 1 → stepVSkipWsFn raw p.toNat = p) ∧
        (d = 1 → posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
          raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < p.toNat))
      (μ := fun (p, d, ()) => (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
    · fjump
      exact ⟨rfl, Nat.le_refl _, hStart, Or.inl rfl, rfl,
        fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rename_i hM hGe hLe hD hDet hDetStop hCmt
      sym =>
        fsteps_nogrp
        · ftactic =>
          have hLt : p.toNat < raw.length := by omega
          have hd0 : d = 0 := by assumption
          apply wp_load8_buf hBuf hLt
          sym => fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [i64, i64])
            (P := fun (p', d', ()) ml' =>
              ml' = m ∧ posBv.toNat ≤ p'.toNat ∧ p'.toNat ≤ raw.length ∧
              (d' = 0 ∨ d' = 1) ∧
              stepVSkipWsFn raw posBv.toNat = stepVSkipWsFn raw p'.toNat ∧
              (d' = 1 → stepVSkipWsFn raw p'.toNat = p') ∧
              (d' = 1 → posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
                raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < p'.toNat) ∧
              (raw.length - p'.toNat) * 2 + (if d' = 0 then 1 else 0) <
                (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
          · rintro _ ⟨p', d', ⟨⟩⟩ ml' ⟨hml', hG', hL', hD', hDet', hStop', hC', hDec⟩
            dsimp only [Blocks.get]
            exact hM (p', d', ()) ml' hDec ⟨hml', hG', hL', hD', hDet', hStop', hC'⟩
          · intro Jout hJout
            sym => fsteps_nogrp; ftactic =>
            apply wp_join_group (ts := [])
              (P := fun () ml1 => ml1 = m ∧
                ((raw.getD p.toNat 0).toNat = 32 ∨ (raw.getD p.toNat 0).toNat = 9 ∨
                 (raw.getD p.toNat 0).toNat = 13 ∨ (raw.getD p.toNat 0).toNat = 10))
            · intro _ _ ml1 ⟨hml1, hWsByte⟩; rw [hml1]
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hp1 := bv64_add1_c (x := p) (by omega)
                  have hStep := stepVSkipWsFn_step_ws hLt hWsByte
                  exact ⟨rfl, by omega, by omega, hD, by rw [hp1]; exact hDet.trans hStep,
                    fun h => by rw [hd0] at h; exact absurd h (by decide),
                    fun h => by rw [hd0] at h; exact absurd h (by decide),
                    by rw [hp1]; omega⟩
            · intro Jws hJws
              have hByteP := byte_toNat_of_sw64 hLt
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have h : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec = 32 := by assumption
                  exact ⟨rfl, Or.inl (by rw [← hByteP, h]; rfl)⟩
                · ftactic =>
                  have h : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec = 9 := by assumption
                  exact ⟨rfl, Or.inr (Or.inl (by rw [← hByteP, h]; rfl))⟩
                · ftactic =>
                  have h : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec = 13 := by assumption
                  exact ⟨rfl, Or.inr (Or.inr (Or.inl (by rw [← hByteP, h]; rfl)))⟩
                · ftactic =>
                  have h : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec = 10 := by assumption
                  exact ⟨rfl, Or.inr (Or.inr (Or.inr (by rw [← hByteP, h]; rfl)))⟩
                · ftactic =>
                  have hNotWs : ¬ ((raw.getD p.toNat 0).toNat = 32 ∨
                      (raw.getD p.toNat 0).toNat = 9 ∨ (raw.getD p.toNat 0).toNat = 13 ∨
                      (raw.getD p.toNat 0).toNat = 10) := by
                    have h1 : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec ≠ 32 := by assumption
                    have h2 : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec ≠ 9 := by assumption
                    have h3 : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec ≠ 13 := by assumption
                    have h4 : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec ≠ 10 := by assumption
                    rintro (he | he | he | he)
                    · exact h1 (BitVec.eq_of_toNat_eq (by rw [hByteP, he]; rfl))
                    · exact h2 (BitVec.eq_of_toNat_eq (by rw [hByteP, he]; rfl))
                    · exact h3 (BitVec.eq_of_toNat_eq (by rw [hByteP, he]; rfl))
                    · exact h4 (BitVec.eq_of_toNat_eq (by rw [hByteP, he]; rfl))
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (p', d', ()) ml' =>
                      ml' = m ∧ posBv.toNat ≤ p'.toNat ∧ p'.toNat ≤ raw.length ∧
                      (d' = 0 ∨ d' = 1) ∧
                      stepVSkipWsFn raw posBv.toNat = stepVSkipWsFn raw p'.toNat ∧
                      (d' = 1 → stepVSkipWsFn raw p'.toNat = p') ∧
                      (d' = 1 → posBv.toNat + 1 < raw.length → raw.getD posBv.toNat 0 = 47 →
                        raw.getD (posBv.toNat + 1) 0 = 42 → posBv.toNat < p'.toNat) ∧
                      (raw.length - p'.toNat) * 2 + (if d' = 0 then 1 else 0) <
                        (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
                  · rintro _ ⟨p', d', ⟨⟩⟩ ml' hP
                    dsimp only [Blocks.get]
                    exact hJout (p', d', ()) ml' hP
                  · intro Jc hJc
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have h47 : (raw.getD p.toNat 0).toNat = 47 := by
                          have h : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec = 47 :=
                            by assumption
                          rw [← hByteP, h]; rfl
                        have hp1 := bv64_add1_c (x := p) (by omega)
                        have hp1Lt : (p + 1).toNat < raw.length := by c0_grind
                        apply wp_load8_buf hBuf hp1Lt
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have h42 : (raw.getD (p.toNat + 1) 0).toNat = 42 := by
                              have h : BitVec.setWidth 64 (raw[(p + 1).toNat]'hp1Lt).toBitVec =
                                  42 := by assumption
                              have hb := byte_toNat_of_sw64_eq hp1Lt hp1
                              rw [← hb, h]; rfl
                            have hp2 := bv64_add2_sv (x := p) (by omega)
                            have hCmtStep := stepVSkipWsFn_step_cmt (by omega) h47 h42
                            floop_inv
                              (inv := fun (pc, cl, ()) ml2 =>
                                ml2 = m ∧ p.toNat < pc.toNat ∧ pc.toNat ≤ raw.length ∧
                                (cl = 0 ∨ cl = 1) ∧
                                stepVSkipCmtFuel raw (raw.length - (p.toNat + 2)) (p.toNat + 2) =
                                  if cl = 0 then
                                    stepVSkipCmtFuel raw (raw.length - pc.toNat) pc.toNat
                                  else some pc.toNat)
                              (μ := fun (pc, cl, ()) =>
                                (raw.length - pc.toNat) * 2 + (if cl = 0 then 1 else 0))
                            · fjump; exact ⟨rfl, by omega, by omega, Or.inl rfl, by rw [hp2]; rfl⟩
                            · rename_i hM2 hGt2 hLe2 hCl hCmtEq
                              sym =>
                                fsteps
                                · ftactic =>
                                  have hcl0 : cl = 0 := by assumption
                                  have hPc1 := bv64_add1_c (x := pc) (by omega)
                                  have hPc1Lt : (pc + 1).toNat < raw.length := by c0_grind
                                  have hPcLt : pc.toNat < raw.length := by omega
                                  apply wp_load8_buf hBuf hPcLt
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                      have hPc42 : raw.getD pc.toNat 0 = 42 := by
                                        have h : BitVec.setWidth 64 (raw[pc.toNat]'hPcLt).toBitVec =
                                            42 := by assumption
                                        have hb := byte_toNat_of_sw64 hPcLt
                                        exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq
                                          (by rw [UInt8.toNat_toBitVec, ← hb, h]; rfl))
                                      apply wp_load8_buf hBuf hPc1Lt
                                      sym =>
                                        fsteps
                                        · ftactic =>
                                          have hPc2 := bv64_add2_sv (x := pc) (by omega)
                                          have hlt1 : pc.toNat + 1 < raw.length := by c0_grind
                                          change (raw.length - (pc + 2).toNat) * 2 +
                                            (if (1 : BitVec 64) = 0 then 1 else 0) <
                                            (raw.length - pc.toNat) * 2 +
                                            (if cl = 0 then 1 else 0)
                                          rw [hPc2, hcl0]; simp; omega
                                        · ftactic =>
                                          have hPc2 := bv64_add2_sv (x := pc) (by omega)
                                          have hPc47 : raw.getD (pc.toNat + 1) 0 = 47 := by
                                            have h : BitVec.setWidth 64
                                                (raw[(pc + 1).toNat]'hPc1Lt).toBitVec = 47 :=
                                              by assumption
                                            have hb := byte_toNat_of_sw64_eq hPc1Lt hPc1
                                            exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq
                                              (by rw [UInt8.toNat_toBitVec, ← hb, h]; rfl))
                                          have hHit := skipCmt_step_hit (by omega) hPc42 hPc47
                                          simp only [hcl0, ↓reduceIte, hHit] at hCmtEq
                                          exact ⟨rfl, by omega, by omega, Or.inr rfl, by
                                            simp only [show (1 : BitVec 64) ≠ 0 by decide,
                                              ↓reduceIte, hPc2]; exact hCmtEq⟩
                                        · ftactic =>
                                          change (raw.length - (pc + 1).toNat) * 2 + _ < _
                                          rw [hPc1]; omega
                                        · ftactic =>
                                          have hNe47 : raw.getD (pc.toNat + 1) 0 ≠ 47 := by
                                            have h : BitVec.setWidth 64
                                                (raw[(pc + 1).toNat]'hPc1Lt).toBitVec ≠ 47 :=
                                              by assumption
                                            intro heq; apply h
                                            have hb := byte_toNat_of_sw64_eq hPc1Lt hPc1
                                            exact BitVec.eq_of_toNat_eq
                                              (by rw [hb, heq]; rfl)
                                          have hMs := skipCmt_step_miss (by omega)
                                            (fun h => hNe47 h.2)
                                          simp only [hcl0, ↓reduceIte, hMs] at hCmtEq
                                          exact ⟨rfl, by omega, by omega, hCl, by
                                            simp only [hcl0, ↓reduceIte, hPc1]; exact hCmtEq⟩
                                    · ftactic =>
                                      change (raw.length - (pc + 1).toNat) * 2 + _ < _
                                      rw [hPc1]; omega
                                    · ftactic =>
                                      have hNe42 : raw.getD pc.toNat 0 ≠ 42 := by
                                        have h : BitVec.setWidth 64 (raw[pc.toNat]'hPcLt).toBitVec ≠
                                            42 := by assumption
                                        intro heq; apply h
                                        have hb := byte_toNat_of_sw64 hPcLt
                                        exact BitVec.eq_of_toNat_eq (by rw [hb, heq]; rfl)
                                      have hMs := skipCmt_step_miss (by omega) (fun h => hNe42 h.1)
                                      simp only [hcl0, ↓reduceIte, hMs] at hCmtEq
                                      exact ⟨rfl, by omega, by omega, hCl, by
                                        simp only [hcl0, ↓reduceIte, hPc1]; exact hCmtEq⟩
                                · ftactic =>
                                  have hcl1 : cl ≠ 0 := by assumption
                                  simp only [hcl1, ↓reduceIte] at hCmtEq
                                  rw [hCmtEq] at hCmtStep
                                  exact ⟨rfl, by omega, hLe2, Or.inl hd0,
                                    hDet.trans hCmtStep,
                                    fun h => by rw [hd0] at h; exact absurd h (by decide),
                                    fun h => by rw [hd0] at h; exact absurd h (by decide),
                                    by rw [hd0]; simp; omega⟩
                                · ftactic =>
                                  have hcl0 : cl = 0 := by assumption
                                  have hNone := skipCmt_stop_none (raw := raw) (pc := pc.toNat)
                                    (by c0_grind)
                                  simp only [hcl0, ↓reduceIte, hNone] at hCmtEq
                                  rw [hCmtEq] at hCmtStep
                                  exact fun _ => (hDet.trans hCmtStep).symm
                                · ftactic => exact Or.inl rfl
                                · ftactic =>
                                  have hcl1 : cl ≠ 0 := by assumption
                                  simp only [hcl1, ↓reduceIte] at hCmtEq
                                  rw [hCmtEq] at hCmtStep
                                  exact ⟨rfl, by omega, hLe2, Or.inl hd0,
                                    hDet.trans hCmtStep,
                                    fun h => by rw [hd0] at h; exact absurd h (by decide),
                                    fun h => by rw [hd0] at h; exact absurd h (by decide),
                                    by rw [hd0]; simp; omega⟩
                          · ftactic =>
                            have hNe42 : (raw.getD (p.toNat + 1) 0).toNat ≠ 42 := by
                              have h : BitVec.setWidth 64 (raw[(p + 1).toNat]'hp1Lt).toBitVec ≠
                                  42 := by assumption
                              intro heq; apply h
                              have hb := byte_toNat_of_sw64_eq hp1Lt hp1
                              exact BitVec.eq_of_toNat_eq (by rw [hb, heq]; rfl)
                            have hStop := stepVSkipWsFn_stop (raw := raw) (pos := p.toNat)
                              (Or.inr ⟨hNotWs, fun h => hNe42 h.2.2⟩)
                            refine ⟨rfl, hGe, hLe, Or.inr rfl, hDet,
                              fun _ => hStop.trans (ofNat64_toNat_eq p), ?_, by rw [hd0]; simp⟩
                            intro _ h1l h47' h42'
                            by_cases hEqP : posBv.toNat = p.toNat
                            · exfalso; apply hNe42; rw [← hEqP, h42']; rfl
                            · omega
                      · ftactic =>
                        have hNlt1 : ¬ (p.toNat + 1 < raw.length) := by c0_grind
                        have hStop := stepVSkipWsFn_stop (raw := raw) (pos := p.toNat)
                          (Or.inr ⟨hNotWs, fun h => hNlt1 h.2.1⟩)
                        refine ⟨rfl, hGe, hLe, Or.inr rfl, hDet,
                          fun _ => hStop.trans (ofNat64_toNat_eq p), ?_, by rw [hd0]; simp⟩
                        intro _ h1l _ _
                        by_cases hEqP : posBv.toNat = p.toNat
                        · exfalso; apply hNlt1; omega
                        · omega
                      · ftactic =>
                        have hNe47 : (raw.getD p.toNat 0).toNat ≠ 47 := by
                          have h : BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec ≠ 47 :=
                            by assumption
                          intro heq; apply h
                          exact BitVec.eq_of_toNat_eq (by rw [hByteP, heq]; rfl)
                        have hStop := stepVSkipWsFn_stop (raw := raw) (pos := p.toNat)
                          (Or.inr ⟨hNotWs, fun h => hNe47 h.1⟩)
                        refine ⟨rfl, hGe, hLe, Or.inr rfl, hDet,
                          fun _ => hStop.trans (ofNat64_toNat_eq p), ?_, by rw [hd0]; simp⟩
                        intro _ h1l h47' _
                        by_cases hEqP : posBv.toNat = p.toNat
                        · exfalso; apply hNe47; rw [← hEqP, h47']; rfl
                        · omega
        · ftactic =>
          have hd1 : d ≠ 0 := by assumption
          have hdEq : d = 1 := hD.resolve_left hd1
          exact fun _ => (hDet.trans (hDetStop hdEq)).symm
        · ftactic =>
          have hd1 : d ≠ 0 := by assumption
          have hdEq : d = 1 := hD.resolve_left hd1
          exact Or.inr ⟨hGe, hLe, fun h1l h47 h42 => hCmt hdEq h1l h47 h42⟩
        · ftactic =>
          have hStop := stepVSkipWsFn_stop (raw := raw) (pos := p.toNat) (Or.inl (by omega))
          exact fun _ => (hDet.trans (hStop.trans (ofNat64_toNat_eq p))).symm
        · ftactic =>
          exact Or.inr ⟨hGe, hLe, fun h1l _ _ => by omega⟩

/-- 2. `brep_stepv_match_chunk_wp`. -/
public theorem brep_stepv_match_chunk_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvMatchChunkSpec xs m Q X →
      Func.wp Γ brep_stepv_match_chunk.body xs m Q X := by
  dsimp [brep_stepv_match_chunk]
  rintro ⟨bufPtr, lenBv, posBv, pkBv, nBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_match_chunk_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact Or.inl rfl)
    · ftactic =>
      have hNeErr : posBv ≠ stepVErr := by assumption
      have hNLe8 : nBv.toNat ≤ 8 := by c0_grind
      have hNLeL : nBv.toNat ≤ raw.length := by omega
      have hPosLe : posBv.toNat + nBv.toNat ≤ raw.length := by c0_grind
      floop_inv
        (inv := fun (k, v, ()) ml =>
          ml = m ∧ k.toNat ≤ nBv.toNat ∧ v.toNat = pkBv.toNat >>> (8 * k.toNat) ∧
          ∀ j, j < k.toNat → (raw.getD (posBv.toNat + j) 0).toNat =
            (pkBv.toNat >>> (8 * j)) % 256)
        (μ := fun (k, _, ()) => nBv.toNat - k.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, by simp, fun j hj => by c0_grind⟩
      · rename_i hM hKLe hV hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hKLt : k.toNat < nBv.toNat := by omega
            have hIdx : (posBv + k).toNat = posBv.toNat + k.toNat :=
              bv64_add_toNat_sv (by omega)
            have hIdxLt : (posBv + k).toNat < raw.length := by omega
            apply wp_load8_buf hBuf hIdxLt
            sym =>
              fsteps_nogrp
              · ftactic => exact Or.inl rfl
              · ftactic =>
                have hk1 := bv64_add1_c (x := k) (by omega)
                change nBv.toNat - (k + 1).toNat < nBv.toNat - k.toNat; rw [hk1]; omega
              · ftactic =>
                have hk1 := bv64_add1_c (x := k) (by omega)
                have hv8 : (v >>> (8 : BitVec 64)).toNat = pkBv.toNat >>> (8 * (k.toNat + 1)) := by
                  rw [bv64_ushr8_toNat, hV, ← Nat.shiftRight_add,
                    show 8 * k.toNat + 8 = 8 * (k.toNat + 1) by omega]
                have hByte : (raw.getD (posBv.toNat + k.toNat) 0).toNat =
                    (pkBv.toNat >>> (8 * k.toNat)) % 256 := by
                  have hEq : BitVec.setWidth 64
                      (raw[(posBv.toNat + k.toNat) % 2 ^ 64]'(by
                        rw [Nat.mod_eq_of_lt (by omega)]; omega)).toBitVec =
                      v &&& (255 : BitVec 64) := by assumption
                  have hTn := congrArg BitVec.toNat hEq
                  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
                    have := (raw[(posBv.toNat + k.toNat) % 2 ^ 64]'(by
                      rw [Nat.mod_eq_of_lt (by omega)]; omega)).toBitVec.isLt
                    omega), UInt8.toNat_toBitVec, BitVec.toNat_and,
                    show (255 : BitVec 64).toNat = 255 from rfl,
                    Nat.and_two_pow_sub_one_eq_mod v.toNat 8, hV] at hTn
                  have hlt2 : posBv.toNat + k.toNat < raw.length := by omega
                  have hgd : raw.getD (posBv.toNat + k.toNat) 0 = raw[posBv.toNat +
                    k.toNat]'hlt2 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]; rfl
                  rw [hgd]
                  simpa [Nat.mod_eq_of_lt (show posBv.toNat + k.toNat < 2 ^ 64 by omega)] using hTn
                refine ⟨rfl, by omega, by rw [hk1]; exact hv8, fun j hj => ?_⟩
                rw [hk1] at hj
                by_cases hjk : j = k.toNat
                · subst hjk; exact hByte
                · exact hPrev j (by omega)
          · ftactic =>
            have hKEq : k.toNat = nBv.toNat := by omega
            have hResEq : posBv + nBv = BitVec.ofNat 64 (posBv.toNat + nBv.toNat) := rfl
            exact Or.inr ⟨hNeErr, hResEq, hNLe8, hPosLe, fun j hj => hPrev j (by omega)⟩

/-- 3. `brep_stepv_u64_end_wp`. -/
public theorem brep_stepv_u64_end_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvU64EndSpec xs m Q X → Func.wp Γ brep_stepv_u64_end.body xs m Q X := by
  dsimp [brep_stepv_u64_end]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_u64_end_body
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (p, d, ()) ml =>
      ml = m ∧ posBv.toNat ≤ p.toNat ∧ (p = posBv ∨ p.toNat ≤ raw.length) ∧
      p.toNat - posBv.toNat ≤ 18 ∧ (d = 0 ∨ d = 1) ∧
      (∀ k, posBv.toNat ≤ k → k < p.toNat →
        48 ≤ (raw.getD k 0).toNat ∧ (raw.getD k 0).toNat ≤ 57) ∧
      stepVU64EndFn raw posBv.toNat =
        stepVU64EndFuel raw posBv.toNat (19 - (p.toNat - posBv.toNat)) p.toNat ∧
      (d = 1 → ¬ (p.toNat < raw.length ∧
        48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57)))
    (μ := fun (p, d, ()) =>
      (if p.toNat ≤ raw.length then (raw.length - p.toNat) * 2 else 0) +
      (if d = 0 then 1 else 0))
  · fjump
    exact ⟨rfl, Nat.le_refl _, Or.inl rfl, by omega, Or.inl rfl,
      fun _ h1 h2 => by omega, by simp [stepVU64EndFn], fun h => absurd h (by decide)⟩
  · rename_i hM hGe hBound hDiff hD hDigs hDet hStop
    sym =>
      fsteps
      · ftactic =>
        have hLt : p.toNat < raw.length := by omega
        apply wp_load8_buf hBuf hLt
        have hByteP := byte_toNat_of_sw64 hLt
        have hFuel : 19 - (p.toNat - posBv.toNat) = (18 - (p.toNat - posBv.toNat)) + 1 := by omega
        sym =>
          fsteps
          · ftactic =>
            have hDigP : 48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57 := by
              rw [← hByteP]
              have h1 : ¬ (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat <
                  (48 : BitVec 64).toNat := by c0_grind
              have h2 : ¬ (57 : BitVec 64).toNat <
                  (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat := by c0_grind
              have h48 : (48 : BitVec 64).toNat = 48 := rfl
              have h57 : (57 : BitVec 64).toNat = 57 := rfl
              omega
            have hp1 := bv64_add1_c (x := p) (by omega)
            have hGt18 : p.toNat + 1 - posBv.toNat > 18 := by
              have hc : (18 : BitVec 64).toNat < ((p + 1) - posBv).toNat := by c0_grind
              have hSub : ((p + 1) - posBv).toNat = p.toNat + 1 - posBv.toNat := by c0_grind
              c0_grind
            rw [hFuel] at hDet; unfold stepVU64EndFuel at hDet
            simp only [hLt, hDigP.1, hDigP.2, and_self, ↓reduceIte, hGt18] at hDet
            exact hDet.symm
          · ftactic => exact Or.inl rfl
          · ftactic =>
            have hp1 := bv64_add1_c (x := p) (by omega)
            change (if (p + 1).toNat ≤ raw.length then (raw.length - (p + 1).toNat) * 2 else 0) +
              (if d = 0 then 1 else 0) < _; rw [hp1]; split <;> split <;> omega
          · ftactic =>
            have hp1 := bv64_add1_c (x := p) (by omega)
            have hDigP : 48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57 := by
              rw [← hByteP]
              have h1 : ¬ (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat <
                  (48 : BitVec 64).toNat := by c0_grind
              have h2 : ¬ (57 : BitVec 64).toNat <
                  (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat := by c0_grind
              have h48 : (48 : BitVec 64).toNat = 48 := rfl
              have h57 : (57 : BitVec 64).toNat = 57 := rfl
              omega
            have hLe18 : p.toNat + 1 - posBv.toNat ≤ 18 := by
              have hc : ¬ (18 : BitVec 64).toNat < ((p + 1) - posBv).toNat := by c0_grind
              have hSub : ((p + 1) - posBv).toNat = p.toNat + 1 - posBv.toNat := by c0_grind
              c0_grind
            rw [hFuel] at hDet; unfold stepVU64EndFuel at hDet
            simp only [hLt, hDigP.1, hDigP.2, and_self, ↓reduceIte,
              show ¬ p.toNat + 1 - posBv.toNat > 18 by omega] at hDet
            have hF2 : 18 - (p.toNat - posBv.toNat) = 19 - ((p + 1).toNat - posBv.toNat) := by
              rw [hp1]; omega
            refine ⟨rfl, by omega, Or.inr (by omega), by rw [hp1]; exact hLe18, hD,
              fun k hk1 hk2 => ?_, by rw [← hF2, hp1]; exact hDet,
              fun h => by have hd0 : d = 0 := by assumption
                          exact absurd (hd0.symm.trans h) (by decide)⟩
            rw [hp1] at hk2
            by_cases hkp : k = p.toNat
            · subst hkp; exact hDigP
            · exact hDigs k hk1 (by omega)
          · ftactic =>
            have h01 : d = 0 := by assumption
            change _ + (if (1 : BitVec 64) = 0 then 1 else 0) < _ + (if d = 0 then 1 else 0)
            rw [h01]; simp
          · ftactic =>
            have hNotDig : ¬ (p.toNat < raw.length ∧
                48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57) := by
              intro ⟨_, _, h2⟩
              have hGt : (57 : BitVec 64).toNat <
                  (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat := by c0_grind
              have h57 : (57 : BitVec 64).toNat = 57 := rfl
              rw [hByteP] at hGt; omega
            exact ⟨rfl, hGe, hBound, hDiff, Or.inr rfl, hDigs, hDet, fun _ => hNotDig⟩
          · ftactic =>
            have h01 : d = 0 := by assumption
            change _ + (if (1 : BitVec 64) = 0 then 1 else 0) < _ + (if d = 0 then 1 else 0)
            rw [h01]; simp
          · ftactic =>
            have hNotDig : ¬ (p.toNat < raw.length ∧
                48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57) := by
              intro ⟨_, h1, _⟩
              have hLt48 : (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec).toNat <
                  (48 : BitVec 64).toNat := by c0_grind
              have h48 : (48 : BitVec 64).toNat = 48 := rfl
              rw [hByteP] at hLt48; omega
            exact ⟨rfl, hGe, hBound, hDiff, Or.inr rfl, hDigs, hDet, fun _ => hNotDig⟩
      · ftactic =>
        have hEqP : p = posBv := by assumption
        have hFuel : 19 - (p.toNat - posBv.toNat) = (18 - (p.toNat - posBv.toNat)) + 1 := by omega
        have hNotD : ¬ (p.toNat < raw.length ∧
            48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57) :=
          hStop (hD.resolve_left (by assumption))
        rw [hFuel] at hDet; unfold stepVU64EndFuel at hDet
        simp only [hNotD, ↓reduceIte] at hDet
        simp only [hEqP, ↓reduceIte] at hDet
        exact hDet.symm
      · ftactic => exact Or.inl rfl
      · ftactic =>
        have hNe : p ≠ posBv := by assumption
        have hFuel : 19 - (p.toNat - posBv.toNat) = (18 - (p.toNat - posBv.toNat)) + 1 := by omega
        have hNotD : ¬ (p.toNat < raw.length ∧
            48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57) :=
          hStop (hD.resolve_left (by assumption))
        rw [hFuel] at hDet; unfold stepVU64EndFuel at hDet
        simp only [hNotD, ↓reduceIte, show p.toNat ≠ posBv.toNat by
          intro heq; exact hNe (BitVec.eq_of_toNat_eq heq)] at hDet
        exact (hDet.trans (ofNat64_toNat_eq p)).symm
      · ftactic =>
        have hNe : p ≠ posBv := by assumption
        have hLe : p.toNat ≤ raw.length := hBound.resolve_left hNe
        have hGt : posBv.toNat < p.toNat :=
          Classical.byContradiction fun hng => hNe (BitVec.eq_of_toNat_eq (by omega))
        exact Or.inr ⟨hGt, hLe, hDiff, hDigs⟩
      · ftactic =>
        have hEqP : p = posBv := by assumption
        have hFuel : 19 - (p.toNat - posBv.toNat) = (18 - (p.toNat - posBv.toNat)) + 1 := by omega
        have hNotD : ¬ (p.toNat < raw.length ∧
            48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57) := by
          intro h; omega
        rw [hFuel] at hDet; unfold stepVU64EndFuel at hDet
        simp only [hNotD, ↓reduceIte] at hDet
        simp only [hEqP, ↓reduceIte] at hDet
        exact hDet.symm
      · ftactic => exact Or.inl rfl
      · ftactic =>
        have hNe : p ≠ posBv := by assumption
        have hFuel : 19 - (p.toNat - posBv.toNat) = (18 - (p.toNat - posBv.toNat)) + 1 := by omega
        have hNotD : ¬ (p.toNat < raw.length ∧
            48 ≤ (raw.getD p.toNat 0).toNat ∧ (raw.getD p.toNat 0).toNat ≤ 57) := by
          intro h; omega
        rw [hFuel] at hDet; unfold stepVU64EndFuel at hDet
        simp only [hNotD, ↓reduceIte, show p.toNat ≠ posBv.toNat by
          intro heq; exact hNe (BitVec.eq_of_toNat_eq heq)] at hDet
        exact (hDet.trans (ofNat64_toNat_eq p)).symm
      · ftactic =>
        have hNe : p ≠ posBv := by assumption
        have hLe : p.toNat ≤ raw.length := hBound.resolve_left hNe
        have hGt : posBv.toNat < p.toNat :=
          Classical.byContradiction fun hng => hNe (BitVec.eq_of_toNat_eq (by omega))
        exact Or.inr ⟨hGt, hLe, hDiff, hDigs⟩

/-- 4. `brep_stepv_u64_val_wp`. -/
public theorem brep_stepv_u64_val_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvU64ValSpec xs m Q X → Func.wp Γ brep_stepv_u64_val.body xs m Q X := by
  dsimp [brep_stepv_u64_val]
  rintro ⟨bufPtr, stBv, enBv, ⟨⟩⟩ m Q X ⟨raw, R, hLe, hEn, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_u64_val_body
  sym => fsteps_nogrp; ftactic =>
  floop_inv
    (inv := fun (acc, i, ()) ml =>
      ml = m ∧ stBv.toNat ≤ i.toNat ∧ i.toNat ≤ enBv.toNat ∧
      (enBv.toNat - stBv.toNat ≤ 18 →
        (∀ k, stBv.toNat ≤ k → k < enBv.toNat →
          48 ≤ (raw.getD k 0).toNat ∧ (raw.getD k 0).toNat ≤ 57) →
        acc.toNat = stepvU64ValPure raw stBv.toNat i.toNat))
    (μ := fun (_, i, ()) => enBv.toNat - i.toNat)
  · fjump
    exact ⟨rfl, Nat.le_refl _, hLe, fun _ _ => by unfold stepvU64ValPure byteSlice; simp⟩
  · rename_i hM hiGe hiLe hAcc
    sym =>
      fsteps_nogrp
      · ftactic =>
        have hiLt : i.toNat < raw.length := by omega
        apply wp_load8_buf hBuf hiLt
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hi1 := bv64_add1_c (x := i) (by omega)
            change enBv.toNat - (i + 1).toNat < enBv.toNat - i.toNat; rw [hi1]; omega
          · ftactic =>
            have hi1 := bv64_add1_c (x := i) (by omega)
            refine ⟨rfl, by omega, by omega, fun h18 hDig => ?_⟩
            rw [hi1, stepvU64ValPure_snoc raw hiGe hiLt]
            have hAccEq := hAcc h18 hDig
            have hPow := stepvU64ValPure_lt_pow10 raw hiGe (by omega)
              (fun k hk1 hk2 => hDig k hk1 (by omega))
            have hPow17 : 10 ^ (i.toNat - stBv.toNat) ≤ 10 ^ 17 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hDi := hDig i.toNat hiGe (by omega)
            have hByte := byte_toNat_of_sw64 hiLt
            have hBSub : (BitVec.setWidth 64 (raw[i.toNat]'hiLt).toBitVec -
                (48 : BitVec 64)).toNat = (raw.getD i.toNat 0).toNat - 48 := by
              rw [BitVec.toNat_sub, hByte, show (48 : BitVec 64).toNat = 48 from rfl]
              omega
            have hMul : (acc * (10 : BitVec 64)).toNat = acc.toNat * 10 := by
              rw [BitVec.toNat_mul, show (10 : BitVec 64).toNat = 10 from rfl, Nat.mod_eq_of_lt]
              omega
            rw [BitVec.toNat_add, hMul, hBSub, hAccEq, Nat.mod_eq_of_lt]
            omega
      · ftactic =>
        have hiEq : i.toNat = enBv.toNat := by omega
        exact fun h18 hDig => by rw [← hiEq]; exact hAcc h18 hDig

/-- 5. `brep_stepv_skip_str_wp`. -/
public theorem brep_stepv_skip_str_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvSkipStrSpec xs m Q X → Func.wp Γ brep_stepv_skip_str.body xs m Q X := by
  dsimp [brep_stepv_skip_str]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_skip_str_body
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
            (inv := fun (p, ()) ml => ml = m ∧ posBv.toNat + 1 ≤ p.toNat ∧ p.toNat ≤ raw.length)
            (μ := fun (p, ()) => raw.length - p.toNat)
          · fjump; exact ⟨rfl, by omega, by omega⟩
          · rename_i hM hGe hLe
            sym =>
              fsteps
              · ftactic =>
                have hpLt : p.toNat < raw.length := by omega
                apply wp_load8_buf hBuf hpLt
                sym =>
                  fsteps
                  · ftactic =>
                    have h1 := bv64_add1_c (x := p) (by omega)
                    have h1Lt : (p + 1).toNat < raw.length := by c0_grind
                    apply wp_load8_buf hBuf h1Lt
                    sym =>
                      fsteps
                      · ftactic =>
                        have h2 := bv64_add2_sv (x := p) (by omega)
                        change raw.length - (p + 2).toNat < raw.length - p.toNat
                        rw [h2]; omega
                      · ftactic =>
                        have h2 := bv64_add2_sv (x := p) (by omega)
                        exact ⟨rfl, by omega, by omega⟩
                      · ftactic =>
                        have h1 := bv64_add1_c (x := p) (by omega)
                        exact Or.inr ⟨by omega, by omega⟩
                  · ftactic =>
                    have h1 := bv64_add1_c (x := p) (by omega)
                    exact Or.inr ⟨by omega, by omega⟩
                  · ftactic =>
                    have h1 := bv64_add1_c (x := p) (by omega)
                    change raw.length - (p + 1).toNat < raw.length - p.toNat
                    rw [h1]; omega
                  · ftactic =>
                    have h1 := bv64_add1_c (x := p) (by omega)
                    exact ⟨rfl, by omega, by omega⟩
              · ftactic => exact Or.inl rfl

/-- 6. `brep_stepv_real_info_wp`. -/
public theorem brep_stepv_real_info_wp (Γ : Env)
    (hEnd : Γ.Has "brep_stepv_u64_end" brepStepvU64EndSpec)
    (hVal : Γ.Has "brep_stepv_u64_val" brepStepvU64ValSpec) :
    ∀ xs m Q X, brepStepvRealInfoSpec xs m Q X →
      Func.wp Γ brep_stepv_real_info.body xs m Q X := by
  dsimp [brep_stepv_real_info]
  rintro ⟨bufPtr, lenBv, posBv, flBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_real_info_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load8_buf hBuf hPosLt
      sym => fsteps_nogrp; ftactic =>
      -- Join after optional leading '+' / '-'
      apply wp_join_group (ts := [i64, i64])
        (P := fun (p0, _neg, ()) ml0 =>
          ml0 = m ∧ posBv.toNat ≤ p0.toNat ∧ p0.toNat ≤ raw.length)
      · rintro _ ⟨p0, neg, ⟨⟩⟩ ml0 ⟨hml0, hGe0, hLe0⟩; rw [hml0]
        dsimp only [Blocks.get]
        sym => fsteps_nogrp; ftactic =>
        -- Loop 1: integer digits `(p, int_digits, started, lead9, sig_cnt, exp10, d1)`
        floop_inv
          (inv := fun (p, idig, _st, _l9, sc, _ex, d1, ()) ml1 =>
            ml1 = m ∧ posBv.toNat ≤ p.toNat ∧ p.toNat ≤ raw.length ∧
            (idig ≠ 0 → posBv.toNat < p.toNat) ∧ sc.toNat ≤ 9 ∧ (d1 = 0 ∨ d1 = 1))
          (μ := fun (p, _, _, _, _, _, d1, ()) =>
            (raw.length - p.toNat) * 2 + (if d1 = 0 then 1 else 0))
        · fjump
          exact ⟨rfl, hGe0, hLe0, fun h => absurd rfl h, Nat.zero_le _, Or.inl rfl⟩
        · rename_i hM1 hGe1 hLe1 hDig1 hSc1 hD1
          sym =>
            fsteps_nogrp
            ftactic =>
              -- Loop 1 exit join `Js` for `while (pos < len && d1 == 0)`
              apply wp_join_group (ts := [])
                (P := fun () mlE => mlE = m)
              · intro _ _ mlE hmlE; rw [hmlE]
                dsimp only [Blocks.get]
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                    have hGt1 : posBv.toNat < p.toNat := hDig1 (by assumption)
                    -- Join after optional '.'
                    apply wp_join_group (ts := [i64, i64])
                      (P := fun (p2, _hd, ()) ml2 =>
                        ml2 = m ∧ posBv.toNat < p2.toNat ∧ p2.toNat ≤ raw.length)
                    · rintro _ ⟨p2, hd, ⟨⟩⟩ ml2 ⟨hml2, hGt2, hLe2⟩; rw [hml2]
                      sym => fsteps_nogrp; ftactic =>
                      -- Loop 2: fractional digits `(p, started, lead9, sig_cnt, exp10, fz, d2)`
                      floop_inv
                        (inv := fun (pf, _st2, _l92, sc2, _ex2, _fz, d2, ()) ml3 =>
                          ml3 = m ∧ posBv.toNat < pf.toNat ∧ pf.toNat ≤ raw.length ∧
                          sc2.toNat ≤ 9 ∧ (d2 = 0 ∨ d2 = 1))
                        (μ := fun (pf, _, _, _, _, _, d2, ()) =>
                          (raw.length - pf.toNat) * 2 + (if d2 = 0 then 1 else 0))
                      · fjump; exact ⟨rfl, hGt2, hLe2, hSc1, Or.inl rfl⟩
                      · rename_i hM2 hGtF hLeF hSc2 hD2
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            -- Loop 2 exit join `Js`
                            apply wp_join_group (ts := [])
                              (P := fun () mlE2 => mlE2 = m)
                            · intro _ _ mlE2 hmlE2; rw [hmlE2]
                              dsimp only [Blocks.get]
                              sym => fsteps_nogrp; ftactic =>
                              -- Join after optional exponent `E`/`e`
                              apply wp_join_group (ts := [i64, i64])
                                (P := fun (pe, _exf, ()) mle =>
                                  mle = m ∧ posBv.toNat < pe.toNat ∧ pe.toNat ≤ raw.length)
                              · rintro _ ⟨pe, exf, ⟨⟩⟩ mle ⟨hmle, hGte, hLee⟩; rw [hmle]
                                sym => fsteps_nogrp; ftactic =>
                                -- Loop 3: normalize `sig_cnt` to 9
                                floop_inv
                                  (inv := fun (_l93, sc3, ()) ml4 => ml4 = m ∧ sc3.toNat ≤ 9)
                                  (μ := fun (_, sc3, ()) => 9 - sc3.toNat)
                                · fjump; exact ⟨rfl, hSc2⟩
                                · rename_i hM3 hSc3
                                  sym =>
                                    fsteps
                                    · ftactic =>
                                      have hsc1 := bv64_add1_c (x := sc3) (by omega)
                                      change 9 - (sc3 + 1).toNat < 9 - sc3.toNat; c0_grind
                                    · ftactic =>
                                      have hsc1 := bv64_add1_c (x := sc3) (by omega)
                                      exact ⟨rfl, by c0_grind⟩
                                    all_goals (ftactic =>
                                      have hPeLt : pe.toNat < 2 ^ 32 := by
                                        unfold stepVMaxLen at hMax; omega
                                      refine Or.inr ⟨?_, ?_⟩
                                      · first
                                        | (rw [bv64_pack32n_shr_eq hPeLt]; exact hGte; decide)
                                        | (rw [bv64_pack32_shr_eq hPeLt]; exact hGte; decide)
                                        | (rw [bv64_pack32o_shr_eq hPeLt]; exact hGte; decide)
                                      · first
                                        | (rw [bv64_pack32n_shr_eq hPeLt]; exact hLee; decide)
                                        | (rw [bv64_pack32_shr_eq hPeLt]; exact hLee; decide)
                                        | (rw [bv64_pack32o_shr_eq hPeLt]; exact hLee; decide))
                              · intro Je hJe
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hpfLt : pf.toNat < raw.length := by omega
                                    apply wp_load8_buf hBuf hpfLt
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        -- Join `Jise` for `is_e` after `ce == 'E' / 'e'`
                                        apply wp_join_group (ts := [i64])
                                          (P := fun (_ise, ()) mli => mli = m)
                                        · rintro _ ⟨ise, ⟨⟩⟩ mli hmli; rw [hmli]
                                          try dsimp only [Blocks.get]
                                          apply wp_join_group (ts := [i64, i64])
                                            (P := fun (pe, _exf, ()) mle2 =>
                                              mle2 = m ∧ posBv.toNat < pe.toNat ∧
                                              pe.toNat ≤ raw.length)
                                          · rintro _ ⟨pe, exf, ⟨⟩⟩ mle2 ⟨hmle2, hGte2, hLee2⟩
                                            rw [hmle2]
                                            exact hJe (pe, exf, ()) m ⟨rfl, hGte2, hLee2⟩
                                          · intro Jx hJx
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                have hp1 := bv64_add1_c (x := pf) (by omega)
                                                -- Join after optional exponent sign
                                                apply wp_join_group (ts := [i64, i64])
                                                  (P := fun (ps, _eneg, ()) mls =>
                                                    mls = m ∧ posBv.toNat < ps.toNat ∧
                                                    ps.toNat ≤ raw.length)
                                                · rintro _ ⟨ps, eneg, ⟨⟩⟩ mls ⟨hmls, hGts, hLes⟩
                                                  rw [hmls]
                                                  try dsimp only [Blocks.get]
                                                  sym => fsteps_nogrp; ftactic =>
                                                  apply wp_call_stepv_u64_end hEnd hLen hm
                                                  intro ee hee
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => exact Or.inl rfl
                                                    · ftactic =>
                                                      rcases hee with hE | ⟨hGtE, hLeE, _⟩
                                                      · exact absurd hE (by assumption)
                                                      · dsimp only [Arg.val] at hGtE ⊢
                                                        apply wp_call_stepv_u64_val
                                                          (stBv := ps) hVal
                                                          (by omega) hLeE hm
                                                        intro ev
                                                        sym =>
                                                          fsteps
                                                          all_goals (ftactic =>
                                                            exact ⟨rfl, by omega, hLeE⟩)
                                                · intro Js hJs
                                                  sym =>
                                                    fsteps
                                                    all_goals try (ftactic =>
                                                      exact (⟨rfl, by omega, by omega⟩ :
                                                        m = m ∧ posBv.toNat < (pf + 1).toNat ∧
                                                        (pf + 1).toNat ≤ raw.length))
                                                    all_goals try (ftactic => omega)
                                                    all_goals (ftactic =>
                                                      have hp1Lt : (pf + 1).toNat < raw.length :=
                                                        by c0_grind
                                                      apply wp_load8_buf hBuf hp1Lt
                                                      sym =>
                                                        fsteps
                                                        all_goals try (ftactic =>
                                                          have hp2 := bv64_add1_c
                                                            (x := pf + 1) (by omega)
                                                          exact (⟨rfl, by omega, by omega⟩ :
                                                            m = m ∧
                                                            posBv.toNat < (pf + 1 + 1).toNat ∧
                                                            (pf + 1 + 1).toNat ≤ raw.length))
                                                        all_goals try (ftactic =>
                                                          exact (⟨rfl, by omega, by omega⟩ :
                                                            m = m ∧
                                                            posBv.toNat < (pf + 1).toNat ∧
                                                            (pf + 1).toNat ≤ raw.length))
                                                        all_goals try (ftactic => omega)
                                                        all_goals (ftactic =>
                                                          apply wp_load8_buf hBuf hp1Lt
                                                          sym =>
                                                            fsteps
                                                            all_goals (ftactic =>
                                                              have hp2 := bv64_add1_c
                                                                (x := pf + 1) (by omega)
                                                              exact ⟨rfl, by omega, by omega⟩)))
                                              · ftactic => exact ⟨rfl, hGtF, hLeF⟩
                                        · intro Jise hJise
                                          sym =>
                                            fsteps
                                            all_goals (ftactic => exact rfl)
                                  · ftactic => exact ⟨rfl, hGtF, hLeF⟩
                            · intro Je2 hJe2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                  have hpfLt : pf.toNat < raw.length := by omega
                                  have hd20 : d2 = 0 := by assumption
                                  apply wp_load8_buf hBuf hpfLt
                                  sym =>
                                    fsteps
                                    all_goals (ftactic =>
                                      first
                                      | (have hp1 := bv64_add1_c (x := pf) (by omega)
                                         change (raw.length - (pf + 1).toNat) * 2 + _ < _
                                         rw [hp1, hd20]; simp; omega)
                                      | (have hp1 := bv64_add1_c (x := pf) (by omega)
                                         exact ⟨rfl, by omega, by omega,
                                           by first | exact hSc2 | c0_grind | omega,
                                           Or.inl hd20⟩)
                                      | (change _ + (if (1 : BitVec 64) = 0 then 1 else 0) <
                                           _ + (if d2 = 0 then 1 else 0)
                                         rw [hd20]; simp)
                                      | exact ⟨rfl, hGtF, hLeF, hSc2, Or.inr rfl⟩)
                                all_goals (ftactic => exact rfl)
                    · intro Jdot hJdot
                      sym =>
                        fsteps
                        · ftactic =>
                          have hpLt : p.toNat < raw.length := by omega
                          apply wp_load8_buf hBuf hpLt
                          sym =>
                            fsteps
                            · ftactic =>
                              have hp1 := bv64_add1_c (x := p) (by omega)
                              exact ⟨rfl, by omega, by omega⟩
                            · ftactic => exact Or.inl rfl
                            · ftactic => exact ⟨rfl, hGt1, hLe1⟩
                        · ftactic => exact Or.inl rfl
                        · ftactic => exact ⟨rfl, hGt1, hLe1⟩
              · intro Je1 hJe1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hpLt : p.toNat < raw.length := by omega
                    have hd10 : d1 = 0 := by assumption
                    apply wp_load8_buf hBuf hpLt
                    sym =>
                      fsteps
                      all_goals (ftactic =>
                        first
                        | (have hp1 := bv64_add1_c (x := p) (by omega)
                           change (raw.length - (p + 1).toNat) * 2 + _ < _
                           rw [hp1, hd10]; simp; omega)
                        | (have hp1 := bv64_add1_c (x := p) (by omega)
                           exact ⟨rfl, by omega, by omega, fun _ => by omega,
                             by first | exact hSc1 | c0_grind | omega,
                             Or.inl hd10⟩)
                        | (change _ + (if (1 : BitVec 64) = 0 then 1 else 0) <
                             _ + (if d1 = 0 then 1 else 0)
                           rw [hd10]; simp)
                        | exact ⟨rfl, hGe1, hLe1, hDig1, hSc1, Or.inr rfl⟩)
                  all_goals (ftactic => exact rfl)
      · intro J0 hJ0
        sym =>
          fsteps
          all_goals (ftactic =>
            have hp1 := bv64_add1_c (x := posBv) (by omega)
            exact ⟨rfl, by omega, by omega⟩)

/-- 7. `brep_stepv_bool_info_wp`. -/
public theorem brep_stepv_bool_info_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvBoolInfoSpec xs m Q X →
      Func.wp Γ brep_stepv_bool_info.body xs m Q X := by
  dsimp [brep_stepv_bool_info]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_bool_info_body
  sym =>
    fsteps_nogrp
    all_goals try (ftactic => exact Or.inl rfl)
    · ftactic =>
      have hP3 : posBv.toNat + 3 ≤ raw.length := by c0_grind
      apply wp_load8_buf hBuf (by omega)
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inl rfl
        · ftactic =>
          have hP2 := bv64_add2_sv (x := posBv) (by omega)
          apply wp_load8_buf hBuf (by omega)
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inl rfl
            · ftactic =>
              have hP1 := bv64_add1_c (x := posBv) (by omega)
              apply wp_load8_buf hBuf (by omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have h3 := bv64_add3_sv (x := posBv) (by omega)
                  have hShr := bv64_pack_shr_eq (s := 2) (by decide) (posBv + 3) 3
                    (by unfold stepVMaxLen at hMax; omega) (by decide)
                  have hBit := bv64_and1_le1 (((posBv + 3) <<< (2 : BitVec 64) |||
                    3) >>> (1 : BitVec 64))
                  exact Or.inr ⟨hP3, hShr.trans h3, hBit⟩
                · ftactic =>
                  have h3 := bv64_add3_sv (x := posBv) (by omega)
                  have hShr := bv64_pack_shr_eq (s := 2) (by decide) (posBv + 3) 1
                    (by unfold stepVMaxLen at hMax; omega) (by decide)
                  have hBit := bv64_and1_le1 (((posBv + 3) <<< (2 : BitVec 64) |||
                    1) >>> (1 : BitVec 64))
                  exact Or.inr ⟨hP3, hShr.trans h3, hBit⟩
                · ftactic => exact Or.inl rfl

/-- 8. `brep_stepv_cmp_lex_wp`: exact biconditional with `stepAsciiBytesLt`. -/
public theorem brep_stepv_cmp_lex_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvCmpLexSpec xs m Q X → Func.wp Γ brep_stepv_cmp_lex.body xs m Q X := by
  dsimp [brep_stepv_cmp_lex]
  rintro ⟨bufPtr, s1Bv, l1Bv, s2Bv, l2Bv, ⟨⟩⟩ m Q X ⟨raw, R, hB1, hB2, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  let xs := byteSlice raw s1Bv.toNat (s1Bv.toNat + l1Bv.toNat)
  let ys := byteSlice raw s2Bv.toNat (s2Bv.toNat + l2Bv.toNat)
  have hLx : xs.length = l1Bv.toNat := by
    dsimp only [xs]; rw [byteSlice_length raw _ _ (by omega) hB1]; omega
  have hLy : ys.length = l2Bv.toNat := by
    dsimp only [ys]; rw [byteSlice_length raw _ _ (by omega) hB2]; omega
  unfold Func.wp brep_stepv_cmp_lex_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_state1 (fun mv : BitVec 64 => mv)
        (fun mv ml => ml = m ∧ mv.toNat = min l1Bv.toNat l2Bv.toNat)
      · intro _ mv ml ⟨hml, hMv⟩; rw [hml]
        sym => fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (k, ()) ml2 =>
            ml2 = m ∧ k.toNat ≤ mv.toNat ∧ ∀ j, j < k.toNat → xs.getD j 0 = ys.getD j 0)
          (μ := fun (k, ()) => mv.toNat - k.toNat)
        · fjump; exact ⟨rfl, Nat.zero_le _, fun j hj => by c0_grind⟩
        · rename_i hM hkLe hPre
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hkLt : k.toNat < mv.toNat := by omega
              have h1 : (s1Bv + k).toNat = s1Bv.toNat + k.toNat := bv64_add_toNat_sv (by omega)
              have h2 : (s2Bv + k).toNat = s2Bv.toNat + k.toNat := bv64_add_toNat_sv (by omega)
              have h1Lt : (s1Bv + k).toNat < raw.length := by omega
              have h2Lt : (s2Bv + k).toNat < raw.length := by omega
              have hkx : k.toNat < xs.length := by omega
              have hky : k.toNat < ys.length := by omega
              have hxk : xs[k.toNat]'hkx = raw[(s1Bv + k).toNat]'h1Lt := by
                dsimp only [xs]; rw [byteSlice_getElem raw _ _ k.toNat hkx hB1]; simp [h1]
              have hyk : ys[k.toNat]'hky = raw[(s2Bv + k).toNat]'h2Lt := by
                dsimp only [ys]; rw [byteSlice_getElem raw _ _ k.toNat hky hB2]; simp [h2]
              apply wp_load8_buf hBuf h1Lt
              sym => fsteps_nogrp; ftactic =>
              apply wp_load8_buf hBuf h2Lt
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                  have hlt : (xs[k.toNat]'hkx).toNat < (ys[k.toNat]'hky).toNat := by
                    rw [hxk, hyk]
                    have hlt1 := UInt8.toNat_lt (raw[(s1Bv + k).toNat]'h1Lt)
                    have hlt2 := UInt8.toNat_lt (raw[(s2Bv + k).toNat]'h2Lt)
                    have hc : raw[(s1Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 <
                        raw[(s2Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 := by
                      assumption
                    have hm1 : (s1Bv.toNat + k.toNat) % 2 ^ 64 = (s1Bv + k).toNat := by
                      rw [h1, Nat.mod_eq_of_lt (by omega)]
                    have hm2 : (s2Bv.toNat + k.toNat) % 2 ^ 64 = (s2Bv + k).toNat := by
                      rw [h2, Nat.mod_eq_of_lt (by omega)]
                    simp only [hm1, hm2, UInt8.toNat_toBitVec] at hc
                    omega
                  have hStep := stepAsciiBytesLt_of_diff hkx hky hPre
                  rw [ite_eq_left hlt] at hStep
                  exact ⟨fun _ => hStep, fun _ => rfl⟩
                · ftactic => exact Or.inr (Or.inr rfl)
                · ftactic =>
                  have hgt : (ys[k.toNat]'hky).toNat < (xs[k.toNat]'hkx).toNat := by
                    rw [hxk, hyk]
                    have hlt1 := UInt8.toNat_lt (raw[(s1Bv + k).toNat]'h1Lt)
                    have hlt2 := UInt8.toNat_lt (raw[(s2Bv + k).toNat]'h2Lt)
                    have hc : raw[(s2Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 <
                        raw[(s1Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 := by
                      assumption
                    have hm1 : (s1Bv.toNat + k.toNat) % 2 ^ 64 = (s1Bv + k).toNat := by
                      rw [h1, Nat.mod_eq_of_lt (by omega)]
                    have hm2 : (s2Bv.toNat + k.toNat) % 2 ^ 64 = (s2Bv + k).toNat := by
                      rw [h2, Nat.mod_eq_of_lt (by omega)]
                    simp only [hm1, hm2, UInt8.toNat_toBitVec] at hc
                    omega
                  have hStep := stepAsciiBytesLt_of_diff hkx hky hPre
                  rw [ite_eq_right (by omega), ite_eq_left hgt] at hStep
                  exact ⟨fun h => absurd h (by decide), fun h => by rw [hStep] at h; cases h⟩
                · ftactic =>
                  have hk1 := bv64_add1_c (x := k) (by omega)
                  change mv.toNat - (k + 1).toNat < mv.toNat - k.toNat; rw [hk1]; omega
                · ftactic =>
                  have hk1 := bv64_add1_c (x := k) (by omega)
                  have heq : xs[k.toNat]'hkx = ys[k.toNat]'hky := by
                    rw [hxk, hyk]
                    have hlt1 := UInt8.toNat_lt (raw[(s1Bv + k).toNat]'h1Lt)
                    have hlt2 := UInt8.toNat_lt (raw[(s2Bv + k).toNat]'h2Lt)
                    have hc1 : ¬ raw[(s1Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 <
                        raw[(s2Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 := by
                      assumption
                    have hc2 : ¬ raw[(s2Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 <
                        raw[(s1Bv.toNat + k.toNat) % 2 ^ 64].toBitVec.toNat % 2 ^ 64 := by
                      assumption
                    have hm1 : (s1Bv.toNat + k.toNat) % 2 ^ 64 = (s1Bv + k).toNat := by
                      rw [h1, Nat.mod_eq_of_lt (by omega)]
                    have hm2 : (s2Bv.toNat + k.toNat) % 2 ^ 64 = (s2Bv + k).toNat := by
                      rw [h2, Nat.mod_eq_of_lt (by omega)]
                    simp only [hm1, hm2, UInt8.toNat_toBitVec] at hc1 hc2
                    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
                      rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]; omega))
                  refine ⟨rfl, by omega, fun j hj => ?_⟩
                  rw [hk1] at hj
                  by_cases hjk : j = k.toNat
                  · subst hjk
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem hkx, List.getElem?_eq_getElem hky]
                    exact congrArg (fun u => Option.getD (some u) 0) heq
                  · exact hPre j (by omega)
            · ftactic => exact Or.inl rfl
            · ftactic =>
              have hkEq : k.toNat = min xs.length ys.length := by omega
              have hFin := stepAsciiBytesLt_of_prefix_eq hkEq hPre
              exact ⟨fun _ => by rw [hFin]; simp; omega, fun _ => rfl⟩
            · ftactic => exact Or.inr (Or.inr rfl)
            · ftactic =>
              have hkEq : k.toNat = min xs.length ys.length := by omega
              have hFin := stepAsciiBytesLt_of_prefix_eq hkEq hPre
              exact ⟨fun h => absurd h (by decide),
                fun h => by rw [hFin] at h; simp at h; omega⟩
            · ftactic => exact Or.inr (Or.inl rfl)
            · ftactic =>
              have hkEq : k.toNat = min xs.length ys.length := by omega
              have hFin := stepAsciiBytesLt_of_prefix_eq hkEq hPre
              exact ⟨fun h => absurd h (by decide),
                fun h => by rw [hFin] at h; simp at h; omega⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by omega⟩
          · ftactic => exact ⟨rfl, by omega⟩

/-- 9. `brep_stepv_pack_kw_wp`. -/
public theorem brep_stepv_pack_kw_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvPackKwSpec xs m Q X → Func.wp Γ brep_stepv_pack_kw.body xs m Q X := by
  dsimp [brep_stepv_pack_kw]
  rintro ⟨bufPtr, stBv, klBv, wiBv, ⟨⟩⟩ m Q X ⟨raw, R, hBnd, hW, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_pack_kw_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hBase : (wiBv * 8).toNat = wiBv.toNat * 8 := by c0_grind
      have hSub : (klBv - wiBv * 8).toNat = klBv.toNat - wiBv.toNat * 8 := by c0_grind
      apply wp_join_state1 (fun rem : BitVec 64 => rem)
        (fun rem ml => ml = m ∧ rem.toNat ≤ klBv.toNat - wiBv.toNat * 8 ∧ rem.toNat ≤ 8)
      · intro _ rem ml ⟨hml, hR1, hR8⟩; rw [hml]
        sym => fsteps_nogrp; ftactic =>
        floop_inv
          (inv := fun (_acc, k, ()) ml2 => ml2 = m ∧ k.toNat ≤ rem.toNat)
          (μ := fun (_, k, ()) => rem.toNat - k.toNat)
        · fjump; exact ⟨rfl, Nat.zero_le _⟩
        · rename_i hM hkLe
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hkLt : k.toNat < rem.toNat := by omega
              have hIdx : (stBv + wiBv * 8 + k).toNat =
                  stBv.toNat + wiBv.toNat * 8 + k.toNat := by c0_grind
              apply wp_load8_buf hBuf (by omega)
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hk1 := bv64_add1_c (x := k) (by omega)
                  change rem.toNat - (k + 1).toNat < rem.toNat - k.toNat; rw [hk1]; omega
                · ftactic =>
                  have hk1 := bv64_add1_c (x := k) (by omega)
                  exact ⟨rfl, by omega⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by c0_grind, by c0_grind⟩
          · ftactic => exact ⟨rfl, by omega, by c0_grind⟩

/-- 10. `brep_stepv_kw_end_wp`. -/
public theorem brep_stepv_kw_end_wp (Γ : Env) :
    ∀ xs m Q X, brepStepvKwEndSpec xs m Q X → Func.wp Γ brep_stepv_kw_end.body xs m Q X := by
  dsimp [brep_stepv_kw_end]
  rintro ⟨bufPtr, lenBv, posBv, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hQ⟩
  have hBuf := stepv_buf_in_frame hm
  have hMax := hBuf.1
  have hLt64 := bv64_maxLen_lt_c
  unfold Func.wp brep_stepv_kw_end_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inl rfl
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load8_buf hBuf hPosLt
      sym =>
        fsteps
        all_goals try (ftactic => exact Or.inl rfl)
        all_goals (ftactic =>
          have hp1 := bv64_add1_c (x := posBv) (by omega)
          floop_inv
            (inv := fun (p, d, ()) ml =>
              ml = m ∧ posBv.toNat < p.toNat ∧ p.toNat ≤ raw.length ∧ (d = 0 ∨ d = 1))
            (μ := fun (p, d, ()) =>
              (raw.length - p.toNat) * 2 + (if d = 0 then 1 else 0))
          · fjump; exact ⟨rfl, by omega, by omega, Or.inl rfl⟩
          · rename_i hM hGt hLe hD
            sym =>
              fsteps
              · ftactic =>
                have hpLt : p.toNat < raw.length := by omega
                apply wp_load8_buf hBuf hpLt
                sym =>
                  fsteps
                  all_goals (ftactic =>
                    first
                    | (have h1 := bv64_add1_c (x := p) (by omega)
                       change (raw.length - (p + 1).toNat) * 2 + _ < _; rw [h1]; omega)
                    | (have h1 := bv64_add1_c (x := p) (by omega)
                       exact ⟨rfl, by omega, by omega, hD⟩)
                    | (have h01 : d = 0 := by assumption
                       change _ + (if (1 : BitVec 64) = 0 then 1 else 0) <
                         _ + (if d = 0 then 1 else 0)
                       rw [h01]; simp)
                    | exact ⟨rfl, hGt, hLe, Or.inr rfl⟩)
              all_goals (ftactic => exact Or.inr ⟨hGt, hLe⟩))

#assert_std3 bv64_pack_shr_eq
#assert_std3 wp_call_stepv_skip_ws_det
#assert_std3 wp_call_stepv_skip_ws
#assert_std3 wp_call_stepv_match_chunk
#assert_std3 wp_call_stepv_u64_end_det
#assert_std3 wp_call_stepv_u64_end
#assert_std3 wp_call_stepv_u64_val_det
#assert_std3 wp_call_stepv_u64_val
#assert_std3 wp_call_stepv_skip_str
#assert_std3 wp_call_stepv_real_info
#assert_std3 wp_call_stepv_bool_info
#assert_std3 wp_call_stepv_cmp_lex
#assert_std3 wp_call_stepv_pack_kw
#assert_std3 wp_call_stepv_kw_end
#assert_std3 brep_stepv_skip_ws_wp
#assert_std3 brep_stepv_match_chunk_wp
#assert_std3 brep_stepv_u64_end_wp
#assert_std3 brep_stepv_u64_val_wp
#assert_std3 brep_stepv_skip_str_wp
#assert_std3 brep_stepv_real_info_wp
#assert_std3 brep_stepv_bool_info_wp
#assert_std3 brep_stepv_cmp_lex_wp
#assert_std3 brep_stepv_pack_kw_wp
#assert_std3 brep_stepv_kw_end_wp

end LeanQbe.T.Examples.BRep.Proofs
