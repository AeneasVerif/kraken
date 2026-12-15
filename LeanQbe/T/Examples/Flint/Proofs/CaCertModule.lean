/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaCert
public import LeanQbe.T.Examples.Flint.Spec.CaCert
public import LeanQbe.T.Examples.Flint.Proofs.CaCertMath
public import LeanQbe.T.Examples.Flint.Proofs.CaCertOps
public import LeanQbe.T.Std.BigNum.Proofs.BigIntProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed `ModuleOk`, `QbeUnit`, & `FastInterp` Bundle for `Flint/Src/CaCert.lean`

Proves FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for the
final `5` functions of `Flint/Src/CaCert.lean` (`ca_cert_eval_zpoly_sgn`, `ca_cert_hilbert_ivt`,
`ca_cert_poly_div`, `ca_cert_ball_nonzero`, `flint_ca_cert_exec`), composes with `biSegCert`
(`30` fns) and `CaCertOps` (`14` fns) into the closed `49`-fn `flintCaCertModule_ok`, and exports
`flintCaCertUnit`, `@[interp_realization] flintCaCertInterpReal`, `flintCaCertProc`,
`flintCaCert_spec6At`, and `flintCaCertVerified6`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaCert
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs} (h : loadVal m i64 p = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩
private theorem wp_st {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Expr Val Cont rs} (h : storeOk m t p)
    (hk : wp Γ Q X k (storeMem m t p v)) :
    wp Γ Q X (.store (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩
private theorem wp_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t f : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X t m) (hf : a ≠ b → wp Γ Q X f m) :
    wp Γ Q X (.jnz (Arg.var (a == b)) t f) m :=
  ⟨fun h => ht (beq_iff_eq.mp h), fun h => hf (beq_eq_false_iff_ne.mp h)⟩
private theorem wp_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t f : Expr Val Cont rs}
    (ht : a ≠ b → wp Γ Q X t m) (hf : a = b → wp Γ Q X f m) :
    wp Γ Q X (.jnz (Arg.var (a != b)) t f) m :=
  ⟨fun h => ht (bne_iff_ne.mp h), fun h => hf (bne_eq_false_iff_eq.mp h)⟩

/-! ## 1. Reusable Pool, Array, BitVec, & Decode Helpers -/

private theorem bv64_ult_false_m {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h; exact h

private theorem bv64_ult_true_m {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; exact h

private theorem bv64_ule_true_m {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simp only [BitVec.ule, decide_eq_true_eq] at h; exact h

private theorem bv64_ule_false_m {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at h; exact h

private theorem array64_len5 (p w0 w1 w2 w3 w4 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4) := by
  simp only [array64, BitVec.add_assoc]
  have h16 : (8 : BitVec 64) + 8 = 16#64 := by decide
  have h24 : (8 : BitVec 64) + (8 + 8) = 24#64 := by decide
  have h32 : (8 : BitVec 64) + (8 + (8 + 8)) = 32#64 := by decide
  rw [h32, h24, h16]
  funext m'; exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem biPool_to_array64 {poolPtr : BitVec 64} {st : PoolState} {R : Mem 64 → Prop}
    {m : Mem 64}
    (hLptr : st.limbsPtr = poolPtr + 40#64)
    (hSptr : st.scratchPtr = st.limbsPtr + BitVec.ofNat 64 (8 * st.limbs.length))
    (hm : (BiPool.At poolPtr st ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = 5 + st.limbs.length + st.scratch.length ∧
      (array64 poolPtr ws ⋆ R) m := by
  let hdr : List (BitVec 64) :=
    [st.limbsPtr, BitVec.ofNat 64 st.len, BitVec.ofNat 64 st.limbs.length,
     st.scratchPtr, BitVec.ofNat 64 st.scratch.length]
  refine ⟨hdr ++ (st.limbs ++ st.scratch), by simp [hdr]; omega, ?_⟩
  have hhdr := array64_len5 poolPtr st.limbsPtr (BitVec.ofNat 64 st.len)
    (BitVec.ofNat 64 st.limbs.length) st.scratchPtr (BitVec.ofNat 64 st.scratch.length)
  have ha1 := array64_append st.limbsPtr st.limbs st.scratch
  rw [← hSptr] at ha1
  have ha2 := array64_append poolPtr hdr (st.limbs ++ st.scratch)
  have hhdrLen : 8 * hdr.length = 40 := by simp [hdr]
  rw [hhdrLen, ← hLptr, ha1] at ha2
  change array64 poolPtr (hdr ++ (st.limbs ++ st.scratch)) = _ at ha2
  dsimp only [hdr] at ha2
  rw [hhdr] at ha2
  unfold BiPool.At BiPool.LimbsAt at hm
  have hcomb : ((cell64 poolPtr st.limbsPtr ⋆
      cell64 (poolPtr + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (poolPtr + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      cell64 (poolPtr + 24#64) st.scratchPtr ⋆
      cell64 (poolPtr + 32#64) (BitVec.ofNat 64 st.scratch.length)) ⋆
      (array64 st.limbsPtr st.limbs ⋆ array64 st.scratchPtr st.scratch) ⋆ R) m := fperm% hm
  rw [← ha2] at hcomb
  fperm hcomb

private theorem array64_split_ca {p : BitVec 64} {xs : List (BitVec 64)} {k : Nat}
    (hk : k ≤ xs.length) (_hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 p xs = (array64 p (xs.take k) ⋆ array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k)) := by
  have h := array64_append p (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
  exact h

private theorem ptr_add_mul8_ca (p i : BitVec 64) :
    p + i * 8#64 = p + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem toNat_mod8_of_and7 {x : BitVec 64} (h : x &&& 7#64 = 0#64) : x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

private theorem toNat_shr3_ca (x : BitVec 64) : (x >>> (3 : Nat)).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem toNat_shr2_ca (x : BitVec 64) : (x >>> (2 : Nat)).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem array64_bytesOf_eq (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytesOf (t := i64) ws) := by
  rw [bytesOf_i64_eq_bytes64, array64_eq_bytes p ws h]

private theorem bytesOf_words_of_and7 {bs : List UInt8} {len : BitVec 64}
    (hlen : len.toNat = bs.length) (hand : (len &&& 7#64) = 0#64) :
    ∃ ws : List (BitVec 64), ws.length = bs.length / 8 ∧ bytesOf (t := i64) ws = bs := by
  have hm8 : bs.length % 8 = 0 := by rw [← hlen]; exact toNat_mod8_of_and7 hand
  obtain ⟨ws, hwLen, hwBs⟩ := GrindCheckers.Common.exists_words64 (bs.length / 8) bs (by omega)
  exact ⟨ws, hwLen, (bytesOf_i64_eq_bytes64 ws).trans hwBs⟩

private theorem zPolyEvalHomogRef_drop_step {cs : List Int} {num den : Int} {i : Nat}
    (hi : i < cs.length) :
    zPolyEvalHomogRef (cs.drop i) num den =
      (cs[i]'hi) * den ^ (cs.length - 1 - i) +
        num * zPolyEvalHomogRef (cs.drop (i + 1)) num den := by
  rw [List.drop_eq_getElem_cons hi, zPolyEvalHomogRef]
  simp only [List.length_drop]
  have hexp : cs.length - (i + 1) = cs.length - 1 - i := by omega
  rw [hexp]

private theorem decodeBiList_append_one {ws : List (BitVec 64)} {pos p1 p2 : Nat}
    {n : Nat} {zs : List Int} {z : Int}
    (h1 : decodeBiList ws pos n = some (zs, p1))
    (h2 : decodeBiAt ws p1 = some (z, p2)) :
    decodeBiList ws pos (n + 1) = some (zs ++ [z], p2) := by
  induction n generalizing pos zs with
  | zero =>
    simp only [decodeBiList, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simp [decodeBiList, h2]
  | succ k ih =>
    rw [decodeBiList] at h1 ⊢
    cases h0 : decodeBiAt ws pos with
    | none => simp [h0] at h1
    | some v0 =>
      rcases v0 with ⟨z0, pos0⟩
      simp only [h0] at h1 ⊢
      cases hl : decodeBiList ws pos0 k with
      | none => simp [hl] at h1
      | some v1 =>
        rcases v1 with ⟨zs0, pos1⟩
        simp only [hl, Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [ih hl]; rfl

private theorem decodeIsoIntervals_append_one {ws : List (BitVec 64)} {pos p1 p2 : Nat}
    {n : Nat} {ivs : List (Int × Int × Int × Int)} {an ad bn bd : Int}
    (h1 : decodeIsoIntervals ws pos n = some (ivs, p1))
    (h2 : decodeBiList ws p1 4 = some ([an, ad, bn, bd], p2)) :
    decodeIsoIntervals ws pos (n + 1) = some (ivs ++ [(an, ad, bn, bd)], p2) := by
  induction n generalizing pos ivs with
  | zero =>
    simp only [decodeIsoIntervals, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simp [decodeIsoIntervals, h2]
  | succ k ih =>
    rw [decodeIsoIntervals] at h1 ⊢
    cases h0 : decodeBiList ws pos 4 with
    | none => simp [h0] at h1
    | some v0 =>
      rcases v0 with ⟨l4, pos0⟩
      simp only [h0] at h1 ⊢
      cases l4 with
      | nil => simp at h1
      | cons a0 r1 => cases r1 with
        | nil => simp at h1
        | cons a1 r2 => cases r2 with
          | nil => simp at h1
          | cons a2 r3 => cases r3 with
            | nil => simp at h1
            | cons a3 r4 => cases r4 with
              | cons _ _ => simp at h1
              | nil =>
                cases hl : decodeIsoIntervals ws pos0 k with
                | none => simp [hl] at h1
                | some v1 =>
                  rcases v1 with ⟨ivs0, pos1⟩
                  simp only [hl, Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl⟩
                  dsimp only; rw [ih hl]; rfl

private theorem cmpInt64_lt_zero_iff (a : Int) :
    BitVec.slt (cmpInt64 a 0) 0#64 = true ↔ a < 0 := by
  unfold cmpInt64
  by_cases h1 : a < 0
  · simp [h1]
  · by_cases h2 : 0 < a
    · simp [h1, h2]
    · simp [h1, h2]

private theorem cmpInt64_gt_zero_iff (a : Int) :
    BitVec.slt 0#64 (cmpInt64 a 0) = true ↔ 0 < a := by
  unfold cmpInt64
  by_cases h1 : a < 0
  · simp [h1]; omega
  · by_cases h2 : 0 < a
    · simp [h1, h2]
    · simp [h1, h2]

private theorem cmpInt64_eq_zero_iff_m (a b : Int) :
    cmpInt64 a b = 0#64 ↔ a = b := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : b < a
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem cmpInt64_le_zero_iff (a b : Int) :
    BitVec.sle (cmpInt64 a b) 0#64 = true ↔ a ≤ b := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]; omega

private theorem cmpInt64_ge_zero_iff (a b : Int) :
    BitVec.sle 0#64 (cmpInt64 a b) = true ↔ b ≤ a := by
  unfold cmpInt64
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem cmpInt64_sle_zero_false {a b : Int}
    (h : BitVec.sle (cmpInt64 a b) 0#64 = false) : b < a := by
  by_cases hle : a ≤ b
  · have ht := (cmpInt64_le_zero_iff a b).mpr hle
    rw [ht] at h; exact absurd h (by decide)
  · omega

private theorem cmpInt64_slt_zero_false {a : Int}
    (h : BitVec.slt (cmpInt64 a 0) 0#64 = false) : 0 ≤ a := by
  by_cases hlt : a < 0
  · have ht := (cmpInt64_lt_zero_iff a).mpr hlt
    rw [ht] at h; exact absurd h (by decide)
  · omega

private theorem cmpInt64_sge_zero_false {a b : Int}
    (h : BitVec.sle 0#64 (cmpInt64 a b) = false) : a < b := by
  by_cases hge : b ≤ a
  · have ht := (cmpInt64_ge_zero_iff a b).mpr hge
    rw [ht] at h; exact absurd h (by decide)
  · omega

private theorem list_getD_eq_getElem_ca {α : Type} {l : List α} {i : Nat} {d : α}
    (hi : i < l.length) : l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem zPolyMulCoeff_step_foldl (bs qs : List Int) (k : Nat) (ib : Nat)
    (_hib : ib < bs.length) :
    (List.range (ib + 1)).foldl (fun acc j =>
      if j ≤ k ∧ k - j < qs.length then acc + bs.getD j 0 * qs.getD (k - j) 0 else acc) 0 =
    let prev := (List.range ib).foldl (fun acc j =>
      if j ≤ k ∧ k - j < qs.length then acc + bs.getD j 0 * qs.getD (k - j) 0 else acc) 0
    if ib ≤ k ∧ k - ib < qs.length then prev + bs.getD ib 0 * qs.getD (k - ib) 0 else prev := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem poly_div_repack_out {outPtr lbW lqW : BitVec 64}
    {out0 bW qW aW tailWs : List (BitVec 64)}
    (ho0 : out0.length = 1) (hbL : bW.length = lbW.toNat) (hqL : qW.length = lqW.toNat)
    (haL : aW.length = lbW.toNat + lqW.toNat - 1) :
    let bsPtr := outPtr + 8#64
    let qsPtr := bsPtr + lbW * 8#64
    let asPtr := qsPtr + lqW * 8#64
    array64 outPtr (out0 ++ bW ++ qW ++ aW ++ tailWs) =
      (array64 outPtr out0 ⋆ array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆
        array64 (asPtr + BitVec.ofNat 64 (8 * (lbW.toNat + lqW.toNat - 1))) tailWs) := by
  intro bsPtr qsPtr asPtr
  have hqsPtrEq : qsPtr = bsPtr + BitVec.ofNat 64 (8 * lbW.toNat) := ptr_add_mul8_ca bsPtr lbW
  have hasPtrEq : asPtr = qsPtr + BitVec.ofNat 64 (8 * lqW.toNat) := ptr_add_mul8_ca qsPtr lqW
  rw [array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, ho0, hbL, hqL, haL]
  have hp1 : outPtr + BitVec.ofNat 64 (8 * 1) = bsPtr := rfl
  have hp2 : outPtr + BitVec.ofNat 64 (8 * (1 + lbW.toNat)) = qsPtr := by
    rw [hqsPtrEq]; dsimp only [bsPtr]; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; c0_grind
  have hp3 : outPtr + BitVec.ofNat 64 (8 * (1 + lbW.toNat + lqW.toNat)) = asPtr := by
    rw [hasPtrEq, hqsPtrEq]; dsimp only [bsPtr]; rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; c0_grind
  have hp4 : outPtr + BitVec.ofNat 64
        (8 * (1 + lbW.toNat + lqW.toNat + (lbW.toNat + lqW.toNat - 1))) =
      asPtr + BitVec.ofNat 64 (8 * (lbW.toNat + lqW.toNat - 1)) := by
    rw [← hp3, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
  rw [hp1, hp2, hp3, hp4]

private theorem drop_take_append_drop {α : Type} (l : List α) (a b : Nat) :
    (l.drop a).take b ++ l.drop (a + b) = l.drop a := by
  have hd : l.drop (a + b) = (l.drop a).drop b := by rw [List.drop_drop]
  rw [hd, List.take_append_drop]

private theorem poly_div_out_eq {outWs : List (BitVec 64)} {lbN lqN : Nat} :
    outWs.take 1 ++ (outWs.drop 1).take lbN ++ (outWs.drop (1 + lbN)).take lqN ++
      (outWs.drop (1 + lbN + lqN)).take (lbN + lqN - 1) ++
      outWs.drop (1 + lbN + lqN + (lbN + lqN - 1)) = outWs := by
  rw [List.append_assoc, List.append_assoc, List.append_assoc]
  rw [drop_take_append_drop, drop_take_append_drop, drop_take_append_drop, List.take_append_drop]

/-! ## 2. WP Proofs for Final `5` Functions of `Flint/Src/CaCert.lean` -/

public section

theorem ca_cert_eval_zpoly_sgn_wp (Γ : Env)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hAdd : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, caCertEvalZPolySgnSpec xs m Q X →
      Func.wp Γ ca_cert_eval_zpoly_sgn.body xs m Q X := by
  rintro ⟨pool, csPtr, n, num, den, ⟨⟩⟩ m Q X
    ⟨st, hs, cs, znum, zden, R, hwf, hlen, hnLe, hfit, hdenCs, hnum, hden, hm, hQ⟩
  dsimp only [Func.wp, ca_cert_eval_zpoly_sgn, ca_cert_eval_zpoly_sgn_body]
  fsteps_straight
  have hLdN : loadVal m i64 (csPtr + n * 8#64) = some (hs[n.toNat]'(by omega)) := by
    rw [ptr_add_mul8_ca]
    exact loadVal_array64 (a := csPtr) (xs := hs) (i := n.toNat) (by omega) (fperm% hm)
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight
  let csN := cs.take (n.toNat + 1)
  have hcsNLen : csN.length = n.toNat + 1 := by simp [csN]; omega
  refine wp_loop_group (fun k stLoop mL =>
    let acc := stLoop.1; let dpow := stLoop.2.1; let i := stLoop.2.2.1
    ∃ stL : PoolState,
      stL.Wf ∧ st.Extends stL ∧ i.toNat ≤ n.toNat ∧ k = i.toNat ∧
      BigInt.Denotes stL acc (zPolyEvalHomogRef (csN.drop i.toNat) znum zden) ∧
      BigInt.Denotes stL dpow (zden ^ (n.toNat - i.toNat)) ∧
      (BiPool.At pool stL ⋆ array64 csPtr hs ⋆ R) mL) ?_ ?_
  · rintro J _ ⟨acc, dpow, i, ⟨⟩⟩ mL hBack ⟨stL, hwfL, hExtL, hiLe, rfl, hacc, hdpow, hmL⟩
    dsimp only [Blocks.get_here] at hiLe hacc hdpow ⊢
    fsteps_straight; refine ⟨fun hiGt => ?_, fun hiLe0 => ?_⟩
    · have hiPos : 0 < i.toNat := bv64_ult_true_m hiGt
      have hi1To : (i - 1#64).toNat = i.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ i.toNat; omega)]; rfl
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, zden ^ (n.toNat - i.toNat), zden, array64 csPtr hs ⋆ R,
        hwfL, hdpow, BigInt.Denotes.mono hExtL hden, fperm% hmL, ?_⟩
      dsimp only; intro dpow1 st1 m1 hwf1 hExt1 hdpow1 hm1; fsteps_straight
      refine wp_jnz_eq (fun _ => hQ 2#64 st1 m1 hwf1 (PoolState.Extends.trans hExtL hExt1)
          (fun h => absurd rfl h) (fperm% hm1)) fun hd1Nz => ?_
      have hdpow1D : BigInt.Denotes st1 dpow1 (zden ^ (n.toNat - (i.toNat - 1))) := by
        have hp : n.toNat - (i.toNat - 1) = (n.toNat - i.toNat) + 1 := by omega
        rw [hp, Int.pow_succ]; exact hdpow1 hd1Nz
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zPolyEvalHomogRef (csN.drop i.toNat) znum zden, znum,
        array64 csPtr hs ⋆ R, hwf1, BigInt.Denotes.mono hExt1 hacc,
        BigInt.Denotes.mono (PoolState.Extends.trans hExtL hExt1) hnum, hm1, ?_⟩
      dsimp only; intro t1 st2 m2 hwf2 hExt2 ht1 hm2; fsteps_straight
      have hExt02 := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExt1 hExt2)
      refine wp_jnz_eq (fun _ => hQ 2#64 st2 m2 hwf2 hExt02 (fun h => absurd rfl h)
          (fperm% hm2)) fun ht1Nz => ?_
      have hLdI : loadVal m2 i64 (csPtr + (i - 1#64) * 8#64) =
          some (hs[i.toNat - 1]'(by omega)) := by
        rw [ptr_add_mul8_ca, hi1To]
        exact loadVal_array64 (a := csPtr) (xs := hs) (i := i.toNat - 1) (by omega) (fperm% hm2)
      fsteps_straight; refine wp_ld hLdI ?_; fsteps_straight
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, cs[i.toNat - 1]'(by omega), zden ^ (n.toNat - (i.toNat - 1)),
        array64 csPtr hs ⋆ R, hwf2,
        BigInt.Denotes.mono hExt02 (hdenCs (i.toNat - 1) (by omega) (by omega)),
        BigInt.Denotes.mono hExt2 hdpow1D, hm2, ?_⟩
      dsimp only; intro t2 st3 m3 hwf3 hExt3 ht2 hm3; fsteps_straight
      have hExt03 := PoolState.Extends.trans hExt02 hExt3
      refine wp_jnz_eq (fun _ => hQ 2#64 st3 m3 hwf3 hExt03 (fun h => absurd rfl h)
          (fperm% hm3)) fun ht2Nz => ?_
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨st3, zPolyEvalHomogRef (csN.drop i.toNat) znum zden * znum,
        (cs[i.toNat - 1]'(by omega)) * zden ^ (n.toNat - (i.toNat - 1)),
        array64 csPtr hs ⋆ R, hwf3,
        BigInt.Denotes.mono hExt3 (ht1 ht1Nz), ht2 ht2Nz, hm3, ?_⟩
      dsimp only; intro acc1 st4 m4 hwf4 hExt4 hacc1 hm4; fsteps_straight
      have hExt04 := PoolState.Extends.trans hExt03 hExt4
      refine wp_jnz_eq (fun _ => hQ 2#64 st4 m4 hwf4 hExt04 (fun h => absurd rfl h)
          (fperm% hm4)) fun hacc1Nz => ?_
      refine hBack (i - 1#64).toNat (acc1, dpow1, i - 1#64, ()) m4 (by dsimp only; omega)
        ⟨st4, hwf4, hExt04, by dsimp only; omega, rfl, ?_, ?_, fperm% hm4⟩
      · dsimp only
        rw [hi1To, zPolyEvalHomogRef_drop_step (by omega)]
        have hstep1 : i.toNat - 1 + 1 = i.toNat := by omega
        have hget : csN[i.toNat - 1]'(by omega) = cs[i.toNat - 1]'(by omega) := by simp [csN]
        have hpow : csN.length - 1 - (i.toNat - 1) = n.toNat - (i.toNat - 1) := by omega
        rw [hstep1, hget, hpow]
        have hcomm : (cs[i.toNat - 1]'(by omega)) * zden ^ (n.toNat - (i.toNat - 1)) +
            znum * zPolyEvalHomogRef (csN.drop i.toNat) znum zden =
            zPolyEvalHomogRef (csN.drop i.toNat) znum zden * znum +
            (cs[i.toNat - 1]'(by omega)) * zden ^ (n.toNat - (i.toNat - 1)) := by
          rw [Int.add_comm, Int.mul_comm]
        rw [hcomm]; exact hacc1 hacc1Nz
      · dsimp only; rw [hi1To]
        exact BigInt.Denotes.mono
          (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)) hdpow1D
    · have hi0 : i.toNat = 0 := by have := bv64_ult_false_m hiLe0; change i.toNat ≤ 0 at this; omega
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, zPolyEvalHomogRef csN znum zden, 0, array64 csPtr hs ⋆ R,
        hwfL, by simpa [hi0] using hacc, BigInt.Denotes.zero stL, fperm% hmL, ?_⟩
      fsteps_straight; exact hQ _ stL mL hwfL hExtL (fun _ => rfl) hmL
  · intro J hJ; fsteps_straight
    refine hJ n.toNat (hs[n.toNat]'(by omega), 3#64, n, ()) m
      ⟨st, hwf, PoolState.Extends.refl st, Nat.le_refl _, rfl, ?_, ?_, hm⟩
    · dsimp only
      have hdrop : csN.drop n.toNat = [cs[n.toNat]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]; simp [csN]
      rw [hdrop]; simp only [zPolyEvalHomogRef, List.length_nil, Int.pow_zero, Int.mul_one,
        Int.mul_zero, Int.add_zero]
      exact hdenCs n.toNat (by omega) (by omega)
    · dsimp only; rw [Nat.sub_self, Int.pow_zero]; exact BigInt.Denotes.one st

theorem ca_cert_ball_nonzero_wp (Γ : Env)
    (hRead : Γ.Has "ca_cert_read_bi" caCertReadBiSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hNeg : Γ.Has "ca_bi_neg_safe" caBiNegSafeSpec)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec) :
    ∀ xs m Q X, caCertBallNonzeroSpec xs m Q X →
      Func.wp Γ ca_cert_ball_nonzero.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, ⟨⟩⟩ m Q X ⟨st, inWs, R, hwf, hinW, hfit, hm, hQ⟩
  have hret0 : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' m' hwf' hExt' hm' =>
      hQ 0#64 st' m' (Or.inl rfl) hwf' hExt' (fun h => absurd h (by decide)) hm'
  dsimp only [Func.wp, ca_cert_ball_nonzero, ca_cert_ball_nonzero_body]
  refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
  refine ⟨st, inWs, R, hwf, hinW, hfit, hm, ?_⟩
  dsimp only; intro mn p1 st1 m1 hwf1 hExt1 hmn hm1; fsteps_straight
  refine wp_jnz_eq (fun _ => hret0 st1 m1 hwf1 hExt1 hm1) fun hmnNz => ?_
  obtain ⟨zmn, hdec1, hmnD, _⟩ := hmn hmnNz
  refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, inWs, R, hwf1, hinW, hfit, hm1, ?_⟩
  dsimp only; intro md p2 st2 m2 hwf2 hExt2 hmd hm2; fsteps_straight
  have hExt02 := PoolState.Extends.trans hExt1 hExt2
  refine wp_jnz_eq (fun _ => hret0 st2 m2 hwf2 hExt02 hm2) fun hmdNz => ?_
  obtain ⟨zmd, hdec2, hmdD, _⟩ := hmd hmdNz
  refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, inWs, R, hwf2, hinW, hfit, hm2, ?_⟩
  dsimp only; intro rn p3 st3 m3 hwf3 hExt3 hrn hm3; fsteps_straight
  have hExt03 := PoolState.Extends.trans hExt02 hExt3
  refine wp_jnz_eq (fun _ => hret0 st3 m3 hwf3 hExt03 hm3) fun hrnNz => ?_
  obtain ⟨zrn, hdec3, hrnD, _⟩ := hrn hrnNz
  refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, inWs, R, hwf3, hinW, hfit, hm3, ?_⟩
  dsimp only; intro rd p4 st4 m4 hwf4 hExt4 hrd hm4; fsteps_straight
  have hExt04 := PoolState.Extends.trans hExt03 hExt4
  refine wp_jnz_eq (fun _ => hret0 st4 m4 hwf4 hExt04 hm4) fun hrdNz => ?_
  obtain ⟨zrd, hdec4, hrdD, _⟩ := hrd hrdNz
  have hmnD4 := BigInt.Denotes.mono
    (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExt3 hExt4)) hmnD
  have hmdD4 := BigInt.Denotes.mono (PoolState.Extends.trans hExt3 hExt4) hmdD
  have hrnD4 := BigInt.Denotes.mono hExt4 hrnD
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, zmd, 0, array64 inPtr inWs ⋆ R, hwf4, hmdD4,
    BigInt.Denotes.zero st4, fperm% hm4, ?_⟩
  fsteps_straight; refine ⟨fun _ => hret0 st4 m4 hwf4 hExt04 hm4, fun hmdGt => ?_⟩
  have hzmdPos : 0 < zmd := cmpInt64_sle_zero_false hmdGt
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, zrd, 0, array64 inPtr inWs ⋆ R, hwf4, hrdD,
    BigInt.Denotes.zero st4, fperm% hm4, ?_⟩
  fsteps_straight; refine ⟨fun _ => hret0 st4 m4 hwf4 hExt04 hm4, fun hrdGt => ?_⟩
  have hzrdPos : 0 < zrd := cmpInt64_sle_zero_false hrdGt
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st4, zrn, 0, array64 inPtr inWs ⋆ R, hwf4, hrnD4,
    BigInt.Denotes.zero st4, fperm% hm4, ?_⟩
  fsteps_straight; refine ⟨fun _ => hret0 st4 m4 hwf4 hExt04 hm4, fun hrnGe => ?_⟩
  have hzrnNn : 0 ≤ zrn := cmpInt64_slt_zero_false hrnGe
  refine wp_join_group (ts := [i64]) (fun amnV m5 =>
    ∃ st5 : PoolState, st5.Wf ∧ st4.Extends st5 ∧
      BigInt.Denotes st5 amnV.1 (zmn.natAbs : Int) ∧
      (BiPool.At pool st5 ⋆ array64 inPtr inWs ⋆ R) m5) ?_ ?_
  · rintro _ ⟨amn, ⟨⟩⟩ m5 ⟨st5, hwf5, hExt45, hamnD, hm5⟩
    dsimp only [Blocks.get_here] at hamnD ⊢
    have hExt05 := PoolState.Extends.trans hExt04 hExt45
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st5, (zmn.natAbs : Int), zrd, array64 inPtr inWs ⋆ R,
      hwf5, hamnD, BigInt.Denotes.mono hExt45 hrdD, fperm% hm5, ?_⟩
    dsimp only; intro lhs st6 m6 hwf6 hExt56 hlhs hm6
    have hExt06 := PoolState.Extends.trans hExt05 hExt56
    refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
    refine ⟨st6, zrn, zmd, array64 inPtr inWs ⋆ R, hwf6,
      BigInt.Denotes.mono (PoolState.Extends.trans hExt45 hExt56) hrnD4,
      BigInt.Denotes.mono (PoolState.Extends.trans hExt45 hExt56) hmdD4, hm6, ?_⟩
    dsimp only; intro rhs st7 m7 hwf7 hExt67 hrhs hm7; fsteps_straight
    have hExt07 := PoolState.Extends.trans hExt06 hExt67
    refine wp_jnz_eq (fun _ => hret0 st7 m7 hwf7 hExt07 (fperm% hm7)) fun hlhsNz => ?_
    fsteps_straight
    refine wp_jnz_eq (fun _ => hret0 st7 m7 hwf7 hExt07 (fperm% hm7)) fun hrhsNz => ?_
    refine wp_join_group (fun tup m' =>
      m7 = m' ∧ (tup.1 = 0#64 ∨ tup.1 = 1#64) ∧
        (tup.1 = 1#64 → zrn * zmd < (zmn.natAbs : Int) * zrd)) ?_ ?_
    · rintro _ ⟨rc, ⟨⟩⟩ m' ⟨rfl, hrc01, hrc1⟩
      dsimp only [Blocks.get_here] at hrc01 hrc1 ⊢; fsteps_straight
      refine hQ rc st7 m7 hrc01 hwf7 hExt07 (fun h1 => ?_) (fperm% hm7)
      refine ⟨zmn, zmd, zrn, zrd, p4.toNat, ?_, hzmdPos, hzrdPos, hzrnNn, hrc1 h1⟩
      have hdec1' : decodeBiAt inWs 1 = some (zmn, p1.toNat) := hdec1
      simp only [decodeBiList]
      rw [hdec1']; dsimp only; rw [hdec2]; dsimp only; rw [hdec3]; dsimp only; rw [hdec4]
    · intro Jt hJt
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st7, (zmn.natAbs : Int) * zrd, zrn * zmd, array64 inPtr inWs ⋆ R,
        hwf7, BigInt.Denotes.mono hExt67 (hlhs hlhsNz), hrhs hrhsNz, hm7, ?_⟩
      fsteps_straight; refine ⟨fun hgt => hJt (1#64, ()) m7 ⟨rfl, Or.inr rfl, fun _ => by
          have : BitVec.slt 0#64 (cmpInt64 ((zmn.natAbs : Int) * zrd) (zrn * zmd)) = true := hgt
          unfold cmpInt64 at this
          by_cases h1 : (zmn.natAbs : Int) * zrd < zrn * zmd
          · simp [h1] at this
          · by_cases h2 : zrn * zmd < (zmn.natAbs : Int) * zrd
            · exact h2
            · simp [h1, h2] at this⟩,
        fun _ => hJt (0#64, ()) m7 ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩⟩
  · intro Ja hJa
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, zmn, 0, array64 inPtr inWs ⋆ R, hwf4, hmnD4,
      BigInt.Denotes.zero st4, fperm% hm4, ?_⟩
    fsteps_straight; refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hzmnNeg : zmn < 0 := (cmpInt64_lt_zero_iff zmn).mp hlt
      refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st4, zmn, array64 inPtr inWs ⋆ R, hwf4, hmnD4, fperm% hm4, ?_⟩
      dsimp only; intro amn st5 m5 hwf5 hExt45 hamn hm5; fsteps_straight
      refine wp_jnz_eq (fun _ => hret0 st5 m5 hwf5 (PoolState.Extends.trans hExt04 hExt45)
          (fperm% hm5)) fun hnz => ?_
      refine hJa (amn, ()) m5 ⟨st5, hwf5, hExt45, ?_, fperm% hm5⟩
      have heq : (zmn.natAbs : Int) = -zmn := by omega
      dsimp only; rw [heq]; exact hamn hnz
    · have hzmnNn : 0 ≤ zmn := cmpInt64_slt_zero_false hge
      refine hJa (mn, ()) m4 ⟨st4, hwf4, PoolState.Extends.refl st4, ?_, hm4⟩
      have heq : (zmn.natAbs : Int) = zmn := by omega
      dsimp only; rw [heq]; exact hmnD4

/-! ### `ca_cert_hilbert_ivt_wp` -/

private theorem hilbert_step_inv {inWs : List (BitVec 64)} {cs : List Int}
    {ivs : List (Int × Int × Int × Int)} {pos0 pos2 pa1 pa2 pa3 pa4 : Nat}
    {zan zad zbn zbd : Int}
    (hdecIv : decodeIsoIntervals inWs pos0 ivs.length = some (ivs, pos2))
    (hdeca1 : decodeBiAt inWs pos2 = some (zan, pa1))
    (hdeca2 : decodeBiAt inWs pa1 = some (zad, pa2))
    (hdeca3 : decodeBiAt inWs pa2 = some (zbn, pa3))
    (hdeca4 : decodeBiAt inWs pa3 = some (zbd, pa4))
    (hzadPos : 0 < zad) (hzbdPos : 0 < zbd) (hordI : zan * zbd < zbn * zad)
    (hOpp : (zPolyEvalHomogRef cs zan zad < 0 ∧ 0 < zPolyEvalHomogRef cs zbn zbd) ∨
      (0 < zPolyEvalHomogRef cs zan zad ∧ zPolyEvalHomogRef cs zbn zbd < 0))
    (hPrevLt : ∀ (hpos : 0 < ivs.length),
      (ivs[ivs.length - 1]'(by omega)).2.2.1 * zad <
        zan * (ivs[ivs.length - 1]'(by omega)).2.2.2)
    (hSign : ∀ (k : Nat) (hk : k < ivs.length),
      let (an, ad, bn, bd) := ivs[k]'hk
      0 < ad ∧ 0 < bd ∧ an * bd < bn * ad ∧
      let va := zPolyEvalHomogRef cs an ad
      let vb := zPolyEvalHomogRef cs bn bd
      (va < 0 ∧ 0 < vb) ∨ (0 < va ∧ vb < 0))
    (hDisj : ∀ (k : Nat) (hk : k + 1 < ivs.length),
      let (_, _, bn, bd) := ivs[k]'(Nat.lt_of_succ_lt hk)
      let (an', ad', _, _) := ivs[k + 1]'hk
      bn * ad' < an' * bd) :
    decodeIsoIntervals inWs pos0 (ivs.length + 1) =
      some (ivs ++ [(zan, zad, zbn, zbd)], pa4) ∧
    (∀ (k : Nat) (hk : k < (ivs ++ [(zan, zad, zbn, zbd)]).length),
      let (an, ad, bn, bd) := (ivs ++ [(zan, zad, zbn, zbd)])[k]'hk
      0 < ad ∧ 0 < bd ∧ an * bd < bn * ad ∧
      let va := zPolyEvalHomogRef cs an ad
      let vb := zPolyEvalHomogRef cs bn bd
      (va < 0 ∧ 0 < vb) ∨ (0 < va ∧ vb < 0)) ∧
    (∀ (k : Nat) (hk : k + 1 < (ivs ++ [(zan, zad, zbn, zbd)]).length),
      let (_, _, bn, bd) := (ivs ++ [(zan, zad, zbn, zbd)])[k]'(Nat.lt_of_succ_lt hk)
      let (an', ad', _, _) := (ivs ++ [(zan, zad, zbn, zbd)])[k + 1]'hk
      bn * ad' < an' * bd) := by
  refine ⟨?_, ?_, ?_⟩
  · have h4 : decodeBiList inWs pos2 4 = some ([zan, zad, zbn, zbd], pa4) := by
      simp only [decodeBiList]
      rw [hdeca1]; dsimp only; rw [hdeca2]; dsimp only; rw [hdeca3]; dsimp only; rw [hdeca4]
    exact decodeIsoIntervals_append_one hdecIv h4
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < ivs.length
    · rw [List.getElem_append_left hlt]; exact hSign k hlt
    · have hke : k = ivs.length := by omega
      subst hke; rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨hzadPos, hzbdPos, hordI, hOpp⟩
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < ivs.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
      exact hDisj k hlt
    · have hposIv : 0 < ivs.length := by omega
      have hkEq : k = ivs.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [show k + 1 - ivs.length = 0 by omega, List.getElem_cons_zero]
      simpa [hkEq] using hPrevLt hposIv

theorem ca_cert_hilbert_ivt_wp (Γ : Env)
    (hRead : Γ.Has "ca_cert_read_bi" caCertReadBiSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hEval : Γ.Has "ca_cert_eval_zpoly_sgn" caCertEvalZPolySgnSpec) :
    ∀ xs m Q X, caCertHilbertIvtSpec xs m Q X →
      Func.wp Γ ca_cert_hilbert_ivt.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, outPtr, outWords, ⟨⟩⟩ m Q X
    ⟨st, inWs, outWs, R, hwf, hinW, houtW, hinFit, houtFit, hm, hQ⟩
  have hret0 : ∀ st' outWs' m', st'.Wf → st.Extends st' → outWs'.length = outWs.length →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ array64 outPtr outWs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun st' outWs' m' hwf' hExt' hlen' hm' =>
      hQ 0#64 st' outWs' m' (Or.inl rfl) hwf' hExt' hlen' (fun h => absurd h (by decide)) hm'
  dsimp only [Func.wp, ca_cert_hilbert_ivt, ca_cert_hilbert_ivt_body]
  fsteps_straight
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun hinGe3 => ?_⟩
  have h3in : 3 ≤ inWs.length := by
    have h1 := bv64_ult_false_m hinGe3; change 3 ≤ inWords.toNat at h1; omega
  have hLdN : loadVal m i64 (inPtr + 8#64) = some (inWs[1]'(by omega)) :=
    loadVal_array64 (a := inPtr) (xs := inWs) (i := 1) (by omega) (fperm% hm)
  fsteps_straight; refine wp_ld hLdN ?_; fsteps_straight
  generalize hnWEq : inWs[1]'(by omega) = nW
  refine wp_jnz_eq (fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm) fun hnNz => ?_
  fsteps_straight
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun hnLe64 => ?_⟩
  fsteps_straight
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun houtGe => ?_⟩
  have hnPos : 1 ≤ nW.toNat := Nat.pos_of_ne_zero fun h0 => hnNz (BitVec.eq_of_toNat_eq h0)
  have hn64 : nW.toNat ≤ 64 := by
    have h1 := bv64_ult_false_m hnLe64; change nW.toNat ≤ 64 at h1; exact h1
  have hnOut : nW.toNat + 2 ≤ outWs.length := by
    have h1 := bv64_ult_false_m houtGe
    have hadd : (nW + 2#64).toNat = nW.toNat + 2 := by c0_grind
    rw [houtW] at h1; rw [← hadd]; exact h1
  have houtSplit : array64 outPtr outWs =
      (array64 outPtr (outWs.take 1) ⋆ array64 (outPtr + 8#64) (outWs.drop 1)) := by
    simpa using array64_split_ca (p := outPtr) (xs := outWs) (k := 1) (by omega) (by omega)
  have hmSplit : (BiPool.At pool st ⋆ array64 inPtr inWs ⋆
      array64 (outPtr + 8#64) (outWs.drop 1) ⋆ (array64 outPtr (outWs.take 1) ⋆ R)) m := by
    rw [houtSplit] at hm; fperm hm
  have hrejoin0 : ∀ st' csWs' m', st'.Wf → st.Extends st' → csWs'.length = outWs.length - 1 →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ array64 (outPtr + 8#64) csWs' ⋆
        (array64 outPtr (outWs.take 1) ⋆ R)) m' → Q (0#64, ()) m' := by
    intro st' csWs' m' hwf' hExt' hlen' hm'
    have ha := array64_append outPtr (outWs.take 1) csWs'
    have ht1 : (outWs.take 1).length = 1 := by simp; omega
    rw [ht1] at ha
    have hcomb : ((array64 outPtr (outWs.take 1) ⋆ array64 (outPtr + 8#64) csWs') ⋆
        (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R)) m' := fperm% hm'
    rw [← ha] at hcomb
    exact hret0 st' (outWs.take 1 ++ csWs') m' hwf' hExt' (by simp [ht1, hlen']; omega)
      (fperm% hcomb)
  -- Loop 1: read `n + 1` coefficients `c_0..c_n` into `cs[0..n+1)`
  refine wp_loop_group (fun k1 stL mL =>
    let pos := stL.1; let i := stL.2.1
    ∃ (st1 : PoolState) (csWs : List (BitVec 64)) (cs : List Int),
      st1.Wf ∧ st.Extends st1 ∧ csWs.length = outWs.length - 1 ∧
      i.toNat ≤ nW.toNat + 1 ∧ k1 = nW.toNat + 1 - i.toNat ∧ cs.length = i.toNat ∧
      decodeBiList inWs 2 i.toNat = some (cs, pos.toNat) ∧
      (∀ (j : Nat) (h1 : j < i.toNat) (h2 : j < csWs.length) (h3 : j < cs.length),
        BigInt.Denotes st1 (csWs[j]'h2) (cs[j]'h3)) ∧
      (BiPool.At pool st1 ⋆ array64 inPtr inWs ⋆ array64 (outPtr + 8#64) csWs ⋆
        (array64 outPtr (outWs.take 1) ⋆ R)) mL) ?_ ?_
  · rintro J1 _ ⟨pos, i, ⟨⟩⟩ mL hBack1
      ⟨st1, csWs, cs, hwf1, hExt1, hcsL, hiLe, rfl, hcsLen, hdec, hdenCs, hm1⟩
    dsimp only [Blocks.get_here] at hiLe hcsLen hdec hdenCs ⊢
    fsteps_straight; refine ⟨fun hiLeN => ?_, fun hiGtN => ?_⟩
    · have hiLt : i.toNat ≤ nW.toNat := bv64_ule_true_m hiLeN
      refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, inWs, array64 (outPtr + 8#64) csWs ⋆ (array64 outPtr (outWs.take 1) ⋆ R),
        hwf1, hinW, hinFit, fperm% hm1, ?_⟩
      dsimp only; intro ch pos1 st2 m2 hwf2 hExt2 hch hm2; fsteps_straight
      have hExt02 := PoolState.Extends.trans hExt1 hExt2
      refine wp_jnz_eq (fun _ => hrejoin0 st2 csWs m2 hwf2 hExt02 hcsL (fperm% hm2)) fun hchNz => ?_
      obtain ⟨zch, hdecCh, hchD, _⟩ := hch hchNz
      have hst := store_array64 (m := m2) (a := outPtr + 8#64) (xs := csWs) (i := i.toNat)
        (v := ch) (R := BiPool.At pool st2 ⋆ array64 inPtr inWs ⋆
          (array64 outPtr (outWs.take 1) ⋆ R)) (by omega) (fperm% hm2)
      rw [← ptr_add_mul8_ca (outPtr + 8#64) i] at hst
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by c0_grind
      fsteps_straight; dsimp only [lift2, Arg.val]
      refine wp_st (p := outPtr + 8#64 + i * 8#64) hst.1 ?_; fsteps_straight
      refine hBack1 (nW.toNat + 1 - (i + 1#64).toNat) (pos1, i + 1#64, ()) _
        (by dsimp only; omega) ⟨st2, csWs.set i.toNat ch, cs ++ [zch], hwf2, hExt02,
          by simp [hcsL], by dsimp only; omega, rfl, by dsimp only; simp [hcsLen, hi1],
          by dsimp only; rw [hi1]; exact decodeBiList_append_one hdec hdecCh, ?_, ?_⟩
      · intro j hj1 hj2 hj3
        dsimp only at hj1; rw [hi1] at hj1
        by_cases hjEq : j = i.toNat
        · subst hjEq
          rw [List.getElem_set_self, List.getElem_append_right (by omega)]
          simpa [hcsLen] using hchD
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
          exact BigInt.Denotes.mono hExt2 (hdenCs j (by omega) (by omega) (by omega))
      · have h := hst.2; fperm h
    · have hiEq : i.toNat = nW.toNat + 1 := by have := bv64_ule_false_m hiGtN; omega
      rw [hiEq] at hcsLen hdec hdenCs
      have hLdCn : loadVal mL i64 (outPtr + 8#64 + nW * 8#64) =
          some (csWs[nW.toNat]'(by omega)) := by
        rw [ptr_add_mul8_ca]
        exact loadVal_array64 (a := outPtr + 8#64) (xs := csWs) (i := nW.toNat) (by omega)
          (fperm% hm1)
      fsteps_straight; refine wp_ld hLdCn ?_; fsteps_straight
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, cs[nW.toNat]'(by omega), 0,
        array64 inPtr inWs ⋆ array64 (outPtr + 8#64) csWs ⋆ (array64 outPtr (outWs.take 1) ⋆ R),
        hwf1, hdenCs nW.toNat (by omega) (by omega) (by omega), BigInt.Denotes.zero st1,
        fperm% hm1, ?_⟩
      fsteps_straight; refine ⟨fun _ => hrejoin0 st1 csWs mL hwf1 hExt1 hcsL hm1, fun hcnGt => ?_⟩
      have hcnPos : 0 < cs.getD nW.toNat 0 := by
        have hpos := cmpInt64_sle_zero_false hcnGt
        rw [list_getD_eq_getElem_ca (by omega)]; exact hpos
      -- Loop 2: verify `n` strictly ordered disjoint sign-change intervals
      -- `selectJoinVars` order: `pos`, `i` (declared before loop 1), then `prev_bn`, `prev_bd`!
      let csPtr : Val i64 := outPtr + 1#64 * 8#64
      have hcsSplit : array64 (outPtr + 8#64) csWs =
          (array64 csPtr (csWs.take (nW.toNat + 1)) ⋆
            array64 (csPtr + BitVec.ofNat 64 (8 * (nW.toNat + 1)))
              (csWs.drop (nW.toNat + 1))) := by
        simpa [csPtr] using array64_split_ca (p := csPtr) (xs := csWs)
          (k := nW.toNat + 1) (by omega) (by omega)
      let Rtail : Mem 64 → Prop :=
        array64 (csPtr + BitVec.ofNat 64 (8 * (nW.toNat + 1))) (csWs.drop (nW.toNat + 1)) ⋆
          (array64 outPtr (outWs.take 1) ⋆ R)
      let Rcs : Mem 64 → Prop := array64 csPtr (csWs.take (nW.toNat + 1)) ⋆ Rtail
      let Rall : Mem 64 → Prop := array64 inPtr inWs ⋆ Rcs
      have hm1L2 : (BiPool.At pool st1 ⋆ Rall) mL := by
        rw [hcsSplit] at hm1; dsimp only [Rall, Rcs, Rtail]; fperm hm1
      have hrejoinL2 : ∀ st' m', (BiPool.At pool st' ⋆ Rall) m' →
          (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ array64 (outPtr + 8#64) csWs ⋆
            (array64 outPtr (outWs.take 1) ⋆ R)) m' := by
        intro st' m' hm'
        dsimp only [Rall, Rcs, Rtail] at hm'
        have h1 : ((array64 csPtr (csWs.take (nW.toNat + 1)) ⋆
            array64 (csPtr + BitVec.ofNat 64 (8 * (nW.toNat + 1)))
              (csWs.drop (nW.toNat + 1))) ⋆
            (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆
              (array64 outPtr (outWs.take 1) ⋆ R))) m' := fperm% hm'
        rw [← hcsSplit] at h1; fperm h1
      have hrejoin0L2 : ∀ st' m', st'.Wf → st.Extends st' →
          (BiPool.At pool st' ⋆ Rall) m' → Q (0#64, ()) m' :=
        fun st' m' hwf' hExt' hm' => hrejoin0 st' csWs m' hwf' hExt' hcsL (hrejoinL2 st' m' hm')
      have hrejoin0Read : ∀ st' m', st'.Wf → st.Extends st' →
          (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ Rcs) m' → Q (0#64, ()) m' := by
        intro st' m' hwf' hExt' hm'
        exact hrejoin0L2 st' m' hwf' hExt' (by dsimp only [Rall]; fperm hm')
      refine wp_loop_group (fun k2 st2L m2L =>
        let pos2 := st2L.1; let jW := st2L.2.1; let pbn := st2L.2.2.1; let pbd := st2L.2.2.2.1
        ∃ (st2 : PoolState) (ivs : List (Int × Int × Int × Int)),
          st2.Wf ∧ st1.Extends st2 ∧ jW.toNat ≤ nW.toNat ∧ k2 = nW.toNat - jW.toNat ∧
          ivs.length = jW.toNat ∧
          decodeIsoIntervals inWs pos.toNat jW.toNat = some (ivs, pos2.toNat) ∧
          (∀ (hpos : 0 < ivs.length),
            BigInt.Denotes st2 pbn (ivs[ivs.length - 1]'(by omega)).2.2.1 ∧
            BigInt.Denotes st2 pbd (ivs[ivs.length - 1]'(by omega)).2.2.2) ∧
          (∀ (k : Nat) (hk : k < ivs.length),
            let (an, ad, bn, bd) := ivs[k]'hk
            0 < ad ∧ 0 < bd ∧ an * bd < bn * ad ∧
            let va := zPolyEvalHomogRef cs an ad
            let vb := zPolyEvalHomogRef cs bn bd
            (va < 0 ∧ 0 < vb) ∨ (0 < va ∧ vb < 0)) ∧
          (∀ (k : Nat) (hk : k + 1 < ivs.length),
            let (_, _, bn, bd) := ivs[k]'(Nat.lt_of_succ_lt hk)
            let (an', ad', _, _) := ivs[k + 1]'hk
            bn * ad' < an' * bd) ∧
          (BiPool.At pool st2 ⋆ Rall) m2L) ?_ ?_
      · rintro J2 _ ⟨pos2, jW, pbn, pbd, ⟨⟩⟩ m2L hBack2
          ⟨st2, ivs, hwf2, hExt12, hjLe, rfl, hivLen, hdecIv, hpbnD, hSign, hDisj, hm2⟩
        dsimp only [Blocks.get_here] at hjLe hivLen hdecIv hpbnD hSign hDisj ⊢
        fsteps_straight
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        refine ⟨fun hjLt => ?_, fun hjGe => ?_⟩
        · have hjLtN : jW.toNat < nW.toNat := bv64_ult_true_m hjLt
          have hm2Read : (BiPool.At pool st2 ⋆ array64 inPtr inWs ⋆ Rcs) m2L := by
            dsimp only [Rall] at hm2; fperm hm2
          refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, inWs, Rcs, hwf2, hinW, hinFit, hm2Read, ?_⟩
          dsimp only; intro an pa1 sta1 ma1 hwfa1 hExta1 han hma1; fsteps_straight
          have hE1 := PoolState.Extends.trans hExt02 hExta1
          refine wp_jnz_eq (fun _ => hrejoin0Read sta1 ma1 hwfa1 hE1 hma1) fun hanNz => ?_
          obtain ⟨zan, hdeca1, hanD, _⟩ := han hanNz
          refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
          refine ⟨sta1, inWs, Rcs, hwfa1, hinW, hinFit, hma1, ?_⟩
          dsimp only; intro ad pa2 sta2 ma2 hwfa2 hExta2 had hma2; fsteps_straight
          have hE2 := PoolState.Extends.trans hE1 hExta2
          refine wp_jnz_eq (fun _ => hrejoin0Read sta2 ma2 hwfa2 hE2 hma2) fun hadNz => ?_
          obtain ⟨zad, hdeca2, hadD, _⟩ := had hadNz
          refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
          refine ⟨sta2, inWs, Rcs, hwfa2, hinW, hinFit, hma2, ?_⟩
          dsimp only; intro bn pa3 sta3 ma3 hwfa3 hExta3 hbn hma3; fsteps_straight
          have hE3 := PoolState.Extends.trans hE2 hExta3
          refine wp_jnz_eq (fun _ => hrejoin0Read sta3 ma3 hwfa3 hE3 hma3) fun hbnNz => ?_
          obtain ⟨zbn, hdeca3, hbnD, _⟩ := hbn hbnNz
          refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
          refine ⟨sta3, inWs, Rcs, hwfa3, hinW, hinFit, hma3, ?_⟩
          dsimp only; intro bd pa4 sta4 ma4 hwfa4 hExta4 hbd hma4; fsteps_straight
          have hE4 := PoolState.Extends.trans hE3 hExta4
          have hE24 := PoolState.Extends.trans hExta1 (PoolState.Extends.trans hExta2
            (PoolState.Extends.trans hExta3 hExta4))
          refine wp_jnz_eq (fun _ => hrejoin0Read sta4 ma4 hwfa4 hE4 hma4) fun hbdNz => ?_
          obtain ⟨zbd, hdeca4, hbdD, _⟩ := hbd hbdNz
          have hma4All : (BiPool.At pool sta4 ⋆ Rall) ma4 := by
            dsimp only [Rall]; fperm hma4
          have hanD4 := BigInt.Denotes.mono
            (PoolState.Extends.trans hExta2 (PoolState.Extends.trans hExta3 hExta4)) hanD
          have hadD4 := BigInt.Denotes.mono (PoolState.Extends.trans hExta3 hExta4) hadD
          have hbnD4 := BigInt.Denotes.mono hExta4 hbnD
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨sta4, zad, 0, Rall, hwfa4, hadD4, BigInt.Denotes.zero sta4, hma4All, ?_⟩
          fsteps_straight; refine ⟨fun _ => hrejoin0L2 sta4 ma4 hwfa4 hE4 hma4All, fun hadGt => ?_⟩
          have hzadPos : 0 < zad := cmpInt64_sle_zero_false hadGt
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨sta4, zbd, 0, Rall, hwfa4, hbdD, BigInt.Denotes.zero sta4, hma4All, ?_⟩
          fsteps_straight; refine ⟨fun _ => hrejoin0L2 sta4 ma4 hwfa4 hE4 hma4All, fun hbdGt => ?_⟩
          have hzbdPos : 0 < zbd := cmpInt64_sle_zero_false hbdGt
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨sta4, zan, zbd, Rall, hwfa4, hanD4, hbdD, hma4All, ?_⟩
          dsimp only; intro lhs stb1 mb1 hwfb1 hExtb1 hlhs hmb1
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨stb1, zbn, zad, Rall, hwfb1,
            BigInt.Denotes.mono hExtb1 hbnD4, BigInt.Denotes.mono hExtb1 hadD4, hmb1, ?_⟩
          dsimp only; intro rhs stb2 mb2 hwfb2 hExtb2 hrhs hmb2; fsteps_straight
          have hE4b2 := PoolState.Extends.trans hExtb1 hExtb2
          have hEb2 := PoolState.Extends.trans hE4 hE4b2
          refine wp_jnz_eq (fun _ => hrejoin0L2 stb2 mb2 hwfb2 hEb2 hmb2) fun hlhsNz => ?_
          fsteps_straight
          refine wp_jnz_eq (fun _ => hrejoin0L2 stb2 mb2 hwfb2 hEb2 hmb2) fun hrhsNz => ?_
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨stb2, zan * zbd, zbn * zad, Rall, hwfb2,
            BigInt.Denotes.mono hExtb2 (hlhs hlhsNz), hrhs hrhsNz, hmb2, ?_⟩
          fsteps_straight; refine ⟨fun _ => hrejoin0L2 stb2 mb2 hwfb2 hEb2 hmb2, fun hordLt => ?_⟩
          have hordI : zan * zbd < zbn * zad := cmpInt64_sge_zero_false hordLt
          refine wp_join_group (ts := []) (fun _ mJ =>
            ∃ stJ : PoolState, stJ.Wf ∧ stb2.Extends stJ ∧
              (∀ (hpos : 0 < ivs.length),
                (ivs[ivs.length - 1]'(by omega)).2.2.1 * zad <
                  zan * (ivs[ivs.length - 1]'(by omega)).2.2.2) ∧
              (BiPool.At pool stJ ⋆ Rall) mJ) ?_ ?_
          · rintro _ ⟨⟩ mJ ⟨stJ, hwfJ, hExtb2J, hPrevLt, hmJ⟩
            dsimp only [Blocks.get_here]
            have hE0J := PoolState.Extends.trans hEb2 hExtb2J
            have hE1J := PoolState.Extends.trans hExt12
              (PoolState.Extends.trans hE24 (PoolState.Extends.trans hE4b2 hExtb2J))
            have hE4J := PoolState.Extends.trans hE4b2 hExtb2J
            have hcsDenJ : ∀ (r : Nat) (h1 : r < csWs.length) (h2 : r < cs.length),
                BigInt.Denotes stJ (csWs[r]'h1) (cs[r]'h2) := fun r h1 h2 =>
              BigInt.Denotes.mono hE1J (hdenCs r (by omega) h1 h2)
            have hmJEval : (BiPool.At pool stJ ⋆ array64 csPtr (csWs.take (nW.toNat + 1)) ⋆
                (array64 inPtr inWs ⋆ Rtail)) mJ := by
              dsimp only [Rall, Rcs] at hmJ; fperm hmJ
            refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
            refine ⟨stJ, csWs.take (nW.toNat + 1), cs, zan, zad, array64 inPtr inWs ⋆ Rtail,
              hwfJ, by simp [hcsL, hcsLen]; omega, by omega, by simp [hcsL]; omega,
              fun r h1 h2 => by rw [List.getElem_take]; exact hcsDenJ r (by omega) h2,
              BigInt.Denotes.mono hE4J hanD4, BigInt.Denotes.mono hE4J hadD4, hmJEval, ?_⟩
            dsimp only; intro sa stS1 mS1 hwfS1 hExtS1 hsa hmS1
            have hES1 := PoolState.Extends.trans hE0J hExtS1
            refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
            refine ⟨stS1, csWs.take (nW.toNat + 1), cs, zbn, zbd, array64 inPtr inWs ⋆ Rtail,
              hwfS1, by simp [hcsL, hcsLen]; omega, by omega, by simp [hcsL]; omega,
              fun r h1 h2 => by
                rw [List.getElem_take]
                exact BigInt.Denotes.mono hExtS1 (hcsDenJ r (by omega) h2),
              BigInt.Denotes.mono (PoolState.Extends.trans hE4J hExtS1) hbnD4,
              BigInt.Denotes.mono (PoolState.Extends.trans hE4J hExtS1) hbdD, hmS1, ?_⟩
            dsimp only; intro sb stS2 mS2 hwfS2 hExtS2 hsb hmS2; fsteps_straight
            have hES2 := PoolState.Extends.trans hES1 hExtS2
            have hmS2All : (BiPool.At pool stS2 ⋆ Rall) mS2 := by
              dsimp only [Rall, Rcs]; fperm hmS2
            refine wp_jnz_eq (fun _ => hrejoin0L2 stS2 mS2 hwfS2 hES2 hmS2All) fun hsaNe2 => ?_
            fsteps_straight
            refine wp_jnz_eq (fun _ => hrejoin0L2 stS2 mS2 hwfS2 hES2 hmS2All) fun hsbNe2 => ?_
            have hsaEq : sa = cmpInt64 (zPolyEvalHomogRef cs zan zad) 0 := by
              have h := hsa hsaNe2; rwa [List.take_of_length_le (by omega)] at h
            have hsbEq : sb = cmpInt64 (zPolyEvalHomogRef cs zbn zbd) 0 := by
              have h := hsb hsbNe2; rwa [List.take_of_length_le (by omega)] at h
            refine wp_join_group (ts := []) (fun _ mOpp =>
              mS2 = mOpp ∧
                ((zPolyEvalHomogRef cs zan zad < 0 ∧ 0 < zPolyEvalHomogRef cs zbn zbd) ∨
                 (0 < zPolyEvalHomogRef cs zan zad ∧ zPolyEvalHomogRef cs zbn zbd < 0))) ?_ ?_
            · rintro _ ⟨⟩ mOpp ⟨rfl, hOpp⟩
              dsimp only [Blocks.get_here]; fsteps_straight
              have hj1 : (jW + 1#64).toNat = jW.toNat + 1 := by c0_grind
              have hStep := hilbert_step_inv (hivLen ▸ hdecIv) hdeca1 hdeca2 hdeca3 hdeca4
                hzadPos hzbdPos hordI hOpp hPrevLt hSign hDisj
              refine hBack2 (nW.toNat - (jW + 1#64).toNat) (pa4, jW + 1#64, bn, bd, ()) mS2
                (by dsimp only; omega)
                ⟨stS2, ivs ++ [(zan, zad, zbn, zbd)], hwfS2,
                  PoolState.Extends.trans hE1J (PoolState.Extends.trans hExtS1 hExtS2),
                  by dsimp only; omega, rfl, by dsimp only; simp [hivLen, hj1],
                  by dsimp only; rw [hj1, ← hivLen]; exact hStep.1, ?_, hStep.2.1, hStep.2.2,
                  hmS2All⟩
              intro _
              have hE4S2 := PoolState.Extends.trans hE4J (PoolState.Extends.trans hExtS1 hExtS2)
              dsimp only
              simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
              rw [List.getElem_append_right (Nat.le_refl _)]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              exact ⟨BigInt.Denotes.mono hE4S2 hbnD4, BigInt.Denotes.mono hE4S2 hbdD⟩
            · intro Jopp hJopp
              refine wp_join_group (ts := []) (fun _ m2nd => mS2 = m2nd) ?_ ?_
              · rintro _ ⟨⟩ m2nd rfl
                dsimp only [Blocks.get_here]; fsteps_straight
                refine ⟨fun h3 => ?_, fun _ => hrejoin0L2 stS2 mS2 hwfS2 hES2 hmS2All⟩
                fsteps_straight
                refine ⟨fun h4 => ?_, fun _ => hrejoin0L2 stS2 mS2 hwfS2 hES2 hmS2All⟩
                have h3' : BitVec.slt 0#64 sa = true := h3
                have h4' : BitVec.slt sb 0#64 = true := h4
                exact hJopp () mS2 ⟨rfl, Or.inr
                  ⟨(cmpInt64_gt_zero_iff _).mp (hsaEq ▸ h3'),
                   (cmpInt64_lt_zero_iff _).mp (hsbEq ▸ h4')⟩⟩
              · intro J2nd hJ2nd; fsteps_straight
                refine ⟨fun h1 => ?_, fun _ => hJ2nd () mS2 rfl⟩
                fsteps_straight; refine ⟨fun h2 => ?_, fun _ => hJ2nd () mS2 rfl⟩
                have h1' : BitVec.slt sa 0#64 = true := h1
                have h2' : BitVec.slt 0#64 sb = true := h2
                exact hJopp () mS2 ⟨rfl, Or.inl
                  ⟨(cmpInt64_lt_zero_iff _).mp (hsaEq ▸ h1'),
                   (cmpInt64_gt_zero_iff _).mp (hsbEq ▸ h2')⟩⟩
          · intro Jp hJp; fsteps_straight
            refine ⟨fun hjGt0 => ?_, fun hjEq0 => ?_⟩
            · have hjPos : 0 < ivs.length := by
                have := bv64_ult_true_m hjGt0; change 0 < jW.toNat at this; omega
              obtain ⟨hpbnD2, hpbdD2⟩ := hpbnD hjPos
              have hE2b2 := PoolState.Extends.trans hE24 hE4b2
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨stb2, (ivs[ivs.length - 1]'(by omega)).2.2.1, zad, Rall, hwfb2,
                BigInt.Denotes.mono hE2b2 hpbnD2, BigInt.Denotes.mono hE4b2 hadD4, hmb2, ?_⟩
              dsimp only; intro pl stc1 mc1 hwfc1 hExtc1 hpl hmc1
              refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
              refine ⟨stc1, zan, (ivs[ivs.length - 1]'(by omega)).2.2.2, Rall, hwfc1,
                BigInt.Denotes.mono (PoolState.Extends.trans hE4b2 hExtc1) hanD4,
                BigInt.Denotes.mono (PoolState.Extends.trans hE2b2 hExtc1) hpbdD2, hmc1, ?_⟩
              dsimp only; intro pr stc2 mc2 hwfc2 hExtc2 hpr hmc2; fsteps_straight
              have hEc2 := PoolState.Extends.trans hEb2 (PoolState.Extends.trans hExtc1 hExtc2)
              refine wp_jnz_eq (fun _ => hrejoin0L2 stc2 mc2 hwfc2 hEc2 hmc2) fun hplNz => ?_
              fsteps_straight
              refine wp_jnz_eq (fun _ => hrejoin0L2 stc2 mc2 hwfc2 hEc2 hmc2) fun hprNz => ?_
              refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
              refine ⟨stc2, (ivs[ivs.length - 1]'(by omega)).2.2.1 * zad,
                zan * (ivs[ivs.length - 1]'(by omega)).2.2.2, Rall, hwfc2,
                BigInt.Denotes.mono hExtc2 (hpl hplNz), hpr hprNz, hmc2, ?_⟩
              fsteps_straight
              refine ⟨fun _ => hrejoin0L2 stc2 mc2 hwfc2 hEc2 hmc2, fun hltPrev => ?_⟩
              refine hJp () mc2 ⟨stc2, hwfc2, PoolState.Extends.trans hExtc1 hExtc2, fun _ => ?_,
                hmc2⟩
              exact cmpInt64_sge_zero_false hltPrev
            · have hj0 : ivs.length = 0 := by
                have := bv64_ult_false_m hjEq0; change jW.toNat ≤ 0 at this; omega
              exact hJp () mb2 ⟨stb2, hwfb2, PoolState.Extends.refl stb2, fun h => by omega, hmb2⟩
        · have hjEq : jW.toNat = nW.toNat := by have := bv64_ult_false_m hjGe; omega
          rw [hjEq] at hdecIv
          have hm2Full := hrejoinL2 st2 m2L hm2
          have ha := array64_append outPtr (outWs.take 1) csWs
          have ht1 : (outWs.take 1).length = 1 := by simp; omega
          rw [ht1] at ha
          have hcomb : ((array64 outPtr (outWs.take 1) ⋆ array64 (outPtr + 8#64) csWs) ⋆
              (BiPool.At pool st2 ⋆ array64 inPtr inWs ⋆ R)) m2L := fperm% hm2Full
          rw [← ha] at hcomb
          refine hQ 1#64 st2 (outWs.take 1 ++ csWs) m2L (Or.inr rfl) hwf2 hExt02
            (by simp [ht1, hcsL]; omega) (fun _ => ?_) (fperm% hcomb)
          have hn1Get : (inWs.getD 1 0#64).toNat = nW.toNat := by
            rw [list_getD_eq_getElem_ca (by omega), hnWEq]
          rw [hn1Get]
          exact ⟨hnPos, hn64, cs, pos.toNat, ivs, pos2.toNat, hdec, hdecIv, hcnPos, hSign, hDisj⟩
      · intro J2 hJ2; fsteps_straight
        refine hJ2 nW.toNat (pos, 0#64, 1#64, 3#64, ()) mL
          ⟨st1, [], hwf1, PoolState.Extends.refl st1, by simp, by simp, rfl, rfl,
            fun h => absurd h (Nat.not_lt_zero _),
            fun _ hk => absurd hk (Nat.not_lt_zero _),
            fun _ hk => absurd hk (Nat.not_lt_zero _), hm1L2⟩
  · intro J1 hJ1; fsteps_straight
    refine hJ1 (nW.toNat + 1) (2#64, 0#64, ()) m
      ⟨st, outWs.drop 1, [], hwf, PoolState.Extends.refl st, by simp, by simp, by simp, rfl,
        rfl, fun _ h1 => absurd h1 (Nat.not_lt_zero _), hmSplit⟩

/-! ### `ca_cert_poly_div_wp` -/

theorem ca_cert_poly_div_wp (Γ : Env)
    (hRead : Γ.Has "ca_cert_read_bi" caCertReadBiSpec)
    (hMul : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec)
    (hAdd : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, caCertPolyDivSpec xs m Q X →
      Func.wp Γ ca_cert_poly_div.body xs m Q X := by
  rintro ⟨pool, inPtr, inWords, outPtr, outWords, ⟨⟩⟩ m Q X
    ⟨st, inWs, outWs, R, hwf, hinW, houtW, hinFit, houtFit, hm, hQ⟩
  have hret0 : ∀ st' outWs' m', st'.Wf → st.Extends st' → outWs'.length = outWs.length →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ array64 outPtr outWs' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun st' outWs' m' hwf' hExt' hlen' hm' =>
      hQ 0#64 st' outWs' m' (Or.inl rfl) hwf' hExt' hlen' (fun h => absurd h (by decide)) hm'
  dsimp only [Func.wp, ca_cert_poly_div, ca_cert_poly_div_body]
  fsteps_straight
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun hinGe4 => ?_⟩
  have h4in : 4 ≤ inWs.length := by
    have h1 := bv64_ult_false_m hinGe4; change 4 ≤ inWords.toNat at h1; omega
  have hLdLb : loadVal m i64 (inPtr + 8#64) = some (inWs[1]'(by omega)) :=
    loadVal_array64 (a := inPtr) (xs := inWs) (i := 1) (by omega) (fperm% hm)
  have hLdLq : loadVal m i64 (inPtr + 16#64) = some (inWs[2]'(by omega)) :=
    loadVal_array64 (a := inPtr) (xs := inWs) (i := 2) (by omega) (fperm% hm)
  fsteps_straight; refine wp_ld hLdLb ?_; fsteps_straight; refine wp_ld hLdLq ?_; fsteps_straight
  generalize hlbWEq : inWs[1]'(by omega) = lbW
  generalize hlqWEq : inWs[2]'(by omega) = lqW
  refine wp_jnz_eq (fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm)
    fun hlbNz => ?_
  fsteps_straight
  refine wp_jnz_eq (fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm)
    fun hlqNz => ?_
  fsteps_straight
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun hlbLe => ?_⟩
  fsteps_straight
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun hlqLe => ?_⟩
  have hlbPos : 1 ≤ lbW.toNat := Nat.pos_of_ne_zero fun h0 => hlbNz (BitVec.eq_of_toNat_eq h0)
  have hlqPos : 1 ≤ lqW.toNat := Nat.pos_of_ne_zero fun h0 => hlqNz (BitVec.eq_of_toNat_eq h0)
  have hlb128 : lbW.toNat ≤ 128 := by
    have h1 := bv64_ult_false_m hlbLe; change lbW.toNat ≤ 128 at h1; exact h1
  have hlq128 : lqW.toNat ≤ 128 := by
    have h1 := bv64_ult_false_m hlqLe; change lqW.toNat ≤ 128 at h1; exact h1
  fsteps_straight; dsimp only [lift2, Arg.val]
  generalize hlaWEq : lbW + lqW - 1#64 = laW
  have hlaTo : laW.toNat = lbW.toNat + lqW.toNat - 1 := by rw [← hlaWEq]; c0_grind
  refine ⟨fun _ => hret0 st outWs m hwf (PoolState.Extends.refl st) rfl hm, fun houtGe => ?_⟩
  have houtNeed : 1 + lbW.toNat + lqW.toNat + (lbW.toNat + lqW.toNat - 1) ≤ outWs.length := by
    have h1 := bv64_ult_false_m houtGe
    have hsum : (1#64 + lbW + lqW + laW).toNat =
        1 + lbW.toNat + lqW.toNat + (lbW.toNat + lqW.toNat - 1) := by
      rw [← hlaWEq]; c0_grind
    rw [houtW] at h1; rw [← hsum]; exact h1
  let bsPtr := outPtr + 8#64
  let qsPtr := bsPtr + lbW * 8#64
  let asPtr := qsPtr + lqW * 8#64
  let out0 := outWs.take 1
  let bsWs0 := (outWs.drop 1).take lbW.toNat
  let qsWs0 := (outWs.drop (1 + lbW.toNat)).take lqW.toNat
  let asWs0 := (outWs.drop (1 + lbW.toNat + lqW.toNat)).take (lbW.toNat + lqW.toNat - 1)
  let tailWs := outWs.drop (1 + lbW.toNat + lqW.toNat + (lbW.toNat + lqW.toNat - 1))
  have ho0L : out0.length = 1 := by simp [out0]; omega
  have hbs0L : bsWs0.length = lbW.toNat := by
    dsimp only [bsWs0]; rw [List.length_take, List.length_drop]; omega
  have hqs0L : qsWs0.length = lqW.toNat := by
    dsimp only [qsWs0]; rw [List.length_take, List.length_drop]; omega
  have has0L : asWs0.length = lbW.toNat + lqW.toNat - 1 := by
    dsimp only [asWs0]; rw [List.length_take, List.length_drop]; omega
  let Rtail := array64 outPtr out0 ⋆
    array64 (asPtr + BitVec.ofNat 64 (8 * (lbW.toNat + lqW.toNat - 1))) tailWs ⋆ R
  have hmParts0 : (BiPool.At pool st ⋆ array64 inPtr inWs ⋆
      array64 bsPtr bsWs0 ⋆ array64 qsPtr qsWs0 ⋆ array64 asPtr asWs0 ⋆ Rtail) m := by
    have hr := poly_div_repack_out (outPtr := outPtr) (lbW := lbW) (lqW := lqW)
      (tailWs := tailWs) ho0L hbs0L hqs0L has0L
    rw [poly_div_out_eq] at hr; rw [hr] at hm; dsimp only [Rtail]; fperm hm
  have hrejoin0 : ∀ st' bW qW aW m', st'.Wf → st.Extends st' →
      bW.length = lbW.toNat → qW.length = lqW.toNat → aW.length = lbW.toNat + lqW.toNat - 1 →
      (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆
        array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆ Rtail) m' →
      Q (0#64, ()) m' := by
    intro st' bW qW aW m' hwf' hExt' hbL hqL haL hm'
    have hr := poly_div_repack_out (outPtr := outPtr) (lbW := lbW) (lqW := lqW)
      (tailWs := tailWs) ho0L hbL hqL haL
    have hcomb : ((array64 outPtr out0 ⋆ array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆
        array64 (asPtr + BitVec.ofNat 64 (8 * (lbW.toNat + lqW.toNat - 1))) tailWs) ⋆
        (BiPool.At pool st' ⋆ array64 inPtr inWs ⋆ R)) m' := by
      dsimp only [Rtail] at hm'; fperm hm'
    rw [← hr] at hcomb
    exact hret0 st' (out0 ++ bW ++ qW ++ aW ++ tailWs) m' hwf' hExt'
      (by simp [out0, tailWs, hbL, hqL, haL]; omega) (fperm% hcomb)
  -- Loop 1: read `bs[0..lb)`
  refine wp_loop_group (fun k1 s1 mL =>
    let pos := s1.1; let i := s1.2.1
    ∃ (st1 : PoolState) (bW : List (BitVec 64)) (bs : List Int),
      st1.Wf ∧ st.Extends st1 ∧ bW.length = lbW.toNat ∧ i.toNat ≤ lbW.toNat ∧
      k1 = lbW.toNat - i.toNat ∧ bs.length = i.toNat ∧
      decodeBiList inWs 3 i.toNat = some (bs, pos.toNat) ∧
      (∀ (j : Nat) (h1 : j < i.toNat) (h2 : j < bW.length) (h3 : j < bs.length),
        BigInt.Denotes st1 (bW[j]'h2) (bs[j]'h3)) ∧
      (BiPool.At pool st1 ⋆ array64 inPtr inWs ⋆
        array64 bsPtr bW ⋆ array64 qsPtr qsWs0 ⋆ array64 asPtr asWs0 ⋆ Rtail) mL) ?_ ?_
  · rintro J1 _ ⟨pos1, i1, ⟨⟩⟩ m1 hBack1
      ⟨st1, bW, bs, hwf1, hExt1, hbL, hi1Le, rfl, hbsLen, hdecB, hdenB, hm1⟩
    dsimp only [Blocks.get_here] at hi1Le hbsLen hdecB hdenB ⊢
    fsteps_straight; refine ⟨fun hi1Lt => ?_, fun hi1Ge => ?_⟩
    · have hi1LtN : i1.toNat < lbW.toNat := bv64_ult_true_m hi1Lt
      refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, inWs,
        array64 bsPtr bW ⋆ array64 qsPtr qsWs0 ⋆ array64 asPtr asWs0 ⋆ Rtail,
        hwf1, hinW, hinFit, fperm% hm1, ?_⟩
      dsimp only; intro h pos1' st1' m1' hwf1' hExt1' hh hm1'; fsteps_straight
      have hE01' := PoolState.Extends.trans hExt1 hExt1'
      refine wp_jnz_eq (fun _ => hrejoin0 st1' bW qsWs0 asWs0 m1' hwf1' hE01' hbL hqs0L has0L
          (fperm% hm1')) fun hhNz => ?_
      obtain ⟨zh, hdecH, hhD, _⟩ := hh hhNz
      have hst := store_array64 (m := m1') (a := bsPtr) (xs := bW) (i := i1.toNat) (v := h)
        (R := BiPool.At pool st1' ⋆ array64 inPtr inWs ⋆
          array64 qsPtr qsWs0 ⋆ array64 asPtr asWs0 ⋆ Rtail) (by omega) (fperm% hm1')
      rw [← ptr_add_mul8_ca bsPtr i1] at hst
      have hi1Next : (i1 + 1#64).toNat = i1.toNat + 1 := by c0_grind
      fsteps_straight; dsimp only [lift2, Arg.val]
      refine wp_st (p := bsPtr + i1 * 8#64) hst.1 ?_; fsteps_straight
      refine hBack1 (lbW.toNat - (i1 + 1#64).toNat) (pos1', i1 + 1#64, ()) _
        (by dsimp only; omega) ⟨st1', bW.set i1.toNat h, bs ++ [zh], hwf1', hE01',
          by simp [hbL], by dsimp only; omega, rfl, by dsimp only; simp [hbsLen, hi1Next],
          by dsimp only; rw [hi1Next]; exact decodeBiList_append_one hdecB hdecH, ?_, ?_⟩
      · intro j hj1 hj2 hj3
        dsimp only at hj1; rw [hi1Next] at hj1
        by_cases hjEq : j = i1.toNat
        · subst hjEq; rw [List.getElem_set_self, List.getElem_append_right (by omega)]
          simpa [hbsLen] using hhD
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
          exact BigInt.Denotes.mono hExt1' (hdenB j (by omega) (by omega) (by omega))
      · have hm2 := hst.2; fperm hm2
    · have hi1Eq : i1.toNat = lbW.toNat := by have := bv64_ult_false_m hi1Ge; omega
      rw [hi1Eq] at hbsLen hdecB hdenB
      -- Loop 2: read `qs[0..lq)`
      refine wp_loop_group (fun k2 s2 mL =>
        let pos := s2.1; let i := s2.2.1
        ∃ (st2 : PoolState) (qW : List (BitVec 64)) (qs : List Int),
          st2.Wf ∧ st1.Extends st2 ∧ qW.length = lqW.toNat ∧ i.toNat ≤ lqW.toNat ∧
          k2 = lqW.toNat - i.toNat ∧ qs.length = i.toNat ∧
          decodeBiList inWs pos1.toNat i.toNat = some (qs, pos.toNat) ∧
          (∀ (j : Nat) (h1 : j < i.toNat) (h2 : j < qW.length) (h3 : j < qs.length),
            BigInt.Denotes st2 (qW[j]'h2) (qs[j]'h3)) ∧
          (BiPool.At pool st2 ⋆ array64 inPtr inWs ⋆
            array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr asWs0 ⋆ Rtail) mL) ?_ ?_
      · rintro J2 _ ⟨pos2, i2, ⟨⟩⟩ m2 hBack2
          ⟨st2, qW, qs, hwf2, hExt12, hqL, hi2Le, rfl, hqsLen, hdecQ, hdenQ, hm2⟩
        dsimp only [Blocks.get_here] at hi2Le hqsLen hdecQ hdenQ ⊢
        fsteps_straight
        have hE02 := PoolState.Extends.trans hExt1 hExt12
        refine ⟨fun hi2Lt => ?_, fun hi2Ge => ?_⟩
        · have hi2LtN : i2.toNat < lqW.toNat := bv64_ult_true_m hi2Lt
          refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
          refine ⟨st2, inWs,
            array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr asWs0 ⋆ Rtail,
            hwf2, hinW, hinFit, fperm% hm2, ?_⟩
          dsimp only; intro h pos2' st2' m2' hwf2' hExt2' hh hm2'; fsteps_straight
          have hE02' := PoolState.Extends.trans hE02 hExt2'
          refine wp_jnz_eq (fun _ => hrejoin0 st2' bW qW asWs0 m2' hwf2' hE02' hbL hqL has0L
              (fperm% hm2')) fun hhNz => ?_
          obtain ⟨zh, hdecH, hhD, _⟩ := hh hhNz
          have hst := store_array64 (m := m2') (a := qsPtr) (xs := qW) (i := i2.toNat) (v := h)
            (R := BiPool.At pool st2' ⋆ array64 inPtr inWs ⋆
              array64 bsPtr bW ⋆ array64 asPtr asWs0 ⋆ Rtail) (by omega) (fperm% hm2')
          rw [← ptr_add_mul8_ca qsPtr i2] at hst
          have hi2Next : (i2 + 1#64).toNat = i2.toNat + 1 := by c0_grind
          fsteps_straight; dsimp only [lift2, Arg.val]
          refine wp_st (p := qsPtr + i2 * 8#64) hst.1 ?_; fsteps_straight
          refine hBack2 (lqW.toNat - (i2 + 1#64).toNat) (pos2', i2 + 1#64, ()) _
            (by dsimp only; omega) ⟨st2', qW.set i2.toNat h, qs ++ [zh], hwf2',
              PoolState.Extends.trans hExt12 hExt2', by simp [hqL], by dsimp only; omega, rfl,
              by dsimp only; simp [hqsLen, hi2Next],
              by dsimp only; rw [hi2Next]; exact decodeBiList_append_one hdecQ hdecH, ?_, ?_⟩
          · intro j hj1 hj2 hj3
            dsimp only at hj1; rw [hi2Next] at hj1
            by_cases hjEq : j = i2.toNat
            · subst hjEq; rw [List.getElem_set_self, List.getElem_append_right (by omega)]
              simpa [hqsLen] using hhD
            · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
              exact BigInt.Denotes.mono hExt2' (hdenQ j (by omega) (by omega) (by omega))
          · have hm3 := hst.2; fperm hm3
        · have hi2Eq : i2.toNat = lqW.toNat := by have := bv64_ult_false_m hi2Ge; omega
          rw [hi2Eq] at hqsLen hdecQ hdenQ
          -- Loop 3: read `as[0..la)`
          refine wp_loop_group (fun k3 s3 mL =>
            let pos := s3.1; let i := s3.2.1
            ∃ (st3 : PoolState) (aW : List (BitVec 64)) (as : List Int),
              st3.Wf ∧ st2.Extends st3 ∧ aW.length = lbW.toNat + lqW.toNat - 1 ∧
              i.toNat ≤ lbW.toNat + lqW.toNat - 1 ∧ k3 = lbW.toNat + lqW.toNat - 1 - i.toNat ∧
              as.length = i.toNat ∧ decodeBiList inWs pos2.toNat i.toNat = some (as, pos.toNat) ∧
              (∀ (j : Nat) (h1 : j < i.toNat) (h2 : j < aW.length) (h3 : j < as.length),
                BigInt.Denotes st3 (aW[j]'h2) (as[j]'h3)) ∧
              (BiPool.At pool st3 ⋆ array64 inPtr inWs ⋆
                array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆ Rtail) mL) ?_ ?_
          · rintro J3 _ ⟨pos3, i3, ⟨⟩⟩ m3 hBack3
              ⟨st3, aW, as, hwf3, hExt23, haL, hi3Le, rfl, hasLen, hdecA, hdenA, hm3⟩
            dsimp only [Blocks.get_here] at hi3Le hasLen hdecA hdenA ⊢
            fsteps_straight
            have hE03 := PoolState.Extends.trans hE02 hExt23
            refine ⟨fun hi3Lt => ?_, fun hi3Ge => ?_⟩
            · have hi3LtN : i3.toNat < lbW.toNat + lqW.toNat - 1 := by
                have := bv64_ult_true_m hi3Lt; rw [← hlaTo]; exact this
              refine wp_call_spec hRead ?_; dsimp only [vals, Arg.val]
              refine ⟨st3, inWs,
                array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆ Rtail,
                hwf3, hinW, hinFit, fperm% hm3, ?_⟩
              dsimp only; intro h pos3' st3' m3' hwf3' hExt3' hh hm3'; fsteps_straight
              have hE03' := PoolState.Extends.trans hE03 hExt3'
              refine wp_jnz_eq (fun _ => hrejoin0 st3' bW qW aW m3' hwf3' hE03' hbL hqL haL
                  (fperm% hm3')) fun hhNz => ?_
              obtain ⟨zh, hdecH, hhD, _⟩ := hh hhNz
              have hst := store_array64 (m := m3') (a := asPtr) (xs := aW) (i := i3.toNat) (v := h)
                (R := BiPool.At pool st3' ⋆ array64 inPtr inWs ⋆
                  array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ Rtail) (by omega) (fperm% hm3')
              rw [← ptr_add_mul8_ca asPtr i3] at hst
              have hi3Next : (i3 + 1#64).toNat = i3.toNat + 1 := by c0_grind
              fsteps_straight; dsimp only [lift2, Arg.val]
              refine wp_st (p := asPtr + i3 * 8#64) hst.1 ?_; fsteps_straight
              refine hBack3 (lbW.toNat + lqW.toNat - 1 - (i3 + 1#64).toNat)
                (pos3', i3 + 1#64, ()) _ (by dsimp only; omega)
                ⟨st3', aW.set i3.toNat h, as ++ [zh], hwf3',
                  PoolState.Extends.trans hExt23 hExt3', by simp [haL], by dsimp only; omega, rfl,
                  by dsimp only; simp [hasLen, hi3Next],
                  by dsimp only; rw [hi3Next]; exact decodeBiList_append_one hdecA hdecH, ?_, ?_⟩
              · intro j hj1 hj2 hj3
                dsimp only at hj1; rw [hi3Next] at hj1
                by_cases hjEq : j = i3.toNat
                · subst hjEq; rw [List.getElem_set_self, List.getElem_append_right (by omega)]
                  simpa [hasLen] using hhD
                · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
                  exact BigInt.Denotes.mono hExt3' (hdenA j (by omega) (by omega) (by omega))
              · have hm4 := hst.2; fperm hm4
            · have hi3Eq : i3.toNat = lbW.toNat + lqW.toNat - 1 := by
                have := bv64_ult_false_m hi3Ge; rw [hlaTo] at this; omega
              rw [hi3Eq] at hasLen hdecA hdenA
              -- Loop 4: outer `k < la`, inner `ib < lb` verifying `zPolyMulCoeff bs qs k == as[k]`
              refine wp_loop_group (fun k4 s4 mL =>
                let kW := s4.1
                ∃ st4 : PoolState,
                  st4.Wf ∧ st3.Extends st4 ∧ kW.toNat ≤ lbW.toNat + lqW.toNat - 1 ∧
                  k4 = lbW.toNat + lqW.toNat - 1 - kW.toNat ∧
                  (∀ k < kW.toNat, zPolyMulCoeff bs qs k = as.getD k 0) ∧
                  (BiPool.At pool st4 ⋆ array64 inPtr inWs ⋆
                    array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆ Rtail) mL) ?_ ?_
              · rintro J4 _ ⟨kW, ⟨⟩⟩ m4 hBack4 ⟨st4, hwf4, hExt34, hkLe, rfl, hAllK, hm4⟩
                dsimp only [Blocks.get_here] at hkLe hAllK ⊢
                fsteps_straight
                have hE04 := PoolState.Extends.trans hE03 hExt34
                refine ⟨fun hkLt => ?_, fun hkGe => ?_⟩
                · have hkLtN : kW.toNat < lbW.toNat + lqW.toNat - 1 := by
                    have := bv64_ult_true_m hkLt; rw [← hlaTo]; exact this
                  -- Loop 5: inner `ib < lb`
                  refine wp_loop_group (fun k5 s5 m5 =>
                    let acc := s5.1; let ibW := s5.2.1
                    ∃ st5 : PoolState,
                      st5.Wf ∧ st4.Extends st5 ∧ ibW.toNat ≤ lbW.toNat ∧
                      k5 = lbW.toNat - ibW.toNat ∧
                      BigInt.Denotes st5 acc ((List.range ibW.toNat).foldl (fun a j =>
                        if j ≤ kW.toNat ∧ kW.toNat - j < qs.length then
                          a + bs.getD j 0 * qs.getD (kW.toNat - j) 0
                        else a) 0) ∧
                      (BiPool.At pool st5 ⋆ array64 inPtr inWs ⋆
                        array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆ Rtail) m5) ?_ ?_
                  · rintro J5 _ ⟨acc, ibW, ⟨⟩⟩ m5 hBack5
                      ⟨st5, hwf5, hExt45, hibLe, rfl, haccD, hm5⟩
                    dsimp only [Blocks.get_here] at hibLe haccD ⊢
                    fsteps_straight
                    have hE05 := PoolState.Extends.trans hE04 hExt45
                    have hE15 := PoolState.Extends.trans hExt12
                      (PoolState.Extends.trans hExt23 (PoolState.Extends.trans hExt34 hExt45))
                    have hE25 := PoolState.Extends.trans hExt23
                      (PoolState.Extends.trans hExt34 hExt45)
                    refine ⟨fun hibLt => ?_, fun hibGe => ?_⟩
                    · have hibLtN : ibW.toNat < lbW.toNat := bv64_ult_true_m hibLt
                      have hibNext : (ibW + 1#64).toNat = ibW.toNat + 1 := by c0_grind
                      let curVal := (List.range ibW.toNat).foldl (fun a j =>
                        if j ≤ kW.toNat ∧ kW.toNat - j < qs.length then
                          a + bs.getD j 0 * qs.getD (kW.toNat - j) 0
                        else a) 0
                      let nxtVal := (List.range (ibW.toNat + 1)).foldl (fun a j =>
                        if j ≤ kW.toNat ∧ kW.toNat - j < qs.length then
                          a + bs.getD j 0 * qs.getD (kW.toNat - j) 0
                        else a) 0
                      let Iib : Tup Val [i64] → Mem 64 → Prop := fun accV mJ =>
                        ∃ stJ : PoolState, stJ.Wf ∧ st5.Extends stJ ∧
                          BigInt.Denotes stJ accV.1 nxtVal ∧
                          (BiPool.At pool stJ ⋆ array64 inPtr inWs ⋆
                            array64 bsPtr bW ⋆ array64 qsPtr qW ⋆ array64 asPtr aW ⋆ Rtail) mJ
                      refine wp_join_group (ts := [i64]) Iib ?_ ?_
                      · rintro _ ⟨acc', ⟨⟩⟩ mJ ⟨stJ, hwfJ, hExt5J, hacc'D, hmJ⟩
                        dsimp only [Blocks.get_here] at hacc'D ⊢; fsteps_straight
                        exact hBack5 (lbW.toNat - (ibW + 1#64).toNat) (acc', ibW + 1#64, ()) mJ
                          (by dsimp only; omega)
                          ⟨stJ, hwfJ, PoolState.Extends.trans hExt45 hExt5J,
                            by dsimp only; omega, rfl, by dsimp only; rw [hibNext]; exact hacc'D,
                            hmJ⟩
                      · intro Jib hJib; fsteps_straight
                        refine ⟨fun hibLeK => ?_, fun hibGtK => ?_⟩
                        · have hleK : ibW.toNat ≤ kW.toNat := bv64_ule_true_m hibLeK
                          have hiqTo : (kW - ibW).toNat = kW.toNat - ibW.toNat :=
                            BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hleK)
                          refine wp_join_group (ts := [i64]) Iib
                            (fun _ r m' hr => by
                              dsimp only [Blocks.get_here]; fsteps_straight; exact hJib r m' hr) ?_
                          intro Jiq hJiq; fsteps_straight; dsimp only [lift2, Arg.val]
                          refine ⟨fun hiqLt => ?_, fun hiqGe => ?_⟩
                          · have hiqLtN : kW.toNat - ibW.toNat < lqW.toNat := by
                              have := bv64_ult_true_m hiqLt; rw [← hiqTo]; exact this
                            have hLdB : loadVal m5 i64 (bsPtr + ibW * 8#64) =
                                some (bW[ibW.toNat]'(by omega)) := by
                              rw [ptr_add_mul8_ca]
                              exact loadVal_array64 (a := bsPtr) (xs := bW) (i := ibW.toNat)
                                (by omega) (fperm% hm5)
                            have hLdQ : loadVal m5 i64 (qsPtr + (kW - ibW) * 8#64) =
                                some (qW[kW.toNat - ibW.toNat]'(by omega)) := by
                              rw [ptr_add_mul8_ca, hiqTo]
                              exact loadVal_array64 (a := qsPtr) (xs := qW)
                                (i := kW.toNat - ibW.toNat) (by omega) (fperm% hm5)
                            fsteps_straight; refine wp_ld hLdB ?_; fsteps_straight
                            refine wp_ld hLdQ ?_; fsteps_straight
                            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                            refine ⟨st5, bs[ibW.toNat]'(by omega),
                              qs[kW.toNat - ibW.toNat]'(by omega),
                              array64 inPtr inWs ⋆ array64 bsPtr bW ⋆ array64 qsPtr qW ⋆
                                array64 asPtr aW ⋆ Rtail, hwf5,
                              BigInt.Denotes.mono hE15
                                (hdenB ibW.toNat hibLtN (by omega) (by omega)),
                              BigInt.Denotes.mono hE25
                                (hdenQ (kW.toNat - ibW.toNat) hiqLtN (by omega) (by omega)),
                              fperm% hm5, ?_⟩
                            dsimp only; intro pr st6 m6 hwf6 hExt56 hpr hm6; fsteps_straight
                            have hE06 := PoolState.Extends.trans hE05 hExt56
                            refine wp_jnz_eq (fun _ =>
                              hrejoin0 st6 bW qW aW m6 hwf6 hE06 hbL hqL haL
                                (fperm% hm6)) fun hprNz => ?_
                            refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
                            refine ⟨st6, curVal,
                              (bs[ibW.toNat]'(by omega)) * (qs[kW.toNat - ibW.toNat]'(by omega)),
                              array64 inPtr inWs ⋆ array64 bsPtr bW ⋆ array64 qsPtr qW ⋆
                                array64 asPtr aW ⋆ Rtail,
                              hwf6, BigInt.Denotes.mono hExt56 haccD, hpr hprNz, hm6, ?_⟩
                            dsimp only; intro acc1 st7 m7 hwf7 hExt67 hacc1 hm7; fsteps_straight
                            have hE07 := PoolState.Extends.trans hE06 hExt67
                            refine wp_jnz_eq (fun _ =>
                              hrejoin0 st7 bW qW aW m7 hwf7 hE07 hbL hqL haL
                                (fperm% hm7)) fun hacc1Nz => ?_
                            refine hJiq (acc1, ()) m7 ⟨st7, hwf7,
                              PoolState.Extends.trans hExt56 hExt67, ?_, fperm% hm7⟩
                            have hstep :=
                              zPolyMulCoeff_step_foldl bs qs kW.toNat ibW.toNat (by omega)
                            have hcond : ibW.toNat ≤ kW.toNat ∧ kW.toNat - ibW.toNat < qs.length :=
                              ⟨hleK, by omega⟩
                            dsimp only [nxtVal]
                            rw [hstep, ite_eq_left hcond, list_getD_eq_getElem_ca (by omega),
                              list_getD_eq_getElem_ca (by omega)]
                            exact hacc1 hacc1Nz
                          · have hiqNo :
                                ¬ (ibW.toNat ≤ kW.toNat ∧ kW.toNat - ibW.toNat < qs.length) := by
                              have := bv64_ult_false_m hiqGe; rw [hiqTo] at this; omega
                            refine hJiq (acc, ()) m5
                              ⟨st5, hwf5, PoolState.Extends.refl st5, ?_, hm5⟩
                            dsimp only [nxtVal]
                            rw [zPolyMulCoeff_step_foldl bs qs kW.toNat ibW.toNat (by omega),
                              ite_eq_right hiqNo]
                            exact haccD
                        · have hibNo :
                              ¬ (ibW.toNat ≤ kW.toNat ∧ kW.toNat - ibW.toNat < qs.length) := by
                            have := bv64_ule_false_m hibGtK; omega
                          refine hJib (acc, ()) m5 ⟨st5, hwf5, PoolState.Extends.refl st5, ?_, hm5⟩
                          dsimp only [nxtVal]
                          rw [zPolyMulCoeff_step_foldl bs qs kW.toNat ibW.toNat (by omega),
                            ite_eq_right hibNo]
                          exact haccD
                    · have hibEq : ibW.toNat = lbW.toNat := by have := bv64_ult_false_m hibGe; omega
                      have hLdA : loadVal m5 i64 (asPtr + kW * 8#64) =
                          some (aW[kW.toNat]'(by omega)) := by
                        rw [ptr_add_mul8_ca]
                        exact loadVal_array64 (a := asPtr) (xs := aW) (i := kW.toNat) (by omega)
                          (fperm% hm5)
                      fsteps_straight; refine wp_ld hLdA ?_; fsteps_straight
                      have haccCoeff : BigInt.Denotes st5 acc (zPolyMulCoeff bs qs kW.toNat) := by
                        unfold zPolyMulCoeff; rw [hbsLen, ← hibEq]; exact haccD
                      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
                      refine ⟨st5, zPolyMulCoeff bs qs kW.toNat, as[kW.toNat]'(by omega),
                        _, hwf5, haccCoeff,
                        BigInt.Denotes.mono (PoolState.Extends.trans hExt34 hExt45)
                          (hdenA kW.toNat hkLtN (by omega) (by omega)), fperm% hm5, ?_⟩
                      fsteps_straight; refine wp_jnz_ne (fun _ =>
                        hrejoin0 st5 bW qW aW m5 hwf5 hE05 hbL hqL haL hm5) fun hcmp0 => ?_
                      have hEqK : zPolyMulCoeff bs qs kW.toNat = as.getD kW.toNat 0 := by
                        rw [list_getD_eq_getElem_ca (by omega)]
                        exact (cmpInt64_eq_zero_iff_m _ _).mp hcmp0
                      have hkNext : (kW + 1#64).toNat = kW.toNat + 1 := by c0_grind
                      refine hBack4 (lbW.toNat + lqW.toNat - 1 - (kW + 1#64).toNat)
                        (kW + 1#64, ()) m5 (by dsimp only; omega)
                        ⟨st5, hwf5, PoolState.Extends.trans hExt34 hExt45,
                          by dsimp only; omega, rfl, fun k hk => ?_, hm5⟩
                      dsimp only at hk; rw [hkNext] at hk
                      by_cases hlt : k < kW.toNat
                      · exact hAllK k hlt
                      · have : k = kW.toNat := by omega
                        subst this; exact hEqK
                  · intro J5 hJ5; fsteps_straight
                    exact hJ5 lbW.toNat (1#64, 0#64, ()) m4
                      ⟨st4, hwf4, PoolState.Extends.refl st4, by simp, by simp,
                        BigInt.Denotes.zero st4, hm4⟩
                · have hkEq : kW.toNat = lbW.toNat + lqW.toNat - 1 := by
                    have := bv64_ult_false_m hkGe; rw [hlaTo] at this; omega
                  rw [hkEq] at hAllK
                  have hr := poly_div_repack_out (outPtr := outPtr) (lbW := lbW) (lqW := lqW)
                    (tailWs := tailWs) ho0L hbL hqL haL
                  have hcomb : ((array64 outPtr out0 ⋆ array64 bsPtr bW ⋆ array64 qsPtr qW ⋆
                      array64 asPtr aW ⋆
                      array64 (asPtr + BitVec.ofNat 64 (8 * (lbW.toNat + lqW.toNat - 1))) tailWs) ⋆
                      (BiPool.At pool st4 ⋆ array64 inPtr inWs ⋆ R)) m4 := by
                    dsimp only [Rtail] at hm4; fperm hm4
                  rw [← hr] at hcomb
                  refine hQ 1#64 st4 (out0 ++ bW ++ qW ++ aW ++ tailWs) m4 (Or.inr rfl) hwf4 hE04
                    (by simp [out0, tailWs, hbL, hqL, haL]; omega) (fun _ => ?_) (fperm% hcomb)
                  have hlbG : (inWs.getD 1 0#64).toNat = lbW.toNat := by
                    rw [list_getD_eq_getElem_ca (by omega), hlbWEq]
                  have hlqG : (inWs.getD 2 0#64).toNat = lqW.toNat := by
                    rw [list_getD_eq_getElem_ca (by omega), hlqWEq]
                  rw [hlbG, hlqG]
                  exact ⟨h4in, hlbPos, hlb128, hlqPos, hlq128,
                    bs, pos1.toNat, qs, pos2.toNat, as, pos3.toNat, hdecB, hdecQ, hdecA, hAllK⟩
              · intro J4 hJ4; fsteps_straight; exact hJ4 (lbW.toNat + lqW.toNat - 1) (0#64, ()) m3
                  ⟨st3, hwf3, PoolState.Extends.refl st3, by simp, by simp,
                    fun _ hk => absurd hk (Nat.not_lt_zero _), hm3⟩
          · intro J3 hJ3; fsteps_straight; exact hJ3 (lbW.toNat + lqW.toNat - 1) (pos2, 0#64, ()) m2
              ⟨st2, asWs0, [], hwf2, PoolState.Extends.refl st2, has0L, by simp, by simp,
                rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm2⟩
      · intro J2 hJ2; fsteps_straight; exact hJ2 lqW.toNat (pos1, 0#64, ()) m1
          ⟨st1, qsWs0, [], hwf1, PoolState.Extends.refl st1, hqs0L, by simp, by simp,
            rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm1⟩
  · intro J1 hJ1; fsteps_straight; exact hJ1 lbW.toNat (3#64, 0#64, ()) m
      ⟨st, bsWs0, [], hwf, PoolState.Extends.refl st, hbs0L, by simp, by simp,
        rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hmParts0⟩

/-! ### `flint_ca_cert_exec_wp` -/

theorem flint_ca_cert_exec_wp (Γ : Env)
    (hInit : Γ.Has "bi_pool_init" biPoolInitSpec)
    (hBinet : Γ.Has "ca_cert_binet" caCertBinetSpec)
    (hMPi : Γ.Has "ca_cert_machin_pi" caCertMachinPiSpec)
    (hMLog2 : Γ.Has "ca_cert_machin_log2" caCertMachinLog2Spec)
    (hHilb : Γ.Has "ca_cert_hilbert_ivt" caCertHilbertIvtSpec)
    (hPoly : Γ.Has "ca_cert_poly_div" caCertPolyDivSpec)
    (hBall : Γ.Has "ca_cert_ball_nonzero" caCertBallNonzeroSpec) :
    ∀ xs m Q X, flintCaCertExecSpec xs m Q X →
      Func.wp Γ flint_ca_cert_exec.body xs m Q X := by
  rintro ⟨inPtr, inLen, auxPtr, auxLen, outPtr, outLen, ⟨⟩⟩ m Q X
    ⟨inBs, auxBs, outBs, R, hinL, hauxL, houtL, hinFit, hauxFit, houtFit, hm, hQ⟩
  have hret0 : ∀ outBs' m', outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆ bytes outPtr outBs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun outBs' m' hl hm' =>
      hQ 0#64 outBs' m' hl (Or.inl rfl) (fun h => absurd h (by decide)) hm'
  dsimp only [Func.wp, flint_ca_cert_exec, flint_ca_cert_exec_body]
  fsteps_straight; refine wp_jnz_ne (fun _ => hret0 outBs m rfl hm) fun hAlign => ?_
  have hinA : (inLen &&& 7#64) = 0#64 := by c0_bv_bit_grind
  have houtA : (outLen &&& 7#64) = 0#64 := by c0_bv_bit_grind
  obtain ⟨inWs, hinWsL, hinWsB⟩ := bytesOf_words_of_and7 hinL hinA
  obtain ⟨outWs, houtWsL, houtWsB⟩ := bytesOf_words_of_and7 houtL houtA
  have hinWTo : (inLen >>> (3 : Nat)).toNat = inWs.length := by rw [toNat_shr3_ca, hinL, hinWsL]
  have houtWTo : (outLen >>> (3 : Nat)).toNat = outWs.length := by
    rw [toNat_shr3_ca, houtL, houtWsL]
  fsteps_straight; refine ⟨fun _ => hret0 outBs m rfl hm, fun hinGe2 => ?_⟩
  fsteps_straight; refine ⟨fun _ => hret0 outBs m rfl hm, fun houtGe => ?_⟩
  have h2in : 2 ≤ inWs.length := by
    have h1 := bv64_ult_false_m hinGe2; change 2 ≤ (inLen >>> (3 : Nat)).toNat at h1; omega
  have h534out : 534 ≤ outWs.length := by
    have h1 := bv64_ult_false_m houtGe; change 534 ≤ (outLen >>> (3 : Nat)).toNat at h1; omega
  have hmArr : (array64 inPtr inWs ⋆ array64 outPtr outWs ⋆ bytes auxPtr auxBs ⋆ R) m := by
    rw [array64_bytesOf_eq inPtr inWs (by rw [← bytesOf_i64_length, hinWsB]; omega),
      array64_bytesOf_eq outPtr outWs (by rw [← bytesOf_i64_length, houtWsB]; omega),
      hinWsB, houtWsB]
    fperm hm
  let tblWs := outWs.take 513
  let hdrWs := (outWs.drop 513).take 5
  let dataWs := outWs.drop 518
  let poolPtr := outPtr + 513#64 * 8#64
  let dataPtr := outPtr + 518#64 * 8#64
  have hpoolPtr : poolPtr = outPtr + BitVec.ofNat 64 (8 * 513) := rfl
  have hdataPtr : dataPtr = poolPtr + 40#64 := by
    dsimp only [poolPtr, dataPtr]; rw [BitVec.add_assoc]; congr 1
  have hdataW : dataWs.length = (outLen >>> (3 : Nat) - 518#64).toNat := by
    have hle518 : 518#64 ≤ outLen >>> (3 : Nat) := by
      rw [BitVec.le_def]; change 518 ≤ (outLen >>> (3 : Nat)).toNat; omega
    rw [BitVec.toNat_sub_of_le hle518,
      houtWTo]; simp [dataWs]
  have hscrW : ((outLen >>> (3 : Nat) - 518#64) >>> (2 : Nat)).toNat ≤
      (outLen >>> (3 : Nat) - 518#64).toNat := by
    rw [toNat_shr2_ca]; omega
  obtain ⟨h0, h1, h2, h3, h4, hhdrEq⟩ : ∃ h0 h1 h2 h3 h4, hdrWs = [h0, h1, h2, h3, h4] := by
    have hL : hdrWs.length = 5 := by simp [hdrWs]; omega
    cases eq0 : hdrWs with
    | nil => simp [eq0] at hL
    | cons a0 r0 => cases r0 with
      | nil => simp [eq0] at hL
      | cons a1 r1 => cases r1 with
        | nil => simp [eq0] at hL
        | cons a2 r2 => cases r2 with
          | nil => simp [eq0] at hL
          | cons a3 r3 => cases r3 with
            | nil => simp [eq0] at hL
            | cons a4 r4 => cases r4 with
              | nil => exact ⟨a0, a1, a2, a3, a4, rfl⟩
              | cons _ _ => simp [eq0] at hL
  have hmInitSplit : (cell64 poolPtr h0 ⋆ cell64 (poolPtr + 8#64) h1 ⋆
      cell64 (poolPtr + 16#64) h2 ⋆ cell64 (poolPtr + 24#64) h3 ⋆
      cell64 (poolPtr + 32#64) h4 ⋆ array64 dataPtr dataWs ⋆
      (array64 outPtr tblWs ⋆ array64 inPtr inWs ⋆ bytes auxPtr auxBs ⋆ R)) m := by
    have hs1 := array64_split_ca (p := outPtr) (xs := outWs) (k := 513) (by omega) (by omega)
    have hs2 := array64_split_ca (p := poolPtr) (xs := outWs.drop 513) (k := 5)
      (by simp; omega) (by simp; omega)
    rw [List.drop_drop] at hs2
    have hp40 : poolPtr + BitVec.ofNat 64 (8 * 5) = dataPtr := hdataPtr.symm
    rw [hp40] at hs2
    have hhdrArr : array64 poolPtr hdrWs =
        (cell64 poolPtr h0 ⋆ cell64 (poolPtr + 8#64) h1 ⋆ cell64 (poolPtr + 16#64) h2 ⋆
         cell64 (poolPtr + 24#64) h3 ⋆ cell64 (poolPtr + 32#64) h4) := by
      rw [hhdrEq]; exact array64_len5 poolPtr h0 h1 h2 h3 h4
    rw [← hpoolPtr, hs2, hhdrArr] at hs1
    rw [hs1] at hmArr; fperm hmArr
  fsteps_straight; refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val, lift2]
  refine ⟨h0, h1, h2, h3, h4, dataWs,
    array64 outPtr tblWs ⋆ array64 inPtr inWs ⋆ bytes auxPtr auxBs ⋆ R,
    hdataW, by simp [dataWs]; omega, hmInitSplit,
    fun hgt => absurd hgt (Nat.not_lt.mpr hscrW), fun _ => ?_⟩
  dsimp only
  intro m1 hwf1 hm1
  let limbsCap := (outLen >>> (3 : Nat) - 518#64).toNat -
    ((outLen >>> (3 : Nat) - 518#64) >>> (2 : Nat)).toNat
  let st0 : PoolState :=
    { limbsPtr := dataPtr, len := 0, limbs := dataWs.take limbsCap,
      scratchPtr := dataPtr + BitVec.ofNat 64 (8 * limbsCap), scratch := dataWs.drop limbsCap }
  have hst0Sptr : st0.scratchPtr = st0.limbsPtr + BitVec.ofNat 64 (8 * st0.limbs.length) := by
    have hcapLe : limbsCap ≤ dataWs.length := by rw [hdataW]; omega
    simp only [st0, List.length_take, Nat.min_eq_left hcapLe]
  fguard
  have hLdOp : loadVal m1 i64 (inPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8) =
      some (inWs[0]'(by omega)) := by
    have h0 : inPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8 = inPtr + BitVec.ofNat 64 (8 * 0) :=
      by congr 1
    rw [h0]
    exact loadVal_array64 (a := inPtr) (xs := inWs) (i := 0) (by omega) (fperm% hm1)
  fsteps_straight; refine wp_ld hLdOp ?_; fsteps_straight
  generalize hopWEq : inWs[0]'(by omega) = opW
  let Iok : Tup Val [i64] → Mem 64 → Prop := fun okV mF =>
    ∃ (stF : PoolState) (tblWs' : List (BitVec 64)),
      stF.Wf ∧ st0.Extends stF ∧ tblWs'.length = 513 ∧
      (okV.1 = 0#64 ∨ okV.1 = 1#64) ∧
      (okV.1 = 1#64 → CaCertExecValid inWs) ∧
      (BiPool.At poolPtr stF ⋆ array64 outPtr tblWs' ⋆ array64 inPtr inWs ⋆
        bytes auxPtr auxBs ⋆ R) mF
  refine wp_join_group (ts := [i64]) Iok ?_ ?_
  · rintro _ ⟨ok, ⟨⟩⟩ mF ⟨stF, tblWs', hwfF, hExtF, htblL, hokB, hokVal, hmF⟩
    dsimp only [Blocks.get_here] at hokB hokVal ⊢; fsteps_straight
    have hst := store_array64 (m := mF) (a := outPtr) (xs := tblWs') (i := 0) (v := ok)
      (R := BiPool.At poolPtr stF ⋆ array64 inPtr inWs ⋆ bytes auxPtr auxBs ⋆ R)
      (by omega) (fperm% hmF)
    have hp0 : outPtr + 0#64 * 8 = outPtr + BitVec.ofNat 64 (8 * 0) := by simp
    rw [hp0]
    have hmS : (BiPool.At poolPtr stF ⋆
        (array64 outPtr (tblWs'.set 0 ok) ⋆ array64 inPtr inWs ⋆ bytes auxPtr auxBs ⋆ R))
        (storeMem mF i64 (outPtr + BitVec.ofNat 64 (8 * 0)) ok) := by
      have h := hst.2; fperm h
    obtain ⟨poolWs, hpoolWL, hmPool⟩ := biPool_to_array64
      (hLptr := hExtF.1.trans hdataPtr)
      (hSptr := by rw [hExtF.2.1, hExtF.1, hExtF.2.2.1]; exact hst0Sptr) hmS
    have houtWs'Len : (tblWs'.set 0 ok ++ poolWs).length = outWs.length := by
      simp [htblL, hpoolWL, hExtF.2.2.1, hExtF.2.2.2.1, st0, dataWs]; omega
    have hmOut : (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆
        bytes outPtr (bytesOf (t := i64) (tblWs'.set 0 ok ++ poolWs)) ⋆ R)
        (storeMem mF i64 (outPtr + BitVec.ofNat 64 (8 * 0)) ok) := by
      have ha := array64_append outPtr (tblWs'.set 0 ok) poolWs
      have h513 : (tblWs'.set 0 ok).length = 513 := by simp [htblL]
      rw [h513, ← hpoolPtr] at ha
      have hcomb : ((array64 outPtr (tblWs'.set 0 ok) ⋆ array64 poolPtr poolWs) ⋆
          (array64 inPtr inWs ⋆ bytes auxPtr auxBs ⋆ R))
          (storeMem mF i64 (outPtr + BitVec.ofNat 64 (8 * 0)) ok) := fperm% hmPool
      rw [← ha] at hcomb
      rw [← array64_bytesOf_eq outPtr (tblWs'.set 0 ok ++ poolWs) (by omega),
        ← hinWsB, ← array64_bytesOf_eq inPtr inWs (by omega)]
      fperm hcomb
    fsteps_straight; dsimp only [lift2, Arg.val]; refine wp_st hst.1 ?_; fsteps_straight
    exact hQ ok (bytesOf (t := i64) (tblWs'.set 0 ok ++ poolWs)) _
      (by rw [bytesOf_i64_length, houtWs'Len, ← houtWsB, bytesOf_i64_length]) hokB
      (fun h1 => ⟨inWs, hinWsB.symm, hokVal h1⟩) hmOut
  · intro J0 hJ0; fsteps_straight
    have hopGet : (inWs.getD 0 0#64).toNat = opW.toNat := by
      rw [list_getD_eq_getElem_ca (by omega), hopWEq]
    have htbl0L : tblWs.length = 513 := by simp [tblWs]; omega
    refine wp_jnz_eq (fun hop0 => ?_) fun _ => ?_
    · refine wp_call_spec hBinet ?_; dsimp only [vals, Arg.val]
      refine ⟨st0, inWs, array64 outPtr tblWs ⋆ bytes auxPtr auxBs ⋆ R,
        hwf1, hinWTo, by omega, fperm% hm1, ?_⟩
      dsimp only; intro rc stF mF hrc hwfF hExtF hok hmF; fsteps_straight
      refine hJ0 (rc, ()) mF ⟨stF, tblWs, hwfF, hExtF, htbl0L, hrc, fun h1 => ?_, fperm% hmF⟩
      exact ⟨h2in, Or.inl ⟨by rw [hopGet, hop0]; rfl, hok h1⟩⟩
    · refine wp_join_group Iok (fun _ r mF hr => by fsteps_straight; exact hJ0 r mF hr) ?_
      intro J1 hJ1; fsteps_straight; refine wp_jnz_eq (fun hop1 => ?_) fun _ => ?_
      · refine wp_call_spec hMPi ?_; dsimp only [vals, Arg.val]
        refine ⟨st0, inWs, array64 outPtr tblWs ⋆ bytes auxPtr auxBs ⋆ R,
          hwf1, hinWTo, by omega, fperm% hm1, ?_⟩
        dsimp only; intro rc stF mF hrc hwfF hExtF hok hmF; fsteps_straight
        refine hJ1 (rc, ()) mF ⟨stF, tblWs, hwfF, hExtF, htbl0L, hrc, fun h1 => ?_, fperm% hmF⟩
        exact ⟨h2in, Or.inr (Or.inl ⟨by rw [hopGet, hop1]; rfl, hok h1⟩)⟩
      · refine wp_join_group Iok (fun _ r mF hr => by fsteps_straight; exact hJ1 r mF hr) ?_
        intro J2 hJ2; fsteps_straight; refine wp_jnz_eq (fun hop2 => ?_) fun _ => ?_
        · refine wp_call_spec hMLog2 ?_; dsimp only [vals, Arg.val]
          refine ⟨st0, inWs, array64 outPtr tblWs ⋆ bytes auxPtr auxBs ⋆ R,
            hwf1, hinWTo, by omega, fperm% hm1, ?_⟩
          dsimp only; intro rc stF mF hrc hwfF hExtF hok hmF; fsteps_straight
          refine hJ2 (rc, ()) mF ⟨stF, tblWs, hwfF, hExtF, htbl0L, hrc, fun h1 => ?_, fperm% hmF⟩
          exact ⟨h2in, Or.inr (Or.inr (Or.inl ⟨by rw [hopGet, hop2]; rfl, hok h1⟩))⟩
        · refine wp_join_group Iok (fun _ r mF hr => by fsteps_straight; exact hJ2 r mF hr) ?_
          intro J3 hJ3; fsteps_straight; refine wp_jnz_eq (fun hop3 => ?_) fun _ => ?_
          · refine wp_call_spec hHilb ?_; dsimp only [vals, Arg.val]
            refine ⟨st0, inWs, tblWs, bytes auxPtr auxBs ⋆ R,
              hwf1, hinWTo, by simp [htbl0L], by omega, by simp [htbl0L], fperm% hm1, ?_⟩
            dsimp only; intro rc stF tblWs' mF hrc hwfF hExtF htblL' hok hmF; fsteps_straight
            refine hJ3 (rc, ()) mF ⟨stF, tblWs', hwfF, hExtF, by omega, hrc, fun h1 => ?_,
              fperm% hmF⟩
            exact ⟨h2in, Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hopGet, hop3]; rfl, hok h1⟩)))⟩
          · refine wp_join_group Iok (fun _ r mF hr => by fsteps_straight; exact hJ3 r mF hr) ?_
            intro J4 hJ4; fsteps_straight; refine wp_jnz_eq (fun hop4 => ?_) fun _ => ?_
            · refine wp_call_spec hPoly ?_; dsimp only [vals, Arg.val]
              refine ⟨st0, inWs, tblWs, bytes auxPtr auxBs ⋆ R,
                hwf1, hinWTo, by simp [htbl0L], by omega, by simp [htbl0L], fperm% hm1, ?_⟩
              dsimp only; intro rc stF tblWs' mF hrc hwfF hExtF htblL' hok hmF; fsteps_straight
              refine hJ4 (rc, ()) mF ⟨stF, tblWs', hwfF, hExtF, by omega, hrc, fun h1 => ?_,
                fperm% hmF⟩
              exact ⟨h2in, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨by rw [hopGet, hop4]; rfl, hok h1⟩))))⟩
            · refine wp_join_group Iok (fun _ r mF hr => by fsteps_straight; exact hJ4 r mF hr) ?_
              intro J5 hJ5; fsteps_straight; refine wp_jnz_eq (fun hop5 => ?_) fun _ => ?_
              · refine wp_call_spec hBall ?_; dsimp only [vals, Arg.val]
                refine ⟨st0, inWs, array64 outPtr tblWs ⋆ bytes auxPtr auxBs ⋆ R,
                  hwf1, hinWTo, by omega, fperm% hm1, ?_⟩
                dsimp only; intro rc stF mF hrc hwfF hExtF hok hmF; fsteps_straight
                refine hJ5 (rc, ()) mF ⟨stF, tblWs, hwfF, hExtF, htbl0L, hrc, fun h1 => ?_,
                  fperm% hmF⟩
                exact ⟨h2in, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨by rw [hopGet, hop5]; rfl, hok h1⟩))))⟩
              · exact hJ5 (0#64, ()) m1 ⟨st0, tblWs, hwf1, PoolState.Extends.refl st0, htbl0L,
                  Or.inl rfl, fun h => absurd h (by decide), fperm% hm1⟩

/-! ## 3. Closed `ModuleOk` (`49` Functions, `0` Externs, `0` Exits) & `QbeUnit` -/

private theorem tableImpl_append_ca {Γ : Env} {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry}
    (hlen : fs1.length = ss1.length)
    (h1 : TableImpl Γ fs1 ss1) (h2 : TableImpl Γ fs2 ss2) :
    TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2) := by
  induction fs1 generalizing ss1 with
  | nil => cases ss1 with | nil => exact h2 | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases ss1 with
    | nil => simp at hlen
    | cons s ss => exact ⟨h1.1, ih (by simpa using hlen) h1.2⟩

private theorem allFns_append_ca {P : Fn → Prop} {fs1 fs2 : List Fn}
    (h1 : AllFns P fs1) (h2 : AllFns P fs2) : AllFns P (fs1 ++ fs2) := by
  induction fs1 with
  | nil => exact h2
  | cons _ _ ih => exact ⟨h1.1, ih h1.2⟩

private theorem flintCaCert_local_wf : AllFns Fn.Wf flintCaCert_fns := by
  simp only [flintCaCert_fns, AllFns]
  refine ⟨ca_bi_can_op_wf, ca_bi_from_i64_safe_wf, ca_bi_add_safe_wf, ca_bi_sub_safe_wf,
    ca_bi_mul_safe_wf, ca_bi_neg_safe_wf, ca_cert_read_bi_wf, ca_cert_phi_mul_wf,
    ca_cert_binet_wf, ca_cert_zi_mul_wf, ca_cert_zi_pow_wf, ca_cert_machin_pi_wf,
    ca_cert_bi_pow_wf, ca_cert_machin_log2_wf, ca_cert_eval_zpoly_sgn_wf,
    ca_cert_hilbert_ivt_wf, ca_cert_poly_div_wf, ca_cert_ball_nonzero_wf,
    flint_ca_cert_exec_wf, trivial⟩

private theorem flintCaCert_allFns_wf : AllFns Fn.Wf flintCaCertModule.fns :=
  allFns_append_ca biMod_allFns_wf flintCaCert_local_wf

private theorem flintCaCertModule_checkAcyclic : flintCaCertModule.checkAcyclic = true := by
  decide

private theorem flintCaCertSpecs_sigs :
    flintCaCertSpecs.map (fun e => (e.name, e.as, e.rs)) =
      flintCaCertModule.fns.map (fun f => (f.name, f.as, f.rs)) := by
  rfl

/-- Closed whole-module soundness for all `49` functions (`30` `Std.BigNum` + `19` `Flint.CaCert`,
`<= std3`, `0` externs, `0` exits). -/
theorem flintCaCertModule_ok : ModuleOk flintCaCertEnv flintCaCertModule := by
  refine ModuleOk.ofCanonicalSigs flintCaCertModule_checkAcyclic flintCaCert_allFns_wf
    flintCaCertSpecs_sigs (fun Γ hSat => ?_)
  have hBiSat : Γ.Sat biSpecs := fun e he =>
    hSat e (by simp only [flintCaCertSpecs, List.mem_append]; exact Or.inl he)
  have hBiImpl : TableImpl Γ biMod.fns biSpecs := biSegCert Γ (fun _ h => nomatch h) hBiSat
  have hPoolInit := has_bi_pool_init hBiSat
  have hLimbLen := has_bi_limb_len hBiSat
  have hPack := has_bi_pack_limbs hBiSat
  have hFrom := has_bi_from_i64 hBiSat
  have hCmp := has_bi_cmp hBiSat
  have hNeg := has_bi_neg hBiSat
  have hAdd := has_bi_add hBiSat
  have hSub := has_bi_sub hBiSat
  have hMul := has_bi_mul hBiSat
  have hCan : Γ.Has "ca_bi_can_op" caBiCanOpSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_bi_can_op", [i64, i64, i64], [i64], caBiCanOpSpec, false⟩)
      (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hFromS : Γ.Has "ca_bi_from_i64_safe" caBiFromI64SafeSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_bi_from_i64_safe", [i64, i64], [i64],
      caBiFromI64SafeSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hAddS : Γ.Has "ca_bi_add_safe" caBiAddSafeSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_bi_add_safe", [i64, i64, i64], [i64],
      caBiAddSafeSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hSubS : Γ.Has "ca_bi_sub_safe" caBiSubSafeSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_bi_sub_safe", [i64, i64, i64], [i64],
      caBiSubSafeSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hMulS : Γ.Has "ca_bi_mul_safe" caBiMulSafeSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_bi_mul_safe", [i64, i64, i64], [i64],
      caBiMulSafeSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hNegS : Γ.Has "ca_bi_neg_safe" caBiNegSafeSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_bi_neg_safe", [i64, i64], [i64],
      caBiNegSafeSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hRead : Γ.Has "ca_cert_read_bi" caCertReadBiSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_read_bi", [i64, i64, i64, i64], [i64, i64],
      caCertReadBiSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hPhiMul : Γ.Has "ca_cert_phi_mul" caCertPhiMulSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_phi_mul", [i64, i64, i64, i64, i64], [i64, i64],
      caCertPhiMulSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hBinet : Γ.Has "ca_cert_binet" caCertBinetSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_binet", [i64, i64, i64], [i64],
      caCertBinetSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hZiMul : Γ.Has "ca_cert_zi_mul" caCertZiMulSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_zi_mul", [i64, i64, i64, i64, i64], [i64, i64],
      caCertZiMulSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hZiPow : Γ.Has "ca_cert_zi_pow" caCertZiPowSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_zi_pow", [i64, i64, i64, i64], [i64, i64],
      caCertZiPowSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hMPi : Γ.Has "ca_cert_machin_pi" caCertMachinPiSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_machin_pi", [i64, i64, i64], [i64],
      caCertMachinPiSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hBiPow : Γ.Has "ca_cert_bi_pow" caCertBiPowSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_bi_pow", [i64, i64, i64], [i64],
      caCertBiPowSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hMLog2 : Γ.Has "ca_cert_machin_log2" caCertMachinLog2Spec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_machin_log2", [i64, i64, i64], [i64],
      caCertMachinLog2Spec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hEval : Γ.Has "ca_cert_eval_zpoly_sgn" caCertEvalZPolySgnSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_eval_zpoly_sgn", [i64, i64, i64, i64, i64], [i64],
      caCertEvalZPolySgnSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hHilb : Γ.Has "ca_cert_hilbert_ivt" caCertHilbertIvtSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_hilbert_ivt", [i64, i64, i64, i64, i64], [i64],
      caCertHilbertIvtSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hPoly : Γ.Has "ca_cert_poly_div" caCertPolyDivSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_poly_div", [i64, i64, i64, i64, i64], [i64],
      caCertPolyDivSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hBall : Γ.Has "ca_cert_ball_nonzero" caCertBallNonzeroSpec :=
    hSat.has_of_noExit_false (e := ⟨"ca_cert_ball_nonzero", [i64, i64, i64], [i64],
      caCertBallNonzeroSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  refine tableImpl_append_ca (by decide : biMod.fns.length = biSpecs.length) hBiImpl ?_
  simp only [TableImpl, flintCaCert_fns, flintCaCertLocalSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, ca_bi_can_op_wp Γ hLimbLen⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_from_i64_safe_wp Γ hFrom⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_add_safe_wp Γ hCan hAdd⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_sub_safe_wp Γ hCan hSub⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_mul_safe_wp Γ hCan hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_bi_neg_safe_wp Γ hLimbLen hNeg⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_read_bi_wp Γ hPack⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_phi_mul_wp Γ hMulS hAddS⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_binet_wp Γ hRead hPhiMul hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_zi_mul_wp Γ hMulS hSubS hAddS⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_zi_pow_wp Γ hZiMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_machin_pi_wp Γ hFromS hZiPow hZiMul hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_bi_pow_wp Γ hMulS⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_machin_log2_wp Γ hFromS hAddS hSubS hMulS hBiPow hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_eval_zpoly_sgn_wp Γ hMulS hAddS hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_hilbert_ivt_wp Γ hRead hCmp hMulS hEval⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_poly_div_wp Γ hRead hMulS hAddS hCmp⟩,
    ⟨⟨rfl, rfl, rfl⟩, ca_cert_ball_nonzero_wp Γ hRead hCmp hNegS hMulS⟩,
    ⟨⟨rfl, rfl, rfl⟩, flint_ca_cert_exec_wp Γ hPoolInit hBinet hMPi hMLog2 hHilb hPoly hBall⟩,
    trivial⟩

end

/-! ## 4. `QbeUnit`, `@[interp_realization]`, `NativeProc`, & `FastInterp` (`Verified6`) -/

@[expose] public section

/-- Verified arch-free `QbeUnit` for FLINT / Calcium Certificate Checker (`49` fns). -/
def flintCaCertUnit : QbeUnit := ⟨flintCaCertModule, flintCaCertEnv, flintCaCertModule_ok⟩

/-- Canonical `NativeAbi` for `flint_ca_cert_exec` (`buf2Out scrLen`). -/
def flintCaCertAbi (scrLen : Nat := 131072) : NativeAbi := NativeAbi.buf2Out scrLen scrLen

/-- Length-only arena domain for `flintCaCertProc`. -/
def flintCaCertDom (scrLen : Nat := 131072) : NativeDom :=
  nativeArenaDom (flintCaCertAbi scrLen) maxNativeArenaBytes

/-- End-to-end `NativePost` for `flint_ca_cert_exec`: returns `0` or `1`, and `1` certifies
`CaCertExecValid` on the decoded input certificate stream (which implies exact `CReal`/`CComplex`
theorems via `CaCertMath` and `CaSoundness`). -/
def flintCaCertPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 0 < ins.size) (inWs : List (BitVec 64)),
      ins[0] = bytesOf (t := i64) inWs ∧ CaCertExecValid inWs)

/-- Registered verified interpreter realization for `flintCaCertUnit`. -/
@[interp_realization]
def flintCaCertInterpReal : InterpRealization flintCaCertUnit :=
  InterpRealization.ofUnit flintCaCertUnit rfl

end

public section

theorem flintCaCert_callSpec (scrLen : Nat := 131072) :
    QbeCallSpec flintCaCertUnit "flint_ca_cert_exec" (flintCaCertAbi scrLen)
      (flintCaCertDom scrLen) flintCaCertPost := by
  refine QbeCallSpec.ofBuf2Out (U := flintCaCertUnit) (fn := "flint_ca_cert_exec")
    (scrLen := scrLen) (outLen := scrLen) (Nat.le_refl _)
    (body := flint_ca_cert_exec.body)
    (by
      change flint_ca_cert_exec ∈ flintCaCertModule.fns
      simp [flintCaCertModule, flintCaCertFns, flintCaCert_fns])
    (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hs hm
  have hSat := Env.Sat.ofTable_self (tbl := flintCaCertSpecs) (by decide)
  have hExec : flintCaCertEnv.Has "flint_ca_cert_exec" flintCaCertExecSpec :=
    hSat.has_of_noExit_false (e := ⟨"flint_ca_cert_exec", [i64, i64, i64, i64, i64, i64], [i64],
      flintCaCertExecSpec, false⟩) (by simp [flintCaCertSpecs, flintCaCertLocalSpecs]) rfl
  have hEnvEq : flintCaCertUnit.env = flintCaCertEnv := rfl
  rw [hEnvEq]
  have hmem : flint_ca_cert_exec ∈ flintCaCertModule.fns := by
    simp [flintCaCertModule, flintCaCertFns, flintCaCert_fns]
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hspec := (flintCaCertModule_ok.fnsOk pre flint_ca_cert_exec post hsplit).2.2
  have h0_60 : (ins[0]).length < 2 ^ 60 := Nat.lt_of_le_of_lt h0 (by decide)
  have h1_60 : (ins[1]).length < 2 ^ 60 := Nat.lt_of_le_of_lt h1 (by decide)
  have hs_60 : scrLen < 2 ^ 60 := Nat.lt_of_le_of_lt hs (by decide)
  have hpre : flintCaCertExecSpec
      (p0, BitVec.ofNat 64 (ins[0]).length, p1, BitVec.ofNat 64 (ins[1]).length,
        ps, BitVec.ofNat 64 scrLen, ()) m
      (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
        outBs.length = scrLen ∧ (Eq (outBs.At ps) ⋆ R') m' ∧
          flintCaCertPost ins ⟨vs.1, #[outBs]⟩)
      (fun _ _ _ _ => False) := by
    refine ⟨ins[0], ins[1], List.replicate scrLen 0, R,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      by rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
      h0_60, h1_60, by rw [List.length_replicate]; exact hs_60,
      by simpa [bytes] using hm, ?_⟩
    intro rc outBs' m' houtL' hrc hok hm'
    refine ⟨outBs', bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
      by simpa using houtL', by simpa [bytes] using (fperm% hm' :
        (bytes ps outBs' ⋆ (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R)) m'), hrc, fun hr => ?_⟩
    obtain ⟨inWs, hEq, hv⟩ := hok hr
    exact ⟨Nat.lt_trans (by decide : 0 < 1) hi, inWs, hEq, hv⟩
  exact hspec _ m _ _ (hExec _ m _ _ hpre)

/-- Arch-free verified `NativeProc` for FLINT / Calcium Certificate Checker. -/
@[expose] public def flintCaCertProc (scrLen : Nat := 131072) : NativeProc :=
  ⟨flintCaCertUnit, "flint_ca_cert_exec", flintCaCertAbi scrLen, flintCaCertDom scrLen,
    flintCaCertPost, flintCaCert_callSpec scrLen⟩

/-- Base-0 `FastInterp` `Spec6At` contract derived directly from `flintCaCert_callSpec`. -/
theorem flintCaCert_spec6At (scrLen : Nat) :
    Spec6At flintCaCertEnv flintCaCertModule flint_ca_cert_exec
      (fun bs1 bs2 n =>
        n = scrLen ∧ flintCaCertDom scrLen #[bs1, bs2] = true)
      (fun bs1 bs2 n rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n = some out ∧
          flintCaCertPost #[bs1, bs2] ⟨rc, #[out]⟩) :=
  Spec6At.ofQbeCallSpecAtFn (U := flintCaCertUnit)
    (by simp [flintCaCertUnit, flintCaCertModule, flintCaCertFns, flintCaCert_fns]) rfl
    (flintCaCert_callSpec scrLen)

/-- Fuel-free verified `FastInterp` (`Pack64VM`) bundle for `flintCaCertModule` (`<= std3`). -/
@[expose] public def flintCaCertVerified6 (scrLen : Nat) {P : Prog}
    (hc : FastInterp.compile flintCaCertModule = .ok P) : Verified6 :=
  Verified6.ofSpec flintCaCertModule_ok rfl
    (by simp [flintCaCertModule, flintCaCertFns, flintCaCert_fns])
    (flintCaCert_spec6At scrLen) hc

#assert_std3 flintCaCertModule_ok
#assert_std3 flintCaCert_callSpec
#assert_std3 flintCaCertProc
#assert_std3 flintCaCert_spec6At

end

end LeanQbe.T.Examples.Flint.Proofs
