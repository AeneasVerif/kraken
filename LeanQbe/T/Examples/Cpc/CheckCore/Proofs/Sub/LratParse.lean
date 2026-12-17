/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Native.Std3Guard
/-! # Shared LRAT Parser, LitMap, & Pool-Read WP Proofs (`Cpc.CheckCore.Proofs.Sub.LratParse`)
`<= std3` (`framecalc.check true`) WP proofs for LRAT parser, litmap, scratch-carving & helpers. -/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC
local fc_recipe! lp_gt (e h) := "
  fsteps_straight
  refine wp_jnz_split' (fun $h => ?_) (fun _ => by fsteps_straight; exact $e)"
/-! ## 1. Pure DIMACS Scanner, Clause-Code, & `array` Access Helpers -/
public theorem lrat_wp_load_array_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {a : Arg
    Val i64} {k : Val i64 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i64) base xs
    ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q
    X (.load i64 a k) m := wp_load_array64 hm ha hi hk
public theorem lrat_wp_store_array_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 64)} {R : Mem 64 → Prop} {v : Arg
    Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t :=
    i64) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (8 * i)) (hcont : ∀ m', (array (t :=
    i64) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m :=
  wp_store_array64 hm ha hi hcont
public theorem lrat_wp_load_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {a : Arg
    Val i64} {k : Val i32 → Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t := i32) base xs
    ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hk : wp Γ Q X (k (xs[i]'hi)) m) : wp Γ Q
    X (.load i32 a k) m := wp_load_array32 hm ha hi hk
private theorem bv64_ofNat_u8 (b : UInt8) : (BitVec.ofNat 64 b.toNat).toNat = b.toNat :=
  bv64_ofNat_toNat_of_lt (Nat.lt_trans b.toNat_lt (by decide))
private theorem u8_eq_of_bv64_eq {b c : UInt8}
    (h : BitVec.ofNat 64 b.toNat = BitVec.ofNat 64 c.toNat) : b = c :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
    (by have ht := congrArg BitVec.toNat h; rwa [bv64_ofNat_u8, bv64_ofNat_u8] at ht))
private theorem u8_ne_of_bv64_ne {b c : UInt8}
    (h : BitVec.ofNat 64 b.toNat ≠ BitVec.ofNat 64 c.toNat) : b ≠ c := fun he => h (he ▸ rfl)
private theorem ptr_add1_eq {base : BitVec 64} {k : Nat} : base + BitVec.ofNat 64 k + 1#64 = base +
    BitVec.ofNat 64 (k + 1) := ptr_add_ofNat_assoc base k 1
private theorem ptr_add_toNat {base : BitVec 64} {k len : Nat} (hfit : base.toNat + len < 2 ^ 64)
    (hk : k ≤ len) : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
  have hkLt := Nat.lt_of_le_of_lt (Nat.le_trans hk (Nat.le_add_left _ _)) hfit
  rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt hkLt]
                         exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hfit),
    bv64_ofNat_toNat_of_lt hkLt]
private theorem ptr_meas_lt {base : BitVec 64} {k k' len : Nat} (hfit : base.toNat + len < 2 ^ 64)
    (hkk' : k < k') (hk' : k' ≤ len) : (base + BitVec.ofNat 64 len).toNat -
      (base + BitVec.ofNat 64 k').toNat < (base + BitVec.ofNat 64 len).toNat -
      (base + BitVec.ofNat 64 k).toNat := by
  rw [ptr_add_toNat hfit (Nat.le_refl _), ptr_add_toNat hfit hk',
    ptr_add_toNat hfit (Nat.le_trans (Nat.le_of_lt hkk') hk'),
    Nat.add_sub_add_left, Nat.add_sub_add_left]
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hkk' hk') hkk'
private theorem ptr_lt_of_toNat {base : BitVec 64} {k len : Nat} (hfit : base.toNat + len < 2 ^ 64)
    (hk : k ≤ len) (h : (base + BitVec.ofNat 64 k).toNat < (base + BitVec.ofNat 64 len).toNat) :
    k < len := Nat.lt_of_add_lt_add_left
  (by rwa [ptr_add_toNat hfit hk, ptr_add_toNat hfit (Nat.le_refl _)] at h)
private theorem ptr_eq_of_ge {base : BitVec 64} {k len : Nat} (hfit : base.toNat + len < 2 ^ 64)
    (hk : k ≤ len) (h : (base + BitVec.ofNat 64 len).toNat ≤ (base + BitVec.ofNat 64 k).toNat) :
    k = len := Nat.le_antisymm hk (Nat.le_of_add_le_add_left
  (by rwa [ptr_add_toNat hfit hk, ptr_add_toNat hfit (Nat.le_refl _)] at h))
private theorem sub_lt_of_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by
  rw [Nat.sub_succ']; exact Nat.sub_lt (Nat.sub_pos_of_lt h) Nat.zero_lt_one
private theorem eq_of_lt_succ_not_lt {k n : Nat} (h1 : k < n + 1) (h2 : ¬ k < n) : k = n :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem dim_lt63 {n : Nat} (h : n < dimacsBound) : n < 2 ^ 63 :=
  Nat.lt_trans h (by unfold dimacsBound; decide)
private theorem len_le64 {p n : Nat} (h : p + n < 2 ^ 64) : n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n p) h)
private theorem bv64_mul_const_eq (x : BitVec 64) (c : Nat) (hc : c < 2 ^ 64) :
    x * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * x.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, bv64_ofNat_toNat_of_lt hc, BitVec.toNat_ofNat, Nat.mul_comm])
private theorem drop_eq_getD_cons {bs : List UInt8} {k : Nat} (hk : k < bs.length) :
    bs.drop k = bs.getD k 0 :: bs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
private theorem lm_bnds {auxOff lmOff i nLits auxB clen : Nat} (hi : i < nLits)
    (hlm : lmOff + 8 * nLits ≤ auxB) (ha : auxOff + auxB ≤ clen) :
    auxOff + lmOff + 8 * i + 4 ≤ clen ∧ auxOff + lmOff + (8 * i + 4) + 4 ≤ clen ∧
    lmOff + 8 * i + 4 ≤ auxB ∧ lmOff + 8 * i + 4 + 4 ≤ auxB := by
  have h8 : lmOff + 8 * i + 8 ≤ auxB :=
    (show lmOff + 8 * i + 8 = lmOff + 8 * (i + 1) by rw [Nat.add_assoc, ← Nat.mul_succ]) ▸
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hi)) _) hlm
  have hc8 : auxOff + lmOff + (8 * i + 4) + 4 ≤ clen :=
    (show auxOff + lmOff + (8 * i + 4) + 4 = auxOff + (lmOff + 8 * i + 8) by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc lmOff]) ▸
      Nat.le_trans (Nat.add_le_add_left h8 _) ha
  exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ 4) _) 4) hc8,
    hc8, Nat.le_trans (Nat.add_le_add_left (by decide) _) h8, (Nat.add_assoc _ 4 4).symm ▸ h8⟩
private theorem lm_shl3_props {jBv : BitVec 64} {certPtr : BitVec 64} {cert aux : List UInt8}
    {auxOff lmOff nLits auxB : Nat} (hj : jBv.toNat < nLits) (hlm : lmOff + 8 * nLits ≤ auxB)
    (ha : auxOff + auxB ≤ cert.length) (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxEq : (cert.drop auxOff).take auxB = aux) :
    (jBv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * jBv.toNat ∧
    ((jBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat = 8 * jBv.toNat + 4 ∧
    auxOff + lmOff + 8 * jBv.toNat + 4 ≤ cert.length ∧
    auxOff + lmOff + (8 * jBv.toNat + 4) + 4 ≤ cert.length ∧
    auxRd32 aux (lmOff + 8 * jBv.toNat) = auxRd32 cert (auxOff + lmOff + 8 * jBv.toNat) ∧
    auxRd32 aux (lmOff + 8 * jBv.toNat + 4) =
      auxRd32 cert (auxOff + lmOff + (8 * jBv.toNat + 4)) := by
  rcases lm_bnds hj hlm ha with ⟨hcb4, hcb8, hab4, hab8⟩
  have hjBnd : 8 * jBv.toNat + 8 < 2 ^ 64 := by
    have h1 : 8 * jBv.toNat + 8 ≤ auxOff + lmOff + (8 * jBv.toNat + 4) + 4 := by
      rw [Nat.add_assoc (auxOff + lmOff), Nat.add_assoc (8 * jBv.toNat)]; exact Nat.le_add_left _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 hcb8) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hsh3 : (jBv <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * jBv.toNat :=
    cpc_bv64_shl3_nat_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) hjBnd)
  have hsh3_4 : ((jBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat = 8 * jBv.toNat + 4 := by
    change ((jBv <<< (3 : Nat)) + 4#64).toNat = _
    have h4 : (jBv <<< (3 : Nat)).toNat + (4#64 : BitVec 64).toNat < 2 ^ 64 := by
      rw [hsh3]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hjBnd
    rw [bv64_add_toNat h4, hsh3]; rfl
  exact ⟨hsh3, hsh3_4, hcb4, hcb8,
    by rw [← hauxEq, auxRd32_take hab4, auxRd32_drop, Nat.add_assoc],
    by rw [← hauxEq, auxRd32_take hab8, auxRd32_drop, Nat.add_assoc, Nat.add_assoc]⟩
private theorem wp_call_rd_u8_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) {aPtr aOff : Arg Val i64} {k : Tup Val [i64] → Expr Val
    Cont rs} {base : BitVec 64} {bs : List UInt8} (idx : Nat) {R : Mem 64 → Prop} (hm : (bytes base
    bs ⋆ R) m) (hptr : aPtr.val = base + BitVec.ofNat 64 idx) (hoff : aOff.val = 0#64) (hfit :
    base.toNat + bs.length < 2 ^ 64) (hlt : idx < bs.length) (hk : wp Γ Q X (k (BitVec.ofNat 64
    (bs.getD idx 0).toNat, ())) m) : wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32])
    "cpc_rd_u8" (aPtr, aOff, ()) fun p => Expr.let_ (Op.mk (.zext 32 64) (Arg.var p.fst, ())) k) m
    := by
  apply wp_call_of_spec; dsimp only [vals]
  refine hRdU8 _ m _ X ⟨base, bs, idx, R, hptr, hfit, by rw [hoff]; simpa using hlt, hm, ?_⟩
  dsimp only; fsteps_straight
  have heq : BitVec.setWidth 64 (BitVec.ofNat 32 (bs.getD (idx + aOff.val.toNat) 0).toNat) =
      BitVec.ofNat 64 (bs.getD idx 0).toNat := by
    rw [hoff, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
    exact BitVec.eq_of_toNat_eq (by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans (bs.getD idx 0).toNat_lt (by decide)), bv64_ofNat_u8])
  rwa [heq]
private theorem dimacs_isWs_iff (b : UInt8) : (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) ↔
    isDimacsWs b = true := by
  unfold isDimacsWs; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h => h.imp (fun h32 => UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h32)) id,
    fun h => h.imp (fun h32 => by subst h32; rfl) id⟩
private theorem isWs_ite_iff (b : UInt8) :
    ((if (BitVec.ofNat 64 b.toNat).toNat = 32 ∨ (9 ≤ (BitVec.ofNat 64 b.toNat).toNat ∧
        (BitVec.ofNat 64 b.toNat).toNat ≤ 13) then 1#64 else 0#64) = 1#64) ↔
      isDimacsWs b = true := by
  rw [bv64_ofNat_u8, ← dimacs_isWs_iff]; split
  · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h; exact ⟨fun hc => absurd hc (by decide), fun hc => absurd hc h⟩
private theorem dimacs_isDigit_iff (b : UInt8) : (48 ≤ b.toNat ∧ b.toNat ≤ 57) ↔ isDimacsDigit b =
    true := by unfold isDimacsDigit; simp only [Bool.and_eq_true, decide_eq_true_eq]; rfl
private theorem decodeLratClCode_encode {v : Nat} {isNeg : BitVec 64} (hv : v < 2 ^ 63) (h01 :
    isNeg = 0#64 ∨ isNeg = 1#64) : decodeLratClCode ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| isNeg) =
    (v, isNeg == 0#64) := by
  have hv2 : 2 * v + 1 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _)
    (Nat.mul_succ 2 v ▸ Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hv)) (by decide))
  have hsh : (BitVec.ofNat 64 v <<< (1 : Nat)).toNat = 2 * v := by
    rw [BitVec.toNat_shiftLeft, bv64_ofNat_toNat_of_lt (Nat.lt_trans hv (by decide)),
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) hv2)]
  have hand : (BitVec.ofNat 64 v <<< (1 : Nat)) &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, hsh, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mul_mod_right]; rfl)
  have hfin : ∀ b : BitVec 64, b.toNat < 2 →
      ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| b).toNat = 2 * v + b.toNat →
      decodeLratClCode ((BitVec.ofNat 64 v <<< (1 : Nat)) ||| b) = (v, b == 0#64) :=
    fun b hb ht => by
      unfold decodeLratClCode
      refine Prod.ext (by dsimp only; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht,
        Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt hb, Nat.add_zero]) ?_
      dsimp only; rw [show (((BitVec.ofNat 64 v <<< (1 : Nat)) ||| b) &&& 1#64) = b from
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_and, ht,
          show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hb])]
  rcases h01 with rfl | rfl
  · exact hfin 0#64 (by decide) (by rw [BitVec.or_zero, hsh]; rfl)
  · exact hfin 1#64 (by decide) (by
      rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, bv64_add_toNat (by rw [hsh]; exact hv2), hsh])
private theorem parseNat_cons_digit {b : UInt8} {bs : List UInt8} (hd : isDimacsDigit b = true) :
    parseNat (b :: bs) = parseDigitsAux (b.toNat - 48) bs := by simp [parseNat, hd]
private theorem parseDigitsAux_cons_digit {acc : Nat} {b : UInt8} {bs : List UInt8} (hd :
    isDimacsDigit b = true) (hbnd : acc * 10 + (b.toNat - 48) < dimacsBound) : parseDigitsAux acc
    (b :: bs) = parseDigitsAux (acc * 10 + (b.toNat - 48)) bs := by
  simp [parseDigitsAux, Dimacs.parseDigitsAux, hd, hbnd]
private theorem parseDigitsAux_cons_ws {acc : Nat} {b : UInt8} {bs : List UInt8} (hws : isDimacsWs
    b = true) : parseDigitsAux acc (b :: bs) = some (acc, b :: bs) := by
  have hnd : Dimacs.isDimacsDigit b = false := by
    cases hd : Dimacs.isDimacsDigit b with
    | false => rfl
    | true =>
      have h1 := (dimacs_isDigit_iff b).mpr hd; have h2 := (dimacs_isWs_iff b).mpr hws
      exact h2.elim (fun h32 => absurd (h32 ▸ h1.1) (by decide))
        (fun ⟨_, h13⟩ => absurd (Nat.le_trans h1.1 h13) (by decide))
  unfold parseDigitsAux Dimacs.parseDigitsAux; have hws' : Dimacs.isDimacsWs b = true := hws
  simp [hnd, hws']
private theorem wp_store_out2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {outPtr o0 o1 : BitVec 64} {R : Mem 64 → Prop} {v0 v1 : Arg Val i64}
    (hm : (array (t := i64) outPtr [o0, o1] ⋆ R) m)
    (hk : ∀ m', (array (t := i64) outPtr [v0.val, v1.val] ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X (.store v0 (Arg.var (outPtr + 0#64 * 8, ()).fst)
      (.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 8, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var outPtr, Arg.var p2.fst, ())) fun p3 =>
      .store v1 (Arg.var p3.fst) (.ret (Arg.imm 1, ())))) m := by
  refine wp_store_array64 (i := 0) hm (by simp [Arg.val]) (by simp) fun m1 hm1 => ?_
  fsteps_straight
  refine wp_store_array64 (i := 1) hm1 rfl (by simp) fun m2 hm2 => ?_
  fsteps_straight; exact hk m2 (by simpa using hm2)
/-! ## 2. `cpc_lrat_is_ws_wp` & `cpc_lrat_skip_ws_comments_wp` -/
public theorem cpc_lrat_is_ws_wp (Γ : Env) : ∀ xs m Q X, cpcLratIsWsSpec xs m Q X → Func.wp Γ
    cpc_lrat_is_ws_body xs m Q X := by
  rintro ⟨b, ⟨⟩⟩ m Q X hQ; unfold cpcLratIsWsSpec at hQ; dsimp only [Func.wp, cpc_lrat_is_ws_body]
  fguard => h32 hne32
  · fsteps_straight; simpa [show b.toNat = 32 by rw [h32]; rfl] using hQ
  · have hne : b.toNat ≠ 32 := fun h => hne32 (BitVec.eq_of_toNat_eq h)
    fguard => hge9 hlt9
    · fguard => hle13 hgt13
      · fsteps_straight; simpa [hge9, hle13] using hQ
      · fsteps_straight; have h : ¬ (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) :=
          fun hc => hc.elim hne fun ⟨_, h13⟩ => Nat.not_le.mpr hgt13 h13
        simpa [h] using hQ
    · fsteps_straight; have h : ¬ (b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13)) :=
        fun hc => hc.elim hne fun ⟨h9, _⟩ => Nat.not_le.mpr hlt9 h9
      simpa [h] using hQ
public theorem cpc_lrat_skip_ws_comments_wp (Γ : Env) (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) (hWs
    : Γ.Has "cpc_lrat_is_ws" cpcLratIsWsSpec) : ∀ xs m Q X, cpcLratSkipWsCommentsSpec xs m Q X →
    Func.wp Γ cpc_lrat_skip_ws_comments_body xs m Q X := by
  rintro ⟨ptr0, endPtr, ⟨⟩⟩ m Q X ⟨basePtr, bs, i, R, hfit, hiLe, hptr0, hend, hm, hQ⟩
  subst hptr0; subst hend; dsimp only [Func.wp, cpc_lrat_skip_ws_comments_body]
  refine wp_loop_inv (ts := [i64, i64]) (fun (ptrBv, inCBv, ()) ml => ml = m ∧ ∃ k, i ≤ k ∧ k ≤
    bs.length ∧ ptrBv = basePtr + BitVec.ofNat 64 k ∧ (inCBv = 0#64 ∨ inCBv = 1#64) ∧
    skipWsCommentsAux (inCBv == 1#64) (bs.drop k) = skipWsComments (bs.drop i)) (fun (ptrBv, _, ())
    _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (fun J hJ => by
      fsteps_straight; exact hJ (basePtr + BitVec.ofNat 64 i, 0#64, ()) m
        ⟨rfl, i, Nat.le_refl _, hiLe, rfl, Or.inl rfl, rfl⟩)
    (fun J (ptrBv, inCBv, ()) ml ⟨hml, k, hik, hkLe, hptrEq, h01, hsk⟩ ih => ?_)
  subst ml; subst hptrEq; fsteps_straight; refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hkLt := ptr_lt_of_toNat hfit hkLe (cpc_arg_ult_true hltB)
    have hdrop := drop_eq_getD_cons hkLt
    refine wp_call_rd_u8_0 hRdU8 k hm rfl rfl hfit hkLt ?_
    let b := bs.getD k 0; fsteps_straight
    refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) (fun p m' => m' = m ∧
      p.1 = basePtr + BitVec.ofNat 64 (k + 1) ∧ (p.2 = 0#64 ∨ p.2 = 1#64) ∧ skipWsCommentsAux (p.2
      == 1#64) (bs.drop (k + 1)) = skipWsComments (bs.drop i))
      (fun _ p m' ⟨hm', hpN, hic01, hskN⟩ => by
        subst m'; fsteps_straight; exact ih (p.1, p.2, ()) m
          (by dsimp only; rw [hpN]; exact ptr_meas_lt hfit (Nat.lt_succ_self k) hkLt)
          ⟨rfl, k + 1, Nat.le_succ_of_le hik, hkLt, hpN, hic01, hskN⟩)
      (fun Jstep hJstep => ?_)
    refine wp_jnz_split' (fun hic1B => ?_) (fun hicNe1B => ?_)
    · have hic1 : inCBv = 1#64 := cpc_arg_beq_true hic1B; rw [hic1] at hsk
      have hsk' : skipWsCommentsAux true (b :: bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
        rwa [← hdrop]
      rw [skipWsCommentsAux_true_cons] at hsk'; fsteps_straight
      refine wp_join_state (fun icN : BitVec 64 => (icN, ())) (fun icN m' => m' = m ∧ (icN = 0#64 ∨
          icN = 1#64) ∧ skipWsCommentsAux (icN == 1#64) (bs.drop (k + 1)) =
          skipWsComments (bs.drop i))
        (fun _ icN m' ⟨hm', hic01, hskN⟩ => by
          subst m'; fsteps_straight
          exact hJstep (basePtr + BitVec.ofNat 64 k + 1#64, icN) m ⟨rfl, ptr_add1_eq, hic01, hskN⟩)
        (fun Jic hJic => ?_)
      refine wp_jnz_split' (fun hb10B => ?_) (fun hbNe10B => ?_)
      · fsteps_straight; have hb10 : b = 10 := u8_eq_of_bv64_eq (cpc_arg_beq_true hb10B)
        exact hJic 0#64 m ⟨rfl, Or.inl rfl, by simpa [hb10] using hsk'⟩
      · fsteps_straight; have hbNe10 : b ≠ 10 := u8_ne_of_bv64_ne (cpc_arg_beq_false hbNe10B)
        exact hJic inCBv m ⟨rfl, h01, by rw [hic1]; simpa [hbNe10] using hsk'⟩
    · have hic0 : inCBv = 0#64 := h01.resolve_right (cpc_arg_beq_false hicNe1B); rw [hic0] at hsk
      have hsk' : skipWsCommentsAux false (b :: bs.drop (k + 1)) = skipWsComments (bs.drop i) := by
        rwa [← hdrop]
      rw [skipWsCommentsAux_false_cons] at hsk'
      refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p m' => Jstep (p.1, p.2, ()) m') (fun _ _ _ hJ => by fsteps_straight; exact hJ)
        (fun Jstep2 hJstep2 => ?_)
      fsteps_straight; c0_hcall hWs; unfold cpcLratIsWsSpec; fsteps_straight
      refine wp_jnz_split' (fun hws1B => ?_) (fun hwsNe1B => ?_)
      · fsteps_straight; have hbWs := (isWs_ite_iff b).mp (cpc_arg_beq_true hws1B)
        exact hJstep2 (basePtr + BitVec.ofNat 64 k + 1#64, inCBv) m (hJstep _ m
          ⟨rfl, ptr_add1_eq, h01, by rw [hic0]; simpa [hbWs] using hsk'⟩)
      · have hbNws : isDimacsWs b = false :=
          Bool.eq_false_iff.mpr fun hw => cpc_arg_beq_false hwsNe1B ((isWs_ite_iff b).mpr hw)
        fsteps_straight; refine wp_jnz_split' (fun hb99B => ?_) (fun hbNe99B => ?_)
        · fsteps_straight; have h99B : (b == 99) = true :=
            beq_iff_eq.mpr (u8_eq_of_bv64_eq (cpc_arg_beq_true hb99B))
          exact hJstep2 (basePtr + BitVec.ofNat 64 k + 1#64, 1#64) m (hJstep _ m
            ⟨rfl, ptr_add1_eq, Or.inr rfl, by simpa [hbNws, h99B] using hsk'⟩)
        · fsteps_straight; have hbNe99 : (b == 99) = false :=
            beq_eq_false_iff_ne.mpr (u8_ne_of_bv64_ne (cpc_arg_beq_false hbNe99B))
          simp only [hbNws, hbNe99, Bool.false_eq_true, ↓reduceIte] at hsk'
          exact hQ k hik hkLe (by rw [hdrop, hsk'])
  · fsteps_straight; obtain rfl := ptr_eq_of_ge hfit hkLe (cpc_arg_ult_false hgeB)
    have hdropNil : bs.drop bs.length = [] := List.drop_length; rw [hdropNil] at hsk
    rw [show skipWsCommentsAux (inCBv == 1#64) [] = [] by cases (inCBv == 1#64) <;> rfl] at hsk
    exact hQ bs.length hik (Nat.le_refl _) (by rw [hdropNil, ← hsk])
/-! ## 3. `cpc_lrat_parse_nat_wp` & `cpc_lrat_parse_clause_wp` -/
public theorem cpc_lrat_parse_nat_wp (Γ : Env) (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) (hWs : Γ.Has
    "cpc_lrat_is_ws" cpcLratIsWsSpec) : ∀ xs m Q X, cpcLratParseNatSpec xs m Q X → Func.wp Γ
    cpc_lrat_parse_nat_body xs m Q X := by
  rintro ⟨ptr0, endPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨basePtr, bs, i, o0, o1, R, hfit, hiLe, hptr0, hend, houtFit, hm, hQ⟩
  subst hptr0; subst hend; have hret0 : Q (0#64, ()) m :=
    hQ 0#64 o0 o1 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hbsMem : (bytes basePtr bs ⋆ (array (t := i64) outPtr [o0, o1] ⋆ R)) m := by fperm hm
  have houtMem : (array (t := i64) outPtr [o0, o1] ⋆ (bytes basePtr bs ⋆ R)) m := by fperm hm
  dsimp only [Func.wp, cpc_lrat_parse_nat_body]; fguard_ok hret0 => hlt0B
  have hiLt := ptr_lt_of_toNat hfit hiLe hlt0B
  refine wp_call_rd_u8_0 hRdU8 i hbsMem rfl rfl hfit hiLt ?_
  let b0 := bs.getD i 0; fguard_ok hret0 => hge48B; fguard_ok hret0 => hle57B
  have hge48 : 48 ≤ b0.toNat := by rwa [bv64_ofNat_u8] at hge48B
  have hle57 : b0.toNat ≤ 57 := by rwa [bv64_ofNat_u8] at hle57B
  let acc0Bv : BitVec 64 := BitVec.ofNat 64 b0.toNat - 48#64
  have hacc0 : acc0Bv.toNat = b0.toNat - 48 := by
    rw [bv64_sub_toNat (by rw [bv64_ofNat_u8]; exact hge48), bv64_ofNat_u8]; rfl
  have hparse0 : parseNat (bs.drop i) = parseDigitsAux acc0Bv.toNat (bs.drop (i + 1)) := by
    rw [drop_eq_getD_cons hiLt, parseNat_cons_digit ((dimacs_isDigit_iff b0).mp ⟨hge48, hle57⟩),
      hacc0]
  fsteps_straight; refine wp_loop_inv (ts := [i64, i64, i64])
    (fun (ptrBv, _bPrev, accBv, ()) ml => ml = m ∧ ∃ k, i < k ∧ k ≤ bs.length ∧
      ptrBv = basePtr + BitVec.ofNat 64 k ∧ accBv.toNat < dimacsBound ∧
      parseNat (bs.drop i) = parseDigitsAux accBv.toNat (bs.drop k))
    (fun (ptrBv, _, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ (basePtr + BitVec.ofNat 64 i + 1#64, BitVec.ofNat 64 b0.toNat, acc0Bv, ()) m
        ⟨rfl, i + 1, Nat.lt_succ_self i, hiLt, ptr_add1_eq,
          Nat.lt_of_le_of_lt (hacc0 ▸ Nat.sub_le _ _)
            (Nat.lt_trans b0.toNat_lt (by unfold dimacsBound; decide)), hparse0⟩)
    (fun J (ptrBv, _bPrev, accBv, ()) ml ⟨hml, k, hik, hkLe, hptrEq, haccB, hpEq⟩ ih => ?_)
  subst ml; subst hptrEq; fsteps_straight; refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hkLt := ptr_lt_of_toNat hfit hkLe (cpc_arg_ult_true hltB)
    have hdropK := drop_eq_getD_cons hkLt
    refine wp_call_rd_u8_0 hRdU8 k hbsMem rfl rfl hfit hkLt ?_
    let b := bs.getD k 0; have hbNat := bv64_ofNat_u8 b; fsteps_straight
    refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ ¬ (48 ≤ b.toNat ∧ b.toNat ≤ 57))
      (fun _ _ m' ⟨hm', _⟩ => by
        subst m'; fsteps_straight; c0_hcall hWs; unfold cpcLratIsWsSpec; frecipe lp_gt hret0 hws1B
        have hbWs := (isWs_ite_iff b).mp (cpc_arg_beq_true hws1B); fsteps_straight
        refine wp_store_out2 houtMem fun m2 hm2 => ?_
        exact hQ 1#64 accBv (basePtr + BitVec.ofNat 64 k) m2 (Or.inr rfl) (by fperm hm2) fun _ =>
          ⟨accBv.toNat, k, hik, hkLe, haccB, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl,
            by rw [hpEq, hdropK, parseDigitsAux_cons_ws hbWs, ← hdropK]⟩)
      (fun Jnd hJnd => ?_)
    fguard => hge48B hlt48B
    · fguard => hle57B hgt57B
      · have hge48' : 48 ≤ b.toNat := by rwa [hbNat] at hge48B
        have hle57' : b.toNat ≤ 57 := by rwa [hbNat] at hle57B
        let accN : BitVec 64 := accBv * 10#64 + (BitVec.ofNat 64 b.toNat - 48#64)
        have haccNEq : accN.toNat = accBv.toNat * 10 + (b.toNat - 48) := by
          have hm10 : (accBv * 10#64).toNat = accBv.toNat * 10 := by
            rw [BitVec.toNat_mul, show (10#64 : BitVec 64).toNat = 10 from rfl, Nat.mod_eq_of_lt
              (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right haccB (by decide))
                (by unfold dimacsBound; decide))]
          have hsub : (BitVec.ofNat 64 b.toNat - 48#64).toNat = b.toNat - 48 := by
            rw [bv64_sub_toNat (by rw [hbNat]; exact hge48'), hbNat]; rfl
          dsimp only [accN]
          rw [bv64_add_toNat (by
            rw [hm10, hsub]
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.mul_lt_mul_of_pos_right haccB (by decide))
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.toNat_lt)) (by unfold dimacsBound; decide)),
            hm10, hsub]
        fguard_ok hret0 => haccLtB; fsteps_straight
        exact ih (basePtr + BitVec.ofNat 64 k + 1#64, BitVec.ofNat 64 b.toNat, accN, ()) m
          (by dsimp only; rw [ptr_add1_eq]; exact ptr_meas_lt hfit (Nat.lt_succ_self k) hkLt)
          ⟨rfl, k + 1, Nat.lt_succ_of_lt hik, hkLt, ptr_add1_eq, haccLtB, by
            rw [hpEq, hdropK, parseDigitsAux_cons_digit ((dimacs_isDigit_iff b).mp ⟨hge48', hle57'⟩)
              (haccNEq ▸ haccLtB), ← haccNEq]⟩
      · fsteps_straight; rw [hbNat] at hgt57B
        exact hJnd () m ⟨rfl, fun ⟨_, h⟩ => Nat.not_le.mpr hgt57B h⟩
    · fsteps_straight; rw [hbNat] at hlt48B
      exact hJnd () m ⟨rfl, fun ⟨h, _⟩ => Nat.not_le.mpr hlt48B h⟩
  · obtain rfl := ptr_eq_of_ge hfit hkLe (cpc_arg_ult_false hgeB); fsteps_straight
    refine wp_store_out2 houtMem fun m2 hm2 => ?_
    exact hQ 1#64 accBv (basePtr + BitVec.ofNat 64 bs.length) m2 (Or.inr rfl) (by fperm hm2)
      fun _ => ⟨accBv.toNat, bs.length, hik, Nat.le_refl _, haccB,
        by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], rfl, by rw [hpEq, List.drop_length]; rfl⟩
public theorem cpc_lrat_parse_clause_wp (Γ : Env) (hRdU8 : Γ.Has "cpc_rd_u8" cpcRdU8Spec) (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hNat : Γ.Has "cpc_lrat_parse_nat"
    cpcLratParseNatSpec) : ∀ xs m Q X, cpcLratParseClauseSpec xs m Q X → Func.wp Γ
    cpc_lrat_parse_clause_body xs m Q X := by
  rintro ⟨ptr0, endPtr, mvBv, clBuf, clCapBv, outPtr, ⟨⟩⟩ m Q X ⟨basePtr, bs, i, clWs0, o0_0, o1_0,
    R, hfit, hiLe, hptr0, hend, hcap, hclFit, houtFit, hmv, hm, hQ⟩
  subst hptr0; subst hend
  have hret0 : ∀ o0c o1c clWsC m', clWsC.length = clWs0.length → (bytes basePtr bs ⋆ array (t :=
    i64) clBuf clWsC ⋆ array (t := i64) outPtr [o0c, o1c] ⋆ R) m' → Q (0#64, ()) m' := fun o0c o1c
    clWsC m' hL hm' => hQ 0#64 o0c o1c clWsC m' (Or.inl rfl) hL hm' (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_lrat_parse_clause_body]
  refine wp_loop_inv (ts := [i64, i64]) (fun (ptrBv, nBv, ()) ml => ∃ (k : Nat) (clWsC : List
    (BitVec 64)) (o0c o1c : BitVec 64), i ≤ k ∧ k ≤ bs.length ∧ ptrBv = basePtr + BitVec.ofNat 64 k
    ∧ nBv.toNat ≤ clWs0.length ∧ clWsC.length = clWs0.length ∧ (bytes basePtr bs ⋆ array (t := i64)
    clBuf clWsC ⋆ array (t := i64) outPtr [o0c, o1c] ⋆ R) ml ∧ (∀ res, parseClauseAux (bs.length - k
    + 1) mvBv.toNat ((clWsC.take nBv.toNat).map decodeLratClCode).reverse (bs.drop k) = some res →
    parseClause mvBv.toNat (bs.drop i) = some res))
    (fun (ptrBv, _, ()) _ => (basePtr + BitVec.ofNat 64 bs.length).toNat - ptrBv.toNat)
    (fun J hJ => by
      fsteps_straight; refine hJ (basePtr + BitVec.ofNat 64 i, 0#64, ()) m
        ⟨i, clWs0, o0_0, o1_0, Nat.le_refl _, hiLe, rfl, Nat.zero_le _, rfl, hm, fun res h => ?_⟩
      unfold parseClause; rw [List.length_drop]; exact h)
    (fun J (ptrBv, nBv, ()) ml ⟨k, clWsC, o0c, o1c, hik, hkLe, hptrEq, hnLe, hclL, hmL, hinv⟩ ih =>
      ?_)
  subst hptrEq; have hret0L : Q (0#64, ()) ml := hret0 o0c o1c clWsC ml hclL hmL; fsteps_straight
  refine wp_jnz_split' (fun _ => ?_) (fun _ => by fsteps_straight; exact hret0L)
  have hbsL : (bytes basePtr bs ⋆ (array (t := i64) clBuf clWsC ⋆
      array (t := i64) outPtr [o0c, o1c] ⋆ R)) ml := by fperm hmL
  fsteps_straight; c0_hcall hSkip
  refine ⟨basePtr, bs, k, _, hfit, hkLe, rfl, rfl, hbsL, fun k1 hk1Ge hk1Le hskip1 => ?_⟩
  fguard_ok hret0L => hlt1B; have hk1Lt := ptr_lt_of_toNat hfit hk1Le hlt1B
  have hdrop1 := drop_eq_getD_cons hk1Lt
  refine wp_call_rd_u8_0 hRdU8 k1 hbsL rfl rfl hfit hk1Lt ?_
  let b := bs.getD k1 0; fsteps_straight
  refine wp_join_state (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ())) (fun p m' => m' = ml ∧
    ((p.2 = 0#64 ∧ p.1 = basePtr + BitVec.ofNat 64 k1 ∧ b ≠ 45) ∨ (p.2 = 1#64 ∧ p.1 = basePtr +
    BitVec.ofNat 64 (k1 + 1) ∧ b = 45)))
    (fun _ (ptr2, isNeg) m' ⟨hm', hcase⟩ => by
      subst m'; let k2 := if isNeg = 0#64 then k1 else k1 + 1
      have hptr2 : ptr2 = basePtr + BitVec.ofNat 64 k2 := by
        rcases hcase with ⟨rfl, hp, _⟩ | ⟨rfl, hp, _⟩
        · simpa [k2] using hp
        · simpa [k2, show (1#64 = 0#64) ↔ False by decide] using hp
      have hk2Le : k2 ≤ bs.length := by
        rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
        · exact Nat.le_of_lt hk1Lt
        · simpa [k2, show (1#64 = 0#64) ↔ False by decide] using Nat.succ_le_of_lt hk1Lt
      have hmNat : (bytes basePtr bs ⋆ array (t := i64) outPtr [o0c, o1c] ⋆
          (array (t := i64) clBuf clWsC ⋆ R)) ml := by fperm hmL
      fsteps_straight; c0_hcall hNat
      refine ⟨basePtr, bs, k2, o0c, o1c, _, hfit, hk2Le, hptr2, rfl, houtFit, hmNat,
        fun rcN o0n o1n m1 h01N hm1 hnatOk => ?_⟩
      have hm1' : (bytes basePtr bs ⋆ array (t := i64) clBuf clWsC ⋆
          array (t := i64) outPtr [o0n, o1n] ⋆ R) m1 := by fperm hm1
      fguard_ok (hret0 o0n o1n clWsC m1 hclL hm1') => hrcNNe
      obtain ⟨vNat, k3, hk3Gt, hk3Le, hvB, ho0n, ho1n, hparseN⟩ := hnatOk (h01N.resolve_left hrcNNe)
      have hout1 : (array (t := i64) outPtr [o0n, o1n] ⋆ (bytes basePtr bs ⋆ array (t := i64) clBuf
        clWsC ⋆ R)) m1 := by fperm hm1'
      fsteps_straight
      refine lrat_wp_load_array_u64 outPtr 0 (by simp) hout1 (by dsimp [Arg.val]) ?_
      fsteps_straight
      refine lrat_wp_load_array_u64 outPtr 1 (by simp) hout1 (by dsimp [Arg.val]) ?_
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have hvToNat : o0n.toNat = vNat := by
        rw [ho0n, bv64_ofNat_toNat_of_lt (Nat.lt_trans (dim_lt63 hvB) (by decide))]
      fsteps_straight; refine wp_join_state (fun _ : Unit => ())
        (fun _ m2 => m2 = m1 ∧ ¬ (isNeg = 0#64 ∧ vNat = 0))
        (fun _ _ m2 ⟨hm2, _⟩ => by
          subst m2; have hret0_1 := hret0 o0n o1n clWsC m1 hclL hm1'
          fguard_ok hret0_1 => hvGe1B; fguard_ok hret0_1 => hvLeMvB; fguard_ok hret0_1 => hnLtCapB
          have hvGe1 : 1 ≤ vNat := by rwa [hvToNat] at hvGe1B
          have hvLeMv : vNat ≤ mvBv.toNat := by rwa [hvToNat] at hvLeMvB
          have hnLtCl : nBv.toNat < clWsC.length := by rwa [hclL, ← hcap]
          have hclM1 : (array (t := i64) clBuf clWsC ⋆ (bytes basePtr bs ⋆ array (t := i64) outPtr
            [o0n, o1n] ⋆ R)) m1 := by fperm hm1'
          fsteps_straight
          refine lrat_wp_store_array_u64 clBuf nBv.toNat hnLtCl hclM1
            (by dsimp [Arg.val]; rw [bv64_mul_const_eq nBv 8 (by decide)]) fun m2 hm2 => ?_
          fsteps_straight; let code : BitVec 64 := isNeg ||| (o0n <<< (OfNat.ofNat 1 : Nat))
          let clWsN := clWsC.set nBv.toNat code
          have hn1 := cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hnLtCapB clCapBv.isLt)
          have hk3GtK : k < k3 := by
            rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
            · exact Nat.lt_of_le_of_lt hk1Ge hk3Gt
            · simp only [k2, show (1#64 = 0#64) ↔ False by decide, ↓reduceIte] at hk3Gt
              exact Nat.lt_of_le_of_lt hk1Ge (Nat.lt_trans (Nat.lt_succ_self _) hk3Gt)
          refine ih (o1n, nBv + 1#64, ()) m2
            (by dsimp only; rw [ho1n]; exact ptr_meas_lt hfit hk3GtK hk3Le)
            ⟨k3, clWsN, o0n, o1n, Nat.le_trans hik (Nat.le_of_lt hk3GtK), hk3Le, ho1n,
              hn1 ▸ (hclL ▸ hnLtCl), by simp [clWsN, hclL],
              (by dsimp only [Arg.val, clWsN, code] at hm2 ⊢
                  rw [BitVec.or_comm] at hm2; fperm hm2), fun res hres => ?_⟩
          have hdec : decodeLratClCode code = (vNat, isNeg == 0#64) := by
            rw [show code = (BitVec.ofNat 64 vNat <<< (1 : Nat)) ||| isNeg by
              dsimp only [code]; rw [ho0n, BitVec.or_comm]]
            exact decodeLratClCode_encode (dim_lt63 hvB)
              (hcase.imp (fun h => h.1) (fun h => h.1))
          rw [show ((clWsN.take (nBv + 1#64).toNat).map decodeLratClCode).reverse = (vNat,
              isNeg == 0#64) :: ((clWsC.take nBv.toNat).map decodeLratClCode).reverse by
            rw [hn1, cpc_list_take_set_self clWsC code hnLtCl, List.map_append, List.map_singleton,
              hdec, List.reverse_append, List.reverse_singleton, List.singleton_append]] at hres
          have hres' : parseClauseAux (bs.length - k) mvBv.toNat ((vNat, isNeg == 0#64) ::
              ((clWsC.take nBv.toNat).map decodeLratClCode).reverse) (bs.drop k3) = some res := by
            have hf1 : (bs.drop k3).length < bs.length - k := by
              rw [List.length_drop]
              exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hk3GtK hk3Le) hk3GtK
            rwa [parseClauseAux_fuel_irrel (f1 := bs.length - k) (f2 := bs.length - k3 + 1) hf1
              (by rw [List.length_drop]; exact Nat.lt_succ_self _)]
          refine hinv res ?_; rcases hcase with ⟨rfl, _, hbNe45⟩ | ⟨rfl, _, hbEq45⟩
          · rw [parseClauseAux_succ_pos (hskip1.symm.trans hdrop1) hbNe45]
            rw [show parseNat (b :: bs.drop (k1 + 1)) = some (vNat, bs.drop k3) by
              rw [← hdrop1]; simpa [k2] using hparseN]
            cases vNat with
            | zero => exact absurd hvGe1 (by decide)
            | succ v' => simpa [Nat.succ_le_succ (Nat.zero_le _), hvLeMv] using hres'
          · rw [parseClauseAux_succ_45 (show skipWsComments (bs.drop k) = 45 :: bs.drop (k1 + 1) by
              rw [← hskip1, hdrop1]; change b :: _ = _; rw [hbEq45]),
              show parseNat (bs.drop (k1 + 1)) = some (vNat, bs.drop k3) by
                simpa [k2, show (1#64 = 0#64) ↔ False by decide] using hparseN]
            simpa [hvGe1, hvLeMv] using hres')
        (fun Jnz hJnz => ?_)
      refine wp_jnz_split' (fun his0B => ?_) (fun hisNe0B => by
        fsteps_straight; exact hJnz () m1 ⟨rfl, fun ⟨h, _⟩ => cpc_arg_beq_false hisNe0B h⟩)
      fsteps_straight
      refine wp_jnz_split' (fun hv0B => ?_) (fun hvNe0B => by
        fsteps_straight
        exact hJnz () m1 ⟨rfl, fun ⟨_, h⟩ => cpc_arg_beq_false hvNe0B (by rw [ho0n, h]; rfl)⟩)
      have his0 : isNeg = 0#64 := cpc_arg_beq_true his0B
      have hvNat0 : vNat = 0 := by rw [← hvToNat, cpc_arg_beq_true hv0B]; rfl
      fsteps_straight; refine wp_store_out2 hout1 fun m3 hm3 => ?_
      refine hQ 1#64 nBv o1n clWsC m3 (Or.inr rfl) hclL (by fperm hm3) fun _ => ?_
      rcases hcase with ⟨_, _, hbNe45⟩ | ⟨h1, _, _⟩
      · simp only [k2, his0, ↓reduceIte] at hk3Gt hparseN
        have hstep : parseClauseAux (bs.length - k + 1) mvBv.toNat ((clWsC.take nBv.toNat).map
            decodeLratClCode).reverse (bs.drop k) = some (CNF.Clause.ofLiterals ((clWsC.take
            nBv.toNat).map decodeLratClCode), bs.drop k3) := by
          rw [parseClauseAux_succ_pos (hskip1.symm.trans hdrop1) hbNe45,
            show parseNat (b :: bs.drop (k1 + 1)) = some (0, bs.drop k3) by
              rwa [hdrop1, hvNat0] at hparseN, List.reverse_reverse]; rfl
        exact ⟨nBv.toNat, k3, CNF.Clause.ofLiterals ((clWsC.take nBv.toNat).map decodeLratClCode),
          Nat.lt_of_le_of_lt (Nat.le_trans hik hk1Ge) hk3Gt, hk3Le, hclL.symm ▸ hnLe,
          by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq], ho1n, hinv _ hstep, by simp⟩
      · rw [his0] at h1; cases h1)
    (fun J2 hJ2 => ?_)
  refine wp_jnz_split' (fun hb45B => ?_) (fun hbNe45B => ?_)
  · fsteps_straight; exact hJ2 (basePtr + BitVec.ofNat 64 k1 + 1#64, 1#64) ml
      ⟨rfl, Or.inr ⟨rfl, ptr_add1_eq, u8_eq_of_bv64_eq (cpc_arg_beq_true hb45B)⟩⟩
  · fsteps_straight; exact hJ2 (basePtr + BitVec.ofNat 64 k1, 0#64) ml
      ⟨rfl, Or.inl ⟨rfl, rfl, u8_ne_of_bv64_ne (cpc_arg_beq_false hbNe45B)⟩⟩
/-! ## 4. `LitMap` Decoding, Pooled-Child Read, & `cpc_lrat_lit_in_clause_wp` -/
private theorem litMapEntry_ofBytesLE?_drop {bs : List UInt8} {off : Nat} (hbnd : off + 8 ≤
    bs.length) : LitMapEntry.ofBytesLE? ((bs.drop off).take 8) = some ⟨UInt32.ofNat (auxRd32 bs
    off).toNat, UInt32.ofNat (auxRd32 bs (off + 4)).toNat⟩ := by
  have hu0 := u32OfBytesLE?_drop_word (bs := bs.drop off) (w := 0) (by
    rw [List.length_drop, Nat.mul_zero, Nat.zero_add]
    exact Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_left (by decide) off) hbnd))
  have hu1 := u32OfBytesLE?_drop_word (bs := bs.drop (off + 4)) (w := 0) (by
    rw [List.length_drop, Nat.mul_zero, Nat.zero_add]
    exact Nat.le_sub_of_add_le' (Nat.add_assoc off 4 4 ▸ hbnd))
  simp only [Nat.mul_zero, List.drop_zero] at hu0 hu1
  rw [← auxRd32_eq_u32AtBytes (bs.drop off) 0, auxRd32_drop, Nat.add_zero] at hu0
  rw [← auxRd32_eq_u32AtBytes (bs.drop (off + 4)) 0, auxRd32_drop, Nat.add_zero] at hu1
  have hlen8 : ((bs.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbnd)
  rcases h8 : (bs.drop off).take 8 with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (rw [h8] at hlen8; simp at hlen8)
  have ht0 : (bs.drop off).take 4 = [b0, b1, b2, b3] := by
    have h := congrArg (List.take 4) h8; rwa [List.take_take, show min 4 8 = 4 from rfl] at h
  have ht1 : (bs.drop (off + 4)).take 4 = [b4, b5, b6, b7] := by
    have h := congrArg (List.drop 4) h8
    rwa [List.drop_take, List.drop_drop] at h
  rw [ht0] at hu0; rw [ht1] at hu1; unfold LitMapEntry.ofBytesLE?; simp [hu0, hu1]
private theorem decodeLitMapAux_of_len : ∀ (k : Nat) (bs : List UInt8) (acc : List LitMapEntry),
    bs.length = 8 * k → decodeLitMapAux k bs acc = some (acc.reverse ++ (List.range k).map fun j =>
      ⟨UInt32.ofNat (auxRd32 bs (8 * j)).toNat, UInt32.ofNat (auxRd32 bs (8 * j + 4)).toNat⟩)
  | 0, bs, acc, hlen => by obtain rfl := List.eq_nil_of_length_eq_zero hlen; simp [decodeLitMapAux]
  | k + 1, bs, acc, hlen => by
    have hge8 : 8 ≤ bs.length := by rw [hlen, Nat.mul_succ]; exact Nat.le_add_left _ _
    have he := litMapEntry_ofBytesLE?_drop (bs := bs) (off := 0) (Nat.zero_add 8 ▸ hge8)
    simp only [List.drop_zero, Nat.zero_add] at he
    have hdLen : (bs.drop litMapEntryBytes).length = 8 * k := by
      rw [List.length_drop, hlen]; unfold litMapEntryBytes; rw [Nat.mul_succ, Nat.add_sub_cancel]
    have ih := decodeLitMapAux_of_len k (bs.drop litMapEntryBytes)
      (⟨UInt32.ofNat (auxRd32 bs 0).toNat, UInt32.ofNat (auxRd32 bs 4).toNat⟩ :: acc) hdLen
    unfold decodeLitMapAux; simp only [litMapEntryBytes, Nat.not_lt.mpr hge8, ↓reduceIte]
    change (match LitMapEntry.ofBytesLE? (bs.take 8) with
      | some e => decodeLitMapAux k (bs.drop litMapEntryBytes) (e :: acc) | none => none) = _
    rw [he]; dsimp only; rw [ih]; congr 1
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]; congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1; apply List.map_congr_left
    intro j _; dsimp only [Function.comp, litMapEntryBytes]
    rw [auxRd32_drop, auxRd32_drop, show 8 + 8 * j = 8 * (j + 1) by rw [Nat.mul_succ, Nat.add_comm],
      show 8 + (8 * j + 4) = 8 * (j + 1) + 4 by
        rw [← Nat.add_assoc, Nat.add_comm 8 (8 * j), ← Nat.mul_succ]]
public theorem lrat_decodeLitMap?_of_bound {aux : List UInt8} {off n : Nat} (hbnd : off + 8 * n ≤
    aux.length) : ∃ litMap : Array LitMapEntry, decodeLitMap? aux off n = some litMap ∧ litMap.size
    = n ∧ ∀ j (_hj : j < n), litMap[j]? = some ⟨UInt32.ofNat (auxRd32 aux (off + 8 * j)).toNat,
    UInt32.ofNat (auxRd32 aux (off + 8 * j + 4)).toNat⟩ := by
  have hbnd' : off + litMapEntryBytes * n ≤ aux.length := by simpa [litMapEntryBytes] using hbnd
  let sl := sliceBytes aux off (litMapEntryBytes * n)
  have haux := decodeLitMapAux_of_len n sl [] (List.length_take_of_le (by
    rw [List.length_drop]; exact Nat.le_sub_of_add_le' hbnd))
  let entries : List LitMapEntry := (List.range n).map fun j => ⟨UInt32.ofNat (auxRd32 aux (off + 8
      * j)).toNat, UInt32.ofNat (auxRd32 aux (off + 8 * j + 4)).toNat⟩
  have hEq : ((List.range n).map fun j => (⟨UInt32.ofNat (auxRd32 sl (8 * j)).toNat, UInt32.ofNat
      (auxRd32 sl (8 * j + 4)).toNat⟩ : LitMapEntry)) = entries := by
    apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    dsimp only [sl, sliceBytes, litMapEntryBytes]
    have hj8 := Nat.mul_succ 8 j ▸ Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hj)
    rw [auxRd32_take (Nat.le_trans (Nat.add_le_add_left (by decide) _) hj8),
      auxRd32_take ((Nat.add_assoc _ 4 4).symm ▸ hj8), auxRd32_drop, auxRd32_drop, Nat.add_assoc]
  refine ⟨entries.toArray, ?_, by simp [entries], fun j hj => by
    rw [Array.getElem?_eq_getElem (by simp [entries]; exact hj)]; simp [entries]⟩
  unfold decodeLitMap?; simp only [hbnd', ↓reduceIte]
  change (decodeLitMapAux n sl []).map List.toArray = some entries.toArray
  rw [haux, List.reverse_nil, List.nil_append, hEq]; rfl
private theorem decodeLitMap?_inv {aux : List UInt8} {off n : Nat} {litMap : Array LitMapEntry}
    (hdec : decodeLitMap? aux off n = some litMap) : off + 8 * n ≤ aux.length ∧ litMap.size = n ∧ ∀
    j (_hj : j < n), litMap[j]? = some ⟨UInt32.ofNat (auxRd32 aux (off + 8 * j)).toNat,
    UInt32.ofNat (auxRd32 aux (off + 8 * j + 4)).toNat⟩ := by
  have hbnd : off + 8 * n ≤ aux.length := by
    unfold decodeLitMap? at hdec; split at hdec
    · simpa [litMapEntryBytes] using ‹_›
    · cases hdec
  obtain ⟨lm', hdec', hsz, hget⟩ := lrat_decodeLitMap?_of_bound hbnd
  obtain rfl := Option.some.inj (hdec.symm.trans hdec'); exact ⟨hbnd, hsz, hget⟩
public theorem lrat_nodeRec?_some_of_lt {p : Prob} {c : Cert} {nid : Nat} (hnid : nid < (⟨p, c⟩ :
    DagView).nNodes) : ∃ nr : NodeRec, (⟨p, c⟩ : DagView).nodeRec? nid = some nr :=
  dagView_nodeRec?_of_lt hnid
public theorem lrat_wp_call_pool_elem {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) {wfMode : WfMode} {in0Ptr certPtr :
    BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array
    SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} (hctx :
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) {nid idx : Nat}
    (_hnid : nid < (⟨p, c⟩ : DagView).nNodes) (hidx : idx < ((⟨p, c⟩ : DagView).poolForNode
    nid).size) {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs} {R : Mem 64 →
    Prop} (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (hbase : aBase.val =
    rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid)) in0Ptr certPtr in0 cert)
    (haIdx : aIdx.val.toNat = idx) (hk :
    wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[idx]'hidx).toBitVec, ())) m) : wp Γ Q X
    (Expr.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aIdx, ()) k) m :=
  wp_call_rd_pool_at hRd32 hctx hm hbase haIdx hidx hk
public theorem cpc_lrat_lit_in_clause_wp (Γ : Env) (hUnwrap : Γ.Has "cpc_unwrap_not"
    cpcUnwrapNotSpec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) : ∀ xs m Q X,
    cpcLratLitInClauseSpec xs m Q X → Func.wp Γ cpc_lrat_lit_in_clause_body xs m Q X := by
  rintro ⟨workPtr, lmPtr, nLits, clInfo, tidBv, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c, allSorts, allSyms,
     allNodes, st, lmOff, litMap, clBuf, nCl, w2, clWs, F, hctx, hstEq, htidLt, hlmPtr, hlmBnd,
     hdecLm, _hLmValid, hnClLe, _hclFit, _hinfoFit, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdagC := hctx.1.2.2; simp only [↓reduceIte] at hdagC
  have hcertFit : certPtr.toNat + cert.length < 2 ^ 64 := hdagC.2.1
  rcases cert_aux_eq_drop_take hctx.2.2.1 with ⟨hauxLen, hauxEndBnd, hauxEq⟩
  rcases decodeLitMap?_inv hdecLm with ⟨hlmAuxBnd, hlmSz, hlmGet⟩
  let Rcl := array (t := i64) clBuf clWs ⋆ F
  have hmSt : (bytes workPtr st.toBytes ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ array (t := i64)
    clInfo [clBuf, nCl, w2] ⋆ Rcl)) m := by fperm [Rcl] hm
  have hmInfo : (array (t := i64) clInfo [clBuf, nCl, w2] ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert
    ⋆ bytes workPtr st.toBytes ⋆ Rcl)) m := by fperm [Rcl] hm
  have hmCl : (array (t := i64) clBuf clWs ⋆ (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr
    st.toBytes ⋆ array (t := i64) clInfo [clBuf, nCl, w2] ⋆ F)) m := by fperm hm
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ (bytes workPtr st.toBytes ⋆ array (t :=
    i64) clInfo [clBuf, nCl, w2] ⋆ Rcl)) m := by fperm [Rcl] hm
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ bytes workPtr st.toBytes ⋆ array (t :=
    i64) clInfo [clBuf, nCl, w2] ⋆ Rcl)) m := by fperm [Rcl] hm
  dsimp only [Func.wp, cpc_lrat_lit_in_clause_body]; fsteps_straight
  refine lrat_wp_load_array_u64 clInfo 0 (by simp) hmInfo (by dsimp [Arg.val]) ?_; fsteps_straight
  refine lrat_wp_load_array_u64 clInfo 1 (by simp) hmInfo (by dsimp [Arg.val]) ?_
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]; fsteps_straight
  refine wp_load_state_0 hmSt rfl ?_; fsteps_straight
  rw [show st.in0_ptr = in0Ptr by rw [hstEq]; rfl]
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_cert_ptr ?_
  fsteps_straight; rw [show st.cert_ptr = certPtr by rw [hstEq]; rfl]; c0_hcall hUnwrap
  refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _, hctx, htidLt, hmDag, ?_⟩
  let innerBv : BitVec 32 := match dagUnwrapNot? d tidBv.toNat with
    | some a => a.toBitVec | none => 0xFFFFFFFF#32
  fsteps_straight; refine wp_loop_inv (ts := [i64]) (fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤
    nCl.toNat) (fun (iBv, ()) _ => nCl.toNat - iBv.toNat)
    (fun Ji hJi => by fsteps_straight; exact hJi (0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
    (fun Ji (iBv, ()) ml ⟨hmlI, hiLe⟩ ihI => ?_)
  subst ml; frecipe lp_gt hret0 hiLtB
  have hiLt : iBv.toNat < nCl.toNat := cpc_arg_ult_true hiLtB
  have hiCl : iBv.toNat < clWs.length := Nat.lt_of_lt_of_le hiLt hnClLe
  fsteps_straight; refine lrat_wp_load_array_u64 clBuf iBv.toNat hiCl hmCl
    (by dsimp [Arg.val]; rw [bv64_mul_const_eq iBv 8 (by decide)]) ?_
  let code := clWs[iBv.toNat]'hiCl
  have hcodeMem : code ∈ clWs.take nCl.toNat := List.mem_iff_getElem.mpr
    ⟨iBv.toNat, by rw [List.length_take, Nat.min_eq_left hnClLe]; exact hiLt, by simp [code]⟩
  fsteps_straight; refine wp_loop_inv (ts := [i64]) (fun (jBv, ()) ml => ml = m ∧ jBv.toNat ≤
    nLits.toNat) (fun (jBv, ()) _ => nLits.toNat - jBv.toNat)
    (fun Jj hJj => by fsteps_straight; exact hJj (0#64, ()) m ⟨rfl, Nat.zero_le _⟩)
    (fun Jj (jBv, ()) ml ⟨hmlJ, hjLe⟩ ihJ => ?_)
  subst ml; fsteps_straight
  refine wp_jnz_split' (fun hjLtB => ?_) (fun _ => by
    fsteps_straight; have hi1 := cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hiLt nCl.isLt)
    exact ihI (iBv + 1#64, ()) m (by dsimp only; rw [hi1]; exact sub_lt_of_lt hiLt)
      ⟨rfl, hi1 ▸ hiLt⟩)
  have hjLt : jBv.toNat < nLits.toNat := cpc_arg_ult_true hjLtB
  rcases lm_shl3_props hjLt (hauxLen ▸ hlmAuxBnd) hauxEndBnd hcertFit hauxEq with
    ⟨hjShl3, hjShl3_4, hcb4, hcb8, hauxV, hauxT⟩
  refine wp_join_state (fun jN : BitVec 64 => (jN, ())) (fun jN m' => m' = m ∧ jN.toNat ≤
    nLits.toNat ∧ jBv.toNat < jN.toNat)
    (fun _ jN m' ⟨hm', hjN, hgt⟩ => by
      subst m'; fsteps_straight
      exact ihJ (jN, ()) m (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hgt hjN) hgt) ⟨rfl, hjN⟩)
    (fun JjN hJjN => ?_)
  fsteps_straight; c0_hcall hAux32
  refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtr, hcertFit, hjShl3.symm ▸ hcb4, hmCert, ?_⟩
  dsimp only; fsteps_straight
  refine wp_jnz_split' (fun hvEqB => ?_) (fun _ => by
    fsteps_straight; have hj1 := cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hjLt nLits.isLt)
    exact hJjN (jBv + 1#64) m ⟨rfl, hj1 ▸ hjLt, hj1 ▸ Nat.lt_succ_self _⟩)
  have hvEq : auxRd32 cert (auxOff + lmOff + 8 * jBv.toNat) = code >>> (OfNat.ofNat 1 : Nat) :=
    hjShl3 ▸ cpc_arg_beq_true hvEqB
  fsteps_straight; c0_hcall hAux32
  refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtr, hcertFit, by rw [hjShl3_4]; exact hcb8, hmCert,
    ?_⟩
  dsimp only; fsteps_straight
  let e : LitMapEntry := ⟨UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * jBv.toNat)).toNat, UInt32.ofNat
      (auxRd32 c.aux (lmOff + 8 * jBv.toNat + 4)).toNat⟩
  have heMem : e ∈ litMap.toList := by
    have hltSz : jBv.toNat < litMap.size := hlmSz.symm ▸ hjLt
    dsimp only [e]
    rw [← Option.some.inj ((Array.getElem?_eq_getElem hltSz).symm.trans (hlmGet jBv.toNat hjLt))]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem hltSz)
  have heVarEq : e.varId.toNat = (code >>> (1 : Nat)).toNat := by
    dsimp only [e]; rw [hauxV, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _), hvEq]
  have hmtidBv : BitVec.setWidth 32 (auxRd32 cert (auxOff + lmOff +
      ((jBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat)) = e.termId.toBitVec := by
    rw [hjShl3_4]; dsimp only [e]; rw [hauxT]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => by
      subst m'; frecipe lp_gt (hJjN nLits m ⟨rfl, Nat.le_refl _, hjLt⟩) his1B
      frecipe lp_gt (hJjN nLits m ⟨rfl, Nat.le_refl _, hjLt⟩) hinNeB
      frecipe lp_gt (hJjN nLits m ⟨rfl, Nat.le_refl _, hjLt⟩) hmtInB; fsteps_straight
      have his1 : code &&& 1#64 = 1#64 := cpc_arg_beq_true his1B
      have hinNe : innerBv ≠ 0xFFFFFFFF#32 :=
        bne_iff_ne.mp (by dsimp [Arg.val] at hinNeB; exact hinNeB)
      have hmtIn : e.termId.toBitVec = innerBv := hmtidBv ▸ cpc_arg_beq_true hmtInB
      refine hQ 1#64 (Or.inr rfl) fun _ => ⟨e, heMem, Or.inr ⟨?_, ?_⟩⟩
      · rw [← show decodeLratClCode code = (e.varId.toNat, false) by
          unfold decodeLratClCode; rw [heVarEq, his1]; rfl]; exact List.mem_map_of_mem hcodeMem
      · dsimp only [innerBv] at hinNe hmtIn; cases huw : dagUnwrapNot? d tidBv.toNat with
        | none => rw [huw] at hinNe; exact absurd rfl hinNe
        | some inner =>
          rw [huw] at hinNe hmtIn
          exact ⟨inner, huw, fun h => hinNe (by subst h; rfl), UInt32.eq_of_toBitVec_eq hmtIn⟩)
    (fun J1 hJ1 => ?_)
  frecipe lp_gt (hJ1 () m rfl) his0B; frecipe lp_gt (hJ1 () m rfl) hmtTidB; fsteps_straight
  have his0 : code &&& 1#64 = 0#64 := cpc_arg_beq_true his0B
  have hmtTid : e.termId.toBitVec = tidBv := hmtidBv ▸ cpc_arg_beq_true hmtTidB
  refine hQ 1#64 (Or.inr rfl) fun _ => ⟨e, heMem, Or.inl ⟨?_, congrArg BitVec.toNat hmtTid⟩⟩
  rw [← show decodeLratClCode code = (e.varId.toNat, true) by
    unfold decodeLratClCode; rw [heVarEq, his0]; rfl]; exact List.mem_map_of_mem hcodeMem
/-! ## 5. `cpc_lrat_formula_entails_cl_wp` -/
private theorem lrat_wp_litmap_loop {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} (hSpack :
    Γ.Has "cpc_node_spack" cpcNodeSpackSpec) (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec) {in0Ptr
    certPtr workPtr lmPtr nLitsBv : BitVec 64} {in0 cert : List UInt8} {p : Prob} {c : Cert} {st :
    CpcState} {allNodes : Array ValidNodeInfo} {lmOff nLits : Nat} {litMap : Array LitMapEntry}
    {Rst Rcert Rbufs : Mem 64 → Prop} {kExit : Expr Val Cont [i64]} (hdag : RawDagFramed true
    in0Ptr in0 certPtr cert) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hauxEq : (cert.drop
    c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux) (hnodeBoundEq : rawNodeBound true
    in0 cert = (⟨p, c⟩ : DagView).nNodes) (haNodesSz : allNodes.size = (⟨p, c⟩ : DagView).nNodes)
    (hnodePack : ∀ nid (_h : nid < allNodes.size), (rawNodeRec in0 cert nid).sort_id.toNat <
    rawSortBound true in0 cert ∧ allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
    SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) (hstTotN :
    st.total_nodes = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes) (htotN32 : (⟨p, c⟩ :
    DagView).nNodes < 2 ^ 32) (hnLitsBv : nLitsBv.toNat = nLits) (_hnLitsMax : nLits ≤ 0x04000000)
    (hlmPtrEq : lmPtr = certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + lmOff)) (hlmAuxBnd :
    lmOff + 8 * nLits ≤ c.header.auxBytes.toNat) (hauxEndBnd : c.header.layout.auxOff +
    c.header.auxBytes.toNat ≤ cert.length) (hlmSz : litMap.size = nLits) (hlmGet : ∀ k < nLits,
    litMap[k]? = some ⟨UInt32.ofNat (auxRd32 c.aux (lmOff + 8 * k)).toNat, UInt32.ofNat (auxRd32
    c.aux (lmOff + 8 * k + 4)).toNat⟩) (hmSt : (bytes workPtr st.toBytes ⋆ Rst) m) (hmCert : (bytes
    certPtr cert ⋆ Rcert) m) (hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ Rbufs) m) (hret0 : Q
    (0#64, ()) m) (hkExit : RawLitMapValid ⟨p, c⟩ litMap → wp Γ Q X kExit m) : wp Γ Q X (.group
    (sig := [[i64]]) (fun Js => Blocks.cons (fun iT => .let_ (Op.mk (.cmp .ult i64 .bool (by
    decide)) (Arg.var iT.fst, Arg.var nLitsBv, ())) fun cLt => .jnz (Arg.var cLt.fst) (.let_ (Op.mk
    (.shl i64) (Arg.var iT.fst, Arg.imm 3, ())) fun sh1 => .call (as := [i64, i64]) (bs := [i64])
    "cpc_aux_rd32" (Arg.var lmPtr, Arg.var sh1.fst, ()) fun vT => .let_ (Op.mk (.shl i64) (Arg.var
    iT.fst, Arg.imm 3, ())) fun sh2 => .let_ (Op.mk (.add i64) (Arg.var sh2.fst, Arg.imm 4, ()))
    fun sh2p4 => .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32" (Arg.var lmPtr, Arg.var
    sh2p4.fst, ()) fun tT => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var vT.fst, Arg.imm
    0, ())) fun cV0 => .jnz (Arg.var cV0.fst) (.ret (Arg.imm 0, ())) (.let_ (Op.mk (.add i64)
    (Arg.var workPtr, Arg.imm 108, ())) fun pTot => .load i32 (Arg.var pTot.fst) fun totLd => .let_
    (Op.mk (.zext 32 64) (Arg.var totLd, ())) fun tot64 => .let_ (Op.mk (.cmp .uge i64 .bool (by
    decide)) (Arg.var tT.fst, Arg.var tot64.fst, ())) fun cTge => .jnz (Arg.var cTge.fst) (.ret
    (Arg.imm 0, ())) (.let_ (Op.mk (.trunc 64 32) (Arg.var tT.fst, ())) fun t32 => .call (as :=
    [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (Arg.var in0Ptr, Arg.var certPtr, Arg.var
    t32.fst, ()) fun spT => .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var spT.fst, Arg.imm
    0, ())) fun cSp => .jnz (Arg.var cSp.fst) (.ret (Arg.imm 0, ())) (.group (sig := [[i64]]) (fun
    JsJ => Blocks.cons (fun jT => .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var jT.fst,
    Arg.var iT.fst, ())) fun cJLt => .jnz (Arg.var cJLt.fst) (.let_ (Op.mk (.shl i64) (Arg.var
    jT.fst, Arg.imm 3, ())) fun jSh => .call (as := [i64, i64]) (bs := [i64]) "cpc_aux_rd32"
    (Arg.var lmPtr, Arg.var jSh.fst, ()) fun vjT => .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
    (Arg.var vjT.fst, Arg.var vT.fst, ())) fun cEqV => .jnz (Arg.var cEqV.fst) (.ret (Arg.imm 0,
    ())) (.let_ (Op.mk (.add i64) (Arg.var jT.fst, Arg.imm 1, ())) fun j1 => .jump JsJ.fst (Arg.var
    j1.fst, ()))) (.let_ (Op.mk (.add i64) (Arg.var iT.fst, Arg.imm 1, ())) fun i1 => .jump Js.fst
    (Arg.var i1.fst, ()))) Blocks.nil) (fun JsJ => .jump JsJ.fst (Arg.imm 0, ())))))) kExit)
    Blocks.nil) (fun Js => .jump Js.fst (Arg.imm 0, ()))) m := by
  let d : DagView := ⟨p, c⟩; let auxOff := c.header.layout.auxOff
  refine wp_loop_inv (ts := [i64]) (fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ nLits ∧ (∀ k <
    iBv.toNat, ∀ ek, litMap[k]? = some ek → 0 < ek.varId.toNat ∧ ek.termId.toNat < d.nNodes ∧
    d.nodeSortExt ek.termId.toNat = .bool) ∧ (∀ x y, x < y → y < iBv.toNat → ∀ ex ey, litMap[x]? =
    some ex → litMap[y]? = some ey → ex.varId ≠ ey.varId)) (fun (iBv, ()) _ => nLits - iBv.toNat)
    (fun Ji hJi => by fsteps_straight; exact hJi (0#64, ()) m ⟨rfl, Nat.zero_le _,
      fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ hy => absurd hy (Nat.not_lt_zero _)⟩)
    (fun Ji (iBv, ()) ml ⟨hmlI, hiLe, hEntOk, hUniqOk⟩ ihI => ?_)
  subst ml; fsteps_straight; refine wp_jnz_split' (fun hiLtB => ?_) (fun hiGeB => ?_)
  · have hiLt : iBv.toNat < nLits := hnLitsBv ▸ cpc_arg_ult_true hiLtB
    rcases lm_shl3_props hiLt hlmAuxBnd hauxEndBnd hcertFit hauxEq with
      ⟨hiShl3, hiShl3_4, hcb4, hcb8, hvAuxI, htAuxI⟩
    fsteps_straight; c0_hcall hAux32
    refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtrEq, hcertFit, by rw [hiShl3]; exact hcb4,
      hmCert, ?_⟩
    dsimp only; fsteps_straight; c0_hcall hAux32
    refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtrEq, hcertFit, by rw [hiShl3_4]; exact hcb8,
      hmCert, ?_⟩
    dsimp only; fguard_ok hret0 => hvNe0B; fsteps_straight
    refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide) st.slice_total_nodes ?_
    rw [hstTotN]; fguard_ok hret0 => htidLtB
    let vRaw := auxRd32 cert (auxOff + lmOff + (iBv <<< (OfNat.ofNat 3 : Nat)).toNat)
    let tRaw :=
      auxRd32 cert (auxOff + lmOff + ((iBv <<< (OfNat.ofNat 3 : Nat)) + (4 : Val i64)).toNat)
    have hvPos : 0 < vRaw.toNat := Nat.pos_of_ne_zero fun hz => hvNe0B (BitVec.eq_of_toNat_eq hz)
    have htidLt : tRaw.toNat < d.nNodes := by
      rwa [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htotN32] at htidLtB
    have htidSwNat : (BitVec.setWidth 32 tRaw).toNat = tRaw.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    fsteps_straight; c0_hcall hSpack
    refine ⟨true, in0, cert, _, hdag, by rw [hnodeBoundEq, htidSwNat]; exact htidLt,
      by rw [htidSwNat]; exact (hnodePack tRaw.toNat (by rw [haNodesSz]; exact htidLt)).1,
      hmBufs, ?_⟩
    dsimp only; fguard_ok hret0 => hsp0
    have hspBool : d.nodeSortExt tRaw.toNat = .bool := by
      change rawNodeSpack in0 cert (BitVec.setWidth 32 tRaw).toNat = 0#64 at hsp0
      rw [htidSwNat] at hsp0
      exact ((hnodePack tRaw.toNat (by rw [haNodesSz]; exact htidLt)).2.2).1.mp hsp0
    fsteps_straight; refine wp_loop_inv (ts := [i64]) (fun (jBv, ()) mlJ => mlJ = m ∧ jBv.toNat ≤
      iBv.toNat ∧ ∀ k < jBv.toNat, auxRd32 cert (auxOff + lmOff + 8 * k) ≠ vRaw)
      (fun (jBv, ()) _ => iBv.toNat - jBv.toNat)
      (fun Jj hJj => by
        fsteps_straight
        exact hJj (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun Jj (jBv, ()) mlJ ⟨hmlJ, hjLeI, hjNe⟩ ihJ => ?_)
    subst mlJ; fsteps_straight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
    · have hjLtI : jBv.toNat < iBv.toNat := cpc_arg_ult_true hjLtB
      rcases lm_shl3_props (Nat.lt_trans hjLtI hiLt) hlmAuxBnd hauxEndBnd hcertFit hauxEq with
        ⟨hjShl3, _, hjcb4, _, _, _⟩
      fsteps_straight; c0_hcall hAux32
      refine ⟨certPtr, cert, auxOff + lmOff, _, hlmPtrEq, hcertFit, by rw [hjShl3]; exact hjcb4,
        hmCert, ?_⟩
      dsimp only; fguard_ok hret0 => hvNeJB; fsteps_straight
      have hj1 := cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hjLtI iBv.isLt)
      refine ihJ (jBv + 1#64, ()) m (by dsimp only; rw [hj1]; exact sub_lt_of_lt hjLtI)
        ⟨rfl, hj1 ▸ hjLtI, fun k hk => ?_⟩
      rw [hj1] at hk; by_cases hlt : k < jBv.toNat
      · exact hjNe k hlt
      · exact eq_of_lt_succ_not_lt hk hlt ▸ (hjShl3 ▸ hvNeJB)
    · have hjEqI := Nat.le_antisymm hjLeI (cpc_arg_ult_false hjGeB); fsteps_straight
      have hi1 := cpc_bv64_succ_toNat (Nat.lt_of_le_of_lt hiLt (hnLitsBv ▸ nLitsBv.isLt))
      refine ihI (iBv + 1#64, ()) m (by dsimp only; rw [hi1]; exact sub_lt_of_lt hiLt)
        ⟨rfl, hi1 ▸ hiLt, fun k hk ek hek => ?_, fun x y hxy hy ex ey hex hey => ?_⟩
      · rw [hi1] at hk; by_cases hlt : k < iBv.toNat
        · exact hEntOk k hlt ek hek
        · obtain rfl := eq_of_lt_succ_not_lt hk hlt
          rw [hlmGet iBv.toNat hiLt, Option.some.injEq] at hek; subst hek; dsimp only
          rw [hvAuxI, htAuxI, ← hiShl3_4, ← hiShl3, UInt32.toNat_ofNat',
            Nat.mod_eq_of_lt (auxRd32_lt _ _), UInt32.toNat_ofNat',
            Nat.mod_eq_of_lt (auxRd32_lt _ _)]; exact ⟨hvPos, htidLt, hspBool⟩
      · rw [hi1] at hy; by_cases hlt : y < iBv.toNat
        · exact hUniqOk x y hxy hlt ex ey hex hey
        · obtain rfl := eq_of_lt_succ_not_lt hy hlt; have hxLtN := Nat.lt_trans hxy hiLt
          rw [hlmGet x hxLtN, Option.some.injEq] at hex; subst hex
          rw [hlmGet iBv.toNat hiLt, Option.some.injEq] at hey; subst hey; dsimp only
          rw [show auxRd32 c.aux (lmOff + 8 * x) = auxRd32 cert (auxOff + lmOff + 8 * x) by
            rw [← hauxEq, auxRd32_take (lm_bnds hxLtN hlmAuxBnd hauxEndBnd).2.2.1,
              auxRd32_drop, Nat.add_assoc], hvAuxI, ← hiShl3]
          intro hveq; apply hjNe x (hjEqI.symm ▸ hxy); apply BitVec.eq_of_toNat_eq
          have hn := congrArg UInt32.toNat hveq
          rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _),
            UInt32.toNat_ofNat', Nat.mod_eq_of_lt (auxRd32_lt _ _)] at hn
  · have hiEqNl := Nat.le_antisymm hiLe (hnLitsBv ▸ cpc_arg_ult_false hiGeB)
    refine hkExit ⟨fun e he => ?_, fun x y hxy hy ex ey hex hey =>
      hUniqOk x y hxy (hiEqNl.symm ▸ hlmSz ▸ hy) ex ey hex hey⟩
    rw [Array.mem_toList_iff, Array.mem_iff_getElem] at he; rcases he with ⟨k, hk, rfl⟩
    exact hEntOk k (hiEqNl.symm ▸ hlmSz ▸ hk) litMap[k] (Array.getElem?_eq_getElem hk)
public theorem lrat_wp_store_array_u32_loc {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (base : BitVec 64) (i : Nat) {xs : List (BitVec 32)} {R : Mem 64 → Prop} {v : Arg
    Val i32} {a : Arg Val i64} {cont : Expr Val Cont rs} (hi : i < xs.length) (hm : (array (t :=
    i32) base xs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 (4 * i)) (hcont : ∀ m', (array (t :=
    i32) base (xs.set i v.val) ⋆ R) m' → wp Γ Q X cont m') : wp Γ Q X (.store v a cont) m :=
  wp_store_array32 hm ha hi hcont
private theorem bv64_lo32_bit {i : Nat} (hi : i < 64) :
    (0xFFFFFFFF#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  rw [BitVec.getLsbD_ofNat]; simp [hi, Nat.testBit_two_pow_sub_one (n := 32) (i := i)]
private theorem bv64_hi32_bit {i : Nat} (hi : i < 64) :
    (0xFFFFFFFF00000000#64 : BitVec 64).getLsbD i = !decide (i < 32) := by
  change (~~~(0xFFFFFFFF#64 : BitVec 64)).getLsbD i = _
  rw [BitVec.getLsbD_not, bv64_lo32_bit hi]; simp [hi]
private theorem bv64_lt32_bit {s : BitVec 64} (hs : s.toNat < 2 ^ 32) {i : Nat} (h : 32 ≤ i) :
    s.getLsbD i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) h))
private theorem lrat_pack_lo32_lo (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF00000000#64) ||| stamp) &&& 0xFFFFFFFF#64) = stamp := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_and, bv64_lo32_bit h, bv64_hi32_bit h]
  by_cases h32 : i < 32; · simp [h32]
  · simp [h32, bv64_lt32_bit hs (Nat.le_of_not_lt h32)]
private theorem lrat_pack_lo32_hi (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF00000000#64) ||| stamp) >>> 32) = (old >>> 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]; by_cases h32 : i < 32
  · have h64 : 32 + i < 64 := Nat.add_lt_add_left h32 32
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, bv64_hi32_bit h64,
      bv64_lt32_bit hs (Nat.le_add_right 32 i)]
    simp [Nat.not_lt.mpr (Nat.le_add_right 32 i)]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.add_le_add_left (Nat.le_of_not_lt h32) 32)]
private theorem lrat_pack_hi32_lo (old stamp : BitVec 64) :
    (((old &&& 0xFFFFFFFF#64) ||| (stamp <<< 32)) &&& 0xFFFFFFFF#64) =
      (old &&& 0xFFFFFFFF#64) := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    bv64_lo32_bit h]; by_cases h32 : i < 32 <;> simp [h32]
private theorem lrat_pack_hi32_hi (old stamp : BitVec 64) (hs : stamp.toNat < 2 ^ 32) :
    (((old &&& 0xFFFFFFFF#64) ||| (stamp <<< 32)) >>> 32) = stamp := by
  apply BitVec.eq_of_getLsbD_eq; intro i h
  rw [BitVec.getLsbD_ushiftRight]; by_cases h32 : i < 32
  · have h64 : 32 + i < 64 := Nat.add_lt_add_left h32 32
    rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, bv64_lo32_bit h64]
    simp [Nat.not_lt.mpr (Nat.le_add_right 32 i), h64]
  · rw [BitVec.getLsbD_of_ge _ _ (Nat.add_le_add_left (Nat.le_of_not_lt h32) 32),
      bv64_lt32_bit hs (Nat.le_of_not_lt h32)]
private theorem lrat_bitvec_and1_cases (w : BitVec 64) :
    (w &&& 1#64) = 0#64 ∨ (w &&& 1#64) = 1#64 := by
  have hlt : (w &&& 1#64).toNat < 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  match h : (w &&& 1#64).toNat with
  | 0 => exact Or.inl (BitVec.eq_of_toNat_eq h)
  | 1 => exact Or.inr (BitVec.eq_of_toNat_eq h)
  | n + 2 => rw [h] at hlt; exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 n))
private theorem lrat_parseClauseAux_bounds : ∀ (fuel mv : Nat) (acc : List (Literal Nat))
    (bs : List UInt8) (cl : CNF.Clause Nat) (rest : List UInt8),
    (∀ l ∈ acc, 1 ≤ l.1 ∧ l.1 ≤ mv) → Dimacs.parseClauseAux fuel mv acc bs = some (cl, rest) →
    ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv
  | 0, _, _, _, _, _, _, h => by simp [Dimacs.parseClauseAux] at h
  | fuel + 1, mv, acc, bs, cl, rest, hacc, h => by
    dsimp [Dimacs.parseClauseAux] at h; split at h
    · contradiction
    · rename_i bs' _; cases hpn : Dimacs.parseNat bs' with
      | none => simp [hpn] at h
      | some vr =>
        rw [hpn] at h; by_cases hrng : 1 ≤ vr.1 ∧ vr.1 ≤ mv
        · simp only [decide_eq_true_eq.mpr hrng.1, decide_eq_true_eq.mpr hrng.2,
            Bool.and_self, ↓reduceIte] at h
          exact lrat_parseClauseAux_bounds fuel mv ((vr.1, false) :: acc) vr.2 cl rest
            (fun l hl => (List.mem_cons.mp hl).elim (· ▸ hrng) (hacc l)) h
        · simp [hrng] at h
    · rename_i b bs' _ _; cases hpn : Dimacs.parseNat (b :: bs') with
      | none => simp [hpn] at h
      | some vr =>
        rw [hpn] at h; rcases vr with ⟨v, rest'⟩; cases v with
        | zero => simp only at h; rcases h with ⟨rfl, _⟩
                  exact fun l hl => hacc l (by simpa [CNF.Clause.literals_ofLiterals] using hl)
        | succ v' =>
          simp only at h; by_cases hle : v' + 1 ≤ mv
          · simp [hle] at h
            exact lrat_parseClauseAux_bounds fuel mv ((v' + 1, true) :: acc) rest' cl rest
              (fun l hl => (List.mem_cons.mp hl).elim
                (· ▸ ⟨Nat.succ_le_succ (Nat.zero_le _), hle⟩) (hacc l)) h
          · simp [hle] at h
public theorem lrat_parseClause_lit_bounds {mv : Nat} {bs rest : List UInt8}
    {cl : CNF.Clause Nat} (h : LratBytes.parseClause mv bs = some (cl, rest)) :
    ∀ l ∈ cl.literals, 1 ≤ l.1 ∧ l.1 ≤ mv :=
  lrat_parseClauseAux_bounds (bs.length + 1) mv [] bs cl rest (fun _ h => by simp at h) h
private theorem lrat_dag_ctx_dims {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes) :
    p.header = (probHdrAt in0).toWire ∧ c.header = (certHdrAt cert).toWire ∧
    (⟨p, c⟩ : DagView).nNodes = p.header.nNodes.toNat + c.header.nNodesX.toNat ∧
    p.header.nNodes.toNat < 2 ^ 32 ∧ c.header.nNodesX.toNat < 2 ^ 32 := by
  have hinv := rawDagCtx_inv hctx
  exact ⟨hinv.2.2.1, hinv.2.2.2.1,
    by simp [DagView.nNodes, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1],
    UInt32.toNat_lt _, UInt32.toNat_lt _⟩
private theorem ptr_add_16_eq (p : BitVec 64) (a b c : Nat) :
    p + 64#64 + BitVec.ofNat 64 (16 * (a + b)) + (BitVec.ofNat 64 c <<< (4 : Nat)) =
      p + BitVec.ofNat 64 (64 + 16 * (a + b + c)) := by
  have hsh : BitVec.ofNat 64 c <<< (4 : Nat) = BitVec.ofNat 64 (16 * c) := BitVec.eq_of_toNat_eq
    (by rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_mul_mod, Nat.mul_comm])
  rw [hsh, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ← Nat.mul_add]
private theorem align8_add_mul16 (a b : Nat) (ha : a % 8 = 0) :
    Wire.align8 (a + b * 16) = a + 16 * b := by
  have h : a + b * 16 = 8 * (a / 8 + 2 * b) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha), ← Nat.mul_assoc,
      Nat.mul_comm _ b]
  rw [h]; unfold Wire.align8
  rw [Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm,
    ← h, Nat.mul_comm b 16]
private theorem bv64_ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, bv64_ofNat_toNat_of_lt ha, bv64_ofNat_toNat_of_lt hb]
public theorem lrat_node_addr_eq {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (probNodeBase certNodeBase : BitVec 64)
    (hpBase : probNodeBase = in0Ptr + 64#64 + BitVec.ofNat 64
      (16 * (p.header.nSorts.toNat + p.header.nSyms.toNat)))
    (hcBase : certNodeBase = certPtr + 64#64 + BitVec.ofNat 64
      (16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat))) :
    (if (BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat) then
      probNodeBase + (BitVec.ofNat 64 tid <<< 4)
    else certNodeBase + ((BitVec.ofNat 64 tid - BitVec.ofNat 64 p.header.nNodes.toNat) <<< 4)) =
      rawNodeAddr in0Ptr certPtr in0 cert tid := by
  rcases lrat_dag_ctx_dims hctx with ⟨hpHdr, hcHdr, hdn, hpN32, hcN32⟩
  have htid64 : tid < 2 ^ 64 := Nat.lt_trans (hdn ▸ htid)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add hpN32 hcN32) (by decide))
  have hp64 : p.header.nNodes.toNat < 2 ^ 64 := Nat.lt_trans hpN32 (by decide)
  rw [rawNodeAddr, ← hpHdr, ← hcHdr, hpBase, hcBase]; dsimp only
  simp only [bv64_ofNat_lt_iff htid64 hp64]; by_cases hlt : tid < p.header.nNodes.toNat
  · simp only [hlt, ↓reduceIte, ptr_add_16_eq]
  · have hsub : BitVec.ofNat 64 tid - BitVec.ofNat 64 p.header.nNodes.toNat =
        BitVec.ofNat 64 (tid - p.header.nNodes.toNat) := BitVec.eq_of_toNat_eq (by
      rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt htid64, bv64_ofNat_toNat_of_lt hp64]
                             exact Nat.le_of_not_lt hlt),
        bv64_ofNat_toNat_of_lt htid64, bv64_ofNat_toNat_of_lt hp64,
        bv64_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) htid64)])
    simp only [hlt, ↓reduceIte, hsub, ptr_add_16_eq]
public theorem lrat_pool_base_eq {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (tid : Nat) (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (probNodeBase certNodeBase : BitVec 64)
    (hpBase : probNodeBase = in0Ptr + 64#64 + BitVec.ofNat 64
      (16 * (p.header.nSorts.toNat + p.header.nSyms.toNat)))
    (hcBase : certNodeBase = certPtr + 64#64 + BitVec.ofNat 64
      (16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat))) :
    (if (BitVec.ofNat 64 tid < BitVec.ofNat 64 p.header.nNodes.toNat) then
      probNodeBase + (BitVec.ofNat 64 p.header.nNodes.toNat <<< 4)
    else certNodeBase + (BitVec.ofNat 64 c.header.nNodesX.toNat <<< 4)) =
      rawLocalPoolBase (decide (p.header.nNodes.toNat ≤ tid)) in0Ptr certPtr in0 cert := by
  rcases lrat_dag_ctx_dims hctx with ⟨hpHdr, hcHdr, hdn, hpN32, hcN32⟩
  have htid64 : tid < 2 ^ 64 := Nat.lt_trans (hdn ▸ htid)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add hpN32 hcN32) (by decide))
  have hlay : ∀ a b c' : Nat,
      Wire.align8 (Wire.align8 (Wire.align8 (64 + a * 16) + b * 16) + c' * 16) =
      64 + 16 * (a + b + c') := fun a b c' => by
    rw [align8_add_mul16 _ c' (Wire.align8_mod _), align8_add_mul16 _ b (Wire.align8_mod _),
      align8_add_mul16 64 a rfl, Nat.add_assoc 64, Nat.add_assoc 64, ← Nat.mul_add, ← Nat.mul_add,
      Nat.add_assoc]
  rw [rawLocalPoolBase, ← hpHdr, ← hcHdr, hpBase, hcBase,
    show p.header.layout.poolOff = 64 + 16 * (p.header.nSorts.toNat + p.header.nSyms.toNat +
      p.header.nNodes.toNat) by simpa only [Wire.ProbHeader.layout, Wire.probHeaderBytes,
      Wire.recordBytes] using hlay p.header.nSorts.toNat p.header.nSyms.toNat p.header.nNodes.toNat,
    show c.header.layout.poolXOff = 64 + 16 * (c.header.nSortsX.toNat + c.header.nSymsX.toNat +
      c.header.nNodesX.toNat) by
        simpa only [Wire.CertHeader.layout, Wire.certHeaderBytes, Wire.recordBytes] using
          hlay c.header.nSortsX.toNat c.header.nSymsX.toNat c.header.nNodesX.toNat]
  simp only [bv64_ofNat_lt_iff htid64 (Nat.lt_trans hpN32 (by decide))]
  by_cases hlt : tid < p.header.nNodes.toNat
  · simp only [hlt, ↓reduceIte, decide_eq_false (Nat.not_le.mpr hlt), Bool.false_eq_true,
      ptr_add_16_eq]
  · simp only [hlt, ↓reduceIte, decide_eq_true (Nat.le_of_not_lt hlt), ptr_add_16_eq]
public theorem lrat_opAr_decode_of_raw {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat)
    {opW : NodeOp} {arW : ArityCode}
    (heq : raw.op_ar = BitVec.ofNat 32 (opW.toUInt16.toNat + 65536 * arW.toUInt16.toNat)) :
    nr.op = opW.toUInt16 ∧ nr.ar = arW :=
  let ⟨har', hop'⟩ := ((cpc_raw_op_ar_decode hop har).1 opW.toUInt16 arW).mp
    (Nat.mul_comm 65536 _ ▸ heq); ⟨hop', har'⟩
public theorem lrat_subUnwrapNot?_of_rec {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    {tid : Nat} (htid : tid < (⟨p, c⟩ : DagView).nNodes)
    (heq : (rawNodeRec in0 cert tid).op_ar = 65544#32) : ∃ nr : NodeRec,
      (⟨p, c⟩ : DagView).nodeRec? tid = some nr ∧
      (rawNodeRec in0 cert tid).a0 = nr.a0.toBitVec ∧
      nr.op = NodeOp.not.toUInt16 ∧ nr.ar = .inline1 ∧
      nr.a0.toNat < tid ∧ nr.a0 ≠ noneId ∧ nr.a0.toNat < (⟨p, c⟩ : DagView).nNodes := by
  obtain ⟨nr, hnr⟩ := lrat_nodeRec?_some_of_lt htid
  have hb := nodeRec_bounds_of_rawDagCtx hctx htid hnr
  obtain ⟨hop, har⟩ := lrat_opAr_decode_of_raw (opW := .not) (arW := .inline1)
    hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1
    (by simpa [NodeOp.toUInt16, ArityCode.toUInt16] using heq)
  have ha0Lt := (hb.2.2.2.2.2.2.2.2.2.2.2.1 har).1
  have ha0N := Nat.lt_trans ha0Lt htid
  exact ⟨nr, hnr, hb.2.2.2.2.1, hop, har, ha0Lt,
    fun h => Nat.lt_irrefl _ (Nat.lt_trans (h ▸ ha0N) hb.2.2.1), ha0N⟩
@[expose] public def VarToTidMapOk (d : DagView) (mv : Nat) (litMap : Array LitMapEntry)
    (v2tWs : List (BitVec 32)) : Prop := mv + 1 ≤ v2tWs.length ∧ RawLitMapValid d litMap ∧
  (∀ e ∈ litMap.toList, e.varId.toNat ≤ mv) ∧ (∀ v : Nat, v ≤ mv →
    if v2tWs.getD v noneId.toBitVec = noneId.toBitVec then
      ∀ e ∈ litMap.toList, e.varId.toNat ≠ v
    else ∃ e ∈ litMap.toList, e.varId.toNat = v ∧
        e.termId.toBitVec = v2tWs.getD v noneId.toBitVec ∧ e.termId.toNat < d.nNodes)
public theorem lrat_varToTidMap_init {d : DagView} {mv : Nat} {v2tWs : List (BitVec 32)}
    (hlen : mv + 1 ≤ v2tWs.length)
    (hall : ∀ u : Nat, u ≤ mv → v2tWs.getD u noneId.toBitVec = noneId.toBitVec) :
    VarToTidMapOk d mv #[] v2tWs :=
  ⟨hlen, ⟨fun _ h => by simp at h, fun _ _ _ hb => by simp at hb⟩,
    fun _ h => by simp at h, fun v hv => by rw [hall v hv]; simp⟩
public theorem lrat_varToTidMap_step {d : DagView} {mv : Nat} {litMap : Array LitMapEntry}
    {v2tWs : List (BitVec 32)} (hinv : VarToTidMapOk d mv litMap v2tWs)
    {v tid : UInt32} (hv1 : 1 ≤ v.toNat) (hvMv : v.toNat ≤ mv) (htid : tid.toNat < d.nNodes)
    (hsort : d.nodeSortExt tid.toNat = .bool) (hnn : tid.toNat < noneId.toNat)
    (hemp : v2tWs.getD v.toNat noneId.toBitVec = noneId.toBitVec) :
    VarToTidMapOk d mv (litMap.push ⟨v, tid⟩) (v2tWs.set v.toNat tid.toBitVec) := by
  rcases hinv with ⟨hlen, ⟨hvEnt, hvUniq⟩, hleMv, hmap⟩
  have hneNone : tid.toBitVec ≠ noneId.toBitVec := fun h =>
    absurd (by simpa [UInt32.toNat_toBitVec] using congrArg BitVec.toNat h) (Nat.ne_of_lt hnn)
  have hdisj : ∀ e ∈ litMap.toList, e.varId.toNat ≠ v.toNat := by
    have hv := hmap v.toNat hvMv; rw [hemp] at hv; simpa using hv
  refine ⟨by rw [List.length_set]; exact hlen, ⟨fun e he => ?_, fun a b hab hb ea eb hea heb => ?_⟩,
    fun e he => ?_, fun u hu => ?_⟩
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
    exact he.elim (hvEnt e) (· ▸ ⟨hv1, htid, hsort⟩)
  · rw [Array.size_push] at hb; by_cases hlast : b = litMap.size
    · subst hlast; rw [Array.getElem?_push_size] at heb; cases heb
      rw [Array.getElem?_push_lt hab] at hea; cases hea
      exact fun heq => hdisj litMap[a] (Array.mem_toList_iff.mpr (Array.getElem_mem _))
        (congrArg UInt32.toNat heq)
    · have hb' := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb) hlast
      rw [Array.getElem?_push_lt (Nat.lt_trans hab hb'), ← Array.getElem?_eq_getElem] at hea
      rw [Array.getElem?_push_lt hb', ← Array.getElem?_eq_getElem] at heb
      exact hvUniq a b hab hb' ea eb hea heb
  · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
    exact he.elim (hleMv e) (· ▸ hvMv)
  · by_cases huv : u = v.toNat
    · subst huv
      rw [cpc_list_getD_set_self _ _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hvMv) hlen)]
      simp only [hneNone, ↓reduceIte]; exact ⟨⟨v, tid⟩, by simp, rfl, rfl, htid⟩
    · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm huv)]; have huPrev := hmap u hu
      by_cases huEq : v2tWs.getD u noneId.toBitVec = noneId.toBitVec
      · simp only [huEq, ↓reduceIte] at huPrev ⊢; intro e he
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
        exact he.elim (huPrev e) (· ▸ Ne.symm huv)
      · simp only [huEq, ↓reduceIte] at huPrev ⊢
        rcases huPrev with ⟨e, he, hid, htid', hlt⟩; exact ⟨e, by simp [he], hid, htid', hlt⟩
@[expose] public def MarkStampBounded (markWs : List (BitVec 64)) (totNodes bound : Nat) : Prop :=
  markWs.length = totNodes ∧ ∀ tid, tid < totNodes →
    ((markWs.getD tid 0#64) &&& 0xFFFFFFFF#64).toNat ≤ bound ∧
    ((markWs.getD tid 0#64) >>> 32).toNat ≤ bound
@[expose] public def MarkStampOk (d : DagView) (litMap : Array LitMapEntry)
    (lits : List (Literal Nat)) (markWs : List (BitVec 64)) (stamp : Nat) : Prop :=
  MarkStampBounded markWs d.nNodes stamp ∧ ∀ tid, tid < d.nNodes →
    (((markWs.getD tid 0#64) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp →
      ∃ e ∈ litMap.toList, (e.varId.toNat, true) ∈ lits ∧ e.termId.toNat = tid) ∧
    (((markWs.getD tid 0#64) >>> 32) = BitVec.ofNat 64 stamp →
      ∃ e ∈ litMap.toList, (e.varId.toNat, false) ∈ lits ∧ e.termId.toNat = tid)
public theorem lrat_markStamp_zero (totNodes : Nat) (markWs : List (BitVec 64))
    (hlen : markWs.length = totNodes) (h0 : ∀ tid < totNodes, markWs.getD tid 0#64 = 0#64) :
    MarkStampBounded markWs totNodes 0 := ⟨hlen, fun tid ht => by rw [h0 tid ht]; simp⟩
public theorem lrat_markStamp_next_clause {d : DagView} {litMap : Array LitMapEntry}
    {markWs : List (BitVec 64)} {stamp : Nat} (hs1 : 1 ≤ stamp)
    (hs32 : stamp < 2 ^ 32) (hbnd : MarkStampBounded markWs d.nNodes (stamp - 1)) :
    MarkStampOk d litMap [] markWs stamp := by
  have hsubLt := Nat.sub_lt hs1 Nat.zero_lt_one
  have hbv := bv64_ofNat_toNat_of_lt (Nat.lt_trans hs32 (by decide))
  refine ⟨⟨hbnd.1, fun tid ht => ⟨Nat.le_trans (hbnd.2 tid ht).1 (Nat.sub_le stamp 1),
    Nat.le_trans (hbnd.2 tid ht).2 (Nat.sub_le stamp 1)⟩⟩, fun tid ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact absurd ((hbv ▸ congrArg BitVec.toNat h) ▸ (hbnd.2 tid ht).1) (Nat.not_le.mpr hsubLt)
  · exact absurd ((hbv ▸ congrArg BitVec.toNat h) ▸ (hbnd.2 tid ht).2) (Nat.not_le.mpr hsubLt)
public theorem lrat_markStamp_step_none {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)}
    {stamp : Nat} (hok : MarkStampOk d litMap lits markWs stamp) (lit : Literal Nat) :
    MarkStampOk d litMap (lits ++ [lit]) markWs stamp :=
  ⟨hok.1, fun tid ht =>
    ⟨fun h => let ⟨e, he, hl, hid⟩ := (hok.2 tid ht).1 h; ⟨e, he, by simp [hl], hid⟩,
     fun h => let ⟨e, he, hl, hid⟩ := (hok.2 tid ht).2 h; ⟨e, he, by simp [hl], hid⟩⟩⟩
private theorem lrat_markStamp_set_aux {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)} {stamp k : Nat} {code : BitVec 64}
    (hok : MarkStampOk d litMap lits markWs stamp) (hk : k < d.nNodes) (newW : BitVec 64)
    (hbndNew : ((newW &&& 0xFFFFFFFF#64).toNat ≤ stamp ∧ (newW >>> 32).toNat ≤ stamp))
    (hposNew : (newW &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp → ∃ e ∈ litMap.toList,
      (e.varId.toNat, true) ∈ lits ++ [decodeLratClCode code] ∧ e.termId.toNat = k)
    (hnegNew : (newW >>> 32) = BitVec.ofNat 64 stamp → ∃ e ∈ litMap.toList,
      (e.varId.toNat, false) ∈ lits ++ [decodeLratClCode code] ∧ e.termId.toNat = k) :
    MarkStampOk d litMap (lits ++ [decodeLratClCode code]) (markWs.set k newW) stamp := by
  have hmlen : markWs.length = d.nNodes := hok.1.1
  refine ⟨⟨by simp [hmlen], fun tid ht => ?_⟩, fun tid ht => ?_⟩
  · by_cases htid : tid = k
    · subst htid; rw [cpc_list_getD_set_self _ _ _ (hmlen.symm ▸ hk)]; exact hbndNew
    · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm htid)]; exact hok.1.2 tid ht
  · by_cases htid : tid = k
    · subst htid; rw [cpc_list_getD_set_self _ _ _ (hmlen.symm ▸ hk)]; exact ⟨hposNew, hnegNew⟩
    · rw [cpc_list_getD_set_ne _ _ _ (Ne.symm htid)]
      exact ⟨fun h => let ⟨e, he, hl, hid⟩ := (hok.2 tid ht).1 h; ⟨e, he, by simp [hl], hid⟩,
        fun h => let ⟨e, he, hl, hid⟩ := (hok.2 tid ht).2 h; ⟨e, he, by simp [hl], hid⟩⟩
public theorem lrat_markStamp_step_hit {d : DagView} {mv : Nat} {litMap : Array LitMapEntry}
    {v2tWs : List (BitVec 32)} {lits : List (Literal Nat)} {markWs : List (BitVec 64)}
    {stamp : Nat} (hv2t : VarToTidMapOk d mv litMap v2tWs)
    (hok : MarkStampOk d litMap lits markWs stamp)
    (hs32 : stamp < 2 ^ 32) (code : BitVec 64)
    (hvMv : (code >>> 1).toNat ≤ mv) (mtid : BitVec 32)
    (hmtid : v2tWs.getD (code >>> 1).toNat noneId.toBitVec = mtid)
    (hne : mtid ≠ noneId.toBitVec) (htidLt : mtid.toNat < d.nNodes)
    (markWs' : List (BitVec 64))
    (hupd :
      let old := markWs.getD mtid.toNat 0#64; let newW := if (code &&& 1#64) = 0#64 then
        (old &&& 0xFFFFFFFF00000000#64) ||| BitVec.ofNat 64 stamp
      else (old &&& 0xFFFFFFFF#64) ||| (BitVec.ofNat 64 stamp <<< 32)
      markWs' = markWs.set mtid.toNat newW) :
    MarkStampOk d litMap (lits ++ [decodeLratClCode code]) markWs' stamp := by
  dsimp only at hupd; subst hupd; have hmv := hv2t.2.2.2 (code >>> 1).toNat hvMv
  rw [hmtid] at hmv; simp only [hne, ↓reduceIte] at hmv; rcases hmv with ⟨e0, he0, hv0, hid0, _⟩
  have he0Tid : e0.termId.toNat = mtid.toNat := by
    simpa [UInt32.toNat_toBitVec] using congrArg BitVec.toNat hid0
  have hst64 := bv64_ofNat_toNat_of_lt (Nat.lt_trans hs32 (by decide))
  have hpackSt : (BitVec.ofNat 64 stamp).toNat < 2 ^ 32 := hst64.symm ▸ hs32
  have hdecEq : decodeLratClCode code = ((code >>> 1).toNat, (code &&& 1#64) == 0#64) := rfl
  by_cases hc0 : (code &&& 1#64) = 0#64
  · simp only [hc0, ↓reduceIte]
    have hL := lrat_pack_lo32_lo (markWs.getD mtid.toNat 0#64) _ hpackSt
    have hH := lrat_pack_lo32_hi (markWs.getD mtid.toNat 0#64) _ hpackSt
    refine lrat_markStamp_set_aux hok htidLt _ ⟨by rw [hL, hst64]; exact Nat.le_refl _,
      hH.symm ▸ (hok.1.2 mtid.toNat htidLt).2⟩
      (fun _ => ⟨e0, he0, by simp [hdecEq, hv0, hc0], he0Tid⟩)
      (fun h => let ⟨e, he, hl, hid⟩ := (hok.2 mtid.toNat htidLt).2 (hH ▸ h)
                ⟨e, he, by simp [hl], hid⟩)
  · have hfalse : ((code &&& 1#64) == 0#64) = false := by simp [hc0]
    simp only [hc0, ↓reduceIte]
    have hL := lrat_pack_hi32_lo (markWs.getD mtid.toNat 0#64) (BitVec.ofNat 64 stamp)
    have hH := lrat_pack_hi32_hi (markWs.getD mtid.toNat 0#64) _ hpackSt
    refine lrat_markStamp_set_aux hok htidLt _ ⟨hL.symm ▸ (hok.1.2 mtid.toNat htidLt).1,
      by rw [hH, hst64]; exact Nat.le_refl _⟩
      (fun h => let ⟨e, he, hl, hid⟩ := (hok.2 mtid.toNat htidLt).1 (hL ▸ h)
                ⟨e, he, by simp [hl], hid⟩)
      (fun _ => ⟨e0, he0, by simp [hdecEq, hv0, hfalse], he0Tid⟩)
public theorem lrat_dagLitInClause_of_posMark {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)} {stamp tid : Nat}
    (hok : MarkStampOk d litMap lits markWs stamp) (htid : tid < d.nNodes)
    (heq : ((markWs.getD tid 0#64) &&& 0xFFFFFFFF#64) = BitVec.ofNat 64 stamp) :
    DagLitInDimacsClause d litMap lits tid :=
  let ⟨e, he, hl, hid⟩ := (hok.2 tid htid).1 heq; ⟨e, he, Or.inl ⟨hl, hid⟩⟩
public theorem lrat_dagLitInClause_of_negMark {d : DagView} {litMap : Array LitMapEntry}
    {lits : List (Literal Nat)} {markWs : List (BitVec 64)} {stamp tid : Nat}
    {inner : UInt32} (hok : MarkStampOk d litMap lits markWs stamp)
    (hinner : inner.toNat < d.nNodes) (hunwrap : subUnwrapNot? d tid = some inner)
    (hne : inner ≠ noneId)
    (heq : ((markWs.getD inner.toNat 0#64) >>> 32) = BitVec.ofNat 64 stamp) :
    DagLitInDimacsClause d litMap lits tid :=
  let ⟨e, he, hl, hid⟩ := (hok.2 inner.toNat hinner).2 heq
  ⟨e, he, Or.inr ⟨hl, inner, hunwrap, hne, UInt32.eq_of_toBitVec_eq
    (BitVec.eq_of_toNat_eq (by simpa [UInt32.toNat_toBitVec] using hid))⟩⟩
private theorem lrat_arr64_reg {a : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    (hl : xs.length = n) (hfit : 8 * n ≤ 2 ^ 64) :
    ∀ m, array (t := i64) a xs m → region a (8 * n) m :=
  fun _ h => array64_to_region_len hl hfit (array64_eq_array a xs ▸ h)
private theorem mul8_sub_div8 {a b c d : Nat} (ha : a % 8 = 0) :
    8 * ((a - 8 * b - 8 * c - 8 * d) / 8) = a - 8 * b - 8 * c - 8 * d := by
  rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha), ← Nat.mul_sub_left_distrib,
    ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib, Nat.mul_div_right _ (by decide)]
public theorem lrat_carve_mark_scratch {scr : BitVec 64} {remScr swLen mv totNodes : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hswLe : swLen ≤ remScr) (hsw256 : 256 ≤ swLen) (hsw8 : swLen % 8 = 0)
    (hsf : scr.toNat + remScr < 2 ^ 64)
    (hv2tLe : 8 * ((mv + 2) / 2) ≤ swLen - 128)
    (hmLt : 8 * totNodes < (swLen - 128) - 8 * ((mv + 2) / 2))
    (hm : (region (scr + 80#64) (remScr - 80) ⋆ R) m) :
    let v2tPtr := scr + 128#64; let v2tBytes := 8 * ((mv + 2) / 2)
    let markPtr := v2tPtr + BitVec.ofNat 64 v2tBytes
    let clBuf := markPtr + BitVec.ofNat 64 (8 * totNodes)
    let clCap := ((swLen - 128) - v2tBytes - 8 * totNodes) / 8
    ∃ (outWs : List (BitVec 64)) (v2tWs : List (BitVec 32)) (markWs clWs : List (BitVec 64)),
      outWs.length = 2 ∧ v2tWs.length = 2 * ((mv + 2) / 2) ∧ markWs.length = totNodes ∧
      clWs.length = clCap ∧ 1 ≤ clCap ∧ 8 * clCap = (swLen - 128) - v2tBytes - 8 * totNodes ∧
      (array (t := i64) (scr + 80#64) outWs ⋆ region (scr + 96#64) 32 ⋆
        array (t := i32) v2tPtr v2tWs ⋆ array (t := i64) markPtr markWs ⋆
        array (t := i64) clBuf clWs ⋆
        region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R) m := by
  intro v2tPtr v2tBytes markPtr clBuf clCap
  have h80sw : 80 ≤ swLen := Nat.le_trans (by decide) hsw256
  have h128sw : 128 ≤ swLen := Nat.le_trans (by decide) hsw256
  have hrem64 := len_le64 hsf; have hsw64 := Nat.le_trans hswLe hrem64
  have hsw128_64 := Nat.le_trans (Nat.sub_le swLen 128) hsw64
  have hm1 : (region (scr + 80#64) (swLen - 80) ⋆
      (region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    rw [region_split_eq (n1 := swLen - 80) (n2 := remScr - swLen)
      (by rw [← Nat.sub_add_comm h80sw, Nat.add_sub_of_le hswLe])
      (Nat.le_trans (Nat.sub_le _ _) hrem64),
      show (scr + 80#64) + BitVec.ofNat 64 (swLen - 80) = scr + BitVec.ofNat 64 swLen by
        rw [ptr_add_ofNat_assoc, Nat.add_sub_of_le h80sw]] at hm; fperm hm
  obtain ⟨outWs, houtL, hm2⟩ := region_carve_array64_frame (p := scr + 80#64) (cnt := 2)
    (rem := swLen - 80) (Nat.le_sub_of_add_le (Nat.le_trans (by decide) hsw256))
    (Nat.le_trans (Nat.sub_le _ _) hsw64) hm1
  rw [array64_eq_array, show 8 * 2 = 16 from rfl,
    show (scr + 80#64) + BitVec.ofNat 64 16 = scr + 96#64 from ptr_add_ofNat_assoc scr 80 16] at hm2
  have hm3 : (region v2tPtr (swLen - 128) ⋆ (region (scr + 96#64) 32 ⋆ array (t := i64)
      (scr + 80#64) outWs ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R)) m := by
    have hsp32 : 32 + (swLen - 128) = swLen - 80 - 16 := by
      rw [Nat.sub_sub, show 128 = 32 + 96 from rfl, ← Nat.sub_sub, Nat.sub_right_comm,
        Nat.add_sub_of_le (Nat.le_sub_of_add_le (Nat.add_comm 32 96 ▸ h128sw))]
    rw [region_split_eq (a := scr + 96#64) (n1 := 32) (n2 := swLen - 128) hsp32
      (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hsw64)),
      show (scr + 96#64) + BitVec.ofNat 64 32 = scr + 128#64 from
        ptr_add_ofNat_assoc scr 96 32] at hm2; fperm hm2
  have h4eq : 4 * (2 * ((mv + 2) / 2)) = v2tBytes := (Nat.mul_assoc 4 2 _).symm
  obtain ⟨v2tWs, hv2tL, hm4⟩ := region_carve_array32_frame (p := v2tPtr) (cnt := 2 * ((mv + 2) / 2))
    (rem := swLen - 128) (h4eq.symm ▸ hv2tLe) hsw128_64 hm3
  rw [h4eq] at hm4
  obtain ⟨markWs, hmarkL, hm5⟩ := region_carve_array64_frame (p := markPtr) (cnt := totNodes)
    (rem := (swLen - 128) - v2tBytes) (Nat.le_of_lt hmLt)
    (Nat.le_trans (Nat.sub_le _ _) hsw128_64) hm4
  have hdiv8 : 8 * clCap = (swLen - 128) - v2tBytes - 8 * totNodes :=
    mul8_sub_div8 (b := 16) (c := (mv + 2) / 2) (d := totNodes) hsw8
  have hcap1 : 1 ≤ clCap := Nat.pos_of_ne_zero fun h0 => by
    have hpos : 0 < 8 * clCap := hdiv8.symm ▸ Nat.sub_pos_of_lt hmLt
    rw [h0, Nat.mul_zero] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨clWs, hclL, hm6⟩ := region_carve_array64_frame (p := clBuf) (cnt := clCap)
    (rem := (swLen - 128) - v2tBytes - 8 * totNodes) (Nat.le_of_eq hdiv8)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hsw128_64))
    (array64_eq_array _ _ ▸ hm5)
  rw [array64_eq_array, hdiv8, Nat.sub_self, region_zero, Std.ExtHashMap.emp_sep] at hm6
  exact ⟨outWs, v2tWs, markWs, clWs, houtL, hv2tL, hmarkL, hclL, hcap1, hdiv8, (by fperm hm6)⟩
private theorem lrat_reassemble_mark_scratch
    {scr : BitVec 64} {remScr swLen mv totNodes clCap : Nat}
    {hdr10 outWs markWs clWs : List (BitVec 64)} {v2tWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hswLe : swLen ≤ remScr) (hsw256 : 256 ≤ swLen) (hsf : scr.toNat + remScr < 2 ^ 64)
    (hh10 : hdr10.length = 10) (houtL : outWs.length = 2)
    (hv2tL : v2tWs.length = 2 * ((mv + 2) / 2)) (hmarkL : markWs.length = totNodes)
    (hclL : clWs.length = clCap)
    (hmLe : 8 * ((mv + 2) / 2) + 8 * totNodes ≤ swLen - 128)
    (hdiv8 : 8 * clCap = (swLen - 128) - 8 * ((mv + 2) / 2) - 8 * totNodes)
    (hm : (array (t := i64) scr hdr10 ⋆ array (t := i64) (scr + 80#64) outWs ⋆
      region (scr + 96#64) 32 ⋆ array (t := i32) (scr + 128#64) v2tWs ⋆
      array (t := i64) (scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2))) markWs ⋆
      array (t := i64) (scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2)) +
        BitVec.ofNat 64 (8 * totNodes)) clWs ⋆
      region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R) m) :
    (region scr remScr ⋆ R) m := by
  let v2tBytes := 8 * ((mv + 2) / 2); let v2tPtr := scr + 128#64
  let markPtr := v2tPtr + BitVec.ofNat 64 v2tBytes
  let clBuf := markPtr + BitVec.ofNat 64 (8 * totNodes)
  have hrem64 := len_le64 hsf; have hsw64 := Nat.le_trans hswLe hrem64
  have hsw128_64 := Nat.le_trans (Nat.sub_le swLen 128) hsw64
  have hm64 := Nat.le_trans hmLe hsw128_64
  have h4eq : 4 * (2 * ((mv + 2) / 2)) = v2tBytes := (Nat.mul_assoc 4 2 _).symm
  have hmR : ((((region scr 80 ⋆ region (scr + 80#64) 16) ⋆ region (scr + 96#64) 32) ⋆
      ((region v2tPtr v2tBytes ⋆ region markPtr (8 * totNodes)) ⋆ region clBuf (8 * clCap))) ⋆
      region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ R) m := by
    have hv2tR : ∀ m', array (t := i32) v2tPtr v2tWs m' → region v2tPtr v2tBytes m' := fun m' h =>
      h4eq ▸ array_i32_to_region_len hv2tL (h4eq.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hm64) h
    sep_frame hm using [lrat_arr64_reg (a := scr) hh10 (by decide),
      lrat_arr64_reg (a := scr + 80#64) houtL (by decide), hv2tR,
      lrat_arr64_reg (a := markPtr) hmarkL (Nat.le_trans (Nat.le_add_left _ _) hm64),
      lrat_arr64_reg (a := clBuf) hclL
        (hdiv8.symm ▸ Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (Nat.sub_le _ _) hsw128_64))]
  rw [region_merge_of_sum (n := 96) rfl rfl (by decide),
    region_merge_of_sum (n := 128) rfl rfl (by decide),
    region_merge_of_sum (a := v2tPtr) (n := v2tBytes + 8 * totNodes) rfl rfl hm64,
    region_merge_of_sum (a := v2tPtr) (n := swLen - 128)
      (ptr_add_ofNat_assoc v2tPtr v2tBytes (8 * totNodes))
      (by rw [hdiv8, Nat.sub_sub, Nat.add_sub_of_le hmLe]) hsw128_64,
    region_merge_of_sum (a := scr) (n := swLen) rfl
      (Nat.add_sub_of_le (Nat.le_trans (by decide) hsw256)) hsw64,
    region_merge_of_sum (a := scr) (n := remScr) rfl (Nat.add_sub_of_le hswLe) hrem64] at hmR
  exact hmR
public theorem rawResolvePrems?_getElem {stepIdx : Nat} {factWs : List (BitVec 32)} {prems : List
    FactId} {premTerms : List TermId} (hres : rawResolvePrems? stepIdx (decodeRawFacts factWs
    stepIdx) prems = some premTerms) (hstepLe : stepIdx ≤ factWs.length) : ∀ (pIdx : Nat) (hp :
    pIdx < prems.length), let pid := prems[pIdx]'hp; ∃ hpidLt : pid.toNat < factWs.length, pid.toNat
    < stepIdx ∧ factWs[pid.toNat]'hpidLt ≠ 0xFFFFFFFF#32 ∧ UInt32.ofBitVec
    (factWs[pid.toNat]'hpidLt) ∈ premTerms :=
  fun _ hp => rawResolvePrems?_at_idx hres hstepLe hp
public theorem word8Array_eq_array64_loc : ∀ (a : BitVec 64) (xs : List (BitVec 64)),
      word8Array a xs = array (t := i64) a xs
  | _, [] => rfl
  | a, x :: xs => by
    have hcell : word8 a x = cell (t := i64) a x := by
      unfold word8 cell
      dsimp only [Ty.bytes, toBits, i64, Ty.size, BitVec.setWidth_eq]
      rw [← LeanQbe.T.FC.Wnf.toBytes_bitVec_eq_nat (n := 8) rfl x]; rfl
    change word8 a x ⋆ word8Array (a + 8#64) xs =
      cell (t := i64) a x ⋆ array (t := i64) (a + 8#64) xs
    rw [hcell, word8Array_eq_array64_loc (a + 8#64) xs]
public theorem cnf_add_clauses_toList (cnf : CNF Nat) (cl : CNF.Clause Nat) : (cnf.add
    cl).clauses.toList = cnf.clauses.toList ++ [cl] := by
  simp [CNF.add]
public theorem parseClauses_succ_of_parseClause {mv k : Nat} {cnf : CNF Nat} {bs bs' : List UInt8}
    {cl : CNF.Clause Nat} (hcl : parseClause mv bs = some (cl, bs')) : parseClauses mv (k + 1) cnf
    bs = parseClauses mv k (cnf.add cl) bs' := by
  dsimp only [parseClauses]
  have hcl' : Dimacs.parseClause mv bs = some (cl, bs') := hcl; simp [hcl']
private theorem parseClauses_zero_of_empty {mv : Nat} {cnf : CNF Nat} {bs : List UInt8} (h :
    skipWsComments bs = []) : parseClauses mv 0 cnf bs = some cnf := by
  dsimp only [parseClauses]
  have h' : (Dimacs.skipWsComments bs).isEmpty = true := by
    change (skipWsComments bs).isEmpty = true; simp [h]
  simp [h']
public theorem wp_lrat_tail_check {Γ : Env} {Q : Post [i64]} {X : XPost} {mL : Mem 64} (hSkip :
    Γ.Has "cpc_lrat_skip_ws_comments" cpcLratSkipWsCommentsSpec) (hLrat : Γ.Has "lrat_check_bytes"
    lratCheckBytesExactSpec) {in0Ptr certPtr workPtr dimPtr dimEnd dimLenBv lratPtr lratLenBv scr
    swBv : BitVec 64} {in0 cert dimBytes lratBytes rest0 : List UInt8} {p : Prob} {c : Cert} {ws :
    CpcWork} {s : StepRec} {premTerms : List TermId} {lmOff nLits dimOff dimLen lratOff lratLen :
    Nat} {litMap : Array LitMapEntry} {cnfAcc : CNF Nat} {wl : WorkLayout} {remScr mv nc curIdx :
    Nat} {Rskip F : Mem 64 → Prop} (hscrEq : scr = workPtr + BitVec.ofNat 64 wl.scratchOff)
    (hswLeRem : swBv.toNat ≤ remScr) (hscrFit : scr.toNat + remScr < 2 ^ 64) (hcertFit :
    certPtr.toNat + cert.length < 2 ^ 64) (hdimPtrEq : dimPtr = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + dimOff)) (hlratPtrEq : lratPtr = certPtr + BitVec.ofNat 64
    (c.header.layout.auxOff + lratOff)) (hdimBytesDef : dimBytes = sliceBytes cert
    (c.header.layout.auxOff + dimOff) dimLen) (hlratBytesDef : lratBytes = sliceBytes cert
    (c.header.layout.auxOff + lratOff) lratLen) (hdimEndEq : dimEnd = dimPtr + BitVec.ofNat 64
    dimBytes.length) (hdimLenBv : dimLenBv = BitVec.ofNat 64 dimBytes.length) (hlratLenBv :
    lratLenBv = BitVec.ofNat 64 lratBytes.length) (hdimBnd : c.header.layout.auxOff + dimOff +
    dimLen ≤ cert.length) (hlratBnd : c.header.layout.auxOff + lratOff + lratLen ≤ cert.length)
    (hdisjDL : dimOff + dimLen ≤ lratOff ∨ lratOff + lratLen ≤ dimOff) (hdimFit : dimPtr.toNat +
    dimBytes.length < 2 ^ 64) (hlratFit : lratPtr.toNat + lratBytes.length < 2 ^ 64) (hcurLe :
    curIdx ≤ dimBytes.length) (hphDim : parseHeader dimBytes = some (mv, nc, rest0)) (hpcInv :
    parseClauses mv nc CNF.empty rest0 = parseClauses mv 0 cnfAcc (dimBytes.drop curIdx)) (hsubArgs
    : s.subLratArgs? = some ⟨lmOff, nLits, dimOff, dimLen, lratOff, lratLen⟩) (hdecLm :
    decodeLitMap? c.aux lmOff nLits = some litMap) (hLmValid : RawLitMapValid ⟨p, c⟩ litMap)
    (hdimAuxEq : sliceBytes c.aux dimOff dimLen = dimBytes) (hcnfEnt : ∀ cl ∈
    cnfAcc.clauses.toList, ∃ ftid ∈ premTerms, DagFormulaEntailsClause ⟨p, c⟩ litMap cl.literals
    ftid.toNat) (hmSkip : (bytes dimPtr dimBytes ⋆ Rskip) mL) (hmWorkL : (bytes in0Ptr in0 ⋆ bytes
    certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mL) (hQ : ∀ (r : BitVec 64) (m' : Mem 64),
    (r = 0#64 ∨ r = 1#64) → (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr
    ws ⋆ F) m' → (r = 1#64 → RawSubLratStepOk p c s premTerms) → Q (r, ()) m') : wp Γ Q X (.call
    (as := [i64, i64]) (bs := [i64]) "cpc_lrat_skip_ws_comments" (Arg.var (dimPtr + BitVec.ofNat 64
    curIdx), Arg.var dimEnd, ()) fun endT => .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var
    endT.fst, Arg.var dimEnd, ())) fun cNe => .jnz (Arg.var cNe.fst) (.ret (Arg.imm 0, ())) (.call
    (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lrat_check_bytes" (Arg.var dimPtr,
    Arg.var dimLenBv, Arg.var lratPtr, Arg.var lratLenBv, Arg.var scr, Arg.var swBv, ()) fun rT =>
    .group (sig := [[i64]]) (fun _ => Blocks.cons (fun rc => .ret (Arg.var rc.fst, ())) Blocks.nil)
    fun Js => .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rT.fst, Arg.imm 1, ())) fun
    cEq => .jnz (Arg.var cEq.fst) (.jump Js.fst (Arg.imm 1, ())) (.jump Js.fst (Arg.imm 0, ()))))
    mL := by
  have hret0L : Q (0#64, ()) mL := hQ 0#64 mL (Or.inl rfl) hmWorkL (fun h => absurd h (by decide))
  c0_hcall hSkip
  refine ⟨dimPtr, dimBytes, curIdx, _, hdimFit, hcurLe, rfl, hdimEndEq, hmSkip,
    fun endIdx _ hendLe hskipEnd => ?_⟩
  fguard_ok hret0L => hendEqB
  have hendIdx : endIdx = dimBytes.length := by
    rw [hdimEndEq] at hendEqB
    have ht := congrArg BitVec.toNat hendEqB
    rw [ptr_add_toNat hdimFit hendLe, ptr_add_toNat hdimFit (Nat.le_refl _)] at ht
    exact Nat.add_left_cancel ht
  subst hendIdx; have hparseDim : parseDimacs dimBytes = some cnfAcc := by
    unfold parseDimacs; simp only [hphDim, Bind.bind, Option.bind]
    rw [hpcInv, parseClauses_zero_of_empty (by rw [← hskipEnd, List.drop_length])]
  let RworkRest : Mem 64 → Prop := bytes workPtr ws.state.toBytes ⋆ array (t := i32) (workPtr +
      BitVec.ofNat 64 wl.factOff) ws.fact ⋆ array (t := i32) (workPtr + BitVec.ofNat 64
      wl.scopeOff) ws.scope ⋆ array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      bytes in0Ptr in0 ⋆ F
  have hmUnpL : (region scr remScr ⋆ bytes certPtr cert ⋆ RworkRest) mL := by
    have h1 := hmWorkL; rw [cpcWork_at_eq, ← hscrEq] at h1; fperm h1
  have hspSw := region_split_eq (a := scr) (n1 := swBv.toNat) (n2 := remScr - swBv.toNat)
    (n := remScr) (Nat.add_sub_of_le hswLeRem) (len_le64 hscrFit)
  obtain ⟨Fdl, hsplitDL⟩ := cpc_bytes_split_two_disjoint certPtr cert (c.header.layout.auxOff +
    dimOff) dimLen (c.header.layout.auxOff + lratOff) lratLen hdimBnd hlratBnd
    (hdisjDL.elim
      (fun h => Or.inl (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left h _))
      (fun h => Or.inr (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left h _)))
    (len_le64 hcertFit)
  unfold sliceBytes at hdimBytesDef hlratBytesDef
  rw [← hdimPtrEq, ← hlratPtrEq, ← hdimBytesDef, ← hlratBytesDef] at hsplitDL
  have hmLratCall : ((Eq (dimBytes.At dimPtr) ⋆ Eq (lratBytes.At lratPtr) ⋆ region scr swBv.toNat)
      ⋆ (Fdl ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr - swBv.toNat) ⋆ RworkRest)) mL :=
      by
    rw [hspSw, hsplitDL] at hmUnpL; fperm [bytes] hmUnpL
  have hargsLrat : (dimPtr, dimLenBv, lratPtr, lratLenBv, scr, swBv, ()) = (dimPtr, BitVec.ofNat 64
      dimBytes.length, lratPtr, BitVec.ofNat 64 lratBytes.length, scr, BitVec.ofNat 64 swBv.toNat,
      ()) := by
    rw [hdimLenBv, hlratLenBv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  c0_hcall hLrat
  refine ⟨dimPtr, lratPtr, scr, dimBytes, lratBytes, swBv.toNat, _,
    hargsLrat, hdimFit, hlratFit, Nat.lt_of_le_of_lt (Nat.add_le_add_left hswLeRem _) hscrFit,
    hmLratCall, fun rL mF hrLDef hmF => ?_⟩
  have hmWorkF : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F) mF :=
    by
      have h1 : ((region scr swBv.toNat ⋆ region (scr + BitVec.ofNat 64 swBv.toNat) (remScr -
          swBv.toNat)) ⋆ (bytes dimPtr dimBytes ⋆ bytes lratPtr lratBytes ⋆ Fdl) ⋆ RworkRest) mF :=
        by fperm [bytes] hmF
      rw [← hspSw, ← hsplitDL] at h1; rw [cpcWork_at_eq, ← hscrEq]; fperm h1
  dsimp only; fsteps_straight; refine wp_join_state (fun rc : BitVec 64 => (rc, ()))
    (fun rc m' => m' = mF ∧ (rc = 0#64 ∨ rc = 1#64) ∧
      (rc = 1#64 → RawSubLratStepOk p c s premTerms)) (fun _ rc m' ⟨hm', h01, hok⟩ => by
      subst m'; simp only [Blocks.get, wp]; exact hQ rc mF h01 hmWorkF hok)
    (fun Jret hJret => ?_)
  refine wp_jnz_split' (fun hrL1B => by
      fsteps_straight
      have hrL1 : rL = 1#64 := of_decide_eq_true (by dsimp [Arg.val] at hrL1B; exact hrL1B)
      have hrunTrue : runLratCheckBytes dimBytes lratBytes swBv.toNat = true := by
        rw [hrLDef] at hrL1; cases h : runLratCheckBytes dimBytes lratBytes swBv.toNat
        · rw [h] at hrL1; exact absurd hrL1 (by decide)
        · rfl
      obtain ⟨cnf', hparse', hunsat'⟩ := runLratCheckBytes_sound hrunTrue
      obtain rfl : cnfAcc = cnf' := Option.some.inj (hparseDim.symm.trans hparse')
      exact hJret 1#64 mF ⟨rfl, Or.inr rfl, fun _ =>
        ⟨⟨lmOff, nLits, dimOff, dimLen, lratOff, lratLen⟩, litMap, cnfAcc, hsubArgs, hdecLm,
          hLmValid, by rw [hdimAuxEq]; exact hparseDim, hunsat', hcnfEnt⟩⟩) (fun _ => by
      fsteps_straight; exact hJret 0#64 mF ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩)
public theorem lrat_sub_step_props {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr
    workLen : BitVec 64} {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {stepIdx pos : Nat} {ws : CpcWork} {s : StepRec} {premTerms : List TermId}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen in0 cert p
      rom c allSorts allSyms allNodes stepIdx pos ws s premTerms) :
    RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
    RawDagFramed true in0Ptr in0 certPtr cert ∧ RawCertFramed cert ∧
    c.header = (certHdrAt cert).toWire ∧ certPtr.toNat + cert.length < 2 ^ 64 ∧
    workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ ws.state =
      mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c ws.state.cur_depth ∧
    (⟨p, c⟩ : DagView).nNodes < 2 ^ 32 ∧ allNodes.size = (⟨p, c⟩ : DagView).nNodes ∧
    (∀ nid (_h : nid < allNodes.size),
      (rawNodeRec in0 cert nid).sort_id.toNat < rawSortBound true in0 cert ∧
      allNodes[nid].sort = (⟨p, c⟩ : DagView).nodeSortExt nid ∧
      SortPackMatches ((⟨p, c⟩ : DagView).nodeSortExt nid) (rawNodeSpack in0 cert nid)) ∧
    (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat ∧
    stepIdx ≤ ws.fact.length ∧ c.aux.length = c.header.auxBytes.toNat ∧
    c.header.layout.auxOff + c.header.auxBytes.toNat ≤ cert.length ∧
    (cert.drop c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux ∧
    s.prems.size = s.header.nPrem.toNat ∧ s.args.size = s.header.nArg.toNat ∧
    c.header.layout.stepOff % 4 = 0 ∧
    c.header.layout.stepOff + 4 * c.header.stepWords.toNat ≤ cert.length ∧
    pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat ≤ c.header.stepWords.toNat ∧
    (∀ j (hj : j < s.prems.size), s.prems[j] =
      UInt32.ofNat (u32AtBytes cert (c.header.layout.stepOff / 4 + pos + 4 + j))) ∧
    (∀ j (hj : j < s.args.size), s.args[j] = UInt32.ofNat (u32AtBytes cert
        (c.header.layout.stepOff / 4 + pos + 4 + s.header.nPrem.toNat + j))) ∧
    (((stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).opc_flags >>> 16) = 0#32 ↔
      s.header.flags = stepFlagNone) ∧
    s.header.nPrem = UInt32.ofBitVec (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).n_prem ∧
    s.header.nArg = UInt32.ofBitVec (stepHdrAt cert (c.header.layout.stepOff + 4 * pos)).n_arg ∧
    rawNodeBound true in0 cert = (⟨p, c⟩ : DagView).nNodes ∧
    ws.state.in0_ptr = in0Ptr ∧ ws.state.cert_ptr = certPtr ∧ ws.state.work_len = workLen ∧
    ws.state.fact_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).factOff ∧
    ws.state.scratch_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ∧
    ws.state.total_nodes = BitVec.ofNat 32 (⟨p, c⟩ : DagView).nNodes ∧
    (certHdrAt cert).aux_bytes = c.header.auxBytes.toBitVec ∧
    rawResolvePrems? stepIdx (decodeRawFacts ws.fact stepIdx) s.prems.toList = some premTerms := by
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, hfactLen, _, _,
    _, hstepLt, hsAt, hposEnc, _, _, hresPrems⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, hcHdr, _, _, hnP, _, _, _, _, _, hnC, _, _, hnSteps,
    _, _, _, _, haNodesSz, _, hnodePack⟩
  have hdag : RawDagFramed true in0Ptr in0 certPtr cert := hctx.1
  have hdc : decodeCert cert = some c := hctx.2.2.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNBnd⟩; rw [← hpHdr, ← hcHdr] at htotNBnd
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have htotND32 : d.nNodes < 2 ^ 32 := by dsimp [d, DagView.nNodes]; rw [hnP, hnC]; exact htotN32
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32; dsimp only at hwp
  have hscrLeWl : wl.scratchOff ≤ workLen.toNat := Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have hnStepsLeFact : stepIdx ≤ ws.fact.length := by
    rw [hfactLen]; exact Nat.le_trans (Nat.le_of_lt hstepLt) hwp.2.2.2.2.1
  rcases cert_aux_eq_drop_take hdc with ⟨hauxLen, hauxEndBnd, hauxEq⟩
  have hstepLtA : stepIdx < c.steps.size := hnSteps.symm ▸ hstepLt
  have hdropSteps : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    have hsGet : c.steps[stepIdx]'hstepLtA = s :=
      Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
    simpa [hsGet, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  rw [hdropSteps] at hposEnc; rcases cert_step_at_pos_of_decodeCert hdc hdropSteps hposEnc with
    ⟨_, _, hpremSz, hargSz, hstep4, hstepBnd, hnextLe, hhdrMatch, hpremsAt, hargsAt, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, hflZeroIff, _, hnpEq, hnaEq⟩
  have hnodeBoundEq : rawNodeBound true in0 cert = d.nNodes := by
    unfold rawNodeBound; dsimp only [d, DagView.nNodes]; simp [← hpHdr, ← hcHdr, hnP, hnC]
  refine ⟨hctx, hdag, hcf, hcHdr, hcertFit, hworkFit, hstEq, htotND32, haNodesSz, hnodePack,
    hscrLeWl, hnStepsLeFact, hauxLen, hauxEndBnd, hauxEq, hpremSz, hargSz, hstep4, hstepBnd,
    hnextLe, hpremsAt, hargsAt, hflZeroIff, hnpEq, hnaEq, hnodeBoundEq, by rw [hstEq]; rfl,
    by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl, by rw [hstEq]; rfl,
    ?_, congrArg (UInt32.toBitVec ∘ CertHeader.auxBytes) hcHdr.symm, hresPrems⟩
  rw [hstEq]; dsimp only [mkExpectedCpcState, d, DagView.nNodes]; rw [hnP, hnC]
public theorem lrat_aidx_val {npBv : BitVec 32} {nPrem : UInt32} (hnp : nPrem = UInt32.ofBitVec
    npBv) {k : Nat} (hk : k < 6) : ((4#64 + BitVec.setWidth 64 npBv) + BitVec.ofNat 64 k).toNat = 4
    + nPrem.toNat + k := by
  subst hnp; have hk64 : k < 2 ^ 64 := Nat.lt_trans hk (by decide)
  have h4np : (4#64 + BitVec.setWidth 64 npBv).toNat = 4 + npBv.toNat := by
    rw [BitVec.add_comm, cpc_bv64_sw_add_c_toNat npBv (by decide), Nat.add_comm]
  rw [bv64_add_toNat (by
    rw [h4np, bv64_ofNat_toNat_of_lt hk64]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add_left npBv.isLt 4) hk) (by decide)),
    h4np, bv64_ofNat_toNat_of_lt hk64]; rfl
public theorem lrat_u32_add_le {x y z : UInt32} (h : (BitVec.setWidth 64 x.toBitVec +
    BitVec.setWidth 64 y.toBitVec).ule (BitVec.setWidth 64 z.toBitVec) = true) :
    x.toNat + y.toNat ≤ z.toNat := by
  have h1 := cpc_bv_ule_true h; rwa [cpc_bv64_sw_add_toNat, bv32_setWidth64_toNat] at h1
public theorem lrat_sub_arg_bounds {a0 a1 a2 a3 a4 a5 auxB : UInt32}
    (h1 : (0x04000000#64 : BitVec 64).ult (BitVec.setWidth 64 a1.toBitVec) = false)
    (h2 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a0.toBitVec) = false)
    (h3 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a0.toBitVec).ult
      ((BitVec.setWidth 64 a1.toBitVec) <<< (OfNat.ofNat 3 : Nat)) = false)
    (h4 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a2.toBitVec) = false)
    (h5 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a2.toBitVec).ult
      (BitVec.setWidth 64 a3.toBitVec) = false)
    (h6 : (BitVec.setWidth 64 auxB.toBitVec).ult (BitVec.setWidth 64 a4.toBitVec) = false)
    (h7 : (BitVec.setWidth 64 auxB.toBitVec - BitVec.setWidth 64 a4.toBitVec).ult
      (BitVec.setWidth 64 a5.toBitVec) = false) :
    a1.toNat ≤ 0x04000000 ∧ a0.toNat ≤ auxB.toNat ∧ 8 * a1.toNat ≤ auxB.toNat - a0.toNat ∧
    a2.toNat ≤ auxB.toNat ∧ a3.toNat ≤ auxB.toNat - a2.toNat ∧ a4.toNat ≤ auxB.toNat ∧
    a5.toNat ≤ auxB.toNat - a4.toNat := by
  have ha1 := cpc_bv_ult_false h1; rw [bv32_setWidth64_toNat] at ha1
  have ha0 := cpc_bv_ult_false h2; have ha2 := cpc_bv_ult_false h4; have ha4 := cpc_bv_ult_false h6
  have ha1s := cpc_bv64_sub_le_of_ult_false ha0 h3
  have ha3 := cpc_bv64_sub_le_of_ult_false ha2 h5; have ha5 := cpc_bv64_sub_le_of_ult_false ha4 h7
  rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat] at ha0 ha2 ha4 ha3 ha5
  rw [bv32_setWidth64_shl3_nat_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at ha1s
  exact ⟨ha1, ha0, ha1s, ha2, ha3, ha4, ha5⟩
public theorem lrat_setWidth64_eq (x : BitVec 32) : BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat
    := BitVec.eq_of_toNat_eq
  (by rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (Nat.lt_trans x.isLt (by decide))])
public theorem lrat_carve_dims {certPtr workPtr dimPtr dimEnd lratPtr scr : BitVec 64} {cert : List
    UInt8} {c : Cert} {a2 a3 a4 a5 : UInt32} {scrOff workLen remScr : Nat} (hdp0 : dimPtr = certPtr
    + BitVec.ofNat 64 c.header.layout.auxOff + BitVec.setWidth 64 a2.toBitVec) (hde0 : dimEnd =
    dimPtr + BitVec.setWidth 64 a3.toBitVec) (hlp0 : lratPtr = certPtr + BitVec.ofNat 64
    c.header.layout.auxOff + BitVec.setWidth 64 a4.toBitVec) (hsp0 : scr = workPtr + BitVec.ofNat 64
    scrOff) (_hsw32 : ∀ u : UInt32, BitVec.setWidth 64 u.toBitVec = BitVec.ofNat 64 u.toNat)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64) (hauxEq : (cert.drop
    c.header.layout.auxOff).take c.header.auxBytes.toNat = c.aux) (hauxEnd : c.header.layout.auxOff
    + c.header.auxBytes.toNat ≤ cert.length) (hdO : a2.toNat ≤ c.header.auxBytes.toNat) (hdL :
    a3.toNat ≤ c.header.auxBytes.toNat - a2.toNat) (hlO : a4.toNat ≤ c.header.auxBytes.toNat) (hlL :
    a5.toNat ≤ c.header.auxBytes.toNat - a4.toNat) (hworkFit : workPtr.toNat + workLen < 2 ^ 64)
    (hscrLe : scrOff ≤ workLen) (hrem : remScr = workLen - scrOff) :
    let auxOff := c.header.layout.auxOff
    let dimBytes := sliceBytes cert (auxOff + a2.toNat) a3.toNat
    let lratBytes := sliceBytes cert (auxOff + a4.toNat) a5.toNat
    dimBytes.length = a3.toNat ∧ lratBytes.length = a5.toNat ∧
    sliceBytes c.aux a2.toNat a3.toNat = dimBytes ∧ dimPtr = certPtr + BitVec.ofNat 64 (auxOff +
    a2.toNat) ∧ lratPtr = certPtr + BitVec.ofNat 64 (auxOff + a4.toNat) ∧ dimEnd = dimPtr +
    BitVec.ofNat 64 dimBytes.length ∧ dimPtr.toNat + dimBytes.length < 2 ^ 64 ∧ lratPtr.toNat +
    lratBytes.length < 2 ^ 64 ∧ scr.toNat + remScr < 2 ^ 64 := by
  intro auxOff dimBytes lratBytes
  have hsub : ∀ (p : BitVec 64) (o l : UInt32),
      p = certPtr + BitVec.ofNat 64 auxOff + BitVec.setWidth 64 o.toBitVec →
      o.toNat ≤ c.header.auxBytes.toNat → l.toNat ≤ c.header.auxBytes.toNat - o.toNat →
      (sliceBytes cert (auxOff + o.toNat) l.toNat).length = l.toNat ∧
      p = certPtr + BitVec.ofNat 64 (auxOff + o.toNat) ∧
      p.toNat + (sliceBytes cert (auxOff + o.toNat) l.toNat).length < 2 ^ 64 :=
    fun p o l hp ho hl => by
      have hEnd : auxOff + o.toNat + l.toNat ≤ cert.length := Nat.add_assoc auxOff o.toNat l.toNat ▸
        Nat.le_trans (Nat.add_le_add_left
          (Nat.add_comm o.toNat l.toNat ▸ Nat.add_le_of_le_sub ho hl) _) hauxEnd
      have hlen : (sliceBytes cert (auxOff + o.toNat) l.toNat).length = l.toNat :=
        List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hEnd)
      have hp' : p = certPtr + BitVec.ofNat 64 (auxOff + o.toNat) := by
        rw [hp, lrat_setWidth64_eq, ptr_add_ofNat_assoc]; rfl
      refine ⟨hlen, hp', ?_⟩
      rw [hp', hlen, ptr_add_toNat hcertFit (Nat.le_trans (Nat.le_add_right _ _) hEnd),
        Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hEnd _) hcertFit
  rcases hsub dimPtr a2 a3 hdp0 hdO hdL with ⟨hdl, hdp, hdpFit⟩
  rcases hsub lratPtr a4 a5 hlp0 hlO hlL with ⟨hll, hlp, hlpFit⟩
  refine ⟨hdl, hll, ?_, hdp, hlp, by rw [hde0, hdl, lrat_setWidth64_eq]; rfl, hdpFit, hlpFit, ?_⟩
  · rw [← hauxEq]; dsimp only [dimBytes, sliceBytes]
    rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left hdL]
  · rw [hsp0, hrem, ptr_add_toNat hworkFit hscrLe, Nat.add_assoc, Nat.add_sub_of_le hscrLe]
    exact hworkFit
public theorem lrat_mark_carve_arith {scr swBv : BitVec 64} {remScr mv totNodes : Nat} (hsw256 : 256
    ≤ swBv.toNat) (hswLe : swBv.toNat ≤ remScr) (hsf : scr.toNat + remScr < 2 ^ 64) (hmvB : mv <
    dimacsBound) (htot32 : totNodes < 2 ^ 32) : let v2tBv := ((BitVec.ofNat 64 mv + 2#64) >>>
    (OfNat.ofNat 1 : Nat)) <<< (OfNat.ofNat 3 : Nat); let markBv := BitVec.setWidth 64 (BitVec.ofNat
    32 totNodes) <<< (OfNat.ofNat 3 : Nat); v2tBv.toNat = 8 * ((mv + 2) / 2) ∧ markBv.toNat = 8 *
    totNodes ∧ (swBv - 128#64).toNat = swBv.toNat - 128 ∧ (v2tBv.toNat ≤ swBv.toNat - 128 → ((swBv -
    128#64) - v2tBv).toNat = (swBv.toNat - 128) - 8 * ((mv + 2) / 2)) ∧ (BitVec.ofNat 64 mv).toNat =
    mv ∧ (scr + 128#64).toNat + (swBv.toNat - 128) < 2 ^ 64 := by
  dsimp only
  have hmvNat : (BitVec.ofNat 64 mv).toNat = mv :=
    bv64_ofNat_toNat_of_lt (Nat.lt_trans (dim_lt63 hmvB) (by decide))
  have hmv2 : (BitVec.ofNat 64 mv + 2#64).toNat = mv + 2 := by
    rw [bv64_add_toNat (by
      rw [hmvNat]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hmvB 2)
        (by unfold dimacsBound; decide)), hmvNat]; rfl
  have hshr1 : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat)).toNat = (mv + 2) / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hmv2]
  have hv2t : (((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat)) <<<
      (OfNat.ofNat 3 : Nat)).toNat = 8 * ((mv + 2) / 2) := by
    rw [cpc_bv64_shl3_nat_toNat (by
      rw [hshr1]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.div_le_self _ _))
        (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hmvB 2) (by decide))
          (by unfold dimacsBound; decide))), hshr1]
  have h128 : 128 ≤ swBv.toNat := Nat.le_trans (by decide) hsw256
  have hsw128 : (swBv - 128#64).toNat = swBv.toNat - 128 := bv64_sub_toNat h128
  have hscrSw := Nat.lt_of_le_of_lt (Nat.add_le_add_left hswLe _) hsf
  refine ⟨hv2t, by rw [bv32_setWidth64_shl3_nat_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot32],
    hsw128, fun hv => by rw [bv64_sub_toNat (hsw128.symm ▸ hv), hsw128, hv2t], hmvNat, ?_⟩
  rw [bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left h128 _) hscrSw),
    show (128#64 : BitVec 64).toNat = 128 from rfl, Nat.add_assoc, Nat.add_sub_of_le h128]
  exact hscrSw
public theorem lrat_hdr_shl16 (x y : BitVec 32) : (BitVec.setWidth 64 x + BitVec.setWidth 64 y) <<<
    (OfNat.ofNat 4 : Nat) = BitVec.ofNat 64 (16 * ((UInt32.ofBitVec x).toNat + (UInt32.ofBitVec
    y).toNat)) := by
  have h16 : 16 * (x.toNat + y.toNat) < 2 ^ 64 := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add x.isLt y.isLt) (by decide)) (by decide)
  exact BitVec.eq_of_toNat_eq (by
    change ((BitVec.setWidth 64 x + BitVec.setWidth 64 y) <<< (4 : Nat)).toNat =
      (BitVec.ofNat 64 (16 * (x.toNat + y.toNat))).toNat
    rw [BitVec.toNat_shiftLeft, cpc_bv64_sw_add_toNat, Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 4),
      Nat.mod_eq_of_lt h16, bv64_ofNat_toNat_of_lt h16])
public theorem lrat_mark_idx_mul8 (tid : BitVec 32) : BitVec.setWidth 64 tid * 8#64 = BitVec.ofNat
    64 (8 * tid.toNat) := BitVec.eq_of_toNat_eq (by rw [bv32_setWidth64_mul8_toNat,
  bv64_ofNat_toNat_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left tid.isLt (by decide))
    (by decide))])
public theorem lrat_focus_hdrs_after_zero {in0Ptr certPtr workPtr : BitVec 64} {in0 cert wsSt : List
    UInt8} {A Rmid Rws1 Rws2 Rws3 F : Mem 64 → Prop} {m : Mem 64} (hin0Len : 64 ≤ in0.length)
    (hin0Fit : in0.length ≤ 2 ^ 64) (hcertLen : 64 ≤ cert.length) (hcertFit : cert.length ≤ 2 ^ 64)
    (hm : (A ⋆ ((Rmid ⋆ bytes certPtr cert) ⋆ (((((bytes workPtr wsSt ⋆ Rws1) ⋆ Rws2) ⋆ Rws3) ⋆
    bytes in0Ptr in0) ⋆ F))) m) : (bytes in0Ptr (probHdrAt in0).toBytes ⋆ (bytes (in0Ptr + 64#64)
    (in0.drop 64) ⋆ (A ⋆ Rmid ⋆ bytes certPtr cert ⋆ bytes workPtr wsSt ⋆ Rws1 ⋆ Rws2 ⋆ Rws3 ⋆ F)))
    m ∧ (bytes certPtr (certHdrAt cert).toBytes ⋆ (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (A ⋆
    Rmid ⋆ bytes workPtr wsSt ⋆ Rws1 ⋆ Rws2 ⋆ Rws3 ⋆ bytes in0Ptr in0 ⋆ F))) m ∧ (bytes workPtr
    wsSt ⋆ (A ⋆ Rmid ⋆ bytes certPtr cert ⋆ Rws1 ⋆ Rws2 ⋆ Rws3 ⋆ bytes in0Ptr in0 ⋆ F)) m :=
  ⟨bytes_focus_probHdr hin0Len hin0Fit (by fperm hm),
    bytes_focus_certHdr hcertLen hcertFit (by fperm hm), (by fperm hm)⟩
public theorem lrat_mark_prem_mem_split {in0Ptr certPtr factPtr workPtr : BitVec 64} {in0 cert wsSt
    : List UInt8} {wsFact : List (BitVec 32)} {Cl V2t Mk Rmid Rsc Rmk F : Mem 64 → Prop} {m : Mem
    64} (hm : (Cl ⋆ (V2t ⋆ (Mk ⋆ ((Rmid ⋆ bytes certPtr cert) ⋆ (((((bytes workPtr wsSt ⋆ array (t
    := i32) factPtr wsFact) ⋆ Rsc) ⋆ Rmk) ⋆ bytes in0Ptr in0) ⋆ F))))) m) : (bytes certPtr cert ⋆
    (array (t := i32) factPtr wsFact ⋆ (Cl ⋆ V2t ⋆ Mk ⋆ Rmid ⋆ bytes workPtr wsSt ⋆ Rsc ⋆ Rmk ⋆
    bytes in0Ptr in0 ⋆ F))) m ∧ (Mk ⋆ (V2t ⋆ Cl ⋆ Rmid ⋆ bytes certPtr cert ⋆ bytes workPtr wsSt ⋆
    array (t := i32) factPtr wsFact ⋆ Rsc ⋆ Rmk ⋆ bytes in0Ptr in0 ⋆ F)) m ∧ (bytes in0Ptr in0 ⋆
    bytes certPtr cert ⋆ (array (t := i32) factPtr wsFact ⋆ Cl ⋆ V2t ⋆ Mk ⋆ Rmid ⋆ bytes workPtr
    wsSt ⋆ Rsc ⋆ Rmk ⋆ F)) m := ⟨(by fperm hm), (by fperm hm), (by fperm hm)⟩
public theorem lrat_hdr_carve_mem {scr certPtr workPtr in0Ptr : BitVec 64} {hdrWs : List (BitVec
    64)} {cert in0 wsSt : List UInt8} {R1 R2 R3 F : Mem 64 → Prop} {remScr : Nat} {mH : Mem 64}
    (hHdrL : hdrWs.length = 10) (hm : (array (t := i64) scr hdrWs ⋆ (bytes certPtr cert ⋆ region
    (scr + 80#64) (remScr - 80) ⋆ (((((bytes workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆
    F))) mH) : (region scr 80 ⋆ region (scr + 80#64) (remScr - 80) ⋆ bytes certPtr cert ⋆ (((((bytes
    workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆ F)) mH ∧ (bytes workPtr wsSt ⋆ (array (t :=
    i64) scr hdrWs ⋆ bytes certPtr cert ⋆ region (scr + 80#64) (remScr - 80) ⋆ R1 ⋆ R2 ⋆ R3 ⋆ bytes
    in0Ptr in0 ⋆ F)) mH ∧ (region (scr + 80#64) (remScr - 80) ⋆ (array (t := i64) scr hdrWs ⋆ bytes
    certPtr cert ⋆ (((((bytes workPtr wsSt ⋆ R1) ⋆ R2) ⋆ R3) ⋆ bytes in0Ptr in0) ⋆ F))) mH :=
  ⟨(by sep_frame hm using [lrat_arr64_reg (a := scr) hHdrL (by decide)]),
    (by fperm hm), (by fperm hm)⟩
public theorem lrat_init_v2t_to_lm_mem {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {V2t Out
    Reg Mk Cl Tail Hdr St Fct Scp Mrk F : Mem 64 → Prop} {m1 : Mem 64} (hm1 : (V2t ⋆ (Out ⋆ Reg ⋆ Mk
    ⋆ Cl ⋆ Tail ⋆ Hdr ⋆ bytes certPtr cert ⋆ (((((St ⋆ Fct) ⋆ Scp) ⋆ Mrk) ⋆ bytes in0Ptr in0) ⋆ F)))
    m1) : (V2t ⋆ (bytes certPtr cert ⋆ bytes in0Ptr in0 ⋆ (Mk ⋆ Out ⋆ Reg ⋆ Cl ⋆ Tail ⋆ Hdr ⋆ St ⋆
    Fct ⋆ Scp ⋆ Mrk ⋆ F))) m1 := by fperm hm1
public theorem lrat_clbuf_arith_bounds {scr markPtr clBuf swBv : BitVec 64} {mv totNodes clLen
    remScr : Nat} (hmarkPtr : markPtr = scr + 128#64 + BitVec.ofNat 64 (8 * ((mv + 2) / 2))) (hclBuf
    : clBuf = markPtr + BitVec.ofNat 64 (8 * totNodes)) (_hmvB : mv < dimacsBound) (htot32 :
    totNodes < 2 ^ 32) (hscrFit : scr.toNat + remScr < 2 ^ 64) (hswLe : swBv.toNat ≤ remScr)
    (hv2tNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 :
    Nat)).toNat = 8 * ((mv + 2) / 2)) (hmarkNat : (BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<<
    (OfNat.ofNat 3 : Nat)).toNat = 8 * totNodes) (hsubNat : ((BitVec.ofNat 64 mv + 2#64) >>>
    (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat)).toNat ≤ swBv.toNat - 128 → (swBv - 128#64 -
    (BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat)).toNat =
    swBv.toNat - 128 - 8 * ((mv + 2) / 2)) (hv2tLe : 8 * ((mv + 2) / 2) ≤ swBv.toNat - 128) (hmLt :
    8 * totNodes < swBv.toNat - 128 - 8 * ((mv + 2) / 2)) (hcl0L : clLen = (swBv.toNat - 128 - 8 *
    ((mv + 2) / 2) - 8 * totNodes) / 8) (hdiv8 : 8 * ((swBv.toNat - 128 - 8 * ((mv + 2) / 2) - 8 *
    totNodes) / 8) = swBv.toNat - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) : (scr + 128#64 +
    (BitVec.ofNat 64 mv + 2) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat) + BitVec.setWidth
    64 (BitVec.ofNat 32 totNodes) <<< (OfNat.ofNat 3 : Nat)) = clBuf ∧ ((swBv - 128 - (BitVec.ofNat
    64 mv + 2) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat) - BitVec.setWidth 64
    (BitVec.ofNat 32 totNodes) <<< (OfNat.ofNat 3 : Nat)) >>> (OfNat.ofNat 3 : Nat)).toNat = clLen ∧
    clBuf.toNat + 8 * clLen < 2 ^ 64 ∧ (scr + 80#64).toNat + 16 < 2 ^ 64 := by
  have _ := htot32; let v2tBv :=
    (BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat)
  let markBv := BitVec.setWidth 64 (BitVec.ofNat 32 totNodes) <<< (OfNat.ofNat 3 : Nat)
  have hsub1 := hsubNat (hv2tNat ▸ hv2tLe)
  have h128 : 128 ≤ swBv.toNat := Nat.le_of_lt (Nat.lt_of_sub_pos
    (Nat.lt_of_le_of_lt (Nat.zero_le _)
      (Nat.lt_of_sub_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hmLt))))
  have htotOff : 128 + 8 * ((mv + 2) / 2) + 8 * totNodes + 8 * clLen = swBv.toNat := by
    rw [hcl0L, hdiv8, Nat.add_assoc 128, Nat.sub_sub (swBv.toNat - 128), Nat.add_assoc 128,
      Nat.add_sub_of_le (Nat.add_comm _ _ ▸ Nat.add_le_of_le_sub hv2tLe (Nat.le_of_lt hmLt)),
      Nat.add_sub_of_le h128]
  refine ⟨by change scr + 128#64 + v2tBv + markBv = clBuf
             have hv : v2tBv = BitVec.ofNat 64 (8 * ((mv + 2) / 2)) := BitVec.eq_of_toNat_eq (by
               rw [hv2tNat, bv64_ofNat_toNat_of_lt (hv2tNat ▸ v2tBv.isLt)])
             have hm : markBv = BitVec.ofNat 64 (8 * totNodes) := BitVec.eq_of_toNat_eq (by
               rw [hmarkNat, bv64_ofNat_toNat_of_lt (hmarkNat ▸ markBv.isLt)])
             rw [hv, hm, ← hmarkPtr, ← hclBuf],
    by change ((swBv - 128#64 - v2tBv - markBv) >>> (3 : Nat)).toNat = clLen
       rw [bv64_shr3_nat_toNat, bv64_sub_toNat (by rw [hsub1, hmarkNat]; exact Nat.le_of_lt hmLt),
         hsub1, hmarkNat, hcl0L], ?_, ?_⟩
  · have hclPtr : clBuf = scr + BitVec.ofNat 64 (128 + 8 * ((mv + 2) / 2) + 8 * totNodes) := by
      rw [hclBuf, hmarkPtr, ptr_add_ofNat_assoc, ptr_add_ofNat_assoc, ← Nat.add_assoc]
    rw [hclPtr, ptr_add_toNat hscrFit (Nat.le_trans (htotOff ▸ Nat.le_add_right _ _) hswLe),
      Nat.add_assoc, htotOff]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hswLe _) hscrFit
  · have h96 : 80 + 16 ≤ remScr := Nat.le_trans (Nat.le_trans (by decide) h128) hswLe
    rw [ptr_add_toNat hscrFit (Nat.le_trans (by decide) h96), Nat.add_assoc]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h96 _) hscrFit
public theorem lrat_uncarve_mark_scratch {scr markPtr clBuf certPtr : BitVec 64} {cert : List UInt8}
    {Rfix : Mem 64 → Prop} {mv totNodes remScr swLen : Nat} {hdrWs outWs markWs clWs : List (BitVec
    64)} {v2tWs : List (BitVec 32)} {m' : Mem 64} (hm' : (array (t := i32) (scr + 128#64) v2tWs ⋆
    array (t := i64) markPtr markWs ⋆ array (t := i64) (scr + 80#64) outWs ⋆ region (scr + 96#64) 32
    ⋆ array (t := i64) clBuf clWs ⋆ region (scr + BitVec.ofNat 64 swLen) (remScr - swLen) ⋆ array (t
    := i64) scr hdrWs ⋆ bytes certPtr cert ⋆ Rfix) m') (hswLe : swLen ≤ remScr) (hswGe : 256 ≤
    swLen) (hscrFit : scr.toNat + remScr < 2 ^ 64) (hhL : hdrWs.length = 10) (hoL : outWs.length =
    2) (hvL : v2tWs.length = 2 * ((mv + 2) / 2)) (hmL : markWs.length = totNodes) (hcL : clWs.length
    = (swLen - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) / 8) (hmLe : 8 * ((mv + 2) / 2) + 8 *
    totNodes ≤ swLen - 128) (hdiv8 : 8 * ((swLen - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) / 8) =
    swLen - 128 - 8 * ((mv + 2) / 2) - 8 * totNodes) (hmp : markPtr = scr + 128#64 + BitVec.ofNat 64
    (8 * ((mv + 2) / 2))) (hcb : clBuf = markPtr + BitVec.ofNat 64 (8 * totNodes)) : (region scr
    remScr ⋆ (bytes certPtr cert ⋆ Rfix)) m' := by
  subst hmp hcb
  exact lrat_reassemble_mark_scratch hswLe hswGe hscrFit hhL hoL hvL hmL hcL hmLe hdiv8
    (by fperm hm')
public theorem lrat_wp_read_step_arg {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} (hRd32 :
    Γ.Has "cpc_rd_u32" cpcRdU32Spec) {certPtr stepPtr : BitVec 64} {cert : List UInt8} {s : StepRec}
    {stepOff pos : Nat} {R : Mem 64 → Prop} (k : Nat) (hk : k < 6) (hna6 : s.header.nArg.toNat = 6)
    (hargsSz : s.args.size = s.header.nArg.toNat) (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos))) (hstepBnd : stepOff
    + 4 * (pos + 4 + s.header.nPrem.toNat + s.header.nArg.toNat) ≤ cert.length) (hargsAt : ∀ (j :
    Nat) (hj : j < s.args.size), s.args[j]'hj = UInt32.ofNat (u32AtBytes cert (stepOff / 4 + pos + 4
    + s.header.nPrem.toNat + j))) (hmCert : (bytes certPtr cert ⋆ R) m) {aIdx : Arg Val i64} {cont :
    Tup Val [i32] → Expr Val Cont [i64]} (haIdx : aIdx.val.toNat = 4 + s.header.nPrem.toNat + k)
    (hcont : wp Γ Q X (cont ((s.args[k]'(hargsSz.symm ▸ hna6.symm ▸ hk)).toBitVec, ())) m) : wp Γ Q
    X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (Arg.var stepPtr, aIdx, ()) cont) m := by
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  have hkSz : k < s.args.size := hargsSz.symm ▸ hna6.symm ▸ hk
  have hsumEq : stepOff / 4 + pos + (4 + s.header.nPrem.toNat + k) =
      stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k := by rw [← Nat.add_assoc, ← Nat.add_assoc]
  refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, ?_, hmCert, ?_⟩
  · rw [haIdx, hsumEq, show 4 * (stepOff / 4 + pos + 4 + s.header.nPrem.toNat + k) + 4 =
      4 * (stepOff / 4) + 4 * (pos + 4 + s.header.nPrem.toNat + (k + 1)) by
        simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]]
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_div_le stepOff 4)
      (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (hna6.symm ▸ hk) _))) hstepBnd
  · dsimp only
    rwa [show BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + aIdx.val.toNat)) =
      (s.args[k]'hkSz).toBitVec by rw [hargsAt k hkSz, haIdx, hsumEq]; rfl]
public theorem lrat_clamp_sw_props {workLen : BitVec 64} {scrOff remScr : Nat} (hrem : remScr =
    workLen.toNat - scrOff) (hscrLe : scrOff ≤ workLen.toNat) (_hl64 : workLen.toNat < 2 ^ 64) : let
    rawSw := ((workLen - BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<< (OfNat.ofNat 3 :
    Nat); rawSw.toNat = (remScr / 8) * 8 ∧ ((0x40000000#64 : BitVec 64).ult rawSw = true →
    0x40000000 ≤ remScr ∧ (0x40000000#64 : BitVec 64).toNat ≤ 0x40000000 ∧ (0x40000000#64 : BitVec
    64).toNat % 8 = 0) ∧ ((0x40000000#64 : BitVec 64).ult rawSw = false → rawSw.toNat ≤ remScr ∧
    rawSw.toNat ≤ 0x40000000 ∧ rawSw.toNat % 8 = 0) := by
  dsimp only; have hscrLt : scrOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrLe workLen.isLt
  have hsub : (workLen - BitVec.ofNat 64 scrOff).toNat = remScr := by
    rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hscrLt]; exact hscrLe),
      bv64_ofNat_toNat_of_lt hscrLt, hrem]
  have hleR : (remScr / 8) * 8 ≤ remScr := Nat.div_mul_le_self remScr 8
  have hraw : (((workLen - BitVec.ofNat 64 scrOff) >>> (OfNat.ofNat 3 : Nat)) <<<
      (OfNat.ofNat 3 : Nat)).toNat = (remScr / 8) * 8 := by
    rw [bv64_shl3_nat_toNat, bv64_shr3_nat_toNat, hsub, Nat.mul_comm, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt hleR (hrem ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt))]
  exact ⟨hraw, fun ht => ⟨Nat.le_trans (Nat.le_of_lt (cpc_bv_ult_true ht)) (hraw ▸ hleR),
      by decide, by decide⟩,
    fun hf => ⟨hraw ▸ hleR, cpc_bv_ult_false hf, hraw ▸ Nat.mul_mod_left _ 8⟩⟩
public theorem lrat_v2t_le {swBv : BitVec 64} {mv : Nat} (hsw128 : (swBv - 128#64).toNat =
    swBv.toNat - 128) (hv2tNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<<
    (OfNat.ofNat 3 : Nat)).toNat = 8 * ((mv + 2) / 2)) (h1 : (swBv - 128#64).ult (((BitVec.ofNat 64
    mv + 2#64) >>> (OfNat.ofNat 1 : Nat)) <<< (OfNat.ofNat 3 : Nat)) = false) : 8 * ((mv + 2) / 2) ≤
    swBv.toNat - 128 := by have h := cpc_bv_ult_false h1; rwa [hsw128, hv2tNat] at h
public theorem lrat_mark_lt {swBv : BitVec 64} {mv totN : Nat} (hv2tNat : ((BitVec.ofNat 64 mv +
    2#64) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * ((mv + 2) / 2)) (hmarkNat
    : (BitVec.setWidth 64 (BitVec.ofNat 32 totN) <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * totN)
    (hsubNat : ((BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1 : Nat) <<< (OfNat.ofNat 3 :
    Nat)).toNat ≤ swBv.toNat - 128 → (swBv - 128#64 - (BitVec.ofNat 64 mv + 2#64) >>> (OfNat.ofNat 1
    : Nat) <<< (OfNat.ofNat 3 : Nat)).toNat = swBv.toNat - 128 - 8 * ((mv + 2) / 2)) (hv2tLe : 8 *
    ((mv + 2) / 2) ≤ swBv.toNat - 128) (h2 : ((swBv - 128#64) - (((BitVec.ofNat 64 mv + 2#64) >>>
    (OfNat.ofNat 1 : Nat)) <<< (OfNat.ofNat 3 : Nat))).ule (BitVec.setWidth 64 (BitVec.ofNat 32
    totN) <<< (OfNat.ofNat 3 : Nat)) = false) : 8 * totN < (swBv.toNat - 128) - 8 * ((mv + 2) / 2)
    := by have h := cpc_bv_ule_false h2; rwa [hsubNat (hv2tNat ▸ hv2tLe), hmarkNat] at h
#assert_std3 lrat_wp_load_array_u64
#assert_std3 lrat_wp_store_array_u32_loc
#assert_std3 lrat_pack_lo32_lo
#assert_std3 lrat_pack_lo32_hi
#assert_std3 lrat_pack_hi32_lo
#assert_std3 lrat_pack_hi32_hi
#assert_std3 lrat_bitvec_and1_cases
#assert_std3 lrat_parseClause_lit_bounds
#assert_std3 lrat_node_addr_eq
#assert_std3 lrat_pool_base_eq
#assert_std3 lrat_opAr_decode_of_raw
#assert_std3 lrat_subUnwrapNot?_of_rec
#assert_std3 lrat_varToTidMap_init
#assert_std3 lrat_varToTidMap_step
#assert_std3 lrat_markStamp_zero
#assert_std3 lrat_markStamp_next_clause
#assert_std3 lrat_markStamp_step_none
#assert_std3 lrat_markStamp_step_hit
#assert_std3 lrat_dagLitInClause_of_posMark
#assert_std3 lrat_dagLitInClause_of_negMark
#assert_std3 lrat_carve_mark_scratch
#assert_std3 lrat_reassemble_mark_scratch
#assert_std3 lrat_wp_store_array_u64
#assert_std3 lrat_wp_load_array_u32_loc
#assert_std3 lrat_decodeLitMap?_of_bound
#assert_std3 lrat_nodeRec?_some_of_lt
#assert_std3 lrat_wp_call_pool_elem
#assert_std3 lrat_wp_litmap_loop
#assert_std3 cpc_lrat_is_ws_wp
#assert_std3 cpc_lrat_skip_ws_comments_wp
#assert_std3 cpc_lrat_parse_nat_wp
#assert_std3 cpc_lrat_parse_clause_wp
#assert_std3 cpc_lrat_lit_in_clause_wp
end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
