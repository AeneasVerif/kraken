/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfCore
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation

/-!
# Unbudgeted OOM WP Proofs for `arf_bi_shl` & `arf_bi_shr_rnd` (`Proofs/ArbArfOomShift.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arf_bi_shl` and `arf_bi_shr_rnd` under their unbudgeted `st.Wf`-only OOM contracts
(`arfBiShlOomSpec`, `arfBiShrRndOomSpec`) over `biPackLimbsOomSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

/-! ## Private `Nat`/`Int`/`BitVec 64` Micro-Kit & `BiPool` Shift Helpers -/

private theorem oom_lt_pow64_le {n : Nat} (h : n ≤ biMaxLimbs) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h (by decide)
private theorem oom_lt_pow64_lt {n : Nat} (h : n < biMaxLimbs) : n < 2 ^ 64 :=
  oom_lt_pow64_le (Nat.le_of_lt h)
private theorem oom_lt_pow64_2mul1 {n : Nat} (h : n < biMaxLimbs) : 2 * n + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_of_lt h))) (by decide)
private theorem oom_lt_pow64_add {a b : Nat} (ha : a < biMaxLimbs) (hb : b ≤ biMaxLimbs) :
    a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add_of_lt_of_le ha hb) (by decide)
private theorem oom_sub_dec {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem oom_add_lt_of_lt_sub {a b c : Nat} (hc : c ≤ b) (h : a < b - c) : c + a < b := by
  have h1 := Nat.add_lt_add_left h c; rwa [Nat.add_sub_of_le hc] at h1
private theorem oom_mod2_one {n : Nat} (h : n % 2 ≠ 0) : n % 2 = 1 := by
  have hlt := Nat.mod_lt n (by decide : 0 < 2)
  cases h0 : n % 2 with
  | zero => exact absurd h0 h
  | succ k => cases k with
    | zero => rfl
    | succ k' =>
      rw [h0] at hlt
      exact absurd hlt (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))
private theorem oom_64_div_of_mod0 {n : Nat} (h : n % 64 = 0) : 64 * (n / 64) = n := by
  have hd := Nat.div_add_mod n 64; rwa [h, Nat.add_zero] at hd
private theorem oom_int_neg_natAbs {z : Int} (h : z < 0) : -(z.natAbs : Int) = z := by
  cases z with
  | ofNat n => exact absurd h (Int.not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => rfl
private theorem oom_int_nonneg_natAbs {z : Int} (h : ¬ z < 0) : (z.natAbs : Int) = z := by
  cases z with
  | ofNat _ => rfl
  | negSucc n => exact absurd (Int.negSucc_lt_zero n) h
private theorem oom_bv64_add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem oom_bv64_add1_le {x : BitVec 64} {n : Nat} (hx : x.toNat < n)
    (hn : n ≤ biMaxLimbs) : (x + 1#64).toNat = x.toNat + 1 :=
  oom_bv64_add_toNat (Nat.lt_of_le_of_lt hx (oom_lt_pow64_le hn))
private theorem oom_bv64_sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
private theorem oom_shl_shift_lt {na sh : Nat} (h : arfShlLimbs na sh ≤ biMaxLimbs) :
    sh < 64 * (biMaxLimbs + 1) := by
  have h1 : sh / 64 ≤ biMaxLimbs := by
    unfold arfShlLimbs at h
    exact Nat.le_trans (Nat.le_add_left _ na) (Nat.le_trans (Nat.le_add_right _ _) h)
  have h2 := Nat.add_lt_add_left (Nat.mod_lt sh (by decide : 0 < 64)) (64 * (sh / 64))
  rw [Nat.div_add_mod sh 64] at h2
  have h3 : 64 * (sh / 64) + 64 ≤ 64 * (biMaxLimbs + 1) := by
    rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 64 h1) 64
  exact Nat.lt_of_lt_of_le h2 h3
private theorem oom_shl_step_eq {a b c d e f : Nat} (h1 : a + b = c) (h2 : d + e = f + b) :
    (a + d) + e = c + f := by rw [Nat.add_assoc, h2, Nat.add_comm f b, ← Nat.add_assoc, h1]
private theorem oom_shr_step_eq {a b c d e f g : Nat} (h1 : a + b = c + d) (h2 : e + d = f + g) :
    a + e + b = c + f + g := by
  rw [Nat.add_right_comm a e b, h1, Nat.add_assoc, Nat.add_comm d e, h2, Nat.add_assoc]
private theorem oom_inc_step_eq {a b p e f g : Nat} (h1 : a + p = b + 1) (h2 : e + f = g + p) :
    a + e + f = b + g + 1 := by
  rw [Nat.add_assoc, h2, Nat.add_comm g p, ← Nat.add_assoc, h1, Nat.add_right_comm]
private theorem oom_two_mul_add1_eq (na : Nat) : na + (na + 1) = 2 * na + 1 := by
  rw [← Nat.add_assoc, Nat.two_mul]
private theorem oom_add_lt_sub_cancel {a b : Nat} (h : a ≤ b) : ¬ a + (b - a) < b := by
  rw [Nat.add_sub_of_le h]; exact Nat.lt_irrefl b
private theorem oom_lt_of_le_pred {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem oom_lt_pow64_sub1 {n : Nat} (h : n < 2 ^ 64) (hne : n ≠ 2 ^ 64 - 1) :
    n + 1 < 2 ^ 64 :=
  Nat.lt_of_le_of_ne h (fun h1 => hne (by rw [← h1, Nat.add_sub_cancel]))
private theorem oom_le_of_add_le_left {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem oom_le_of_2mul1 {a b : Nat} (h : 2 * a + 1 ≤ b) : a ≤ b :=
  Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left a (by decide)) (Nat.le_succ _)) h
private theorem oom_sub_le_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le' h
private theorem oom_lt_add1_of_lt {a b : Nat} (h : a < b) : a < b + 1 := Nat.lt_succ_of_lt h
private theorem oom_le_add1_of_le {a b : Nat} (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h
private theorem oom_2mul_le_2mul1 (a : Nat) : 2 * a ≤ 2 * a + 1 := Nat.le_succ _
private theorem oom_sub_lt_self_of_lt {a b : Nat} (h : a < b) : b - 1 < b :=
  Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) Nat.zero_lt_one
private theorem oom_bipool_load_scratch_ptr {pool : BitVec 64} {st : PoolState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 24#64) = some st.scratchPtr := by
  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)

private theorem oom_bipool_load_scratch_cap {pool : BitVec 64} {st : PoolState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BiPool.At pool st ⋆ R) m) :
    loadVal m i64 (pool + 32#64) = some (BitVec.ofNat 64 st.scratch.length) := by
  unfold BiPool.At BiPool.LimbsAt at hm; exact loadVal_cell64 (fperm% hm)

private theorem oom_bv64_mul8 (k : Nat) : BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem oom_bipool_rejoin3 {pool : BitVec 64} {st st' : PoolState}
    {srcXs dstF : List (BitVec 64)} {na n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (hwf' : st'.Wf) (hExt' : st.Extends st')
    (hsrcL : srcXs.length = na) (hdstL : dstF.length = n2) (hfit : na + n2 ≤ st.scratch.length)
    (hm : (BiPool.LimbsAt pool st' ⋆ array64 st.scratchPtr srcXs ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 na * 8#64) dstF ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + n2)))
        (st.scratch.drop (na + n2)) ⋆ R) m) :
    let stFin : PoolState := { st' with scratch := srcXs ++ dstF ++ st.scratch.drop (na + n2) }
    stFin.Wf ∧ st.Extends stFin ∧
    (∀ h z, BigInt.Denotes st' h z → BigInt.Denotes stFin h z) ∧
    (BiPool.At pool stFin ⋆ R) m := by
  let scrNew := srcXs ++ dstF ++ st.scratch.drop (na + n2)
  have hscrNewL : scrNew.length = st.scratch.length := by
    simp only [scrNew, List.length_append, List.length_drop, hsrcL, hdstL]
    exact Nat.add_sub_of_le hfit
  let stFin : PoolState := { st' with scratch := scrNew }
  have hwfFin : stFin.Wf := ⟨hwf'.1, hwf'.2.1, by simp [stFin, hscrNewL]; exact hwf.2.2⟩
  have hExtFin : st.Extends stFin :=
    ⟨hExt'.1, hExt'.2.1, hExt'.2.2.1, by simp [stFin, hscrNewL],
      hExt'.2.2.2.2.1, hExt'.2.2.2.2.2⟩
  have hLimbsEq : BiPool.LimbsAt pool stFin = BiPool.LimbsAt pool st' := by
    unfold BiPool.LimbsAt
    have hlenEq : stFin.scratch.length = st'.scratch.length := by
      simp [stFin, hscrNewL, hExt'.2.2.2.1]
    simp only [stFin, hlenEq]
  have hmFull : (BiPool.At pool stFin ⋆ R) m := by
    unfold BiPool.At; rw [hLimbsEq]
    have hjoin := array64_join3 st.scratchPtr srcXs dstF
      (st.scratch.drop (na + n2)) na n2 hsrcL hdstL
    have hsptr : stFin.scratchPtr = st.scratchPtr := hExt'.2.1
    rw [hsptr]; change (BiPool.LimbsAt pool st' ⋆ array64 st.scratchPtr scrNew ⋆ R) m
    rw [← hjoin, ← oom_bv64_mul8]; fperm hm
  exact ⟨hwfFin, hExtFin, fun _ _ hd => hd, hmFull⟩

private theorem oom_wp_let_sub64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs} :
    wp Γ Q X (.let_ { sig := [i64, i64], code := OpCode.sub i64, args := (a, b, ()) } k) m ↔
      wp Γ Q X (k (a.val - b.val, ())) m := by
  rw [wp_let_sub_eq]; rfl

private theorem oom_ptr_mul8_imm (p i : BitVec 64) :
    p + i * 8 = p + BitVec.ofNat 64 (8 * i.toNat) :=
  Ext.bv64_ptr_add_mul8 p i

private abbrev ShrOomFrame (pool : BitVec 64) (st : PoolState) (srcXs dstXs : List (BitVec 64))
    (na : Nat) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 na * 8#64) dstXs ⋆
    array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 1)))
      (st.scratch.drop (2 * na + 1)) ⋆ R

private theorem oom_shr_negBv_eq {z : Int} (hnaMax : biLimbs z < biMaxLimbs) :
    (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1) =
      if z < 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.and_one_is_mod]
  by_cases hzn : z < 0 <;> simp only [hzn, ↓reduceIte]
  · rw [Nat.mod_eq_of_lt (oom_lt_pow64_2mul1 hnaMax)]
    change (2 * biLimbs z + 1) % 2 = 1
    rw [Nat.mul_add_mod_self_left]
  · rw [Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_succ _) (oom_lt_pow64_2mul1 hnaMax))]
    change (2 * biLimbs z) % 2 = 0
    exact Nat.mul_mod_right 2 _

private theorem oom_and1_zero_or_one (x : BitVec 64) :
    (x &&& 1) = 0#64 ∨ (x &&& 1) = 1#64 := by
  have hm : (x &&& 1).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  by_cases h0 : x.toNat % 2 = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq (hm.trans h0))
  · exact Or.inr (BitVec.eq_of_toNat_eq (hm.trans (oom_mod2_one h0)))

private theorem oom_shr_add1_toNat {x : BitVec 64} {n : Nat}
    (hx : x.toNat < n) (hn : n < biMaxLimbs) : (x + 1#64).toNat = x.toNat + 1 :=
  oom_bv64_add1_le hx (Nat.le_of_lt hn)

private theorem oom_shr_below_zero {srcXs : List (BitVec 64)} {i : Nat}
    (hi : i < srcXs.length) (hz : srcXs[i] = 0#64) :
    (∃ j < i + 1, srcXs[j]! ≠ 0#64) ↔ (∃ j < i, srcXs[j]! ≠ 0#64) := by
  constructor
  · rintro ⟨j, hj, hne⟩
    by_cases hjeq : j = i
    · subst hjeq; rw [getElem!_pos srcXs j hi] at hne; exact absurd hz hne
    · exact ⟨j, oom_lt_of_le_pred hj hjeq, hne⟩
  · rintro ⟨j, hj, hne⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hne⟩

private theorem oom_shr_bs0_step {srcXs dXs : List (BitVec 64)} {ws na j : Nat}
    (hsrcL : srcXs.length = na) (hdL : na + 1 ≤ dXs.length) (hws : ws < na)
    (hj : j < na - ws) (hdEq : dXs.take j = (srcXs.drop ws).take j) :
    (dXs.set j (srcXs[ws + j]'(hsrcL ▸ oom_add_lt_of_lt_sub (Nat.le_of_lt hws) hj))).take (j + 1) =
      (srcXs.drop ws).take (j + 1) := by
  have hjD : j < dXs.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj (Nat.sub_le na ws))
    (Nat.le_trans (Nat.le_succ na) hdL)
  rw [list_take_succ_append (by rw [List.length_set]; exact hjD),
    list_take_succ_append (by rw [List.length_drop, hsrcL]; exact hj)]
  simp [List.take_set_of_le (Nat.le_refl j), hdEq]

private theorem oom_shr_bs_pos_step {srcXs dXs : List (BitVec 64)} {ws na j bs : Nat}
    (hsrcL : srcXs.length = na) (hdL : na + 1 ≤ dXs.length) (hws : ws < na)
    (hj : j < na - ws) (hbs1 : 1 ≤ bs) (hbs63 : bs < 64)
    (hdInv : limbsVal (dXs.take j) * 2 ^ bs + (srcXs[ws]'(hsrcL ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take j) +
        2 ^ (64 * j) *
          (if h : ws + j < na then (srcXs[ws + j]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0)) :
    let loW := srcXs[ws + j]'(hsrcL ▸ oom_add_lt_of_lt_sub (Nat.le_of_lt hws) hj)
    let hiW := if h : ws + j + 1 < na then srcXs[ws + j + 1]'(hsrcL ▸ h) else 0#64
    let wOut := (loW >>> (bs % 64)) ||| (hiW <<< ((64 - bs) % 64))
    limbsVal ((dXs.set j wOut).take (j + 1)) * 2 ^ bs + (srcXs[ws]'(hsrcL ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take (j + 1)) +
        2 ^ (64 * (j + 1)) *
          (if h : ws + (j + 1) < na then
            (srcXs[ws + (j + 1)]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0) := by
  dsimp only
  have hwsjLt : ws + j < na := oom_add_lt_of_lt_sub (Nat.le_of_lt hws) hj
  have hjD : j < dXs.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj (Nat.sub_le na ws))
    (Nat.le_trans (Nat.le_succ na) hdL)
  let loW := srcXs[ws + j]'(hsrcL ▸ hwsjLt)
  let hiW := if h : ws + j + 1 < na then srcXs[ws + j + 1]'(hsrcL ▸ h) else 0#64
  let wOut := (loW >>> (bs % 64)) ||| (hiW <<< ((64 - bs) % 64))
  have hcomb := bv64_shr_combine_mul (loW := loW) (hiW := hiW) hbs1 hbs63
  have hhiMod : hiW.toNat % 2 ^ bs =
      if h : ws + (j + 1) < na then (srcXs[ws + (j + 1)]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0 := by
    dsimp only [hiW]; rw [Nat.add_assoc]
    by_cases h : ws + (j + 1) < na <;> simp [h]
  rw [list_take_succ_append (by rw [List.length_set]; exact hjD)]
  simp only [List.take_set_of_le (Nat.le_refl j), List.getElem_set_self, limbsVal_snoc,
    limbsVal_take_succ (xs := srcXs.drop ws) (by rw [List.length_drop, hsrcL]; exact hj),
    List.getElem_drop]
  rw [List.length_take_of_le (Nat.le_of_lt hjD)]
  simp only [hwsjLt, ↓reduceDIte] at hdInv
  rw [Nat.add_mul, Nat.mul_assoc, ← hhiMod]
  have hpow : 2 ^ (64 * (j + 1)) = 2 ^ (64 * j) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
  rw [hpow, Nat.mul_assoc]
  have hmul := congrArg (2 ^ (64 * j) * ·) hcomb
  rw [Nat.mul_add, Nat.mul_add] at hmul
  dsimp only [wOut, loW, hiW] at hmul ⊢
  exact oom_shr_step_eq hdInv hmul

private theorem oom_shr_inv_cast {srcXs dXs : List (BitVec 64)} {ws na bs j1 j2 : Nat}
    (hsrcL : srcXs.length = na) (hws : ws < na) (h : j1 = j2)
    (hinv : limbsVal (dXs.take j1) * 2 ^ bs + (srcXs[ws]'(hsrcL ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take j1) + 2 ^ (64 * j1) *
        (if h : ws + j1 < na then (srcXs[ws + j1]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0)) :
    limbsVal (dXs.take j2) * 2 ^ bs + (srcXs[ws]'(hsrcL ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take j2) + 2 ^ (64 * j2) *
        (if h : ws + j2 < na then (srcXs[ws + j2]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0) := by
  subst h; exact hinv

private theorem oom_shr_bs_pos_finish {srcXs dXs : List (BitVec 64)} {ws na bs zAbs : Nat}
    (hsrcL : srcXs.length = na) (hws : ws < na) (_hbs1 : 1 ≤ bs)
    (hsrcVal : limbsVal (srcXs.take na) = zAbs)
    (hdInv : limbsVal (dXs.take (na - ws)) * 2 ^ bs + (srcXs[ws]'(hsrcL ▸ hws)).toNat % 2 ^ bs =
      limbsVal ((srcXs.drop ws).take (na - ws)) +
        2 ^ (64 * (na - ws)) *
          (if h : ws + (na - ws) < na then
            (srcXs[ws + (na - ws)]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0)) :
    limbsVal (dXs.take (na - ws)) = zAbs / 2 ^ (64 * ws + bs) := by
  have hnotLt : ¬ ws + (na - ws) < na := oom_add_lt_sub_cancel (Nat.le_of_lt hws)
  simp only [hnotLt, ↓reduceDIte, Nat.mul_zero, Nat.add_zero] at hdInv
  have hmLt : (srcXs[ws]'(hsrcL ▸ hws)).toNat % 2 ^ bs < 2 ^ bs := Nat.mod_lt _ (Nat.two_pow_pos bs)
  have hdiv1 : limbsVal (dXs.take (na - ws)) =
      limbsVal ((srcXs.drop ws).take (na - ws)) / 2 ^ bs := by
    rw [← hdInv, Nat.mul_comm _ (2 ^ bs), Nat.mul_add_div (Nat.two_pow_pos bs),
      Nat.div_eq_of_lt hmLt, Nat.add_zero]
  rw [hdiv1, limbsVal_shr_bs0 hws (Nat.le_of_eq hsrcL.symm), hsrcVal, Nat.div_div_eq_div_mul,
    ← Nat.pow_add]

private theorem oom_shr_qodd_iff {dstXs : List (BitVec 64)} {nq qv : Nat}
    (hnqPos : 0 < nq) (hdstL : nq ≤ dstXs.length) (hdstVal : limbsVal (dstXs.take nq) = qv) :
    ((dstXs[0]'(Nat.lt_of_lt_of_le hnqPos hdstL) &&& 1#64) ≠ 0#64) ↔ qv % 2 = 1 := by
  have h0lt : 0 < dstXs.length := Nat.lt_of_lt_of_le hnqPos hdstL
  have hbit0 : (dstXs[0]'h0lt &&& 1#64).toNat = qv % 2 := by
    rw [← hdstVal, BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.and_one_is_mod]
    have hcons : dstXs.take nq = dstXs[0]'h0lt :: (dstXs.drop 1).take (nq - 1) := by
      rcases dstXs with _ | ⟨d0, ds⟩
      · exact absurd h0lt (Nat.not_lt_zero _)
      · conv => lhs; rw [← Nat.sub_add_cancel hnqPos]
        rw [List.take_succ_cons]; simp
    rw [hcons, limbsVal_cons, show 2 ^ 64 = 2 * 2 ^ 63 by decide,
      Nat.mul_assoc, Nat.add_mul_mod_self_left]
  constructor
  · intro hne
    have h1 : (dstXs[0]'h0lt &&& 1#64).toNat ≠ 0 := fun h0 =>
      hne (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [hbit0] at h1; exact oom_mod2_one h1
  · intro h1 h0; have := congrArg BitVec.toNat h0
    rw [hbit0, h1] at this; exact absurd this (by decide)

private theorem oom_shr_inc_step_inv {dXs dstXs : List (BitVec 64)} {i nq : Nat}
    (hi : i < nq) (hdL : nq ≤ dXs.length) (hdstL : nq ≤ dstXs.length)
    (hdDrop : dXs.drop i = dstXs.drop i)
    (hdInv : limbsVal (dXs.take i) + 2 ^ (64 * i) * 1 = limbsVal (dstXs.take i) + 1) :
    let w := dXs[i]'(Nat.lt_of_lt_of_le hi hdL) + 1#64
    let c' : BitVec 64 := if w = 0#64 then 1#64 else 0#64
    (dXs.set i w).drop (i + 1) = dstXs.drop (i + 1) ∧
    limbsVal ((dXs.set i w).take (i + 1)) + 2 ^ (64 * (i + 1)) * c'.toNat =
      limbsVal (dstXs.take (i + 1)) + 1 := by
  dsimp only
  have hid : i < dXs.length := Nat.lt_of_lt_of_le hi hdL
  have hidst : i < dstXs.length := Nat.lt_of_lt_of_le hi hdstL
  let w := dXs[i]'hid + 1#64
  have hstep : w.toNat + 2 ^ 64 * (if w = 0#64 then 1 else 0) = (dXs[i]'hid).toNat + 1 := by
    have hlt := (dXs[i]'hid).isLt
    by_cases hmax : (dXs[i]'hid).toNat = 2 ^ 64 - 1
    · have hw0 : w = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hmax, show (1#64 : BitVec 64).toNat = 1 from rfl]; decide
      simp [hw0, hmax]
    · have hadd : w.toNat = (dXs[i]'hid).toNat + 1 :=
        oom_bv64_add_toNat (oom_lt_pow64_sub1 hlt hmax)
      have hwNe : w ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [hadd] at this; simp at this
      simp [hwNe, hadd]
  have hdEq : dXs[i]'hid = dstXs[i]'hidst := by
    have h1 : (dXs.drop i)[0]? = (dstXs.drop i)[0]? := by rw [hdDrop]
    simp only [List.getElem?_drop, Nat.add_zero] at h1
    rw [List.getElem?_eq_getElem hid, List.getElem?_eq_getElem hidst] at h1
    exact Option.some.inj h1
  constructor
  · rw [List.drop_set_of_lt (Nat.lt_succ_self i)]
    have h2 : dXs.drop (i + 1) = (dXs.drop i).drop 1 := by rw [List.drop_drop]
    have h3 : dstXs.drop (i + 1) = (dstXs.drop i).drop 1 := by rw [List.drop_drop]
    rw [h2, h3, hdDrop]
  · rw [list_take_succ_append (by rw [List.length_set]; exact hid)]
    simp only [List.take_set_of_le (Nat.le_refl i), List.getElem_set_self, limbsVal_snoc,
      limbsVal_take_succ hidst]
    rw [List.length_take_of_le (Nat.le_of_lt hid)]
    have hcN : (if w = 0#64 then (1#64 : BitVec 64) else 0#64).toNat =
        if w = 0#64 then 1 else 0 := by split <;> rfl
    rw [Nat.mul_one] at hdInv; rw [hcN]
    have hpow : 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
    rw [hpow, Nat.mul_assoc]
    have hmul := congrArg (2 ^ (64 * i) * ·) hstep
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hmul
    conv at hmul => rhs; lhs; arg 2; arg 1; rw [hdEq]
    dsimp only [w] at hmul ⊢
    exact oom_inc_step_eq hdInv hmul

private theorem oom_shr_inc_carry {dXs dstXs : List (BitVec 64)} {nq qv : Nat}
    (hdL : nq + 1 ≤ dXs.length) (hdstVal : limbsVal (dstXs.take nq) = qv)
    (hdInv : limbsVal (dXs.take nq) + 2 ^ (64 * nq) * 1 = limbsVal (dstXs.take nq) + 1) :
    limbsVal ((dXs.set nq 1#64).take (nq + 1)) = qv + 1 := by
  have hlt : nq < dXs.length := Nat.lt_of_succ_le hdL
  rw [list_take_succ_append (by rw [List.length_set]; exact hlt)]
  simp only [List.take_set_of_le (Nat.le_refl nq), List.getElem_set_self, limbsVal_snoc,
    show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [List.length_take_of_le (Nat.le_of_lt hlt), hdInv, hdstVal]

private theorem oom_shr_inc_nocarry {dXs dstXs : List (BitVec 64)} {i nq qv : Nat}
    (hi : i ≤ nq) (hdL : nq ≤ dXs.length) (hdstL : nq ≤ dstXs.length)
    (hdDrop : dXs.drop i = dstXs.drop i) (hdstVal : limbsVal (dstXs.take nq) = qv)
    (hdInv : limbsVal (dXs.take i) = limbsVal (dstXs.take i) + 1) :
    limbsVal (dXs.take nq) = qv + 1 := by
  have hsp : dXs.take nq = dXs.take i ++ (dXs.drop i).take (nq - i) := by
    have h1 := (List.take_append_drop i (dXs.take nq)).symm
    rwa [List.take_take, Nat.min_eq_left hi, List.drop_take] at h1
  have hsp0 : dstXs.take nq = dstXs.take i ++ (dstXs.drop i).take (nq - i) := by
    have h1 := (List.take_append_drop i (dstXs.take nq)).symm
    rwa [List.take_take, Nat.min_eq_left hi, List.drop_take] at h1
  rw [hsp, limbsVal_append, List.length_take_of_le (Nat.le_trans hi hdL), hdDrop, hdInv,
    ← hdstVal, hsp0, limbsVal_append, List.length_take_of_le (Nat.le_trans hi hdstL),
    Nat.add_right_comm]

private theorem oom_shr_unpack_split {pool : BitVec 64} {st : PoolState} {na : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hscrFits : 2 * na + 1 ≤ st.scratch.length)
    (hm : (BiPool.At pool st ⋆ R) m) :
    (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
      array64 st.scratchPtr (st.scratch.take na) ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) ((st.scratch.drop na).take (na + 1)) ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 1)))
         (st.scratch.drop (2 * na + 1)) ⋆ R)) m := by
  unfold BiPool.At BiPool.LimbsAt at hm
  rw [array64_split3 st.scratchPtr st.scratch na (na + 1) (oom_two_mul_add1_eq na ▸ hscrFits),
    oom_two_mul_add1_eq na] at hm
  fperm hm

private theorem oom_shr_setup_arith {st : PoolState} {shift : BitVec 64} {z : Int}
    (hwf : st.Wf) (hzNe : z ≠ 0) (hshPos : 1 ≤ shift.toNat) (hnaMax : biLimbs z < biMaxLimbs) :
    1 ≤ biLimbs z ∧ (BitVec.ofNat 64 (biLimbs z)).toNat = biLimbs z ∧
    BitVec.ofNat 64 (biLimbs z) ≠ 0#64 ∧
    (2 * BitVec.ofNat 64 (biLimbs z) + 1).toNat = 2 * biLimbs z + 1 ∧
    (BitVec.ofNat 64 st.scratch.length).toNat = st.scratch.length ∧
    ((shift - 1) >>> (6 : Nat)).toNat = (shift.toNat - 1) / 64 ∧
    ((shift - 1) &&& 63).toNat = (shift.toNat - 1) % 64 ∧
    (shift >>> (6 : Nat)).toNat = shift.toNat / 64 ∧
    (shift &&& 63).toNat = shift.toNat % 64 := by
  have hnaPos : 1 ≤ biLimbs z := by unfold biLimbs limbLenNat; simp [Int.natAbs_ne_zero.mpr hzNe]
  have hnaN : (BitVec.ofNat 64 (biLimbs z)).toNat = biLimbs z := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (oom_lt_pow64_lt hnaMax)]
  have hhidxN : (shift - 1).toNat = shift.toNat - 1 := oom_bv64_sub_toNat hshPos
  refine ⟨hnaPos, hnaN, fun h => by
      have := congrArg BitVec.toNat h; rw [hnaN] at this
      exact Nat.ne_of_gt hnaPos this, by
      have h2m : 2 * biLimbs z < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_succ _) (oom_lt_pow64_2mul1 hnaMax)
      rw [BitVec.toNat_add, BitVec.toNat_mul, hnaN, show (2 : BitVec 64).toNat = 2 from rfl,
        show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h2m,
        Nat.mod_eq_of_lt (oom_lt_pow64_2mul1 hnaMax)],
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hwf.2.2 (by decide))],
    by rw [bv64_shr_toNat_eq, hhidxN],
    by rw [BitVec.toNat_and, hhidxN, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
         Nat.and_two_pow_sub_one_eq_mod],
    bv64_shr_toNat_eq shift 6,
    by rw [BitVec.toNat_and, show (63 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
         Nat.and_two_pow_sub_one_eq_mod]⟩

private theorem oom_shr_pack_tail {Γ : Env} {Q : Post [i64, i64]} {X : XPost}
    {pool : BitVec 64} {st : PoolState} {z : Int} {shift rnd remNz negBv nqF : BitVec 64}
    {srcXs dstF : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {hbB bhB remB incB : Bool}
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec)
    (hwf : st.Wf) (hzNe : z ≠ 0) (hshPos : 1 ≤ shift.toNat)
    (hscrFits : 2 * biLimbs z + 1 ≤ st.scratch.length)
    (hsrcL : srcXs.length = biLimbs z) (hdstFL : dstF.length = biLimbs z + 1)
    (hnqFLe : nqF.toNat ≤ biLimbs z + 1)
    (hnegEq : negBv = if z < 0 then 1#64 else 0#64)
    (hhalf : hbB = true ↔ 2 ^ (shift.toNat - 1) ≤ z.natAbs % 2 ^ shift.toNat)
    (hbelow : bhB = true ↔ z.natAbs % 2 ^ (shift.toNat - 1) ≠ 0)
    (hrem : remB = (hbB || bhB)) (hremBEq : remB = decide (remNz ≠ 0#64))
    (hinc : incB =
      if remB then
        if rnd = 1#64 then true
        else if rnd = 2#64 then decide (z < 0)
        else if rnd = 3#64 then decide (¬ z < 0)
        else if rnd = 4#64 then hbB && (bhB || decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1))
        else false
      else false)
    (hdstFVal : limbsVal (dstF.take nqF.toNat) =
      z.natAbs / 2 ^ shift.toNat + (if incB then 1 else 0))
    (hm : ShrOomFrame pool st srcXs dstF (biLimbs z) R m)
    (hQ : ∀ (res inx : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (res = biOom ∨
        ∃ q : Int, BigInt.Denotes st' res q ∧ biLimbs q ≤ biLimbs z ∧
          (inx = 0#64 → z = q * (2 ^ shift.toNat : Nat)) ∧
          (inx ≠ 0#64 → (q - 1) * (2 ^ shift.toNat : Nat) ≤ z ∧
            z ≤ (q + 1) * (2 ^ shift.toNat : Nat)) ∧
          (rnd = 0#64 → q = z.tdiv (2 ^ shift.toNat : Nat)) ∧
          (rnd = 2#64 → q = z.ediv (2 ^ shift.toNat : Nat)) ∧
          (rnd = 4#64 → (2 * q - 1) * (2 ^ shift.toNat : Nat) ≤ 2 * z ∧
            2 * z ≤ (2 * q + 1) * (2 ^ shift.toNat : Nat))) →
      (BiPool.At pool st' ⋆ R) m' → Q (res, inx, ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bi_pack_limbs"
      (Arg.var pool, Arg.var negBv, Arg.var (st.scratchPtr + BitVec.ofNat 64 (biLimbs z) * 8#64),
        Arg.var nqF, ())
      fun p => .ret (Arg.var p.1, Arg.var remNz, ())) m := by
  let na := biLimbs z
  obtain ⟨hqMagLe, hEx, hInx, hR0, hR2, hR4⟩ := shr_rnd_modes hshPos hhalf hbelow hrem hinc
  let qMag := z.natAbs / 2 ^ shift.toNat + if incB then 1 else 0
  let qVal : Int := if z < 0 then -(qMag : Int) else (qMag : Int)
  have hqLimbs : biLimbs qVal ≤ na := biLimbs_of_shr_rnd_le hzNe hshPos hqMagLe
  have hqSignEq : (if negBv = 0#64 then ((limbsVal (dstF.take nqF.toNat) : Nat) : Int)
      else -((limbsVal (dstF.take nqF.toNat) : Nat) : Int)) = qVal := by
    rw [hdstFVal, hnegEq]; by_cases hzn : z < 0 <;> simp [qVal, qMag, hzn]
  refine wp_call_spec hPackOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, dstF, array64 st.scratchPtr srcXs ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (2 * na + 1)))
        (st.scratch.drop (2 * na + 1)) ⋆ R,
    hwf, by rw [hnegEq]; split <;> simp, hdstFL.symm ▸ hnqFLe,
    by unfold ShrOomFrame at hm; fperm hm,
    fun rh st' m6 hwf' hExt' _ hres hm6 => ?_⟩
  dsimp only; fsteps_straight; rw [hqSignEq] at hres
  obtain ⟨hwfFin, hExtFin, hdenLift, hm6Full⟩ :=
    oom_bipool_rejoin3 (n2 := na + 1) (m := m6) hwf hwf' hExt' hsrcL hdstFL
      (oom_two_mul_add1_eq na ▸ hscrFits)
      (by rw [oom_two_mul_add1_eq na]; fperm hm6)
  refine hQ rh remNz _ m6 hwfFin hExtFin ?_ hm6Full
  rcases hres with rfl | hden'
  · exact Or.inl rfl
  · exact Or.inr ⟨qVal, hdenLift _ _ hden', hqLimbs,
      fun hr0 => hEx (by rw [hremBEq, hr0]; decide),
      fun hrNz => hInx (by rw [hremBEq]; simp [hrNz]), hR0, hR2, hR4⟩

private theorem oom_shr_zero_post {st : PoolState} {a shift rnd : BitVec 64} {z : Int}
    (hden : BigInt.Denotes st a z) (ha1 : a = 1#64) :
    1#64 = biOom ∨ ∃ q : Int, BigInt.Denotes st 1#64 q ∧ biLimbs q ≤ biLimbs z ∧
      ((0#64 : BitVec 64) = 0#64 → z = q * ↑(2 ^ shift.toNat)) ∧
      ((0#64 : BitVec 64) ≠ 0#64 →
        (q - 1) * ↑(2 ^ shift.toNat) ≤ z ∧ z ≤ (q + 1) * ↑(2 ^ shift.toNat)) ∧
      (rnd = 0#64 → q = z.tdiv ↑(2 ^ shift.toNat)) ∧
      (rnd = 2#64 → q = z.ediv ↑(2 ^ shift.toNat)) ∧
      (rnd = 4#64 →
        (2 * q - 1) * ↑(2 ^ shift.toNat) ≤ 2 * z ∧
        2 * z ≤ (2 * q + 1) * ↑(2 ^ shift.toNat)) := by
  have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp ha1
  exact Or.inr ⟨0, by rw [← hz0]; simpa [ha1] using hden, by rw [hz0]; exact Nat.le_refl _,
    fun _ => by rw [hz0]; simp, fun h => absurd rfl h, fun _ => by rw [hz0, Int.zero_tdiv],
    fun _ => by rw [hz0]; change 0 = (0 : Int) / _; rw [Int.zero_ediv],
    fun _ => by
      rw [hz0]; simp only [Int.mul_zero, Int.zero_sub, Int.zero_add, Int.neg_mul, Int.one_mul]
      have hnn := Int.natCast_nonneg (2 ^ shift.toNat)
      exact ⟨Int.neg_nonpos_of_nonneg hnn, hnn⟩⟩

private theorem oom_shr_sh0_post {st : PoolState} {a shift rnd : BitVec 64} {z : Int}
    (hden : BigInt.Denotes st a z) (hsh0 : shift = 0#64) :
    a = biOom ∨ ∃ q : Int, BigInt.Denotes st a q ∧ biLimbs q ≤ biLimbs z ∧
      ((0#64 : BitVec 64) = 0#64 → z = q * ↑(2 ^ shift.toNat)) ∧
      ((0#64 : BitVec 64) ≠ 0#64 →
        (q - 1) * ↑(2 ^ shift.toNat) ≤ z ∧ z ≤ (q + 1) * ↑(2 ^ shift.toNat)) ∧
      (rnd = 0#64 → q = z.tdiv ↑(2 ^ shift.toNat)) ∧
      (rnd = 2#64 → q = z.ediv ↑(2 ^ shift.toNat)) ∧
      (rnd = 4#64 →
        (2 * q - 1) * ↑(2 ^ shift.toNat) ≤ 2 * z ∧
        2 * z ≤ (2 * q + 1) * ↑(2 ^ shift.toNat)) :=
  Or.inr ⟨z, hden, Nat.le_refl _, fun _ => by simp [hsh0], fun h => absurd rfl h,
    fun _ => by simp [hsh0], fun _ => by simp [hsh0]; exact (Int.ediv_one z).symm,
    fun _ => by
      simp [hsh0]
      exact ⟨Int.sub_le_self _ (by decide : (0 : Int) ≤ 1),
        Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 1)⟩⟩

private theorem oom_shr_wsj_toNat {shift j : BitVec 64} {na : Nat}
    (hwsN : (shift >>> (6 : Nat)).toNat = shift.toNat / 64) (hnaMax : na < biMaxLimbs)
    (hwsjLt : shift.toNat / 64 + j.toNat < na) :
    ((shift >>> (6 : Nat)) + j).toNat = shift.toNat / 64 + j.toNat := by
  rw [BitVec.toNat_add, hwsN, Nat.mod_eq_of_lt (Nat.lt_trans hwsjLt (oom_lt_pow64_lt hnaMax))]

private theorem oom_shr_wsj1_toNat {shift j : BitVec 64} {na : Nat}
    (hwsN : (shift >>> (6 : Nat)).toNat = shift.toNat / 64) (hnaMax : na < biMaxLimbs)
    (hwsjLt : shift.toNat / 64 + j.toNat < na) :
    ((shift >>> (6 : Nat)) + j + 1).toNat = shift.toNat / 64 + j.toNat + 1 := by
  rw [BitVec.toNat_add, oom_shr_wsj_toNat hwsN hnaMax hwsjLt,
    show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hwsjLt (oom_lt_pow64_lt hnaMax))]

private theorem oom_shr_qzero {srcXs : List (BitVec 64)} {na s : Nat} {z : Int}
    (hsrcVal : limbsVal (srcXs.take na) = z.natAbs) (hwsGeN : na ≤ s / 64) :
    z.natAbs / 2 ^ s = 0 :=
  Nat.div_eq_of_lt <| Nat.lt_of_lt_of_le (by rw [← hsrcVal]; exact limbsVal_take_lt_pow srcXs na)
    (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left 64 hwsGeN) (Nat.mul_div_le s 64)))

private theorem oom_shr_remBEq {halfBit bh2 remNz : BitVec 64}
    (hremIff : remNz ≠ 0#64 ↔ halfBit ≠ 0#64 ∨ bh2 ≠ 0#64) :
    (decide (halfBit ≠ 0#64) || decide (bh2 ≠ 0#64)) = decide (remNz ≠ 0#64) := by
  by_cases h : remNz ≠ 0#64
  · rcases hremIff.mp h with h1 | h1 <;> simp [h, h1]
  · have h1 := not_or.mp fun hx => h (hremIff.mpr hx); simp [h, h1]

private theorem oom_shr_incB_true {incB : Bool} {inc : BitVec 64}
    (hincEq : inc = if incB then 1#64 else 0#64) (hincNz : inc ≠ 0#64) : incB = true := by
  cases hb : incB with
  | false => simp [hb] at hincEq; exact absurd hincEq hincNz
  | true => rfl

private theorem oom_shr_incB_false {incB : Bool} {inc : BitVec 64}
    (hincEq : inc = if incB then 1#64 else 0#64) (hinc0 : inc = 0#64) : incB = false := by
  cases hb : incB with
  | false => rfl
  | true => simp [hb] at hincEq; rw [hinc0] at hincEq; exact absurd hincEq (by decide)

private theorem oom_shr_inc_measure {i nq : Nat} {w : BitVec 64} (hiLt : i < nq) :
    nq - (i + 1) + (if w = 0#64 then 1#64 else 0#64).toNat < nq - i + 1 := by
  split
  · exact Nat.add_lt_add_right (oom_sub_dec hiLt) 1
  · exact Nat.lt_of_lt_of_le (oom_sub_dec hiLt) (Nat.le_succ _)

public section

/-! ## 1. `arf_bi_shl_oom_wp` -/

theorem arf_bi_shl_oom_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec) :
    ∀ xs m Q X, arfBiShlOomSpec xs m Q X → Func.wp Γ arf_bi_shl.body xs m Q X := by
  rintro ⟨pool, a, shift, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_bi_shl, arf_bi_shl_body]
  let na := biLimbs z
  let nout := arfShlLimbs na shift.toNat
  fbranch ha1 haNe1
  · have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp ha1
    fsteps_straight; rw [ha1]
    exact hQ 1#64 st m hwf (PoolState.Extends.refl st) (fun _ h => absurd hz0 h)
      (Or.inr (by rw [hz0] at hden ⊢; simpa [ha1] using hden)) hm
  fbranch ha0 haNe0; · exact absurd ha0 (BigInt.Denotes.ne_zero hden)
  fbranch hsh0 hshNz
  · fsteps_straight
    exact hQ a st m hwf (PoolState.Extends.refl st) (fun _ _ => by rw [hsh0]; decide)
      (Or.inr (by simpa [hsh0] using hden)) hm
  have hzNe : z ≠ 0 := fun h0 => haNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  fcall! hLen
  have hwsN : (shift >>> (6 : Nat)).toNat = shift.toNat / 64 := bv64_shr_toNat_eq shift 6
  have hbsN : (shift &&& 63#64).toNat = shift.toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hnaN : (BitVec.ofNat 64 na).toNat = na := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (oom_lt_pow64_lt hnaMax)]
  fsteps_straight
  fjoin_vars (inv := fun extra m1 =>
    m = m1 ∧ extra.toNat = if shift.toNat % 64 ≠ 0 then 1 else 0); rotate_left
  · fbranch hnz h0
    · have hmodNz : shift.toNat % 64 ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq (by
        change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat; rw [hbsN, h]; rfl))
      exact hJ 1#64 m ⟨rfl, by simp [hmodNz]⟩
    · have hmod0 : shift.toNat % 64 = 0 := by
        have := congrArg BitVec.toNat h0
        change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat at this
        rw [hbsN] at this; exact this
      exact hJ 0#64 m ⟨rfl, by simp [hmod0]⟩
  rintro ⟨rfl, hexEq⟩
  have hnoutN : (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) + extra).toNat = nout := by
    have hwsLt : shift.toNat / 64 < 2 ^ 58 := Nat.div_lt_of_lt_mul shift.isLt
    have hnaLt58 : na < 2 ^ 58 := Nat.lt_trans hnaMax (by decide)
    have h1 : na + shift.toNat / 64 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add hnaLt58 hwsLt) (by decide)
    have h2 : na + shift.toNat / 64 + (if shift.toNat % 64 ≠ 0 then 1 else 0) < 2 ^ 64 := by
      have hle1 : (if shift.toNat % 64 ≠ 0 then 1 else 0) ≤ 1 := by split <;> decide
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hle1 _)
        (Nat.lt_trans (Nat.succ_lt_succ (Nat.add_lt_add hnaLt58 hwsLt)) (by decide))
    rw [BitVec.toNat_add, BitVec.toNat_add, hnaN, hwsN, hexEq, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2]; rfl
  fbranch hgtMax hleMax
  · exact hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) (Or.inl rfl) hm
  have hnoutLeMax : nout ≤ biMaxLimbs := by rw [hnoutN] at hleMax; exact hleMax
  fsteps_straight; refine wp_ld (oom_bipool_load_scratch_cap hm) ?_; fsteps_straight
  have hsumN : (BitVec.ofNat 64 na + (BitVec.ofNat 64 na + (shift >>> (6 : Nat)) +
      extra)).toNat = na + nout := by
    rw [BitVec.toNat_add, hnaN, hnoutN, Nat.mod_eq_of_lt (oom_lt_pow64_add hnaMax hnoutLeMax)]
  have hscapN : (BitVec.ofNat 64 st.scratch.length).toNat = st.scratch.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hwf.2.2 (by decide))]
  fbranch hgtScr hleScr
  · exact hQ 0#64 st m hwf (PoolState.Extends.refl st) (fun h => absurd rfl h) (Or.inl rfl) hm
  have hscrFits : na + nout ≤ st.scratch.length := by rw [hsumN, hscapN] at hleScr; exact hleScr
  have hshLt : shift.toNat < 64 * (biMaxLimbs + 1) := oom_shl_shift_lt hnoutLeMax
  fsteps_straight; refine wp_ld (oom_bipool_load_scratch_ptr hm) ?_; fsteps_straight
  have hmUnp : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
      array64 st.scratchPtr (st.scratch.take na) ⋆
      (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
       cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
       cell64 (pool + 24#64) st.scratchPtr ⋆
       cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * na)) ((st.scratch.drop na).take nout) ⋆
       array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
         (st.scratch.drop (na + nout)) ⋆ R)) m := by
    unfold BiPool.At BiPool.LimbsAt at hm
    rw [array64_split3 st.scratchPtr st.scratch na nout hscrFits] at hm
    fperm hm
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, st.scratch.take na, _, hwf, hden,
    by rw [List.length_take_of_le (oom_le_of_add_le_left hscrFits)]; exact Nat.le_refl _, hmUnp,
    fun srcXs m1 hsrcLen hsrcVal _ hm1 => ?_⟩
  dsimp only
  have hsrcL : srcXs.length = na := by
    rw [hsrcLen, List.length_take_of_le (oom_le_of_add_le_left hscrFits)]
  let dstPtr := st.scratchPtr + BitVec.ofNat 64 na * 8#64
  have hdstPtrEq : dstPtr = st.scratchPtr + BitVec.ofNat 64 (8 * na) := by
    dsimp only [dstPtr]; rw [oom_bv64_mul8]
  let negBv : BitVec 64 := BitVec.ofNat 64 (2 * na + if z < 0 then 1 else 0) &&& 1
  have hnegEq : negBv = if z < 0 then 1#64 else 0#64 := oom_shr_negBv_eq hnaMax
  fsteps_straight
  fwhile_vars (μ := fun i => shift.toNat / 64 - i.toNat)
    (inv := fun i ml => ∃ dstXs : List (BitVec 64),
      dstXs.length = nout ∧ i.toNat ≤ shift.toNat / 64 ∧
      dstXs.take i.toNat = List.replicate i.toNat 0#64 ∧
      (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆ array64 dstPtr dstXs ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
          (st.scratch.drop (na + nout)) ⋆ R) ml); rotate_left
  · fsteps_straight
    refine hJ 0#64 m1 ⟨(st.scratch.drop na).take nout,
      by rw [List.length_take_of_le (by
        rw [List.length_drop]; exact oom_sub_le_of_add_le hscrFits)],
      Nat.zero_le _, rfl, ?_⟩
    unfold BiPool.LimbsAt; rw [hdstPtrEq]; fperm hm1
  rintro ⟨dstXs, hdstL, hiLe, hdstZero, hml⟩
  fbranch hlt hge
  · have hiLt : i.toNat < shift.toNat / 64 := by rw [hwsN] at hlt; exact hlt
    have hwsLeNout : shift.toNat / 64 ≤ nout := by
      dsimp only [nout]; unfold arfShlLimbs
      exact Nat.le_trans (Nat.le_add_left _ na) (Nat.le_add_right _ _)
    have hiNout : i.toNat < dstXs.length := hdstL.symm ▸ Nat.lt_of_lt_of_le hiLt hwsLeNout
    obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dstXs) (i := i.toNat) (v := 0#64)
      hiNout (fperm% hml : (array64 dstPtr dstXs ⋆ _) ml)
    fsteps_straight; rw [oom_ptr_mul8_imm]; refine wp_st_imm hok ?_; fsteps_straight
    have hi1N : (i + 1#64).toNat = i.toNat + 1 :=
      oom_bv64_add1_le hiLt (Nat.le_trans hwsLeNout hnoutLeMax)
    refine hBack (i + 1#64) _ (by rw [hi1N]; exact oom_sub_dec hiLt)
      ⟨dstXs.set i.toNat 0#64, by simp [hdstL], by rw [hi1N]; exact hiLt, ?_, fperm% hml'⟩
    rw [hi1N]
    have hrep := zeroPrefix_set (dst := dstXs) (i := i.toNat) hiNout
    have heq : dstXs = List.replicate i.toNat 0#64 ++ dstXs.drop i.toNat := by
      rw [← hdstZero, List.take_append_drop]
    conv => lhs; arg 2; arg 1; rw [heq]
    rw [hrep, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hiEq : i.toNat = shift.toNat / 64 := Nat.le_antisymm hiLe (by rw [hwsN] at hge; exact hge)
  rw [hiEq] at hdstZero
  fjoin_vars (inv := fun _ m2 => ∃ dstF : List (BitVec 64),
    dstF.length = nout ∧ limbsVal dstF = z.natAbs * 2 ^ shift.toNat ∧
    (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆ array64 dstPtr dstF ⋆
      array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
        (st.scratch.drop (na + nout)) ⋆ R) m2)
  · rintro ⟨dstF, hdstFL, hdstFVal, hm2⟩
    refine wp_call_spec hPackOom ?_; dsimp only [vals, Arg.val]
    have hvalTk : limbsVal (dstF.take nout) = z.natAbs * 2 ^ shift.toNat := by
      rw [← hdstFL, List.take_length]; exact hdstFVal
    have hzEq : (if negBv = 0#64 then ((limbsVal (dstF.take nout) : Nat) : Int)
        else -((limbsVal (dstF.take nout) : Nat) : Int)) =
        z * ((2 ^ shift.toNat : Nat) : Int) := by
      rw [hvalTk, hnegEq]
      by_cases hzn : z < 0
      · simp only [hzn, ↓reduceIte, show (1#64 : BitVec 64) ≠ 0#64 by decide, Int.natCast_mul]
        rw [← Int.neg_mul, oom_int_neg_natAbs hzn]
      · simp only [hzn, ↓reduceIte, Int.natCast_mul]
        rw [oom_int_nonneg_natAbs hzn]
    have hnegEq' : BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1 =
        if z < 0 then 1#64 else 0#64 := hnegEq
    have hzEq' : (if BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1 = 0#64
        then ((limbsVal (dstF.take nout) : Nat) : Int)
        else -((limbsVal (dstF.take nout) : Nat) : Int)) =
        z * ((2 ^ shift.toNat : Nat) : Int) := hzEq
    refine ⟨st, dstF, array64 st.scratchPtr srcXs ⋆
        array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
          (st.scratch.drop (na + nout)) ⋆ R,
      hwf, by rw [hnegEq']; split <;> simp, by rw [hnoutN, hdstFL]; exact Nat.le_refl _, fperm% hm2,
      fun res st' m3 hwf' hExt' _ hres hm3 => ?_⟩
    dsimp only; fsteps_straight; rw [hnoutN, hzEq'] at hres
    obtain ⟨hwfFin, hExtFin, hdenLift, hm3Full⟩ :=
      oom_bipool_rejoin3 (m := m3) hwf hwf' hExt' hsrcL hdstFL hscrFits (fperm% hm3)
    refine hQ res _ m3 hwfFin hExtFin (fun _ _ => hshLt) ?_ hm3Full
    rcases hres with rfl | hd
    · exact Or.inl rfl
    · exact Or.inr (hdenLift _ _ hd)
  · fbranch hbs0 hbsNz
    · have hmod0 : shift.toNat % 64 = 0 := by
        have := congrArg BitVec.toNat hbs0
        change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat at this; rw [hbsN] at this
        exact this
      have hnoutEq : nout = na + shift.toNat / 64 := by
        dsimp only [nout]; unfold arfShlLimbs; simp [hmod0]
      have hJd := hJ
      fwhile_vars (μ := fun j => na - j.toNat)
        (inv := fun j ml => ∃ dXs : List (BitVec 64), dXs.length = nout ∧ j.toNat ≤ na ∧
          dXs.take (shift.toNat / 64 + j.toNat) =
            List.replicate (shift.toNat / 64) 0#64 ++ srcXs.take j.toNat ∧
          (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆ array64 dstPtr dXs ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
              (st.scratch.drop (na + nout)) ⋆ R) ml); rotate_left
      · fsteps_straight
        exact hJ 0#64 ml ⟨dstXs, hdstL, Nat.zero_le _, by simpa using hdstZero, hml⟩
      rintro ⟨dXs, hdL, hjLe, hdTake, hml⟩
      fbranch hlt hge
      · have hjLt : j.toNat < na := by rw [hnaN] at hlt; exact hlt
        have hjSrc : j.toNat < srcXs.length := hsrcL.symm ▸ hjLt
        have hkjLt : shift.toNat / 64 + j.toNat < nout := by
          rw [hnoutEq, Nat.add_comm]; exact Nat.add_lt_add_right hjLt _
        have hkjD : shift.toNat / 64 + j.toNat < dXs.length := hdL.symm ▸ hkjLt
        have hldS : loadVal ml i64 (st.scratchPtr + j * 8) = some (srcXs[j.toNat]'hjSrc) := by
          rw [oom_ptr_mul8_imm]; exact loadVal_array64 hjSrc (fperm% hml)
        fsteps_straight; refine wp_ld hldS ?_; fsteps_straight
        have hwsj : ((shift >>> (6 : Nat)) + j).toNat = shift.toNat / 64 + j.toNat := by
          rw [BitVec.toNat_add, hwsN,
            Nat.mod_eq_of_lt (Nat.lt_trans hkjLt (oom_lt_pow64_le hnoutLeMax))]
        obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs)
          (i := shift.toNat / 64 + j.toNat) (v := srcXs[j.toNat]'hjSrc) hkjD
          (fperm% hml : (array64 dstPtr dXs ⋆ _) ml)
        rw [oom_ptr_mul8_imm, hwsj]; refine wp_st hok ?_; fsteps_straight
        have hj1N := oom_shr_add1_toNat hjLt hnaMax
        refine hBack (j + 1#64) _ (by rw [hj1N]; exact oom_sub_dec hjLt)
          ⟨dXs.set (shift.toNat / 64 + j.toNat) (srcXs[j.toNat]'hjSrc),
            by simp [hdL], by rw [hj1N]; exact hjLt, ?_, fperm% hml'⟩
        rw [hj1N]
        let k := shift.toNat / 64 + j.toNat
        have hdeq : dXs = dXs.take k ++ dXs.drop k := (List.take_append_drop k dXs).symm
        have hdrop : dXs.drop k = dXs[k]'hkjD :: dXs.drop (k + 1) :=
          List.drop_eq_getElem_cons hkjD
        have hkLen : (dXs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hkjD)
        have hset : dXs.set k (srcXs[j.toNat]'hjSrc) =
            (List.replicate (shift.toNat / 64) 0#64 ++ srcXs.take (j.toNat + 1)) ++
            dXs.drop (k + 1) := by
          conv => lhs; arg 1; rw [hdeq]
          rw [List.set_append, hkLen]
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, hdrop, List.set_cons_zero]
          rw [hdTake]; simp only [List.append_assoc]
          rw [list_take_succ_append (xs := srcXs) (i := j.toNat) hjSrc]
          simp only [List.append_assoc, List.singleton_append]
        have hprefL : (List.replicate (shift.toNat / 64) 0#64 ++
            srcXs.take (j.toNat + 1)).length = k + 1 := by
          rw [List.length_append, List.length_replicate,
            List.length_take_of_le hjSrc, Nat.add_assoc]
        rw [hset, ← Nat.add_assoc, List.take_append_of_le_length (Nat.le_of_eq hprefL.symm),
          List.take_of_length_le (Nat.le_of_eq hprefL)]
      have hjEq : j.toNat = na := Nat.le_antisymm hjLe (by rw [hnaN] at hge; exact hge)
      refine hJd j ml ⟨dXs, hdL, ?_, hml⟩
      have hdAll : dXs = List.replicate (shift.toNat / 64) 0#64 ++ srcXs := by
        have h1 : dXs.take (shift.toNat / 64 + na) = dXs := by
          rw [Nat.add_comm, ← hnoutEq, ← hdL, List.take_length]
        have htkS : srcXs.take na = srcXs := by rw [← hsrcL, List.take_length]
        rw [hjEq, h1, htkS] at hdTake; exact hdTake
      have htkS : srcXs = srcXs.take na := by rw [← hsrcL, List.take_length]
      rw [hdAll, limbsVal_shl_bs0, htkS, hsrcVal, oom_64_div_of_mod0 hmod0]
    · have hmodNz : shift.toNat % 64 ≠ 0 := fun h0 =>
        hbsNz (BitVec.eq_of_toNat_eq (by
          change (shift &&& 63#64).toNat = (0#64 : BitVec 64).toNat; rw [hbsN, h0]; rfl))
      have hbsPos : 1 ≤ shift.toNat % 64 := Nat.pos_of_ne_zero hmodNz
      have hbsLt : shift.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
      have hnoutEq : nout = na + shift.toNat / 64 + 1 := by
        dsimp only [nout]; unfold arfShlLimbs; simp [hmodNz]
      have hrshN : (64 - (shift &&& 63)).toNat = 64 - shift.toNat % 64 := by
        have hbsN' : (shift &&& 63).toNat = shift.toNat % 64 := hbsN
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbsN']; exact Nat.le_of_lt hbsLt), hbsN']
        rfl
      have hJd := hJ
      rw [oom_wp_let_sub64]; dsimp only [Arg.val]
      fwhile_vars (μ := fun j _ => na - j.toNat)
        (inv := fun j carry ml => ∃ dXs : List (BitVec 64),
          dXs.length = nout ∧ j.toNat ≤ na ∧ carry.toNat < 2 ^ (shift.toNat % 64) ∧
          limbsVal (dXs.take (shift.toNat / 64 + j.toNat)) +
            2 ^ (64 * (shift.toNat / 64 + j.toNat)) * carry.toNat =
            limbsVal (srcXs.take j.toNat) * 2 ^ shift.toNat ∧
          (BiPool.LimbsAt pool st ⋆ array64 st.scratchPtr srcXs ⋆ array64 dstPtr dXs ⋆
            array64 (st.scratchPtr + BitVec.ofNat 64 (8 * (na + nout)))
              (st.scratch.drop (na + nout)) ⋆ R) ml); rotate_left
      · fsteps_straight
        refine hJ 0#64 0#64 ml ⟨dstXs, hdstL, Nat.zero_le _, Nat.two_pow_pos _, ?_, hml⟩
        simp only [BitVec.toNat_zero, Nat.add_zero, Nat.mul_zero, limbsVal_take_zero, Nat.zero_mul]
        rw [hdstZero, limbsVal_replicate_zero]
      rintro ⟨dXs, hdL, hjLe, hcLt, hinvVal, hml⟩
      fbranch hlt hge
      · have hjLt : j.toNat < na := by rw [hnaN] at hlt; exact hlt
        have hjSrc : j.toNat < srcXs.length := hsrcL.symm ▸ hjLt
        have hkjLt : shift.toNat / 64 + j.toNat < nout := by
          rw [hnoutEq]
          exact Nat.lt_succ_of_lt (Nat.add_comm (shift.toNat / 64) na ▸ Nat.add_lt_add_left hjLt _)
        have hkjD : shift.toNat / 64 + j.toNat < dXs.length := hdL.symm ▸ hkjLt
        have hldS : loadVal ml i64 (st.scratchPtr + j * 8) = some (srcXs[j.toNat]'hjSrc) := by
          rw [oom_ptr_mul8_imm]; exact loadVal_array64 hjSrc (fperm% hml)
        fsteps_straight; refine wp_ld hldS ?_; fsteps_straight
        let w := srcXs[j.toNat]'hjSrc
        let wOut := (w <<< ((shift &&& 63).toNat % 64)) ||| carry
        let carry' := w >>> ((64 - (shift &&& 63)).toNat % 64)
        have hwsj : ((shift >>> (6 : Nat)) + j).toNat = shift.toNat / 64 + j.toNat := by
          rw [BitVec.toNat_add, hwsN,
            Nat.mod_eq_of_lt (Nat.lt_trans hkjLt (oom_lt_pow64_le hnoutLeMax))]
        obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs)
          (i := shift.toNat / 64 + j.toNat) (v := wOut) hkjD
          (fperm% hml : (array64 dstPtr dXs ⋆ _) ml)
        rw [oom_ptr_mul8_imm, hwsj]; refine wp_st hok ?_; fsteps_straight
        obtain ⟨hstepEq, hc'Lt⟩ := bv64_shl_or_carry (w := w) hbsPos hbsLt hcLt
        have hbsN' : (shift &&& 63).toNat = shift.toNat % 64 := hbsN
        rw [← hrshN] at hc'Lt; rw [← hrshN, ← hbsN'] at hstepEq
        have hj1N := oom_shr_add1_toNat hjLt hnaMax
        refine hBack (j + 1#64) carry' _ (by rw [hj1N]; exact oom_sub_dec hjLt)
          ⟨dXs.set (shift.toNat / 64 + j.toNat) wOut, by simp [hdL],
            by rw [hj1N]; exact hjLt, hc'Lt, ?_, fperm% hml'⟩
        rw [hj1N]
        let k := shift.toNat / 64 + j.toNat
        have htk : (dXs.set k wOut).take (k + 1) = dXs.take k ++ [wOut] := by
          rw [list_take_succ_append (by rw [List.length_set]; exact hkjD)]
          simp [List.take_set_of_le (Nat.le_refl k)]
        have hpow1 : 2 ^ (64 * (k + 1)) = 2 ^ (64 * k) * 2 ^ 64 := by rw [Nat.mul_succ, Nat.pow_add]
        have hpow2 : 2 ^ (64 * j.toNat) * 2 ^ shift.toNat =
            2 ^ (64 * k) * 2 ^ (shift.toNat % 64) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; apply congrArg (2 ^ ·)
          dsimp only [k]
          rw [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm (64 * (shift.toNat / 64)),
            Nat.div_add_mod shift.toNat 64]
        rw [← Nat.add_assoc, htk, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hkjD),
          limbsVal_take_succ hjSrc, Nat.add_mul, Nat.mul_comm (2 ^ (64 * j.toNat)),
          Nat.mul_assoc, hpow2, hpow1, Nat.mul_assoc]
        have hmul := congrArg (2 ^ (64 * k) * ·) hstepEq
        conv at hmul => lhs; rw [Nat.mul_add]
        conv at hmul =>
          rhs; rw [Nat.mul_add, hbsN', ← Nat.mul_assoc,
            Nat.mul_comm (2 ^ (64 * k)) w.toNat, Nat.mul_assoc]
        dsimp only [k, wOut, carry', w] at hmul hinvVal ⊢
        exact oom_shl_step_eq hinvVal hmul
      have hjEq : j.toNat = na := Nat.le_antisymm hjLe (by rw [hnaN] at hge; exact hge)
      have hwsnaLt : shift.toNat / 64 + na < nout := by
        rw [hnoutEq, Nat.add_comm]; exact Nat.lt_succ_self _
      have hwsnaD : shift.toNat / 64 + na < dXs.length := hdL.symm ▸ hwsnaLt
      have hwsna : ((shift >>> (6 : Nat)) + BitVec.ofNat 64 na).toNat = shift.toNat / 64 + na := by
        rw [BitVec.toNat_add, hwsN, hnaN,
          Nat.mod_eq_of_lt (Nat.lt_trans hwsnaLt (oom_lt_pow64_le hnoutLeMax))]
      obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs)
        (i := shift.toNat / 64 + na) (v := carry) hwsnaD
        (fperm% hml : (array64 dstPtr dXs ⋆ _) ml)
      fsteps_straight; rw [oom_ptr_mul8_imm, hwsna]; refine wp_st hok ?_; fsteps_straight
      refine hJd j _ ⟨dXs.set (shift.toNat / 64 + na) carry, by simp [hdL], ?_, fperm% hml'⟩
      let k := shift.toNat / 64 + na
      have hlenEq : (dXs.set k carry).length = k + 1 := by
        rw [List.length_set, hdL, hnoutEq, Nat.add_comm na]
      have htk : dXs.set k carry = dXs.take k ++ [carry] := by
        have h1 := list_take_succ_append (xs := dXs.set k carry) (i := k)
          (by rw [List.length_set]; exact hwsnaD)
        rw [← hlenEq, List.take_length] at h1
        simpa [List.take_set_of_le (Nat.le_refl k)] using h1
      rw [htk, limbsVal_snoc, List.length_take_of_le (Nat.le_of_lt hwsnaD)]
      dsimp only [k]; rw [← hjEq, hinvVal, hjEq, hsrcVal]

/-! ## 2. `arf_bi_shr_rnd_oom_wp` -/

theorem arf_bi_shr_rnd_oom_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hUnpack : Γ.Has "bi_unpack_mag" biUnpackMagSpec)
    (hPackOom : Γ.Has "bi_pack_limbs" biPackLimbsOomSpec) :
    ∀ xs m Q X, arfBiShrRndOomSpec xs m Q X → Func.wp Γ arf_bi_shr_rnd.body xs m Q X := by
  rintro ⟨pool, a, shift, rnd, ⟨⟩⟩ m Q X ⟨st, z, R, hwf, hden, hm, hQ⟩
  dsimp only [Func.wp, arf_bi_shr_rnd, arf_bi_shr_rnd_body]
  let na := biLimbs z
  fbranch ha1 haNe1
  · rw [ha1]
    exact hQ 1#64 0#64 st m hwf (PoolState.Extends.refl st) (oom_shr_zero_post hden ha1) hm
  fbranch ha0 haNe0; · exact absurd ha0 (BigInt.Denotes.ne_zero hden)
  fbranch hsh0 hshNz
  · exact hQ a 0#64 st m hwf (PoolState.Extends.refl st) (oom_shr_sh0_post hden hsh0) hm
  have hzNe : z ≠ 0 := fun h0 => haNe1 ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hshPos : 1 ≤ shift.toNat := bv64_ne_zero_toNat_pos hshNz
  have hnaMax := BigInt.Denotes.biLimbs_lt_max hden
  obtain ⟨hnaPos, hnaN, hnaNe0, h2naN, hscapN, hhwN, hhbN, hwsN, hbsN⟩ :=
    oom_shr_setup_arith hwf hzNe hshPos hnaMax
  fcall! hLen
  fbranch h0 _h; · exact absurd h0 hnaNe0
  fbranch hgtMax _h
  · exfalso; have hgt' : (BitVec.ofNat 64 na).toNat > 268435455 := hgtMax
    rw [hnaN] at hgt'; exact Nat.not_lt.mpr (Nat.le_of_lt hnaMax) hgt'
  fsteps_straight; refine wp_ld (oom_bipool_load_scratch_cap hm) ?_; fsteps_straight
  fbranch hgtScr hleScr
  · exact hQ 0#64 0#64 st m hwf (PoolState.Extends.refl st) (Or.inl rfl) hm
  have hscrFits : 2 * na + 1 ≤ st.scratch.length := by rw [h2naN, hscapN] at hleScr; exact hleScr
  fsteps_straight; refine wp_ld (oom_bipool_load_scratch_ptr hm) ?_; fsteps_straight
  refine wp_call_spec hUnpack ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, st.scratch.take na, _, hwf, hden,
    by rw [List.length_take_of_le (oom_le_of_2mul1 hscrFits)]; exact Nat.le_refl _,
    oom_shr_unpack_split hscrFits hm, fun srcXs m1 hsrcLen hsrcVal _ hm1 => ?_⟩
  dsimp only
  have hsrcL : srcXs.length = na := by
    rw [hsrcLen, List.length_take_of_le (oom_le_of_2mul1 hscrFits)]
  have hdropL : ((st.scratch.drop na).take (na + 1)).length = na + 1 := by
    rw [List.length_take_of_le (by
      rw [List.length_drop]; exact oom_sub_le_of_add_le (oom_two_mul_add1_eq na ▸ hscrFits))]
  let dstPtr := st.scratchPtr + BitVec.ofNat 64 na * 8#64
  let negBv : BitVec 64 := BitVec.ofNat 64 (2 * na + if z < 0 then 1 else 0) &&& 1
  have hnegEq : negBv = if z < 0 then 1#64 else 0#64 := oom_shr_negBv_eq hnaMax
  let hw := (shift.toNat - 1) / 64; let hb := (shift.toNat - 1) % 64
  obtain ⟨hhalfSpec, hbelowSpec⟩ :=
    limbsVal_shr_bit_extract (src := srcXs) (na := na) (shift := shift.toNat)
      (Nat.le_of_eq hsrcL.symm) hshPos
  rw [hsrcVal] at hhalfSpec hbelowSpec
  have hm1Shr : ShrOomFrame pool st srcXs ((st.scratch.drop na).take (na + 1)) na R m1 := by
    unfold ShrOomFrame BiPool.LimbsAt; rw [oom_bv64_mul8]; fperm hm1
  fsteps_straight
  fjoin_vars (inv := fun halfBit ml => m1 = ml ∧ (halfBit = 0#64 ∨ halfBit = 1#64) ∧
    (halfBit ≠ 0#64 ↔ 2 ^ (shift.toNat - 1) ≤ z.natAbs % 2 ^ shift.toNat)); rotate_left
  · fbranch hhwLt hhwGe
    · have hhwLtN : hw < na := by rw [hhwN, hnaN] at hhwLt; exact hhwLt
      have hhwSrc : hw < srcXs.length := hsrcL.symm ▸ hhwLtN
      fsteps_straight; refine wp_ld (by
        rw [oom_ptr_mul8_imm, hhwN]; exact loadVal_array64 hhwSrc (fperm% hm1)) ?_
      fsteps_straight
      have hbitEq : ((srcXs[hw]'hhwSrc >>> (((shift - 1) &&& 63).toNat % 64)) &&& 1) =
          ((srcXs[hw]! >>> hb) &&& 1#64) := by
        rw [getElem!_pos srcXs hw hhwSrc, hhbN, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]; rfl
      exact hJ _ m1 ⟨rfl, oom_and1_zero_or_one _, by
        rw [hbitEq, ← hhalfSpec]; dsimp only [hw, hb] at hhwLtN ⊢; simp [hhwLtN]⟩
    · have hnot : ¬ hw < na := Nat.not_lt.mpr (by rw [hhwN, hnaN] at hhwGe; exact hhwGe)
      fsteps_straight; exact hJ 0#64 m1 ⟨rfl, Or.inl rfl, by
        rw [← hhalfSpec]; dsimp only [hw] at hnot; simp [hnot]⟩
  rintro ⟨rfl, hhalf01, hhalfIff⟩
  fjoin_vars (inv := fun lim ml => m1 = ml ∧ lim.toNat = min hw na); rotate_left
  · fbranch hlt hge
    · fsteps_straight
      exact hJ _ m1 ⟨rfl, by
        rw [hhwN, Nat.min_eq_left (Nat.le_of_lt (by rw [hhwN, hnaN] at hlt; exact hlt))]⟩
    · fsteps_straight
      exact hJ _ m1 ⟨rfl, by rw [hnaN, Nat.min_eq_right (by rw [hhwN, hnaN] at hge; exact hge)]⟩
  rintro ⟨rfl, hlimEq⟩
  fwhile_vars (μ := fun _ i => min hw na - i.toNat)
    (inv := fun bh i ml => m1 = ml ∧ i.toNat ≤ min hw na ∧ (bh = 0#64 ∨ bh = 1#64) ∧
      (bh ≠ 0#64 ↔ ∃ j < i.toNat, srcXs[j]! ≠ 0#64)); rotate_left
  · fsteps_straight; exact hJ 0#64 0#64 m1 ⟨rfl, Nat.zero_le _, Or.inl rfl, by simp⟩
  rintro ⟨rfl, hiLe, hbh01, hbhIff⟩
  fbranch hlt hge
  · have hiLt : i.toNat < min hw na := by rw [hlimEq] at hlt; exact hlt
    have hiNa : i.toNat < na := Nat.lt_of_lt_of_le hiLt (Nat.min_le_right hw na)
    have hiSrc : i.toNat < srcXs.length := hsrcL.symm ▸ hiNa
    have hi1N := oom_shr_add1_toNat hiNa hnaMax
    fjoin_vars (inv := fun bh' ml' => m1 = ml' ∧ (bh' = 0#64 ∨ bh' = 1#64) ∧
      (bh' ≠ 0#64 ↔ ∃ j < i.toNat + 1, srcXs[j]! ≠ 0#64)); rotate_left
    · fsteps_straight; refine wp_ld (by
        rw [oom_ptr_mul8_imm]; exact loadVal_array64 hiSrc (fperm% hm1)) ?_; fsteps_straight
      fbranch hnz hz
      · exact hJ 1#64 m1 ⟨rfl, Or.inr rfl,
          ⟨fun _ => ⟨i.toNat, Nat.lt_succ_self _, by rwa [getElem!_pos srcXs i.toNat hiSrc]⟩,
           fun _ => by decide⟩⟩
      · exact hJ bh m1 ⟨rfl, hbh01, by rw [hbhIff, oom_shr_below_zero hiSrc hz]⟩
    rintro ⟨rfl, hbh'01, hbh'Iff⟩; fsteps_straight
    exact hBack bh' (i + 1#64) m1 (by rw [hi1N]; exact oom_sub_dec hiLt)
      ⟨rfl, by rw [hi1N]; exact hiLt, hbh'01, by rw [hi1N]; exact hbh'Iff⟩
  have hiEq : i.toNat = min hw na := Nat.le_antisymm hiLe (by rw [hlimEq] at hge; exact hge)
  rw [hiEq] at hbhIff
  fjoin_vars (inv := fun bh2 ml => m1 = ml ∧ (bh2 = 0#64 ∨ bh2 = 1#64) ∧
    (bh2 ≠ 0#64 ↔ z.natAbs % 2 ^ (shift.toNat - 1) ≠ 0)); rotate_left
  · fbranch hhwLt hhwGe
    · have hhwLtN : hw < na := by rw [hhwN, hnaN] at hhwLt; exact hhwLt
      have hhwSrc : hw < srcXs.length := hsrcL.symm ▸ hhwLtN
      fbranch hhbPos hhb0
      · have hhbPosN : 0 < hb := by rw [hhbN] at hhbPos; exact hhbPos
        have hJbh := hJ
        fjoin_vars (inv := fun bh' ml => m1 = ml ∧ (bh' = 0#64 ∨ bh' = 1#64) ∧
          (bh' ≠ 0#64 ↔ z.natAbs % 2 ^ (shift.toNat - 1) ≠ 0)); rotate_left
        · fsteps_straight; refine wp_ld (by
            rw [oom_ptr_mul8_imm, hhwN]; exact loadVal_array64 hhwSrc (fperm% hm1)) ?_
          fsteps_straight
          fbranch hmaskNz hmask0
          · refine hJ 1#64 m1 ⟨rfl, Or.inr rfl, ?_⟩
            rw [← hbelowSpec]; simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide,
              ne_eq, not_false_eq_true, true_iff]
            right; refine ⟨hhwLtN, hhbPosN, ?_⟩
            rw [getElem!_pos srcXs hw hhwSrc]
            rwa [hhbN, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hmaskNz
          · refine hJ bh m1 ⟨rfl, hbh01, ?_⟩
            rw [hbhIff, ← hbelowSpec]
            have hm0 : (srcXs[hw]! &&& ((1#64 <<< hb) - 1#64)) = 0#64 := by
              rw [getElem!_pos srcXs hw hhwSrc]
              rwa [hhbN, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))] at hmask0
            dsimp only [hw, hb] at hm0 ⊢; rw [hm0]; simp
        rintro ⟨rfl, h1, h2⟩; fsteps_straight; exact hJbh bh' m1 ⟨rfl, h1, h2⟩
      · have hhbEq0 : hb = 0 := by rw [hhbN] at hhb0; exact Nat.eq_zero_of_le_zero hhb0
        fsteps_straight; exact hJ bh m1 ⟨rfl, hbh01, by
          rw [hbhIff, ← hbelowSpec]; dsimp only [hw, hb] at hhbEq0 ⊢; simp [hhbEq0]⟩
    · have hnot : ¬ hw < na := Nat.not_lt.mpr (by rw [hhwN, hnaN] at hhwGe; exact hhwGe)
      fsteps_straight; exact hJ bh m1 ⟨rfl, hbh01, by
        rw [hbhIff, ← hbelowSpec]; dsimp only [hw] at hnot ⊢; simp [hnot]⟩
  rintro ⟨rfl, hbh201, hbh2Iff⟩
  fjoin_vars (inv := fun remNz ml => m1 = ml ∧ (remNz = 0#64 ∨ remNz = 1#64) ∧
    (remNz ≠ 0#64 ↔ halfBit ≠ 0#64 ∨ bh2 ≠ 0#64)); rotate_left
  · fbranch hhNz hh0
    · fsteps_straight
      exact hJ 1#64 m1 ⟨rfl, Or.inr rfl, ⟨fun _ => Or.inl hhNz, fun _ => by decide⟩⟩
    fbranch hbNz hb0
    · fsteps_straight
      exact hJ 1#64 m1 ⟨rfl, Or.inr rfl, ⟨fun _ => Or.inr hbNz, fun _ => by decide⟩⟩
    fsteps_straight; exact hJ 0#64 m1 ⟨rfl, Or.inl rfl, by simp [hh0, hb0]⟩
  rintro ⟨rfl, hrem01, hremIff⟩
  fsteps_straight
  fjoin_vars (inv := fun _j nq m2 => ∃ dstXs : List (BitVec 64),
    dstXs.length = na + 1 ∧ nq.toNat ≤ na ∧
    limbsVal (dstXs.take nq.toNat) = z.natAbs / 2 ^ shift.toNat ∧
    ShrOomFrame pool st srcXs dstXs na R m2); rotate_left
  · fbranch hwsLt hwsGe
    · have hwsLtN : shift.toNat / 64 < na := by rw [hwsN, hnaN] at hwsLt; exact hwsLt
      have hnqSub : (BitVec.ofNat 64 na - (shift >>> (6 : Nat))).toNat = na - shift.toNat / 64 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hwsN, hnaN]; exact Nat.le_of_lt hwsLtN),
          hnaN, hwsN]
      let ws := shift.toNat / 64; let nqN := na - ws
      have hJOut := hJ; fsteps_straight
      fjoin_vars (inv := fun jOut mOut => ∃ dstXs : List (BitVec 64),
        dstXs.length = na + 1 ∧ limbsVal (dstXs.take nqN) = z.natAbs / 2 ^ shift.toNat ∧
        ShrOomFrame pool st srcXs dstXs na R mOut); rotate_left
      · fbranch hbs0 hbsNz
        · have hmod0 : shift.toNat % 64 = 0 := by
            have := congrArg BitVec.toNat hbs0; rw [hbsN] at this; exact this
          have hJIn := hJ
          fwhile_vars (μ := fun j => nqN - j.toNat)
            (inv := fun j ml => ∃ dXs : List (BitVec 64), dXs.length = na + 1 ∧
              j.toNat ≤ nqN ∧ dXs.take j.toNat = (srcXs.drop ws).take j.toNat ∧
              ShrOomFrame pool st srcXs dXs na R ml); rotate_left
          · fsteps_straight
            exact hJ 0#64 m1 ⟨(st.scratch.drop na).take (na + 1), hdropL,
              Nat.zero_le _, rfl, hm1Shr⟩
          rintro ⟨dXs, hdL, hjLe, hdEq, hml⟩
          fbranch hlt hge
          · have hjLt : j.toNat < nqN := by rw [hnqSub] at hlt; exact hlt
            have hwsjLt : ws + j.toNat < na := oom_add_lt_of_lt_sub (Nat.le_of_lt hwsLtN) hjLt
            have hwsjSrc : ws + j.toNat < srcXs.length := hsrcL.symm ▸ hwsjLt
            have hjNa : j.toNat < na := Nat.lt_of_lt_of_le hjLt (Nat.sub_le na ws)
            have hjD : j.toNat < dXs.length := hdL.symm ▸ Nat.lt_succ_of_lt hjNa
            have hwsj := oom_shr_wsj_toNat hwsN hnaMax hwsjLt
            have hj1N := oom_shr_add1_toNat hjNa hnaMax
            fsteps_straight; refine wp_ld (by
              rw [oom_ptr_mul8_imm, hwsj]; unfold ShrOomFrame at hml
              exact loadVal_array64 hwsjSrc (fperm% hml)) ?_; fsteps_straight
            obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := j.toNat)
              (v := srcXs[ws + j.toNat]'hwsjSrc) hjD
              (by unfold ShrOomFrame at hml; fperm hml : (array64 dstPtr dXs ⋆ _) ml)
            rw [oom_ptr_mul8_imm]; refine wp_st hok ?_; fsteps_straight
            exact hBack (j + 1#64) _ (by rw [hj1N]; exact oom_sub_dec hjLt)
              ⟨dXs.set j.toNat (srcXs[ws + j.toNat]'hwsjSrc), by simp [hdL],
                by rw [hj1N]; exact hjLt,
                by rw [hj1N]; exact oom_shr_bs0_step hsrcL (Nat.le_of_eq hdL.symm) hwsLtN hjLt hdEq,
                by unfold ShrOomFrame; fperm hml'⟩
          have hjEq : j.toNat = nqN := Nat.le_antisymm hjLe (by rw [hnqSub] at hge; exact hge)
          fsteps_straight; refine hJIn j ml ⟨dXs, hdL, ?_, hml⟩
          rw [← hjEq, hdEq, hjEq, limbsVal_shr_bs0 hwsLtN (Nat.le_of_eq hsrcL.symm), hsrcVal,
            oom_64_div_of_mod0 hmod0]
        have hmodNz : shift.toNat % 64 ≠ 0 := fun h0 =>
          hbsNz (BitVec.eq_of_toNat_eq (by rw [hbsN, h0]; rfl))
        let bs := shift.toNat % 64
        have hbsPos : 1 ≤ bs := Nat.pos_of_ne_zero hmodNz
        have hbsLt : bs < 64 := Nat.mod_lt _ (by decide)
        have hlshN : (64 - (shift &&& 63)).toNat = 64 - bs := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hbsN]; exact Nat.le_of_lt hbsLt), hbsN]
          rfl
        have hJIn := hJ
        rw [oom_wp_let_sub64]; dsimp only [Arg.val]
        fwhile_vars (μ := fun j => nqN - j.toNat)
          (inv := fun j ml => ∃ dXs : List (BitVec 64), dXs.length = na + 1 ∧ j.toNat ≤ nqN ∧
            limbsVal (dXs.take j.toNat) * 2 ^ bs + (srcXs[ws]'(hsrcL ▸ hwsLtN)).toNat % 2 ^ bs =
              limbsVal ((srcXs.drop ws).take j.toNat) + 2 ^ (64 * j.toNat) *
                (if h : ws + j.toNat < na then
                  (srcXs[ws + j.toNat]'(hsrcL ▸ h)).toNat % 2 ^ bs else 0) ∧
            ShrOomFrame pool st srcXs dXs na R ml); rotate_left
        · fsteps_straight; exact hJ 0#64 m1 ⟨(st.scratch.drop na).take (na + 1), hdropL,
            Nat.zero_le _, by
              simp only [BitVec.toNat_zero, List.take_zero, limbsVal_nil, Nat.zero_mul,
                Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.add_zero]
              have hws0 : ws < na := hwsLtN; simp only [hws0, ↓reduceDIte], hm1Shr⟩
        rintro ⟨dXs, hdL, hjLe, hdInv, hml⟩
        fbranch hlt hge
        · have hjLt : j.toNat < nqN := by rw [hnqSub] at hlt; exact hlt
          have hwsjLt : ws + j.toNat < na := oom_add_lt_of_lt_sub (Nat.le_of_lt hwsLtN) hjLt
          have hwsjSrc : ws + j.toNat < srcXs.length := hsrcL.symm ▸ hwsjLt
          have hjNa : j.toNat < na := Nat.lt_of_lt_of_le hjLt (Nat.sub_le na ws)
          have hjD : j.toNat < dXs.length := hdL.symm ▸ Nat.lt_succ_of_lt hjNa
          have hwsj := oom_shr_wsj_toNat hwsN hnaMax hwsjLt
          have hwsj1 := oom_shr_wsj1_toNat hwsN hnaMax hwsjLt
          fsteps_straight; refine wp_ld (by
            rw [oom_ptr_mul8_imm, hwsj]; unfold ShrOomFrame at hml
            exact loadVal_array64 hwsjSrc (fperm% hml)) ?_; fsteps_straight
          let hiWord : BitVec 64 :=
            if h : ws + j.toNat + 1 < na then srcXs[ws + j.toNat + 1]'(hsrcL ▸ h) else 0#64
          fjoin_vars (inv := fun hiV ml' => ml = ml' ∧ hiV = hiWord <<< ((64 - bs) % 64))
          rotate_left
          · fbranch hltN hgeN
            · have hlt1 : ws + j.toNat + 1 < na := by rw [hwsj1, hnaN] at hltN; exact hltN
              fsteps_straight; refine wp_ld (by
                rw [oom_ptr_mul8_imm, hwsj1]; unfold ShrOomFrame at hml
                exact loadVal_array64 (hsrcL.symm ▸ hlt1) (fperm% hml)) ?_; fsteps_straight
              exact hJ _ ml ⟨rfl, by simp only [hiWord, hlt1, ↓reduceDIte]; rw [hlshN]⟩
            · fsteps_straight; exact hJ 0#64 ml ⟨rfl, by
                have : ¬ ws + j.toNat + 1 < na :=
                  Nat.not_lt.mpr (by rw [hwsj1, hnaN] at hgeN; exact hgeN)
                simp [hiWord, this]⟩
          rintro ⟨rfl, rfl⟩
          let wOut := (srcXs[ws + j.toNat]'hwsjSrc >>> ((shift &&& 63).toNat % 64)) |||
            (hiWord <<< ((64 - bs) % 64))
          obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := j.toNat) (v := wOut)
            hjD (by unfold ShrOomFrame at hml; fperm hml : (array64 dstPtr dXs ⋆ _) ml)
          fsteps_straight; rw [oom_ptr_mul8_imm]; refine wp_st hok ?_; fsteps_straight
          have hj1N := oom_shr_add1_toNat hjNa hnaMax
          refine hBack (j + 1#64) _ (by rw [hj1N]; exact oom_sub_dec hjLt)
            ⟨dXs.set j.toNat wOut, by simp [hdL], by rw [hj1N]; exact hjLt, ?_,
              by unfold ShrOomFrame; fperm hml'⟩
          have hstep :=
            oom_shr_bs_pos_step hsrcL (Nat.le_of_eq hdL.symm) hwsLtN hjLt hbsPos hbsLt hdInv
          dsimp only at hstep
          have hwEq : wOut = (srcXs[ws + j.toNat]'hwsjSrc >>> (bs % 64)) |||
              ((if h : ws + j.toNat + 1 < na then srcXs[ws + j.toNat + 1]'(hsrcL ▸ h) else 0#64) <<<
                ((64 - bs) % 64)) := by dsimp only [wOut, hiWord]; rw [hbsN]
          rw [← hwEq] at hstep
          exact oom_shr_inv_cast hsrcL hwsLtN hj1N.symm hstep
        have hjEq : j.toNat = na - ws := Nat.le_antisymm hjLe (by rw [hnqSub] at hge; exact hge)
        fsteps_straight; refine hJIn j ml ⟨dXs, hdL, ?_, hml⟩
        rw [← Nat.div_add_mod shift.toNat 64]
        exact oom_shr_bs_pos_finish hsrcL hwsLtN hbsPos hsrcVal
          (oom_shr_inv_cast hsrcL hwsLtN hjEq hdInv)
      rintro ⟨dstXs, hdstL, hdstV, hmOut⟩
      fsteps_straight; exact hJOut jOut (BitVec.ofNat 64 na - (shift >>> (6 : Nat))) mOut
        ⟨dstXs, hdstL, by rw [hnqSub]; exact Nat.sub_le na _, by rw [hnqSub]; exact hdstV, hmOut⟩
    have hwsGeN : na ≤ shift.toNat / 64 := by rw [hwsN, hnaN] at hwsGe; exact hwsGe
    fsteps_straight; exact hJ i 0#64 m1 ⟨(st.scratch.drop na).take (na + 1), hdropL,
      Nat.zero_le _, by simp [oom_shr_qzero hsrcVal hwsGeN], hm1Shr⟩
  rintro ⟨dstXs, hdstL, hnqLe, hdstVal, hm2⟩
  fjoin_vars (inv := fun qOdd m3 => m2 = m3 ∧ (qOdd = 0#64 ∨ qOdd = 1#64) ∧
    (qOdd ≠ 0#64 ↔ (z.natAbs / 2 ^ shift.toNat) % 2 = 1)); rotate_left
  · fbranch hgt0 hle0
    · have hnqDst : nq.toNat ≤ dstXs.length := hdstL.symm ▸ Nat.le_succ_of_le hnqLe
      fsteps_straight; refine wp_ld (by
        unfold ShrOomFrame at hm2; simpa using loadVal_array64 (a := dstPtr)
          (xs := dstXs) (i := 0) (Nat.lt_of_lt_of_le hgt0 hnqDst) (fperm% hm2)) ?_; fsteps_straight
      exact hJ _ m2 ⟨rfl, oom_and1_zero_or_one _, oom_shr_qodd_iff hgt0 hnqDst hdstVal⟩
    · have hnq0 : nq.toNat = 0 := Nat.eq_zero_of_le_zero hle0
      have hq0 : z.natAbs / 2 ^ shift.toNat = 0 := by rw [← hdstVal, hnq0]; rfl
      fsteps_straight; exact hJ 0#64 m2 ⟨rfl, Or.inl rfl, by simp [hq0]⟩
  rintro ⟨rfl, hqOdd01, hqOddIff⟩
  let hbB : Bool := decide (halfBit ≠ 0#64)
  let bhB : Bool := decide (bh2 ≠ 0#64)
  let remB : Bool := hbB || bhB
  let incB : Bool :=
    if remB then
      if rnd = 1#64 then true
      else if rnd = 2#64 then decide (z < 0)
      else if rnd = 3#64 then decide (¬ z < 0)
      else if rnd = 4#64 then hbB && (bhB || decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1))
      else false
    else false
  have hremBEq : remB = decide (remNz ≠ 0#64) := oom_shr_remBEq hremIff
  let incInv : BitVec 64 → Mem 64 → Prop := fun v ml => m2 = ml ∧ v = if incB then 1#64 else 0#64
  fjoin_vars (inv := incInv); rotate_left
  · fbranch hremNz hrem0
    · have hremBT : remB = true := by rw [hremBEq]; exact decide_eq_true hremNz
      have hJ0 := hJ; fjoin_vars (inv := incInv); rotate_left
      · fbranch hr1 hrNe1
        · change rnd = 1#64 at hr1; fsteps_straight
          exact hJ 1#64 m2 ⟨rfl, by simp [incB, hremBT, hr1]⟩
        change rnd ≠ 1#64 at hrNe1; have hJ1 := hJ; fjoin_vars (inv := incInv); rotate_left
        · fbranch hr2 hrNe2
          · change rnd = 2#64 at hr2; fsteps_straight; refine hJ negBv m2 ⟨rfl, ?_⟩
            rw [hnegEq]; by_cases hzn : z < 0 <;> simp [incB, hremBT, hr2, hzn]
          change rnd ≠ 2#64 at hrNe2; have hJ2 := hJ; fjoin_vars (inv := incInv); rotate_left
          · fbranch hr3 hrNe3
            · change rnd = 3#64 at hr3
              have hnegEq' : BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1 =
                  if z < 0 then 1#64 else 0#64 := hnegEq
              fjoin_vars (inv := fun v ml =>
                m2 = ml ∧ v = if decide (¬ z < 0) then 1#64 else 0#64); rotate_left
              · fbranch hn0 hnNz
                · have hnn : ¬ z < 0 := by
                    rw [hnegEq'] at hn0; by_cases h : z < 0 <;> simp [h] at hn0 ⊢
                  fsteps_straight; exact hJ 1#64 m2 ⟨rfl, by simp [hnn]⟩
                · have hneg : z < 0 := by
                    rw [hnegEq'] at hnNz; by_cases h : z < 0 <;> simp [h] at hnNz ⊢
                  fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by simp [hneg]⟩
              rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ _ m2 ⟨rfl, by simp [incB, hremBT, hr3]⟩
            change rnd ≠ 3#64 at hrNe3; have hJ3 := hJ; fjoin_vars (inv := incInv); rotate_left
            · fbranch hr4 hrNe4
              · change rnd = 4#64 at hr4; have hJ4 := hJ; fjoin_vars (inv := incInv); rotate_left
                · fbranch hhbNz hhb0
                  · have hhbT : hbB = true := by simp [hbB, show halfBit ≠ 0#64 from hhbNz]
                    have hJ5 := hJ; fjoin_vars (inv := incInv); rotate_left
                    · fbranch hbhNz hbh0
                      · have hbhT : bhB = true := by simp [bhB, show bh2 ≠ 0#64 from hbhNz]
                        fsteps_straight
                        exact hJ 1#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbT, hbhT]⟩
                      fbranch hqoNz hqo0
                      · have hqoT : decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1) = true :=
                          decide_eq_true (hqOddIff.mp hqoNz)
                        fsteps_straight
                        exact hJ 1#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbT, hqoT]⟩
                      have hbhF : bhB = false := by simp [bhB, show bh2 = 0#64 from hbh0]
                      have hqoF : decide ((z.natAbs / 2 ^ shift.toNat) % 2 = 1) = false :=
                        decide_eq_false fun h1 => absurd hqo0 (hqOddIff.mpr h1)
                      fsteps_straight
                      exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbT, hbhF, hqoF]⟩
                    rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ5 _ m2 ⟨rfl, rfl⟩
                  · have hhbF : hbB = false := by simp [hbB, show halfBit = 0#64 from hhb0]
                    fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremBT, hr4, hhbF]⟩
                rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ4 _ m2 ⟨rfl, rfl⟩
              · change rnd ≠ 4#64 at hrNe4; fsteps_straight
                exact hJ 0#64 m2 ⟨rfl, by simp [incB, hremBT, hrNe1, hrNe2, hrNe3, hrNe4]⟩
            rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ3 _ m2 ⟨rfl, rfl⟩
          rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ2 _ m2 ⟨rfl, rfl⟩
        rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ1 _ m2 ⟨rfl, rfl⟩
      rintro ⟨rfl, rfl⟩; fsteps_straight; exact hJ0 _ m2 ⟨rfl, rfl⟩
    · fsteps_straight
      exact hJ 0#64 m2 ⟨rfl, by simp [incB, show remB = false by rw [hremBEq, hrem0]; decide]⟩
  rintro ⟨rfl, hincEq⟩
  fjoin_vars (inv := fun _i nqF m5 => ∃ dstF : List (BitVec 64),
    dstF.length = na + 1 ∧ nqF.toNat ≤ na + 1 ∧
    limbsVal (dstF.take nqF.toNat) = z.natAbs / 2 ^ shift.toNat + (if incB then 1 else 0) ∧
    ShrOomFrame pool st srcXs dstF na R m5); rotate_left
  · fbranch hincNz hinc0
    · have hincT : incB = true := oom_shr_incB_true hincEq hincNz
      have hJInc := hJ
      fwhile_vars (μ := fun i c => (nq.toNat - i.toNat) + c.toNat)
        (inv := fun i c ml => ∃ dXs : List (BitVec 64),
          dXs.length = na + 1 ∧ i.toNat ≤ nq.toNat ∧ (c = 0#64 ∨ c = 1#64) ∧
          dXs.drop i.toNat = dstXs.drop i.toNat ∧
          limbsVal (dXs.take i.toNat) + 2 ^ (64 * i.toNat) * c.toNat =
            limbsVal (dstXs.take i.toNat) + 1 ∧ ShrOomFrame pool st srcXs dXs na R ml); rotate_left
      · fsteps_straight
        exact hJ 0#64 1#64 m2 ⟨dstXs, hdstL, Nat.zero_le _, Or.inr rfl, rfl, by simp, hm2⟩
      rintro ⟨dXs, hdL, hiLe, hc01, hdDrop, hdInv, hml⟩
      refine wp_join0 (fun mExit => ml = mExit ∧ (i.toNat = nq.toNat ∨ c = 0#64)) ?_ ?_
      · intro _ mExit ⟨rfl, hexit⟩; dsimp only [Blocks.get_here]
        fjoin_vars (inv := fun nqOut mOut => ∃ dstF : List (BitVec 64),
          dstF.length = na + 1 ∧ nqOut.toNat ≤ na + 1 ∧
          limbsVal (dstF.take nqOut.toNat) = z.natAbs / 2 ^ shift.toNat + (if incB then 1 else 0) ∧
          ShrOomFrame pool st srcXs dstF na R mOut); rotate_left
        · fbranch hcNz hc0
          · have hiEq : i.toNat = nq.toNat := hexit.resolve_right hcNz
            have hc1 : c = 1#64 := hc01.resolve_left hcNz
            have hnqD : nq.toNat < dXs.length := hdL.symm ▸ Nat.lt_succ_of_le hnqLe
            obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := nq.toNat) (v :=
              1#64) hnqD (by unfold ShrOomFrame at hml; fperm hml : (array64 dstPtr dXs ⋆ _) ml)
            fsteps_straight; rw [oom_ptr_mul8_imm]; refine wp_st_imm hok ?_; fsteps_straight
            have hnq1 : (nq + 1#64).toNat = nq.toNat + 1 :=
              oom_bv64_add1_le (Nat.lt_succ_of_le hnqLe) hnaMax
            refine hJ (nq + 1#64) _ ⟨dXs.set nq.toNat 1#64, by simp [hdL],
              by rw [hnq1]; exact Nat.succ_le_succ hnqLe,
              ?_, by unfold ShrOomFrame; fperm hml'⟩
            rw [hnq1, hincT]; simp only [↓reduceIte]
            exact oom_shr_inc_carry hnqD hdstVal (by rwa [hiEq, hc1] at hdInv)
          · fsteps_straight; refine hJ nq ml ⟨dXs, hdL, Nat.le_succ_of_le hnqLe, ?_, hml⟩
            rw [hincT]; simp only [↓reduceIte]
            exact oom_shr_inc_nocarry hiLe (hdL.symm ▸ Nat.le_succ_of_le hnqLe)
              (hdstL.symm ▸ Nat.le_succ_of_le hnqLe) hdDrop hdstVal
              (by simpa [hc0] using hdInv)
        rintro ⟨dstF, hdstFL, hnqOLe, hdstFV, hmOut⟩
        fsteps_straight; exact hJInc i nqOut mOut ⟨dstF, hdstFL, hnqOLe, hdstFV, hmOut⟩
      intro Jex hJex
      fbranch hlt hge; rotate_left
      · fsteps_straight; exact hJex ml ⟨rfl, Or.inl (Nat.le_antisymm hiLe hge)⟩
      fbranch hcNz hc0; rotate_left; · fsteps_straight; exact hJex ml ⟨rfl, Or.inr hc0⟩
      have hiLt : i.toNat < nq.toNat := hlt
      have hiNa : i.toNat < na := Nat.lt_of_lt_of_le hiLt hnqLe
      have hiD : i.toNat < dXs.length := hdL.symm ▸ Nat.lt_succ_of_lt hiNa
      have hc1 : c = 1#64 := hc01.resolve_left hcNz
      fsteps_straight; refine wp_ld (by
        rw [oom_ptr_mul8_imm]; unfold ShrOomFrame at hml
        exact loadVal_array64 hiD (fperm% hml)) ?_; fsteps_straight
      let w : BitVec 64 := dXs[i.toNat]'hiD + 1
      obtain ⟨hok, hml'⟩ := store_array64 (a := dstPtr) (xs := dXs) (i := i.toNat) (v := w)
        hiD (by unfold ShrOomFrame at hml; fperm hml : (array64 dstPtr dXs ⋆ _) ml)
      rw [oom_ptr_mul8_imm]; refine wp_st hok ?_; fsteps_straight
      fjoin_vars (inv := fun c' ml' => storeMem ml i64
        (dstPtr + BitVec.ofNat 64 (8 * i.toNat)) w = ml' ∧
        c' = if w = 0#64 then 1#64 else 0#64); rotate_left
      · fbranch hw0 hwNz
        · fsteps_straight; exact hJ 1#64 _ ⟨rfl, by have hw0' : w = 0#64 := hw0; simp [hw0']⟩
        · fsteps_straight; exact hJ 0#64 _ ⟨rfl, by have hwNz' : w ≠ 0#64 := hwNz; simp [hwNz']⟩
      rintro ⟨rfl, rfl⟩
      have hi1N := oom_shr_add1_toNat hiNa hnaMax
      obtain ⟨hdrop', hinv'⟩ :=
        oom_shr_inc_step_inv hiLt (hdL.symm ▸ Nat.le_succ_of_le hnqLe)
          (hdstL.symm ▸ Nat.le_succ_of_le hnqLe) hdDrop (by rwa [hc1] at hdInv)
      fsteps_straight
      exact hBack (i + 1#64) (if w = 0#64 then 1#64 else 0#64) _
        (by rw [hi1N, hc1]; exact oom_shr_inc_measure hiLt)
        ⟨dXs.set i.toNat w, by simp [hdL], by rw [hi1N]; exact hiLt, by split <;> simp,
          by rw [hi1N]; exact hdrop', by rw [hi1N]; exact hinv',
          by unfold ShrOomFrame; fperm hml'⟩
    · have hincF : incB = false := oom_shr_incB_false hincEq hinc0
      fsteps_straight
      exact hJ _j nq m2 ⟨dstXs, hdstL, Nat.le_succ_of_le hnqLe, by simp [hincF, hdstVal], hm2⟩
  rintro ⟨dstF, hdstFL, hnqFLe, hdstFVal, hm5⟩
  exact oom_shr_pack_tail hPackOom hwf hzNe hshPos hscrFits hsrcL hdstFL hnqFLe hnegEq
    (by simp [hbB, hhalfIff]) (by simp [bhB, hbh2Iff]) rfl hremBEq rfl hdstFVal hm5 hQ

end

end LeanQbe.T.Examples.Flint.Proofs
