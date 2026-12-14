/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsCommon
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsI128
import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProofsBn
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_copy
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_zero
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp_fixed
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_cmp
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_add
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# `GrindCheckers.Linarith.LfkProofs`: Top-Level WP Proofs & `lfkModule_ok` for `LFK1`

Proves:
- `lfk_accum_bn_wp` (directly calling `bn_zero`, `bn_trim`, `lfk_accum_hyp_bn`, `lfk_check_eq_bn`)
- `lfk_check_words_wp` (`i128` fast path + automatic `LcnfC0BigNum` fallback + direct multi-limb)
- `lfk_check_bytes_wp` (canonical 3-buffer byte-level contract)
- `lfkModule_ok : ModuleOk lfkEnv lfkModule` (`<= std3`, zero `sorry`, zero externs).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

local fc_recipe! lfk_load_imm (ptr idx hlt hm) := "
  c0_hsteps_nogrp
  refine wp_load_array64 (i := $idx) (Common.addr_mul8_imm $ptr $idx) $hlt (by fperm $hm) ?_
"

local fc_recipe! lfk_call (h spec) := "
  c0_hsteps_nogrp
  apply wp_call_of_spec
  apply $h
  dsimp only [$spec, vals, Tup.map, Arg.val]
"

local fc_recipe! lfk_err (h1 h2 err) := "
  fbranch $h1 $h2
  · c0_hsteps; exact $err
"

/-! ## 1. Bit-Packing, Arithmetic & Workspace Helpers -/

private theorem bv64_shr32_toNat (x : BitVec 64) :
    (x >>> (32 : BitVec 64)).toNat = x.toNat / 2 ^ 32 := by wnf_omega

private theorem bv64_and_u32_toNat (x : BitVec 64) :
    (x &&& (4294967295 : BitVec 64)).toNat = x.toNat % 2 ^ 32 := by wnf_omega

private theorem bv64_shr3_toNat {bv : BitVec 64} {n : Nat} (h : bv.toNat = n) :
    (bv >>> (3 : BitVec 64)).toNat = n / 8 :=
  h ▸ LeanQbe.T.FC.Wnf.toNat_ushiftRight_bv bv 3#64

private theorem div8_lt58 {n : Nat} (h : n < 2 ^ 60) : n / 8 < 2 ^ 58 := by omega

private theorem addr_add1_mul8 (p x : BitVec 64) :
    p + (x + 1) * 8 = p + BitVec.ofNat 64 (8 * (x.toNat + 1)) := by
  conv => lhs; rw [LeanQbe.T.FC.Wnf.bv_ofNat_toNat_eq x]
  rw [BitVec.mul_comm, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]

private theorem lfk_w1_addr (workPtr : BitVec 64) {a b : BitVec 64} {na nb : Nat}
    (ha : a.toNat = na) (hb : b.toNat = nb) :
    workPtr + a * 8 + b * 8 + (1 : BitVec 64) * 8 =
      workPtr + BitVec.ofNat 64 (8 * (na + nb + 1)) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_mul, ← BitVec.add_mul, BitVec.mul_comm,
    LeanQbe.T.FC.Wnf.bv_ofNat_toNat_eq a, LeanQbe.T.FC.Wnf.bv_ofNat_toNat_eq b, ha, hb,
    show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.add_assoc]

private theorem bv64_add1_lt {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 :=
  (BitVec.toNat_add x 1).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hx hn))

private theorem bv64_add2_eq {x y : BitVec 64} {nx ny : Nat}
    (hx : x.toNat = nx) (hy : y.toNat = ny) (h : nx + ny < 2 ^ 64) :
    (x + y).toNat = nx + ny := by
  rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt h]

private theorem bv64_sub_le_fit {cIdx clenW wlimbs : BitVec 64} {n : Nat}
    (hcl : clenW.toNat = n) (hfit : n < 2 ^ 58) (hc_lt : cIdx.toNat < n)
    (hrem : wlimbs.toNat ≤ (clenW - (cIdx + 1)).toNat) :
    cIdx.toNat + 1 + wlimbs.toNat ≤ n := by
  have hc1 := bv64_add1_lt hc_lt (Nat.lt_trans hfit (by decide))
  rw [bv64_sub_toNat _ _ (by rw [hcl, hc1]; exact hc_lt), hcl, hc1] at hrem
  have := Nat.add_le_add_left hrem (cIdx.toNat + 1)
  rwa [Nat.add_sub_cancel' hc_lt] at this

private theorem bv64_pos_of_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat := by wnf_omega

private theorem bv64_add_two_eq {x y : BitVec 64} (h : x = 2 + y) (hy : y.toNat ≤ 0x100000) :
    x.toNat = 2 + y.toNat := by wnf_omega

private theorem bv64_or_shl_toNat {s : BitVec 64} {k : Nat} (hs : s.toNat = k) (hk : k ≤ 64)
    (x y : BitVec 64) (hx : x.toNat < 2 ^ k) :
    (x ||| (y <<< s)).toNat = x.toNat + 2 ^ k * (y.toNat % 2 ^ (64 - k)) := by
  have hpow : (2 ^ 64 : Nat) = 2 ^ k * 2 ^ (64 - k) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hk]
  rw [BitVec.toNat_or, LeanQbe.T.FC.Wnf.toNat_shiftLeft_bv, hs, hpow, Nat.mul_mod_mul_left,
    LeanQbe.T.FC.Wnf.nat_or_eq_add_of_lt_mod hx (Nat.mul_mod_right _ _)]

private theorem meta_pack_lo (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat % 2 ^ 32 = nVarsBv.toNat := by
  rw [bv64_or_shl_toNat (k := 32) rfl (by decide) nVarsBv accCapBv hnv,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hnv]

private theorem meta_pack_hi (nVarsBv accCapBv : BitVec 64)
    (hnv : nVarsBv.toNat < 2 ^ 32) (hcap : accCapBv.toNat < 2 ^ 32) :
    (nVarsBv ||| (accCapBv <<< (32 : BitVec 64))).toNat / 2 ^ 32 = accCapBv.toNat := by
  rw [bv64_or_shl_toNat (k := 32) rfl (by decide) nVarsBv accCapBv hnv,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hnv, Nat.zero_add,
    Nat.mod_eq_of_lt hcap]

private theorem wdesc_pack_neg (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))) &&& 1#64 = wneg := by
  have hlt : wneg.toNat < 2 ^ 1 := by rcases hwn with rfl | rfl <;> decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, bv64_or_shl_toNat (k := 1) rfl (by decide) wneg wlimbs hlt,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem wdesc_pack_limbs (wneg wlimbs : BitVec 64)
    (hwn : wneg = 0#64 ∨ wneg = 1#64) (hwl : wlimbs.toNat < 2 ^ 63) :
    (wneg ||| (wlimbs <<< (1 : BitVec 64))).toNat / 2 = wlimbs.toNat := by
  have hlt : wneg.toNat < 2 ^ 1 := by rcases hwn with rfl | rfl <;> decide
  rw [bv64_or_shl_toNat (k := 1) rfl (by decide) wneg wlimbs hlt,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.mod_eq_of_lt hwl]

/-- Compact memory predicate for the 9-slice `lfk_accum_bn` workspace. -/
private def LfkBnMem (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop) (nVars accCap : Nat)
    (posWs negWs plenWs nlenWs coeffWs w1Ws prodWs sumWs : List (BitVec 64)) : Mem 64 → Prop :=
  let nvCap := nVars * accCap
  array64 probPtr pws ⋆ array64 certPtr cws ⋆
  array64 workPtr posWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w1Ws ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sumWs ⋆
  array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))) tail0 ⋆ R

/-- Length constraints for the 8 mutable slices of `LfkBnMem`. -/
private def LfkBnLens (nVars accCap : Nat)
    (posWs negWs plenWs nlenWs coeffWs w1Ws prodWs sumWs : List (BitVec 64)) : Prop :=
  posWs.length = nVars * accCap ∧ negWs.length = nVars * accCap ∧
  plenWs.length = nVars ∧ nlenWs.length = nVars ∧
  coeffWs.length = 1 ∧ w1Ws.length = 1 ∧
  prodWs.length = accCap ∧ sumWs.length = accCap

private theorem lfk_bn_lens_of_need (wws : List (BitVec 64)) {nVars accCap : Nat}
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wws.length) :
    let nvCap := nVars * accCap
    LfkBnLens nVars accCap (wws.take nvCap) ((wws.drop nvCap).take nvCap)
      ((wws.drop (2 * nvCap)).take nVars) ((wws.drop (2 * nvCap + nVars)).take nVars)
      ((wws.drop (2 * nvCap + 2 * nVars)).take 1)
      ((wws.drop (2 * nvCap + 2 * nVars + 1)).take 1)
      ((wws.drop (2 * nvCap + 2 * nVars + 2)).take accCap)
      ((wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap) := by
  let nvCap := nVars * accCap
  have h7 : 2 * nvCap + 2 * nVars + 2 + accCap + accCap ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap + 2 * nVars + 2), ← Nat.two_mul accCap]; exact hneed
  have h6 := Nat.le_trans (Nat.le_add_right _ _) h7
  have h5 : 2 * nvCap + 2 * nVars + 1 + 1 ≤ wws.length := Nat.le_trans (Nat.le_add_right _ _) h6
  have h4 := Nat.le_trans (Nat.le_add_right _ _) h5
  have h3 : 2 * nvCap + nVars + nVars ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap), ← Nat.two_mul nVars]
    exact Nat.le_trans (Nat.le_add_right _ 1) h4
  have h2 := Nat.le_trans (Nat.le_add_right _ _) h3
  have h1 : nvCap + nvCap ≤ wws.length := by
    rw [← Nat.two_mul nvCap]; exact Nat.le_trans (Nat.le_add_right _ nVars) h2
  exact ⟨List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ nvCap) h1),
    take_drop_length _ _ _ h1, take_drop_length _ _ _ h2, take_drop_length _ _ _ h3,
    take_drop_length _ _ _ h4, take_drop_length _ _ _ h5, take_drop_length _ _ _ h6,
    take_drop_length _ _ _ h7⟩

/-- Re-assemble the 9-piece `lfk_accum_bn` workspace into `array64 workPtr wws'`. -/
private theorem lfk_bn_rework {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap wlen : Nat}
    (hfit : wlen < 2 ^ 58)
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wlen)
    (hl : LfkBnLens nVars accCap s0 s1 s2 s3 s4 s5 s6 s7)
    (htl : tail0.length = wlen - (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap))
    (hm' : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 m') :
    ∃ wws' : List (BitVec 64), wws'.length = wlen ∧
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' := by
  rcases hl with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  let nvCap := nVars * accCap
  have hsum : s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + tail0.length = wlen := by
    rw [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, htl]
    rw [← Nat.two_mul nvCap, Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars,
      Nat.add_assoc (2 * nvCap + 2 * nVars) 1 1,
      Nat.add_assoc (2 * nvCap + 2 * nVars + 2) accCap accCap, ← Nat.two_mul accCap]
    exact Nat.add_sub_cancel' hneed
  have hwlen : (s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ tail0).length = wlen := by
    simp only [List.length_append]; exact hsum
  have hfit8 : 8 * (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length +
      s6.length + s7.length + tail0.length) ≤ 2 ^ 64 := hsum.symm ▸ mul8_le_2p64 hfit
  refine ⟨s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ tail0, hwlen, ?_⟩
  have hu := unsplit_bn_work workPtr s0 s1 s2 s3 s4 s5 s6 s7 tail0 nVars accCap
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hfit8
  dsimp only [LfkBnMem] at hm'
  dsimp only at hu
  rw [← hu]; fperm hm'

private theorem plen_nlen_join (workPtr : BitVec 64) (nvCap nVars : Nat)
    (a b : List (BitVec 64)) (ha : a.length = nVars) (hb : b.length = nVars)
    (hfit : 2 * nVars < 2 ^ 58) :
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) a ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) b) =
    array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (a ++ b) := by
  have hab_len : (a ++ b).length = 2 * nVars := by
    rw [List.length_append, ha, hb, Nat.two_mul]
  have hle : nVars ≤ (a ++ b).length := by rw [hab_len, Nat.two_mul]; exact Nat.le_add_right _ _
  have hfit8 : 8 * (a ++ b).length ≤ 2 ^ 64 := hab_len.symm ▸ mul8_le_2p64 hfit
  have hsp := array64_split (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (a ++ b) nVars hle hfit8
  have htk : (a ++ b).take nVars = a := by rw [← ha, List.take_left]
  have hdr : (a ++ b).drop nVars = b := by rw [← ha, List.drop_left]
  have haddr : workPtr + BitVec.ofNat 64 (8 * (2 * nvCap)) + BitVec.ofNat 64 (8 * nVars) =
      workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  rw [htk, hdr, haddr] at hsp; exact hsp.symm

private theorem list_replicate_add {α : Type} (a b : Nat) (x : α) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem plen_nlen_zero_split (workPtr : BitVec 64) (nvCap nVars : Nat)
    (hfit : 2 * nVars < 2 ^ 58) :
    array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (List.replicate (2 * nVars) 0#64) =
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (List.replicate nVars 0#64) ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars)))
       (List.replicate nVars 0#64)) := by
  rw [Nat.two_mul nVars, list_replicate_add]
  exact (plen_nlen_join workPtr nvCap nVars _ _ List.length_replicate List.length_replicate
    hfit).symm

/-- Re-insert a sliced chunk of `cert` back into `LfkBnMem`. -/
private theorem lfk_bn_cert_unslice {probPtr certPtr workPtr : BitVec 64}
    {pws cws w1Ws tail0 pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap ci wl : Nat}
    (hfit : ci + wl ≤ cws.length) (hcfit : cws.length < 2 ^ 58)
    (hm' :
      (array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
       array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       array64 probPtr pws ⋆
       (array64 certPtr (cws.take ci) ⋆
        array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl)) ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m') :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos1 neg1 pl1 nl1 cf1 w1Ws pr1 sm1 m' := by
  have hcsl := array64_slice certPtr cws ci wl hfit (mul8_le_2p64 hcfit)
  dsimp only [LfkBnMem]
  rw [hcsl]; fperm hm'

/-- Re-insert a sliced chunk of `prob` back after `lfk_accum_hyp_bn`. -/
private theorem lfk_bn_prob_unslice {probPtr wptr workPtr : BitVec 64}
    {pws wSlice pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {m1 : Mem 64} {nVars accCap pi len : Nat}
    (hfit : pi + len ≤ pws.length) (hpfit : pws.length < 2 ^ 58)
    (hm1_sl :
      (array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
       array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       (array64 probPtr (pws.take pi) ⋆
        array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len)) ⋆ RF)) m1) :
    (array64 wptr wSlice ⋆ array64 workPtr pos1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) sm1 ⋆
     array64 probPtr pws ⋆ RF) m1 := by
  have hpsl := array64_slice probPtr pws pi len hfit (mul8_le_2p64 hpfit)
  rw [hpsl]; fperm hm1_sl

private theorem lfk_bn_prob_pre {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat}
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    ∃ F : Mem 64 → Prop, (array64 probPtr pws ⋆ F) ml := by
  dsimp only [LfkBnMem] at hm
  exact ⟨_, by fperm hm⟩

private theorem lfk_bn_cert_pre {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat}
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    ∃ F : Mem 64 → Prop, (array64 certPtr cws ⋆ F) ml := by
  dsimp only [LfkBnMem] at hm
  exact ⟨_, by fperm hm⟩

private theorem lfk_bn_w1_pre {probPtr certPtr workPtr w1Addr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat}
    (ha_w1 : w1Addr =
      workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1)))
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 w1Addr s5 ⋆
     (array64 workPtr s0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
        s7 ⋆
      array64 probPtr pws ⋆
      (array64 certPtr cws ⋆
       array64
         (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
         tail0 ⋆ R))) ml := by
  rw [ha_w1]; dsimp only [LfkBnMem] at hm; fperm hm

private theorem lfk_bn_re_w1 {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 w1Ws1 pos1 neg1 pl1 nl1 cf1 pr1 sm1 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64} {nVars accCap : Nat}
    (hm' :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w1Ws1 ⋆
       array64 workPtr pos1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) pl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) nl1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) cf1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) pr1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         sm1 ⋆
       array64 probPtr pws ⋆
       (array64 certPtr cws ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m') :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m' := by
  dsimp only [LfkBnMem]; fperm hm'

private theorem lfk_bn_cert_slice {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap ci wl : Nat}
    (hfit : ci + wl ≤ cws.length) (hcfit : cws.length < 2 ^ 58)
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 (certPtr + BitVec.ofNat 64 (8 * ci)) ((cws.drop ci).take wl) ⋆
     array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     array64 probPtr pws ⋆
     (array64 certPtr (cws.take ci) ⋆
      array64 (certPtr + BitVec.ofNat 64 (8 * (ci + wl))) (cws.drop (ci + wl)) ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) ml := by
  dsimp only [LfkBnMem] at hm
  rw [array64_slice certPtr cws ci wl hfit (mul8_le_2p64 hcfit)] at hm
  fperm hm

private theorem lfk_bn_prob_slice {probPtr wptr workPtr : BitVec 64}
    {pws wSlice s0 s1 s2 s3 s4 s6 s7 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {mw : Mem 64} {nVars accCap pi len : Nat}
    (hfit : pi + len ≤ pws.length) (hpfit : pws.length < 2 ^ 58)
    (hm :
      (array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         s7 ⋆
       array64 probPtr pws ⋆ RF) mw) :
    (array64 (probPtr + BitVec.ofNat 64 (8 * pi)) ((pws.drop pi).take len) ⋆
     array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
     (array64 probPtr (pws.take pi) ⋆
      array64 (probPtr + BitVec.ofNat 64 (8 * (pi + len))) (pws.drop (pi + len)) ⋆ RF)) mw := by
  rw [array64_slice probPtr pws pi len hfit (mul8_le_2p64 hpfit)] at hm
  fperm hm

private theorem lfk_bn_eq_mem {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 s0 s1 s2 s3 s4 s5 s6 s7 : List (BitVec 64)}
    {R : Mem 64 → Prop} {ml : Mem 64} {nVars accCap : Nat}
    (hm : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      s0 s1 s2 s3 s4 s5 s6 s7 ml) :
    (array64 workPtr s0 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
     array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
     (array64 probPtr pws ⋆ array64 certPtr cws ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) s5 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) ml := by
  dsimp only [LfkBnMem] at hm; fperm hm

private theorem lfk_bn_trim_mem {probPtr wptr workPtr : BitVec 64}
    {pws wSlice s0 s1 s2 s3 s4 s6 s7 : List (BitVec 64)}
    {RF : Mem 64 → Prop} {mw : Mem 64} {nVars accCap : Nat}
    (hm :
      (array64 wptr wSlice ⋆ array64 workPtr s0 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
         s7 ⋆
       array64 probPtr pws ⋆ RF) mw) :
    (array64 wptr wSlice ⋆
     (array64 workPtr s0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) s1 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap)))) s2 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + nVars))) s3 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) s4 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) s6 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap))) s7 ⋆
      array64 probPtr pws ⋆ RF)) mw := by fperm hm

private theorem lfk_bn_zero_mem {probPtr certPtr workPtr : BitVec 64}
    {pws cws wws : List (BitVec 64)} {R : Mem 64 → Prop} {mem : Mem 64} {nVars accCap : Nat}
    (hneed : 2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap ≤ wws.length)
    (hwfit : wws.length < 2 ^ 58)
    (hnvFit : 2 * nVars < 2 ^ 58)
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) mem) :
    let nvCap := nVars * accCap
    let pos0 := wws.take nvCap
    let neg0 := (wws.drop nvCap).take nvCap
    let plen0 := (wws.drop (2 * nvCap)).take nVars
    let nlen0 := (wws.drop (2 * nvCap + nVars)).take nVars
    let coeff0 := (wws.drop (2 * nvCap + 2 * nVars)).take 1
    let w10 := (wws.drop (2 * nvCap + 2 * nVars + 1)).take 1
    let prod0 := (wws.drop (2 * nvCap + 2 * nVars + 2)).take accCap
    let sum0 := (wws.drop (2 * nvCap + 2 * nVars + 2 + accCap)).take accCap
    let tail0 := wws.drop (2 * nvCap + 2 * nVars + 2 + 2 * accCap)
    (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) (plen0 ++ nlen0) ⋆
     (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeff0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))) w10 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prod0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sum0 ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap)))
        tail0 ⋆ R)) mem := by
  intro nvCap pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0 tail0
  have hwsp := split_bn_work workPtr wws nVars accCap hneed (mul8_le_2p64 hwfit)
  rw [hwsp] at hm
  have hle_nl : 2 * nvCap + nVars + nVars ≤ wws.length := by
    rw [Nat.add_assoc (2 * nvCap) nVars nVars, ← Nat.two_mul nVars]
    exact Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_trans (Nat.le_add_right _ (2 * accCap)) hneed)
  have hle_pl : 2 * nvCap + nVars ≤ wws.length :=
    Nat.le_trans (Nat.le_add_right _ nVars) hle_nl
  have hpl_len : plen0.length = nVars := take_drop_length wws (2 * nvCap) nVars hle_pl
  have hnl_len : nlen0.length = nVars := take_drop_length wws (2 * nvCap + nVars) nVars hle_nl
  rw [← plen_nlen_join workPtr nvCap nVars plen0 nlen0 hpl_len hnl_len hnvFit]
  dsimp only [nvCap, pos0, neg0, plen0, nlen0, coeff0, w10, prod0, sum0, tail0] at hm ⊢
  fperm hm

private theorem lfk_bn_zero_post {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 pos0 neg0 coeff0 w10 prod0 sum0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {nVars accCap : Nat}
    (hfit : 2 * nVars < 2 ^ 58)
    (hm0 :
      (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap))))
        (List.replicate (2 * nVars) 0#64) ⋆
       (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr pos0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (nVars * accCap))) neg0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars))) coeff0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1))) w10 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2))) prod0 ⋆
        array64 (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + accCap)))
          sum0 ⋆
        array64
          (workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 2 + 2 * accCap)))
          tail0 ⋆ R)) m0) :
    LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos0 neg0 (List.replicate nVars 0#64) (List.replicate nVars 0#64)
      coeff0 w10 prod0 sum0 m0 := by
  rw [plen_nlen_zero_split workPtr (nVars * accCap) nVars hfit] at hm0
  dsimp only [LfkBnMem]; fperm hm0

private theorem lfk_bn_need_le {wlenW nVarsBv accCapBv : BitVec 64} {wwsLen : Nat}
    (hwl : wlenW.toNat = wwsLen) (hnv : nVarsBv.toNat ≤ 0x100000) (hcap : accCapBv.toNat ≤ 1026)
    (hneed_ok : BitVec.ult wlenW ((2 : BitVec 64) * (nVarsBv * accCapBv) +
      (2 : BitVec 64) * nVarsBv + 2 + (2 : BitVec 64) * accCapBv) = false) :
    let nvCap := nVarsBv.toNat * accCapBv.toNat
    (nVarsBv * accCapBv).toNat = nvCap ∧
    ((2 : BitVec 64) * (nVarsBv * accCapBv)).toNat = 2 * nvCap ∧
    ((2 : BitVec 64) * nVarsBv).toNat = 2 * nVarsBv.toNat ∧
    2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat ≤ wwsLen := by
  wnf_bv

private theorem lfk_bn_dw_bits (dw : BitVec 64) :
    ((dw &&& 1#64) = 0#64 ∨ (dw &&& 1#64) = 1#64) ∧
    (dw >>> (1 : BitVec 64)).toNat < 2 ^ 63 := by
  have h1 : (dw &&& 1#64).toNat = dw.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨(Nat.mod_two_eq_zero_or_one dw.toNat).imp (fun h => BitVec.eq_of_toNat_eq (h1.trans h))
    (fun h => BitVec.eq_of_toNat_eq (h1.trans h)), ?_⟩
  rw [LeanQbe.T.FC.Wnf.toNat_ushiftRight_bv]
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le dw.isLt (by decide : 2 ^ 64 ≤ 2 ^ 63 * 2 ^ 1))

private theorem lfk_bn_guard_bounds {maxLimbsBv accCapBv : BitVec 64}
    (hac1 : accCapBv = maxLimbsBv + 2#64)
    (_hml_nz : maxLimbsBv ≠ 0#64)
    (hml_le : BitVec.ult (1024 : BitVec 64) maxLimbsBv = false) :
    2 ≤ accCapBv.toNat ∧ accCapBv.toNat ≤ 1026 := by
  have hle := le_of_ult_false hml_le
  have hadd : accCapBv.toNat = maxLimbsBv.toNat + 2 := by rw [hac1]; wnf_omega
  rw [hadd]; exact ⟨Nat.le_add_left 2 _, Nat.add_le_add_right hle 2⟩

private def LfkBnLoopInv (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVars nHyps accCap : Nat) :
    Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
  fun (h, pIdx, cIdx, hasStrict, ()) ml =>
    ∃ (posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64))
      (hs : List LinHyp) (ws : List Int),
      h.toNat ≤ nHyps ∧ pIdx.toNat ≤ pws.length ∧ cIdx.toNat ≤ cws.length ∧
      LfkBnLens nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml ∧
      decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat) ∧
      hs.length = h.toNat ∧ ws.length = h.toNat ∧
      (∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVars) ∧
      (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
      (hasStrict = 0#64 ∨ hasStrict = 1#64) ∧
      (hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
        (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
      (∀ v < nVars,
        (plenWs'.getD v 0#64).toNat ≤ accCap ∧
        (nlenWs'.getD v 0#64).toNat ≤ accCap ∧
        accValBn posWs' negWs' plenWs' nlenWs' v accCap = weightedCoeff hs ws v)

private def LfkBnWeightPost (probPtr certPtr workPtr : BitVec 64)
    (pws cws tail0 : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVars accCap : Nat)
    (posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' : List (BitVec 64)) :
    Tup Val [i64, i64, i64, i64] → Mem 64 → Prop :=
  let nvCap := nVars * accCap
  let negPtr := workPtr + BitVec.ofNat 64 (8 * nvCap)
  let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
  let nlenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))
  let coeffPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))
  let prodPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))
  let sumPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))
  fun (cIdx', wptr, wneg, wlimbs, ()) m_w =>
    ∃ (w1Ws1 wSlice : List (BitVec 64)) (RF : Mem 64 → Prop),
      w1Ws1.length = 1 ∧ cIdx'.toNat ≤ cws.length ∧
      (wneg = 0#64 ∨ wneg = 1#64) ∧
      wlimbs.toNat ≤ wSlice.length ∧ wlimbs.toNat + 1 ≤ accCap ∧
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
        posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws1 prodWs' sumWs' m_w ∧
      (array64 wptr wSlice ⋆
       array64 workPtr posWs' ⋆ array64 negPtr negWs' ⋆
       array64 plenPtr plenWs' ⋆ array64 nlenPtr nlenWs' ⋆
       array64 coeffPtr coeffWs' ⋆ array64 prodPtr prodWs' ⋆ array64 sumPtr sumWs' ⋆
       array64 probPtr pws ⋆ RF) m_w ∧
      (∀ pos1 neg1 pl1 nl1 cf1 pr1 sm1 m',
        (array64 wptr wSlice ⋆
         array64 workPtr pos1 ⋆ array64 negPtr neg1 ⋆
         array64 plenPtr pl1 ⋆ array64 nlenPtr nl1 ⋆
         array64 coeffPtr cf1 ⋆ array64 prodPtr pr1 ⋆ array64 sumPtr sm1 ⋆
         array64 probPtr pws ⋆ RF) m' →
        LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
          pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m')

private theorem lfk_bn_weight_post_fl0 {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {R : Mem 64 → Prop} {nVars accCap : Nat} {cIdx wmag wneg wl : BitVec 64} {m_w1 : Mem 64}
    (hw1l : w1Ws'.length = 1) (hcl' : cIdx.toNat ≤ cws.length)
    (hwneg01 : wneg = 0#64 ∨ wneg = 1#64)
    (hwl1 : wl.toNat ≤ 1) (hcapGe : 2 ≤ accCap)
    (hm_w1 :
      let nvCap := nVars * accCap
      let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))
      let tailPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))
      (array64 w1Ptr (w1Ws'.set 0 wmag) ⋆
       (array64 workPtr posWs' ⋆
        (array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs' ⋆
         (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs' ⋆
          (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs' ⋆
           (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs' ⋆
            (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs' ⋆
             (array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap)))
               sumWs' ⋆
              (array64 probPtr pws ⋆
               (array64 certPtr cws ⋆ (array64 tailPtr tail0 ⋆ R))))))))))) m_w1) :
    LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVars accCap
      posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs'
      (cIdx, workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCap) + 2 * nVars + 1)),
        wneg, wl, ()) m_w1 := by
  let nvCap := nVars * accCap
  let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))
  let tailPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCap))
  let w1Ws1 := w1Ws'.set 0 wmag
  have hw1l1 : w1Ws1.length = 1 := by simp only [w1Ws1, List.length_set, hw1l]
  have hm_sl : (array64 w1Ptr w1Ws1 ⋆
      array64 workPtr posWs' ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs' ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs' ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVars))) nlenWs' ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars))) coeffWs' ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2))) prodWs' ⋆
      array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + accCap))) sumWs' ⋆
      array64 probPtr pws ⋆
      (array64 certPtr cws ⋆ array64 tailPtr tail0 ⋆ R)) m_w1 := by
    dsimp only at hm_w1; fperm hm_w1
  exact ⟨w1Ws1, w1Ws1, array64 certPtr cws ⋆ array64 tailPtr tail0 ⋆ R,
    hw1l1, hcl', hwneg01, hw1l1.symm ▸ hwl1,
    Nat.le_trans (Nat.add_le_add_right hwl1 1) hcapGe,
    lfk_bn_re_w1 hm_sl, hm_sl, fun _ _ _ _ _ _ _ _ hm' => lfk_bn_re_w1 hm'⟩

private theorem lfk_bn_weight_post_flnz {probPtr certPtr clenW workPtr accCapBv cIdx : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {R : Mem 64 → Prop} {nVars : Nat} {ml : Mem 64}
    (hcl : clenW.toNat = cws.length) (hcfit : cws.length < 2 ^ 58)
    (hw1l : w1Ws'.length = 1) (hc_lt : cIdx.toNat < cws.length)
    (hcap_le : ((cws[cIdx.toNat]'hc_lt) >>> (1 : BitVec 64) + 1).toNat ≤ accCapBv.toNat)
    (hrem_le : ((cws[cIdx.toNat]'hc_lt) >>> (1 : BitVec 64)).toNat ≤ (clenW - (cIdx + 1)).toNat)
    (hml : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml) :
    let dw := cws[cIdx.toNat]'hc_lt
    LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs'
      (cIdx + 1 + dw >>> (1 : BitVec 64), certPtr + (cIdx + 1) * 8,
        dw &&& 1#64, dw >>> (1 : BitVec 64), ()) ml := by
  let nvCap := nVars * accCapBv.toNat
  let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 1))
  let tailPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVars + 2 + 2 * accCapBv.toNat))
  let dw := cws[cIdx.toNat]'hc_lt
  let wneg := dw &&& 1#64
  let wlimbs := dw >>> (1 : BitVec 64)
  obtain ⟨hwneg01, hwl_lt63⟩ := lfk_bn_dw_bits dw
  have hwl_cap : wlimbs.toNat + 1 ≤ accCapBv.toNat :=
    bv64_add1_lt hwl_lt63 (by decide) ▸ hcap_le
  have hc1 : (cIdx + 1).toNat = cIdx.toNat + 1 :=
    bv64_add1_lt hc_lt (Nat.lt_trans hcfit (by decide))
  have hwl_fit : cIdx.toNat + 1 + wlimbs.toNat ≤ cws.length :=
    bv64_sub_le_fit hcl hcfit hc_lt hrem_le
  have hptr_w : certPtr + (cIdx + 1) * 8 =
      certPtr + BitVec.ofNat 64 (8 * (cIdx.toNat + 1)) := addr_add1_mul8 certPtr cIdx
  let wSlice := (cws.drop (cIdx.toNat + 1)).take wlimbs.toNat
  have hwsl_len : wSlice.length = wlimbs.toNat :=
    take_drop_length cws (cIdx.toNat + 1) wlimbs.toNat hwl_fit
  have hc_next : (cIdx + 1 + wlimbs).toNat = cIdx.toNat + 1 + wlimbs.toNat :=
    bv64_add2_eq hc1 rfl (Nat.lt_of_le_of_lt hwl_fit (Nat.lt_trans hcfit (by decide)))
  exact ⟨w1Ws', wSlice,
    array64 certPtr (cws.take (cIdx.toNat + 1)) ⋆
    array64 (certPtr + BitVec.ofNat 64 (8 * (cIdx.toNat + 1 + wlimbs.toNat)))
      (cws.drop (cIdx.toNat + 1 + wlimbs.toNat)) ⋆
    array64 w1Ptr w1Ws' ⋆ array64 tailPtr tail0 ⋆ R,
    hw1l, by rw [hc_next]; exact hwl_fit, hwneg01, hwsl_len ▸ Nat.le_refl _, hwl_cap, hml,
    by rw [hptr_w]; exact lfk_bn_cert_slice hwl_fit hcfit hml,
    fun pos1 neg1 pl1 nl1 cf1 pr1 sm1 m' hm' => by
      rw [hptr_w] at hm'; exact lfk_bn_cert_unslice hwl_fit hcfit hm'⟩

private theorem lfk_accum_bn_read_weight_fl0 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr w1Addr accCapBv h cIdx : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {R : Mem 64 → Prop} {nVars nHyps : Nat} {ml : Mem 64}
    {Jw : Cont [i64, i64, i64, i64]}
    (hc_len : cws.length = 2 + nHyps) (hcfit : cws.length < 2 ^ 58)
    (hcapGe : 2 ≤ accCapBv.toNat) (hcl' : cIdx.toNat ≤ cws.length)
    (hw1l : w1Ws'.length = 1) (hh_lt' : h.toNat < nHyps)
    (ha_w1 : w1Addr =
      workPtr + BitVec.ofNat 64 (8 * (2 * (nVars * accCapBv.toNat) + 2 * nVars + 1)))
    (hml : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' ml)
    (hJw : ∀ x m, LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVars accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs' x m → Jw x m) :
    wp Γ Q X
      (Expr.load i64 (Arg.var (certPtr + (2 + h) * 8)) fun ld =>
        Expr.let_ (op2 (.lshr i64) (Arg.var ld) (Arg.imm 63#64)) fun p =>
        Expr.group (fun _ => Blocks.cons (fun (p_1 : Tup Val [i64]) =>
          Expr.let_ (op2 (.mul i64) (Arg.imm 0#64) (Arg.imm 8#64)) fun p_2 =>
          Expr.let_ (op2 (.add i64) (Arg.var w1Addr) (Arg.var p_2.fst)) fun p_3 =>
          Expr.store (Arg.var p_1.fst) (Arg.var p_3.fst)
            (Expr.group (fun _ => Blocks.cons (fun (p_4 : Tup Val [i64]) =>
              Expr.jump Jw (Arg.var cIdx, Arg.var w1Addr,
                Arg.var p.fst, Arg.var p_4.fst, ())) Blocks.nil)
              fun Js =>
              Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p_1.fst) (Arg.imm 0#64)) fun pc =>
              Expr.jnz (Arg.var pc.fst) (Expr.jump Js.fst (Arg.imm 0#64, ()))
                (Expr.jump Js.fst (Arg.imm 1#64, ())))) Blocks.nil)
          fun Js =>
          Expr.let_ (op2 (.cmp .ne i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun pc =>
          Expr.jnz (Arg.var pc.fst)
            (Expr.let_ (op2 (.sub i64) (Arg.imm 0#64) (Arg.var ld)) fun ps =>
              Expr.jump Js.fst (Arg.var ps.fst, ()))
            (Expr.jump Js.fst (Arg.var ld, ()))) ml := by
  have h2h_lt : 2 + h.toNat < cws.length := by omega
  have h2h_fit : (2 : BitVec 64).toNat + h.toNat < 2 ^ 64 :=
    Nat.lt_trans h2h_lt (Nat.lt_trans hcfit (by decide))
  let wraw := cws[2 + h.toNat]'h2h_lt
  let wneg := wraw >>> (63 : BitVec 64)
  have hwneg01 : wneg = 0#64 ∨ wneg = 1#64 := bv_shr63_eq wraw
  obtain ⟨_, hml_c⟩ := lfk_bn_cert_pre hml
  refine wp_load_array64 (i := 2 + h.toNat) (Common.addr_add_mul8 certPtr 2 h h2h_fit)
    h2h_lt hml_c ?_
  clear hml_c
  c0_hsteps_nogrp
  fjoin_tup (fun (wm : Tup Val [i64]) m' => m' = ml ∧
    wm.1 = (if wneg ≠ 0#64 then 0#64 - wraw else wraw))
  · rintro ⟨wmag, ⟨⟩⟩ m_wm ⟨hm_wm, _⟩; subst m_wm
    change BitVec 64 at wmag
    have h0_w1 : 0 < w1Ws'.length := hw1l ▸ Nat.zero_lt_one
    have hml_w1 := lfk_bn_w1_pre ha_w1 hml
    c0_hsteps_nogrp
    refine wp_store_array64 (i := 0) (Common.addr_mul8_imm w1Addr 0) h0_w1 hml_w1
      fun m_w1 hm_w1 => ?_
    fjoin_tup (fun (wl : Tup Val [i64]) m' => m' = m_w1 ∧ wl.1.toNat ≤ 1)
    · rintro ⟨wl, ⟨⟩⟩ m_wl ⟨hm_wl, hwl1⟩; subst m_wl
      change BitVec 64 at wl
      dsimp only at hwl1
      c0_hsteps
      change Jw (cIdx, w1Addr, wneg, wl, ()) m_w1
      dsimp only [Arg.val] at hm_w1
      rw [ha_w1] at hm_w1 ⊢
      exact hJw _ m_w1
        (lfk_bn_weight_post_fl0 (wmag := wmag) hw1l hcl' hwneg01 hwl1 hcapGe
          (by dsimp only; fperm hm_w1))
    · intro ⟨Jwl, ⟨⟩⟩ hJwl
      fbranch hwm0 hwm_nz
      · c0_hsteps; exact hJwl (0#64, ()) _ ⟨rfl, Nat.zero_le 1⟩
      · c0_hsteps; exact hJwl (1#64, ()) _ ⟨rfl, Nat.le_refl 1⟩
  · intro ⟨Jwm, ⟨⟩⟩ hJwm
    fbranch hne heq
    · c0_hsteps
      refine hJwm (0 - wraw, ()) ml ⟨rfl, ?_⟩
      change 0#64 - wraw = _
      simp only [eq_true (show wneg ≠ 0#64 from hne), ↓reduceIte]
    · c0_hsteps
      refine hJwm (wraw, ()) ml ⟨rfl, ?_⟩
      dsimp only
      simp only [eq_false (show ¬ wneg ≠ 0#64 from fun h => h heq), ↓reduceIte]

private theorem lfk_accum_bn_hyp_call_step {Γ : Env}
    (hHyp : Γ.Has "lfk_accum_hyp_bn" lfkAccumHypBnSpec)
    {Q : Post [i64]} {X : XPost}
    {probPtr certPtr workPtr nVarsBv accCapBv h pIdx cIdx' hasStrict hasStrict' : BitVec 64}
    {kindBv ntBv wptr wneg wlimbs : BitVec 64}
    {pws cws tail0 posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs' : List (BitVec 64)}
    {w1Ws1 wSlice : List (BitVec 64)} {hs : List LinHyp} {ws : List Int}
    {R RF : Mem 64 → Prop} {nHyps : Nat} {m_w : Mem 64}
    {J : Cont [i64, i64, i64, i64]}
    (hpfit : pws.length < 2 ^ 58)
    (hnvPos : 0 < nVarsBv.toNat) (hnvLe : nVarsBv.toNat ≤ 0x100000)
    (hcapGe : 2 ≤ accCapBv.toNat) (hcapLe : accCapBv.toNat ≤ 1026)
    (hh_lt' : h.toNat < nHyps) (hnhLe : nHyps ≤ 0x100000)
    (hp_lt : pIdx.toNat < pws.length)
    (hkind_nat : kindBv.toNat = (pws.getD pIdx.toNat 0#64).toNat % 256)
    (hkind_le2 : kindBv.toNat ≤ 2)
    (hnt_nat : ntBv.toNat = (pws.getD pIdx.toNat 0#64).toNat / 256 % 2 ^ 24)
    (hp1_nat : (pIdx + 1).toNat = pIdx.toNat + 1)
    (h2nt_nat : (2 * ntBv).toNat = 2 * ntBv.toNat)
    (hnt_fit : pIdx.toNat + 1 + 2 * ntBv.toNat ≤ pws.length)
    (hls' : LfkBnLens nVarsBv.toNat accCapBv.toNat
      posWs' negWs' plenWs' nlenWs' coeffWs' w1Ws' prodWs' sumWs')
    (hdec : decodeHyps pws h.toNat 2 = some (hs, pIdx.toNat))
    (hhsl : hs.length = h.toNat) (hwsl : ws.length = h.toNat)
    (hvars : ∀ hyp ∈ hs, ∀ t ∈ hyp.terms, t.var < nVarsBv.toNat)
    (hnn : ∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0)
    (hst1 : hasStrict = 1#64 → ∃ i, ∃ (hi : i < hs.length),
      (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0)
    (hacc : ∀ v < nVarsBv.toNat,
      (plenWs'.getD v 0#64).toNat ≤ accCapBv.toNat ∧
      (nlenWs'.getD v 0#64).toNat ≤ accCapBv.toNat ∧
      accValBn posWs' negWs' plenWs' nlenWs' v accCapBv.toNat = weightedCoeff hs ws v)
    (hw1l1 : w1Ws1.length = 1) (hcl1 : cIdx'.toNat ≤ cws.length)
    (hwneg01 : wneg = 0#64 ∨ wneg = 1#64)
    (hwl_le : wlimbs.toNat ≤ wSlice.length) (hwl_cap : wlimbs.toNat + 1 ≤ accCapBv.toNat)
    (hm_w_sl :
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      (array64 wptr wSlice ⋆
       array64 workPtr posWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) negWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) plenWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))) nlenWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))) coeffWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))) prodWs' ⋆
       array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 +
         accCapBv.toNat))) sumWs' ⋆
       array64 probPtr pws ⋆ RF) m_w)
    (hre_w :
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      ∀ pos1 neg1 pl1 nl1 cf1 pr1 sm1 m',
        (array64 wptr wSlice ⋆
         array64 workPtr pos1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * nvCap)) neg1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))) pl1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + nVarsBv.toNat))) nl1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat))) cf1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2))) pr1 ⋆
         array64 (workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 +
           accCapBv.toNat))) sm1 ⋆
         array64 probPtr pws ⋆ RF) m' →
        LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
          pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 m')
    (hnn_cur : kindBv ≠ 2#64 → wneg = 0#64)
    (hst'01 : hasStrict' = 0#64 ∨ hasStrict' = 1#64)
    (hst'1 : hasStrict' = 1#64 → hasStrict = 1#64 ∨
      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat)))
    (hFail : ∀ (m' : Mem 64) (p' n' pl' nl' cf' w1' pr' sm' : List (BitVec 64)),
      LfkBnLens nVarsBv.toNat accCapBv.toNat p' n' pl' nl' cf' w1' pr' sm' →
      LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
        p' n' pl' nl' cf' w1' pr' sm' m' → Q (0#64, ()) m')
    (ih : ∀ x m', nHyps - x.1.toNat < nHyps - h.toNat →
      LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat nHyps accCapBv.toNat
        x m' → J x m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_accum_hyp_bn"
        (Arg.var (probPtr + (pIdx + 1) * 8), Arg.var ntBv, Arg.var wptr,
          Arg.var (wneg ||| wlimbs <<< (1 : BitVec 64)), Arg.var workPtr,
          Arg.var (nVarsBv ||| accCapBv <<< (32 : BitVec 64)), ()) fun p =>
        Expr.let_ (op2 (.cmp .eq i64 Ty.bool) (Arg.var p.fst) (Arg.imm 0#64)) fun pc =>
        Expr.jnz (Arg.var pc.fst) (Expr.ret (Arg.imm 0#64, ()))
          (Expr.let_ (op2 (.mul i64) (Arg.imm 2#64) (Arg.var ntBv)) fun p1 =>
           Expr.let_ (op2 (.add i64) (Arg.var (pIdx + 1)) (Arg.var p1.fst)) fun p2 =>
           Expr.let_ (op2 (.add i64) (Arg.var h) (Arg.imm 1#64)) fun p3 =>
           Expr.jump J (Arg.var p3.fst, Arg.var p2.fst, Arg.var cIdx',
             Arg.var hasStrict', ()))) m_w := by
  let metaBv := nVarsBv ||| (accCapBv <<< (32 : BitVec 64))
  have hnv32 : nVarsBv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hnvLe (by decide : 0x100000 < 2 ^ 32)
  have hcap32 : accCapBv.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hcapLe (by decide : 1026 < 2 ^ 32)
  have hmeta_lo : metaBv.toNat % 2 ^ 32 = nVarsBv.toNat := meta_pack_lo nVarsBv accCapBv hnv32
  have hmeta_hi : metaBv.toNat / 2 ^ 32 = accCapBv.toNat :=
    meta_pack_hi nVarsBv accCapBv hnv32 hcap32
  have hptr_t : probPtr + (pIdx + 1) * 8 =
      probPtr + BitVec.ofNat 64 (8 * (pIdx.toNat + 1)) :=
    addr_add1_mul8 probPtr pIdx
  let termsSlice := (pws.drop (pIdx.toNat + 1)).take (2 * ntBv.toNat)
  have hts_len : termsSlice.length = 2 * ntBv.toNat :=
    take_drop_length pws (pIdx.toNat + 1) (2 * ntBv.toNat) hnt_fit
  have hts_lt58 : termsSlice.length < 2 ^ 58 := by
    rw [hts_len]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hnt_fit) hpfit
  have hts_dec : decodeTerms termsSlice 0 ntBv.toNat =
      decodeTerms pws (pIdx.toNat + 1) ntBv.toNat := by
    dsimp only [termsSlice]
    rw [decodeTerms_take (pws.drop (pIdx.toNat + 1)) (2 * ntBv.toNat) 0 ntBv.toNat
      (Nat.zero_add _ ▸ Nat.le_refl _), decodeTerms_drop]
  let wdescBv := wneg ||| (wlimbs <<< (1 : BitVec 64))
  have hwdesc_neg : wdescBv &&& 1#64 = wneg := wdesc_pack_neg wneg wlimbs hwneg01
  have hwl_lt63 : wlimbs.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_trans hwl_cap hcapLe))
      (by decide : 1026 < 2 ^ 63)
  have hwdesc_limbs : wdescBv.toNat / 2 = wlimbs.toNat :=
    wdesc_pack_limbs wneg wlimbs hwneg01 hwl_lt63
  let wInt := signedMag (limbsVal (wSlice.take wlimbs.toNat)) wneg
  have hm_call := lfk_bn_prob_slice hnt_fit hpfit hm_w_sl
  rw [← hptr_t] at hm_call
  apply wp_call_of_spec
  apply hHyp
  change lfkAccumHypBnSpec
    (probPtr + (pIdx + 1) * 8, ntBv, wptr, wdescBv, workPtr, metaBv, ()) m_w _ X
  refine ⟨termsSlice, wSlice, posWs', negWs', plenWs', nlenWs',
    coeffWs', prodWs', sumWs', _,
    by simp only [hmeta_lo, hmeta_hi]; exact hm_call,
    hts_len, hts_lt58,
    by rw [hwdesc_limbs]; exact hwl_le,
    by rw [hwdesc_limbs, hmeta_hi]; exact hwl_cap,
    by rw [hmeta_lo, hmeta_hi]; exact hls'.1,
    by rw [hmeta_lo, hmeta_hi]; exact hls'.2.1,
    by rw [hmeta_lo]; exact hls'.2.2.1,
    by rw [hmeta_lo]; exact hls'.2.2.2.1,
    hls'.2.2.2.2.1,
    by rw [hmeta_hi]; exact hls'.2.2.2.2.2.2.1,
    by rw [hmeta_hi]; exact hls'.2.2.2.2.2.2.2,
    by rw [hmeta_lo]; exact hnvPos, by rw [hmeta_lo]; exact hnvLe,
    by rw [hmeta_hi]; exact hcapGe, by rw [hmeta_hi]; exact hcapLe,
    by rw [hmeta_lo, hmeta_hi]
       exact fun v hv => ⟨(hacc v hv).1, (hacc v hv).2.1⟩,
    fun st pos1 neg1 pl1 nl1 cf1 pr1 sm1 m1 hp1 hn1 hpl1 hnl1 hcf1 hpr1 hsm1
        hm1_sl hst => ?_⟩
  simp only [hmeta_lo, hmeta_hi] at hp1 hn1 hpl1 hnl1 hpr1 hsm1 hm1_sl
  rw [hptr_t] at hm1_sl
  have hm1 := hre_w pos1 neg1 pl1 nl1 cf1 pr1 sm1 m1
    (lfk_bn_prob_unslice hnt_fit hpfit hm1_sl)
  have hls1 : LfkBnLens nVarsBv.toNat accCapBv.toNat pos1 neg1 pl1 nl1 cf1 w1Ws1 pr1 sm1 :=
    ⟨hp1, hn1, hpl1, hnl1, hcf1, hw1l1, hpr1, hsm1⟩
  fbranch hst_z hst_nz
  · c0_hsteps; exact hFail m1 _ _ _ _ _ _ _ _ hls1 hm1
  obtain ⟨hv_cur, ha_cur⟩ := hst hst_nz
  rw [hmeta_lo, hts_dec] at hv_cur
  rw [hmeta_lo, hmeta_hi, hwdesc_limbs, hwdesc_neg, hts_dec] at ha_cur
  obtain ⟨k, hk_dec, _, hklt, hkeq⟩ :=
    decodeKind_of_le2 ((pws.getD pIdx.toNat 0#64).toNat % 256) (hkind_nat ▸ hkind_le2)
  have hdec' :=
    decodeHyps_append_one pws h.toNat 2 hs pIdx.toNat hdec hp_lt hk_dec
      (by rw [← hnt_nat]; exact hnt_fit)
  dsimp only at hdec'; rw [← hnt_nat] at hdec'
  have hh1 : (h + 1).toNat = h.toNat + 1 :=
    bv64_add1_lt hh_lt' (Nat.lt_of_le_of_lt hnhLe (by decide))
  have hp_next : (pIdx + 1 + 2 * ntBv).toNat = pIdx.toNat + 1 + 2 * ntBv.toNat :=
    bv64_add2_eq hp1_nat h2nt_nat
      (Nat.lt_of_le_of_lt hnt_fit (Nat.lt_trans hpfit (by decide)))
  obtain ⟨hvars', hnn', hst1', hacc'⟩ :=
    lfk_farkas_inv_step (hhsl.trans hwsl.symm) hkind_nat hklt hkeq rfl hvars hnn hst1
      (fun v hv => (hacc v hv).2.2) hnn_cur hst'1 hv_cur (fun v hv => (ha_cur v hv).2.2)
  c0_hsteps
  exact ih (h + 1, pIdx + 1 + 2 * ntBv, cIdx', hasStrict', ()) m1
    (by dsimp only; rw [hh1]; exact Nat.sub_lt_sub_left hh_lt' (Nat.lt_succ_self _))
    ⟨pos1, neg1, pl1, nl1, cf1, w1Ws1, pr1, sm1,
      hs ++ [⟨k, decodeTerms pws (pIdx.toNat + 1) ntBv.toNat⟩], ws ++ [wInt],
      by rw [hh1]; exact hh_lt', by rw [hp_next]; exact hnt_fit, hcl1, hls1, hm1,
      by rw [hh1, hp_next]; exact hdec',
      by rw [hh1, List.length_append, List.length_singleton, hhsl],
      by rw [hh1, List.length_append, List.length_singleton, hwsl],
      hvars', hnn', hst'01, hst1',
      fun v hv => ⟨(ha_cur v hv).1, (ha_cur v hv).2.1, hacc' v hv⟩⟩

private theorem lfk_accum_bn_init_inv {probPtr certPtr workPtr : BitVec 64}
    {pws cws tail0 pos0 neg0 coeff0 w10 prod0 sum0 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {nVars nHyps accCap : Nat}
    (hp2 : 2 ≤ pws.length) (hc2 : 2 ≤ cws.length)
    (hp0 : pos0.length = nVars * accCap) (hn0 : neg0.length = nVars * accCap)
    (hcf0 : coeff0.length = 1) (hw10 : w10.length = 1)
    (hpr0 : prod0.length = accCap) (hsm0 : sum0.length = accCap)
    (hm0 : LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVars accCap
      pos0 neg0 (List.replicate nVars 0#64) (List.replicate nVars 0#64)
      coeff0 w10 prod0 sum0 m0) :
    LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R nVars nHyps accCap
      (0#64, 2#64, 2#64, 0#64, ()) m0 :=
  ⟨pos0, neg0, List.replicate nVars 0#64, List.replicate nVars 0#64,
    coeff0, w10, prod0, sum0, [], [],
    Nat.zero_le _, hp2, hc2,
    ⟨hp0, hn0, List.length_replicate, List.length_replicate, hcf0, hw10, hpr0, hsm0⟩,
    hm0, rfl, rfl, rfl,
    fun _ hmem => False.elim (List.not_mem_nil hmem),
    fun _ hlt0 _ => absurd hlt0 (Nat.not_lt_zero _),
    Or.inl rfl, fun h1 => absurd h1 (by decide),
    fun v hv => by
      have hz : (List.replicate nVars 0#64).getD v 0#64 = 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp only [hv, ↓reduceIte, Option.getD_some]
      refine ⟨by rw [hz]; exact Nat.zero_le _, by rw [hz]; exact Nat.zero_le _, ?_⟩
      unfold accValBn bnSlotVal; rw [hz]; rfl⟩

/-! ## 2. `lfk_accum_bn_wp` -/

/-- `lfk_accum_bn` satisfies `lfkAccumBnSpec`. -/
private theorem lfk_accum_bn_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hHyp : Γ.Has "lfk_accum_hyp_bn" lfkAccumHypBnSpec)
    (hEq : Γ.Has "lfk_check_eq_bn" lfkCheckEqBnSpec) :
    ∀ xs m Q X, lfkAccumBnSpec xs m Q X → Func.wp Γ lfk_accum_bn_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit, hnvPos, hnvLe, hnhLe,
     hfl0Len, hQ⟩
  change BitVec 64 at probPtr plenW certPtr clenW workPtr wlenW
  have hp0_lt : 0 < pws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  have hp1_lt : 1 < pws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hp2
  have hc0_lt : 0 < cws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hc2
  have hc1_lt : 1 < cws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hc2
  let nVarsBv := (pws[0]'hp0_lt) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'hp1_lt) &&& (4294967295 : BitVec 64)
  let maxLimbsBv := (cws[0]'hc0_lt) >>> (32 : BitVec 64)
  let flagsBv := cws[1]'hc1_lt
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 :=
    (bv64_shr32_toNat _).trans (by rw [lfk_getElem_getD0])
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 :=
    (bv64_and_u32_toNat _).trans (by rw [lfk_getElem_getD0])
  unfold Func.wp lfk_accum_bn_body
  frecipe lfk_load_imm probPtr 0 hp0_lt hm
  frecipe lfk_load_imm probPtr 1 hp1_lt hm
  frecipe lfk_load_imm certPtr 0 hc0_lt hm
  frecipe lfk_load_imm certPtr 1 hc1_lt hm
  c0_hsteps_nogrp
  fjoin_tup (fun (ac : Tup Val [i64]) m' => m' = mem ∧
    (flagsBv = 0#64 → ac.1 = 4#64) ∧ (flagsBv ≠ 0#64 → ac.1 = maxLimbsBv + 2#64))
  · rintro ⟨accCapBv, ⟨⟩⟩ m_ac ⟨hm_ac, hac0, hac1⟩; subst m_ac
    change BitVec 64 at accCapBv
    dsimp only at hac0 hac1
    fjoin_tup (fun (_ : Tup Val []) m' => m' = mem ∧
      2 ≤ accCapBv.toNat ∧ accCapBv.toNat ≤ 1026)
    · rintro _ m_ok ⟨hm_ok, hcapGe, hcapLe⟩; subst m_ok
      fbranch hneed_bad hneed_ok_nat
      · c0_hsteps; exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
      have hneed_ok : BitVec.ult wlenW ((2 : BitVec 64) * (nVarsBv * accCapBv) +
          (2 : BitVec 64) * nVarsBv + 2 + (2 : BitVec 64) * accCapBv) = false :=
        BitVec.ult_eq_decide ▸ decide_eq_false (Nat.not_lt_of_ge hneed_ok_nat)
      let nvCap := nVarsBv.toNat * accCapBv.toNat
      have hnv_pos' : 0 < nVarsBv.toNat := by rw [hnv_nat]; exact hnvPos
      have hnv_le_nv : nVarsBv.toNat ≤ 0x100000 := by rw [hnv_nat]; exact hnvLe
      have hnh_le' : nHypsBv.toNat ≤ 0x100000 := by rw [hnh_nat]; exact hnhLe
      obtain ⟨hnvCap_bv, h2nvCap_bv, h2nv_eq, hneed_le⟩ :=
        lfk_bn_need_le (nVarsBv := nVarsBv) (accCapBv := accCapBv) hwl hnv_le_nv hcapLe hneed_ok
      have hnv_fit : 2 * nVarsBv.toNat < 2 ^ 58 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hnv_le_nv) (by decide)
      let pos0 := wws.take nvCap; let neg0 := (wws.drop nvCap).take nvCap
      let plen0 := (wws.drop (2 * nvCap)).take nVarsBv.toNat
      let nlen0 := (wws.drop (2 * nvCap + nVarsBv.toNat)).take nVarsBv.toNat
      let coeff0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat)).take 1
      let w10 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 1)).take 1
      let prod0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2)).take accCapBv.toNat
      let sum0 := (wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2 + accCapBv.toNat)).take
        accCapBv.toNat
      let tail0 := wws.drop (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat)
      have hlen0 : LfkBnLens nVarsBv.toNat accCapBv.toNat
          pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0 := lfk_bn_lens_of_need wws hneed_le
      have htail0l : tail0.length =
          wws.length - (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat) :=
        List.length_drop
      let plenPtr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap))
      let w1Ptr := workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 1))
      let tailPtr :=
        workPtr + BitVec.ofNat 64 (8 * (2 * nvCap + 2 * nVarsBv.toNat + 2 + 2 * accCapBv.toNat))
      have ha_plen : workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8 = plenPtr :=
        addr_mul8 workPtr _ (2 * nvCap) h2nvCap_bv
      have ha_w1 : workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8 +
          (2 : BitVec 64) * nVarsBv * 8 + (1 : BitVec 64) * 8 = w1Ptr :=
        lfk_w1_addr workPtr h2nvCap_bv h2nv_eq
      have hpn0_len : (plen0 ++ nlen0).length = 2 * nVarsBv.toNat := by
        rw [List.length_append, hlen0.2.2.1, hlen0.2.2.2.1, Nat.two_mul]
      c0_hsteps_nogrp
      apply wp_call_of_spec
      apply hZero
      change bnZeroSpec (workPtr + (2 : BitVec 64) * (nVarsBv * accCapBv) * 8,
        (2 : BitVec 64) * nVarsBv, ()) mem _ X
      rw [ha_plen]
      refine ⟨plen0 ++ nlen0, _, h2nv_eq.symm ▸ Nat.le_of_eq hpn0_len.symm,
        lfk_bn_zero_mem hneed_le hwfit hnv_fit hm, fun m0 hm0_raw => ?_⟩
      have hm0 : LfkBnMem probPtr certPtr workPtr pws cws tail0 R
          nVarsBv.toNat accCapBv.toNat pos0 neg0
          (List.replicate nVarsBv.toNat 0#64) (List.replicate nVarsBv.toNat 0#64)
          coeff0 w10 prod0 sum0 m0 := by
        rw [h2nv_eq, List.drop_eq_nil_of_le (Nat.le_of_eq hpn0_len),
          List.append_nil] at hm0_raw
        exact lfk_bn_zero_post hnv_fit hm0_raw
      c0_hsteps_nogrp
      refine wp_loop_inv (ts := [i64, i64, i64, i64])
        (LfkBnLoopInv probPtr certPtr workPtr pws cws tail0 R
          nVarsBv.toNat nHypsBv.toNat accCapBv.toNat)
        (fun (h, _, _, _, ()) _ => nHypsBv.toNat - h.toNat)
        (fun J hJ => by
          c0_hsteps
          exact hJ (0#64, 2#64, 2#64, 0#64, ()) m0
            (lfk_accum_bn_init_inv hp2 hc2 hlen0.1 hlen0.2.1
              hlen0.2.2.2.2.1 hlen0.2.2.2.2.2.1 hlen0.2.2.2.2.2.2.1 hlen0.2.2.2.2.2.2.2 hm0))
        (fun J (h, pIdx, cIdx, hasStrict, ()) ml hi ih => ?_)
      clear hm hm0 hm0_raw hpn0_len hlen0 pos0 neg0 plen0 nlen0 coeff0 w10 prod0 sum0
        plenPtr tailPtr ha_plen
      change BitVec 64 at h pIdx cIdx hasStrict
      rcases hi with ⟨posWs', negWs', plenWs', nlenWs', coeffWs', w1Ws', prodWs', sumWs',
        hs, ws, hhl, hpl', hcl', hls', hml, hdec, hhsl, hwsl, hvars, hnn, hst01, hst1, hacc⟩
      have hFail : ∀ (m' : Mem 64) (p' n' pl' nl' cf' w1' pr' sm' : List (BitVec 64)),
          LfkBnLens nVarsBv.toNat accCapBv.toNat p' n' pl' nl' cf' w1' pr' sm' →
          LfkBnMem probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat accCapBv.toNat
            p' n' pl' nl' cf' w1' pr' sm' m' → Q (0#64, ()) m' := by
        intro m' p' n' pl' nl' cf' w1' pr' sm' hl' hm'
        obtain ⟨wws', hwl', hm_re⟩ := lfk_bn_rework hwfit hneed_le hl' htail0l hm'
        exact hQ 0#64 wws' m' hwl' hm_re (fun h => absurd h (by decide))
      have hFml : Q (0#64, ()) ml := hFail ml _ _ _ _ _ _ _ _ hls' hml
      fbranch hh_lt' hh_ge
      · frecipe lfk_err hp_bad hp_ok hFml
        have hp_lt : pIdx.toNat < pws.length := hpl ▸ hp_ok
        let hw := pws[pIdx.toNat]'hp_lt
        let kindBv := hw &&& (255 : BitVec 64)
        let ntBv := (hw >>> (8 : BitVec 64)) &&& (16777215 : BitVec 64)
        obtain ⟨_, hml_p⟩ := lfk_bn_prob_pre hml
        c0_hsteps_nogrp
        refine wp_load_array64 (i := pIdx.toNat) (Common.addr_mul8_var probPtr pIdx)
          hp_lt hml_p ?_
        clear hml_p
        frecipe lfk_err hkind_bad hkind_le hFml
        frecipe lfk_err hnt_bad hnt_le hFml
        have hkind_ok : BitVec.ult 2 kindBv = false :=
          BitVec.ult_eq_decide ▸ decide_eq_false (Nat.not_lt_of_ge hkind_le)
        have hnt_ok : BitVec.ult (plenW - (pIdx + 1)) (2 * ntBv) = false :=
          BitVec.ult_eq_decide ▸ decide_eq_false (Nat.not_lt_of_ge hnt_le)
        obtain ⟨hkind_nat, hnt_nat, hkind_le2, _, hp1_nat, h2nt_nat, hnt_fit, _, _, _,
          _⟩ := lfk_hyp_hdr_bounds hpl hpfit hp_lt hkind_ok hnt_ok
        c0_hsteps_nogrp
        fjoin_tup
          (LfkBnWeightPost probPtr certPtr workPtr pws cws tail0 R nVarsBv.toNat
            accCapBv.toNat posWs' negWs' plenWs' nlenWs' coeffWs' prodWs' sumWs')
        · rintro ⟨cIdx', wptr, wneg, wlimbs, ⟨⟩⟩ m_w
            ⟨w1Ws1, wSlice, RF, hw1l1, hcl1, hwneg01, hwl_le, hwl_cap, hm_w, hm_w_sl,
              hre_w⟩
          change BitVec 64 at cIdx' wptr wneg wlimbs
          c0_hsteps_nogrp
          fjoin_tup (fun (_ : Tup Val []) m' => m' = m_w ∧
            (kindBv ≠ 2#64 → wneg = 0#64))
          · rintro _ m_nn ⟨hm_nn, hnn_cur⟩; subst m_nn
            c0_hsteps_nogrp
            fjoin_tup (fun (hs' : Tup Val [i64]) m' => m' = m_w ∧
              (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
              (hs'.1 = 1#64 → hasStrict = 1#64 ∨
                (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat))))
            · rintro ⟨hasStrict', ⟨⟩⟩ m_hs ⟨hm_hs, hst'01, hst'1⟩; subst m_hs
              change BitVec 64 at hasStrict'
              dsimp only at hst'01 hst'1
              c0_hsteps_nogrp
              exact lfk_accum_bn_hyp_call_step hHyp hpfit hnv_pos' hnv_le_nv hcapGe
                hcapLe hh_lt' hnh_le' hp_lt hkind_nat hkind_le2 hnt_nat hp1_nat h2nt_nat
                hnt_fit hls' hdec hhsl hwsl hvars hnn hst1 hacc hw1l1 hcl1 hwneg01
                hwl_le hwl_cap hm_w_sl hre_w hnn_cur hst'01 hst'1 hFail ih
            · intro ⟨Jst', ⟨⟩⟩ hJst'
              fbranch hk1 hnk1
              · fbranch hw_nz hw_z
                · c0_hsteps_nogrp
                  fjoin_tup (fun (hs' : Tup Val [i64]) m' => m' = m_w ∧
                    (hs'.1 = 0#64 ∨ hs'.1 = 1#64) ∧
                    (hs'.1 = 1#64 → hasStrict = 1#64 ∨
                      (kindBv = 1#64 ∧ 0 < limbsVal (wSlice.take wlimbs.toNat))))
                  · rintro ⟨hs', ⟨⟩⟩ m' h; c0_hsteps; exact hJst' (hs', ()) m' h
                  · intro ⟨Jtr, ⟨⟩⟩ hJtr
                    frecipe lfk_call hTrim bnTrimSpec
                    refine ⟨wSlice, _, hwl_le, lfk_bn_trim_mem hm_w_sl, ?_⟩
                    fbranch htr_nz htr_z
                    · c0_hsteps
                      refine hJtr (1#64, ()) m_w ⟨rfl, Or.inr rfl,
                        fun _ => Or.inr ⟨hk1, ?_⟩⟩
                      exact limbsVal_pos_of_trimLenLoop_ne_zero wSlice wlimbs.toNat
                        hwl_le (fun h0 => htr_nz (by rw [h0]; rfl))
                    · c0_hsteps
                      exact hJtr (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩
                · c0_hsteps
                  exact hJst' (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩
              · c0_hsteps
                exact hJst' (hasStrict, ()) m_w ⟨rfl, hst01, fun h1 => Or.inl h1⟩
          · intro ⟨Jbad, ⟨⟩⟩ hJbad
            fbranch hne2 heq2
            · fbranch hw_nz hw0
              · c0_hsteps
                exact hFail m_w _ _ _ _ _ _ _ _
                  ⟨hls'.1, hls'.2.1, hls'.2.2.1, hls'.2.2.2.1, hls'.2.2.2.2.1, hw1l1,
                   hls'.2.2.2.2.2.2⟩ hm_w
              · c0_hsteps; exact hJbad () m_w ⟨rfl, fun _ => hw0⟩
            · c0_hsteps; exact hJbad () m_w ⟨rfl, fun hne => absurd heq2 hne⟩
        · intro ⟨Jw, ⟨⟩⟩ hJw
          have hw1l : w1Ws'.length = 1 := hls'.2.2.2.2.2.1
          fbranch hfl0 hfl_nz
          · have hc_len : cws.length = 2 + nHypsBv.toNat := by
              rw [hnh_nat]; exact hfl0Len (by rw [← lfk_getElem_getD0]; exact hfl0)
            c0_hsteps_nogrp
            exact lfk_accum_bn_read_weight_fl0 hc_len hcfit hcapGe hcl' hw1l hh_lt' ha_w1
              hml hJw
          · frecipe lfk_err hc_bad hc_ok hFml
            have hc_lt : cIdx.toNat < cws.length := hcl ▸ hc_ok
            obtain ⟨_, hml_c⟩ := lfk_bn_cert_pre hml
            c0_hsteps_nogrp
            refine wp_load_array64 (i := cIdx.toNat) (Common.addr_mul8_var certPtr cIdx)
              hc_lt hml_c ?_
            clear hml_c
            frecipe lfk_err hcap_bad hcap_le hFml
            frecipe lfk_err hrem_bad hrem_le hFml
            have hpost := lfk_bn_weight_post_flnz hcl hcfit hw1l hc_lt
              hcap_le hrem_le hml
            c0_hsteps
            exact hJw
              (cIdx + 1 + (cws[cIdx.toNat]'hc_lt) >>> (1 : BitVec 64),
                certPtr + (cIdx + 1) * 8,
                (cws[cIdx.toNat]'hc_lt) &&& 1#64,
                (cws[cIdx.toNat]'hc_lt) >>> (1 : BitVec 64), ())
              ml hpost
      · have hh_eq : h.toNat = nHypsBv.toNat := Nat.le_antisymm hhl hh_ge
        frecipe lfk_err hbad1 hok1 hFml
        frecipe lfk_err hbad2 hst_nz hFml
        have hst_eq1 : hasStrict = 1#64 := hst01.resolve_left hst_nz
        frecipe lfk_call hEq lfkCheckEqBnSpec
        refine ⟨posWs', negWs', plenWs', nlenWs', _, lfk_bn_eq_mem hml,
          hls'.1, hls'.2.1, hls'.2.2.1, hls'.2.2.2.1, hnv_le_nv, hcapLe,
          fun v hv => ⟨(hacc v hv).1, (hacc v hv).2.1⟩, fun rc hrc => ?_⟩
        c0_hsteps
        obtain ⟨wws', hwl', hm_re⟩ := lfk_bn_rework hwfit hneed_le hls' htail0l hml
        exact hQ rc wws' ml hwl' hm_re fun h1 =>
          lfk_unsat_fin hp2 hdec (hh_eq.trans hnh_nat) hhsl hwsl hvars hnn hst_eq1 hst1
            (fun v hv => (hacc v hv).2.2) (hrc h1)
    · intro ⟨Jguard, ⟨⟩⟩ hJguard
      fbranch hfl_nz hfl0
      · fbranch hml_z hml_nz
        · c0_hsteps; exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
        fbranch hml_hi hml_le'
        · c0_hsteps; exact hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
        c0_hsteps
        have hml_le : BitVec.ult (1024 : BitVec 64) maxLimbsBv = false :=
          BitVec.ult_eq_decide ▸ decide_eq_false (Nat.not_lt_of_ge hml_le')
        exact hJguard () mem ⟨rfl, lfk_bn_guard_bounds (hac1 hfl_nz) hml_nz hml_le⟩
      · c0_hsteps
        exact hJguard () mem ⟨rfl, by rw [hac0 hfl0]; decide, by rw [hac0 hfl0]; decide⟩
  · intro ⟨Jac, ⟨⟩⟩ hJac
    fbranch hfl0 hfl_nz
    · c0_hsteps; exact hJac (4#64, ()) mem ⟨rfl, fun _ => rfl, fun h => absurd hfl0 h⟩
    · c0_hsteps
      exact hJac (maxLimbsBv + 2#64, ()) mem ⟨rfl, fun h => absurd h hfl_nz, fun _ => rfl⟩

/-! ## 3. `lfk_check_words_wp` & `lfk_check_bytes_wp` -/

private theorem lfk_check_words_bn_step {Γ : Env}
    (hBn : Γ.Has "lfk_accum_bn" lfkAccumBnSpec)
    {Q : Post [i64]} {X : XPost} {probPtr plenW certPtr clenW workPtr wlenW : BitVec 64}
    {pws cws wws0 wws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆ R) m)
    (hpl : plenW.toNat = pws.length) (hcl : clenW.toNat = cws.length)
    (hwl : wlenW.toNat = wws.length) (hwl0 : wws.length = wws0.length)
    (hp2 : 2 ≤ pws.length) (hc2 : 2 ≤ cws.length)
    (hpfit : pws.length < 2 ^ 58) (hcfit : cws.length < 2 ^ 58) (hwfit : wws.length < 2 ^ 58)
    (hnvPos : 0 < (pws.getD 0 0#64).toNat / 2 ^ 32)
    (hnvLe : (pws.getD 0 0#64).toNat / 2 ^ 32 ≤ 0x100000)
    (hnhLe : (pws.getD 1 0#64).toNat % 2 ^ 32 ≤ 0x100000)
    (hfl0Len : cws.getD 1 0#64 = 0#64 → cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32)
    (hQ : ∀ rc wws' m', wws'.length = wws0.length →
      (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws' ⋆ R) m' →
      (rc = 1#64 → LfkUnsatWitness pws) → Q (rc, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_accum_bn"
        (Arg.var probPtr, Arg.var plenW, Arg.var certPtr, Arg.var clenW,
         Arg.var workPtr, Arg.var wlenW, ()) fun p => Expr.ret (Arg.var p.fst, ())) m := by
  apply wp_call_of_spec
  apply hBn
  dsimp only [lfkAccumBnSpec, vals, Tup.map, Arg.val]
  refine ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit, hwfit,
    hnvPos, hnvLe, hnhLe, hfl0Len, fun rc wws' m' hwl' hm' hrc => ?_⟩
  c0_hsteps
  exact hQ rc wws' m' (hwl'.trans hwl0) hm' hrc

/-- `lfk_check_words` satisfies `lfkCheckWordsSpec`. -/
private theorem lfk_check_words_wp (Γ : Env)
    (hI128 : Γ.Has "lfk_accum_i128" lfkAccumI128Spec)
    (hBn : Γ.Has "lfk_accum_bn" lfkAccumBnSpec) :
    ∀ xs m Q X, lfkCheckWordsSpec xs m Q X → Func.wp Γ lfk_check_words_body xs m Q X := by
  rintro ⟨probPtr, plenW, certPtr, clenW, workPtr, wlenW, ⟨⟩⟩ mem Q X
    ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hpfit, hcfit, hwfit, hQ⟩
  change BitVec 64 at probPtr plenW certPtr clenW workPtr wlenW
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wws mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp lfk_check_words_body
  frecipe lfk_err hp2_bad hp2_ok hret0
  frecipe lfk_err hc2_bad hc2_ok hret0
  have hp2 : 2 ≤ pws.length := hpl ▸ hp2_ok
  have hc2 : 2 ≤ cws.length := hcl ▸ hc2_ok
  have hp0_lt : 0 < pws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hp2
  have hp1_lt : 1 < pws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hp2
  have hc0_lt : 0 < cws.length := Nat.lt_of_lt_of_le Nat.zero_lt_two hc2
  have hc1_lt : 1 < cws.length := Nat.lt_of_lt_of_le Nat.one_lt_two hc2
  let nVarsBv := (pws[0]'hp0_lt) >>> (32 : BitVec 64)
  let nHypsBv := (pws[1]'hp1_lt) &&& (4294967295 : BitVec 64)
  have hnv_nat : nVarsBv.toNat = (pws.getD 0 0#64).toNat / 2 ^ 32 :=
    (bv64_shr32_toNat _).trans (by rw [lfk_getElem_getD0])
  have hnh_nat : nHypsBv.toNat = (pws.getD 1 0#64).toNat % 2 ^ 32 :=
    (bv64_and_u32_toNat _).trans (by rw [lfk_getElem_getD0])
  frecipe lfk_load_imm probPtr 0 hp0_lt hm
  frecipe lfk_err hmagic_bad _hmagic_ok hret0
  frecipe lfk_load_imm probPtr 1 hp1_lt hm
  frecipe lfk_err hnv0_bad hnv_nz hret0
  frecipe lfk_err hnh0_bad _hnh_nz hret0
  frecipe lfk_err hnv_hi_bad hnv_le hret0
  frecipe lfk_err hnh_hi_bad hnh_le hret0
  frecipe lfk_err htot_hi_bad _htot_le hret0
  frecipe lfk_err hpl_bad _hpl_ok hret0
  frecipe lfk_load_imm certPtr 0 hc0_lt hm
  frecipe lfk_err hch_bad _hch_ok hret0
  frecipe lfk_load_imm certPtr 1 hc1_lt hm
  have hnv_pos : 0 < nVarsBv.toNat := bv64_pos_of_ne0 hnv_nz
  fbranch hfl0 hfl_nz
  · frecipe lfk_err hcl_bad hcl_eq hret0
    have hcl_nat : cws.length = 2 + (pws.getD 1 0#64).toNat % 2 ^ 32 :=
      hcl.symm.trans ((bv64_add_two_eq hcl_eq hnh_le).trans (congrArg (2 + ·) hnh_nat))
    frecipe lfk_call hI128 lfkAccumI128Spec
    refine ⟨pws, cws, wws, R, hm, hpl, hcl, hwl, hp2, hc2, hpfit, hcfit,
      hwfit, hnv_nat ▸ hnv_pos, hnv_nat ▸ hnv_le, hnh_nat ▸ hnh_le, hcl_nat,
      fun st wws3 m3 hwl3 hm3 hst => ?_⟩
    fbranch hst2 hst_not2
    · c0_hsteps_nogrp
      exact lfk_check_words_bn_step hBn hm3 hpl hcl (hwl.trans hwl3.symm) hwl3 hp2 hc2
        hpfit hcfit (hwl3 ▸ hwfit) (hnv_nat ▸ hnv_pos) (hnv_nat ▸ hnv_le) (hnh_nat ▸ hnh_le)
        (fun _ => hcl_nat) hQ
    · c0_hsteps; exact hQ st wws3 m3 hwl3 hm3 hst
  · fbranch hfl1 _hfl_other
    · c0_hsteps_nogrp
      exact lfk_check_words_bn_step hBn hm hpl hcl hwl rfl hp2 hc2 hpfit hcfit hwfit
        (hnv_nat ▸ hnv_pos) (hnv_nat ▸ hnv_le) (hnh_nat ▸ hnh_le)
        (fun hc0 => absurd (by rw [lfk_getElem_getD0]; exact hc0) hfl_nz) hQ
    · c0_hsteps; exact hret0

/-- `lfk_check_bytes` satisfies `lfkCheckBytesSpec`. -/
public theorem lfk_check_bytes_wp (Γ : Env)
    (hWords : Γ.Has "lfk_check_words" lfkCheckWordsSpec) :
    ∀ xs m Q X, lfkCheckBytesSpec xs m Q X → Func.wp Γ lfk_check_bytes_body xs m Q X := by
  rintro ⟨probPtr, probLen, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ mem Q X
    ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hpb, hcb, hwb, hQ⟩
  change BitVec 64 at probPtr probLen certPtr certLen workPtr workLen
  let wn := wb.length / 8
  have hret0 : Q (0#64, ()) mem := hQ 0#64 wb mem rfl hm (fun h => absurd h (by decide))
  unfold Func.wp lfk_check_bytes_body
  frecipe lfk_err hp8_bad hp8_ok hret0
  frecipe lfk_err hc8_bad hc8_ok hret0
  have hp8 := Common.toNat_mod8_of_and7 probLen hp8_ok
  have hc8 := Common.toNat_mod8_of_and7 certLen hc8_ok
  have h8pn : 8 * (pb.length / 8) = pb.length :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hpl ▸ hp8))
  have h8cn : 8 * (cb.length / 8) = cb.length :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hcl ▸ hc8))
  have h8wn_le : 8 * wn ≤ wb.length := Nat.mul_div_le wb.length 8
  have hwn_tk : (wb.take (8 * wn)).length = 8 * wn := List.length_take_of_le h8wn_le
  obtain ⟨pws, hpws, hpbEq⟩ := exists_words (pb.length / 8) pb h8pn.symm
  obtain ⟨cws, hcws, hcbEq⟩ := exists_words (cb.length / 8) cb h8cn.symm
  obtain ⟨wws, hwws, hwbEq⟩ := exists_words wn (wb.take (8 * wn)) hwn_tk
  have hpws_lt58 : pws.length < 2 ^ 58 := hpws ▸ div8_lt58 hpb
  have hcws_lt58 : cws.length < 2 ^ 58 := hcws ▸ div8_lt58 hcb
  have hwws_lt58 : wws.length < 2 ^ 58 := hwws ▸ div8_lt58 hwb
  have hwb_lt64 : wb.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hwb (by decide))
  have hm_sp := hm
  rw [Common.bytes_split_at workPtr wb (8 * wn) h8wn_le hwb_lt64] at hm_sp
  have hm' : (array64 probPtr pws ⋆ array64 certPtr cws ⋆ array64 workPtr wws ⋆
      (bytes (workPtr + BitVec.ofNat 64 (8 * wn)) (wb.drop (8 * wn)) ⋆ R)) mem := by
    rw [array64_eq_bytes probPtr pws (mul8_le_2p64 hpws_lt58),
      array64_eq_bytes certPtr cws (mul8_le_2p64 hcws_lt58),
      array64_eq_bytes workPtr wws (mul8_le_2p64 hwws_lt58), hpbEq, hcbEq, hwbEq]
    fperm hm_sp
  frecipe lfk_call hWords lfkCheckWordsSpec
  refine ⟨pws, cws, wws, _, hm',
    (bv64_shr3_toNat hpl).trans hpws.symm,
    (bv64_shr3_toNat hcl).trans hcws.symm,
    (bv64_shr3_toNat hwl).trans hwws.symm,
    hpws_lt58, hcws_lt58, hwws_lt58,
    fun rc wws' m' hwl'_raw hm_out hrc => ?_⟩
  have hwl' : wws'.length = wn := hwl'_raw.trans hwws
  c0_hsteps
  let wb' := bytes64 wws' ++ wb.drop (8 * wn)
  have hwws'_lt58 : wws'.length < 2 ^ 58 := hwl'.symm ▸ hwws ▸ hwws_lt58
  have hlen_w : (bytes64 wws').length = 8 * wn := by rw [bytes64_length_eq, hwl']
  have hwb'len : wb'.length = wb.length := by
    dsimp only [wb']
    rw [List.length_append, hlen_w, List.length_drop, Nat.add_sub_cancel' h8wn_le]
  have hm_fin : (bytes probPtr pb ⋆ bytes certPtr cb ⋆ bytes workPtr wb' ⋆ R) m' := by
    have hsp := Common.bytes_split_at workPtr wb' (8 * wn)
      (hwb'len.symm ▸ h8wn_le) (hwb'len.symm ▸ hwb_lt64)
    have htk : wb'.take (8 * wn) = bytes64 wws' := by
      dsimp only [wb']; rw [← hlen_w, List.take_left]
    have hdr : wb'.drop (8 * wn) = wb.drop (8 * wn) := by
      dsimp only [wb']; rw [← hlen_w, List.drop_left]
    rw [hsp, htk, hdr]
    rw [array64_eq_bytes probPtr pws (mul8_le_2p64 hpws_lt58),
      array64_eq_bytes certPtr cws (mul8_le_2p64 hcws_lt58),
      array64_eq_bytes workPtr wws' (mul8_le_2p64 hwws'_lt58), hpbEq, hcbEq] at hm_out
    fperm hm_out
  exact hQ rc wb' m' hwb'len hm_fin fun h1 => ⟨pws, hpbEq, hrc h1⟩

/-! ## 4. Verified Self-Contained Module (`lfkModule_ok`) -/

private theorem lfkModule_acyclic : lfkModule.checkAcyclic = true := by t_kernel_rfl

/-- Every function in `lfkModule` (7 `LcnfC0BigNum` primitives + 10 `lfk_*` functions) is
well-formed and satisfies its contract in `lfkEnv` (`<= std3`, zero externs). -/
public theorem lfkModule_ok : ModuleOk lfkEnv lfkModule := by
  refine Module.moduleOk_of_checkAcyclic lfkModule_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wf
    · exact bn_copy_wf
    · exact bn_zero_wf
    · exact bn_cmp_fixed_wf
    · exact bn_cmp_wf
    · exact bn_add_wf
    · exact bn_mul_wf
    · exact lfk_add128_pair_wf
    · exact lfk_accum_hyp_i128_wf
    · exact lfk_check_eq_i128_wf
    · exact lfk_accum_i128_wf
    · exact lfk_bn_add_acc_wf
    · exact lfk_accum_hyp_bn_wf
    · exact lfk_check_eq_bn_wf
    · exact lfk_accum_bn_wf
    · exact lfk_check_words_wf
    · exact lfk_check_bytes_wf
  · simp only [lfkModule, lfkFns, lfkCore_fns, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact bn_trim_wp lfkEnv
    · exact bn_copy_wp lfkEnv
    · exact bn_zero_wp lfkEnv
    · exact bn_cmp_fixed_wp lfkEnv
    · exact bn_cmp_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact bn_add_wp lfkEnv (fun _ _ _ _ h => h)
    · exact bn_mul_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_add128_pair_wp lfkEnv
    · exact lfk_accum_hyp_i128_wp lfkEnv (fun _ _ _ _ h => h)
    · exact lfk_check_eq_i128_wp lfkEnv
    · exact lfk_accum_i128_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h)
    · exact lfk_bn_add_acc_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_accum_hyp_bn_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_eq_bn_wp lfkEnv (fun _ _ _ _ h => h)
    · exact lfk_accum_bn_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_words_wp lfkEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact lfk_check_bytes_wp lfkEnv (fun _ _ _ _ h => h)

end LeanQbe.T.Examples.GrindCheckers.Linarith
