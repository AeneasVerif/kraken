/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesSubMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Crp
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard

/-!
# Shared `CRP1` Top-Level Dispatcher WP Proof (`Cpc.CheckCore.Proofs.Sub.CrpCheck`)

FrameCalc WP soundness proof (`<= std3`, `set_option framecalc.check true`) for
`cpc_check_sub_crp` in `Cpc.CheckCore.Src.SubAcCrpLia`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std.ExtHashMap Lean.Grind LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.GrindCheckers LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC CpcWpKit

/-! ## 1. Pure Arithmetic, BitVec, & List Helpers -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem wp_let_tail1 {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k1, a = k1 → wp Γ Q X (f k1) m) : wp Γ Q X (f a) m := h a rfl

private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl

private theorem wp_ld_st64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p v : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i64 → Expr Val Cont rs} (hm : (bytes p st.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 8 ≤ 128)
    (hsl : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := wp_load_state_u64 off hm ha ho hsl hk

private theorem wp_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk

private theorem wp_ld_sh_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk

private theorem nat_pos_of_bv64_ne0 {x : BitVec 64} (h : x ≠ 0#64) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)

private theorem nat_eq_one_of_le1_ne0 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 0) : n = 1 :=
  Nat.le_antisymm hle (Nat.pos_of_ne_zero hne)

private theorem nat_eq_zero_of_le1_ne1 {n : Nat} (hle : n ≤ 1) (hne : n ≠ 1) : n = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne))

private theorem bv64_add_of_le {a b : BitVec 64} {A B : Nat}
    (ha : a.toNat ≤ A) (hb : b.toNat ≤ B) (h : A + B < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat :=
  (BitVec.toNat_add a b).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add ha hb) h))

private theorem bv64_shl2_of_lt {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 2 : Nat)).toNat = 4 * x.toNat := by
  change (x <<< (2 : Nat)).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv64_shl3_of_lt {x : BitVec 64} (h : 8 * x.toNat < 2 ^ 64) :
    (x <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * x.toNat := by
  change (x <<< (3 : Nat)).toNat = 8 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv64_add4_ne_self (x : BitVec 64) : x + 4#64 ≠ x := fun h => by
  have h1 : (x + 4#64) - x = x - x := congrArg (· - x) h
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm x 4#64, BitVec.add_assoc,
    ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero] at h1
  exact absurd h1 (by decide)

private theorem mul4_div4_add {s p : Nat} (h4 : s % 4 = 0) : s + 4 * p = 4 * (s / 4 + p) := by
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)]

private theorem step_arg_rd_bnd {b nP nA k len : Nat} (hk : k < nA)
    (hend : 4 * (b + 4 + nP + nA) ≤ len) : 4 * (b + (4 + nP + k)) + 4 ≤ len := by
  rw [← Nat.mul_succ,
    show (b + (4 + nP + k)).succ = b + 4 + nP + (k + 1) by
      simp only [Nat.succ_eq_add_one, Nat.add_assoc]]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hk (b + 4 + nP))) hend

private theorem off_mul8_add8_le {off n k len : Nat} (hbnd : off + 8 * n ≤ len) (hk : k < n) :
    off + 8 * k + 8 ≤ len :=
  Nat.add_assoc off (8 * k) 8 ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_succ 8 k ▸ Nat.mul_le_mul_left 8 hk) off) hbnd

private theorem aux_span_end_cert {auxOff auxBytes o l clen : Nat}
    (ho : o ≤ auxBytes) (hl : l ≤ auxBytes - o) (hfit : auxOff + auxBytes ≤ clen) :
    auxOff + o + l ≤ clen :=
  Nat.add_assoc auxOff o l ▸
    Nat.le_trans (Nat.add_le_add_left (Nat.add_sub_of_le ho ▸ Nat.add_le_add_left hl o) auxOff) hfit

private theorem scrBase_fit {workPtr workLen : BitVec 64} {scrOff : Nat}
    (hfit : workPtr.toNat + workLen.toNat < 2 ^ 64) (hle : scrOff ≤ workLen.toNat) :
    (workPtr + BitVec.ofNat 64 scrOff).toNat + (workLen.toNat - scrOff) < 2 ^ 64 := by
  have hscrLt : scrOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle workLen.isLt
  have haddLt : workPtr.toNat + scrOff < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hfit
  rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt hscrLt, Nat.mod_eq_of_lt haddLt,
    Nat.add_assoc, Nat.add_sub_of_le hle]
  exact hfit

private theorem crp_rawSw_nat {workLen : BitVec 64} {scrOff : Nat} (hle : scrOff ≤ workLen.toNat) :
    (((workLen - BitVec.ofNat 64 scrOff) >>> (3 : Nat)) <<< (3 : Nat)).toNat =
      ((workLen.toNat - scrOff) / 8) * 8 := by
  have hltScr : scrOff < 2 ^ 64 := Nat.lt_of_le_of_lt hle workLen.isLt
  have hsub : (workLen - BitVec.ofNat 64 scrOff).toNat = workLen.toNat - scrOff := by
    rw [BitVec.toNat_sub_of_le
        (BitVec.le_def.mpr (by rw [bv64_ofNat_toNat_of_lt hltScr]; exact hle)),
      bv64_ofNat_toNat_of_lt hltScr]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, hsub, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8)
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) workLen.isLt))

private theorem stepHdr_flags_toNat {sh : CpcStepHdr} {hdr : StepHeader} (hm : sh.toWire = hdr) :
    hdr.flags.toNat = (sh.opc_flags >>> 16).toNat := by
  rw [← hm]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
  change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul sh.opc_flags.isLt)

private theorem bytesOf_i64_eq_bytes64 :
    ∀ ws : List (BitVec 64), bytesOf (t := i64) ws = bytes64 ws
  | [] => rfl
  | w :: ws => by
    change Int.toBytes 8 w.toInt ++ bytesOf (t := i64) ws =
      Int.toBytes 8 w.toInt ++ bytes64 ws
    rw [bytesOf_i64_eq_bytes64 ws]

private theorem crp_step_arg_bounds {auxBytesVal : BitVec 32}
    {cpOffBv cpLenBv ccOffBv ccLenBv certPtr : BitVec 64} {auxOff : Nat}
    (hcpOLeB : cpOffBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal).toNat)
    (hcpLLeB : cpLenBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal - cpOffBv).toNat)
    (hccOLeB : ccOffBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal).toNat)
    (hccLLeB : ccLenBv.toNat ≤ (BitVec.setWidth 64 auxBytesVal - ccOffBv).toNat)
    (hcpL8B : (cpLenBv &&& 7#64) = 0#64)
    (hccL8B : (ccLenBv &&& 7#64) = 0#64)
    (hcpGe16 : 16 ≤ cpLenBv.toNat) :
    let auxB := auxBytesVal.toNat
    cpOffBv.toNat ≤ auxB ∧ cpLenBv.toNat ≤ auxB - cpOffBv.toNat ∧
    ccOffBv.toNat ≤ auxB ∧ ccLenBv.toNat ≤ auxB - ccOffBv.toNat ∧
    cpLenBv.toNat % 8 = 0 ∧ ccLenBv.toNat % 8 = 0 ∧ 16 ≤ cpLenBv.toNat ∧
    certPtr + BitVec.ofNat 64 auxOff + cpOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + cpOffBv.toNat) ∧
    certPtr + BitVec.ofNat 64 auxOff + ccOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + ccOffBv.toNat) := by
  intro auxB
  have hauxN : (BitVec.setWidth 64 auxBytesVal).toNat = auxB := bv32_setWidth64_toNat _
  have hcpOLe : cpOffBv.toNat ≤ auxB := by rwa [hauxN] at hcpOLeB
  have hcpLLe : cpLenBv.toNat ≤ auxB - cpOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hcpOLeB), hauxN] at hcpLLeB
  have hccOLe : ccOffBv.toNat ≤ auxB := by rwa [hauxN] at hccOLeB
  have hccLLe : ccLenBv.toNat ≤ auxB - ccOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hccOLeB), hauxN] at hccLLeB
  have hcpL8 : cpLenBv.toNat % 8 = 0 := Common.toNat_mod8_of_and7 cpLenBv hcpL8B
  have hccL8 : ccLenBv.toNat % 8 = 0 := Common.toNat_mod8_of_and7 ccLenBv hccL8B
  have heqOfNat : ∀ x : BitVec 64, x = BitVec.ofNat 64 x.toNat := fun x =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  exact ⟨hcpOLe, hcpLLe, hccOLe, hccLLe, hcpL8, hccL8, hcpGe16,
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat cpOffBv],
    by rw [← ptr_add_ofNat_assoc, ← heqOfNat ccOffBv]⟩

private theorem crp_pack_nv_prof {nVars prof : BitVec 64}
    (hnv : nVars.toNat < 2 ^ 32) (hp : prof.toNat < 2 ^ 32) :
    let pk := nVars ||| (prof <<< 32)
    (pk &&& 0xFFFFFFFF#64).toNat = nVars.toNat ∧ (pk >>> 32).toNat = prof.toNat := by
  intro pk
  have hand : (nVars &&& (prof <<< 32)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hi : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [hi]
    · have hf : nVars.getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hnv
          (Nat.pow_le_pow_right (d_true rfl) (Nat.le_of_not_lt hi)))
      rw [hf, Bool.false_and]
  have hsh : (prof <<< 32).toNat = prof.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hp (d_true rfl))]
  have htotLt : nVars.toNat + prof.toNat * 2 ^ 32 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right hnv _)
      (by rw [Nat.add_comm, ← Nat.succ_mul]; exact Nat.mul_le_mul_right (2 ^ 32) hp)
  have htot : pk.toNat = nVars.toNat + prof.toNat * 2 ^ 32 := by
    dsimp only [pk]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, Nat.mod_eq_of_lt htotLt]
  refine ⟨?_, ?_⟩
  · rw [BitVec.toNat_and, htot, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnv]
  · rw [BitVec.toNat_ushiftRight, htot, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (d_true rfl), Nat.div_eq_of_lt hnv, Nat.zero_add]

private theorem crp_vmap_base_bnd {auxOff auxBytes vmapOff hdrWords clen : Nat}
    {hwBv nVarsBv : BitVec 64} (hhdr : hdrWords = 1 ∨ hdrWords = 2) (hhw : hwBv.toNat = hdrWords)
    (hnv : nVarsBv.toNat ≤ 0x04000000) (hvmO : vmapOff ≤ auxBytes)
    (hfit : auxOff + auxBytes ≤ clen)
    (hbnd : ((hwBv + nVarsBv) <<< (2 : Nat)).toNat ≤ auxBytes - vmapOff) :
    (auxOff + vmapOff + 4 * (hdrWords - 1)) + 4 * (1 + nVarsBv.toNat) ≤ clen := by
  have hhwLe : hwBv.toNat ≤ 2 := by rw [hhw]; rcases hhdr with rfl | rfl <;> decide
  have hadd : (hwBv + nVarsBv).toNat = hdrWords + nVarsBv.toNat := by
    rw [bv64_add_of_le hhwLe hnv (by decide), hhw]
  have h4lt : 4 * (hwBv + nVarsBv).toNat < 2 ^ 64 := by
    rw [hadd]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add (hhw ▸ hhwLe) hnv)) (by decide)
  have hsh := bv64_shl2_of_lt h4lt
  rw [hsh, hadd] at hbnd
  have hrem := aux_span_end_cert hvmO hbnd hfit
  rcases hhdr with rfl | rfl
  · exact hrem
  · rw [Nat.add_assoc (auxOff + vmapOff), ← Nat.mul_add, ← Nat.add_assoc 1 1 nVarsBv.toNat]
    simpa [Nat.add_assoc] using hrem

private theorem crp_block_step_arith {certPtr cpPtr posW lenBv : BitVec 64}
    {auxOff cpOff pwLen : Nat} (hcpPtr : cpPtr = certPtr + BitVec.ofNat 64 (auxOff + cpOff))
    (hpwLt : pwLen < 2 ^ 30) (hposLt : posW.toNat < pwLen) (hlenLe : lenBv.toNat ≤ pwLen) :
    (posW <<< (OfNat.ofNat 3 : Nat)).toNat = 8 * posW.toNat ∧
    cpPtr + (posW <<< (3 : Nat)) = certPtr + BitVec.ofNat 64 (auxOff + cpOff + 8 * posW.toNat) ∧
    ((posW + 1#64) + lenBv).toNat = posW.toNat + 1 + lenBv.toNat := by
  have hpos30 : posW.toNat < 2 ^ 30 := Nat.lt_trans hposLt hpwLt
  have h8lt : 8 * posW.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpos30 (d_true rfl)) (d_true rfl)
  have hp8 := bv64_shl3_of_lt h8lt
  have hptr : cpPtr + (posW <<< (3 : Nat)) =
      certPtr + BitVec.ofNat 64 (auxOff + cpOff + 8 * posW.toNat) := by
    rw [hcpPtr, show (posW <<< (3 : Nat)) = BitVec.ofNat 64 (8 * posW.toNat) from
      BitVec.eq_of_toNat_eq (by rw [hp8, bv64_ofNat_toNat_of_lt h8lt]), ptr_add_ofNat_assoc]
  have h1 : (posW + 1#64).toNat = posW.toNat + 1 :=
    bv64_add_of_le (A := 2 ^ 30) (B := 1) (Nat.le_of_lt hpos30) (Nat.le_refl _) (d_true rfl)
  have h2 : ((posW + 1#64) + lenBv).toNat = posW.toNat + 1 + lenBv.toNat := by
    rw [bv64_add_of_le (A := 2 ^ 30 + 1) (B := 2 ^ 30)
      (by rw [h1]; exact Nat.add_le_add_right (Nat.le_of_lt hpos30) 1)
      (Nat.le_of_lt (Nat.lt_of_le_of_lt hlenLe hpwLt)) (by decide), h1]
  exact ⟨hp8, hptr, h2⟩

private theorem list_take_add_crp {α : Type} (xs : List α) (a b : Nat) :
    xs.take (a + b) = xs.take a ++ (xs.drop a).take b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a => simp [Nat.succ_add, ih a]

private theorem crp_block_at {pwords : List (BitVec 64)} {posW len : Nat}
    (hfit : posW + 1 + len ≤ pwords.length)
    (hlen : (pwords[posW]'(Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ len) hfit))).toNat =
      len) :
    let b := (pwords.drop (posW + 1)).take len
    b.length = len ∧
    (pwords.drop posW).take (1 + len) = BitVec.ofNat 64 b.length :: b := by
  intro b
  have hposLt : posW < pwords.length :=
    Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ len) hfit)
  have hbL : b.length = len := by
    dsimp only [b]
    rw [List.length_take_of_le (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hfit))]
  have hlt64 : len < 2 ^ 64 := hlen ▸ (pwords[posW]'hposLt).isLt
  have hwEq : BitVec.ofNat 64 len = pwords[posW]'hposLt :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, hlen])
  refine ⟨hbL, ?_⟩
  rw [List.drop_eq_getElem_cons hposLt, Nat.one_add, List.take_succ_cons, hbL, hwEq]

private theorem crp_hyp_list_snoc {pwords : List (BitVec 64)}
    {hypBlocks : List (List (BitVec 64))} {posW lenH : Nat}
    (hge2 : 2 ≤ posW) (hfit : posW + 1 + lenH ≤ pwords.length)
    (hlen : (pwords[posW]'(Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ lenH) hfit))).toNat =
      lenH)
    (hpre : (pwords.drop 2).take (posW - 2) =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)) :
    let hb := (pwords.drop (posW + 1)).take lenH
    (pwords.drop 2).take (posW + 1 + lenH - 2) =
      (hypBlocks ++ [hb]).flatMap (fun b => BitVec.ofNat 64 b.length :: b) := by
  intro hb
  rcases crp_block_at hfit hlen with ⟨_, hblk⟩
  rw [show posW + 1 + lenH - 2 = (posW - 2) + (1 + lenH) by
        rw [Nat.add_assoc, Nat.sub_add_comm hge2],
    list_take_add_crp, hpre, List.drop_drop, Nat.add_sub_of_le hge2, hblk,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem crp_goal_split {pwords : List (BitVec 64)}
    {hypBlocks : List (List (BitVec 64))} {posW len0 len1 : Nat}
    (hge2 : 2 ≤ posW) (hfit0 : posW + 1 + len0 < pwords.length)
    (hlen0 : (pwords[posW]'(Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ len0)
      (Nat.le_of_lt hfit0)))).toNat = len0)
    (hfit1 : (posW + 1 + len0) + 1 + len1 = pwords.length)
    (hlen1 : (pwords[posW + 1 + len0]'hfit0).toNat = len1)
    (hpre : (pwords.drop 2).take (posW - 2) =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)) :
    let goal0 := (pwords.drop (posW + 1)).take len0
    let goal1 := (pwords.drop ((posW + 1 + len0) + 1)).take len1
    pwords.drop 2 =
      hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++
        (BitVec.ofNat 64 goal0.length :: goal0) ++
        (BitVec.ofNat 64 goal1.length :: goal1) ∧
    (pwords.drop posW).take ((1 + len0) + (1 + len1)) =
      (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) := by
  intro goal0 goal1
  rcases crp_block_at (Nat.le_of_lt hfit0) hlen0 with ⟨_, hblk0⟩
  rcases crp_block_at (Nat.le_of_eq hfit1) hlen1 with ⟨_, hblk1⟩
  have hpair : (pwords.drop posW).take ((1 + len0) + (1 + len1)) =
      (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) := by
    rw [list_take_add_crp, hblk0, List.drop_drop, (Nat.add_assoc posW 1 len0).symm, hblk1]
  refine ⟨?_, hpair⟩
  have hall : (pwords.drop 2).take (pwords.length - 2) = pwords.drop 2 :=
    List.take_of_length_le (by simp)
  have hlenEq : pwords.length - 2 = (posW - 2) + ((1 + len0) + (1 + len1)) := by
    rw [← hfit1, Nat.add_assoc (posW + 1 + len0), Nat.add_assoc posW, Nat.add_assoc posW,
      Nat.sub_add_comm hge2]
  rw [← hall, hlenEq, list_take_add_crp, hpre, List.drop_drop, Nat.add_sub_of_le hge2, hpair,
    ← List.append_assoc]

/-! ## 2. Sub-AST Slicing & Top-Level `cpc_check_sub_crp_wp` -/

private c0_subexpr_slice! crpTopSlice from cpc_check_sub_crp_body at []
  cut [kHypLoop at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
         to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF,
         to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
         body 0, to_jnz, jnzF]]
private c0_subexpr! crpHypRaw from cpc_check_sub_crp_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_group, body 0, to_group, body 0, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0,
   to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0,
   body 0, to_jnz, jnzF]
private c0_subexpr_slice! crpHypSlice from crpHypRaw at []
  cut [kBv64 at [to_loop, body 0, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_group, body 0, to_jnz, jnzT],
       kInt at [to_loop, body 0, to_jnz, jnzF, to_group, body 0,
         to_jnz, jnzF, to_group, body 0, to_jnz, jnzF]]

private theorem wp_crp_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAgree : AgreesSharedSubs Γ)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec)
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workPtr workLen stepPtr modeFlags : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx pos vmapBaseOff : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    {flagsBv : BitVec 32}
    {cpOffBv cpLenBv ccOffBv ccLenBv crpModeBv nHypsBv nVarsBv vmapBasePtr profBv : BitVec 64}
    {pwords : List (BitVec 64)}
    (hstepPtr : stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos))
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hscrOffLe : (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff ≤ workLen.toNat)
    (hstWLen : ws.state.work_len = workLen)
    (hstScr : ws.state.scratch_off =
      BitVec.ofNat 64 (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff)
    (hopcCrp : s.header.opc = StepOp.subCrp.toUInt16)
    (hflagsNat : s.header.flags.toNat = flagsBv.toNat) (hflLe1 : flagsBv.toNat ≤ 1)
    (hSubExtOk : s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (hprofFlags : (flagsBv = 0#32 ∧ profBv.toNat = 0) ∨
      (flagsBv = 1#32 ∧ (profBv.toNat = 1 ∨
        (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true))))
    (hprofLe2 : profBv.toNat ≤ 2)
    (hcpLLe : cpLenBv.toNat ≤ c.header.auxBytes.toNat - cpOffBv.toNat)
    (hccLLe : ccLenBv.toNat ≤ c.header.auxBytes.toNat - ccOffBv.toNat)
    (hcpPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + cpOffBv =
      certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + cpOffBv.toNat))
    (hccPtrEq : certPtr + BitVec.ofNat 64 c.header.layout.auxOff + ccOffBv =
      certPtr + BitVec.ofNat 64 (c.header.layout.auxOff + ccOffBv.toNat))
    (hcpEnd : c.header.layout.auxOff + cpOffBv.toNat + cpLenBv.toNat ≤ cert.length)
    (hccEnd : c.header.layout.auxOff + ccOffBv.toNat + ccLenBv.toNat ≤ cert.length)
    (hdisj : ccLenBv.toNat = 0 ∨ cpOffBv.toNat + cpLenBv.toNat ≤ ccOffBv.toNat ∨
      ccOffBv.toNat + ccLenBv.toNat ≤ cpOffBv.toNat)
    (hpwordsLen : pwords.length = cpLenBv.toNat / 8)
    (hpwords2 : 2 ≤ pwords.length) (hpwords30 : pwords.length < 2 ^ 30)
    (hpwordsBo : bytes64 pwords =
      (cert.drop (c.header.layout.auxOff + cpOffBv.toNat)).take cpLenBv.toNat)
    (hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (c.header.layout.auxOff + cpOffBv.toNat)).take (8 * pwords.length))
    (hpwordsBnd : c.header.layout.auxOff + cpOffBv.toNat + 8 * pwords.length ≤ cert.length)
    (hgd0 : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat) (hmodeLe2 : crpModeBv.toNat ≤ 2)
    (hnExprsPos : 0 < (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat - 2
      else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat)
    (hnExprsMode : crpModeBv.toNat ≠ 2 →
      (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2)
    (hnHypsMax : nHypsBv.toNat ≤ 256) (hnVarsMax : nVarsBv.toNat ≤ 0x04000000)
    (hvbPtr : vmapBasePtr = certPtr + BitVec.ofNat 64 vmapBaseOff)
    (hvmapBaseBnd : vmapBaseOff + 4 * (1 + nVarsBv.toNat) ≤ cert.length)
    (hvmapOk : ∀ vt ∈ auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat,
      vt.toNat < (⟨p, c⟩ : DagView).nNodes ∧
      (⟨p, c⟩ : DagView).nodeSortExt vt.toNat =
        (if profBv.toNat = 0 then .bv 64 else if profBv.toNat = 1 then .int else .real))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ (r : BitVec 64) (m' : Mem 64), (r = 0#64 ∨ r = 1#64) →
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
          (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆
        F) m' →
      (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) → Q (r, ()) m') :
    wp Γ Q X (crpHypRaw workPtr stepPtr flagsBv cpLenBv ccLenBv
      (certPtr + BitVec.ofNat 64 c.header.layout.auxOff + cpOffBv)
      (certPtr + BitVec.ofNat 64 c.header.layout.auxOff + ccOffBv)
      crpModeBv nHypsBv nVarsBv vmapBasePtr profBv) m := by
  have hBv64 := has_crp_bv64_check hAgree; have hInt := has_crp_int_check hAgree
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have hworkFit := hact.2.1
  have haux32 : c.header.auxBytes.toNat < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  fsplit_wp crpHypSlice_eq
  refine wp_let_tail2 fun kBv64 kInt hkBv64 hkInt => ?_
  unfold crpHypSlice
  have hpwordsBvN : (cpLenBv >>> (OfNat.ofNat 3 : Nat)).toNat = pwords.length := by
    change (cpLenBv >>> (3 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact hpwordsLen.symm
  rcases crp_pack_nv_prof (nVars := nVarsBv) (prof := profBv)
    (Nat.lt_of_le_of_lt hnVarsMax (d_true rfl)) (Nat.lt_of_le_of_lt hprofLe2 (d_true rfl)) with
    ⟨hnvLo, hprofHi⟩
  let pwordsBv : Val i64 := cpLenBv >>> (OfNat.ofNat 3 : Nat)
  let vmapTids := auxVmapTids (cert.drop vmapBaseOff) 0 nVarsBv.toNat
  fsteps_straight
  refine wp_loop_inv (ts := [i64, i64])
    (fun ql ml => 2 ≤ ql.1.toNat ∧ ql.1.toNat ≤ pwords.length ∧ ql.2.1.toNat ≤ nHypsBv.toNat ∧
      InvMem ml ∧ ∃ hypBlocks : List (List (BitVec 64)), hypBlocks.length = ql.2.1.toNat ∧
        (pwords.drop 2).take (ql.1.toNat - 2) =
          hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ∧
        ∀ hb ∈ hypBlocks, DagClauseJustifies d premTerms s.header.concl
          (fun ft => DagAtomMatchesCrpItem d profBv.toNat vmapTids false false ft hb [])
          (fun ct => DagAtomMatchesCrpItem d profBv.toNat vmapTids true false ct hb []))
    (fun ql _ => nHypsBv.toNat - ql.2.1.toNat)
    (fun _ hJ0 => by
      fsteps_straight
      exact hJ0 (2#64, 0#64, ()) m
        ⟨by decide, hpwords2, Nat.zero_le _, hm, [], rfl, rfl, fun _ h => by cases h⟩)
    (fun _ ql ml ⟨hposGe2, hposLe, hhiLe, hmL, hypBlocks, hhbLen, hhbPre, hhbOk⟩ ihH => ?_)
  let posW := ql.1; let hi := ql.2.1; (try dsimp only [Blocks.get_here])
  fguard_split hhiLt hhiGe
  · have herr0L : Q (0#64, ()) ml := herr0 ml hmL
    fguard_ok herr0L => hposLtB
    have hposLt : posW.toNat < pwords.length := hpwordsBvN ▸ hposLtB
    have hmCertL : (bytes certPtr cert ⋆
        (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) ml := by fperm hmL
    have hp8_0 := bv64_shl3_of_lt (x := posW)
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hposLt hpwords30) (d_true rfl))
        (d_true rfl))
    fsteps_straight
    refine wp_call_aux_rd64_off hAux64 hcpPtrEq hp8_0 hcertFit
      (off_mul8_add8_le hpwordsBnd hposLt) hmCertL ?_
    rw [auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hposLt]
    let lenHBv := pwords[posW.toNat]'hposLt
    fguard_ok herr0L => hlenHNzB; fguard_ok herr0L => hlenHLeB; fguard_ok herr0L => hfitHB
    have hlenHPos : 1 ≤ lenHBv.toNat := nat_pos_of_bv64_ne0 hlenHNzB
    have hlenHLe : lenHBv.toNat ≤ pwords.length := hpwordsBvN ▸ hlenHLeB
    rcases crp_block_step_arith hcpPtrEq hpwords30 hposLt hlenHLe with ⟨_, hitemPtrH, hnextH⟩
    have hfitH : posW.toNat + 1 + lenHBv.toNat ≤ pwords.length := by
      change ((posW + 1#64) + lenHBv).toNat ≤ pwordsBv.toNat at hfitHB
      rwa [hnextH, hpwordsBvN] at hfitHB
    let hb := (pwords.drop (posW.toNat + 1)).take lenHBv.toNat
    rcases crp_block_at hfitH rfl with ⟨hhbL, hblkH⟩
    rcases bytesOf64_subslice_crp hpwordsBnd hpwordsBo' posW.toNat (1 + lenHBv.toNat)
      (Nat.add_assoc posW.toNat 1 _ ▸ hfitH) with ⟨_, hsubBoH⟩
    rw [hblkH] at hsubBoH
    fsteps_straight; c0_hcall hJust
    refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
      allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
      auxOff + cpOffBv.toNat + 8 * posW.toNat, vmapBaseOff, hb, [], F,
      hstepPtr, hact, Or.inl rfl, by rw [hnvLo]; exact hnVarsMax, by rw [hprofHi]; exact hprofLe2,
      hhbL ▸ hlenHPos, (fun h => by cases h), hitemPtrH,
      by change auxOff + cpOffBv.toNat + 8 * posW.toNat +
           8 * (BitVec.ofNat 64 hb.length :: hb).length ≤ cert.length
         rw [List.length_cons, hhbL, Nat.add_assoc, ← Nat.mul_add, Nat.add_comm lenHBv.toNat 1]
         exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8
           (Nat.add_assoc posW.toNat 1 _ ▸ hfitH)) _) hpwordsBnd,
      by change bytesOf (t := i64) (BitVec.ofNat 64 hb.length :: hb) =
           (cert.drop (auxOff + cpOffBv.toNat + 8 * posW.toNat)).take
             (8 * (BitVec.ofNat 64 hb.length :: hb).length)
         conv => rhs; rw [List.length_cons, hhbL, Nat.add_comm lenHBv.toNat 1]
         exact hsubBoH,
      hvbPtr, by rw [hnvLo]; exact hvmapBaseBnd, by rw [hnvLo, hprofHi]; exact hvmapOk, hmL,
      fun rj mlJ hrj01 hmJ hrjOk => ?_⟩
    fguard_ok (herr0 mlJ hmJ) => hrjNz; fsteps_straight
    have hjOk := hrjOk (hrj01.resolve_left hrjNz); dsimp only at hjOk
    rw [hnvLo, hprofHi] at hjOk
    have hhi1 : (hi + 1#64).toNat = hi.toNat + 1 :=
      bv64_add_of_le (A := 256) (B := 1) (Nat.le_trans hhiLe hnHypsMax) (Nat.le_refl _) (d_true rfl)
    refine ihH ((posW + 1#64) + lenHBv, hi + 1#64, ()) mlJ
      (by dsimp only; rw [hhi1]; exact Nat.sub_lt_sub_left hhiLt (Nat.lt_succ_self _))
      ⟨by rw [hnextH]; exact Nat.le_trans hposGe2 (Nat.le_trans (Nat.le_add_right _ 1)
          (Nat.le_add_right _ _)),
       by rw [hnextH]; exact hfitH, by rw [hhi1]; exact hhiLt, hmJ, hypBlocks ++ [hb],
       by rw [List.length_append, hhbLen, hhi1]; rfl,
       by rw [hnextH]; exact crp_hyp_list_snoc hposGe2 hfitH rfl hhbPre,
       fun b hbMem => (List.mem_append.mp hbMem).elim (hhbOk b)
         (fun h1 => by rw [List.mem_singleton.mp h1]; exact hjOk)⟩
  · have hhiEq : hi.toNat = nHypsBv.toNat := Nat.le_antisymm hhiLe hhiGe
    refine wp_join_state (fun endPos : BitVec 64 => (endPos, ()))
      (fun endPos mx => InvMem mx ∧ ∃ goal0 goal1 : List (BitVec 64),
        if crpModeBv.toNat = 2 then endPos = posW
        else ∃ (len0 len1 : Nat) (hf0 : posW.toNat + 1 + len0 < pwords.length),
          (pwords[posW.toNat]'(Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ len0)
            (Nat.le_of_lt hf0)))).toNat = len0 ∧
          endPos.toNat = (posW.toNat + 1 + len0) + 1 + len1 ∧
          endPos.toNat ≤ pwords.length ∧ (pwords[posW.toNat + 1 + len0]'hf0).toNat = len1 ∧
          goal0 = (pwords.drop (posW.toNat + 1)).take len0 ∧
          goal1 = (pwords.drop ((posW.toNat + 1 + len0) + 1)).take len1 ∧
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesCrpItem d profBv.toNat vmapTids true true ft goal0 goal1)
            (fun ct => DagAtomMatchesCrpItem d profBv.toNat vmapTids false true ct goal0 goal1))
      (fun _ endPos mx ⟨hmx, goal0, goal1, hgoalSpec⟩ => ?_)
      (fun _ hJg => ?_)
    · (try dsimp only [Blocks.get_here])
      fguard_ok (herr0 mx hmx) => hendEqB
      have hendEq : endPos.toNat = pwords.length := by rw [hendEqB, hpwordsBvN]
      have hgClose : if crpModeBv.toNat = 2 then
          pwords.drop 2 = hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)
        else (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat = nHypsBv.toNat + 2 ∧
          pwords.drop 2 = hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++
            (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) ∧
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesCrpItem d profBv.toNat vmapTids true true ft goal0 goal1)
            (fun ct => DagAtomMatchesCrpItem d profBv.toNat vmapTids false true ct goal0 goal1) :=
      by
        by_cases hm2 : crpModeBv.toNat = 2
        · simp only [hm2, ↓reduceIte] at hgoalSpec ⊢
          dsimp only [posW] at hgoalSpec
          rw [← hhbPre, ← hgoalSpec, hendEq, List.take_of_length_le (by simp)]
        · simp only [hm2, ↓reduceIte] at hgoalSpec ⊢
          rcases hgoalSpec with ⟨l0, l1, hf0, hl0, he2, _, hl1, rfl, rfl, hjG⟩
          exact ⟨hnExprsMode hm2,
            (crp_goal_split hposGe2 hf0 hl0 (he2.symm.trans hendEq) hl1 hhbPre).1, hjG⟩
      obtain ⟨_, hmStX⟩ := cpcWork_focus_state hmx
      fsteps_straight
      refine wp_ld_st64 40 hmStX (congrArg (_ + ·) rfl) (by decide) ws.state.slice_work_len ?_
      fsteps_straight
      refine wp_ld_st64 72 hmStX (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
      fsteps_straight; rw [hstWLen, hstScr]
      have hrawSw := crp_rawSw_nat hscrOffLe
      refine wp_sub_clamp_work_len rfl rfl (hrawSw ▸ Nat.div_mul_le_self remScr 8)
        (hrawSw ▸ Nat.mul_mod_left _ 8) rfl fun swBv hsw => ?_
      have hswLe := hsw.1; have hswCap := hsw.2.1
      obtain ⟨hpbL, hcbL, wb, Rcrp, hwbL, hmCrp, hUnfCrp⟩ := cpc_sub_aux_two_spans_ok
        hcpPtrEq hccPtrEq hcpEnd hccEnd hdisj hcertFit (scrBase_fit hworkFit hscrOffLe) hswLe hmx
      have hcp60 : cpLenBv.toNat < 2 ^ 60 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hcpLLe (Nat.sub_le _ _)) haux32) (d_true rfl)
      have hcc60 : ccLenBv.toNat < 2 ^ 60 :=
        Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hccLLe (Nat.sub_le _ _)) haux32) (d_true rfl)
      have hwb60 : wb.length < 2 ^ 60 := Nat.lt_of_le_of_lt (hwbL ▸ hswCap) (d_true rfl)
      have hfinish : ∀ (ps' : List (BitVec 64)) (mF : Mem 64)
          (hps'Bo : bytes64 ps' = sliceBytes cert (auxOff + cpOffBv.toNat) cpLenBv.toNat),
          InvMem mF →
          ((s.header.flags = 0 ∧ profBv.toNat = 0 ∧ Bv64ProbValid ps') ∨
           (s.header.flags = 1 ∧ modeAllowSubExt modeFlags = true ∧
             (profBv.toNat = 1 ∨ (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true)) ∧
             IntProbValid ps')) →
          Q (1#64, ()) mF := fun ps' mF hps'Bo hmFinal hvalid => by
        refine hQ 1#64 mF (Or.inr rfl) hmFinal fun _ => ?_
        have hpsEq : ps' = pwords := bytesOf64_inj (by
          rw [bytesOf_i64_eq_bytes64, bytesOf_i64_eq_bytes64, hps'Bo]; exact hpwordsBo.symm)
        rw [hpsEq] at hvalid
        exact ⟨hopcCrp, profBv.toNat, pwords, vmapTids, hpwords2,
          Nat.lt_trans hpwords30 (d_true rfl),
          hvalid, hvmapOk, hgd0.symm ▸ hmodeLe2, hnExprsPos, hypBlocks, goal0, goal1,
          by rw [hhbLen, hhiEq, hnHypsEq, hgd0],
          by simpa only [hgd0, ← hnHypsEq] using hgClose, hhbOk⟩
      fsteps_straight; fguard_split hfl0 hflNe0
      · rw [← hkBv64]
        have hsFl0 : s.header.flags = 0 := UInt16.toNat_inj.mp (by rw [hflagsNat, hfl0]; rfl)
        have hprof0 : profBv.toNat = 0 := by
          rcases hprofFlags with ⟨_, hp0⟩ | ⟨hbad, _⟩
          · exact hp0
          · rw [hfl0] at hbad; cases hbad
        fsteps_straight
        refine wp_ld_st64 72 hmStX (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
        fsteps_straight; rw [hstScr]; c0_hcall hBv64
        refine ⟨_, _, wb, Rcrp, hmCrp, hpbL.symm, hcbL.symm, hwbL.symm,
          by rw [hpbL]; exact hcp60, by rw [hcbL]; exact hcc60, hwb60,
          fun cr0 wb' mF hwb'L hmF hcr0Ok => ?_⟩
        have hmFinal : InvMem mF := hUnfCrp wb' mF (hwb'L.trans hwbL) hmF
        fguard_split hcr0 =>
          obtain ⟨ps', hps'Bo, hbvValid⟩ := hcr0Ok hcr0
          exact hfinish ps' mF hps'Bo hmFinal (Or.inl ⟨hsFl0, hprof0, hbvValid⟩)
        fsteps_straight; exact herr0 mF hmFinal
      · rw [← hkInt]
        have hfl1 : flagsBv = 1#32 := BitVec.eq_of_toNat_eq
          (nat_eq_one_of_le1_ne0 hflLe1 fun h => hflNe0 (BitVec.eq_of_toNat_eq h))
        have hsFl1 : s.header.flags = 1 := UInt16.toNat_inj.mp (by rw [hflagsNat, hfl1]; rfl)
        have hprof12 : profBv.toNat = 1 ∨ (profBv.toNat = 2 ∧ modeAllowReal modeFlags = true) := by
          rcases hprofFlags with ⟨hbad, _⟩ | ⟨_, hp12⟩
          · rw [hfl1] at hbad; cases hbad
          · exact hp12
        fsteps_straight
        refine wp_ld_st64 72 hmStX (congrArg (_ + ·) rfl) (by decide) ws.state.slice_scratch_off ?_
        fsteps_straight; rw [hstScr]; c0_hcall hInt
        refine ⟨_, _, wb, Rcrp, hmCrp, hpbL.symm, hcbL.symm, hwbL.symm,
          by rw [hpbL]; exact hcp60, by rw [hcbL]; exact hcc60, hwb60,
          fun cr1 wb' mF hwb'L hmF hcr1Ok => ?_⟩
        have hmFinal : InvMem mF := hUnfCrp wb' mF (hwb'L.trans hwbL) hmF
        fguard_split hcr1 =>
          obtain ⟨ps', hps'Bo, hintValid⟩ := hcr1Ok hcr1
          exact hfinish ps' mF hps'Bo hmFinal (Or.inr ⟨hsFl1, hSubExtOk hsFl1, hprof12, hintValid⟩)
        fsteps_straight; exact herr0 mF hmFinal
    · fguard_split hmNe2B hmEq2B
      · have hmNe2 : crpModeBv.toNat ≠ 2 := fun h => hmNe2B (BitVec.eq_of_toNat_eq h)
        have herr0L : Q (0#64, ()) ml := herr0 ml hmL
        fguard_ok herr0L => hposLtB
        have hposLt : posW.toNat < pwords.length := hpwordsBvN ▸ hposLtB
        have hmCertL : (bytes certPtr cert ⋆
            (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) ml := by fperm hmL
        have hp8_0 := bv64_shl3_of_lt (x := posW)
          (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hposLt hpwords30) (d_true rfl))
            (d_true rfl))
        fsteps_straight
        refine wp_call_aux_rd64_off hAux64 hcpPtrEq hp8_0 hcertFit
          (off_mul8_add8_le hpwordsBnd hposLt) hmCertL ?_
        rw [auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hposLt]
        let len0Bv := pwords[posW.toNat]'hposLt
        fguard_ok herr0L => hl0NzB; fguard_ok herr0L => hl0LeB; fguard_ok herr0L => hf0LtB
        have hl0Pos : 1 ≤ len0Bv.toNat := nat_pos_of_bv64_ne0 hl0NzB
        have hl0Le : len0Bv.toNat ≤ pwords.length := hpwordsBvN ▸ hl0LeB
        rcases crp_block_step_arith hcpPtrEq hpwords30 hposLt hl0Le with ⟨_, hitemPtrG, hpos1N⟩
        have hf0Lt : posW.toNat + 1 + len0Bv.toNat < pwords.length := by
          change ((posW + 1#64) + len0Bv).toNat < pwordsBv.toNat at hf0LtB
          rwa [hpos1N, hpwordsBvN] at hf0LtB
        let pos1Bv : Val i64 := (posW + (1 : Val i64)) + len0Bv
        have hpos1N' : pos1Bv.toNat = posW.toNat + 1 + len0Bv.toNat := hpos1N
        have hp1_8 : (pos1Bv <<< (OfNat.ofNat 3 : Nat)).toNat =
            8 * (posW.toNat + 1 + len0Bv.toNat) := by
          have h := bv64_shl3_of_lt (x := pos1Bv)
            (by rw [hpos1N']
                exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left
                  (Nat.lt_trans hf0Lt hpwords30) (d_true rfl)) (d_true rfl))
          rwa [hpos1N'] at h
        fsteps_straight
        refine wp_call_aux_rd64_off hAux64 hcpPtrEq hp1_8 hcertFit
          (off_mul8_add8_le hpwordsBnd hf0Lt) hmCertL ?_
        rw [auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' hf0Lt]
        let len1Bv := pwords[posW.toNat + 1 + len0Bv.toNat]'hf0Lt
        fguard_ok herr0L => hl1NzB; fguard_ok herr0L => hl1LeB; fguard_ok herr0L => hf1LeB
        have hl1Pos : 1 ≤ len1Bv.toNat := nat_pos_of_bv64_ne0 hl1NzB
        have hl1Le : len1Bv.toNat ≤ pwords.length := hpwordsBvN ▸ hl1LeB
        have hpos2N : ((pos1Bv + (1 : Val i64)) + len1Bv).toNat =
            (posW.toNat + 1 + len0Bv.toNat) + 1 + len1Bv.toNat := by
          have h := (crp_block_step_arith hcpPtrEq hpwords30 (hpos1N.symm ▸ hf0Lt) hl1Le).2.2
          rwa [hpos1N] at h
        have hf1Le : (posW.toNat + 1 + len0Bv.toNat) + 1 + len1Bv.toNat ≤ pwords.length := by
          change ((pos1Bv + (1 : Val i64)) + len1Bv).toNat ≤ pwordsBv.toNat at hf1LeB
          rwa [hpos2N, hpwordsBvN] at hf1LeB
        let goal0 := (pwords.drop (posW.toNat + 1)).take len0Bv.toNat
        let goal1 := (pwords.drop ((posW.toNat + 1 + len0Bv.toNat) + 1)).take len1Bv.toNat
        rcases crp_block_at (Nat.le_of_lt hf0Lt) rfl with ⟨hg0L, hblk0⟩
        rcases crp_block_at hf1Le rfl with ⟨hg1L, hblk1⟩
        have hpairBlk : (pwords.drop posW.toNat).take ((1 + len0Bv.toNat) + (1 + len1Bv.toNat)) =
            (BitVec.ofNat 64 goal0.length :: goal0) ++ (BitVec.ofNat 64 goal1.length :: goal1) := by
          rw [list_take_add_crp, hblk0, List.drop_drop, (Nat.add_assoc posW.toNat 1 _).symm, hblk1]
        have hpairLe : posW.toNat + ((1 + len0Bv.toNat) + (1 + len1Bv.toNat)) ≤ pwords.length := by
          rwa [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
        rcases bytesOf64_subslice_crp hpwordsBnd hpwordsBo' posW.toNat
          ((1 + len0Bv.toNat) + (1 + len1Bv.toNat)) hpairLe with ⟨_, hsubBoG⟩
        rw [hpairBlk] at hsubBoG
        fsteps_straight; c0_hcall hJust
        refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
          allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
          auxOff + cpOffBv.toNat + 8 * posW.toNat, vmapBaseOff, goal0, goal1, F,
          hstepPtr, hact, Or.inr rfl, by rw [hnvLo]; exact hnVarsMax,
          by rw [hprofHi]; exact hprofLe2, hg0L ▸ hl0Pos, fun _ => hg1L ▸ hl1Pos, hitemPtrG,
          by change auxOff + cpOffBv.toNat + 8 * posW.toNat +
               8 * ((BitVec.ofNat 64 goal0.length :: goal0) ++
                 (BitVec.ofNat 64 goal1.length :: goal1)).length ≤ cert.length
             rw [List.length_append, List.length_cons, List.length_cons, hg0L, hg1L,
               Nat.add_comm len0Bv.toNat 1, Nat.add_comm len1Bv.toNat 1, Nat.add_assoc,
               ← Nat.mul_add]
             exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hpairLe) _) hpwordsBnd,
          by change bytesOf (t := i64) ((BitVec.ofNat 64 goal0.length :: goal0) ++
               (BitVec.ofNat 64 goal1.length :: goal1)) =
               (cert.drop (auxOff + cpOffBv.toNat + 8 * posW.toNat)).take
                 (8 * ((BitVec.ofNat 64 goal0.length :: goal0) ++
                   (BitVec.ofNat 64 goal1.length :: goal1)).length)
             conv => rhs; rw [List.length_append, List.length_cons, List.length_cons, hg0L, hg1L,
               Nat.add_comm len0Bv.toNat 1, Nat.add_comm len1Bv.toNat 1]
             exact hsubBoG,
          hvbPtr, by rw [hnvLo]; exact hvmapBaseBnd, by rw [hnvLo, hprofHi]; exact hvmapOk, hmL,
          fun rg mlG hrg01 hmG hrgOk => ?_⟩
        fguard_ok (herr0 mlG hmG) => hrgNz; fsteps_straight
        have hgOk := hrgOk (hrg01.resolve_left hrgNz); dsimp only at hgOk
        rw [hnvLo, hprofHi] at hgOk
        refine hJg ((pos1Bv + (1 : Val i64)) + len1Bv) mlG ⟨hmG, goal0, goal1, ?_⟩
        simp only [hmNe2, ↓reduceIte]
        exact ⟨len0Bv.toNat, len1Bv.toNat, hf0Lt, rfl, hpos2N, hpos2N ▸ hf1Le, rfl, rfl, rfl, hgOk⟩
      · fsteps_straight
        have hmEq2 : crpModeBv.toNat = 2 := by rw [hmEq2B]; rfl
        exact hJg posW ml ⟨hmL, [], [], by simp [hmEq2]⟩

public theorem cpc_check_sub_crp_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hAux64 : Γ.Has "cpc_aux_rd64" cpcAuxRd64Spec)
    (hJust : Γ.Has "cpc_crp_justify_item" cpcCrpJustifyItemSpec) :
    ∀ xs m Q X, cpcCheckSubCrpSpec xs m Q X → Func.wp Γ cpc_check_sub_crp_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, modeFlags, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F, hstepPtr, hact, hm, hQ⟩
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm
  have hu := rawStepRuleActiveCtx_unpack hact; dsimp only at hu
  rcases hu with ⟨hcf, hcertFit, htotN32, _, _, hauxFit, hauxEq, hstIn0, hstCert, hstWLen, _,
    hstScr, hstTotN, _, hstep4, hsh16, hstepEnd, hhdrMatch, _, _, _, _⟩
  have hctx := hact.1; have hworkFit := hact.2.1; have hwlLe := hact.2.2.1
  have hinv := rawDagCtx_inv hctx
  have htotEq : p.header.nNodes.toNat + c.header.nNodesX.toNat = d.nNodes := by
    dsimp [d, DagView.nNodes]; rw [hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hwp := workLayout_props p.header.nNodes.toNat c.header (htotEq.symm ▸ htotN32)
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans hwp.2.2.2.2.2.2.2.2.2.2.2.1 hwlLe
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  let ch := certHdrAt cert; obtain ⟨_, hmSt0⟩ := cpcWork_focus_state hm
  have hmDag0 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hcertLe64 : cert.length ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hmCh := bytes_focus_certHdr hcf.1 hcertLe64 hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hsh16 hcertLe64 hmCert0
  rcases cpc_stepHdr_opc_props (sh := sh) hhdrMatch with
    ⟨_, hnPremBv, hnArgBv, _, _, _, hopcIff⟩
  have hflagsNat := stepHdr_flags_toNat hhdrMatch
  fsplit_wp crpTopSlice_eq
  refine wp_let_tail1 fun kHypLoop hkHypLoop => ?_
  unfold crpTopSlice
  refine wp_load_state_0 hmSt0 rfl ?_; fsteps_straight
  refine wp_ld_st64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  fsteps_straight; rw [hstIn0, hstCert]; c0_hcall hAuxOff
  refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]; fsteps_straight
  refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_; fsteps_straight
  refine wp_ld_sh0 hmSh hstepPtr ?_; fsteps_straight; refine wp_ld_sh0 hmSh hstepPtr ?_
  fsteps_straight
  refine wp_ld_sh_off 8 hmSh (congrArg (· + 8#64) hstepPtr) (by decide) sh.slice_n_prem ?_
  fsteps_straight
  refine wp_ld_sh_off 12 hmSh (congrArg (· + 12#64) hstepPtr) (by decide) sh.slice_n_arg ?_
  fguard_ok herr0M => hopcB; fguard_ok herr0M => hflLe1; fguard_ok herr0M => hna4B
  have hopcCrp : s.header.opc = StepOp.subCrp.toUInt16 := (hopcIff StepOp.subCrp.toUInt16).mp hopcB
  have hsArg4 : s.header.nArg.toNat = 4 := by rw [← UInt32.toNat_toBitVec, ← hnArgBv, hna4B]; rfl
  have hnPremEq : sh.n_prem.toNat = s.header.nPrem.toNat := by
    rw [hnPremBv, UInt32.toNat_toBitVec]
  refine wp_join_same (ts := [])
    (fun _ => s.header.flags = 1 → modeAllowSubExt modeFlags = true)
    (fun _ _ hSubExtOk => ?_)
    (fun _ hJext => by
      fguard_split _, hflNe1 =>
        fguard_ok herr0M => hmode; fsteps_straight
        exact hJext () fun _ => bne_iff_ne.mpr hmode
      fsteps_straight; refine hJext () fun hf1 =>
        absurd (BitVec.eq_of_toNat_eq (by rw [← hflagsNat, hf1]; rfl)) hflNe1)
  (try dsimp only [Blocks.get_here])
  have hstepSub : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    rw [hstepPtr, mul4_div4_add hstep4]
  have haidxN : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat =
      4 + s.header.nPrem.toNat := by
    rw [bv64_add_of_le (A := 4) (B := 2 ^ 32) (Nat.le_refl _)
      (by rw [bv32_setWidth64_toNat]; exact Nat.le_of_lt sh.n_prem.isLt) (d_true rfl),
      bv32_setWidth64_toNat, hnPremEq]; rfl
  have haidxK : ∀ k < 4,
      (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + BitVec.ofNat 64 k).toNat =
        4 + s.header.nPrem.toNat + k := fun k hk => by
    rw [bv64_add_of_le (A := 4 + 2 ^ 32) (B := 4)
      (haidxN ▸ Nat.add_le_add_left (Nat.le_of_lt s.header.nPrem.toBitVec.isLt) 4)
      (by rw [bv64_ofNat_toNat_of_lt (Nat.lt_trans hk (d_true rfl))]; exact Nat.le_of_lt hk)
      (d_true rfl), haidxN, bv64_ofNat_toNat_of_lt (Nat.lt_trans hk (d_true rfl))]
  have wpRdArg : ∀ {aIdx : Arg Val i64} {kOff : Nat} {cont : Tup Val [i32] → Expr Val Cont [i64]},
      kOff < 4 → aIdx.val.toNat = 4 + s.header.nPrem.toNat + kOff →
      wp Γ Q X (cont (BitVec.ofNat 32
        (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + kOff))), ())) m →
      wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepPtr, aIdx, ()) cont) m := fun hk ha cont =>
    wp_call_rd_u32_off hRd32 hstepSub ha hcertFit (step_arg_rd_bnd (hsArg4.symm ▸ hk) hstepEnd)
      hmCert0 cont
  fsteps_straight
  refine wpRdArg (kOff := 0) (d_true rfl) (by dsimp only [Arg.val]; exact haidxN) ?_
  fsteps_straight; refine wpRdArg (kOff := 1) (d_true rfl) (haidxK 1 (d_true rfl)) ?_
  fsteps_straight; refine wpRdArg (kOff := 2) (d_true rfl) (haidxK 2 (d_true rfl)) ?_
  fsteps_straight; refine wpRdArg (kOff := 3) (d_true rfl) (haidxK 3 (d_true rfl)) ?_
  fsteps_straight
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 0)))) = cpOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 1)))) = cpLenBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 2)))) = ccOffBv
  generalize BitVec.setWidth 64 (BitVec.ofNat 32
    (u32AtBytes cert (stepOff / 4 + pos + (4 + s.header.nPrem.toNat + 3)))) = ccLenBv
  fguard_ok herr0M; fguard_ok herr0M
  fguard_ok herr0M => hcpOLeB; fguard_ok herr0M => hcpLLeB
  fguard_ok herr0M => hccOLeB; fguard_ok herr0M => hccLLeB
  fguard_ok herr0M => hcpL8B; fguard_ok herr0M => hccL8B; fguard_ok herr0M => hcpGe16B
  rcases crp_step_arg_bounds (certPtr := certPtr) (auxOff := auxOff)
    hcpOLeB hcpLLeB hccOLeB hccLLeB hcpL8B hccL8B hcpGe16B with
    ⟨hcpOLe, hcpLLe, hccOLe, hccLLe, hcpL8, _, hcpGe16, hcpPtrEq, hccPtrEq⟩
  rw [hauxEq] at hcpOLe hcpLLe hccOLe hccLLe
  have hcpEnd : auxOff + cpOffBv.toNat + cpLenBv.toNat ≤ cert.length :=
    aux_span_end_cert hcpOLe hcpLLe hauxFit
  have hccEnd : auxOff + ccOffBv.toNat + ccLenBv.toNat ≤ cert.length :=
    aux_span_end_cert hccOLe hccLLe hauxFit
  have hcpAddN : (cpOffBv + cpLenBv).toNat = cpOffBv.toNat + cpLenBv.toNat :=
    bv64_add_of_le (A := 2 ^ 32) (B := 2 ^ 32) (Nat.le_of_lt (Nat.lt_of_le_of_lt hcpOLe haux32))
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hcpLLe (Nat.sub_le _ _)) haux32))
      (d_true rfl)
  have hccAddN : (ccOffBv + ccLenBv).toNat = ccOffBv.toNat + ccLenBv.toNat :=
    bv64_add_of_le (A := 2 ^ 32) (B := 2 ^ 32) (Nat.le_of_lt (Nat.lt_of_le_of_lt hccOLe haux32))
      (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hccLLe (Nat.sub_le _ _)) haux32))
      (d_true rfl)
  refine wp_join_same (ts := [])
    (fun _ => ccLenBv.toNat = 0 ∨ cpOffBv.toNat + cpLenBv.toNat ≤ ccOffBv.toNat ∨
      ccOffBv.toNat + ccLenBv.toNat ≤ cpOffBv.toNat)
    (fun _ _ hdisj => ?_)
    (fun _ hJdisj => by
      fguard_split _ hcc0B
      · fguard_split h1 => exact hJdisj () (Or.inr (Or.inl (by rwa [hcpAddN] at h1)))
        fguard_split h2 => exact hJdisj () (Or.inr (Or.inr (by rwa [hccAddN] at h2)))
        fsteps_straight; exact herr0M
      · fsteps_straight; exact hJdisj () (Or.inl (Nat.eq_zero_of_le_zero hcc0B)))
  (try dsimp only [Blocks.get_here])
  let cpBytes := (cert.drop (auxOff + cpOffBv.toNat)).take cpLenBv.toNat
  have h8div : 8 * (cpLenBv.toNat / 8) = cpLenBv.toNat :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcpL8)
  have hcpBytesLen : cpBytes.length = 8 * (cpLenBv.toNat / 8) := by
    dsimp only [cpBytes]
    rw [List.length_take_of_le (by
      rw [List.length_drop]; exact Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hcpEnd)), h8div]
  obtain ⟨pwords, hpwordsLen, hpwordsBo⟩ := Common.exists_words (cpLenBv.toNat / 8) cpBytes
    hcpBytesLen
  have hpwords8 : 8 * pwords.length = cpLenBv.toNat := hpwordsLen ▸ h8div
  have hpwords2 : 2 ≤ pwords.length :=
    Nat.le_of_mul_le_mul_left (show 8 * 2 ≤ 8 * pwords.length from hpwords8.symm ▸ hcpGe16)
      (d_true rfl)
  have hpwords30 : pwords.length < 2 ^ 30 :=
    hpwordsLen.symm ▸ Nat.div_lt_of_lt_mul
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans hcpLLe (Nat.sub_le _ _)) haux32) (d_true rfl))
  have hpwordsBo' : bytesOf (t := i64) pwords =
      (cert.drop (auxOff + cpOffBv.toNat)).take (8 * pwords.length) := by
    rw [bytesOf_i64_eq_bytes64, hpwords8]; exact hpwordsBo
  have hpwordsBnd : auxOff + cpOffBv.toNat + 8 * pwords.length ≤ cert.length :=
    hpwords8.symm ▸ hcpEnd
  have h0pw : 0 < pwords.length := Nat.lt_of_lt_of_le (d_true rfl) hpwords2
  have h1pw : 1 < pwords.length := Nat.lt_of_lt_of_le (d_true rfl) hpwords2
  fsteps_straight
  refine wp_call_aux_rd64_off hAux64 hcpPtrEq (offN := 0) rfl hcertFit
    (Nat.mul_zero 8 ▸ off_mul8_add8_le hpwordsBnd h0pw) hmCert0 ?_
  rw [show auxOff + cpOffBv.toNat + 0 = auxOff + cpOffBv.toNat + 8 * 0 from rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' h0pw]
  refine wp_call_aux_rd64_off hAux64 hcpPtrEq (offN := 8) rfl hcertFit
    (off_mul8_add8_le hpwordsBnd h1pw) hmCert0 ?_
  rw [show auxOff + cpOffBv.toNat + 8 = auxOff + cpOffBv.toNat + 8 * 1 from rfl,
    auxRd64_slice_i64_crp hpwordsBnd hpwordsBo' h1pw]
  fguard_ok herr0M; fguard_ok herr0M; fsteps_straight
  generalize hw0m : (pwords[0]'h0pw >>> (OfNat.ofNat 32 : Nat)) = crpModeBv
  generalize hw1e : (pwords[1]'h1pw &&& (4294967295 : Val i64)) = nExprsBv
  fguard_ok herr0M => hmodeLe2; fguard_ok herr0M => hnExprsNzB
  have hgd0 : (pwords.getD 0 0#64 >>> 32).toNat = crpModeBv.toNat := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0pw, Option.getD_some, ← hw0m]
  have hgd1 : (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64) = nExprsBv := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1pw, Option.getD_some, ← hw1e]; rfl
  have hnExprsPos : 0 < nExprsBv.toNat := nat_pos_of_bv64_ne0 hnExprsNzB
  refine wp_join_same (ts := []) (fun _ => crpModeBv.toNat = 0 → nExprsBv.toNat = 2)
    (fun _ _ hm0Ne2 => ?_)
    (fun _ hJm0 => by
      fguard_split _, hmNe0 =>
        fguard_ok herr0M => hne2; fguard_ok herr0M; fsteps_straight
        exact hJm0 () fun _ => by rw [hne2]; rfl
      fsteps_straight; exact hJm0 () fun h0 => absurd (BitVec.eq_of_toNat_eq h0) hmNe0)
  (try dsimp only [Blocks.get_here])
  refine wp_join_same (ts := []) (fun _ => crpModeBv.toNat = 1 → 2 ≤ nExprsBv.toNat)
    (fun _ _ hm1Ge2 => ?_)
    (fun _ hJm1 => by
      fguard_split _, hmNe1 =>
        fguard_ok herr0M => hge2; fsteps_straight; exact hJm1 () fun _ => hge2
      fsteps_straight; exact hJm1 () fun h1 => absurd (BitVec.eq_of_toNat_eq h1) hmNe1)
  (try dsimp only [Blocks.get_here])
  refine wp_ternary3_u64_crp 0 1 0#64 (nExprsBv - 2#64) nExprsBv fun _ nHypsBv hnHypsDef => ?_
  (try dsimp only [Blocks.get_here]); fguard_ok herr0M => hnHypsMax
  have hnHypsEq : nHypsBv.toNat =
      if crpModeBv.toNat = 0 then 0
      else if crpModeBv.toNat = 1 then nExprsBv.toNat - 2 else nExprsBv.toNat := by
    by_cases h0 : crpModeBv.toNat = 0
    · simp [hnHypsDef, h0]
    · by_cases h1 : crpModeBv.toNat = 1
      · simp only [hnHypsDef, h1, ↓reduceIte]
        exact BitVec.toNat_sub_of_le
          (BitVec.le_def.mpr (show (2#64).toNat ≤ nExprsBv.toNat from hm1Ge2 h1))
      · simp [hnHypsDef, h0, h1]
  have hnExprsMode : crpModeBv.toNat ≠ 2 → nExprsBv.toNat = nHypsBv.toNat + 2 := by
    intro hne2; rw [hnHypsEq]
    by_cases h0 : crpModeBv.toNat = 0
    · simp [h0, hm0Ne2 h0]
    · have h1 : crpModeBv.toNat = 1 :=
        nat_eq_one_of_le1_ne0 (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hmodeLe2 hne2)) h0
      simp only [h1, ↓reduceIte]; exact (Nat.sub_add_cancel (hm1Ge2 h1)).symm
  refine wp_join_same (ts := [i64]) (fun q => q.1.toNat ≤ auxBytes)
    (fun _ q _ => ?_)
    (fun _ hJend => by
      fguard_split _ =>
        exact hJend (cpOffBv + cpLenBv, ()) (by
          dsimp only; rw [hcpAddN]
          exact Nat.le_trans (Nat.add_le_add_left hcpLLe _)
            (Nat.le_of_eq (Nat.add_sub_of_le hcpOLe)))
      fsteps_straight
      exact hJend (ccOffBv + ccLenBv, ()) (by
        dsimp only; rw [hccAddN]
        exact Nat.le_trans (Nat.add_le_add_left hccLLe _)
          (Nat.le_of_eq (Nat.add_sub_of_le hccOLe))))
  let endAb := q.1; (try dsimp only [Blocks.get_here]); fsteps_straight
  generalize ((endAb + (7 : Val i64)) &&& ~~~(7 : Val i64)) = vmapOffBv
  fguard_ok herr0M => hvmapOLeB; fguard_ok herr0M => hvmap4LeB
  have hvmapOLe : vmapOffBv.toNat ≤ auxBytes := by rwa [bv32_setWidth64_toNat, hauxEq] at hvmapOLeB
  have hvmap4Le : 4 ≤ auxBytes - vmapOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hvmapOLeB), bv32_setWidth64_toNat, hauxEq]
      at hvmap4LeB
  have hvmapPtrEq : certPtr + BitVec.ofNat 64 auxOff + vmapOffBv =
      certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat) := by
    rw [← ptr_add_ofNat_assoc, Common.bv64_ofNat_toNat]
  fsteps_straight
  refine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 0) rfl hcertFit
    (Nat.add_zero _ ▸ aux_span_end_cert hvmapOLe hvmap4Le hauxFit) hmCert0 ?_
  let vmapPtr : Val i64 := certPtr + BitVec.ofNat 64 auxOff + vmapOffBv
  refine wp_join_same (ts := [i64, i64, i64])
    (fun q => ∃ hdrWords : Nat, (hdrWords = 1 ∨ hdrWords = 2) ∧
      q.2.2.1 = certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)) ∧
      (if q.2.2.1 == vmapPtr then 1 else 2) = hdrWords)
    (fun _ q ⟨hdrWords, hhdr12, hvbPtr, hvbTag⟩ => ?_)
    (fun _ hJvb => by
      fguard_split _ _
      · refine wp_join_same (ts := [i64, i64, i64])
          (fun q => ∃ hdrWords : Nat, (hdrWords = 1 ∨ hdrWords = 2) ∧
            q.2.2.1 = certPtr + BitVec.ofNat 64 (auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)) ∧
            (if q.2.2.1 == vmapPtr then 1 else 2) = hdrWords)
          (fun _ q hP => by
            dsimp only [Blocks.get_here]; fsteps_straight; exact hJvb q hP)
          (fun _ hJvb1 => ?_)
        fguard_split _ =>
          exact hJvb1 _ ⟨1, Or.inl rfl, by simpa [auxOff] using hvmapPtrEq,
            by simp [vmapPtr, auxOff]⟩
        fguard_ok herr0M => hvmap8LeB
        have hvmap8Le : 8 ≤ auxBytes - vmapOffBv.toNat := by
          rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hvmapOLeB), bv32_setWidth64_toNat, hauxEq]
            at hvmap8LeB
        refine wp_call_aux_rd32_off hAux32 hvmapPtrEq (offN := 4) rfl hcertFit
          (by rw [Nat.add_assoc (auxOff + vmapOffBv.toNat)]
              exact aux_span_end_cert hvmapOLe hvmap8Le hauxFit) hmCert0 ?_
        fsteps_straight
        refine hJvb1 _ ⟨2, Or.inr rfl, ?_, ?_⟩
        · change vmapPtr + BitVec.ofNat 64 4 = _
          dsimp only [vmapPtr]; rw [hvmapPtrEq, ptr_add_ofNat_assoc]
        · change (if (vmapPtr + 4#64) == vmapPtr then 1 else 2) = 2
          rw [beq_eq_false_iff_ne.mpr (bv64_add4_ne_self vmapPtr)]; rfl
      · fsteps_straight
        exact hJvb _ ⟨1, Or.inl rfl, by simpa [auxOff] using hvmapPtrEq,
          by simp [vmapPtr, auxOff]⟩)
  let nVarsBv := q.1; let arithKindBv := q.2.1; let vmapBasePtr := q.2.2.1
  (try dsimp only [Blocks.get_here]); fguard_ok herr0M => hnVarsMax
  refine wp_join_same (ts := [i64]) (fun q => q.1.toNat = hdrWords)
    (fun _ q hhwEq => ?_)
    (fun _ hJhw => by
      fguard_split hEq, hNe => apply hJhw; rw [← hvbTag, beq_iff_eq.mpr hEq]; rfl
      fsteps_straight; apply hJhw; rw [← hvbTag, beq_eq_false_iff_ne.mpr hNe]; rfl)
  (try dsimp only [Blocks.get_here]); fguard_ok herr0M => hvmapBndB
  have hvmapBndB' : ((q.1 + nVarsBv) <<< (2 : Nat)).toNat ≤ auxBytes - vmapOffBv.toNat := by
    rwa [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hvmapOLeB), bv32_setWidth64_toNat, hauxEq]
      at hvmapBndB
  have hvmapBaseBnd := crp_vmap_base_bnd hhdr12 hhwEq hnVarsMax hvmapOLe hauxFit hvmapBndB'
  fsteps_straight
  refine wp_join_same (ts := [i64, i64])
    (fun q => q.2.1 = crpWantSpack q.1.toNat ∧
      (((sh.opc_flags >>> 16) = 0#32 ∧ q.1.toNat = 0) ∨
       ((sh.opc_flags >>> 16) = 1#32 ∧
         (q.1.toNat = 1 ∨ (q.1.toNat = 2 ∧ modeAllowReal modeFlags = true)))))
    (fun _ q ⟨hwantSpEq, hprofFlags⟩ => ?_)
    (fun _ hJprof => by
      fguard_split hfl1 hflNe1
      · fguard_ok herr0M => hakLe1
        refine wp_join_same (ts := [])
          (fun _ => arithKindBv.toNat = 1 → modeAllowReal modeFlags = true)
          (fun _ _ hrealOk => ?_)
          (fun _ hJreal => by
            fguard_split _, hakNe1 =>
              fguard_ok herr0M => hmReal; fsteps_straight
              exact hJreal () fun _ => bne_iff_ne.mpr hmReal
            fsteps_straight; exact hJreal () fun h1 => absurd (BitVec.eq_of_toNat_eq h1) hakNe1)
        (try dsimp only [Blocks.get_here])
        refine wp_join_same (ts := [i64])
          (fun q => q.1.toNat = if arithKindBv.toNat = 0 then 1 else 2)
          (fun _ q hpDef => ?_)
          (fun _ hJp => by
            fguard_split h0, hn0B => apply hJp; dsimp only [arithKindBv]; simp [h0]
            fsteps_straight; apply hJp
            have hn0 : arithKindBv.toNat ≠ 0 := fun h => hn0B (BitVec.eq_of_toNat_eq h)
            simp [hn0])
        (try dsimp only [Blocks.get_here])
        refine wp_join_same (ts := [i64])
          (fun qW => qW.1 = crpWantSpack q.1.toNat)
          (fun _ qW hwsDef => by
            dsimp only [Blocks.get_here]; fsteps_straight
            refine hJprof (q.1, qW.1, ()) ⟨hwsDef, Or.inr ⟨hfl1, ?_⟩⟩
            by_cases h0 : arithKindBv.toNat = 0
            · exact Or.inl (by simp [hpDef, h0])
            · exact Or.inr ⟨by simp [hpDef, h0], hrealOk (nat_eq_one_of_le1_ne0 hakLe1 h0)⟩)
          (fun _ hJws => by
            fguard_split h0, hn0B =>
              apply hJws; rw [hpDef]; dsimp only [arithKindBv]; simp [h0, crpWantSpack]
            fsteps_straight; apply hJws
            have hn0 : arithKindBv.toNat ≠ 0 := fun h => hn0B (BitVec.eq_of_toNat_eq h)
            have hp2 : q.1.toNat = 2 := by simp [hpDef, hn0]
            rw [hp2]; rfl)
      · fsteps_straight
        have hfl0 : (sh.opc_flags >>> 16) = 0#32 := BitVec.eq_of_toNat_eq
          (nat_eq_zero_of_le1_ne1 hflLe1 fun h => hflNe1 (BitVec.eq_of_toNat_eq h))
        exact hJprof _ ⟨rfl, Or.inl ⟨hfl0, rfl⟩⟩)
  let profBv := q.1; (try dsimp only [Blocks.get_here])
  have hprofLe2 : profBv.toNat ≤ 2 := by
    dsimp only [profBv]
    rcases hprofFlags with ⟨_, h0⟩ | ⟨_, h1 | ⟨h2, _⟩⟩
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h2]; decide
  let vmapBaseOff := auxOff + vmapOffBv.toNat + 4 * (hdrWords - 1)
  refine cpc_validate_vmap_spack_zero
    (SortPred := fun σ => σ = if profBv.toNat = 0 then .bv 64 else if profBv.toNat = 1 then .int
      else .real)
    hSpack hAux32 hctx hstTotN rfl hvbPtr rfl rfl rfl rfl
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hnVarsMax 1)) (d_true rfl))
    hvmapBaseBnd (fun _ _ hvtM => crp_sort_of_wantSpack hprofLe2 (hwantSpEq ▸ hvtM))
    hmDag0 hmSt0 herr0M fun _ hvmapOk => ?_
  rw [← hkHypLoop]; (try dsimp only)
  change wp Γ Q X (crpHypRaw workPtr stepPtr (sh.opc_flags >>> (OfNat.ofNat 16 : Nat))
    cpLenBv ccLenBv (certPtr + BitVec.ofNat 64 auxOff + cpOffBv)
    (certPtr + BitVec.ofNat 64 auxOff + ccOffBv) crpModeBv nHypsBv nVarsBv vmapBasePtr profBv) m
  exact wp_crp_tail hAgree hAux64 hJust hstepPtr hact hcertFit hscrOffLe hstWLen hstScr
    hopcCrp hflagsNat hflLe1 hSubExtOk hprofFlags hprofLe2 hcpLLe hccLLe hcpPtrEq hccPtrEq
    hcpEnd hccEnd hdisj hpwordsLen hpwords2 hpwords30 hpwordsBo hpwordsBo' hpwordsBnd
    hgd0 hmodeLe2 (by rw [hgd1]; exact hnExprsPos) (by rw [hgd1]; exact hnHypsEq)
    (by rw [hgd1]; exact hnExprsMode) hnHypsMax hnVarsMax hvbPtr hvmapBaseBnd hvmapOk hm hQ

#assert_std3 cpc_check_sub_crp_wp

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
