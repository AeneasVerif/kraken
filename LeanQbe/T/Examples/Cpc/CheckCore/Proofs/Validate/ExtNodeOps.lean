/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeOpsCoreInt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.TypingTables
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Extended Node Helper WP Proofs (`Validate.ExtNodeOps`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for:
- `cpc_check_real_lit` (+ pure bridge `limbsToRat?_isSome_of_rawRealLitOk`)
- `cpc_check_op_real`
- `cpc_is_var_sym_node`
- `cpc_check_node_dt_quant` (`S4-09` `.inline2` `dtTester`, `dtUpdater`, `FORALL`/`EXISTS`)
- `cpc_check_node_sym_mode` (`S4-20` `yr.ret_sort = nr.sort_id` on `.varSym`, `.ctorSym`/`.selSym`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Pure `limbsToRat?` Bridge & Mode Symbol Focus Helpers -/

private theorem len_le_u64_of_fit {ptr : BitVec 64} {n : Nat} (h : ptr.toNat + n < 2 ^ 64) :
    n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n ptr.toNat) h)

private theorem drop64_len_le_u64 {ptr : BitVec 64} {bs : List UInt8}
    (h : ptr.toNat + bs.length < 2 ^ 64) : (bs.drop 64).length ≤ 2 ^ 64 :=
  Nat.le_trans (List.length_drop ▸ Nat.sub_le _ _) (len_le_u64_of_fit h)

private theorem mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n := by
  have hd := Nat.div_add_mod n 4; rw [h, Nat.add_zero] at hd; exact hd

private theorem rec16_off_le {off n len i : Nat} (h : off + 16 * n ≤ len) (hi : i < n) :
    off + 16 * i + 16 ≤ len :=
  Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 hi) off) h

private theorem rec16_drop64_le {base n len i : Nat}
    (h : 64 + 16 * (base + n) ≤ len) (hi : i < n) :
    16 * (base + i) + 16 ≤ len - 64 := by
  have h1 : 64 + (16 * (base + i) + 16) ≤ len := by
    rw [← Nat.add_assoc]
    exact Nat.le_trans (by
      rw [Nat.add_assoc]; exact Nat.add_le_add_left
        (Nat.mul_le_mul_left 16 (Nat.add_le_add_left hi base)) 64) h
  exact Nat.le_sub_of_add_le' h1

private theorem prob_table_bounds {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := (probHdrAt in0).toWire
    64 + 16 * ph.nSorts.toNat ≤ in0.length ∧
    64 + 16 * (ph.nSorts.toNat + ph.nSyms.toNat) ≤ in0.length ∧
    ph.layout.poolOff + 4 * ph.nPool.toNat ≤ in0.length := by
  dsimp only; have hpb := probLayout_bounds hpf; dsimp only at hpb
  generalize (probHdrAt in0).toWire.layout = lay at hpb ⊢
  generalize (probHdrAt in0).toWire.nSorts.toNat = nS at hpb ⊢
  generalize (probHdrAt in0).toWire.nSyms.toNat = nY at hpb ⊢
  generalize (probHdrAt in0).toWire.nPool.toNat = nP at hpb ⊢
  have hpool : lay.poolOff + 4 * nP ≤ in0.length :=
    Nat.le_trans hpb.2.2.2.2.2.1 (Nat.le_trans (hpb.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.1)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.2.2.2.1)
          hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))
  have hsym : 64 + 16 * (nS + nY) ≤ in0.length :=
    Nat.le_trans (hpb.2.2.2.1 ▸ Nat.add_le_add_left
      (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64)
      (Nat.le_trans (Nat.le_add_right _ _) hpool)
  exact ⟨Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64) hsym,
    hsym, hpool⟩

private theorem cert_table_bounds {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := (certHdrAt cert).toWire
    64 + 16 * ch.nSortsX.toNat ≤ cert.length ∧
    64 + 16 * (ch.nSortsX.toNat + ch.nSymsX.toNat) ≤ cert.length ∧
    ch.layout.poolXOff + 4 * ch.nPoolX.toNat ≤ cert.length := by
  dsimp only; have hcb := certLayout_bounds hcf; dsimp only at hcb
  generalize (certHdrAt cert).toWire.layout = lay at hcb ⊢
  generalize (certHdrAt cert).toWire.nSortsX.toNat = nS at hcb ⊢
  generalize (certHdrAt cert).toWire.nSymsX.toNat = nY at hcb ⊢
  generalize (certHdrAt cert).toWire.nPoolX.toNat = nP at hcb ⊢
  have hpool : lay.poolXOff + 4 * nP ≤ cert.length :=
    hcb.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ Nat.le_trans hcb.2.2.2.2.2.1
      (Nat.le_trans (hcb.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hcb.2.2.2.2.2.2.2.2.2.1)
          (Nat.le_trans (Nat.le_add_right _ _) hcb.2.2.2.2.2.2.2.2.2.2.2.1)))
  have hsym : 64 + 16 * (nS + nY) ≤ cert.length :=
    Nat.le_trans (hcb.2.2.2.1 ▸ Nat.add_le_add_left
      (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64)
      (Nat.le_trans (Nat.le_add_right _ _) hpool)
  exact ⟨Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64) hsym,
    hsym, hpool⟩

private theorem bv32_add_sw64_shl4 (a b : BitVec 32) :
    ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Val i64)) =
      BitVec.ofNat 64 (16 * (a.toNat + b.toNat)) := by
  have hab : a.toNat + b.toNat < 2 ^ 32 + 2 ^ 32 := Nat.add_lt_add a.isLt b.isLt
  have hsum : (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
    rw [bv64_add_toNat (by
      rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; exact Nat.lt_trans hab (by decide)),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  have h16 : 16 * (a.toNat + b.toNat) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hab (by decide)) (by decide)
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.setWidth 64 a + BitVec.setWidth 64 b) <<< (4 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, hsum, Nat.shiftLeft_eq, bv64_ofNat_toNat_of_lt h16,
    Nat.mul_comm _ (2 ^ 4), Nat.mod_eq_of_lt h16]

private theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - (1 : Val i64)).toNat = x.toNat - 1 := by
  change (x - 1#64).toNat = _
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#64 : BitVec 64).toNat ≤ x.toNat from h))]
  rfl

private theorem wp_ret_join {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hentry : ∀ (J : Cont [i64]), (∀ r, Q (r, ()) m → J (r, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun st => .ret (.var st.1, ())) .nil) entry) m :=
  wp_join_state (fun r : BitVec 64 => (r, ())) (fun r m' => m' = m ∧ Q (r, ()) m)
    (fun _ r _ ⟨hm, hq⟩ => by subst hm; fsteps_straight; exact hq)
    (fun J hJ => hentry J fun r hq => hJ r m ⟨rfl, hq⟩)

private theorem range_map_split {α : Type} (f : Nat → α) (m n : Nat) :
    (List.range (m + n)).map f =
      (List.range m).map f ++ (List.range n).map (fun k => f (m + k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, ih, List.range_succ, List.map_append,
      List.append_assoc]
    rfl

private theorem nonZeroTopLimbB_append_singleton (xs : List UInt64) (x : UInt64) :
    nonZeroTopLimbB (xs ++ [x]) = (x != 0) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs => simpa [nonZeroTopLimbB] using ih

private theorem nonZeroTopLimbB_of_range_map (f : Nat → UInt64) {n : Nat}
    (hn : 0 < n) (htop : f (n - 1) ≠ 0) :
    nonZeroTopLimbB ((List.range n).map f) = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [List.range_succ, List.map_append, List.map_singleton, nonZeroTopLimbB_append_singleton]
  exact bne_iff_ne.mpr (by simpa using htop)

private theorem limbsToNat_pos_of_nonZeroTopLimbB :
    ∀ {ls : List UInt64}, ls ≠ [] → nonZeroTopLimbB ls = true → 0 < limbsToNat ls
  | [], hne, _ => absurd rfl hne
  | [x], _, htop => by
    have hx : x ≠ 0 := bne_iff_ne.mp (by simpa [nonZeroTopLimbB] using htop)
    have hxn : x.toNat ≠ 0 := fun hz => hx (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    dsimp only [limbsToNat]; rw [Nat.zero_mul, Nat.add_zero]; exact Nat.pos_of_ne_zero hxn
  | _ :: y :: ys, _, htop => by
    have hpos := limbsToNat_pos_of_nonZeroTopLimbB (ls := y :: ys) (List.cons_ne_nil _ _) htop
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hpos (by decide)) (Nat.le_add_left _ _)

/-- Pure soundness bridge: `RawRealLitOk` guarantees `Wire.limbsToRat?` succeeds on the
corresponding `LIT` slice. -/
public theorem limbsToRat?_isSome_of_rawRealLitOk {litBs : List UInt8} {litOff nLit : Nat}
    {a0 a1 : BitVec 32} (h : RawRealLitOk litBs litOff nLit a0 a1) :
    let limbs := (List.range a1.toNat).map fun k =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + k))
    (limbsToRat? limbs).isSome = true := by
  dsimp only
  rcases h with ⟨_, ha0 | ⟨ha3, hnp1, hnpLt, hpTop, hqTop, hgcd⟩⟩
  · rw [ha0]; rfl
  · let f : Nat → UInt64 := fun k =>
      UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + k))
    let hdrW := u64AtByteOff litBs litOff a0.toNat
    let np := (hdrW >>> 1).toNat
    let nq := a1.toNat - 1 - np
    have hnp1' : 1 ≤ np := hnp1
    have hnpLt' : np < a1.toNat - 1 := hnpLt
    have ha1Ge1 : 1 ≤ a1.toNat := Nat.le_trans (by decide) ha3
    have hnq1 : 1 ≤ nq := Nat.sub_pos_of_lt hnpLt'
    have hnpnq : np + nq = a1.toNat - 1 := Nat.add_sub_of_le (Nat.le_of_lt hnpLt')
    have ha1Split : a1.toNat = 1 + (np + nq) := by rw [hnpnq, Nat.add_sub_of_le ha1Ge1]
    have hlimEq : (List.range a1.toNat).map f =
        UInt64.ofBitVec hdrW ::
          (((List.range np).map fun k => f (1 + k)) ++
           ((List.range nq).map fun k => f (1 + np + k))) := by
      conv => lhs; rw [ha1Split, range_map_split, range_map_split]
      simp only [List.range_one, List.map_cons, List.map_nil, List.singleton_append,
        f, hdrW, Nat.add_zero, Nat.add_assoc]
    change (limbsToRat? ((List.range a1.toNat).map f)).isSome = true
    rw [hlimEq]
    let pLimbs := (List.range np).map fun k => f (1 + k)
    let qLimbs := (List.range nq).map fun k => f (1 + np + k)
    have hpLimbsEq : pLimbs = (List.range np).map fun k =>
        UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + 1 + k)) := by
      simp only [pLimbs, f, Nat.add_assoc]
    have hqLimbsEq : qLimbs = (List.range nq).map fun k =>
        UInt64.ofBitVec (u64AtByteOff litBs litOff (a0.toNat + 1 + np + k)) := by
      simp only [qLimbs, f, Nat.add_assoc]
    have hpLenEq : ((UInt64.ofBitVec hdrW) >>> 1).toNat = np := rfl
    have hnpLt62 : np < 1 <<< 62 :=
      Nat.lt_trans (Nat.lt_of_lt_of_le hnpLt' (Nat.sub_le _ _)) (Nat.lt_trans a1.isLt (by decide))
    have hhdrRec : (((UInt64.ofBitVec hdrW) &&& (1 : UInt64)) ||| (UInt64.ofNat np <<< 1)) =
        UInt64.ofBitVec hdrW := by
      apply UInt64.eq_of_toBitVec_eq
      change (hdrW &&& 1#64) ||| (BitVec.ofNat 64 np <<< 1#64) = hdrW
      have hofnp : BitVec.ofNat 64 np = hdrW >>> 1#64 := BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnpLt62 (by decide))]; rfl)
      rw [hofnp]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft,
        BitVec.getElem_ushiftRight, show (1#64 : BitVec 64).toNat = 1 from rfl]
      cases i with
      | zero => simp
      | succ j =>
        have h1 : (1#64 : BitVec 64)[j + 1] = false := by
          rw [BitVec.getElem_eq_testBit_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.testBit_succ]; simp
        simp [h1, Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le j)), Nat.add_comm 1 j,
          BitVec.getLsbD_eq_getElem hi]
    have hhdrCheck : (np == 0 || decide (np ≥ 1 <<< 62) ||
        (((UInt64.ofBitVec hdrW &&& (1 : UInt64)) ||| (UInt64.ofNat np <<< 1)) !=
          UInt64.ofBitVec hdrW)) = false := by
      rw [hhdrRec]
      simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hnp1')]; exact hnpLt62
    have hsp : splitAtExact np (pLimbs ++ qLimbs) = some (pLimbs, qLimbs) :=
      splitAtExact_append (by simp [pLimbs])
    have hqNonEmpty : qLimbs.isEmpty = false := by
      cases hq : qLimbs with
      | nil => exact absurd (by simpa [qLimbs] using congrArg List.length hq) (Nat.ne_of_gt hnq1)
      | cons _ _ => rfl
    have htopP : nonZeroTopLimbB pLimbs = true := by
      refine nonZeroTopLimbB_of_range_map (fun k => f (1 + k)) hnp1' ?_
      intro hz; apply hpTop
      have h1 : u64AtByteOff litBs litOff (a0.toNat + (1 + (np - 1))) = 0#64 :=
        congrArg UInt64.toBitVec hz
      rwa [Nat.add_sub_of_le hnp1'] at h1
    have htopQ : nonZeroTopLimbB qLimbs = true := by
      refine nonZeroTopLimbB_of_range_map (fun k => f (1 + np + k)) hnq1 ?_
      intro hz; apply hqTop
      have h1 : u64AtByteOff litBs litOff (a0.toNat + (1 + np + (nq - 1))) = 0#64 :=
        congrArg UInt64.toBitVec hz
      have hidx : a0.toNat + (1 + np + (nq - 1)) = a0.toNat + a1.toNat - 1 := by
        rw [Nat.add_comm 1 np, Nat.add_assoc np 1, Nat.add_sub_of_le hnq1, hnpnq,
          Nat.add_sub_assoc ha1Ge1]
      rwa [hidx] at h1
    have hpNeNil : pLimbs ≠ [] := fun hnil =>
      Nat.ne_of_gt hnp1' (by simpa [pLimbs] using congrArg List.length hnil)
    have hqNeNil : qLimbs ≠ [] := fun hnil =>
      Nat.ne_of_gt hnq1 (by simpa [qLimbs] using congrArg List.length hnil)
    have hpPos : 0 < limbsToNat pLimbs := limbsToNat_pos_of_nonZeroTopLimbB hpNeNil htopP
    have hqPos : 0 < limbsToNat qLimbs := limbsToNat_pos_of_nonZeroTopLimbB hqNeNil htopQ
    have hgcd' : Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1 := by
      rw [hpLimbsEq, hqLimbsEq]; exact hgcd
    unfold limbsToRat?; dsimp only
    rw [hpLenEq, hhdrCheck]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsp]; simp only [hqNonEmpty, htopP, htopQ, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hpPos),
      beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hqPos), hgcd', bne_self_eq_false, Option.isSome_some]

public theorem rawDag_focus_sym {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {symId : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hsym : symId < rawSymBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_sym : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
        R_sym) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  by_cases hltP : symId < (probHdrAt in0).toWire.nSyms.toNat
  · let relOff := 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)
    have hrelB : relOff + 16 ≤ (in0.drop 64).length :=
      List.length_drop ▸ rec16_drop64_le (prob_table_bounds hpf).2.1 hltP
    have hm0 := bytes_focus_probHdr hpf.1 (len_le_u64_of_fit hin0Fit) (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm0
    have hm2 := bytes_focus_symRec (off := relOff) hrelB (drop64_len_le_u64 hin0Fit) hm1
    rw [symRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff] at hm2
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) := by unfold rawSymAddr; simp [hltP, relOff]
    have hR : rawSymRec in0 cert symId = symRecAt in0 (64 + relOff) := by
      unfold rawSymRec; simp [hltP, relOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm2
    exact ⟨_, hm3⟩
  · have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hsym; exact absurd hsym hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    simp only [rawSymBound, ↓reduceIte] at hsym
    let kIdx := symId - (probHdrAt in0).toWire.nSyms.toNat
    have hkLt : kIdx < (certHdrAt cert).toWire.nSymsX.toNat :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hltP) hsym
    let cOff := 64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)
    have hoffB : cOff + 16 ≤ cert.length := by
      dsimp only [cOff]
      rw [Nat.mul_add, ← Nat.add_assoc]
      exact rec16_off_le (by
        rw [Nat.add_assoc, ← Nat.mul_add]; exact (cert_table_bounds hcf).2.1) hkLt
    have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := cpcBufs_cert rfl hm
    have hmSym := bytes_focus_symRec (off := cOff) hoffB (len_le_u64_of_fit hcertFit) hmCert
    have hA : rawSymAddr in0Ptr certPtr in0 cert symId =
        certPtr + BitVec.ofNat 64 cOff := by unfold rawSymAddr; simp [hltP, cOff, kIdx]
    have hR : rawSymRec in0 cert symId = symRecAt cert cOff := by
      unfold rawSymRec; simp [hltP, cOff, kIdx]
    rw [← hA, ← hR] at hmSym
    have hmIn0 : (bytes in0Ptr in0 ⋆
        (bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      fperm hmSym
    have hmPh := bytes_focus_probHdr hpf.1 (len_le_u64_of_fit hin0Fit) hmIn0
    have hmFinal : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSymAddr in0Ptr certPtr in0 cert symId) (rawSymRec in0 cert symId).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      fperm hmPh
    exact ⟨_, hmFinal⟩

public theorem rawDagSymMode_props {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {symId : Nat}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hSymsP : RawSymTableOkMode mode in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat)
    (hSymsC : isCert = true →
      let ch := (certHdrAt cert).toWire
      RawSymTableOkMode mode cert ch.layout.symXOff ch.nSymsX.toNat
        (probHdrAt in0).toWire.nSyms.toNat
        ((probHdrAt in0).toWire.nSorts.toNat + ch.nSortsX.toNat)
        (ch.layout.poolXOff / 4) ch.nPoolX.toNat)
    (hsym : symId < rawSymBound isCert in0 cert) :
    let yr := rawSymRec in0 cert symId
    let arity := (yr.kind_arity >>> 8).toNat
    let (sBs, sOff) := rawSymPoolSlice in0 cert symId
    let symIsCert := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    (symIsCert = true → isCert = true) ∧
    sBs = (if symIsCert then cert else in0) ∧
    rawLocalPoolBase symIsCert in0Ptr certPtr in0 cert =
      (if symIsCert then certPtr else in0Ptr) + BitVec.ofNat 64 (4 * (sOff / 4)) ∧
    sOff % 4 = 0 ∧
    yr.ret_sort.toNat < rawSortBound isCert in0 cert ∧
    4 * (sOff / 4 + yr.arg_pool_off.toNat + arity) ≤ sBs.length ∧
    (∀ j < arity, u32AtBytes sBs (sOff / 4 + yr.arg_pool_off.toNat + j) <
      rawSortBound isCert in0 cert) := by
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  by_cases hltP : symId < (probHdrAt in0).toWire.nSyms.toNat
  · have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = false :=
      decide_eq_false (Nat.not_le.mpr hltP)
    have hrow := hSymsP symId hltP
    dsimp only [RawOneSymOkMode] at hrow
    rw [hpb.2.1, Nat.zero_add, Nat.add_assoc, ← Nat.mul_add] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt in0 (64 + 16 * ((probHdrAt in0).toWire.nSorts.toNat + symId)) := by
      unfold rawSymRec; simp [hltP]
    have hps : rawSymPoolSlice in0 cert symId = (in0, (probHdrAt in0).toWire.layout.poolOff) := by
      unfold rawSymPoolSlice; simp [hltP]
    have hsbGe : (probHdrAt in0).toWire.nSorts.toNat ≤ rawSortBound isCert in0 cert := by
      cases isCert <;> simp [rawSortBound]
    dsimp only; rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase]; simp only [Bool.false_eq_true, ite_false]
    have hmod4 := hpb.2.2.2.2.1
    refine ⟨fun h => False.elim h, trivial, by rw [mul4_div4 hmod4], hmod4,
      Nat.lt_of_lt_of_le hrow.2.2.1 hsbGe, by
        rw [Nat.add_assoc, Nat.mul_add, mul4_div4 hmod4]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hrow.2.2.2.1) _)
          (prob_table_bounds hpf).2.2,
      fun j hj => Nat.lt_of_lt_of_le (hrow.2.2.2.2 j hj) hsbGe⟩
  · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ symId := Nat.le_of_not_lt hltP
    have hdec : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = true := decide_eq_true hgeP
    have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at hsym; exact absurd hsym hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    have hcb := certLayout_bounds hcf; dsimp only at hcb
    have hSymsC' := hSymsC rfl; dsimp only at hSymsC'
    simp only [rawSymBound, ↓reduceIte] at hsym
    let kIdx := symId - (probHdrAt in0).toWire.nSyms.toNat
    have hrow := hSymsC' kIdx (Nat.sub_lt_left_of_lt_add hgeP hsym)
    dsimp only [RawOneSymOkMode] at hrow
    rw [hcb.2.1, Nat.add_assoc, ← Nat.mul_add] at hrow
    have hyr : rawSymRec in0 cert symId =
        symRecAt cert (64 + 16 * ((certHdrAt cert).toWire.nSortsX.toNat + kIdx)) := by
      unfold rawSymRec; simp [hltP, kIdx]
    have hps : rawSymPoolSlice in0 cert symId =
        (cert, (certHdrAt cert).toWire.layout.poolXOff) := by
      unfold rawSymPoolSlice; simp [hltP]
    dsimp only; rw [hdec, hyr, hps]
    dsimp only [rawLocalPoolBase, rawSortBound]; simp only [ite_true]
    have hmod4 := hcb.2.2.2.2.1
    refine ⟨fun _ => trivial, trivial, by rw [mul4_div4 hmod4], hmod4, hrow.2.2.1, by
        rw [Nat.add_assoc, Nat.mul_add, mul4_div4 hmod4]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hrow.2.2.2.1) _)
          (cert_table_bounds hcf).2.2,
      fun j hj => hrow.2.2.2.2 j hj⟩

public theorem prob_sym_addr_eq (in0Ptr certPtr : BitVec 64) {in0 cert : List UInt8}
    {sidW : BitVec 32} (hlt : sidW.toNat < (probHdrAt in0).toWire.nSyms.toNat) :
    in0Ptr + (64 : Val i64) +
        ((BitVec.setWidth 64 (probHdrAt in0).n_sorts + BitVec.setWidth 64 sidW) <<< (4 : Val i64)) =
      rawSymAddr in0Ptr certPtr in0 cert sidW.toNat := by
  unfold rawSymAddr; simp only [hlt, ↓reduceIte]
  rw [bv32_add_sw64_shl4]; change in0Ptr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]; rfl

public theorem cert_sym_addr_eq (in0Ptr certPtr : BitVec 64) {in0 cert : List UInt8}
    {sidW : BitVec 32} (hge : (probHdrAt in0).toWire.nSyms.toNat ≤ sidW.toNat) :
    certPtr + (64 : Val i64) +
        ((BitVec.setWidth 64 (certHdrAt cert).n_sorts_x +
          BitVec.setWidth 64 (sidW - (probHdrAt in0).n_syms)) <<< (4 : Val i64)) =
      rawSymAddr in0Ptr certPtr in0 cert sidW.toNat := by
  have hnot : ¬ (sidW.toNat < (probHdrAt in0).toWire.nSyms.toNat) := Nat.not_lt.mpr hge
  have hnyEq : (probHdrAt in0).n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := rfl
  have hsub : (sidW - (probHdrAt in0).n_syms).toNat =
      sidW.toNat - (probHdrAt in0).toWire.nSyms.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hnyEq ▸ hge)), hnyEq]
  unfold rawSymAddr; simp only [hnot, ↓reduceIte]
  rw [bv32_add_sw64_shl4, hsub]; change certPtr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]; rfl

/-! ## 2. `cpc_check_real_lit` & `cpc_check_op_real` WP Proofs -/

private theorem limbsToNat_drop_succ (f : Nat → UInt64) {n idx : Nat} (hidx : idx < n) :
    limbsToNat (((List.range n).map f).drop idx) =
      (f idx).toNat + limbsToNat (((List.range n).map f).drop (idx + 1)) * (2 ^ 64) := by
  have h1 : ((List.range n).map f).drop idx =
      f idx :: ((List.range n).map f).drop (idx + 1) := by
    have hlt : idx < ((List.range n).map f).length := by simp [hidx]
    rw [List.drop_eq_getElem_cons hlt]
    simp [List.getElem_map, List.getElem_range]
  rw [h1]; rfl

private theorem limbsToNat_drop_len (f : Nat → UInt64) (n : Nat) :
    limbsToNat (((List.range n).map f).drop n) = 0 := by
  rw [List.drop_of_length_le (by simp)]; rfl

private theorem lit_idx_le {litOff nLit len idx : Nat}
    (hlen : litOff + 8 * nLit ≤ len) (hi : idx < nLit) :
    litOff + 8 * idx + 8 ≤ len :=
  Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hi) litOff)
    hlen

private theorem real_lit_qtop_idx {a0 a1 np : Nat}
    (ha3 : 3 ≤ a1) (hnp : np < a1 - 1) (hnq : a1 - 1 - np = 1) :
    a0 + 1 + np + 0 = a0 + a1 - 1 := by
  have h1 : np + 1 = a1 - 1 := by
    have h2 := Nat.add_sub_of_le (Nat.le_of_lt hnp); rwa [hnq] at h2
  rw [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1 np, h1,
    Nat.add_sub_assoc (Nat.le_trans (by decide) ha3)]

private theorem nat_ge2_of_ne0_ne1 {n : Nat} (h0 : n ≠ 0) (h1 : n ≠ 1) : 2 ≤ n := by
  cases n with
  | zero => exact absurd rfl h0
  | succ k =>
    cases k with
    | zero => exact absurd rfl h1
    | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))

private theorem limbs_mod_bit_step {m rem w bitI : Nat}
    (hm : 2 ≤ m) (hrem : rem < m) (hbit : bitI < 64)
    {rem0 : Nat} (hinv : rem = (rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) % m) :
    let r1 := if rem ≥ m - rem then rem - (m - rem) else rem + rem
    let b := (w / 2 ^ bitI) % 2
    let r2 := if b ≠ 0 then (if r1 = m - 1 then 0 else r1 + 1) else r1
    r2 < m ∧ r2 = (rem0 * 2 ^ (64 - bitI) + w / 2 ^ bitI) % m := by
  dsimp only
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
  have hr1Lt : (if rem ≥ m - rem then rem - (m - rem) else rem + rem) < m := by
    by_cases hge : rem ≥ m - rem
    · simp only [hge, ↓reduceIte]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem
    · simp only [hge, ↓reduceIte]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_not_ge hge) rem)
        (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_lt hrem)))
  have hr1Mod : (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = (2 * rem) % m := by
    by_cases hge : rem ≥ m - rem
    · simp only [hge, ↓reduceIte]
      have h1 : 2 * rem = (rem - (m - rem)) + 1 * m := by
        calc 2 * rem = rem + rem := Nat.two_mul rem
          _ = (rem - (m - rem) + (m - rem)) + rem := by rw [Nat.sub_add_cancel hge]
          _ = (rem - (m - rem)) + ((m - rem) + rem) := Nat.add_assoc _ _ _
          _ = (rem - (m - rem)) + 1 * m := by
            rw [Nat.sub_add_cancel (Nat.le_of_lt hrem), Nat.one_mul]
      rw [h1, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrem)]
    · simp only [hge, ↓reduceIte] at hr1Lt ⊢
      rw [Nat.two_mul, Nat.mod_eq_of_lt hr1Lt]
  have hr2Lt : (if (w / 2 ^ bitI) % 2 ≠ 0 then
      (if (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = m - 1 then 0
       else (if rem ≥ m - rem then rem - (m - rem) else rem + rem) + 1)
      else (if rem ≥ m - rem then rem - (m - rem) else rem + rem)) < m := by
    have h1 := hr1Lt
    generalize (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = r1 at h1 ⊢
    by_cases hb : (w / 2 ^ bitI) % 2 ≠ 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      by_cases heq : r1 = m - 1
      · simp only [heq, ↓reduceIte]; exact hmPos
      · simp only [heq, ↓reduceIte]
        exact Nat.lt_of_le_of_ne h1 (fun h => heq (Nat.eq_sub_of_add_eq h))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]; exact h1
  refine ⟨hr2Lt, ?_⟩
  have hpow : 2 ^ (64 - bitI) = 2 * 2 ^ (64 - (bitI + 1)) := by
    have hsub : 64 - bitI = (64 - (bitI + 1)) + 1 := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hbit)]
    rw [hsub, Nat.pow_succ, Nat.mul_comm]
  have hwDiv : w / 2 ^ bitI = 2 * (w / 2 ^ (bitI + 1)) + (w / 2 ^ bitI) % 2 := by
    have h1 := (Nat.div_add_mod (w / 2 ^ bitI) 2).symm
    rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h1
  have hmodEq : (2 * rem + (w / 2 ^ bitI) % 2) % m =
      (rem0 * 2 ^ (64 - bitI) + w / 2 ^ bitI) % m := by
    rw [hinv, hpow]
    calc (2 * ((rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) % m) +
            (w / 2 ^ bitI) % 2) % m
        = ((2 * ((rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) % m)) % m +
            (w / 2 ^ bitI) % 2 % m) % m := by rw [Nat.add_mod]
      _ = ((2 * (rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1))) % m +
            (w / 2 ^ bitI) % 2 % m) % m := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (2 * (rem0 * 2 ^ (64 - (bitI + 1)) + w / 2 ^ (bitI + 1)) +
            (w / 2 ^ bitI) % 2) % m := by rw [← Nat.add_mod]
      _ = (rem0 * (2 * 2 ^ (64 - (bitI + 1))) +
            (2 * (w / 2 ^ (bitI + 1)) + (w / 2 ^ bitI) % 2)) % m := by
          congr 1; rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]
      _ = (rem0 * (2 * 2 ^ (64 - (bitI + 1))) + w / 2 ^ bitI) % m := by rw [← hwDiv]
  rw [← hmodEq]
  have hstep : ((2 * rem) % m + (w / 2 ^ bitI) % 2) % m = (2 * rem + (w / 2 ^ bitI) % 2) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [← hstep, ← hr1Mod]
  generalize hgr : (if rem ≥ m - rem then rem - (m - rem) else rem + rem) = r1 at hr1Lt ⊢
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ bitI) with hb0 | hb1
  · simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hr1Lt).symm
  · simp only [hb1, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
    by_cases heq : r1 = m - 1
    · simp only [heq, ↓reduceIte]
      rw [Nat.sub_add_cancel hmPos, Nat.mod_self]
    · simp only [heq, ↓reduceIte]
      exact (Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_ne hr1Lt (fun h => heq (Nat.eq_sub_of_add_eq h)))).symm

private theorem gcd_mod_eq_gcd (a b : Nat) : Nat.gcd (a % b) b = Nat.gcd a b :=
  (Nat.gcd_rec b a).symm.trans (Nat.gcd_comm b a)

public theorem cpc_check_real_lit_wp (Γ : Env)
    (hRd64 : Γ.Has "cpc_rd_u64" cpcRdU64Spec)
    (hGcd64 : Γ.Has "cpc_gcd64" cpcGcd64Spec) :
    ∀ xs m Q X, cpcCheckRealLitSpec xs m Q X →
      Func.wp Γ cpc_check_real_lit_body xs m Q X := by
  rintro ⟨litBase, nLit, a0, a1, ⟨⟩⟩ m Q X ⟨base, bs, litOff, R, hlb, hfit, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have ha01Add : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1).toNat = a0.toNat + a1.toNat := by
    rw [bv64_add_toNat (by
      rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add a0.isLt a1.isLt) (by decide)),
      bv32_setWidth64_toNat, bv32_setWidth64_toNat]
  dsimp only [Func.wp, cpc_check_real_lit_body]
  fguard_ok herr0 => hbndB
  have hbnd : a0.toNat + a1.toNat ≤ nLit.toNat := by
    rw [bv32_setWidth64_toNat] at hbndB; exact ha01Add ▸ hbndB
  fguard_split ha10 _
  · fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ => ⟨hbnd, Or.inl ha10⟩)
  · fguard_ok herr0 => ha1Ge3
    have ha1Ge1 : 1 ≤ a1.toNat := Nat.le_trans (by decide) ha1Ge3
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, by
      rw [bv32_setWidth64_toNat]
      exact lit_idx_le hlen (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ha1Ge1) hbnd), hm, ?_⟩
    let hdrW := u64AtByteOff bs litOff a0.toNat
    have hhdrIdx : (BitVec.setWidth 64 a0).toNat = a0.toNat := bv32_setWidth64_toNat a0
    fguard_ok herr0 => hnpNe
    have hnpGe1 : 1 ≤ (hdrW >>> 1).toNat := by
      change (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>> 1) ≠ 0#64 at hnpNe
      rw [hhdrIdx] at hnpNe
      exact Nat.pos_of_ne_zero fun hz => hnpNe (BitVec.eq_of_toNat_eq hz)
    fguard_ok herr0 => hnpLtB
    have ha1m1 : (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat = a1.toNat - 1 := by
      rw [bv64_sub1_toNat (by rw [bv32_setWidth64_toNat]; exact ha1Ge1), bv32_setWidth64_toNat]
    have hnpLt : (hdrW >>> 1).toNat < a1.toNat - 1 := by
      change (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>> 1).toNat <
        (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat at hnpLtB
      rwa [ha1m1, hhdrIdx] at hnpLtB
    let np := (hdrW >>> 1).toNat
    let nq := a1.toNat - 1 - np
    have hnpGe1' : 1 ≤ np := hnpGe1
    have hnpLt' : np < a1.toNat - 1 := hnpLt
    have hnpBv : (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
        (OfNat.ofNat 1 : Nat)).toNat = np := by rw [hhdrIdx]
    have hnqBv : ((BitVec.setWidth 64 a1 - 1#64) -
        (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
          (OfNat.ofNat 1 : Nat))).toNat = nq := by
      rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def]; change _ ≤ (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat
        rw [ha1m1, hnpBv]; exact Nat.le_of_lt hnpLt')]
      change (BitVec.setWidth 64 a1 - (1 : Val i64)).toNat - _ = _
      rw [ha1m1, hnpBv]
    have hnpLtA1 : np < a1.toNat := Nat.lt_of_lt_of_le hnpLt' (Nat.sub_le _ _)
    have ha0npLtNlit : a0.toNat + np < nLit.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnpLtA1 _) hbnd
    have ha0np : (BitVec.setWidth 64 a0 +
        (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
          (OfNat.ofNat 1 : Nat))).toNat = a0.toNat + np := by
      rw [bv64_add_toNat (by
        rw [hnpBv, hhdrIdx]; exact Nat.lt_trans ha0npLtNlit (Nat.lt_trans nLit.isLt (by decide))),
        hnpBv, hhdrIdx]
    have ha0a1m1 : (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - (1 : Val i64)).toNat =
        a0.toNat + a1.toNat - 1 := by
      rw [bv64_sub1_toNat (by rw [ha01Add]; exact Nat.lt_of_lt_of_le ha1Ge1 (Nat.le_add_left _ _)),
        ha01Add]
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit,
      by rw [ha0np]; exact lit_idx_le hlen ha0npLtNlit, hm, ?_⟩
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
    refine ⟨base, bs, litOff, R, hlb, hfit, by
      rw [ha0a1m1]
      exact lit_idx_le hlen (Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.lt_of_lt_of_le ha1Ge1 (Nat.le_add_left _ _)) (by decide)) hbnd), hm, ?_⟩
    fguard_ok herr0 => hpNzB
    have hpTop : u64AtByteOff bs litOff (a0.toNat + np) ≠ 0#64 := by
      change u64AtByteOff bs litOff (BitVec.setWidth 64 a0 +
        (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
          (OfNat.ofNat 1 : Nat))).toNat ≠ 0#64 at hpNzB
      rwa [ha0np] at hpNzB
    fguard_ok herr0 => hqNzB
    have hqTop : u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1) ≠ 0#64 := by
      change u64AtByteOff bs litOff
        (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 - (1 : Val i64)).toNat ≠ 0#64 at hqNzB
      rwa [ha0a1m1] at hqNzB
    let pLimbs := (List.range np).map fun k =>
      UInt64.ofBitVec (u64AtByteOff bs litOff (a0.toNat + 1 + k))
    let qLimbs := (List.range nq).map fun k =>
      UInt64.ofBitVec (u64AtByteOff bs litOff (a0.toNat + 1 + np + k))
    have hfinish : Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1 → Q (1#64, ()) m :=
      fun hgcd => hQ 1#64 (Or.inr rfl) fun _ =>
        ⟨hbnd, Or.inr ⟨ha1Ge3, hnpGe1, hnpLt, hpTop, hqTop, hgcd⟩⟩
    have h11Check : ∀ (hnp1 : np = 1) (hnq1 : nq = 1),
        Nat.gcd (u64AtByteOff bs litOff (a0.toNat + np)).toNat
          (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat = 1 →
        Nat.gcd (limbsToNat pLimbs) (limbsToNat qLimbs) = 1 := by
      intro hnp1 hnq1 hg
      have h1 : limbsToNat pLimbs = (u64AtByteOff bs litOff (a0.toNat + np)).toNat := by
        simp [pLimbs, hnp1, limbsToNat]
      have h2 : limbsToNat qLimbs = (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat := by
        simp [qLimbs, hnq1, limbsToNat, real_lit_qtop_idx ha1Ge3 hnpLt' hnq1]
      rw [h1, h2]; exact hg
    refine wp_join0_same True (fun _ _ => by
      fsteps_straight
      refine wp_join_state (ts := [i64, i64, i64])
        (fun st : BitVec 64 × BitVec 64 × BitVec 64 => (st.1, st.2.1, st.2.2, ()))
        (fun st m' => m' = m ∧ st.2.2 ≠ 0#64 ∧
          ((nq = 1 ∧ st.1.toNat = a0.toNat + 1 ∧ st.2.1.toNat = np ∧
              st.2.2 = u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)) ∨
           (np = 1 ∧ st.1.toNat = a0.toNat + 2 ∧ st.2.1.toNat = nq ∧
              st.2.2 = u64AtByteOff bs litOff (a0.toNat + np))))
        (fun _ st m' hSt => by
          rcases st with ⟨lo, lc, mv⟩; rcases hSt with ⟨hm', hmvNe, hcases⟩
          subst m'; dsimp only [Blocks.get]
          fguard_split hmv1Eq hmvNe1
          · have hmv1 : mv.toNat = 1 := congrArg BitVec.toNat hmv1Eq
            fsteps_straight; apply hfinish
            rcases hcases with ⟨hnq1, _, _, rfl⟩ | ⟨hnp1, _, _, rfl⟩
            · have hq1 : limbsToNat qLimbs = 1 := by
                simp [qLimbs, hnq1, limbsToNat, real_lit_qtop_idx ha1Ge3 hnpLt' hnq1, hmv1]
              rw [hq1, Nat.gcd_one_right]
            · have hp1 : limbsToNat pLimbs = 1 := by
                rw [hnp1] at hmv1; simp [pLimbs, hnp1, limbsToNat, hmv1]
              rw [hp1, Nat.gcd_one_left]
          · have hmvGe2 : 2 ≤ mv.toNat := nat_ge2_of_ne0_ne1
              (fun hz => hmvNe (BitVec.eq_of_toNat_eq hz))
              (fun h1 => hmvNe1 (BitVec.eq_of_toNat_eq h1))
            have hmvPos : 0 < mv.toNat := Nat.lt_of_lt_of_le (by decide) hmvGe2
            let limbs := (List.range lc.toNat).map fun k =>
              UInt64.ofBitVec (u64AtByteOff bs litOff (lo.toNat + k))
            have hloLcBnd : lo.toNat + lc.toNat ≤ nLit.toNat := by
              rcases hcases with ⟨_, hlo, hlc, _⟩ | ⟨hnp1, hlo, hlc, _⟩
              · rw [hlo, hlc, Nat.add_assoc]
                exact Nat.le_trans (Nat.add_le_add_left
                  (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hnpLt') 1)
                    (by rw [Nat.add_sub_of_le ha1Ge1]; exact Nat.le_refl _)) _) hbnd
              · rw [hlo, hlc]; dsimp only [nq]; rw [hnp1, Nat.add_assoc, ← Nat.sub_add_eq]
                exact Nat.le_trans (Nat.add_le_add_left (by
                  rw [Nat.add_sub_of_le (Nat.le_trans (by decide) ha1Ge3)]; exact Nat.le_refl _) _)
                  hbnd
            have hlimbsEq : (nq = 1 ∧ limbs = pLimbs ∧ mv.toNat = limbsToNat qLimbs) ∨
                (np = 1 ∧ limbs = qLimbs ∧ mv.toNat = limbsToNat pLimbs) := by
              rcases hcases with ⟨hnq1, hlo, hlc, rfl⟩ | ⟨hnp1, hlo, hlc, rfl⟩
              · left; refine ⟨hnq1, by simp [limbs, pLimbs, hlo, hlc], ?_⟩
                simp [qLimbs, hnq1, limbsToNat, real_lit_qtop_idx ha1Ge3 hnpLt' hnq1]
              · right; refine ⟨hnp1, by simp [limbs, qLimbs, hlo, hlc, hnp1, Nat.add_assoc],
                  by simp [pLimbs, hnp1, limbsToNat]⟩
            fsteps_straight
            refine wp_loop_inv (ts := [i64, i64])
              (fun st ml => ml = m ∧ st.2.1.toNat ≤ lc.toNat ∧ st.1.toNat < mv.toNat ∧
                st.1.toNat = limbsToNat (limbs.drop st.2.1.toNat) % mv.toNat)
              (fun st _ => st.2.1.toNat)
              (fun _ hJout => by
                fsteps_straight
                exact hJout (0#64, lc, ()) m ⟨rfl, Nat.le_refl _, hmvPos, by
                  rw [limbsToNat_drop_len]; simp⟩)
              (fun _ st ml hInv ihOut => ?_)
            rcases st with ⟨remBv, idxBv, ⟨⟩⟩; rcases hInv with ⟨hml, hidxLe, hremLt, hremMod⟩
            subst ml; (try dsimp only [Blocks.get])
            fguard_split hidxPos hidx0B
            · have hidx1 : (idxBv - (1 : Val i64)).toNat = idxBv.toNat - 1 :=
                bv64_sub1_toNat hidxPos
              have hidxm1Lt : idxBv.toNat - 1 < lc.toNat :=
                Nat.lt_of_lt_of_le (Nat.sub_lt hidxPos (by decide)) hidxLe
              have hloIdxLtNlit : lo.toNat + (idxBv.toNat - 1) < nLit.toNat :=
                Nat.lt_of_lt_of_le (Nat.add_lt_add_left hidxm1Lt _) hloLcBnd
              have hloIdx : (lo + (idxBv - (1 : Val i64))).toNat =
                  lo.toNat + (idxBv.toNat - 1) := by
                rw [bv64_add_toNat (by
                  rw [hidx1]; exact Nat.lt_trans hloIdxLtNlit (Nat.lt_trans nLit.isLt (by decide))),
                  hidx1]
              fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd64
              refine ⟨base, bs, litOff, R, hlb, hfit,
                by rw [hloIdx]; exact lit_idx_le hlen hloIdxLtNlit, hm, ?_⟩
              let wBv := u64AtByteOff bs litOff (lo.toNat + (idxBv.toNat - 1))
              fsteps_straight
              refine wp_loop_inv (ts := [i64, i64])
                (fun st mlI => mlI = m ∧ st.2.1.toNat ≤ 64 ∧ st.1.toNat < mv.toNat ∧
                  st.1.toNat = (remBv.toNat * 2 ^ (64 - st.2.1.toNat) +
                    wBv.toNat / 2 ^ st.2.1.toNat) % mv.toNat)
                (fun st _ => st.2.1.toNat)
                (fun _ hJin => by
                  fsteps_straight
                  exact hJin (remBv, 64#64, ()) m ⟨rfl, Nat.le_refl _, hremLt, by
                    have hdiv0 : wBv.toNat / 2 ^ 64 = 0 := Nat.div_eq_of_lt wBv.isLt
                    simp [hdiv0, Nat.mod_eq_of_lt hremLt]⟩)
                (fun _ st mlI hInvI ihIn => ?_)
              rcases st with ⟨rBv, biBv, ⟨⟩⟩; rcases hInvI with ⟨hmlI, hbiLe, hrLt, hrMod⟩
              subst mlI; (try dsimp only [Blocks.get])
              fguard_split hbiPos hbi0B
              · have hbi1 : (biBv - (1 : Val i64)).toNat = biBv.toNat - 1 := bv64_sub1_toNat hbiPos
                have hbim1Lt : biBv.toNat - 1 < 64 :=
                  Nat.lt_of_lt_of_le (Nat.sub_lt hbiPos (by decide)) hbiLe
                have hdiffN : (mv - rBv).toNat = mv.toNat - rBv.toNat :=
                  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hrLt))
                have hm1N : (mv - 1#64).toNat = mv.toNat - 1 := bv64_sub1_toNat hmvPos
                let r1Nat := if rBv.toNat ≥ mv.toNat - rBv.toNat then
                  rBv.toNat - (mv.toNat - rBv.toNat) else rBv.toNat + rBv.toNat
                refine wp_join_state (ts := [i64]) (fun r1 : BitVec 64 => (r1, ()))
                  (fun r1 m1 => m1 = m ∧ r1.toNat = r1Nat ∧ r1.toNat < mv.toNat)
                  (fun _ r1 m1 ⟨hm1, hr1Eq, hr1Lt⟩ => by
                    subst m1; (try dsimp only [Blocks.get]); fsteps_straight
                    have hbi1Mod : (biBv - (1 : Val i64)).toNat % 64 = biBv.toNat - 1 := by
                      rw [hbi1, Nat.mod_eq_of_lt hbim1Lt]
                    have hbitN : ((u64AtByteOff bs litOff (lo + (idxBv - (1 : Val i64))).toNat >>>
                        ((biBv - (1 : Val i64)).toNat % 64)) &&& 1#64).toNat =
                        (wBv.toNat / 2 ^ (biBv.toNat - 1)) % 2 := by
                      rw [hloIdx, hbi1Mod]
                      change ((wBv >>> (biBv.toNat - 1)) &&& 1#64).toNat = _
                      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight,
                        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
                        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
                    have hstep := limbs_mod_bit_step (m := mv.toNat) (rem := rBv.toNat)
                      (w := wBv.toNat) (bitI := biBv.toNat - 1) hmvGe2 hrLt hbim1Lt
                      (by rwa [Nat.sub_add_cancel hbiPos])
                    dsimp only at hstep
                    let r2P (r2 : BitVec 64) (m2 : Mem 64) : Prop :=
                      m2 = m ∧ r2.toNat < mv.toNat ∧
                        r2.toNat = (remBv.toNat * 2 ^ (64 - (biBv.toNat - 1)) +
                          wBv.toNat / 2 ^ (biBv.toNat - 1)) % mv.toNat
                    refine wp_join_state (ts := [i64]) (fun r2 : BitVec 64 => (r2, ())) r2P
                      (fun _ r2 m2 ⟨hm2, hr2Lt, hr2Mod⟩ => by
                        subst m2; (try dsimp only [Blocks.get]); fsteps_straight
                        exact ihIn (r2, biBv - (1 : Val i64), ()) m
                          (by dsimp only; rw [hbi1]; exact Nat.sub_lt hbiPos (by decide))
                          ⟨rfl, by rw [hbi1]; exact Nat.le_of_lt hbim1Lt, hr2Lt,
                            by rw [hbi1]; exact hr2Mod⟩)
                      (fun _ hJr2 => by
                        fguard_split hbitNzB hbit0B
                        · have hbitNe0 : (wBv.toNat / 2 ^ (biBv.toNat - 1)) % 2 ≠ 0 := by
                            change ((u64AtByteOff bs litOff
                              (lo + (idxBv - (1 : Val i64))).toNat >>>
                              ((biBv - (1 : Val i64)).toNat % 64)) &&& 1#64) ≠ 0#64 at hbitNzB
                            intro hz; apply hbitNzB; apply BitVec.eq_of_toNat_eq; rw [hbitN, hz]
                            rfl
                          refine wp_join_state (ts := [i64]) (fun r2 : BitVec 64 => (r2, ())) r2P
                            (fun _ r2 m2 h => by
                              have hm2 := h.1; subst m2; fsteps_straight; exact hJr2 r2 m h)
                            (fun _ hJr2' => by
                              fguard_split hr1MaxB hr1NeMaxB
                              · have hr1EqM1 : r1Nat = mv.toNat - 1 := by
                                  have h1 := congrArg BitVec.toNat hr1MaxB
                                  rw [hr1Eq, hm1N] at h1; exact h1
                                fsteps_straight
                                refine hJr2' 0#64 m ⟨rfl, hmvPos, ?_⟩
                                have h2 := hstep.2; dsimp only [r1Nat] at hr1EqM1
                                rw [ite_eq_left_of_eq_true _ _ (eq_true hbitNe0)] at h2
                                simp only [hr1EqM1, ↓reduceIte] at h2; exact h2
                              · have hr1NeM1 : r1Nat ≠ mv.toNat - 1 := fun heq =>
                                  hr1NeMaxB (BitVec.eq_of_toNat_eq (by rw [hr1Eq, hm1N]; exact heq))
                                have hr1p1Lt : r1Nat + 1 < mv.toNat :=
                                  Nat.lt_of_le_of_ne (hr1Eq ▸ hr1Lt)
                                    (fun h => hr1NeM1 (Nat.eq_sub_of_add_eq h))
                                have hr1p1 : (r1 + (1 : Val i64)).toNat = r1Nat + 1 := by
                                  change (r1 + 1#64).toNat = _
                                  rw [BitVec.toNat_add, hr1Eq,
                                    show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (Nat.lt_trans hr1p1Lt mv.isLt)]
                                fsteps_straight
                                refine hJr2' (r1 + (1 : Val i64)) m ⟨rfl, hr1p1 ▸ hr1p1Lt, ?_⟩
                                have h2 := hstep.2; dsimp only [r1Nat] at hr1NeM1
                                rw [ite_eq_left_of_eq_true _ _ (eq_true hbitNe0)] at h2
                                simp only [hr1NeM1, ↓reduceIte] at h2
                                rw [hr1p1]; exact h2)
                        · have hbit0 : (wBv.toNat / 2 ^ (biBv.toNat - 1)) % 2 = 0 := by
                            change ((u64AtByteOff bs litOff
                              (lo + (idxBv - (1 : Val i64))).toNat >>>
                              ((biBv - (1 : Val i64)).toNat % 64)) &&& 1#64) = 0#64 at hbit0B
                            have h2 := congrArg BitVec.toNat hbit0B; rwa [hbitN] at h2
                          fsteps_straight
                          refine hJr2 r1 m ⟨rfl, hr1Lt, ?_⟩
                          have h2 := hstep.2
                          simp only [hbit0, ne_eq, not_true_eq_false, ↓reduceIte] at h2
                          rw [hr1Eq]; exact h2))
                  (fun _ hJr1 => by
                    fguard_split hgeB hltB
                    · have hge : rBv.toNat ≥ mv.toNat - rBv.toNat := by
                        change (mv - rBv).toNat ≤ rBv.toNat at hgeB; rwa [hdiffN] at hgeB
                      have hsubN : (rBv - (mv - rBv)).toNat =
                          rBv.toNat - (mv.toNat - rBv.toNat) := by
                        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hdiffN.symm ▸ hge)), hdiffN]
                      fsteps_straight
                      exact hJr1 (rBv - (mv - rBv)) m ⟨rfl, by simp [r1Nat, hge, hsubN],
                        by rw [hsubN]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hrLt⟩
                    · have hltB' : rBv.toNat < mv.toNat - rBv.toNat := by
                        change rBv.toNat < (mv - rBv).toNat at hltB; rwa [hdiffN] at hltB
                      have hlt : ¬ rBv.toNat ≥ mv.toNat - rBv.toNat := Nat.not_le.mpr hltB'
                      have h2rLt : rBv.toNat + rBv.toNat < mv.toNat :=
                        Nat.lt_of_lt_of_le (Nat.add_lt_add_right hltB' _)
                          (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_of_lt hrLt)))
                      have haddN : (rBv + rBv).toNat = rBv.toNat + rBv.toNat :=
                        bv64_add_toNat (Nat.lt_trans h2rLt mv.isLt)
                      fsteps_straight
                      exact hJr1 (rBv + rBv) m ⟨rfl, by simp [r1Nat, hlt, haddN], haddN ▸ h2rLt⟩)
              · have hbi0 : biBv.toNat = 0 := Nat.le_zero.mp hbi0B
                rw [hbi0] at hrMod
                have hremNext : rBv.toNat =
                    limbsToNat (limbs.drop (idxBv.toNat - 1)) % mv.toNat := by
                  have hd := limbsToNat_drop_succ
                    (fun k => UInt64.ofBitVec (u64AtByteOff bs litOff (lo.toNat + k)))
                    (n := lc.toNat) (idx := idxBv.toNat - 1) hidxm1Lt
                  rw [Nat.sub_add_cancel hidxPos] at hd
                  change limbsToNat (limbs.drop (idxBv.toNat - 1)) =
                    wBv.toNat + limbsToNat (limbs.drop idxBv.toNat) * 2 ^ 64 at hd
                  rw [hrMod, hremMod, hd, Nat.pow_zero, Nat.div_one, Nat.add_comm wBv.toNat]
                  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
                fsteps_straight
                exact ihOut (rBv, idxBv - (1 : Val i64), ()) m
                  (by dsimp only; rw [hidx1]; exact Nat.sub_lt hidxPos (by decide))
                  ⟨rfl, by rw [hidx1]; exact Nat.le_of_lt hidxm1Lt, hrLt,
                    by rw [hidx1]; exact hremNext⟩
            · have hidx0 : idxBv.toNat = 0 := Nat.le_zero.mp hidx0B
              rw [hidx0, List.drop_zero] at hremMod
              refine wp_ret_join (fun _ hJT => by
                fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
                dsimp only [cpcGcd64Spec]
                fguard_split hg1Eq _
                · have hgcd1 : Nat.gcd remBv.toNat mv.toNat = 1 := by
                    have hle : Nat.gcd remBv.toNat mv.toNat < 2 ^ 64 :=
                      Nat.lt_of_le_of_lt (Nat.gcd_le_right remBv.toNat hmvPos) mv.isLt
                    have hnat := congrArg BitVec.toNat hg1Eq
                    rwa [bv64_ofNat_toNat_of_lt hle] at hnat
                  rw [hremMod, gcd_mod_eq_gcd] at hgcd1
                  fsteps_straight
                  refine hJT 1#64 (hfinish ?_)
                  rcases hlimbsEq with ⟨_, hlEq, hmvEq⟩ | ⟨_, hlEq, hmvEq⟩
                  · rwa [hlEq, hmvEq] at hgcd1
                  · rw [hlEq, hmvEq, Nat.gcd_comm] at hgcd1; exact hgcd1
                · fsteps_straight; exact hJT 0#64 herr0))
        (fun _ hJdisp => by
          fguard_split hnq1B _
          · have hnq1 : nq = 1 := by
              have h1 := congrArg BitVec.toNat hnq1B; rwa [hnqBv] at h1
            have ha0p1 : (BitVec.setWidth 64 a0 + (1 : Val i64)).toNat = a0.toNat + 1 := by
              rw [bv64_add1_val_toNat (by
                rw [bv32_setWidth64_toNat]
                exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right a0.isLt 1) (by decide)),
                bv32_setWidth64_toNat]
            fsteps_straight
            refine hJdisp (_, _, _) m ⟨rfl, by rw [ha0a1m1]; exact hqTop,
              Or.inl ⟨hnq1, ha0p1, hnpBv, by rw [ha0a1m1]; rfl⟩⟩
          · fguard_split hnp1B _
            · have hnp1 : np = 1 := by
                have h1 := congrArg BitVec.toNat hnp1B; rwa [hnpBv] at h1
              have ha0p2 : (BitVec.setWidth 64 a0 + (2 : Val i64)).toNat = a0.toNat + 2 := by
                rw [bv64_add2_val_toNat (by
                  rw [bv32_setWidth64_toNat]
                  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right a0.isLt 2) (by decide)),
                  bv32_setWidth64_toNat]
              fsteps_straight
              refine hJdisp (_, _, _) m ⟨rfl, by rw [ha0np]; exact hpTop,
                Or.inr ⟨hnp1, ha0p2, hnqBv, by rw [ha0np]; rfl⟩⟩
            · fsteps_straight; exact herr0))
      (fun _ hJ11 => by
        fguard_split hnp1B _
        · fguard_split hnq1B _
          · have hnp1 : np = 1 := by
              have h1 := congrArg BitVec.toNat hnp1B; rwa [hnpBv] at h1
            have hnq1 : nq = 1 := by
              have h1 := congrArg BitVec.toNat hnq1B; rwa [hnqBv] at h1
            refine wp_ret_join (fun _ hJT => by
              fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hGcd64
              dsimp only [cpcGcd64Spec]
              fguard_split hg1Eq _
              · have hgcd1 : Nat.gcd (u64AtByteOff bs litOff (a0.toNat + np)).toNat
                    (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat = 1 := by
                  change BitVec.ofNat 64 (Nat.gcd
                    (u64AtByteOff bs litOff (BitVec.setWidth 64 a0 +
                      (u64AtByteOff bs litOff (BitVec.setWidth 64 a0).toNat >>>
                        (OfNat.ofNat 1 : Nat))).toNat).toNat
                    (u64AtByteOff bs litOff
                      (BitVec.setWidth 64 a0 + BitVec.setWidth 64 a1 -
                        (1 : Val i64)).toNat).toNat)
                    = 1#64 at hg1Eq
                  rw [ha0np, ha0a1m1] at hg1Eq
                  have hle : Nat.gcd (u64AtByteOff bs litOff (a0.toNat + np)).toNat
                      (u64AtByteOff bs litOff (a0.toNat + a1.toNat - 1)).toNat < 2 ^ 64 :=
                    Nat.lt_of_le_of_lt (Nat.gcd_le_left _
                      (Nat.pos_of_ne_zero fun hz => hpTop (BitVec.eq_of_toNat_eq hz)))
                      (u64AtByteOff bs litOff (a0.toNat + np)).isLt
                  have hnat := congrArg BitVec.toNat hg1Eq
                  rwa [bv64_ofNat_toNat_of_lt hle] at hnat
                fsteps_straight
                exact hJT 1#64 (hfinish (h11Check hnp1 hnq1 hgcd1))
              · fsteps_straight; exact hJT 0#64 herr0)
          · fsteps_straight; exact hJ11 trivial
        · fsteps_straight; exact hJ11 trivial)

local fc_recipe! ext_real_unary (hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ' wrap) := "
  fguard_ok $herr0 => hc1Eq
  have hc1 : rawOpCnt nr = 1 := by rw [← $hcnt, hc1Eq]; rfl
  fguard_ok $herr0 => hdsp
  rcases rawOpChildren_cnt1 $hctx $hfr hc1 with ⟨_, hch1, ha0B, ha0S⟩
  refine wp_ret_join (fun JT hJT => by
    fsteps_straight
    refine wp_load_bytes_zero rfl (by decide) $hmNode rfl
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hNodeSp
    refine ⟨isCertW != 0#32, in0, cert, R, $hdag, ha0B, ha0S, $hhm.elim, ?_⟩
    fguard_split hsp0 _
    · fsteps_straight
      exact hJT 1#64 ($hQ' 1#64 (Or.inr rfl) (fun _ => $wrap hch1 hdsp hsp0))
    · fsteps_straight; exact hJT 0#64 $herr0)"

local fc_recipe! ext_real_binary (hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ' wrap) := "
  fguard_ok $herr0 => hc2Eq
  have hc2 : rawOpCnt nr = 2 := by rw [← $hcnt, hc2Eq]; rfl
  fguard_ok $herr0 => hdsp
  rcases rawOpChildren_cnt2 $hctx $hfr hc2 with ⟨_, hch2, ha0B, ha0S, ha1B, ha1S⟩
  refine wp_ret_join (fun JT hJT => by
    fsteps_straight
    refine wp_load_bytes_zero rfl (by decide) $hmNode rfl
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hNodeSp
    refine ⟨isCertW != 0#32, in0, cert, R, $hdag, ha0B, ha0S, $hhm.elim, ?_⟩
    fguard_split hsp0 _
    · fsteps_straight
      refine wp_load_bytes_off 4 rfl (by decide) $hmNode rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply $hNodeSp
      refine ⟨isCertW != 0#32, in0, cert, R, $hdag, ha1B, ha1S, $hhm.elim, ?_⟩
      fguard_split hsp1 _
      · fsteps_straight
        exact hJT 1#64 ($hQ' 1#64 (Or.inr rfl) (fun _ => $wrap hch2 hdsp hsp0 hsp1))
      · fsteps_straight; exact hJT 0#64 $herr0
    · fsteps_straight; exact hJT 0#64 $herr0)"

public theorem cpc_check_op_real_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAllSp : Γ.Has "cpc_all_children_spack" cpcAllChildrenSpackSpec) :
    ∀ xs m Q X, cpcCheckOpRealSpec xs m Q X →
      Func.wp Γ cpc_check_op_real_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, op, declSp, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hctx, hfr, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hctx.1
  have hselfLt := hctx.2.1
  have hhm : CtxBox ((cpcBufs (isCertW != 0#32) in0Ptr in0 certPtr cert ⋆ R) m) := hm
  clear hm
  let nr := rawNodeRec in0 cert selfId.toNat
  let t := rawLocalPoolLit (isCertW != 0#32) in0 cert
  have hQ' : ∀ r, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawOpRealOk in0 cert (rawOpChildren t.1 (t.2.1 / 4) nr) op declSp) →
      Q (r, ()) m := by cases (isCertW != 0#32) <;> exact hQ
  clear hQ
  dsimp only [Func.wp, cpc_check_op_real_body]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCertW != 0#32, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag hselfLt hhm.elim
  fsteps_straight
  refine wp_load_bytes_off 8 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  fsteps_straight
  refine wp_join_state (ts := [i32]) (fun cnt : BitVec 32 => (cnt, ()))
    (fun cnt m' => m' = m ∧ cnt.toNat = rawOpCnt nr)
    (fun _ cnt m' ⟨hmEq, hcnt⟩ => ?_)
    (fun JC hJC => by
      fguard_split h3 hne3
      · fsteps_straight
        refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
        fsteps_straight; exact hJC nr.a1 m ⟨rfl, by unfold rawOpCnt; simp [h3]⟩
      · fsteps_straight; exact hJC (nr.op_ar >>> 16) m ⟨rfl, by unfold rawOpCnt; simp [hne3]⟩)
  subst hmEq
  -- Dispatch chain:
  -- 1. TO_REAL (0x0030)
  fguard_split hopEq _
  · frecipe ext_real_unary hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ'
      (fun hch1 hdsp hsp0 => Or.inl ⟨hopEq, nr.a0.toNat, hch1, hdsp, hsp0⟩)
  · -- 2. TO_INT (0x0031)
    fguard_split hopEq _
    · frecipe ext_real_unary hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ'
        (fun hch1 hdsp hsp0 => Or.inr (Or.inl ⟨hopEq, nr.a0.toNat, hch1, hdsp, hsp0⟩))
    · -- 3. IS_INT (0x0032)
      fguard_split hopEq _
      · frecipe ext_real_unary hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ'
          (fun hch1 hdsp hsp0 =>
            Or.inr (Or.inr (Or.inl ⟨hopEq, nr.a0.toNat, hch1, hdsp, hsp0⟩)))
      · -- 4. REAL_NEG / REAL_ABS / REAL_DIV_ZERO
        fsteps_straight
        refine wp_join0_same (op = 0x0033#32 ∨ op = 0x0034#32 ∨ op = 0x0093#32)
          (fun _ hop => by
            frecipe ext_real_unary hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ'
              (fun hch1 hdsp hsp0 =>
                Or.inr (Or.inr (Or.inr (Or.inl ⟨hop, nr.a0.toNat, hch1, hdsp, hsp0⟩)))))
          (fun _ hJ4 => ?_)
        fguard_split h => exact hJ4 (Or.inl h)
        fguard_split h => exact hJ4 (Or.inr (Or.inl h))
        fguard_split h => exact hJ4 (Or.inr (Or.inr h))
        -- 5. REAL_ADD / REAL_MUL
        fsteps_straight
        refine wp_join0_same (op = 0x0035#32 ∨ op = 0x0037#32)
          (fun _ hop => by
            fguard_ok herr0 => hc2B
            have hc2 : 2 ≤ (rawOpChildren t.1 (t.2.1 / 4) nr).length := by
              rw [rawOpChildren_length, ← hcnt]; exact hc2B
            fguard_ok herr0 => hdsp
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAllSp
            refine ⟨in0, cert, R, hctx, hfr, hhm.elim, fun r hr01 hrOk => by
              fsteps_straight
              exact hQ' r hr01 (fun h1 =>
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hop, hc2, hdsp, hrOk h1⟩)))))⟩)
          (fun _ hJ5 => ?_)
        fguard_split h => exact hJ5 (Or.inl h)
        fguard_split h => exact hJ5 (Or.inr h)
        -- 6. REAL_SUB / REAL_DIV / REAL_DIV_TOTAL
        fsteps_straight
        refine wp_join0_same (op = 0x0036#32 ∨ op = 0x0038#32 ∨ op = 0x0039#32)
          (fun _ hop => by
            frecipe ext_real_binary hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ'
              (fun hch2 hdsp hsp0 hsp1 =>
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨hop, nr.a0.toNat, nr.a1.toNat, hch2, hdsp, hsp0, hsp1⟩)))))))
          (fun _ hJ6 => ?_)
        fguard_split h => exact hJ6 (Or.inl h)
        fguard_split h => exact hJ6 (Or.inr (Or.inl h))
        fguard_split h => exact hJ6 (Or.inr (Or.inr h))
        -- 7. REAL_LE .. REAL_GT (0x003A .. 0x003D)
        fguard_split hloA _
        · fguard_split hhiD _
          · frecipe ext_real_binary hcnt hctx hfr hdag hhm hmNode hNodeSp herr0 hQ'
              (fun hch2 hdsp hsp0 hsp1 =>
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨hloA, hhiD, nr.a0.toNat, nr.a1.toNat, hch2, hdsp, hsp0, hsp1⟩))))))
          · fsteps_straight; exact herr0
        · fsteps_straight; exact herr0

/-! ## 3. `cpc_is_var_sym_node` WP Proof -/

public theorem cpc_is_var_sym_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcIsVarSymNodeSpec xs m Q X →
      Func.wp Γ cpc_is_var_sym_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, nid, ⟨⟩⟩ m Q X ⟨mode, isCert, in0, cert, R, hdagm, hnid, hsymB, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1
  let nr := rawNodeRec in0 cert nid.toNat
  dsimp only [Func.wp, cpc_is_var_sym_node_body]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hnid, hm, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hnid hm
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat) nr.toBytes ⋆ Rboth)) m := fperm% hmBoth
  have hmNode : (bytes (rawNodeAddr in0Ptr certPtr in0 cert nid.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := fperm% hmBoth
  fsteps_straight
  refine wp_load_bytes_off 8 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  fguard_ok herr0 => hopEq
  fsteps_straight
  refine wp_load_bytes_off 4 rfl (by decide) hmNode rfl
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
  fguard_ok herr0 => ha1Eq
  have ha0Lt := hsymB hopEq
  obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hm
  have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
      (rawSymRec in0 cert nr.a0.toNat).toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m := fperm% hmSymAll
  -- Join on `sym_addr = (nr->a0 < ph->n_syms) ? ... : ...`
  refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
    (fun sa m' => m' = m ∧ sa = rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
    (fun _ sa m' ⟨hm', hsa⟩ => by
      subst hm'; subst hsa
      let yr := rawSymRec in0 cert nr.a0.toNat
      refine wp_ret_join (fun _ hJT => by
        fsteps_straight
        refine wp_load_bytes_off 4 rfl (by decide) hmSym rfl
          (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
            yr.slice_kind_arity ?_
        fguard_split hvar _
        · fsteps_straight
          exact hJT 1#64 (hQ 1#64 (Or.inr rfl) (fun _ => ⟨hopEq, ha1Eq, hvar⟩))
        · fsteps_straight; exact hJT 0#64 herr0))
    (fun JS hJS => by
      fsteps_straight
      refine wp_load_bytes_zero rfl (by decide) hmNode rfl
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
      fsteps_straight
      refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
        (by decide) (CpcProbHdr.slice_n_syms _) ?_
      fguard_split hltP hgeP
      · fsteps_straight
        refine wp_load_hdr64_u32 8 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
          (by decide) (CpcProbHdr.slice_n_sorts _) ?_
        fsteps_straight
        refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
        fsteps_straight
        exact hJS _ m ⟨rfl, prob_sym_addr_eq in0Ptr certPtr hltP⟩
      · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ nr.a0.toNat := hgeP
        have hisCert : isCert = true := by
          cases isCert with
          | true => rfl
          | false =>
            simp only [rawSymBound, Bool.false_eq_true, ↓reduceIte] at ha0Lt
            exact absurd ha0Lt (Nat.not_lt.mpr hgeP)
        subst hisCert
        have hmCert := cpcBufs_cert rfl hm
        have hcf := (hdag.2.2).1
        have hcertFit := (hdag.2.2).2.1
        have hmCh := bytes_focus_certHdr hcf.1 (len_le_u64_of_fit hcertFit) hmCert
        fsteps_straight
        refine wp_load_hdr64_u32 8 hmCh (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length _)
          (by decide) (CpcCertHdr.slice_n_sorts_x _) ?_
        fsteps_straight
        refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
        fsteps_straight
        refine wp_load_hdr64_u32 12 hmPh (congrArg (_ + ·) rfl) (CpcProbHdr.toBytes_length _)
          (by decide) (CpcProbHdr.slice_n_syms _) ?_
        fsteps_straight
        exact hJS _ m ⟨rfl, cert_sym_addr_eq in0Ptr certPtr hgeP⟩)

/-! ## 4. Mode Sort-Record Focus & `ExtSortsMatchP` / `ExtNodesMatchP` Typing Bridges -/

/-- Virtual address of global sort record `sid` in `PROB.SORT` (`sid < n_sorts`) or
`CERT.SORTX` (`sid ≥ n_sorts`). -/
@[expose] public noncomputable def rawSortAddr (in0Ptr certPtr : BitVec 64)
    (in0 : List UInt8) (sid : Nat) : BitVec 64 :=
  let ph := (probHdrAt in0).toWire
  if sid < ph.nSorts.toNat then
    in0Ptr + BitVec.ofNat 64 (64 + 16 * sid)
  else
    certPtr + BitVec.ofNat 64 (64 + 16 * (sid - ph.nSorts.toNat))

public theorem rawDag_focus_sort {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {sid : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hsid : sid < rawSortBound isCert in0 cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) :
    ∃ R_sort : Mem 64 → Prop,
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSortAddr in0Ptr certPtr in0 sid)
          (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
        R_sort) m := by
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  by_cases hltP : sid < (probHdrAt in0).toWire.nSorts.toNat
  · let relOff := 16 * sid
    have hrelB : relOff + 16 ≤ (in0.drop 64).length := by
      have h1 := rec16_drop64_le (base := 0)
        (by rw [Nat.zero_add]; exact (prob_table_bounds hpf).1) hltP
      rw [Nat.zero_add] at h1; exact List.length_drop ▸ h1
    have hm0 := bytes_focus_probHdr hpf.1 (len_le_u64_of_fit hin0Fit) (cpcBufs_in0 hm)
    have hm1 : (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm0
    have hm2 := bytes_focus_sortRec (off := relOff) hrelB (drop64_len_le_u64 hin0Fit) hm1
    rw [sortRecAt_drop 64 relOff, ptr_add_ofNat_assoc in0Ptr 64 relOff] at hm2
    have hA : rawSortAddr in0Ptr certPtr in0 sid =
        in0Ptr + BitVec.ofNat 64 (64 + relOff) := by unfold rawSortAddr; simp [hltP, relOff]
    have hR : rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid =
        sortRecAt in0 (64 + relOff) := by unfold rawSortRec; simp [hltP, relOff]
    rw [← hA, ← hR] at hm2
    have hm3 : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSortAddr in0Ptr certPtr in0 sid)
          (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
        (bytes (in0Ptr + 64#64) ((in0.drop 64).take relOff) ⋆
         bytes (in0Ptr + 64#64 + BitVec.ofNat 64 (relOff + 16))
           ((in0.drop 64).drop (relOff + 16)) ⋆
         (if isCert then bytes certPtr cert ⋆ R else R))) m := fperm% hm2
    exact ⟨_, hm3⟩
  · have hisCert : isCert = true := by
      cases isCert with
      | true => rfl
      | false =>
        simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid; exact absurd hsid hltP
    subst hisCert
    simp only [↓reduceIte] at hcertB
    rcases hcertB with ⟨hcf, hcertFit, _, _, _⟩
    simp only [rawSortBound, ↓reduceIte] at hsid
    let kIdx := sid - (probHdrAt in0).toWire.nSorts.toNat
    let cOff := 64 + 16 * kIdx
    have hoffB : cOff + 16 ≤ cert.length :=
      rec16_off_le (cert_table_bounds hcf).1
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hltP) hsid)
    have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := cpcBufs_cert rfl hm
    have hmSort := bytes_focus_sortRec (off := cOff) hoffB (len_le_u64_of_fit hcertFit) hmCert
    have hA : rawSortAddr in0Ptr certPtr in0 sid =
        certPtr + BitVec.ofNat 64 cOff := by unfold rawSortAddr; simp [hltP, cOff, kIdx]
    have hR : rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid =
        sortRecAt cert cOff := by unfold rawSortRec; simp [hltP, cOff, kIdx]
    rw [← hA, ← hR] at hmSort
    have hmIn0 : (bytes in0Ptr in0 ⋆
        (bytes (rawSortAddr in0Ptr certPtr in0 sid)
           (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      fperm hmSort
    have hmPh := bytes_focus_probHdr hpf.1 (len_le_u64_of_fit hin0Fit) hmIn0
    have hmFinal : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        bytes (rawSortAddr in0Ptr certPtr in0 sid)
          (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes certPtr (cert.take cOff) ⋆
         bytes (certPtr + BitVec.ofNat 64 (cOff + 16)) (cert.drop (cOff + 16)) ⋆ R)) m := by
      fperm hmPh
    exact ⟨_, hmFinal⟩

public theorem prob_sort_addr_eq (in0Ptr certPtr : BitVec 64) {in0 : List UInt8}
    {sidW : BitVec 32} (hlt : sidW.toNat < (probHdrAt in0).toWire.nSorts.toNat) :
    in0Ptr + (64 : Val i64) + (BitVec.setWidth 64 sidW <<< (4 : Val i64)) =
      rawSortAddr in0Ptr certPtr in0 sidW.toNat := by
  unfold rawSortAddr; simp only [hlt, ↓reduceIte]
  have hsh : (BitVec.setWidth 64 sidW <<< (4 : Val i64)) = BitVec.ofNat 64 (16 * sidW.toNat) :=
    bv32_idx_shl4_eq sidW
  rw [hsh]; change in0Ptr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]

public theorem cert_sort_addr_eq (in0Ptr certPtr : BitVec 64) {in0 : List UInt8}
    {sidW : BitVec 32} (hge : (probHdrAt in0).toWire.nSorts.toNat ≤ sidW.toNat) :
    certPtr + (64 : Val i64) +
        (BitVec.setWidth 64 (sidW - (probHdrAt in0).n_sorts) <<< (4 : Val i64)) =
      rawSortAddr in0Ptr certPtr in0 sidW.toNat := by
  have hnot : ¬ (sidW.toNat < (probHdrAt in0).toWire.nSorts.toNat) := Nat.not_lt.mpr hge
  have hnsEq : (probHdrAt in0).n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := rfl
  have hge' : (probHdrAt in0).n_sorts.toNat ≤ sidW.toNat := by rwa [hnsEq]
  have hsub : (sidW - (probHdrAt in0).n_sorts).toNat =
      sidW.toNat - (probHdrAt in0).toWire.nSorts.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge'), hnsEq]
  have hsh : (BitVec.setWidth 64 (sidW - (probHdrAt in0).n_sorts) <<< (4 : Val i64)) =
      BitVec.ofNat 64 (16 * (sidW.toNat - (probHdrAt in0).toWire.nSorts.toNat)) := by
    have h1 := bv32_idx_shl4_eq (sidW - (probHdrAt in0).n_sorts)
    rw [hsub] at h1; exact h1
  unfold rawSortAddr; simp only [hnot, ↓reduceIte]
  rw [hsh]; change certPtr + BitVec.ofNat 64 64 + _ = _
  rw [ptr_add_ofNat_assoc]

public theorem rawSortMatchMode_of_exact {mode : BitVec 64} {in0 cert : List UInt8}
    {nSorts sid1 sid2 : Nat} (h : RawSortMatchExact in0 cert nSorts sid1 sid2) :
    RawSortMatchMode mode in0 cert nSorts sid1 sid2 := by
  unfold RawSortMatchMode
  cases modeAllowSubExt mode
  · exact h.1
  · exact h

public theorem rawSortTableMode_sortRec_ok {mode : BitVec 64} {isCert : Bool}
    {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8} {sid : Nat}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hSortsP : RawSortTableOkMode mode in0 (probHdrAt in0).toWire.layout.sortOff
      (probHdrAt in0).toWire.nSorts.toNat 0)
    (hSortsC : isCert = true →
      let ch := (certHdrAt cert).toWire
      RawSortTableOkMode mode cert ch.layout.sortXOff ch.nSortsX.toNat
        (probHdrAt in0).toWire.nSorts.toNat)
    (hsid : sid < rawSortBound isCert in0 cert) :
    let sr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid
    RawOneSortOkMode mode sr sid ∧
    (sr.kind = 4#32 → sr.a.toNat < sid ∧ sr.b.toNat < sid) := by
  have hpb := probLayout_bounds hdag.1
  have hok : RawOneSortOkMode mode
      (rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid) sid := by
    by_cases hlt : sid < (probHdrAt in0).toWire.nSorts.toNat
    · have h1 := hSortsP sid hlt
      rw [hpb.1, Nat.zero_add] at h1
      simpa [rawSortRec, hlt] using h1
    · have hisC : isCert = true := by
        cases isCert with
        | true => rfl
        | false =>
          simp only [rawSortBound, Bool.false_eq_true, ↓reduceIte] at hsid; exact absurd hsid hlt
      subst hisC
      have hcb := certLayout_bounds hdag.2.2.1
      simp only [rawSortBound, ↓reduceIte] at hsid
      have h1 := hSortsC rfl (sid - (probHdrAt in0).toWire.nSorts.toNat)
        (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hlt) hsid)
      rw [hcb.1, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)] at h1
      simpa [rawSortRec, hlt] using h1
  refine ⟨hok, fun hk4 => ?_⟩
  let sr := rawSortRec in0 cert (probHdrAt in0).toWire.nSorts.toNat sid
  change sr.kind = 4#32 at hk4
  have hok' : RawOneSortOkMode mode sr sid := hok
  unfold RawOneSortOkMode at hok'
  cases hsub : modeAllowSubExt mode
  · rw [hsub] at hok'; simp only [Bool.false_eq_true, ↓reduceIte] at hok'
    rcases hok'.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | h | ⟨h, _⟩ <;>
      (rw [hk4] at h; exact absurd h (by decide))
  · rw [hsub] at hok'; simp only [↓reduceIte] at hok'
    rcases hok'.2 with ⟨_, hbr⟩ | ⟨_, ha, hb⟩
    · rcases hbr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | h | ⟨h, _⟩ <;>
        (rw [hk4] at h; exact absurd h (by decide))
    · exact ⟨ha, hb⟩

/-- Combined sort-table match invariant supporting both `phase1SortPack` sorts (`tag ≠ 4`) and
`CPC_SORT_ARRAY` (`tag = 4`, `kind = 4`, `sorts[s] = .array sorts[sr.a] sorts[sr.b]`). -/
@[expose] public def ExtSortsMatchP (in0 cert : List UInt8) (sorts : Array SmtSort) : Prop :=
  let nSorts := (probHdrAt in0).toWire.nSorts.toNat
  ∀ s (hs : s < sorts.size),
    let sr := rawSortRec in0 cert nSorts s
    let sp := rawSortPack in0 cert nSorts s
    ((sp >>> 32) = 4#64 ∧
      sr.kind = 4#32 ∧
      ∃ (ha : sr.a.toNat < s) (hb : sr.b.toNat < s),
        sorts[s]'hs =
          .array (sorts[sr.a.toNat]'(Nat.lt_trans ha hs))
            (sorts[sr.b.toNat]'(Nat.lt_trans hb hs))) ∨
    ((sp >>> 32) ≠ 4#64 ∧
      phase1SortPack (sorts[s]'hs) = some sp)

/-- Combined node-table match invariant tracking exact sort index `acc[c].sort = sorts[nr.sort_id]`,
numeral literal summaries, and `.varSym` binder markers. -/
@[expose] public def ExtNodesMatchP (in0 cert : List UInt8) (sorts : Array SmtSort)
    (acc : Array ValidNodeInfo) : Prop :=
  ∀ (c : Nat) (hc : c < acc.size),
    (∃ hsid : (rawNodeRec in0 cert c).sort_id.toNat < sorts.size,
      acc[c].sort = sorts[(rawNodeRec in0 cert c).sort_id.toNat]'hsid) ∧
    (rawNodeNatLitCode in0 cert c ≠ 0xFFFFFFFFFFFFFFFF#64 → acc[c].natLit?.isSome = true) ∧
    ((rawNodeNatLitCode in0 cert c).toNat < 0xFFFFFFFFFFFFFFFE →
      acc[c].natLit? = some (rawNodeNatLitCode in0 cert c).toNat) ∧
    (RawIsVarSymNode in0 cert c → acc[c].varSymId?.isSome = true)

public theorem extNodesMatchP_push {in0 cert : List UInt8} {sorts : Array SmtSort}
    {acc : Array ValidNodeInfo} {info : ValidNodeInfo}
    (hacc : ExtNodesMatchP in0 cert sorts acc)
    (hsid : (rawNodeRec in0 cert acc.size).sort_id.toNat < sorts.size)
    (hsort : info.sort = sorts[(rawNodeRec in0 cert acc.size).sort_id.toNat]'hsid)
    (hns : rawNodeNatLitCode in0 cert acc.size ≠ 0xFFFFFFFFFFFFFFFF#64 →
      info.natLit?.isSome = true)
    (hnv : (rawNodeNatLitCode in0 cert acc.size).toNat < 0xFFFFFFFFFFFFFFFE →
      info.natLit? = some (rawNodeNatLitCode in0 cert acc.size).toNat)
    (hvar : RawIsVarSymNode in0 cert acc.size → info.varSymId?.isSome = true) :
    ExtNodesMatchP in0 cert sorts (acc.push info) := by
  intro c hc; rw [Array.size_push] at hc
  by_cases hlt : c < acc.size
  · simp only [Array.getElem_push_lt hlt]; exact hacc c hlt
  · have heq : c = acc.size := Nat.le_antisymm (Nat.le_of_lt_succ hc) (Nat.le_of_not_lt hlt)
    subst heq; simp only [Array.getElem_push_eq]; exact ⟨⟨hsid, hsort⟩, hns, hnv, hvar⟩

public theorem extSortsMatchP_nonArray {in0 cert : List UInt8} {sorts : Array SmtSort}
    (hsorts : ExtSortsMatchP in0 cert sorts) {s : Nat} (hs : s < sorts.size)
    (hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s >>> 32) ≠ 4#64) :
    phase1SortPack (sorts[s]'hs) =
      some (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat s) := by
  rcases hsorts s hs with ⟨h4, _⟩ | ⟨_, hpk⟩
  · exact absurd h4 hne4
  · exact hpk

public theorem extSortsMatchP_eq_of_matchExact {in0 cert : List UInt8} {sorts : Array SmtSort}
    (hsorts : ExtSortsMatchP in0 cert sorts) {i j : Nat}
    (hi : i < sorts.size) (hj : j < sorts.size)
    (hm : RawSortMatchExact in0 cert (probHdrAt in0).toWire.nSorts.toNat i j) :
    sorts[i]'hi = sorts[j]'hj := by
  by_cases h4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat i >>> 32) = 4#64
  · have heq := hm.2 h4; subst heq; rfl
  · have hpi := extSortsMatchP_nonArray hsorts hi h4
    have hpj := extSortsMatchP_nonArray hsorts hj (by rwa [← hm.1])
    rw [hm.1] at hpi
    exact phase1SortPack_inj hpi hpj

public theorem extNodesMatchP_nonArray_spack {in0 cert : List UInt8} {sorts : Array SmtSort}
    {acc : Array ValidNodeInfo}
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    {c : Nat} (hc : c < acc.size)
    (hne4 : (rawNodeSpack in0 cert c >>> 32) ≠ 4#64) :
    phase1SortPack acc[c].sort = some (rawNodeSpack in0 cert c) := by
  rcases (hnodes c hc).1 with ⟨hsid, hsortEq⟩
  rw [hsortEq]
  exact extSortsMatchP_nonArray hsorts hsid hne4

/-! ## 5. Mode Operator Typing Bridges (`Core+ArrGuard`, `Int`, `Real`, `BV`, `Array`) -/

public theorem checkOpTypingB_of_rawOpCore_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpCoreOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid))
    (hguard : RawOpCoreArrGuardOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid) selfSid) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true :=
  checkOpTypingB_of_rawOpCore_gen
    (extSortsMatchP_nonArray hsorts hselfLt) hchLt
    (fun _ hc => extNodesMatchP_nonArray_spack hsorts hnodes hc)
    (fun hED c0 rs hch c hcTail heq hcLt hc0Lt => by
      rcases (hnodes c hcLt).1 with ⟨hsidC, hsortC⟩
      rcases (hnodes c0 hc0Lt).1 with ⟨hsid0, hsort0⟩
      rw [hsortC, hsort0]
      exact extSortsMatchP_eq_of_matchExact hsorts hsidC hsid0
        ⟨by dsimp only [rawNodeSpack] at heq; exact heq,
         fun h4 => hguard.2.2 hED c0 rs hch (heq ▸ h4) c hcTail⟩)
    (fun hop c0 c1 c2 hch hsp2 hd1 hc1Lt hc2Lt => by
      dsimp only [rawNodeSpack] at hsp2 hd1
      rcases (hnodes c1 hc1Lt).1 with ⟨hsid1, hsort1⟩
      rcases (hnodes c2 hc2Lt).1 with ⟨hsid2, hsort2⟩
      refine ⟨?_, ?_⟩
      · rw [hsort1]
        exact extSortsMatchP_eq_of_matchExact hsorts hselfLt hsid1
          ⟨hd1, fun h4 => (hguard.2.1 hop h4 c0 c1 c2 hch).1.symm⟩
      · rw [hsort1, hsort2]
        exact extSortsMatchP_eq_of_matchExact hsorts hsid1 hsid2
          ⟨hd1.symm.trans hsp2.symm, fun h4 => by
            have h4d := hd1.symm ▸ h4
            rcases hguard.2.1 hop h4d c0 c1 c2 hch with ⟨he1, he2⟩
            exact he1.trans he2.symm⟩)
    (fun hop c0 hch hd0 hc0Lt => by
      dsimp only [rawNodeSpack] at hd0
      rcases (hnodes c0 hc0Lt).1 with ⟨hsid0, hsort0⟩
      rw [hsort0]
      exact extSortsMatchP_eq_of_matchExact hsorts hselfLt hsid0
        ⟨hd0.symm, fun h4 => (hguard.1 hop h4 c0 (by rw [hch]; simp)).symm⟩)
    hok

private theorem nat_cases_3A_3D {n : Nat} (hlo : 0x3A ≤ n) (hhi : n ≤ 0x3D) :
    n = 0x3A ∨ n = 0x3B ∨ n = 0x3C ∨ n = 0x3D := by
  rcases Nat.eq_or_lt_of_le hlo with rfl | h1; · exact Or.inl rfl
  rcases Nat.eq_or_lt_of_le h1 with rfl | h2; · exact Or.inr (Or.inl rfl)
  rcases Nat.eq_or_lt_of_le h2 with rfl | h3; · exact Or.inr (Or.inr (Or.inl rfl))
  exact Or.inr (Or.inr (Or.inr (Nat.le_antisymm hhi h3)))

private theorem checkOpTypingB_arraySelect {acc : Array ValidNodeInfo} {arr idx : Nat}
    {sIdx sElem : SmtSort} (harr : arr < acc.size) (hidx : idx < acc.size)
    (hA : acc[arr].sort = .array sIdx sElem) (hI : acc[idx].sort = sIdx) :
    checkOpTypingB acc .arraySelect [arr, idx] sElem = true := by
  have hmap : ([arr, idx].map fun c => if h : c < acc.size then acc[c].sort else .bool) =
      [.array sIdx sElem, sIdx] := by
    simp only [List.map_cons, List.map_nil, harr, hidx, ↓reduceDIte, hA, hI]
  delta checkOpTypingB NodeOp.casesOn; dsimp only; rw [hmap]; dsimp only
  rw [beq_self_eq_true, beq_self_eq_true]; rfl

private theorem checkOpTypingB_arrayStore {acc : Array ValidNodeInfo} {arr idx val : Nat}
    {sIdx sElem : SmtSort} (harr : arr < acc.size) (hidx : idx < acc.size) (hval : val < acc.size)
    (hA : acc[arr].sort = .array sIdx sElem) (hI : acc[idx].sort = sIdx)
    (hV : acc[val].sort = sElem) :
    checkOpTypingB acc .arrayStore [arr, idx, val] (.array sIdx sElem) = true := by
  have hmap : ([arr, idx, val].map fun c => if h : c < acc.size then acc[c].sort else .bool) =
      [.array sIdx sElem, sIdx, sElem] := by
    simp only [List.map_cons, List.map_nil, harr, hidx, hval, ↓reduceDIte, hA, hI, hV]
  delta checkOpTypingB NodeOp.casesOn; dsimp only; rw [hmap]; dsimp only
  rw [beq_self_eq_true, beq_self_eq_true, beq_self_eq_true]; rfl

private theorem checkOpTypingB_arrayConst {acc : Array ValidNodeInfo} {val : Nat}
    {sIdx sElem : SmtSort} (hval : val < acc.size) (hV : acc[val].sort = sElem) :
    checkOpTypingB acc .arrayConst [val] (.array sIdx sElem) = true := by
  have hmap : ([val].map fun c => if h : c < acc.size then acc[c].sort else .bool) = [sElem] := by
    simp only [List.map_cons, List.map_nil, hval, ↓reduceDIte, hV]
  delta checkOpTypingB NodeOp.casesOn; dsimp only; rw [hmap]; dsimp only
  exact beq_self_eq_true sElem

private theorem checkOpTypingB_arrayDeqDiff {acc : Array ValidNodeInfo} {a b : Nat}
    {sIdx sElem : SmtSort} (ha : a < acc.size) (hb : b < acc.size)
    (hA : acc[a].sort = .array sIdx sElem) (hB : acc[b].sort = .array sIdx sElem) :
    checkOpTypingB acc .arrayDeqDiff [a, b] sIdx = true := by
  have hmap : ([a, b].map fun c => if h : c < acc.size then acc[c].sort else .bool) =
      [.array sIdx sElem, .array sIdx sElem] := by
    simp only [List.map_cons, List.map_nil, ha, hb, ↓reduceDIte, hA, hB]
  delta checkOpTypingB NodeOp.casesOn; dsimp only; rw [hmap]; dsimp only
  rw [beq_self_eq_true, beq_self_eq_true]; rfl

public theorem checkOpTypingB_of_rawOpArrayOk {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpArrayOk in0 cert children op selfSid) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧
      isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true := by
  let nSorts := (probHdrAt in0).toWire.nSorts.toNat
  have hArrSort {s : Nat} (hs : s < sorts.size)
      (hk4 : (rawSortRec in0 cert nSorts s).kind = 4#32) :
      let sr := rawSortRec in0 cert nSorts s
      ∃ (ha : sr.a.toNat < s) (hb : sr.b.toNat < s),
        sorts[s]'hs = .array (sorts[sr.a.toNat]'(Nat.lt_trans ha hs))
          (sorts[sr.b.toNat]'(Nat.lt_trans hb hs)) := by
    have htag4 : (rawSortPack in0 cert nSorts s >>> 32) = 4#64 := by
      unfold rawSortPack; dsimp only; rw [bv64_pack_hi32]; change BitVec.setWidth 64 _ = _
      rw [hk4]; rfl
    rcases hsorts s hs with ⟨_, _, ha, hb, heq⟩ | ⟨hne4, _⟩
    · exact ⟨ha, hb, heq⟩
    · exact absurd htag4 hne4
  dsimp only [RawOpArrayOk] at hok
  dsimp only [nSorts] at hArrSort
  rcases hok with
    ⟨rfl, arr, idx, rfl, hk4, hidxM, hretM⟩ |
    ⟨rfl, arr, idx, val, rfl, hselfEq, hk4, hidxM, hvalM⟩ |
    ⟨rfl, val, rfl, hk4, hvalM⟩ |
    ⟨rfl, a, b, rfl, habEq, hk4, hretM⟩
  · have harrLt := hchLt arr (List.mem_cons_self ..)
    have hidxLt := hchLt idx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (hnodes arr harrLt).1 with ⟨hsidA, hsortA⟩
    rcases (hnodes idx hidxLt).1 with ⟨hsidI, hsortI⟩
    rcases hArrSort hsidA hk4 with ⟨ha, hb, harrEq⟩
    have hidxEq := hsortI.trans
      (extSortsMatchP_eq_of_matchExact hsorts hsidI (Nat.lt_trans ha hsidA) hidxM)
    have hretEq := extSortsMatchP_eq_of_matchExact hsorts hselfLt (Nat.lt_trans hb hsidA) hretM
    rw [harrEq] at hsortA; rw [hretEq]
    exact ⟨.arraySelect, rfl, rfl, rfl, checkOpTypingB_arraySelect harrLt hidxLt hsortA hidxEq⟩
  · have harrLt := hchLt arr (List.mem_cons_self ..)
    have hidxLt := hchLt idx (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hvalLt := hchLt val
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases (hnodes arr harrLt).1 with ⟨hsidA, hsortA⟩
    rcases (hnodes idx hidxLt).1 with ⟨hsidI, hsortI⟩
    rcases (hnodes val hvalLt).1 with ⟨hsidV, hsortV⟩
    rcases hArrSort hsidA hk4 with ⟨ha, hb, harrEq⟩
    have hidxEq := hsortI.trans
      (extSortsMatchP_eq_of_matchExact hsorts hsidI (Nat.lt_trans ha hsidA) hidxM)
    have hvalEq := hsortV.trans
      (extSortsMatchP_eq_of_matchExact hsorts hsidV (Nat.lt_trans hb hsidA) hvalM)
    have hdEq : sorts[selfSid]'hselfLt = sorts[(rawNodeRec in0 cert arr).sort_id.toNat]'hsidA := by
      simp only [hselfEq]
    rw [harrEq] at hdEq hsortA; rw [hdEq]
    exact ⟨.arrayStore, rfl, rfl, rfl,
      checkOpTypingB_arrayStore harrLt hidxLt hvalLt hsortA hidxEq hvalEq⟩
  · have hvalLt := hchLt val (List.mem_cons_self ..)
    rcases (hnodes val hvalLt).1 with ⟨hsidV, hsortV⟩
    rcases hArrSort hselfLt hk4 with ⟨ha, hb, hselfArr⟩
    have hvalEq := hsortV.trans
      (extSortsMatchP_eq_of_matchExact hsorts hsidV (Nat.lt_trans hb hselfLt) hvalM)
    rw [hselfArr]
    exact ⟨.arrayConst, rfl, rfl, rfl, checkOpTypingB_arrayConst hvalLt hvalEq⟩
  · have haLt := hchLt a (List.mem_cons_self ..)
    have hbLt := hchLt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases (hnodes a haLt).1 with ⟨hsidA, hsortA⟩
    rcases (hnodes b hbLt).1 with ⟨_, hsortB⟩
    rcases hArrSort hsidA hk4 with ⟨ha, hb, haArr⟩
    have hbSortEq : acc[b].sort = acc[a].sort := by rw [hsortB, hsortA]; simp only [habEq]
    have hretEq := extSortsMatchP_eq_of_matchExact hsorts hselfLt (Nat.lt_trans ha hsidA) hretM
    rw [haArr] at hsortA; rw [hretEq]
    exact ⟨.arrayDeqDiff, rfl, rfl, rfl,
      checkOpTypingB_arrayDeqDiff haLt hbLt hsortA (hbSortEq.trans hsortA)⟩

public theorem checkOpTypingB_of_rawOpReal_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {opW : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpRealOk in0 cert children opW
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ op : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat opW.toNat) = some op ∧
      isNonOpNodeTag op = false ∧ isBinderNodeOp op = false ∧
      checkOpTypingB acc op children (sorts[selfSid]'hselfLt) = true := by
  let declSp := rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid
  have hdPack (hne : (declSp >>> 32) ≠ 4#64) := extSortsMatchP_nonArray hsorts hselfLt hne
  have hcPack {c : Nat} (hc : c < acc.size) (hne : (rawNodeSpack in0 cert c >>> 32) ≠ 4#64) :=
    extNodesMatchP_nonArray_spack hsorts hnodes hc hne
  have hcReal {c : Nat} (hc : c < acc.size) (hs : rawNodeSpack in0 cert c = 0x0000000200000000#64) :
      acc[c].sort = .real :=
    (phase1SortPack_eq_real_iff (hcPack hc (nonArr4_of_eq hs (by decide)))).mp hs
  rcases hok with
    ⟨hopEq, c0, hch, hdR, hs0⟩ | ⟨hopEq, c0, hch, hdI, hs0⟩ | ⟨hopEq, c0, hch, hdB, hs0⟩ |
    ⟨hopEq, c0, hch, hdR, hs0⟩ | ⟨hopEq, hlen, hdR, hall⟩ |
    ⟨hopEq, c0, c1, hch, hdR, hs0, hs1⟩ | ⟨hlo, hhi, c0, c1, hch, hdB, hs0, hs1⟩
  · have hc0 := hchLt c0 (by rw [hch]; simp)
    have hd := (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have h0 := (phase1SortPack_eq_int_iff (hcPack hc0 (nonArr4_of_eq hs0 (by decide)))).mp hs0
    rw [hd]; exact ⟨.toReal, by rw [hopEq]; rfl, rfl, rfl, by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      simp only [hch, List.map_cons, List.map_nil, hc0, ↓reduceDIte, h0, beq_self_eq_true]; rfl⟩
  · have hc0 := hchLt c0 (by rw [hch]; simp)
    have hd := (phase1SortPack_eq_int_iff (hdPack (nonArr4_of_eq hdI (by decide)))).mp hdI
    rw [hd]; exact ⟨.toInt, by rw [hopEq]; rfl, rfl, rfl, by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      simp only [hch, List.map_cons, List.map_nil, hc0, ↓reduceDIte, hcReal hc0 hs0,
        beq_self_eq_true]; rfl⟩
  · have hc0 := hchLt c0 (by rw [hch]; simp)
    have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    rw [hd]; exact ⟨.isInt, by rw [hopEq]; rfl, rfl, rfl, by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      simp only [hch, List.map_cons, List.map_nil, hc0, ↓reduceDIte, hcReal hc0 hs0,
        beq_self_eq_true]; rfl⟩
  · have hc0 := hchLt c0 (by rw [hch]; simp)
    have hd := (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    rw [hd]
    have hP : checkOpTypingB acc .realNegOp children .real = true := by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      simp only [hch, List.map_cons, List.map_nil, hc0, ↓reduceDIte, hcReal hc0 hs0,
        beq_self_eq_true]; rfl
    rcases hopEq with h | h | h <;> rw [h]
    · exact ⟨.realNegOp, rfl, rfl, rfl, hP⟩
    · exact ⟨.realAbs, rfl, rfl, rfl, hP⟩
    · exact ⟨.realDivByZero, rfl, rfl, rfl, hP⟩
  · have hd := (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    have hallR : allEqSort .real
        (children.map fun c => if h : c < acc.size then acc[c].sort else .bool) = true := by
      rw [allEqSort_eq_true_iff]; intro s hs; rw [List.mem_map] at hs
      rcases hs with ⟨c, hcM, rfl⟩; have hcLt := hchLt c hcM; simp only [hcLt, ↓reduceDIte]
      exact hcReal hcLt (hall c hcM)
    rw [hd]
    have hP : checkOpTypingB acc .realAdd children .real = true := by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      rw [decide_eq_true hlen, hallR, beq_self_eq_true]; rfl
    rcases hopEq with h | h <;> rw [h]
    · exact ⟨.realAdd, rfl, rfl, rfl, hP⟩
    · exact ⟨.realMul, rfl, rfl, rfl, hP⟩
  · have hc0 := hchLt c0 (by rw [hch]; simp); have hc1 := hchLt c1 (by rw [hch]; simp)
    have hd := (phase1SortPack_eq_real_iff (hdPack (nonArr4_of_eq hdR (by decide)))).mp hdR
    rw [hd]
    have hP : checkOpTypingB acc .realSub children .real = true := by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      simp only [hch, List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte,
        hcReal hc0 hs0, hcReal hc1 hs1, beq_self_eq_true]; rfl
    rcases hopEq with h | h | h <;> rw [h]
    · exact ⟨.realSub, rfl, rfl, rfl, hP⟩
    · exact ⟨.realDiv, rfl, rfl, rfl, hP⟩
    · exact ⟨.realDivTotal, rfl, rfl, rfl, hP⟩
  · have hc0 := hchLt c0 (by rw [hch]; simp); have hc1 := hchLt c1 (by rw [hch]; simp)
    have hd := (phase1SortPack_eq_bool_iff (hdPack (nonArr4_of_eq hdB (by decide)))).mp hdB
    rw [hd]
    have hP : checkOpTypingB acc .realLe children .bool = true := by
      delta checkOpTypingB NodeOp.casesOn; dsimp only
      simp only [hch, List.map_cons, List.map_nil, hc0, hc1, ↓reduceDIte,
        hcReal hc0 hs0, hcReal hc1 hs1, beq_self_eq_true]; rfl
    rcases nat_cases_3A_3D hlo hhi with h | h | h | h <;> rw [h]
    · exact ⟨.realLe, rfl, rfl, rfl, hP⟩
    · exact ⟨.realLt, rfl, rfl, rfl, hP⟩
    · exact ⟨.realGe, rfl, rfl, rfl, hP⟩
    · exact ⟨.realGt, rfl, rfl, rfl, hP⟩

public theorem checkOpTypingB_of_rawOpInt_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpIntOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true :=
  checkOpTypingB_of_rawOpInt_gen (extSortsMatchP_nonArray hsorts hselfLt) hchLt
    (fun _ hc => extNodesMatchP_nonArray_spack hsorts hnodes hc) hok

public theorem checkOpTypingB_of_rawOpBvSimple_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpBvSimpleOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true :=
  checkOpTypingB_of_rawOpBvSimple_gen (extSortsMatchP_nonArray hsorts hselfLt) hchLt
    (fun _ hc => extNodesMatchP_nonArray_spack hsorts hnodes hc) hok

public theorem checkOpTypingB_of_rawOpBvIdx_ext {in0 cert : List UInt8}
    {sorts : Array SmtSort} {acc : Array ValidNodeInfo}
    {children : List Nat} {op : BitVec 32} {selfSid : Nat} (hselfLt : selfSid < sorts.size)
    (hsorts : ExtSortsMatchP in0 cert sorts)
    (hnodes : ExtNodesMatchP in0 cert sorts acc)
    (hchLt : ∀ c ∈ children, c < acc.size)
    (hok : RawOpBvIdxOk in0 cert children op
      (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selfSid)) :
    ∃ nodeOp : NodeOp,
      NodeOp.ofUInt16? (UInt16.ofNat op.toNat) = some nodeOp ∧
      isNonOpNodeTag nodeOp = false ∧ isBinderNodeOp nodeOp = false ∧
      checkOpTypingB acc nodeOp children (sorts[selfSid]'hselfLt) = true :=
  checkOpTypingB_of_rawOpBvIdx_gen (extSortsMatchP_nonArray hsorts hselfLt) hchLt
    (fun _ hc => extNodesMatchP_nonArray_spack hsorts hnodes hc)
    (fun c hc => (hnodes c hc).2.1) (fun c hc => (hnodes c hc).2.2.1) hok

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
