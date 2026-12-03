/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_cone_refute_kitten
public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_fill_gate_lits
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_init
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_clause
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_solve
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.KittenBridge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `cec_cone_refute_kitten` (`Cec.Proofs.ConeSat.cec_cone_refute_kitten`)

Proves `cec_cone_refute_kitten_wp` (`Γ`-parametric `Func.wp` soundness for
`cec_cone_refute_kitten`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap Std.Sat
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Pure BitVec & List Helpers -/

private theorem bv32_ushr1_div2 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem bv32_xor1_eq_ofNat {loc : Nat} (hloc : loc < 2 ^ 32) :
    BitVec.ofNat 32 loc ^^^ 1#32 = BitVec.ofNat 32 (loc ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : loc ^^^ 1 < 2 ^ 32 := Nat.xor_lt_two_pow hloc (by decide)
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hloc, Nat.mod_eq_of_lt hx]

private theorem nat_xor1_xor1 (x : Nat) : (x ^^^ 1) ^^^ 1 = x := by
  rw [Nat.xor_assoc, show (1 : Nat) ^^^ 1 = 0 by decide, Nat.xor_zero]

private theorem bv32_shl1_or_and1_raw {n2l : List (BitVec 32)} {l : UInt32}
    (hl : l.toNat / 2 < n2l.length) :
    (n2l[l.toNat / 2]'hl <<< 1) ||| (l.toBitVec &&& 1#32) =
      BitVec.ofNat 32 (mapLocalLit n2l l).toNat := by
  have hget : n2l[l.toNat / 2]?.getD cecNone32 = n2l[l.toNat / 2]'hl := by
    simp [List.getElem?_eq_getElem hl]
  unfold mapLocalLit
  simp only [hget]
  apply BitVec.eq_of_toNat_eq
  change ((n2l[l.toNat / 2]'hl <<< 1) |||
      (l.toBitVec &&& 1#32)).toNat =
    ((UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat) % 2 ^ 32
  have hlt : (UInt32.ofBitVec (n2l[l.toNat / 2]'hl) <<< 1 ||| l &&& 1).toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private theorem bv32_xor_rhs_and1 {tl : Nat} (htl : tl < 2 ^ 32) (rhs : UInt32) :
    BitVec.ofNat 32 tl ^^^ (rhs.toBitVec &&& 1#32) =
      BitVec.ofNat 32 (tl ^^^ (rhs.toNat % 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hand : (rhs.toBitVec &&& 1#32).toNat = rhs.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
    rfl
  have hx : tl ^^^ (rhs.toNat % 2) < 2 ^ 32 :=
    Nat.xor_lt_two_pow htl (by omega : rhs.toNat % 2 < 2 ^ 32)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hand,
    Nat.mod_eq_of_lt htl, Nat.mod_eq_of_lt hx]

private theorem list_set4_0 (xs : List (BitVec 32)) (h : xs.length = 4) (a : BitVec 32) :
    xs.set 0 a = [a, xs[1]?.getD 0#32, xs[2]?.getD 0#32, xs[3]?.getD 0#32] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h ⊢

private theorem list_set4_1 (xs : List (BitVec 32)) (h : xs.length = 4) (b : BitVec 32) :
    xs.set 1 b = [xs[0]?.getD 0#32, b, xs[2]?.getD 0#32, xs[3]?.getD 0#32] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h ⊢

/-! ## Kitten Workspace Splitting & Clause Membership Helpers -/

private theorem nat_two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v) % 2 = 0 by omega, show (2 * v + 1) % 2 = 1 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

private theorem nat_two_mul_add_one_xor_one (v : Nat) : (2 * v + 1) ^^^ 1 = 2 * v := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v + 1) % 2 = 1 by omega, show (2 * v) % 2 = 0 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

private theorem coneGate_cl_mem {newW : List (BitVec 64)} {n2l cone : List (BitVec 32)}
    {lhs rhs : UInt32} {nCone i : Nat} (hi : i < nCone)
    {cl : CNF.Clause Nat}
    (hcl :
      let nd := (cone[i]?.getD 0#32).toNat
      let (l0, l1) := decodeGate64 (newW[nd]?.getD 0#64)
      let oLoc := ((n2l[nd]?.getD 0#32).toNat) * 2
      let aLoc := (mapLocalLit n2l l0).toNat
      let bLoc := (mapLocalLit n2l l1).toNat
      cl ∈ andGateClauses1 oLoc aLoc bLoc) :
    cl ∈ coneCnfClauses1 newW n2l cone lhs rhs nCone := by
  unfold coneCnfClauses1
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hcl⟩)

private theorem coneTarget_cl_mem {newW : List (BitVec 64)} {n2l cone : List (BitVec 32)}
    {lhs rhs : UInt32} {nCone : Nat} {cl : CNF.Clause Nat}
    (hcl : cl ∈ targetClauses1 (mapLocalLit n2l lhs).toNat (mapLocalLit n2l rhs).toNat rhs.toNat) :
    cl ∈ coneCnfClauses1 newW n2l cone lhs rhs nCone := by
  unfold coneCnfClauses1
  exact List.mem_append_right _ hcl

/-! ## Modular C0 Step Wrappers (`kitten_add_clause`, `kitten_solve`, `init_hwm`) -/

private theorem repack_add_pre (C L A E R1 G R2 Sc R3 R : Mem 64 → Prop) (m : Mem 64)
    (hm : (C ⋆ L ⋆ A ⋆ E ⋆ (R1 ⋆ G ⋆ R2 ⋆ Sc ⋆ R3) ⋆ R) m) :
    (E ⋆ G ⋆ Sc ⋆ L ⋆ ((R1 ⋆ R2 ⋆ R3) ⋆ (C ⋆ A ⋆ R))) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_add_post (C L A E R1 G R2 Sc R3 R : Mem 64 → Prop) (m : Mem 64)
    (hm : (E ⋆ G ⋆ Sc ⋆ L ⋆ ((R1 ⋆ R2 ⋆ R3) ⋆ (C ⋆ A ⋆ R))) m) :
    (C ⋆ L ⋆ A ⋆ E ⋆ (R1 ⋆ G ⋆ R2 ⋆ Sc ⋆ R3) ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_col_pre (C L A E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (C ⋆ L ⋆ A ⋆ E ⋆ K ⋆ R) m) :
    (A ⋆ E ⋆ K ⋆ (C ⋆ L ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_col_post (C L Sub R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Sub ⋆ (C ⋆ L ⋆ R)) m) :
    (C ⋆ L ⋆ Sub ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_solve_pre (C L A E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (C ⋆ L ⋆ A ⋆ E ⋆ K ⋆ R) m) :
    (E ⋆ K ⋆ (C ⋆ L ⋆ A ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_solve_col_in (C L A E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (E ⋆ K ⋆ (C ⋆ L ⋆ A ⋆ R)) m) :
    (A ⋆ E ⋆ K ⋆ (C ⋆ L ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_hdr_gu_in (Hgu Hrest R1 G R2 Sc R3 C_map : Mem 64 → Prop) (m : Mem 64)
    (hm : ((Hgu ⋆ Hrest) ⋆ (R1 ⋆ G ⋆ R2 ⋆ Sc ⋆ R3) ⋆ C_map) m) :
    (Hgu ⋆ G ⋆ (Hrest ⋆ (R1 ⋆ R2 ⋆ Sc ⋆ R3) ⋆ C_map)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_hdr_gu_out (Hgu Hrest R1 G R2 Sc R3 C_map : Mem 64 → Prop) (m : Mem 64)
    (hm : (Hgu ⋆ G ⋆ (Hrest ⋆ (R1 ⋆ R2 ⋆ Sc ⋆ R3) ⋆ C_map)) m) :
    ((Hgu ⋆ Hrest) ⋆ (R1 ⋆ G ⋆ R2 ⋆ Sc ⋆ R3) ⋆ C_map) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_ctx_sub (C L S R : Mem 64 → Prop) (m : Mem 64)
    (hm : (C ⋆ L ⋆ S ⋆ R) m) :
    (S ⋆ (C ⋆ L ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_work_to_hdr (A E K C L R : Mem 64 → Prop) (m : Mem 64)
    (hm : (A ⋆ E ⋆ K ⋆ (C ⋆ L ⋆ R)) m) :
    (E ⋆ K ⋆ (C ⋆ L ⋆ A ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_ptrs_in (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (E ⋆ K ⋆ (Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Cone ⋆ Lits ⋆ Ext ⋆ R)) m) :
    (Ctx ⋆ (Aig ⋆ N2l ⋆ L2n ⋆ Cone ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_ptrs_out (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Ctx ⋆ (Aig ⋆ N2l ⋆ L2n ⋆ Cone ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R)) m) :
    ((Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Cone) ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_cone_head (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Cone) ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R) m) :
    (Cone ⋆ (Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_to_fill (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (Cone ⋆ (Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R)) m) :
    (Aig ⋆ N2l ⋆ Lits ⋆ (Ctx ⋆ L2n ⋆ Cone ⋆ Ext ⋆ E ⋆ K ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_fill_to_map (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop)
    (m : Mem 64)
    (hm : (Aig ⋆ N2l ⋆ Lits ⋆ (Ctx ⋆ L2n ⋆ Cone ⋆ Ext ⋆ E ⋆ K ⋆ R)) m) :
    ((Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Cone) ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_lits_head (C L Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (C ⋆ L ⋆ Ext ⋆ E ⋆ K ⋆ R) m) :
    (L ⋆ (C ⋆ Ext ⋆ E ⋆ K ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_lits_unhead (C L Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (L ⋆ (C ⋆ Ext ⋆ E ⋆ K ⋆ R)) m) :
    (C ⋆ L ⋆ Ext ⋆ E ⋆ K ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_n2l_head (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : ((Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Cone) ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R) m) :
    (N2l ⋆ (Ctx ⋆ Aig ⋆ L2n ⋆ Cone ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R)) m :=
  sep_cast hm (by ac_rfl)

private theorem repack_n2l_unhead (Ctx Aig N2l L2n Cone Lits Ext E K R : Mem 64 → Prop) (m : Mem 64)
    (hm : (N2l ⋆ (Ctx ⋆ (Aig ⋆ (L2n ⋆ (Cone ⋆ (Lits ⋆ (Ext ⋆ (E ⋆ (K ⋆ R))))))))) m) :
    ((Ctx ⋆ Aig ⋆ N2l ⋆ L2n ⋆ Cone) ⋆ Lits ⋆ Ext ⋆ E ⋆ K ⋆ R) m :=
  sep_cast hm (by ac_rfl)

private theorem wp_kittenAddClauseStep {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec)
    (cxPtr kh subWork : BitVec 64) (subAvail maxV : Nat)
    (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone xs : List (BitVec 32))
    (h : FullHdr) (ext : List (BitVec 64)) (gu scr : List (BitVec 32))
    (P : (Nat → Bool) → Prop) (R : Mem 64 → Prop) (m : Mem 64)
    (nv sz : BitVec 32)
    (hmin : cecKittenMinAvailNat ≤ subAvail)
    (hhp : kh = subWork + 2304#64)
    (hbound : subWork.toNat + subAvail < 2 ^ 64)
    (hext : ext.length = 288)
    (hs_sw : s.sub_work = subWork)
    (hs_av : s.work_end.toNat - s.sub_work.toNat = subAvail)
    (hs_kok : s.kitten_ok ≠ 0#32)
    (hs_kh : s.kissat_hdr = kh)
    (hs_mv : s.kitten_max_v.toNat = maxV)
    (hLive : KittenLive P h kh (subAvail - 2304) maxV nv.toNat gu scr)
    (hxs_len : xs.length = 4)
    (hsz_le : sz.toNat ≤ 4)
    (hlits_bd : ∀ j < sz.toNat, (xs[j]?.getD 0#32).toNat < 2 * nv.toNat)
    (hent : kittenSemEntails P ((xs.take sz.toNat).map BitVec.toNat))
    (hm : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
      array64 subWork ext ⋆ Eq (h.At kh) ⋆
      kittenWorkMem h kh (subAvail - 2304) gu scr ⋆ R) m)
    (k : Tup Val [Ty.bool] → Expr Val Cont [Ty.bool])
    (hk : ∀ (ok : Bool) (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenLive P h kh (subAvail - 2304) maxV nv.toNat gu' scr' →
      (ok = true →
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
          array64 subWork ext ⋆ Eq (h.At kh) ⋆
          kittenWorkMem h kh (subAvail - 2304) gu' scr' ⋆ R) m' →
        wp Γ Q X (k (true, ())) m') ∧
      (ok = false →
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
          cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
            (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
        wp Γ Q X (k (false, ())) m')) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
        (Arg.var kh, Arg.var s.lits_buf, Arg.var sz, ()) k) m := by
  c0_call hAddClause
  let R_work_regs : Mem 64 → Prop :=
    region (kh + 1152#64) (h.glue_used.toNat - (kh.toNat + 1152)) ⋆
    region (h.glue_used + 256#64) (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) ⋆
    region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
      ((kh.toNat + (subAvail - 2304)) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat))
  let R_outer : Mem 64 → Prop :=
    coneMapMem cxPtr s newW n2l l2n cone ⋆ array64 subWork ext ⋆ R
  let R_ac : Mem 64 → Prop := R_work_regs ⋆ R_outer
  have hm_pre : (Eq (h.At kh) ⋆ array (t := i32) h.glue_used gu ⋆
      array (t := i32) h.scratch_buf scr ⋆ array (t := i32) s.lits_buf xs ⋆ R_ac) m := by
    dsimp only [R_ac, R_work_regs, R_outer]
    unfold kittenWorkMem at hm
    exact repack_add_pre _ _ _ (Eq (h.At kh)) _ _ _ _ _ R m hm
  refine ⟨h, subAvail - 2304, maxV, nv.toNat, P, gu, scr, xs, R_ac, hLive,
    by omega, by omega, hlits_bd, hent, hm_pre, ?_⟩
  intro ok gu' scr' m' hLive' _ hm'
  have hm'_wk : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
      array64 subWork ext ⋆ Eq (h.At kh) ⋆
      kittenWorkMem h kh (subAvail - 2304) gu' scr' ⋆ R) m' := by
    dsimp only [R_ac, R_work_regs, R_outer] at hm'
    unfold kittenWorkMem
    exact repack_add_post _ _ _ (Eq (h.At kh)) _ _ _ _ _ R m' hm'
  cases ok
  · have hm'_col : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' := by
      have hm_ord : (array64 subWork ext ⋆ Eq (h.At kh) ⋆
          kittenWorkMem h kh (subAvail - 2304) gu' scr' ⋆
          (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆ R)) m' :=
        repack_col_pre _ _ _ (Eq (h.At kh)) _ R m' hm'_wk
      have hm_cec := cecKittenMem_collapse_work hmin hhp hbound hext
        hLive'.hdrOk hLive'.gu_len hLive'.scr_len hm_ord
      have hkok_t : (s.kitten_ok != 0#32) = true := by simp [hs_kok]
      unfold cecSubWorkMem
      rw [hs_av, hs_sw, hkok_t, hs_kh, hs_mv]
      simp only [↓reduceIte]
      exact repack_col_post _ _ _ R m' hm_cec
    exact (hk false gu' scr' m' hLive').2 rfl hm'_col
  · exact (hk true gu' scr' m' hLive').1 rfl hm'_wk

private theorem wp_kittenSolveStep {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hSolve : Γ.Has "kitten_solve" kittenSolveSpec)
    (cxPtr kh subWork : BitVec 64) (subAvail maxV : Nat)
    (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone xs : List (BitVec 32))
    (lhs rhs : UInt32) (nCone nv : Nat) (tickLim : BitVec 64)
    (hinv : ConeAssignedInv s newW n2l l2n cone lhs rhs nCone nv)
    (hnv_bd : nv < 0x80000000)
    (h : FullHdr) (ext : List (BitVec 64)) (gu scr : List (BitVec 32))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hmin : cecKittenMinAvailNat ≤ subAvail)
    (hhp : kh = subWork + 2304#64)
    (hbound : subWork.toNat + subAvail < 2 ^ 64)
    (hext : ext.length = 288)
    (hs_sw : s.sub_work = subWork)
    (hs_av : s.work_end.toNat - s.sub_work.toNat = subAvail)
    (hs_kok : s.kitten_ok ≠ 0#32)
    (hs_kh : s.kissat_hdr = kh)
    (hs_mv : s.kitten_max_v.toNat = maxV)
    (hxs_len : xs.length = 4)
    (hLive : KittenLive (coneKittenPred newW n2l cone lhs rhs nCone)
      h kh (subAvail - 2304) maxV nv gu scr)
    (hm : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
      array64 subWork ext ⋆ Eq (h.At kh) ⋆
      kittenWorkMem h kh (subAvail - 2304) gu scr ⋆ R) m)
    (hQ : ∀ (ok : Bool) (lits' : List (BitVec 32)) (m' : Mem 64),
      lits'.length = 4 →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
      (ok = true → (coneCnf1 newW n2l cone lhs rhs nCone).Unsat) →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "kitten_solve"
        (Arg.var kh, Arg.var tickLim, ())
        (fun r => Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
            args := (Arg.var r.1, Arg.imm (t := i64) 20, ()) }
          (fun p => Expr.ret (rs := [Ty.bool]) (Arg.var (t := Ty.bool) p.1, ())))) m := by
  c0_call hSolve
  let R_slv : Mem 64 → Prop :=
    coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
    array64 subWork ext ⋆ R
  have hm_pre : (Eq (h.At kh) ⋆ kittenWorkMem h kh (subAvail - 2304) gu scr ⋆ R_slv) m := by
    dsimp only [R_slv]
    exact repack_solve_pre _ _ _ (Eq (h.At kh)) _ R m hm
  refine ⟨h, subAvail - 2304, maxV, nv, coneKittenPred newW n2l cone lhs rhs nCone,
    gu, scr, R_slv, hLive, hm_pre, ?_⟩
  intro r0 fuel' scr' m' h' hkh' hscr' _ _ hno _ hm'
  have hm'_col : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' := by
    dsimp only [R_slv] at hm'
    have hm_ord : (array64 subWork ext ⋆ Eq (h'.At kh) ⋆
        kittenWorkMem h' kh (subAvail - 2304) gu scr' ⋆
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆ R)) m' :=
      repack_solve_col_in _ _ _ (Eq (h'.At kh)) _ R m' hm'
    have hm_cec := cecKittenMem_collapse_work hmin hhp hbound hext hkh'
      hLive.gu_len hscr' hm_ord
    have hkok_t : (s.kitten_ok != 0#32) = true := by simp [hs_kok]
    unfold cecSubWorkMem
    rw [hs_av, hs_sw, hkok_t, hs_kh, hs_mv]
    simp only [↓reduceIte]
    exact repack_col_post _ _ _ R m' hm_cec
  dsimp only
  change wp Γ Q X
    (Expr.let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var (r0, ()).1, Arg.imm (t := i64) 20, ()))
      (fun p => Expr.ret (rs := [Ty.bool]) (Arg.var (t := Ty.bool) p.1, ()))) m'
  apply C0HeadStep.head_wp_cmp_eq rfl rfl
  apply C0HeadStep.head_wp_ret rfl
  refine hQ (r0 == 20#64) xs m' hxs_len hm'_col ?_
  intro hbeq
  have hr20 : r0 = 20#64 := eq_of_beq hbeq
  exact coneKittenPred_unsat hinv hnv_bd hinv.2.2.1 (hno hr20)

private theorem wp_initFuelHdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (kh : BitVec 64) (h : FullHdr) (R_tail : Mem 64 → Prop) (m : Mem 64)
    (hm_ctx : (Eq (h.At kh) ⋆ R_tail) m)
    (k : Expr Val Cont rs)
    (hk : ∀ (h1 : FullHdr) m', h1 = h.set_fuel 1000000#64 →
      (Eq (h1.At kh) ⋆ R_tail) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kh, Arg.imm (t := i64) 168, ()) }
        fun p_fuel =>
          Expr.store (t := i64) (Arg.imm (t := i64) 1000000) (Arg.var p_fuel.1) k) m := by
  sym =>
    fsteps
    tactic =>
      exact hk (h.set_fuel 1000000#64) _ rfl (by assumption)

private theorem wp_initGlueUsedHwm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (kh : BitVec 64) (h : FullHdr)
    (gu : List (BitVec 32)) (R_tail : Mem 64 → Prop) (m : Mem 64)
    (hgu_len : gu.length = 64)
    (hm_ctx : (bytes (kh + 432#64) (Int.toBytes 8 h.glue_used.toInt) ⋆
      array (t := i32) h.glue_used gu ⋆ R_tail) m)
    (k : Expr Val Cont rs)
    (hk : ∀ m',
      (bytes (kh + 432#64) (Int.toBytes 8 h.glue_used.toInt) ⋆
        array (t := i32) h.glue_used (gu.set 33 0xFFFFFFFF#32) ⋆ R_tail) m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (Expr.load i64 (Arg.var (kh + 432#64, ()).fst) fun ld_1 =>
        Expr.let_
          { sig := [i32], code := OpCode.sext 32 64,
            args := (Arg.imm (t := i32) 33, ()) }
          fun p_9 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_9.1, Arg.imm (t := i64) 4, ()) }
            fun p_10 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld_1, Arg.var p_10.1, ()) }
              fun p_11 =>
              Expr.store (t := i32) (Arg.imm (t := i32) 4294967295) (Arg.var p_11.1) k) m := by
  sym =>
    fsteps
    tactic =>
      rename_i m_ret gu' hgu' _ hm'
      rw [hgu'] at hm'
      exact hk m_ret (sep_cast hm' (by ac_rfl))

private theorem wp_refute_kitten_clauses {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec)
    (cxPtr kh subWork : BitVec 64) (subAvail maxV : Nat) (s : CecCtxState)
    (newW : List (BitVec 64)) (n2l l2n cone lits_f : List (BitVec 32))
    (h : FullHdr) (ext : List (BitVec 64)) (gu_l scr_l : List (BitVec 32))
    (lhs rhs : UInt32) (nCone : Nat) (R : Mem 64 → Prop)
    (m_f : Mem 64) (nv : BitVec 32)
    (oLoc aLoc bLoc : Nat) (l3 aLocBv bLocBv : BitVec 32)
    (hnv_bd : nv.toNat < 0x80000000)
    (hmin : cecKittenMinAvailNat ≤ subAvail)
    (hhp : kh = subWork + 2304#64)
    (hbound : subWork.toNat + subAvail < 2 ^ 64)
    (hext : ext.length = 288)
    (hs_sw : s.sub_work = subWork)
    (hs_av : s.work_end.toNat - s.sub_work.toNat = subAvail)
    (hs_kok : s.kitten_ok ≠ 0#32)
    (hs_kh : s.kissat_hdr = kh) (hs_mv : s.kitten_max_v.toNat = maxV)
    (hLive_l : KittenLive (coneKittenPred newW n2l cone lhs rhs nCone)
      h kh (subAvail - 2304) maxV nv.toNat gu_l scr_l)
    (hlits_f_eq : lits_f =
      [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 aLoc, BitVec.ofNat 32 bLoc, l3])
    (ha_bv : aLocBv = BitVec.ofNat 32 aLoc) (hb_bv : bLocBv = BitVec.ofNat 32 bLoc)
    (ho_bd : oLoc < 2 * nv.toNat) (ho_xor_bd : oLoc ^^^ 1 < 2 * nv.toNat)
    (ha_bd : aLoc < 2 * nv.toNat) (ha_xor_bd : aLoc ^^^ 1 < 2 * nv.toNat)
    (hb_bd : bLoc < 2 * nv.toNat) (hb_xor_bd : bLoc ^^^ 1 < 2 * nv.toNat)
    (h_cl_mem : ∀ cl ∈ andGateClauses1 oLoc aLoc bLoc,
      cl ∈ coneCnfClauses1 newW n2l cone lhs rhs nCone)
    (hm_f_w : (coneMapMem cxPtr s newW n2l l2n cone ⋆
      array (t := i32) s.lits_buf lits_f ⋆ array64 subWork ext ⋆
      Eq (h.At kh) ⋆ kittenWorkMem h kh (subAvail - 2304) gu_l scr_l ⋆ R) m_f)
    (k_next : Expr Val Cont [Ty.bool])
    (hk_next : ∀ gu3' scr3' (lits_f3 : List (BitVec 32)) m3',
      lits_f3.length = 4 →
      KittenLive (coneKittenPred newW n2l cone lhs rhs nCone)
        h kh (subAvail - 2304) maxV nv.toNat gu3' scr3' →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits_f3 ⋆
        array64 subWork ext ⋆ Eq (h.At kh) ⋆
        kittenWorkMem h kh (subAvail - 2304) gu3' scr3' ⋆ R) m3' →
      wp Γ Q X k_next m3')
    (hQ : ∀ (ok : Bool) (lits' : List (BitVec 32)) (m' : Mem 64),
      lits'.length = 4 →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
      (ok = true → (coneCnf1 newW n2l cone lhs rhs nCone).Unsat) →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
        (Arg.var kh, Arg.var s.lits_buf, Arg.imm (t := i32) 2, ()) fun p =>
        Expr.jnz (Arg.var p.1)
          (Expr.let_
            { sig := [i32], code := OpCode.sext 32 64,
              args := (Arg.imm (t := i32) 1, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p.1, Arg.imm (t := i64) 4, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var s.lits_buf, Arg.var p.1, ()) } fun p =>
          Expr.store (t := i32) (Arg.var bLocBv) (Arg.var p.1)
          (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
            (Arg.var kh, Arg.var s.lits_buf, Arg.imm (t := i32) 2, ()) fun p =>
            Expr.jnz (Arg.var p.1)
              (Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm (t := i32) 0, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.1, Arg.imm (t := i64) 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var s.lits_buf, Arg.var p.1, ()) } fun p =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm (t := i32) 0, ()) } fun p_19 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_19.1, Arg.imm (t := i64) 4, ()) } fun p_20 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var s.lits_buf, Arg.var p_20.1, ()) } fun p_21 =>
              Expr.load i32 (Arg.var p_21.1) fun ld_9 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.xor i32,
                  args := (Arg.var ld_9, Arg.imm (t := i32) 1, ()) } fun p_22 =>
              Expr.store (t := i32) (Arg.var p_22.1) (Arg.var p.1)
              (Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm (t := i32) 1, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.1, Arg.imm (t := i64) 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var s.lits_buf, Arg.var p.1, ()) } fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.xor i32,
                  args := (Arg.var aLocBv, Arg.imm (t := i32) 1, ()) } fun p_23 =>
              Expr.store (t := i32) (Arg.var p_23.1) (Arg.var p.1)
              (Expr.let_
                { sig := [i32], code := OpCode.sext 32 64,
                  args := (Arg.imm (t := i32) 2, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p.1, Arg.imm (t := i64) 4, ()) } fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var s.lits_buf, Arg.var p.1, ()) } fun p =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.xor i32,
                  args := (Arg.var bLocBv, Arg.imm (t := i32) 1, ()) } fun p_24 =>
              Expr.store (t := i32) (Arg.var p_24.1) (Arg.var p.1)
              (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
                (Arg.var kh, Arg.var s.lits_buf, Arg.imm (t := i32) 3, ()) fun p =>
                Expr.jnz (Arg.var p.1) k_next
                  (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ()))))))
              (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ()))))
          (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ()))) m_f := by
  subst hlits_f_eq ha_bv hb_bv
  have ho_lt : oLoc < 2 ^ 32 := by omega
  have ha_lt : aLoc < 2 ^ 32 := by omega
  have hb_lt : bLoc < 2 ^ 32 := by omega
  have hox_lt : oLoc ^^^ 1 < 2 ^ 32 := by omega
  have hax_lt : aLoc ^^^ 1 < 2 ^ 32 := by omega
  have hbx_lt : bLoc ^^^ 1 < 2 ^ 32 := by omega
  let P := coneKittenPred newW n2l cone lhs rhs nCone
  let lits_f : List (BitVec 32) :=
    [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 aLoc, BitVec.ofNat 32 bLoc, l3]
  have hlits_f_len : lits_f.length = 4 := rfl
  have h_ent1 : kittenSemEntails P ((lits_f.take 2).map BitVec.toNat) := by
    apply kittenSemEntails_of_mem_coneCnfClauses1
    have hcl : CNF.Clause.ofLiterals ([oLoc ^^^ 1, aLoc].map dimacsLitOf0) ∈
        andGateClauses1 oLoc aLoc bLoc := by simp [andGateClauses1]
    rw [show ((lits_f.take 2).map BitVec.toNat) = [oLoc ^^^ 1, aLoc] by
      simp [lits_f, BitVec.toNat_ofNat]]
    exact h_cl_mem _ hcl
  have hbd1 : ∀ j < 2, (lits_f[j]?.getD 0#32).toNat < 2 * nv.toNat := by
    intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · simp only [lits_f, List.getElem?_cons_zero, Option.getD_some, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hox_lt]; exact ho_xor_bd
    · simp only [lits_f, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]; exact ha_bd
  refine wp_kittenAddClauseStep hAddClause cxPtr kh subWork subAvail
    maxV s newW n2l l2n cone lits_f h ext gu_l scr_l P R
    m_f nv 2#32 hmin hhp hbound hext hs_sw hs_av hs_kok hs_kh hs_mv hLive_l
    hlits_f_len (by decide) hbd1 h_ent1 hm_f_w _ ?_
  intro ok1 gu1' scr1' m1' hLive1'
  refine ⟨fun _ hm1' => ?_, fun _ hm1'_ret => ?_⟩
  · apply C0HeadStep.head_wp_jnz rfl
    · intro _
      let lits_f2 : List (BitVec 32) :=
        [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 bLoc, BitVec.ofNat 32 bLoc, l3]
      have hlits_f2_len : lits_f2.length = 4 := rfl
      let R_f2 : Mem 64 → Prop :=
        coneMapMem cxPtr s newW n2l l2n cone ⋆ array64 subWork ext ⋆ Eq (h.At kh) ⋆
        kittenWorkMem h kh (subAvail - 2304) gu1' scr1' ⋆ R
      have hm1'_arr : (array (t := i32) s.lits_buf lits_f ⋆ R_f2) m1' :=
        repack_lits_head _ _ _ (Eq (h.At kh)) _ R m1' hm1'
      dsimp only [lits_f] at hm1'_arr
      clear hm1'
      sym =>
        fsteps
        tactic =>
          rename_i hm1''
          have hm1''_w : (coneMapMem cxPtr s newW n2l l2n cone ⋆
              array (t := i32) s.lits_buf lits_f2 ⋆
              array64 subWork ext ⋆ Eq (h.At kh) ⋆
              kittenWorkMem h kh (subAvail - 2304) gu1' scr1' ⋆ R) _ :=
            repack_lits_unhead _ _ _ (Eq (h.At kh)) _ R _ hm1''
          clear hm1'_arr
          have h_ent2 : kittenSemEntails P ((lits_f2.take 2).map BitVec.toNat) := by
            apply kittenSemEntails_of_mem_coneCnfClauses1
            have hcl : CNF.Clause.ofLiterals ([oLoc ^^^ 1, bLoc].map dimacsLitOf0) ∈
                andGateClauses1 oLoc aLoc bLoc := by simp [andGateClauses1]
            rw [show ((lits_f2.take 2).map BitVec.toNat) = [oLoc ^^^ 1, bLoc] by
              simp [lits_f2, BitVec.toNat_ofNat]]
            exact h_cl_mem _ hcl
          have hbd2 : ∀ j < 2, (lits_f2[j]?.getD 0#32).toNat < 2 * nv.toNat := by
            intro j hj
            rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
            · simp only [lits_f2, List.getElem?_cons_zero, Option.getD_some, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hox_lt]; exact ho_xor_bd
            · simp only [lits_f2, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb_lt]; exact hb_bd
          refine wp_kittenAddClauseStep hAddClause cxPtr kh subWork subAvail
            maxV s newW n2l l2n cone lits_f2 h ext gu1' scr1' P R _ nv 2#32
            hmin hhp hbound hext hs_sw hs_av hs_kok hs_kh hs_mv hLive1'
            hlits_f2_len (by decide) hbd2 h_ent2 hm1''_w _ ?_
          intro ok2 gu2' scr2' m2' hLive2'
          refine ⟨fun _ hm2' => ?_, fun _ hm2'_ret => ?_⟩
          · apply C0HeadStep.head_wp_jnz rfl
            · intro _
              let lits_f3 : List (BitVec 32) :=
                [BitVec.ofNat 32 oLoc, BitVec.ofNat 32 (aLoc ^^^ 1),
                  BitVec.ofNat 32 (bLoc ^^^ 1), l3]
              have hlits_f3_len : lits_f3.length = 4 := rfl
              let R_f3 : Mem 64 → Prop :=
                coneMapMem cxPtr s newW n2l l2n cone ⋆ array64 subWork ext ⋆
                Eq (h.At kh) ⋆ kittenWorkMem h kh (subAvail - 2304) gu2' scr2' ⋆ R
              have hm2'_arr : (array (t := i32) s.lits_buf lits_f2 ⋆ R_f3) m2' :=
                repack_lits_head _ _ _ (Eq (h.At kh)) _ R m2' hm2'
              dsimp only [lits_f2] at hm2'_arr
              clear hm2'
              sym =>
                fsteps
                tactic =>
                  rename_i hm2''
                  rw [bv32_xor1_eq_ofNat (by omega), nat_xor1_xor1,
                    bv32_xor1_eq_ofNat (by omega), bv32_xor1_eq_ofNat (by omega)] at hm2''
                  have hm2''_w : (coneMapMem cxPtr s newW n2l l2n cone ⋆
                      array (t := i32) s.lits_buf lits_f3 ⋆
                      array64 subWork ext ⋆ Eq (h.At kh) ⋆
                      kittenWorkMem h kh (subAvail - 2304) gu2' scr2' ⋆ R) _ :=
                    repack_lits_unhead _ _ _ (Eq (h.At kh)) _ R _ hm2''
                  clear hm2'_arr
                  have h_ent3 : kittenSemEntails P ((lits_f3.take 3).map BitVec.toNat) := by
                    apply kittenSemEntails_of_mem_coneCnfClauses1
                    have hcl : CNF.Clause.ofLiterals
                        ([oLoc, aLoc ^^^ 1, bLoc ^^^ 1].map dimacsLitOf0) ∈
                        andGateClauses1 oLoc aLoc bLoc := by simp [andGateClauses1]
                    rw [show ((lits_f3.take 3).map BitVec.toNat) =
                        [oLoc, aLoc ^^^ 1, bLoc ^^^ 1] by
                      simp [lits_f3, BitVec.toNat_ofNat]]
                    exact h_cl_mem _ hcl
                  have hbd3 : ∀ j < 3, (lits_f3[j]?.getD 0#32).toNat < 2 * nv.toNat := by
                    intro j hj
                    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
                    · simp only [lits_f3, List.getElem?_cons_zero, Option.getD_some,
                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]; exact ho_bd
                    · simp only [lits_f3, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hax_lt]
                      exact ha_xor_bd
                    · simp only [lits_f3, List.getElem?_cons_succ, List.getElem?_cons_zero,
                        Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbx_lt]
                      exact hb_xor_bd
                  refine wp_kittenAddClauseStep hAddClause cxPtr kh subWork subAvail
                    maxV s newW n2l l2n cone lits_f3 h ext gu2' scr2' P R _ nv 3#32
                    hmin hhp hbound hext hs_sw hs_av hs_kok hs_kh hs_mv hLive2'
                    hlits_f3_len (by decide) hbd3 h_ent3 hm2''_w _ ?_
                  intro ok3 gu3' scr3' m3' hLive3'
                  refine ⟨fun _ hm3' => ?_, fun _ hm3'_ret => ?_⟩
                  · apply C0HeadStep.head_wp_jnz rfl
                    · intro _
                      exact hk_next gu3' scr3' lits_f3 m3' hlits_f3_len hLive3' hm3'
                    · intro h0; exact False.elim (Bool.false_ne_true h0.symm)
                  · apply C0HeadStep.head_wp_jnz rfl
                    · intro h0; exact absurd h0 Bool.false_ne_true
                    · intro _
                      apply C0HeadStep.head_wp_ret rfl
                      exact hQ false lits_f3 m3' hlits_f3_len hm3'_ret
                        (fun h => False.elim (Bool.noConfusion h))
            · intro h0; exact False.elim (Bool.false_ne_true h0.symm)
          · apply C0HeadStep.head_wp_jnz rfl
            · intro h0; exact absurd h0 Bool.false_ne_true
            · intro _
              apply C0HeadStep.head_wp_ret rfl
              exact hQ false lits_f2 m2' hlits_f2_len hm2'_ret
                (fun h => False.elim (Bool.noConfusion h))
    · intro h0; exact False.elim (Bool.false_ne_true h0.symm)
  · apply C0HeadStep.head_wp_jnz rfl
    · intro h0; exact absurd h0 Bool.false_ne_true
    · intro _
      apply C0HeadStep.head_wp_ret rfl
      exact hQ false lits_f m1' hlits_f_len hm1'_ret
        (fun h => False.elim (Bool.noConfusion h))

private theorem wp_refute_kitten_target {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec)
    (hSolve : Γ.Has "kitten_solve" kittenSolveSpec)
    (cxPtr kh subWork : BitVec 64) (subAvail maxV : Nat) (s : CecCtxState)
    (newW : List (BitVec 64)) (n2l l2n cone lits_l : List (BitVec 32))
    (h : FullHdr) (ext : List (BitVec 64)) (gu_l scr_l : List (BitVec 32))
    (lhs rhs nCone nv : BitVec 32) (tickLim : BitVec 64) (R : Mem 64 → Prop) (ml : Mem 64)
    (hinv : ConeAssignedInv s newW n2l l2n cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs)
      nCone.toNat nv.toNat)
    (hnv_bd : nv.toNat < 0x80000000)
    (hmin : cecKittenMinAvailNat ≤ subAvail)
    (hhp : kh = subWork + 2304#64)
    (hbound : subWork.toNat + subAvail < 2 ^ 64)
    (hext : ext.length = 288)
    (hs_sw : s.sub_work = subWork)
    (hs_av : s.work_end.toNat - s.sub_work.toNat = subAvail)
    (hs_kok : s.kitten_ok ≠ 0#32)
    (hs_kh : s.kissat_hdr = kh) (hs_mv : s.kitten_max_v.toNat = maxV)
    (hlits_l_len : lits_l.length = 4)
    (hLive_l : KittenLive
      (coneKittenPred newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat)
      h kh (subAvail - 2304) maxV nv.toNat gu_l scr_l)
    (hml_n2l : (array (t := i32) s.node_to_local n2l ⋆
      (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
        array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
        array (t := i32) s.lits_buf lits_l ⋆ array64 subWork ext ⋆
        Eq (h.At kh) ⋆ kittenWorkMem h kh (subAvail - 2304) gu_l scr_l ⋆ R)) ml)
    (hQ : ∀ (ok : Bool) (lits' : List (BitVec 32)) (m' : Mem 64),
      lits'.length = 4 →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
      (ok = true →
        (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.load i32
        (Arg.var (s.node_to_local + BitVec.setWidth 64 (lhs >>> 1) * 4, ()).1)
        fun ld_6 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.shl i32,
          args := (Arg.var ld_6, Arg.imm (t := i32) 1, ()) } fun p_23 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.and i32,
          args := (Arg.var lhs, Arg.imm (t := i32) 1, ()) } fun p_24 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.or i32,
          args := (Arg.var p_23.1, Arg.var p_24.1, ()) } fun p_25 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool,
          args := (Arg.var rhs, Arg.imm (t := i32) 1, ()) } fun p_26 =>
      Expr.jnz (Arg.var p_26.1)
        (Expr.let_
          { sig := [i32], code := OpCode.sext 32 64,
            args := (Arg.imm (t := i32) 0, ()) } fun p_27 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_27.1, Arg.imm (t := i64) 4, ()) } fun p_28 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var s.lits_buf, Arg.var p_28.1, ()) } fun p_29 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.and i32,
            args := (Arg.var rhs, Arg.imm (t := i32) 1, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.xor i32,
            args := (Arg.var p_25.1, Arg.var p.1, ()) } fun p =>
        Expr.store (t := i32) (Arg.var p.1) (Arg.var p_29.1)
        (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
          (Arg.var kh, Arg.var s.lits_buf, Arg.imm (t := i32) 1, ()) fun p =>
          Expr.jnz (Arg.var p.1)
            (Expr.call (as := [i64, i64]) (bs := [i64]) "kitten_solve"
              (Arg.var kh, Arg.var tickLim, ()) fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                  args := (Arg.var p.1, Arg.imm (t := i64) 20, ()) } fun p =>
              Expr.ret (rs := [Ty.bool]) (Arg.var (t := Ty.bool) p.1, ()))
            (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ()))))
        (Expr.let_
          { sig := [i32, i32], code := OpCode.lshr i32,
            args := (Arg.var rhs, Arg.imm (t := i32) 1, ()) } fun p_27 =>
        Expr.let_
          { sig := [i32], code := OpCode.zext 32 64,
            args := (Arg.var p_27.1, ()) } fun p_28 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_28.1, Arg.imm (t := i64) 4, ()) } fun p_29 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var s.node_to_local, Arg.var p_29.1, ()) } fun p_30 =>
        Expr.load i32 (Arg.var p_30.1) fun ld_7 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32,
            args := (Arg.var ld_7, Arg.imm (t := i32) 1, ()) } fun p_31 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.and i32,
            args := (Arg.var rhs, Arg.imm (t := i32) 1, ()) } fun p =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.or i32,
            args := (Arg.var p_31.1, Arg.var p.1, ()) } fun p =>
        Expr.let_
          { sig := [i32], code := OpCode.sext 32 64,
            args := (Arg.imm (t := i32) 0, ()) } fun p_32 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_32.1, Arg.imm (t := i64) 4, ()) } fun p_33 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var s.lits_buf, Arg.var p_33.1, ()) } fun p_34 =>
        Expr.store (t := i32) (Arg.var p_25.1) (Arg.var p_34.1)
        (Expr.let_
          { sig := [i32], code := OpCode.sext 32 64,
            args := (Arg.imm (t := i32) 1, ()) } fun p_35 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64,
            args := (Arg.var p_35.1, Arg.imm (t := i64) 4, ()) } fun p_36 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var s.lits_buf, Arg.var p_36.1, ()) } fun p_37 =>
        Expr.store (t := i32) (Arg.var p.1) (Arg.var p_37.1)
        (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
          (Arg.var kh, Arg.var s.lits_buf, Arg.imm (t := i32) 2, ()) fun p_38 =>
          Expr.jnz (Arg.var p_38.1)
            (Expr.let_
              { sig := [i32], code := OpCode.sext 32 64,
                args := (Arg.imm (t := i32) 0, ()) } fun p_39 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_39.1, Arg.imm (t := i64) 4, ()) } fun p_40 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var s.lits_buf, Arg.var p_40.1, ()) } fun p_41 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.xor i32,
                args := (Arg.var p_25.1, Arg.imm (t := i32) 1, ()) } fun p_42 =>
            Expr.store (t := i32) (Arg.var p_42.1) (Arg.var p_41.1)
            (Expr.let_
              { sig := [i32], code := OpCode.sext 32 64,
                args := (Arg.imm (t := i32) 1, ()) } fun p_43 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_43.1, Arg.imm (t := i64) 4, ()) } fun p_44 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var s.lits_buf, Arg.var p_44.1, ()) } fun p_45 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.xor i32,
                args := (Arg.var p.1, Arg.imm (t := i32) 1, ()) } fun p =>
            Expr.store (t := i32) (Arg.var p.1) (Arg.var p_45.1)
            (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
              (Arg.var kh, Arg.var s.lits_buf, Arg.imm (t := i32) 2, ()) fun p =>
              Expr.jnz (Arg.var p.1)
                (Expr.call (as := [i64, i64]) (bs := [i64]) "kitten_solve"
                  (Arg.var kh, Arg.var tickLim, ()) fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool,
                      args := (Arg.var p.1, Arg.imm (t := i64) 20, ()) } fun p =>
                  Expr.ret (rs := [Ty.bool]) (Arg.var (t := Ty.bool) p.1, ()))
                (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ())))))
            (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ())))))) ml := by
  let P := coneKittenPred newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
  have hinv_copy := hinv
  rcases hinv with ⟨_, _, hlhs_ge, _, _, _, hmap_lhs, hmap_rhs, _⟩
  obtain ⟨vt, hn2l_t, hvt⟩ := hmap_lhs hlhs_ge
  have ht_n : lhs.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_t).1
  have htl_eq : (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat = 2 * vt.toNat + lhs.toNat % 2 :=
    mapLocalLit_toNat hn2l_t (by omega)
  let tlNat := (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat
  have htl_bd : tlNat < 2 * nv.toNat := by dsimp only [tlNat]; rw [htl_eq]; omega
  have htl_bv : (n2l[lhs.toNat / 2]'ht_n <<< 1) ||| (lhs &&& 1#32) = BitVec.ofNat 32 tlNat :=
    bv32_shl1_or_and1_raw ht_n
  sym =>
    fsteps
    · tactic =>
        have hr_le : rhs.toNat ≤ 1 := by bv_omega
        let tLit := tlNat ^^^ (rhs.toNat % 2)
        have htLit_bd : tLit < 2 * nv.toNat := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le with h0 | h1
          · dsimp only [tLit]; rw [h0, Nat.zero_mod, Nat.xor_zero]; exact htl_bd
          · dsimp only [tLit]; rw [h1, Nat.one_mod]
            rcases Nat.mod_two_eq_zero_or_one lhs.toNat with hm0 | hm0
            · dsimp only [tlNat]; rw [htl_eq, hm0, Nat.add_zero, nat_two_mul_xor_one]; omega
            · dsimp only [tlNat]; rw [htl_eq, hm0, nat_two_mul_add_one_xor_one]; omega
        let lits_u : List (BitVec 32) :=
          [BitVec.ofNat 32 tLit, lits_l[1]?.getD 0#32, lits_l[2]?.getD 0#32, lits_l[3]?.getD 0#32]
        have hlits_u_len : lits_u.length = 4 := rfl
        rename_i pk_u hpk_u hlen_u hm_u
        have h_n2l_lhs : ∀ h_, n2l[(lhs >>> 1).toNat]'h_ = n2l[lhs.toNat / 2]'ht_n := by
          intro h_
          have : n2l[(lhs >>> 1).toNat]? = n2l[lhs.toNat / 2]? := by rw [bv32_ushr1_div2]
          exact Option.some.inj
            (by rw [← List.getElem?_eq_getElem h_, ← List.getElem?_eq_getElem ht_n, this])
        rw [hpk_u, list_set4_0 lits_l hlits_l_len, h_n2l_lhs, htl_bv,
          bv32_xor_rhs_and1 (by omega) (UInt32.ofBitVec rhs)] at hm_u
        clear pk_u hpk_u hlen_u
        rw [show (UInt32.ofBitVec rhs).toNat = rhs.toNat from rfl] at hm_u
        change (array (t := i32) s.node_to_local n2l ⋆
          (cecCtxMem cxPtr s ⋆ (array64 s.new_aig newW ⋆
            (array (t := i32) s.local_to_node l2n ⋆ (array (t := i32) s.cone_buf cone ⋆
              (array (t := i32) s.lits_buf lits_u ⋆ (array64 subWork ext ⋆
                (Eq (h.toBytes.At kh) ⋆
                  (kittenWorkMem h kh (subAvail - 2304) gu_l scr_l ⋆ R)))))))))
          _ at hm_u
        have hm_u_w := repack_n2l_unhead (cecCtxMem cxPtr s) (array64 s.new_aig newW)
          (array (t := i32) s.node_to_local n2l) (array (t := i32) s.local_to_node l2n)
          (array (t := i32) s.cone_buf cone) (array (t := i32) s.lits_buf lits_u)
          (array64 subWork ext) (Eq (h.toBytes.At kh))
          (kittenWorkMem h kh (subAvail - 2304) gu_l scr_l) R _ hm_u
        have h_ent_u : kittenSemEntails P ((lits_u.take 1).map BitVec.toNat) := by
          apply kittenSemEntails_of_mem_coneCnfClauses1
          have hcl : CNF.Clause.ofLiterals ([tLit].map dimacsLitOf0) ∈
              targetClauses1 tlNat (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat rhs.toNat := by
            simp [targetClauses1, hr_le, tLit]
          have hmem_u := coneTarget_cl_mem (newW := newW) (n2l := n2l) (cone := cone)
            (lhs := UInt32.ofBitVec lhs) (rhs := UInt32.ofBitVec rhs) (nCone := nCone.toNat) hcl
          rw [show ((lits_u.take 1).map BitVec.toNat) = [tLit] by simp [lits_u, BitVec.toNat_ofNat]]
          exact hmem_u
        have hbd_u : ∀ j < 1, (lits_u[j]?.getD 0#32).toNat < 2 * nv.toNat := by
          intro j hj; rcases Nat.lt_one_iff.mp hj with rfl
          simp [lits_u, BitVec.toNat_ofNat, htLit_bd]
        refine wp_kittenAddClauseStep hAddClause cxPtr kh subWork subAvail maxV s newW n2l l2n
          cone lits_u h ext gu_l scr_l P R _ nv 1#32 hmin hhp hbound hext hs_sw hs_av hs_kok
          hs_kh hs_mv hLive_l hlits_u_len (by decide) hbd_u h_ent_u
          (by unfold coneMapMem; exact hm_u_w) _ ?_
        intro ok_u gu_u scr_u m_u' hLive_u
        refine ⟨fun _ hm_u' => ?_, fun _ hm_u'_ret => ?_⟩
        · apply C0HeadStep.head_wp_jnz rfl
          · intro _
            exact wp_kittenSolveStep hSolve cxPtr kh subWork subAvail maxV s newW n2l l2n cone
              lits_u (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat tickLim
              hinv_copy hnv_bd h ext gu_u scr_u R m_u' hmin hhp hbound hext hs_sw hs_av hs_kok
              hs_kh hs_mv hlits_u_len hLive_u hm_u' hQ
          · intro h0; exact False.elim (Bool.false_ne_true h0.symm)
        · apply C0HeadStep.head_wp_jnz rfl
          · intro h0; exact absurd h0 Bool.false_ne_true
          · intro _
            apply C0HeadStep.head_wp_ret rfl
            exact hQ false lits_u m_u' hlits_u_len hm_u'_ret
              (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        have hr_gt : ¬(rhs.toNat ≤ 1) := by bv_omega
        obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs (by change 2 ≤ rhs.toNat; omega)
        have hr_n : rhs.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_r).1
        have hrl_eq : (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat =
            2 * vr.toNat + rhs.toNat % 2 :=
          mapLocalLit_toNat hn2l_r (by omega)
        let rlNat := (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat
        have hrl_bd : rlNat < 2 * nv.toNat := by dsimp only [rlNat]; rw [hrl_eq]; omega
        have htl_xor_bd : tlNat ^^^ 1 < 2 * nv.toNat := by
          rcases Nat.mod_two_eq_zero_or_one lhs.toNat with hm0 | hm0
          · dsimp only [tlNat]; rw [htl_eq, hm0, Nat.add_zero, nat_two_mul_xor_one]; omega
          · dsimp only [tlNat]; rw [htl_eq, hm0, nat_two_mul_add_one_xor_one]; omega
        have hrl_xor_bd : rlNat ^^^ 1 < 2 * nv.toNat := by
          rcases Nat.mod_two_eq_zero_or_one rhs.toNat with hm0 | hm0
          · dsimp only [rlNat]; rw [hrl_eq, hm0, Nat.add_zero, nat_two_mul_xor_one]; omega
          · dsimp only [rlNat]; rw [hrl_eq, hm0, nat_two_mul_add_one_xor_one]; omega
        have hrl_bv : (n2l[rhs.toNat / 2]'hr_n <<< 1) ||| (rhs &&& 1#32) =
            BitVec.ofNat 32 rlNat :=
          bv32_shl1_or_and1_raw hr_n
        let lits_r1 : List (BitVec 32) :=
          [BitVec.ofNat 32 tlNat, BitVec.ofNat 32 rlNat,
            lits_l[2]?.getD 0#32, lits_l[3]?.getD 0#32]
        have hlits_r1_len : lits_r1.length = 4 := rfl
        sym =>
          fsteps
          tactic =>
            rename_i pk_r0 hpk_r0 _ _ _ pk_r1 hpk_r1 _ hm_r1
            have h_n2l_lhs : ∀ h_, n2l[(lhs >>> 1).toNat]'h_ = n2l[lhs.toNat / 2]'ht_n := by
              intro h_
              have : n2l[(lhs >>> 1).toNat]? = n2l[lhs.toNat / 2]? := by rw [bv32_ushr1_div2]
              exact Option.some.inj
                (by rw [← List.getElem?_eq_getElem h_, ← List.getElem?_eq_getElem ht_n, this])
            have h_n2l_rhs : ∀ h_, n2l[(rhs >>> 1).toNat]'h_ = n2l[rhs.toNat / 2]'hr_n := by
              intro h_
              have : n2l[(rhs >>> 1).toNat]? = n2l[rhs.toNat / 2]? := by rw [bv32_ushr1_div2]
              exact Option.some.inj
                (by rw [← List.getElem?_eq_getElem h_, ← List.getElem?_eq_getElem hr_n, this])
            rw [hpk_r1, hpk_r0, h_n2l_lhs, h_n2l_rhs, htl_bv, hrl_bv] at hm_r1
            have heq_r1 :
                ((lits_l.set 0 (BitVec.ofNat 32 tlNat)).set 1 (BitVec.ofNat 32 rlNat)) =
                  lits_r1 := by
              rcases lits_l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;>
                simp at hlits_l_len ⊢
              rfl
            rw [show (0 / 4 : Nat) = 0 from rfl, show (4 / 4 : Nat) = 1 from rfl, heq_r1] at hm_r1
            have hm_r1_w := repack_n2l_unhead (cecCtxMem cxPtr s) (array64 s.new_aig newW)
              (array (t := i32) s.node_to_local n2l) (array (t := i32) s.local_to_node l2n)
              (array (t := i32) s.cone_buf cone) (array (t := i32) s.lits_buf lits_r1)
              (array64 subWork ext) (Eq (h.toBytes.At kh))
              (kittenWorkMem h kh (subAvail - 2304) gu_l scr_l) R _ hm_r1
            have h_ent_r1 : kittenSemEntails P ((lits_r1.take 2).map BitVec.toNat) := by
              apply kittenSemEntails_of_mem_coneCnfClauses1
              have hcl : CNF.Clause.ofLiterals ([tlNat, rlNat].map dimacsLitOf0) ∈
                  targetClauses1 tlNat rlNat rhs.toNat := by simp [targetClauses1, hr_gt]
              have hmem_r1 := coneTarget_cl_mem (newW := newW) (n2l := n2l) (cone := cone)
                (lhs := UInt32.ofBitVec lhs) (rhs := UInt32.ofBitVec rhs) (nCone := nCone.toNat)
                hcl
              rw [show ((lits_r1.take 2).map BitVec.toNat) = [tlNat, rlNat] by
                simp [lits_r1, BitVec.toNat_ofNat]]
              exact hmem_r1
            have hbd_r1 : ∀ j < 2, (lits_r1[j]?.getD 0#32).toNat < 2 * nv.toNat := by
              intro j hj; rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
              · simp [lits_r1, BitVec.toNat_ofNat, htl_bd]
              · simp [lits_r1, BitVec.toNat_ofNat, hrl_bd]
            refine wp_kittenAddClauseStep hAddClause cxPtr kh subWork subAvail maxV s newW n2l
              l2n cone lits_r1 h ext gu_l scr_l P R _ nv 2#32 hmin hhp hbound hext hs_sw hs_av
              hs_kok hs_kh hs_mv hLive_l hlits_r1_len (by decide) hbd_r1 h_ent_r1
              (by unfold coneMapMem; exact hm_r1_w) _ ?_
            intro ok_r1 gu_r1 scr_r1 m_r1' hLive_r1
            refine ⟨fun _ hm_r1' => ?_, fun _ hm_r1'_ret => ?_⟩
            · apply C0HeadStep.head_wp_jnz rfl
              · intro _
                let lits_r2 : List (BitVec 32) :=
                  [BitVec.ofNat 32 (tlNat ^^^ 1), BitVec.ofNat 32 (rlNat ^^^ 1),
                    lits_l[2]?.getD 0#32, lits_l[3]?.getD 0#32]
                have hlits_r2_len : lits_r2.length = 4 := rfl
                let R_r2 : Mem 64 → Prop :=
                  coneMapMem cxPtr s newW n2l l2n cone ⋆ array64 subWork ext ⋆ Eq (h.At kh) ⋆
                  kittenWorkMem h kh (subAvail - 2304) gu_r1 scr_r1 ⋆ R
                have hm_r1'_arr : (array (t := i32) s.lits_buf lits_r1 ⋆ R_r2) m_r1' :=
                  repack_lits_head _ _ _ (Eq (h.At kh)) _ R m_r1' hm_r1'
                dsimp only [lits_r1] at hm_r1'_arr
                clear hm_r1'
                sym =>
                  fsteps
                  tactic =>
                    rename_i hm_r2
                    rw [h_n2l_lhs, h_n2l_rhs, htl_bv, hrl_bv, bv32_xor1_eq_ofNat (by omega),
                      bv32_xor1_eq_ofNat (by omega)] at hm_r2
                    have hm_r2_w := repack_lits_unhead (coneMapMem cxPtr s newW n2l l2n cone)
                      (array (t := i32) s.lits_buf lits_r2) (array64 subWork ext) (Eq (h.At kh))
                      (kittenWorkMem h kh (subAvail - 2304) gu_r1 scr_r1) R _ hm_r2
                    clear hm_r1'_arr
                    have h_ent_r2 : kittenSemEntails P ((lits_r2.take 2).map BitVec.toNat) := by
                      apply kittenSemEntails_of_mem_coneCnfClauses1
                      have hcl : CNF.Clause.ofLiterals
                          ([tlNat ^^^ 1, rlNat ^^^ 1].map dimacsLitOf0) ∈
                          targetClauses1 tlNat rlNat rhs.toNat := by simp [targetClauses1, hr_gt]
                      have hmem_r2 := coneTarget_cl_mem (newW := newW) (n2l := n2l) (cone := cone)
                        (lhs := UInt32.ofBitVec lhs) (rhs := UInt32.ofBitVec rhs)
                        (nCone := nCone.toNat) hcl
                      rw [show ((lits_r2.take 2).map BitVec.toNat) =
                          [tlNat ^^^ 1, rlNat ^^^ 1] by simp [lits_r2, BitVec.toNat_ofNat]]
                      exact hmem_r2
                    have hbd_r2 : ∀ j < 2, (lits_r2[j]?.getD 0#32).toNat < 2 * nv.toNat := by
                      intro j hj; rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
                      · simp [lits_r2, BitVec.toNat_ofNat, htl_xor_bd]
                      · simp [lits_r2, BitVec.toNat_ofNat, hrl_xor_bd]
                    refine wp_kittenAddClauseStep hAddClause cxPtr kh subWork subAvail maxV s newW
                      n2l l2n cone lits_r2 h ext gu_r1 scr_r1 P R _ nv 2#32 hmin hhp hbound hext
                      hs_sw hs_av hs_kok hs_kh hs_mv hLive_r1 hlits_r2_len (by decide) hbd_r2
                      h_ent_r2 hm_r2_w _ ?_
                    intro ok_r2 gu_r2 scr_r2 m_r2' hLive_r2
                    refine ⟨fun _ hm_r2' => ?_, fun _ hm_r2'_ret => ?_⟩
                    · apply C0HeadStep.head_wp_jnz rfl
                      · intro _
                        exact wp_kittenSolveStep hSolve cxPtr kh subWork subAvail maxV s newW n2l
                          l2n cone lits_r2 (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                          nv.toNat tickLim hinv_copy hnv_bd h ext gu_r2 scr_r2 R m_r2' hmin hhp
                          hbound hext hs_sw hs_av hs_kok hs_kh hs_mv hlits_r2_len hLive_r2 hm_r2' hQ
                      · intro h0; exact False.elim (Bool.false_ne_true h0.symm)
                    · apply C0HeadStep.head_wp_jnz rfl
                      · intro h0; exact absurd h0 Bool.false_ne_true
                      · intro _
                        apply C0HeadStep.head_wp_ret rfl
                        exact hQ false lits_r2 m_r2' hlits_r2_len hm_r2'_ret
                          (fun h => False.elim (Bool.noConfusion h))
              · intro h0; exact False.elim (Bool.false_ne_true h0.symm)
            · apply C0HeadStep.head_wp_jnz rfl
              · intro h0; exact absurd h0 Bool.false_ne_true
              · intro _
                apply C0HeadStep.head_wp_ret rfl
                exact hQ false lits_r1 m_r1' hlits_r1_len hm_r1'_ret
                  (fun h => False.elim (Bool.noConfusion h))

/-! ## `cec_cone_refute_kitten_wp` -/

/-- WP soundness proof for `cec_cone_refute_kitten` against `cecConeRefuteKittenSpec`. -/
public theorem cec_cone_refute_kitten_wp (Γ : Env)
    (hFill : Γ.Has "cec_fill_gate_lits" cecFillGateLitsSpec)
    (hInit : Γ.Has "kitten_init" kittenInitSpec)
    (hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec)
    (hSolve : Γ.Has "kitten_solve" kittenSolveSpec) :
    ∀ xs m Q X, cecConeRefuteKittenSpec xs m Q X →
      Func.wp Γ cec_cone_refute_kitten_body xs m Q X := by
  rintro ⟨cxPtr, lhs, rhs, nCone, nv, tickLim, ⟨⟩⟩ m Q X
    ⟨s, newW, n2l, l2n, cone, lits, R, hinv, hlits_len, hm, hQ⟩
  let R_guard : Mem 64 → Prop :=
    array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
    array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
    array (t := i32) s.lits_buf lits ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R
  have hm_guard : (Eq ((toCecCtx s).At cxPtr) ⋆ R_guard) m := by
    unfold coneMapMem at hm
    rw [cecCtxMem_eq_At] at hm
    exact sep_cast hm (by dsimp only [R_guard]; ac_rfl)
  unfold Func.wp cec_cone_refute_kitten_body
  sym =>
    fsteps
    · tactic => exact hQ false lits m hlits_len hm (fun h => False.elim (Bool.noConfusion h))
    · tactic => exact hQ false lits m hlits_len hm (fun h => False.elim (Bool.noConfusion h))
    · tactic => exact hQ false lits m hlits_len hm (fun h => False.elim (Bool.noConfusion h))
    · tactic => exact hQ false lits m hlits_len hm (fun h => False.elim (Bool.noConfusion h))
    · tactic =>
        have hkok_ne : s.kitten_ok ≠ 0#32 := ‹¬s.kitten_ok = 0›
        have hnv_ne : nv ≠ 0#32 := ‹¬nv = 0›
        have hnv_pos : 0 < nv.toNat := by bv_omega
        have hnv_le_max : nv.toNat ≤ s.kitten_max_v.toNat := by bv_omega
        have hnv_le_k6 : nv.toNat ≤ 8192 := by bv_omega
        have hnv_bd : nv.toNat < 0x80000000 := by omega
        have hkok_t : (s.kitten_ok != 0#32) = true := by simp [hkok_ne]
        let subAvail := s.work_end.toNat - s.sub_work.toNat
        have hm_sub : (cecKittenMem s.sub_work subAvail s.kissat_hdr s.kitten_max_v.toNat ⋆
            (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆ R)) m := by
          have hm1 : (cecSubWorkMem s.sub_work subAvail (s.kitten_ok != 0#32)
              s.kissat_hdr s.kitten_max_v.toNat ⋆
              (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆ R)) m :=
            repack_ctx_sub (coneMapMem cxPtr s newW n2l l2n cone) (array (t := i32) s.lits_buf lits)
              _ R m hm
          unfold cecSubWorkMem at hm1
          rw [hkok_t] at hm1
          simp only [↓reduceIte] at hm1
          exact hm1
        clear hm hm_guard R_guard
        obtain ⟨h, ext, gu, scr, hmin, hhp, hbound, hext, hkhdr, hgu_len, hscr_len, hm_work⟩ :=
          cecKittenMem_split_work hm_sub
        let kh := s.kissat_hdr
        let R_fuel_tail : Mem 64 → Prop :=
          kittenWorkMem h kh (subAvail - 2304) gu scr ⋆
          (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
            array64 s.sub_work ext ⋆ R)
        have hm_fuel : (Eq (h.At kh) ⋆ R_fuel_tail) m := by
          dsimp only [R_fuel_tail]
          have hm1 := repack_work_to_hdr (array64 s.sub_work ext) (Eq (h.At kh)) _
            (coneMapMem cxPtr s newW n2l l2n cone) (array (t := i32) s.lits_buf lits) R m hm_work
          exact sep_cast hm1 (by ac_rfl)
        refine wp_initFuelHdr kh h R_fuel_tail m hm_fuel _ ?_
        intro h1 mf hh1_eq hmf
        have h1_set : h1 = { h with fuel := 1000000#64 } := by rw [hh1_eq]; cases h; rfl
        have hkhdr1 : KittenHdrOk h1 kh (subAvail - 2304) s.kitten_max_v.toNat :=
          h1_set ▸ kittenHdrOk_with_fuel hkhdr 1000000#64
        have hscr_len1 : scr.length = h1.scratch_cap.toNat := by rw [h1_set]; exact hscr_len
        have hkw_eq : kittenWorkMem h1 kh (subAvail - 2304) gu scr =
            kittenWorkMem h kh (subAvail - 2304) gu scr := by
          rw [h1_set]; rfl
        have hmf_work : (Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu scr ⋆
            (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
              array64 s.sub_work ext ⋆ R)) mf := by
          dsimp only [R_fuel_tail] at hmf
          rw [← hkw_eq] at hmf
          exact sep_cast hmf (by ac_rfl)
        have h_hdr_slice : bytes kh h1.toBytes =
            (bytes (kh + 432#64) (Int.toBytes 8 h1.glue_used.toInt) ⋆
              (bytes kh (h1.toBytes.take 432) ⋆ bytes (kh + 440#64) (h1.toBytes.drop 440))) := by
          have hs := FC.bytes_slice kh h1.toBytes 432 8
            (by rw [h1.toBytes_length]; omega) (by rw [h1.toBytes_length]; omega)
          rw [h1.slice_glue_used] at hs
          exact hs
        let R_kh_hdr_rest : Mem 64 → Prop :=
          bytes kh (h1.toBytes.take 432) ⋆ bytes (kh + 440#64) (h1.toBytes.drop 440)
        let R_work_rest : Mem 64 → Prop :=
          region (kh + 1152#64) (h1.glue_used.toNat - (kh.toNat + 1152)) ⋆
          region (h1.glue_used + 256#64) (h1.scratch_buf.toNat - (h1.glue_used.toNat + 256)) ⋆
          array (t := i32) h1.scratch_buf scr ⋆
          region (h1.scratch_buf + BitVec.ofNat 64 (4 * h1.scratch_cap.toNat))
            ((kh.toNat + (subAvail - 2304)) - (h1.scratch_buf.toNat + 4 * h1.scratch_cap.toNat))
        let R_kh_tail : Mem 64 → Prop :=
          R_kh_hdr_rest ⋆ R_work_rest ⋆
          (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
            array64 s.sub_work ext ⋆ R)
        have hm_gu : (bytes (kh + 432#64) (Int.toBytes 8 h1.glue_used.toInt) ⋆
            array (t := i32) h1.glue_used gu ⋆ R_kh_tail) mf := by
          dsimp only [R_kh_tail, R_work_rest]
          have hm1 : (Eq (h1.toBytes.At kh) ⋆
              kittenWorkMem h1 kh (subAvail - 2304) gu scr ⋆
              (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
                array64 s.sub_work ext ⋆ R)) mf := hmf_work
          rw [FC.eq_At_eq_bytes, h_hdr_slice] at hm1
          change ((bytes (kh + 432#64) (Int.toBytes 8 h1.glue_used.toInt) ⋆ R_kh_hdr_rest) ⋆
              kittenWorkMem h1 kh (subAvail - 2304) gu scr ⋆
              (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
                array64 s.sub_work ext ⋆ R)) mf at hm1
          unfold kittenWorkMem at hm1
          exact repack_hdr_gu_in _ R_kh_hdr_rest _ _ _ _ _ _ mf hm1
        clear hm_sub hm_work hm_fuel hmf_work R_fuel_tail hmf
        refine wp_initGlueUsedHwm kh h1 gu R_kh_tail mf hgu_len hm_gu _ ?_
        intro m0 hm0
        let gu0 := gu.set 33 0xFFFFFFFF#32
        have hgu0_len : gu0.length = 64 := by simp [gu0, hgu_len]
        have hgu0_33 : gu0[33]? = some 0xFFFFFFFF#32 := by simp [gu0, hgu_len]
        have hm0_kit : (Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu0 scr ⋆
            (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
              array64 s.sub_work ext ⋆ R)) m0 := by
          dsimp only [R_kh_tail, R_work_rest] at hm0
          unfold kittenWorkMem
          have hm1 := repack_hdr_gu_out _ R_kh_hdr_rest _ _ _ _ _ _ m0 hm0
          dsimp only [R_kh_hdr_rest] at hm1
          rw [← h_hdr_slice, ← FC.eq_At_eq_bytes] at hm1
          exact hm1
        clear hm0 hm_gu R_kh_tail R_kh_hdr_rest R_work_rest
        c0_call hInit
        dsimp only [vals, Arg.val]
        refine ⟨h1, subAvail - 2304, s.kitten_max_v.toNat, gu0, scr, _, hkhdr1, hnv_le_max,
          hgu0_len, hscr_len1, kittenHwmClean_of_ff hgu0_33, hm0_kit, ?_⟩
        intro gu1 scr1 m1 hLive_all hm1
        let P := coneKittenPred newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs)
          nCone.toNat
        have hLive1 : KittenLive P h1 kh (subAvail - 2304) s.kitten_max_v.toNat nv.toNat gu1 scr1 :=
          hLive_all P
        let R_ptrs : Mem 64 → Prop :=
          array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
          array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
          array (t := i32) s.lits_buf lits ⋆ array64 s.sub_work ext ⋆
          Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu1 scr1 ⋆ R
        have hm1_ptrs : (Eq ((toCecCtx s).At cxPtr) ⋆ R_ptrs) m1 := by
          dsimp only [R_ptrs]
          unfold coneMapMem at hm1
          rw [cecCtxMem_eq_At] at hm1
          exact repack_ptrs_in (Eq ((toCecCtx s).At cxPtr)) _ _ _ _ _ _ (Eq (h1.At kh)) _ R m1 hm1
        clear hm1 hm0_kit
        sym =>
          fsteps_nogrp
          tactic =>
            refine wp_loop_inv (ts := [i32])
              (fun (i, ()) ml =>
                ∃ gu_l scr_l lits_l,
                  i.toNat ≤ nCone.toNat ∧
                  lits_l.length = 4 ∧
                  KittenLive P h1 kh (subAvail - 2304) s.kitten_max_v.toNat nv.toNat gu_l scr_l ∧
                  (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits_l ⋆
                    array64 s.sub_work ext ⋆ Eq (h1.At kh) ⋆
                    kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆ R) ml)
              (fun (i, ()) _ => nCone.toNat - i.toNat)
              (fun J hJ => by
                sym =>
                  fsteps
                  tactic =>
                    refine ⟨gu1, scr1, lits, Nat.zero_le _, hlits_len, hLive1, ?_⟩
                    dsimp only [R_ptrs] at hm1_ptrs
                    unfold coneMapMem
                    rw [cecCtxMem_eq_At]
                    exact repack_ptrs_out (Eq ((toCecCtx s).At cxPtr)) _ _ _ _ _ _ (Eq (h1.At kh)) _
                      R m1 hm1_ptrs)
              (fun J (i, ()) ml ⟨gu_l, scr_l, lits_l, hi_le, hlits_l_len, hLive_l, hml⟩ ih => by
                sym =>
                  fsteps
                  · tactic =>
                      have hi_lt : i.toNat < nCone.toNat := by bv_omega
                      rcases hinv with ⟨hncap_le, hnc_le, hlhs_ge, hpm, hgv, hmap, _, _, _⟩
                      obtain ⟨nd, l0, l1, hcone_i, hnewW_nd, ⟨vo, hn2l_o, hvo⟩,
                        ⟨va, hn2l_a, hva⟩, ⟨vb, hn2l_b, hvb⟩⟩ := hmap i.toNat hi_lt
                      have hi_cone : i.toNat < cone.length :=
                        (List.getElem?_eq_some_iff.mp hcone_i).1
                      have hcone_get : cone[i.toNat]'hi_cone = nd :=
                        Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hcone_i])
                      have hcone_get' : ∀ h_, cone[i.toNat]'h_ = nd := fun _ => hcone_get
                      have hnd_w : nd.toNat < newW.length :=
                        (List.getElem?_eq_some_iff.mp hnewW_nd).1
                      have hnd_n : nd.toNat < n2l.length :=
                        (List.getElem?_eq_some_iff.mp hn2l_o).1
                      have ha_n : l0.toNat / 2 < n2l.length :=
                        (List.getElem?_eq_some_iff.mp hn2l_a).1
                      have hb_n : l1.toNat / 2 < n2l.length :=
                        (List.getElem?_eq_some_iff.mp hn2l_b).1
                      have hvo_lt : (n2l[nd.toNat]?.getD 0#32).toNat < 0x80000000 := by
                        rw [hn2l_o, Option.getD_some]; omega
                      have hva_lt : (n2l[l0.toNat / 2]?.getD 0#32).toNat < 0x80000000 := by
                        rw [hn2l_a, Option.getD_some]; omega
                      have hvb_lt : (n2l[l1.toNat / 2]?.getD 0#32).toNat < 0x80000000 := by
                        rw [hn2l_b, Option.getD_some]; omega
                      have hdec : decodeGate64 (newW[nd.toNat]?.getD 0#64) = (l0, l1) := by
                        rw [hnewW_nd, Option.getD_some, decodeGate64_encodeGate64]
                      have hl0_eq : UInt32.ofBitVec
                          (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64)) = l0 := by
                        have hd := hdec; unfold decodeGate64 at hd; exact (Prod.ext_iff.mp hd).1
                      have hl1_eq : UInt32.ofBitVec
                          (BitVec.truncate 32 (newW[nd.toNat]?.getD 0#64 >>> 32)) = l1 := by
                        have hd := hdec; unfold decodeGate64 at hd; exact (Prod.ext_iff.mp hd).2
                      have hnd_getD : (cone[i.toNat]?.getD 0#32).toNat = nd.toNat := by
                        rw [hcone_i, Option.getD_some]
                      have ho_eq : ((n2l[nd.toNat]?.getD 0#32).toNat) * 2 = 2 * vo.toNat := by
                        rw [hn2l_o, Option.getD_some, Nat.mul_comm]
                      have ha_eq : (mapLocalLit n2l l0).toNat =
                          2 * va.toNat + l0.toNat % 2 :=
                        mapLocalLit_toNat hn2l_a (by omega)
                      have hb_eq : (mapLocalLit n2l l1).toNat =
                          2 * vb.toNat + l1.toNat % 2 :=
                        mapLocalLit_toNat hn2l_b (by omega)
                      let oLoc := 2 * vo.toNat
                      let aLoc := 2 * va.toNat + l0.toNat % 2
                      let bLoc := 2 * vb.toNat + l1.toNat % 2
                      have ho_bd : oLoc < 2 * nv.toNat := by dsimp only [oLoc]; omega
                      have ho_xor_bd : oLoc ^^^ 1 < 2 * nv.toNat := by
                        have hdiv : oLoc = 2 * vo.toNat := rfl
                        rw [hdiv, nat_two_mul_xor_one]; omega
                      have ha_bd : aLoc < 2 * nv.toNat := by dsimp only [aLoc]; omega
                      have ha_xor_bd : aLoc ^^^ 1 < 2 * nv.toNat := by
                        rcases Nat.mod_two_eq_zero_or_one l0.toNat with hm0 | hm0
                        · dsimp only [aLoc]; rw [hm0, Nat.add_zero, nat_two_mul_xor_one]; omega
                        · dsimp only [aLoc]; rw [hm0, nat_two_mul_add_one_xor_one]; omega
                      have hb_bd : bLoc < 2 * nv.toNat := by dsimp only [bLoc]; omega
                      have hb_xor_bd : bLoc ^^^ 1 < 2 * nv.toNat := by
                        rcases Nat.mod_two_eq_zero_or_one l1.toNat with hm1 | hm1
                        · dsimp only [bLoc]; rw [hm1, Nat.add_zero, nat_two_mul_xor_one]; omega
                        · dsimp only [bLoc]; rw [hm1, nat_two_mul_add_one_xor_one]; omega
                      let l3 := lits_l[3]?.getD 0#32
                      let lits_f : List (BitVec 32) :=
                        [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 aLoc,
                          BitVec.ofNat 32 bLoc, l3]
                      have hlits_f_len : lits_f.length = 4 := rfl
                      let R_fill : Mem 64 → Prop :=
                        cecCtxMem cxPtr s ⋆ array (t := i32) s.local_to_node l2n ⋆
                        array (t := i32) s.cone_buf cone ⋆ array64 s.sub_work ext ⋆
                        Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆ R
                      have hml_arr : (array (t := i32) s.cone_buf cone ⋆
                          (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
                            array (t := i32) s.node_to_local n2l ⋆
                            array (t := i32) s.local_to_node l2n ⋆
                            array (t := i32) s.lits_buf lits_l ⋆ array64 s.sub_work ext ⋆
                            Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆
                            R)) ml := by
                        unfold coneMapMem at hml
                        exact repack_cone_head (cecCtxMem cxPtr s) _ _ _ _ _ _ (Eq (h1.At kh)) _
                          R ml hml
                      sym =>
                        fsteps
                        tactic =>
                          c0_call hFill
                          dsimp only [vals, Arg.val]
                          have hfill_pre : (array64 s.new_aig newW ⋆
                              array (t := i32) s.node_to_local n2l ⋆
                              array (t := i32) s.lits_buf lits_l ⋆ R_fill) ml := by
                            dsimp only [R_fill]
                            exact repack_to_fill (cecCtxMem cxPtr s) _ _ _ _ _ _ (Eq (h1.At kh)) _
                              R ml hml_arr
                          refine ⟨newW, n2l, lits_l, R_fill, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                            hlits_l_len, hfill_pre, ?_⟩
                          · rw [hcone_get']; exact hnd_w
                          · rw [hcone_get']; exact hnd_n
                          · rw [hcone_get', hl0_eq]; exact ha_n
                          · rw [hcone_get', hl1_eq]; exact hb_n
                          · rw [hcone_get']; exact hvo_lt
                          · rw [hcone_get', hl0_eq]; exact hva_lt
                          · rw [hcone_get', hl1_eq]; exact hvb_lt
                          intro m_f oLoc_ aLoc_ bLoc_ lits'_ hm_f
                          have hm_f_map : (coneMapMem cxPtr s newW n2l l2n cone ⋆
                              array (t := i32) s.lits_buf lits_f ⋆ array64 s.sub_work ext ⋆
                              Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆
                              R) m_f := by
                            dsimp only [lits'_, oLoc_, aLoc_, bLoc_] at hm_f
                            rw [hcone_get', hl0_eq, hl1_eq, ho_eq, ha_eq, hb_eq] at hm_f
                            unfold coneMapMem
                            exact repack_fill_to_map (cecCtxMem cxPtr s) _ _ _ _ _ _
                              (Eq (h1.At kh)) _ R m_f hm_f
                          let R_lits_f : Mem 64 → Prop :=
                            coneMapMem cxPtr s newW n2l l2n cone ⋆ array64 s.sub_work ext ⋆
                            Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆ R
                          have hm_f_arr : (array (t := i32) s.lits_buf lits_f ⋆ R_lits_f) m_f :=
                            repack_lits_head _ _ _ (Eq (h1.At kh)) _ R m_f hm_f_map
                          dsimp only [lits_f] at hm_f_arr
                          clear hml hml_arr hfill_pre hm_f hm_f_map
                          sym =>
                            fsteps
                            tactic =>
                              have hm_f_w : (coneMapMem cxPtr s newW n2l l2n cone ⋆
                                  array (t := i32) s.lits_buf lits_f ⋆
                                  array64 s.sub_work ext ⋆ Eq (h1.At kh) ⋆
                                  kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆ R) m_f :=
                                repack_lits_unhead _ _ _ (Eq (h1.At kh)) _ R m_f hm_f_arr
                              clear hm_f_arr R_lits_f
                              have h_cl_mem : ∀ cl ∈ andGateClauses1 oLoc aLoc bLoc,
                                  cl ∈ coneCnfClauses1 newW n2l cone
                                    (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat :=
                                fun cl hcl =>
                                  coneGate_cl_mem (lhs := UInt32.ofBitVec lhs)
                                    (rhs := UInt32.ofBitVec rhs) hi_lt
                                    (by dsimp only; rw [hnd_getD, hdec, ho_eq, ha_eq, hb_eq]
                                        exact hcl)
                              refine wp_refute_kitten_clauses hAddClause cxPtr kh s.sub_work
                                subAvail s.kitten_max_v.toNat s newW n2l l2n cone lits_f h1 ext
                                gu_l scr_l (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                                R m_f nv oLoc aLoc bLoc l3 (BitVec.ofNat 32 aLoc)
                                (BitVec.ofNat 32 bLoc) hnv_bd hmin hhp hbound hext rfl rfl hkok_ne
                                rfl rfl hLive_l rfl rfl rfl ho_bd ho_xor_bd ha_bd ha_xor_bd hb_bd
                                hb_xor_bd h_cl_mem hm_f_w _ ?_ hQ
                              intro gu3' scr3' lits_f3 m3' hlits_f3_len hLive3' hm3'
                              sym =>
                                fsteps
                                · tactic => bv_omega
                                · tactic =>
                                    exact ⟨gu3', scr3', lits_f3, by bv_omega,
                                      hlits_f3_len, hLive3', hm3'⟩
                  · tactic =>
                        have hml_n2l : (array (t := i32) s.node_to_local n2l ⋆
                            (cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆
                              array (t := i32) s.local_to_node l2n ⋆
                              array (t := i32) s.cone_buf cone ⋆
                              array (t := i32) s.lits_buf lits_l ⋆ array64 s.sub_work ext ⋆
                              Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆
                              R)) ml := by
                          unfold coneMapMem at hml
                          exact repack_n2l_head (cecCtxMem cxPtr s) _ _ _ _ _ _ (Eq (h1.At kh)) _
                            R ml hml
                        clear hml
                        exact wp_refute_kitten_target hAddClause hSolve cxPtr kh s.sub_work
                          subAvail s.kitten_max_v.toNat s newW n2l l2n cone lits_l h1 ext gu_l scr_l
                          lhs rhs nCone nv tickLim R ml hinv hnv_bd hmin hhp hbound hext rfl rfl
                          hkok_ne rfl rfl hlits_l_len hLive_l hml_n2l hQ)

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
