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
import LeanQbe.T.Examples.Cec.Proofs.Common.ConeGate
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.CnfBridge
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.KittenBridge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.ListSimp

/-!
# WP Soundness Proof for `cec_cone_refute_kitten` (`Cec.Proofs.ConeSat.cec_cone_refute_kitten`)

Proves `cec_cone_refute_kitten_wp` (`Γ`-parametric `Func.wp` soundness for
`cec_cone_refute_kitten`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap Std.Sat
open LeanQbe.T
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Sub-AST Extraction & Pure Helpers -/

c0_subexpr! refuteKittenLoopExpr from cec_cone_refute_kitten_body at
  [ letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, jnzF
  , letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, jnzF
  , letSkip 1, loadSkip 1
  , letSkip 1, storeSkip 1
  , letSkip 1, loadSkip 1, letSkip 3, storeSkip 1
  , callSkip 1
  , letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1 ]

c0_subexpr! refuteKittenTargetExpr from cec_cone_refute_kitten_body at
  [ letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, jnzF
  , letSkip 1, loadSkip 1, letSkip 1, jnzF
  , letSkip 1, jnzF
  , letSkip 1, loadSkip 1
  , letSkip 1, storeSkip 1
  , letSkip 1, loadSkip 1, letSkip 3, storeSkip 1
  , callSkip 1
  , letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1
  , group, body 0, letSkip 1, jnzF ]


private theorem kit_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

private theorem kit_perm_gu {A B C D E F G H I : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ (B ⋆ C)) ⋆ (D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I)) m) :
    (A ⋆ E ⋆ ((B ⋆ C) ⋆ (D ⋆ F ⋆ G ⋆ H) ⋆ I)) m :=
  kit_sep_of_eq h (by ac_rfl)

private theorem kit_perm_gu_back {A B C D E F G H I1 I2 I3 I4 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (E ⋆ ((B ⋆ C) ⋆ (D ⋆ F ⋆ G ⋆ H) ⋆ (I1 ⋆ I2 ⋆ I3 ⋆ I4)))) m) :
    ((A ⋆ (B ⋆ C)) ⋆ (D ⋆ E ⋆ F ⋆ G ⋆ H) ⋆ (I1 ⋆ I2 ⋆ I3 ⋆ I4)) m :=
  kit_sep_of_eq h (by ac_rfl)

private theorem kit_perm_loop_init {A B C D E F G H I J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    ((A ⋆ B ⋆ C ⋆ D ⋆ E) ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m :=
  kit_sep_of_eq h (by ac_rfl)

private theorem bv32_add1_lt_kit {i n : BitVec 32} (h : i.toNat < n.toNat) :
    (i + 1).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem nat_two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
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
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    simp only [Nat.testBit_zero, show (1 : Nat) % 2 = 1 by decide,
      show (2 * v + 1) % 2 = 1 by omega, show (2 * v) % 2 = 0 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit,
      Bool.xor_false, show (2 * v + 1) / 2 = v by omega, show (2 * v) / 2 = v by omega]

private theorem nat_two_mul_add_mod2_lt {v m nv : Nat} (hv : v < nv) :
    2 * v + m % 2 < 2 * nv := by omega

private theorem lit_xor1_lt_2nv {v m nv : Nat} (hv : v < nv) :
    (2 * v + m % 2) ^^^ 1 < 2 * nv := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [hm, Nat.add_zero, nat_two_mul_xor_one]; omega
  · rw [hm, nat_two_mul_add_one_xor_one]; omega

private theorem lit_xor_mod2_lt_2nv {v m r nv : Nat} (hr : r ≤ 1) (hv : v < nv) :
    (2 * v + m % 2) ^^^ (r % 2) < 2 * nv := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · rw [Nat.zero_mod, Nat.xor_zero]; omega
  · rw [Nat.one_mod]; exact lit_xor1_lt_2nv hv

private theorem nat_lt_2p32_of_lt_2nv {x nv : Nat} (hnv : nv < 0x80000000) (hx : x < 2 * nv) :
    x < 2 ^ 32 := by omega

private theorem take1_toNat_eq {a : Nat} {x1 x2 x3 : BitVec 32} (ha : a < 2 ^ 32) :
    (([BitVec.ofNat 32 a, x1, x2, x3].take 1).map BitVec.toNat) = [a] := by
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

private theorem take2_toNat_eq {a b : Nat} {x2 x3 : BitVec 32} (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) :
    (([BitVec.ofNat 32 a, BitVec.ofNat 32 b, x2, x3].take 2).map BitVec.toNat) = [a, b] := by
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem take3_toNat_eq {a b c : Nat} {x3 : BitVec 32} (ha : a < 2 ^ 32)
    (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) :
    (([BitVec.ofNat 32 a, BitVec.ofNat 32 b, BitVec.ofNat 32 c, x3].take 3).map BitVec.toNat) =
      [a, b, c] := by
  simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]

private theorem lits_bd1 {a nv : Nat} {x1 x2 x3 : BitVec 32}
    (hnv : nv < 0x80000000) (ha : a < 2 * nv) :
    ∀ j < 1, ([BitVec.ofNat 32 a, x1, x2, x3][j]?.getD 0#32).toNat < 2 * nv := by
  intro j hj; rcases Nat.lt_one_iff.mp hj with rfl
  simp only [List.getElem?_cons_zero, Option.getD_some,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_2p32_of_lt_2nv hnv ha)]
  exact ha

private theorem lits_bd2 {a b nv : Nat} {x2 x3 : BitVec 32}
    (hnv : nv < 0x80000000) (ha : a < 2 * nv) (hb : b < 2 * nv) :
    ∀ j < 2, ([BitVec.ofNat 32 a, BitVec.ofNat 32 b, x2, x3][j]?.getD 0#32).toNat < 2 * nv := by
  intro j hj; rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · simp only [List.getElem?_cons_zero, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_2p32_of_lt_2nv hnv ha)]
    exact ha
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_2p32_of_lt_2nv hnv hb)]
    exact hb

private theorem lits_bd3 {a b c nv : Nat} {x3 : BitVec 32}
    (hnv : nv < 0x80000000) (ha : a < 2 * nv) (hb : b < 2 * nv) (hc : c < 2 * nv) :
    ∀ j < 3, ([BitVec.ofNat 32 a, BitVec.ofNat 32 b, BitVec.ofNat 32 c, x3][j]?.getD 0#32).toNat <
      2 * nv := by
  intro j hj; rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · simp only [List.getElem?_cons_zero, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_2p32_of_lt_2nv hnv ha)]
    exact ha
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_2p32_of_lt_2nv hnv hb)]
    exact hb
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_2p32_of_lt_2nv hnv hc)]
    exact hc

private def kittenTargetRest (cxPtr kh subWork : BitVec 64) (subAvail : Nat) (s : CecCtxState)
    (newW : List (BitVec 64)) (l2n cone : List (BitVec 32))
    (h : FullHdr) (ext : List (BitVec 64)) (gu scr : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  cecCtxMem cxPtr s ⋆ array64 s.new_aig newW ⋆ array (t := i32) s.local_to_node l2n ⋆
    array (t := i32) s.cone_buf cone ⋆ array64 subWork ext ⋆ Eq (h.At kh) ⋆
    kittenWorkMem h kh (subAvail - 2304) gu scr ⋆ R

private def kittenLitsRest (cxPtr kh subWork : BitVec 64) (subAvail : Nat) (s : CecCtxState)
    (newW : List (BitVec 64)) (n2l l2n cone : List (BitVec 32))
    (h : FullHdr) (ext : List (BitVec 64)) (gu scr : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  coneMapMem cxPtr s newW n2l l2n cone ⋆ array64 subWork ext ⋆ Eq (h.At kh) ⋆
    kittenWorkMem h kh (subAvail - 2304) gu scr ⋆ R

private def kittenGuardRest (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
    array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
    array (t := i32) s.lits_buf lits ⋆
    cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
      (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R

private def kittenFuelRest (cxPtr : BitVec 64) (s : CecCtxState) (newW : List (BitVec 64))
    (n2l l2n cone lits : List (BitVec 32)) (ext : List (BitVec 64))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
    array64 s.sub_work ext ⋆ R

private theorem list_set4_0 (xs : List (BitVec 32)) (h : xs.length = 4) (a : BitVec 32) :
    xs.set 0 a = [a, xs[1]?.getD 0#32, xs[2]?.getD 0#32, xs[3]?.getD 0#32] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h ⊢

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

/-! ## Modular C0 Call Helpers (`kitten_add_clause`, `kitten_solve`) -/

private theorem wp_kittenAddClauseJnz {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec)
    (cxPtr kh subWork : BitVec 64) (subAvail maxV : Nat)
    (s : CecCtxState) (newW : List (BitVec 64)) (n2l l2n cone xs : List (BitVec 32))
    (lhs rhs : UInt32) (nCone : Nat)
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
    (k_ok : Expr Val Cont [Ty.bool])
    (hk : ∀ (gu' scr' : List (BitVec 32)) (m' : Mem 64),
      KittenLive P h kh (subAvail - 2304) maxV nv.toNat gu' scr' →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
        array64 subWork ext ⋆ Eq (h.At kh) ⋆
        kittenWorkMem h kh (subAvail - 2304) gu' scr' ⋆ R) m' →
      wp Γ Q X k_ok m')
    (hQ : ∀ (ok : Bool) (lits' : List (BitVec 32)) (m' : Mem 64),
      lits'.length = 4 →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
      (ok = true → (coneCnf1 newW n2l cone lhs rhs nCone).Unsat) →
      Q (ok, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32]) (bs := [Ty.bool]) "kitten_add_clause"
        (Arg.var kh, Arg.var s.lits_buf, Arg.var sz, ())
        (fun p => Expr.jnz (Arg.var p.1) k_ok
          (Expr.ret (rs := [Ty.bool]) (Arg.imm (t := Ty.bool) false, ())))) m := by
  unfold kittenWorkMem at hm
  sym =>
    fcall! hAddClause
    tactic =>
      rename_i ok gu' scr' m' hLive' _
      cases ok
      · have hm_wk : (array64 subWork ext ⋆ Eq (h.At kh) ⋆
            kittenWorkMem h kh (subAvail - 2304) gu' scr' ⋆
            (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆ R)) m' := by
          unfold kittenWorkMem
          generalize region (kh + 1152#64) (h.glue_used.toNat - (kh.toNat + 1152)) = P1 at hm ⊢
          generalize region (h.glue_used + 256#64)
            (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) = P2 at hm ⊢
          generalize region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
            (kh.toNat + (subAvail - 2304) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) =
            P3 at hm ⊢
          exact kit_sep_of_eq hm (by ac_rfl)
        have hm_cec := cecKittenMem_collapse_work hmin hhp hbound hext
          hLive'.hdrOk hLive'.gu_len hLive'.scr_len hm_wk
        have hkok_t : (s.kitten_ok != 0#32) = true := by simp [hs_kok]
        have hm_col : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
            cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
              (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' := by
          unfold cecSubWorkMem
          rw [hs_av, hs_sw, hkok_t, hs_kh, hs_mv]
          simp only [↓reduceIte]
          exact kit_sep_of_eq hm_cec (by ac_rfl)
        clear hm hm_wk hm_cec
        sym =>
          fsteps
          tactic =>
            exact hQ false xs m' hxs_len hm_col (fun h => False.elim (Bool.noConfusion h))
      · have hm_wk : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
            array64 subWork ext ⋆ Eq (h.At kh) ⋆
            kittenWorkMem h kh (subAvail - 2304) gu' scr' ⋆ R) m' := by
          unfold kittenWorkMem
          generalize region (kh + 1152#64) (h.glue_used.toNat - (kh.toNat + 1152)) = P1 at hm ⊢
          generalize region (h.glue_used + 256#64)
            (h.scratch_buf.toNat - (h.glue_used.toNat + 256)) = P2 at hm ⊢
          generalize region (h.scratch_buf + BitVec.ofNat 64 (4 * h.scratch_cap.toNat))
            (kh.toNat + (subAvail - 2304) - (h.scratch_buf.toNat + 4 * h.scratch_cap.toNat)) =
            P3 at hm ⊢
          exact kit_sep_of_eq hm (by ac_rfl)
        clear hm
        sym =>
          fsteps
          tactic => exact hk gu' scr' m' hLive' hm_wk

private theorem wp_finishSolveRet {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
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
  refine LeanQbe.T.wp_call_of_spec _ _ (hSolve _ _ _ _ ?_)
  dsimp only [vals, Arg.val]
  refine ⟨h, subAvail - 2304, maxV, nv, coneKittenPred newW n2l cone lhs rhs nCone,
    gu, scr, coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
      array64 subWork ext ⋆ R, hLive, kit_sep_of_eq hm (by ac_rfl), ?_⟩
  intro r0 fuel' scr' m' h' hkh' hscr' _ _ hno _ hm'
  have hm_wk : (array64 subWork ext ⋆ Eq (h'.At kh) ⋆
      kittenWorkMem h' kh (subAvail - 2304) gu scr' ⋆
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆ R)) m' :=
    kit_sep_of_eq hm' (by ac_rfl)
  have hm_cec := cecKittenMem_collapse_work hmin hhp hbound hext hkh'
    hLive.gu_len hscr' hm_wk
  have hkok_t : (s.kitten_ok != 0#32) = true := by simp [hs_kok]
  have hm_col : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf xs ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' := by
    unfold cecSubWorkMem
    rw [hs_av, hs_sw, hkok_t, hs_kh, hs_mv]
    simp only [↓reduceIte]
    exact kit_sep_of_eq hm_cec (by ac_rfl)
  clear hm' hm_wk hm_cec
  sym =>
    fsteps
    tactic =>
      refine hQ (r0 == 20#64) xs m' hxs_len hm_col ?_
      intro hbeq
      have hr20 : r0 = 20#64 := eq_of_beq hbeq
      exact coneKittenPred_unsat hinv hnv_bd hinv.2.2.1 (hno hr20)

/-! ## Target Clauses + Solve Helper -/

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
    (hml : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits_l ⋆
      array64 subWork ext ⋆ Eq (h.At kh) ⋆
      kittenWorkMem h kh (subAvail - 2304) gu_l scr_l ⋆ R) ml)
    (hQ : ∀ (ok : Bool) (lits' : List (BitVec 32)) (m' : Mem 64),
      lits'.length = 4 →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
      (ok = true →
        (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
      Q (ok, ()) m') :
    wp Γ Q X
      (refuteKittenTargetExpr lhs rhs tickLim kh s.lits_buf s.node_to_local) ml := by
  let P := coneKittenPred newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
  have hinv_copy := hinv
  rcases hinv with ⟨_, _, hlhs_ge, _, _, _, hmap_lhs, hmap_rhs, _⟩
  obtain ⟨vt, hn2l_t, hvt⟩ := hmap_lhs hlhs_ge
  have ht_n : lhs.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_t).1
  have htl_eq : (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat = 2 * vt.toNat + lhs.toNat % 2 :=
    mapLocalLit_toNat hn2l_t (Nat.lt_trans hvt hnv_bd)
  let tlNat := (mapLocalLit n2l (UInt32.ofBitVec lhs)).toNat
  have htl_bd : tlNat < 2 * nv.toNat := by
    dsimp only [tlNat]; rw [htl_eq]; exact nat_two_mul_add_mod2_lt hvt
  have htl_bv : (n2l[lhs.toNat / 2]'ht_n <<< 1) ||| (lhs &&& 1#32) = BitVec.ofNat 32 tlNat :=
    bv32_shl1_or_and1_raw ht_n
  have hmlT : (array (t := i32) s.node_to_local n2l ⋆ array (t := i32) s.lits_buf lits_l ⋆
      kittenTargetRest cxPtr kh subWork subAvail s newW l2n cone h ext gu_l scr_l R) ml := by
    unfold coneMapMem at hml; unfold kittenTargetRest
    exact kit_sep_of_eq hml (by ac_rfl)
  clear hml
  unfold refuteKittenTargetExpr
  sym =>
    fsteps
    · tactic =>
        have hr_le : rhs.toNat ≤ 1 := ‹rhs.toNat ≤ 1›
        let tLit := tlNat ^^^ (rhs.toNat % 2)
        have htLit_bd : tLit < 2 * nv.toNat := by
          dsimp only [tLit, tlNat]; rw [htl_eq]; exact lit_xor_mod2_lt_2nv hr_le hvt
        let lits_u : List (BitVec 32) :=
          [BitVec.ofNat 32 tLit, lits_l[1]?.getD 0#32, lits_l[2]?.getD 0#32, lits_l[3]?.getD 0#32]
        have hlits_u_len : lits_u.length = 4 := rfl
        rename_i m_u pk_u hpk_u hlen_u hm_u
        have htl_lt : tlNat < 2 ^ 32 := UInt32.toNat_lt _
        have h_rhs_and1 :
            ((n2l[lhs.toNat / 2]'ht_n <<< 1 ||| lhs &&& 1#32) ^^^ (rhs &&& 1#32)) =
              BitVec.ofNat 32 tLit := by
          rw [htl_bv]
          simpa [tLit] using bv32_xor_rhs_and1 htl_lt (UInt32.ofBitVec rhs)
        rw [hpk_u, h_rhs_and1, list_set4_0 lits_l hlits_l_len] at hm_u
        clear pk_u hpk_u hlen_u
        have hm_u_w : (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits_u ⋆
            array64 subWork ext ⋆ Eq (h.At kh) ⋆
            kittenWorkMem h kh (subAvail - 2304) gu_l scr_l ⋆ R) m_u := by
          unfold coneMapMem; unfold kittenTargetRest at hm_u; dsimp only [i32] at hm_u ⊢
          exact kit_sep_of_eq hm_u (by ac_rfl)
        clear hm_u hmlT
        have h_ent_u : kittenSemEntails P ((lits_u.take 1).map BitVec.toNat) := by
          apply kittenSemEntails_of_mem_coneCnfClauses1
          have hcl : CNF.Clause.ofLiterals ([tLit].map dimacsLitOf0) ∈
              targetClauses1 tlNat (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat rhs.toNat := by
            simp [targetClauses1, hr_le, tLit]
          have hmem_u := coneTarget_cl_mem (newW := newW) (n2l := n2l) (cone := cone)
            (lhs := UInt32.ofBitVec lhs) (rhs := UInt32.ofBitVec rhs) (nCone := nCone.toNat) hcl
          rw [take1_toNat_eq (nat_lt_2p32_of_lt_2nv hnv_bd htLit_bd)]
          exact hmem_u
        have hbd_u := lits_bd1 (x1 := lits_l[1]?.getD 0#32) (x2 := lits_l[2]?.getD 0#32)
          (x3 := lits_l[3]?.getD 0#32) hnv_bd htLit_bd
        refine wp_kittenAddClauseJnz hAddClause cxPtr kh subWork subAvail maxV s newW n2l l2n
          cone lits_u (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
          h ext gu_l scr_l P R _ nv 1#32 hmin hhp hbound hext hs_sw hs_av hs_kok
          hs_kh hs_mv hLive_l hlits_u_len (by decide) hbd_u h_ent_u hm_u_w _ ?_ hQ
        intro gu_u scr_u m_u' hLive_u hm_u'
        exact wp_finishSolveRet hSolve cxPtr kh subWork subAvail maxV s newW n2l l2n cone
          lits_u (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat nv.toNat tickLim
          hinv_copy hnv_bd h ext gu_u scr_u R m_u' hmin hhp hbound hext hs_sw hs_av hs_kok
          hs_kh hs_mv hlits_u_len hLive_u hm_u' hQ
    · tactic =>
        have hr_gt : ¬(rhs.toNat ≤ 1) := ‹¬ rhs.toNat ≤ 1›
        obtain ⟨vr, hn2l_r, hvr⟩ := hmap_rhs (Nat.lt_of_not_le hr_gt)
        have hr_n : rhs.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_r).1
        have hrl_eq : (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat =
            2 * vr.toNat + rhs.toNat % 2 :=
          mapLocalLit_toNat hn2l_r (Nat.lt_trans hvr hnv_bd)
        let rlNat := (mapLocalLit n2l (UInt32.ofBitVec rhs)).toNat
        have hrl_bd : rlNat < 2 * nv.toNat := by
          dsimp only [rlNat]; rw [hrl_eq]; exact nat_two_mul_add_mod2_lt hvr
        have htl_xor_bd : tlNat ^^^ 1 < 2 * nv.toNat := by
          dsimp only [tlNat]; rw [htl_eq]; exact lit_xor1_lt_2nv hvt
        have hrl_xor_bd : rlNat ^^^ 1 < 2 * nv.toNat := by
          dsimp only [rlNat]; rw [hrl_eq]; exact lit_xor1_lt_2nv hvr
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
            rw [hpk_r1, hpk_r0, htl_bv, hrl_bv] at hm_r1
            have heq_r1 :
                ((lits_l.set 0 (BitVec.ofNat 32 tlNat)).set 1 (BitVec.ofNat 32 rlNat)) =
                  lits_r1 := by
              rcases lits_l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;>
                simp at hlits_l_len ⊢
              rfl
            rw [heq_r1] at hm_r1
            clear hmlT
            have h_ent_r1 : kittenSemEntails P ((lits_r1.take 2).map BitVec.toNat) := by
              apply kittenSemEntails_of_mem_coneCnfClauses1
              have hcl : CNF.Clause.ofLiterals ([tlNat, rlNat].map dimacsLitOf0) ∈
                  targetClauses1 tlNat rlNat rhs.toNat := by simp [targetClauses1, hr_gt]
              have hmem_r1 := coneTarget_cl_mem (newW := newW) (n2l := n2l) (cone := cone)
                (lhs := UInt32.ofBitVec lhs) (rhs := UInt32.ofBitVec rhs) (nCone := nCone.toNat)
                hcl
              rw [take2_toNat_eq (UInt32.toNat_lt _) (UInt32.toNat_lt _)]
              exact hmem_r1
            have hbd_r1 := lits_bd2 (x2 := lits_l[2]?.getD 0#32) (x3 := lits_l[3]?.getD 0#32)
              hnv_bd htl_bd hrl_bd
            refine wp_kittenAddClauseJnz hAddClause cxPtr kh subWork subAvail maxV s newW n2l
              l2n cone lits_r1 (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
              h ext gu_l scr_l P R _ nv 2#32 hmin hhp hbound hext hs_sw hs_av
              hs_kok hs_kh hs_mv hLive_l hlits_r1_len (by decide) hbd_r1 h_ent_r1
              (by unfold coneMapMem; unfold kittenTargetRest at hm_r1
                  dsimp only [i32] at hm_r1 ⊢; exact kit_sep_of_eq hm_r1 (by ac_rfl)) _ ?_ hQ
            intro gu_r1 scr_r1 m_r1' hLive_r1 hm_r1'
            let lits_r2 : List (BitVec 32) :=
              [BitVec.ofNat 32 (tlNat ^^^ 1), BitVec.ofNat 32 (rlNat ^^^ 1),
                lits_l[2]?.getD 0#32, lits_l[3]?.getD 0#32]
            have hlits_r2_len : lits_r2.length = 4 := rfl
            have hm_r1T : (array (t := i32) s.node_to_local n2l ⋆
                array (t := i32) s.lits_buf lits_r1 ⋆
                kittenTargetRest cxPtr kh subWork subAvail s newW l2n cone h ext gu_r1 scr_r1 R)
                m_r1' := by
              unfold coneMapMem at hm_r1'; unfold kittenTargetRest
              exact kit_sep_of_eq hm_r1' (by ac_rfl)
            clear hm_r1'
            sym =>
              fsteps
              tactic =>
                rename_i pk_r20 hpk_r20 _ _ _ pk_r21 hpk_r21 _ hm_r2
                have htl_lt : tlNat < 2 ^ 32 := UInt32.toNat_lt _
                have hrl_lt : rlNat < 2 ^ 32 := UInt32.toNat_lt _
                rw [hpk_r21, hpk_r20, htl_bv, hrl_bv,
                  show BitVec.ofNat 32 tlNat ^^^ 1#32 = BitVec.ofNat 32 (tlNat ^^^ 1) from
                    bv32_xor1_eq_ofNat htl_lt,
                  show BitVec.ofNat 32 rlNat ^^^ 1#32 = BitVec.ofNat 32 (rlNat ^^^ 1) from
                    bv32_xor1_eq_ofNat hrl_lt,
                  show ((lits_r1.set 0 (BitVec.ofNat 32 (tlNat ^^^ 1))).set 1
                    (BitVec.ofNat 32 (rlNat ^^^ 1))) = lits_r2 by rfl] at hm_r2
                clear hm_r1T
                have h_ent_r2 : kittenSemEntails P ((lits_r2.take 2).map BitVec.toNat) := by
                  apply kittenSemEntails_of_mem_coneCnfClauses1
                  have hcl : CNF.Clause.ofLiterals
                      ([tlNat ^^^ 1, rlNat ^^^ 1].map dimacsLitOf0) ∈
                      targetClauses1 tlNat rlNat rhs.toNat := by simp [targetClauses1, hr_gt]
                  have hmem_r2 := coneTarget_cl_mem (newW := newW) (n2l := n2l) (cone := cone)
                    (lhs := UInt32.ofBitVec lhs) (rhs := UInt32.ofBitVec rhs)
                    (nCone := nCone.toNat) hcl
                  rw [take2_toNat_eq (nat_lt_2p32_of_lt_2nv hnv_bd htl_xor_bd)
                    (nat_lt_2p32_of_lt_2nv hnv_bd hrl_xor_bd)]
                  exact hmem_r2
                have hbd_r2 := lits_bd2 (x2 := lits_l[2]?.getD 0#32) (x3 := lits_l[3]?.getD 0#32)
                  hnv_bd htl_xor_bd hrl_xor_bd
                refine wp_kittenAddClauseJnz hAddClause cxPtr kh subWork subAvail maxV s newW
                  n2l l2n cone lits_r2 (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                  h ext gu_r1 scr_r1 P R _ nv 2#32 hmin hhp hbound hext
                  hs_sw hs_av hs_kok hs_kh hs_mv hLive_r1 hlits_r2_len (by decide) hbd_r2
                  h_ent_r2
                  (by unfold coneMapMem; unfold kittenTargetRest at hm_r2
                      dsimp only [i32] at hm_r2 ⊢; exact kit_sep_of_eq hm_r2 (by ac_rfl))
                  _ ?_ hQ
                intro gu_r2 scr_r2 m_r2' hLive_r2 hm_r2'
                exact wp_finishSolveRet hSolve cxPtr kh subWork subAvail maxV s newW n2l
                  l2n cone lits_r2 (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                  nv.toNat tickLim hinv_copy hnv_bd h ext gu_r2 scr_r2 R m_r2' hmin hhp
                  hbound hext hs_sw hs_av hs_kok hs_kh hs_mv hlits_r2_len hLive_r2 hm_r2' hQ

/-! ## Gate Clause Loop Helper -/

private theorem wp_refute_kitten_loop {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hFill : Γ.Has "cec_fill_gate_lits" cecFillGateLitsSpec)
    (hAddClause : Γ.Has "kitten_add_clause" kittenAddClauseSpec)
    (hSolve : Γ.Has "kitten_solve" kittenSolveSpec)
    (cxPtr kh subWork : BitVec 64) (subAvail : Nat) (s : CecCtxState)
    (newW : List (BitVec 64)) (n2l l2n cone lits : List (BitVec 32))
    (h1 : FullHdr) (ext : List (BitVec 64)) (gu1 scr1 : List (BitVec 32))
    (lhs rhs nCone nv : BitVec 32) (tickLim : BitVec 64) (R : Mem 64 → Prop) (m1 : Mem 64)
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
    (hs_kh : s.kissat_hdr = kh)
    (hlits_len : lits.length = 4)
    (hLive1 : KittenLive
      (coneKittenPred newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat)
      h1 kh (subAvail - 2304) s.kitten_max_v.toNat nv.toNat gu1 scr1)
    (hm1_ptrs : (Eq ((toCecCtx s).At cxPtr) ⋆
      array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
      array (t := i32) s.local_to_node l2n ⋆ array (t := i32) s.cone_buf cone ⋆
      array (t := i32) s.lits_buf lits ⋆ array64 subWork ext ⋆ Eq (h1.At kh) ⋆
      kittenWorkMem h1 kh (subAvail - 2304) gu1 scr1 ⋆ R) m1)
    (hQ : ∀ (ok : Bool) (lits' : List (BitVec 32)) (m' : Mem 64),
      lits'.length = 4 →
      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s.kitten_ok != 0#32) s.kissat_hdr s.kitten_max_v.toNat ⋆ R) m' →
      (ok = true →
        (coneCnf1 newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat).Unsat) →
      Q (ok, ()) m') :
    wp Γ Q X
      (refuteKittenLoopExpr lhs rhs nCone tickLim kh
        s.lits_buf s.cone_buf s.new_aig s.node_to_local) m1 := by
  let P := coneKittenPred newW n2l cone (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
  unfold refuteKittenLoopExpr
  fwhile (proj := fun st : Tup Val [i32] => st)
    (μ := fun st => nCone.toNat - st.1.toNat)
    (inv := fun st => st.1.toNat ≤ nCone.toNat)
    (mem := fun _ ml =>
      ∃ gu_l scr_l lits_l, lits_l.length = 4 ∧
        KittenLive P h1 kh (subAvail - 2304) s.kitten_max_v.toNat nv.toNat gu_l scr_l ∧
        (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits_l ⋆
          array64 subWork ext ⋆ Eq (h1.At kh) ⋆
          kittenWorkMem h1 kh (subAvail - 2304) gu_l scr_l ⋆ R) ml)
    (R := emp)
  · sym =>
      fsteps_nogrp
      · tactic => exact Nat.zero_le _
      · tactic =>
          rw [Std.ExtHashMap.sep_emp]
          refine ⟨gu1, scr1, lits, hlits_len, hLive1, ?_⟩
          unfold coneMapMem
          rw [cecCtxMem_eq_At]
          exact kit_perm_loop_init hm1_ptrs
  · rename_i J2 st ml hi_le hml_emp ih
    rcases st with ⟨i, ⟨⟩⟩
    rw [Std.ExtHashMap.sep_emp] at hml_emp
    rcases hml_emp with ⟨gu_l, scr_l, lits_l, hlits_l_len, hLive_l, hml⟩
    sym =>
      fstep; fstep
      · tactic =>
          have hi_lt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
          rcases hinv with ⟨hncap_le, hnc_le, hlhs_ge, hpm, hgv, hmap, _, _, _⟩
          obtain ⟨nd, l0, l1, hcone_i, hnewW_nd, ⟨vo, hn2l_o, hvo⟩,
            ⟨va, hn2l_a, hva⟩, ⟨vb, hn2l_b, hvb⟩⟩ := hmap i.toNat hi_lt
          have hi_cone : i.toNat < cone.length := (List.getElem?_eq_some_iff.mp hcone_i).1
          have hcone_get : cone[i.toNat]'hi_cone = nd :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hi_cone, hcone_i])
          have hcone_get' : ∀ h_, cone[i.toNat]'h_ = nd := fun _ => hcone_get
          have hnd_w : nd.toNat < newW.length := (List.getElem?_eq_some_iff.mp hnewW_nd).1
          have hnd_n : nd.toNat < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_o).1
          have ha_n : l0.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_a).1
          have hb_n : l1.toNat / 2 < n2l.length := (List.getElem?_eq_some_iff.mp hn2l_b).1
          have hvo_lt : (n2l[nd.toNat]?.getD 0#32).toNat < 0x80000000 := by
            rw [hn2l_o, Option.getD_some]; exact Nat.lt_trans hvo hnv_bd
          have hva_lt : (n2l[l0.toNat / 2]?.getD 0#32).toNat < 0x80000000 := by
            rw [hn2l_a, Option.getD_some]; exact Nat.lt_trans hva hnv_bd
          have hvb_lt : (n2l[l1.toNat / 2]?.getD 0#32).toNat < 0x80000000 := by
            rw [hn2l_b, Option.getD_some]; exact Nat.lt_trans hvb hnv_bd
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
          have ha_eq : (mapLocalLit n2l l0).toNat = 2 * va.toNat + l0.toNat % 2 :=
            mapLocalLit_toNat hn2l_a (Nat.lt_trans hva hnv_bd)
          have hb_eq : (mapLocalLit n2l l1).toNat = 2 * vb.toNat + l1.toNat % 2 :=
            mapLocalLit_toNat hn2l_b (Nat.lt_trans hvb hnv_bd)
          let oLoc := 2 * vo.toNat
          let aLoc := 2 * va.toNat + l0.toNat % 2
          let bLoc := 2 * vb.toNat + l1.toNat % 2
          have ho_bd : oLoc < 2 * nv.toNat := Nat.mul_lt_mul_of_pos_left hvo (by decide)
          have ho_xor_bd : oLoc ^^^ 1 < 2 * nv.toNat := by
            have : oLoc = 2 * vo.toNat + 0 % 2 := rfl
            rw [this]; exact lit_xor1_lt_2nv hvo
          have ha_bd : aLoc < 2 * nv.toNat := nat_two_mul_add_mod2_lt hva
          have ha_xor_bd : aLoc ^^^ 1 < 2 * nv.toNat := lit_xor1_lt_2nv hva
          have hb_bd : bLoc < 2 * nv.toNat := nat_two_mul_add_mod2_lt hvb
          have hb_xor_bd : bLoc ^^^ 1 < 2 * nv.toNat := lit_xor1_lt_2nv hvb
          let l3 := lits_l[3]?.getD 0#32
          let lits_f : List (BitVec 32) :=
            [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 aLoc, BitVec.ofNat 32 bLoc, l3]
          have hlits_f_len : lits_f.length = 4 := rfl
          unfold coneMapMem at hml
          sym =>
            fsteps
            fcall! hFill
            tactic =>
              rw [hcone_get', hdec, ho_eq, ha_eq, hb_eq] at hm
              clear hml
              sym =>
                fsteps
                tactic =>
                  have h_cl_mem : ∀ cl ∈ andGateClauses1 oLoc aLoc bLoc,
                      cl ∈ coneCnfClauses1 newW n2l cone
                        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat :=
                    fun cl hcl =>
                      coneGate_cl_mem (lhs := UInt32.ofBitVec lhs)
                        (rhs := UInt32.ofBitVec rhs) hi_lt
                        (by dsimp only; rw [hnd_getD, hdec, ho_eq, ha_eq, hb_eq]; exact hcl)
                  have ho_lt : oLoc < 2 ^ 32 := nat_lt_2p32_of_lt_2nv hnv_bd ho_bd
                  have ha_lt : aLoc < 2 ^ 32 := nat_lt_2p32_of_lt_2nv hnv_bd ha_bd
                  have hb_lt : bLoc < 2 ^ 32 := nat_lt_2p32_of_lt_2nv hnv_bd hb_bd
                  have hox_lt : oLoc ^^^ 1 < 2 ^ 32 := nat_lt_2p32_of_lt_2nv hnv_bd ho_xor_bd
                  have hax_lt : aLoc ^^^ 1 < 2 ^ 32 := nat_lt_2p32_of_lt_2nv hnv_bd ha_xor_bd
                  have hbx_lt : bLoc ^^^ 1 < 2 ^ 32 := nat_lt_2p32_of_lt_2nv hnv_bd hb_xor_bd
                  have h_ent1 : kittenSemEntails P ((lits_f.take 2).map BitVec.toNat) := by
                    apply kittenSemEntails_of_mem_coneCnfClauses1
                    have hcl : CNF.Clause.ofLiterals ([oLoc ^^^ 1, aLoc].map dimacsLitOf0) ∈
                        andGateClauses1 oLoc aLoc bLoc := by simp [andGateClauses1]
                    rw [take2_toNat_eq hox_lt ha_lt]
                    exact h_cl_mem _ hcl
                  have hbd1 := lits_bd2 (x2 := BitVec.ofNat 32 bLoc) (x3 := l3)
                    hnv_bd ho_xor_bd ha_bd
                  refine wp_kittenAddClauseJnz hAddClause cxPtr kh subWork subAvail
                    s.kitten_max_v.toNat s newW n2l l2n cone lits_f
                    (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                    h1 ext gu_l scr_l P R _ nv 2#32 hmin hhp hbound hext
                    hs_sw hs_av hs_kok hs_kh rfl hLive_l hlits_f_len (by decide)
                    hbd1 h_ent1
                    (by unfold coneMapMem
                        rw [show h1.At kh = h1.toBytes.At kh from rfl]
                        dsimp only [lits_f, oLoc, aLoc, bLoc, l3]
                        exact kit_sep_of_eq hm (by ac_rfl)) _ ?_ hQ
                  intro gu1' scr1' m1' hLive1' hm1'
                  let lits_f2 : List (BitVec 32) :=
                    [BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 bLoc,
                      BitVec.ofNat 32 bLoc, l3]
                  have hlits_f2_len : lits_f2.length = 4 := rfl
                  have hm1'L : (array (t := i32) s.lits_buf lits_f ⋆
                      kittenLitsRest cxPtr kh subWork subAvail s newW n2l l2n cone
                        h1 ext gu1' scr1' R) m1' := by
                    unfold kittenLitsRest; exact kit_sep_of_eq hm1' (by ac_rfl)
                  clear hm1'
                  sym =>
                    fsteps
                    tactic =>
                      rename_i pk1' hpk1' _ hm1''
                      rw [hpk1',
                        show lits_f.set 1 (BitVec.ofNat 32 (2 * vb.toNat + l1.toNat % 2)) =
                          lits_f2 by rfl] at hm1''
                      clear hm1'L
                      have h_ent2 : kittenSemEntails P
                          ((lits_f2.take 2).map BitVec.toNat) := by
                        apply kittenSemEntails_of_mem_coneCnfClauses1
                        have hcl : CNF.Clause.ofLiterals
                            ([oLoc ^^^ 1, bLoc].map dimacsLitOf0) ∈
                            andGateClauses1 oLoc aLoc bLoc := by simp [andGateClauses1]
                        rw [take2_toNat_eq hox_lt hb_lt]
                        exact h_cl_mem _ hcl
                      have hbd2 := lits_bd2 (x2 := BitVec.ofNat 32 bLoc) (x3 := l3)
                        hnv_bd ho_xor_bd hb_bd
                      refine wp_kittenAddClauseJnz hAddClause cxPtr kh subWork subAvail
                        s.kitten_max_v.toNat s newW n2l l2n cone lits_f2
                        (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                        h1 ext gu1' scr1' P R _ nv 2#32 hmin hhp hbound hext
                        hs_sw hs_av hs_kok hs_kh rfl hLive1' hlits_f2_len (by decide)
                        hbd2 h_ent2
                        (by unfold kittenLitsRest at hm1''; dsimp only [i32] at hm1'' ⊢
                            exact kit_sep_of_eq hm1'' (by ac_rfl)) _ ?_ hQ
                      intro gu2' scr2' m2' hLive2' hm2'
                      let lits_f3 : List (BitVec 32) :=
                        [BitVec.ofNat 32 oLoc, BitVec.ofNat 32 (aLoc ^^^ 1),
                          BitVec.ofNat 32 (bLoc ^^^ 1), l3]
                      have hlits_f3_len : lits_f3.length = 4 := rfl
                      have hm2'L : (array (t := i32) s.lits_buf lits_f2 ⋆
                          kittenLitsRest cxPtr kh subWork subAvail s newW n2l l2n cone
                            h1 ext gu2' scr2' R) m2' := by
                        unfold kittenLitsRest; exact kit_sep_of_eq hm2' (by ac_rfl)
                      clear hm2'
                      sym =>
                        fsteps
                        tactic =>
                          rename_i pk20 hpk20 _ _ _ pk21 hpk21 _ _ _ pk22 hpk22 _ hm2''
                          have hhd0 : ([BitVec.ofNat 32 (oLoc ^^^ 1), BitVec.ofNat 32 bLoc,
                              BitVec.ofNat 32 bLoc, l3][0] : BitVec 32) =
                            BitVec.ofNat 32 (oLoc ^^^ 1) := rfl
                          have hx0 : BitVec.ofNat 32 (oLoc ^^^ 1) ^^^ 1#32 =
                              BitVec.ofNat 32 ((oLoc ^^^ 1) ^^^ 1) := bv32_xor1_eq_ofNat hox_lt
                          have hx1 : BitVec.ofNat 32 (2 * va.toNat + l0.toNat % 2) ^^^ 1#32 =
                              BitVec.ofNat 32 (aLoc ^^^ 1) := bv32_xor1_eq_ofNat ha_lt
                          have hx2 : BitVec.ofNat 32 (2 * vb.toNat + l1.toNat % 2) ^^^ 1#32 =
                              BitVec.ofNat 32 (bLoc ^^^ 1) := bv32_xor1_eq_ofNat hb_lt
                          have hset3 : ((lits_f2.set 0 (BitVec.ofNat 32 oLoc)).set 1
                              (BitVec.ofNat 32 (aLoc ^^^ 1))).set 2
                              (BitVec.ofNat 32 (bLoc ^^^ 1)) = lits_f3 := rfl
                          rw [hpk22, hpk21, hpk20, hhd0, hx0, hx1, hx2,
                            Nat.xor_assoc, show (1 : Nat) ^^^ 1 = 0 by decide, Nat.xor_zero,
                            hset3] at hm2''
                          clear hm2'L
                          have h_ent3 : kittenSemEntails P
                              ((lits_f3.take 3).map BitVec.toNat) := by
                            apply kittenSemEntails_of_mem_coneCnfClauses1
                            have hcl : CNF.Clause.ofLiterals
                                ([oLoc, aLoc ^^^ 1, bLoc ^^^ 1].map dimacsLitOf0) ∈
                                andGateClauses1 oLoc aLoc bLoc := by simp [andGateClauses1]
                            rw [take3_toNat_eq ho_lt hax_lt hbx_lt]
                            exact h_cl_mem _ hcl
                          have hbd3 := lits_bd3 (x3 := l3) hnv_bd ho_bd ha_xor_bd hb_xor_bd
                          refine wp_kittenAddClauseJnz hAddClause cxPtr kh subWork subAvail
                            s.kitten_max_v.toNat s newW n2l l2n cone lits_f3
                            (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                            h1 ext gu2' scr2' P R _ nv 3#32 hmin hhp hbound hext
                            hs_sw hs_av hs_kok hs_kh rfl hLive2' hlits_f3_len (by decide)
                            hbd3 h_ent3
                            (by unfold kittenLitsRest at hm2''; dsimp only [i32] at hm2'' ⊢
                                exact kit_sep_of_eq hm2'' (by ac_rfl)) _ ?_ hQ
                          intro gu3' scr3' m3' hLive3' hm3'
                          have hi1 := bv32_add1_lt_kit hi_lt
                          sym =>
                            fsteps
                            · tactic =>
                                rw [hi1]; exact Nat.sub_succ_lt_self nCone.toNat i.toNat hi_lt
                            · tactic => rw [hi1]; exact Nat.succ_le_of_lt hi_lt
                            · tactic =>
                                rw [Std.ExtHashMap.sep_emp]
                                exact ⟨gu3', scr3', lits_f3, hlits_f3_len, hLive3', hm3'⟩
      · tactic =>
          exact wp_refute_kitten_target hAddClause hSolve cxPtr kh subWork subAvail
            s.kitten_max_v.toNat s newW n2l l2n cone lits_l h1 ext gu_l scr_l lhs rhs
            nCone nv tickLim R ml hinv hnv_bd hmin hhp hbound hext hs_sw hs_av hs_kok
            hs_kh rfl hlits_l_len hLive_l hml hQ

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
  have hm_guard : (Eq ((toCecCtx s).At cxPtr) ⋆ kittenGuardRest s newW n2l l2n cone lits R) m := by
    unfold coneMapMem at hm; rw [cecCtxMem_eq_At] at hm; unfold kittenGuardRest
    exact kit_sep_of_eq hm (by ac_rfl)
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
        have hnv_pos : 0 < nv.toNat :=
          Nat.pos_of_ne_zero fun h => hnv_ne (BitVec.eq_of_toNat_eq h)
        have hnv_le_max : nv.toNat ≤ s.kitten_max_v.toNat :=
          Nat.le_of_not_lt ‹¬ s.kitten_max_v.toNat < nv.toNat›
        have hnv_le_k6 : nv.toNat ≤ 8192 := Nat.le_of_not_lt ‹¬ 8192 < nv.toNat›
        have hnv_bd : nv.toNat < 0x80000000 := Nat.lt_of_le_of_lt hnv_le_k6 (by decide)
        have hkok_t : (s.kitten_ok != 0#32) = true := by simp [hkok_ne]
        let subAvail := s.work_end.toNat - s.sub_work.toNat
        have hm_sub : (cecKittenMem s.sub_work subAvail s.kissat_hdr s.kitten_max_v.toNat ⋆
            (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆ R)) m := by
          have hm1 : (cecSubWorkMem s.sub_work subAvail (s.kitten_ok != 0#32)
              s.kissat_hdr s.kitten_max_v.toNat ⋆
              (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆ R)) m :=
            kit_sep_of_eq hm (by ac_rfl)
          unfold cecSubWorkMem at hm1
          rw [hkok_t] at hm1
          simp only [↓reduceIte] at hm1
          exact hm1
        clear hm hm_guard
        obtain ⟨h, ext, gu, scr, hmin, hhp, hbound, hext, hkhdr, hgu_len, hscr_len, hm_work⟩ :=
          cecKittenMem_split_work hm_sub
        let kh := s.kissat_hdr
        have hm_fuel : (Eq (h.At kh) ⋆ kittenWorkMem h kh (subAvail - 2304) gu scr ⋆
            kittenFuelRest cxPtr s newW n2l l2n cone lits ext R) m := by
          unfold kittenFuelRest; exact kit_sep_of_eq hm_work (by ac_rfl)
        clear hm_sub hm_work
        sym =>
          fsteps
          tactic =>
            rename_i mf hmf
            let h1 := h.set_fuel 1000000#64
            have h1_set : h1 = { h with fuel := 1000000#64 } := by cases h; rfl
            have hkhdr1 : KittenHdrOk h1 kh (subAvail - 2304) s.kitten_max_v.toNat :=
              h1_set ▸ kittenHdrOk_with_fuel hkhdr 1000000#64
            have hscr_len1 : scr.length = h1.scratch_cap.toNat := by rw [h1_set]; exact hscr_len
            have h_hdr_slice : bytes kh h1.toBytes =
                (bytes (kh + 432#64) (Int.toBytes 8 h1.glue_used.toInt) ⋆
                  (bytes kh (h1.toBytes.take 432) ⋆
                    bytes (kh + 440#64) (h1.toBytes.drop 440))) := by
              have hs := FC.bytes_slice kh h1.toBytes 432 8
                (by rw [h1.toBytes_length]; decide) (by rw [h1.toBytes_length]; decide)
              rw [h1.slice_glue_used] at hs
              exact hs
            let R_kh_tail : Mem 64 → Prop :=
              (bytes kh (h1.toBytes.take 432) ⋆ bytes (kh + 440#64) (h1.toBytes.drop 440)) ⋆
              (region (kh + 1152#64) (h1.glue_used.toNat - (kh.toNat + 1152)) ⋆
                region (h1.glue_used + 256#64)
                  (h1.scratch_buf.toNat - (h1.glue_used.toNat + 256)) ⋆
                array (t := i32) h1.scratch_buf scr ⋆
                region (h1.scratch_buf + BitVec.ofNat 64 (4 * h1.scratch_cap.toNat))
                  ((kh.toNat + (subAvail - 2304)) -
                    (h1.scratch_buf.toNat + 4 * h1.scratch_cap.toNat))) ⋆
              kittenFuelRest cxPtr s newW n2l l2n cone lits ext R
            have hm_gu : (bytes (kh + 432#64) (Int.toBytes 8 h1.glue_used.toInt) ⋆
                array (t := i32) h1.glue_used gu ⋆ R_kh_tail) mf := by
              rw [show kittenWorkMem h kh (subAvail - 2304) gu scr =
                  kittenWorkMem h1 kh (subAvail - 2304) gu scr from by rw [h1_set]; rfl] at hmf
              unfold kittenWorkMem at hmf
              rw [FC.eq_At_eq_bytes, h_hdr_slice] at hmf
              dsimp only [R_kh_tail]
              exact kit_perm_gu hmf
            clear hm_fuel hmf
            sym =>
              fsteps
              tactic =>
                rename_i m0 gu' hgu' _ hm0
                rw [hgu'] at hm0
                let gu0 := gu.set 33 0xFFFFFFFF#32
                have hgu0_len : gu0.length = 64 := by simp [gu0, hgu_len]
                have hgu0_33 : gu0[33]? = some 0xFFFFFFFF#32 := by simp [gu0, hgu_len]
                have hm0_kit : (Eq (h1.At kh) ⋆ kittenWorkMem h1 kh (subAvail - 2304) gu0 scr ⋆
                    (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
                      array64 s.sub_work ext ⋆ R)) m0 := by
                  dsimp only [R_kh_tail] at hm0
                  unfold kittenFuelRest at hm0
                  unfold kittenWorkMem
                  have hm1 : ((bytes (kh + 432#64) (Int.toBytes 8 h1.glue_used.toInt) ⋆
                      (bytes kh (h1.toBytes.take 432) ⋆
                        bytes (kh + 440#64) (h1.toBytes.drop 440))) ⋆
                      (region (kh + 1152#64) (h1.glue_used.toNat - (kh.toNat + 1152)) ⋆
                        array (t := i32) h1.glue_used gu0 ⋆
                        region (h1.glue_used + 256#64)
                          (h1.scratch_buf.toNat - (h1.glue_used.toNat + 256)) ⋆
                        array (t := i32) h1.scratch_buf scr ⋆
                        region (h1.scratch_buf + BitVec.ofNat 64 (4 * h1.scratch_cap.toNat))
                          ((kh.toNat + (subAvail - 2304)) -
                            (h1.scratch_buf.toNat + 4 * h1.scratch_cap.toNat))) ⋆
                      (coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
                        array64 s.sub_work ext ⋆ R)) m0 :=
                    kit_perm_gu_back hm0
                  rw [← h_hdr_slice, ← FC.eq_At_eq_bytes] at hm1
                  exact hm1
                clear hm0 hm_gu R_kh_tail
                refine LeanQbe.T.wp_call_of_spec _ _ (hInit _ _ _ _ ?_)
                dsimp only [vals, Arg.val]
                refine ⟨h1, subAvail - 2304, s.kitten_max_v.toNat, gu0, scr,
                  coneMapMem cxPtr s newW n2l l2n cone ⋆ array (t := i32) s.lits_buf lits ⋆
                    array64 s.sub_work ext ⋆ R,
                  hkhdr1, hnv_le_max, hgu0_len, hscr_len1,
                  kittenHwmClean_of_ff hgu0_33, hm0_kit, ?_⟩
                intro gu1 scr1 m1 hLive_all hm1
                let P := coneKittenPred newW n2l cone
                  (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) nCone.toNat
                have hLive1 : KittenLive P h1 kh (subAvail - 2304)
                    s.kitten_max_v.toNat nv.toNat gu1 scr1 :=
                  hLive_all P
                have hm1_ptrs : (Eq ((toCecCtx s).At cxPtr) ⋆
                    array64 s.new_aig newW ⋆ array (t := i32) s.node_to_local n2l ⋆
                    array (t := i32) s.local_to_node l2n ⋆
                    array (t := i32) s.cone_buf cone ⋆
                    array (t := i32) s.lits_buf lits ⋆ array64 s.sub_work ext ⋆
                    Eq (h1.At kh) ⋆
                    kittenWorkMem h1 kh (subAvail - 2304) gu1 scr1 ⋆ R) m1 := by
                  unfold coneMapMem at hm1
                  rw [cecCtxMem_eq_At] at hm1
                  exact kit_sep_of_eq hm1 (by ac_rfl)
                clear hm1 hm0_kit
                sym =>
                  fsteps_nogrp
                  tactic =>
                    exact wp_refute_kitten_loop hFill hAddClause hSolve cxPtr kh s.sub_work
                      subAvail s newW n2l l2n cone lits h1 ext gu1 scr1 lhs rhs nCone nv
                      tickLim R m1 hinv hnv_bd hmin hhp hbound hext rfl rfl hkok_ne rfl
                      hlits_len hLive1 hm1_ptrs hQ

end LeanQbe.T.Examples.Cec.Proofs.ConeSat
