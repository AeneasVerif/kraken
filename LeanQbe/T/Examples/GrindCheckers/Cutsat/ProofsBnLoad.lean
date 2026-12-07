/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnHelpers
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# FrameCalc WP Proof for `lia_load_prob_bn` (`GrindCheckers.Cutsat.ProofsBnLoad`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `lia_load_prob_bn_wp`: Mode 1 (`LcnfC0BigNum`) problem loader soundness.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Slot, Splice & Decoder Helpers -/

private theorem list_set01_eq_bn {α : Type _} (xs : List α) (a b : α) (h : 2 ≤ xs.length) :
    (xs.set 0 a).set 1 b = a :: b :: xs.drop 2 := by
  cases xs with
  | nil => simp at h
  | cons x r =>
    cases r with
    | nil => simp at h
    | cons y t => rfl

private theorem sbnSlotWf_copy_from_wf (src dst : List (BitVec 64)) (maxLimbs : Nat)
    (hsrcWf : sbnSlotWf src 0 maxLimbs) (hdstLen : maxLimbs + 2 ≤ dst.length) :
    let h0 := src.getD 0 0#64
    let h1 := src.getD 1 0#64
    let res := h0 :: h1 :: ((src.drop 2).take h1.toNat ++ (dst.drop 2).drop h1.toNat)
    res.length = dst.length ∧
    sbnSlotWf res 0 maxLimbs ∧
    decodeSbnAt res 0 = decodeSbnAt src 0 := by
  rcases hsrcWf with ⟨hsrcLen, hneg, hle, hz, hnz⟩
  simp only [Nat.zero_add] at hsrcLen hle hz hnz
  dsimp only
  let h0 := src.getD 0 0#64
  let h1 := src.getD 1 0#64
  have hh1Le : h1.toNat ≤ maxLimbs := hle
  let body := (src.drop 2).take h1.toNat ++ (dst.drop 2).drop h1.toNat
  let res := h0 :: h1 :: body
  have htakeLen : ((src.drop 2).take h1.toNat).length = h1.toNat := by
    rw [List.length_take_of_le (by simp; omega)]
  have hresLen : res.length = dst.length := by
    simp only [res, body, List.length_cons, List.length_append, htakeLen, List.length_drop]
    omega
  have htakeEq : body.take h1.toNat = (src.drop 2).take h1.toNat := by
    dsimp only [body]
    rw [List.take_append_of_le_length (by rw [htakeLen]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  refine ⟨hresLen, ⟨by rw [hresLen]; omega, hneg, hle, hz, fun hpos => ?_⟩, ?_⟩
  · change res.getD (0 + 2 + h1.toNat - 1) 0#64 ≠ 0#64
    have hpos' : 0 < h1.toNat := hpos
    have hidx : 0 + 2 + h1.toNat - 1 = (h1.toNat - 1) + 2 := by omega
    rw [hidx]
    simp only [res, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    have hlt : h1.toNat - 1 < body.length := by
      simp only [body, List.length_append, htakeLen]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    dsimp only [body]
    rw [List.getElem_append_left (by rw [htakeLen]; omega), List.getElem_take, List.getElem_drop]
    have hsrcPos : 2 + (h1.toNat - 1) < src.length := by omega
    have hsrcIdx : 2 + h1.toNat - 1 = 2 + (h1.toNat - 1) := by omega
    have hnz' := hnz hpos'
    rw [hsrcIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsrcPos,
      Option.getD_some] at hnz'
    exact hnz'
  · change decodeSbnAt (h0 :: h1 :: body) 0 = decodeSbnAt src 0
    rw [decodeSbnAt_cons2, htakeEq]
    rfl

private theorem bnFact_set_kind_preserves_other (fs : List (BitVec 64))
    (nVars maxLimbs ss fstr i idx : Nat) (kind : BitVec 64)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hidx : idx < i) (hiBnd : (i + 1) * fstr ≤ fs.length)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    bnFactSlotsWf (fs.set (i * fstr) kind) nVars maxLimbs ss fstr idx ∧
    decodeBnFact (fs.set (i * fstr) kind) nVars ss fstr idx =
      decodeBnFact fs nVars ss fstr idx := by
  have hle : (idx + 1) * fstr ≤ i * fstr := Nat.mul_le_mul_right fstr (by omega)
  have hlen : (idx + 1) * fstr ≤ (fs.set (i * fstr) kind).length := by
    have : i * fstr ≤ (i + 1) * fstr := Nat.mul_le_mul_right fstr (by omega)
    simp; omega
  have heq : ∀ k, k < fstr →
      (fs.set (i * fstr) kind).getD (idx * fstr + k) 0#64 = fs.getD (idx * fstr + k) 0#64 := by
    intro k hk
    have h1 : (idx + 1) * fstr = idx * fstr + fstr := Nat.succ_mul idx fstr
    have h2 : i * fstr ≤ (i + 1) * fstr := Nat.mul_le_mul_right fstr (by omega)
    have hlt : idx * fstr + k < fs.length := by omega
    have hne : i * fstr ≠ idx * fstr + k := by omega
    simp [List.getD_eq_getElem?_getD, hlt, List.getElem_set_ne hne]
  exact ⟨bnFactSlotsWf_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hlen heq hwf,
    decodeBnFact_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hlen heq hwf⟩

private theorem bnFact_splice_preserves_other (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr i off : Nat)
    (hss : ss = maxLimbs + 2) (hfstr : fstr = 1 + (nVars + 2) * ss)
    (hy : ys.length = ss) (hoffLo : i * fstr + 1 ≤ off) (hoffHi : off + ss ≤ fs.length) :
    let fs' := fs.take off ++ ys ++ fs.drop (off + ss)
    fs'.length = fs.length ∧
    fs'.getD (i * fstr) 0#64 = fs.getD (i * fstr) 0#64 ∧
    (∀ idx, idx < i → bnFactSlotsWf fs nVars maxLimbs ss fstr idx →
      bnFactSlotsWf fs' nVars maxLimbs ss fstr idx ∧
      decodeBnFact fs' nVars ss fstr idx = decodeBnFact fs nVars ss fstr idx) := by
  dsimp only
  have hlen := list_splice_length fs ys off ss hoffHi hy
  refine ⟨hlen, list_splice_getD_lt fs ys off ss (i * fstr) hoffHi (by omega),
    fun idx hidx hwf => ?_⟩
  have hle : (idx + 1) * fstr ≤ i * fstr := Nat.mul_le_mul_right fstr (by omega)
  have hidxLen : (idx + 1) * fstr ≤ (fs.take off ++ ys ++ fs.drop (off + ss)).length := by
    rw [hlen]; omega
  have heq : ∀ k, k < fstr →
      (fs.take off ++ ys ++ fs.drop (off + ss)).getD (idx * fstr + k) 0#64 =
        fs.getD (idx * fstr + k) 0#64 := by
    intro k hk
    have h1 : (idx + 1) * fstr = idx * fstr + fstr := Nat.succ_mul idx fstr
    exact list_splice_getD_lt fs ys off ss (idx * fstr + k) hoffHi (by omega)
  exact ⟨bnFactSlotsWf_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hidxLen heq hwf,
    decodeBnFact_of_eq_region fs _ nVars maxLimbs ss fstr idx hss hfstr hidxLen heq hwf⟩

private theorem bnFact_splice_slot_wf (fs ys : List (BitVec 64))
    (maxLimbs ss base slotIdx : Nat)
    (hss : ss = maxLimbs + 2) (hb : base + 1 + slotIdx * ss + ss ≤ fs.length)
    (hy : ys.length = ss) (hyWf : sbnSlotWf ys 0 maxLimbs) :
    let off := base + 1 + slotIdx * ss
    let fs' := fs.take off ++ ys ++ fs.drop (off + ss)
    sbnSlotWf fs' off maxLimbs ∧
    decodeSbnAt fs' off = decodeSbnAt ys 0 ∧
    (∀ k, k ≠ slotIdx → sbnSlotWf fs (base + 1 + k * ss) maxLimbs →
      sbnSlotWf fs' (base + 1 + k * ss) maxLimbs ∧
      decodeSbnAt fs' (base + 1 + k * ss) = decodeSbnAt fs (base + 1 + k * ss)) := by
  dsimp only
  refine ⟨sbnSlotWf_splice_self fs ys _ maxLimbs ss hss hb hy hyWf,
    decodeSbnAt_splice_self fs ys _ maxLimbs ss hss hb hy hyWf, fun k hne hwf => ?_⟩
  have hdisj :
      (base + 1 + k * ss) + maxLimbs + 2 ≤ base + 1 + slotIdx * ss ∨
      base + 1 + slotIdx * ss + ss ≤ base + 1 + k * ss := by
    by_cases hlt : k < slotIdx
    · left
      have h1 : (k + 1) * ss ≤ slotIdx * ss := Nat.mul_le_mul_right ss (by omega)
      have h2 : (k + 1) * ss = k * ss + ss := Nat.succ_mul k ss
      omega
    · right
      have h1 : (slotIdx + 1) * ss ≤ k * ss := Nat.mul_le_mul_right ss (by omega)
      have h2 : (slotIdx + 1) * ss = slotIdx * ss + ss := Nat.succ_mul slotIdx ss
      omega
  exact ⟨sbnSlotWf_splice_disjoint fs ys _ ss _ maxLimbs hb hy hdisj hwf,
    decodeSbnAt_splice_disjoint fs ys _ ss _ maxLimbs hb hy hdisj hwf⟩

private theorem decodeBnFact_coeffs_splice (fs ys : List (BitVec 64))
    (nVars maxLimbs ss fstr idx vr : Nat)
    (hss : ss = maxLimbs + 2) (hvr : vr < nVars)
    (hb : idx * fstr + 1 + (2 + vr) * ss + ss ≤ fs.length)
    (hy : ys.length = ss) (hyWf : sbnSlotWf ys 0 maxLimbs)
    (hwf : bnFactSlotsWf fs nVars maxLimbs ss fstr idx) :
    let off := idx * fstr + 1 + (2 + vr) * ss
    let fs' := fs.take off ++ ys ++ fs.drop (off + ss)
    (decodeBnFact fs' nVars ss fstr idx).coeffs =
      (decodeBnFact fs nVars ss fstr idx).coeffs.set vr (decodeSbnAt ys 0) := by
  dsimp only
  have hsp := bnFact_splice_slot_wf fs ys maxLimbs ss (idx * fstr) (2 + vr) hss hb hy hyWf
  apply List.ext_getElem
  · simp [decodeBnFact]
  · intro k hk1 hk2
    simp only [decodeBnFact, List.length_map, List.length_range] at hk1
    by_cases heq : k = vr
    · subst heq
      simp only [decodeBnFact, List.getElem_map, List.getElem_range, List.getElem_set_self]
      exact hsp.2.1
    · simp only [decodeBnFact, List.getElem_map, List.getElem_range,
        List.getElem_set_ne (Ne.symm heq)]
      exact (hsp.2.2 (2 + k) (by omega) (hwf (2 + k) (by omega))).2

private theorem decodeBnFact_holds_of_hyp (ctx : Context) (fs : List (BitVec 64))
    (nVars ss fstr idx : Nat) (h : LiaHyp)
    (hkind : (fs.getD (idx * fstr) 0#64).toNat = h.kind)
    (hkindLe : h.kind ≤ 2)
    (hdivPos : h.kind = 2 → 0 < h.div)
    (hdiv : decodeSbnAt fs (idx * fstr + 1) = Int.ofNat h.div)
    (hconst : decodeSbnAt fs (idx * fstr + 1 + ss) = h.const)
    (hdot : dotEval ctx (decodeBnFact fs nVars ss fstr idx).coeffs =
      evalTermsList ctx 0 h.terms)
    (hholds : h.holds ctx) :
    (decodeBnFact fs nVars ss fstr idx).holds ctx := by
  have heval : (decodeBnFact fs nVars ss fstr idx).eval ctx =
      evalTermsList ctx h.const h.terms := by
    unfold Fact.eval decodeBnFact
    dsimp only
    rw [hconst, evalTermsList_add_const ctx h.const h.terms]
    simpa [decodeBnFact] using congrArg (h.const + ·) hdot
  unfold Fact.holds
  unfold LiaHyp.holds at hholds
  dsimp only at hholds
  have hk : (decodeBnFact fs nVars ss fstr idx).kind = h.kind := hkind
  have hd : (decodeBnFact fs nVars ss fstr idx).div = Int.ofNat h.div := hdiv
  rw [hk, hd, heval]
  by_cases h0 : h.kind = 0
  · simp [h0] at hholds ⊢; exact hholds
  · by_cases h1 : h.kind = 1
    · simp [h1] at hholds ⊢; exact hholds
    · have h2 : h.kind = 2 := by omega
      simp [h2] at hholds ⊢
      have hp : 0 < h.div := hdivPos h2
      exact ⟨by omega, hholds⟩

private theorem bn_dslot_addr (facts baseBv : BitVec 64) (base : Nat)
    (hbase : baseBv.toNat = base) :
    facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) =
      facts + BitVec.ofNat 64 (8 * (base + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hbase, h1, h8]
  rw [Nat.one_mul, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide), Nat.mod_add_mod,
    Nat.mul_add, Nat.mul_one, Nat.mul_comm base 8]

private theorem bn_slot_addr (facts baseBv idxBv : BitVec 64) (base idx : Nat)
    (hbase : baseBv.toNat = base) (hidx : idxBv.toNat = idx) :
    facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
        idxBv * (8 : BitVec 64) =
      facts + BitVec.ofNat 64 (8 * (base + 1 + idx)) := by
  rw [bn_dslot_addr facts baseBv base hbase, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hidx, h8]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add, Nat.mul_comm idx 8]
  congr 1; omega

/-! ## 2. Factored `d_slot` / `c_slot` Init & Inner Loops -/

private theorem lia_load_prob_bn_init_dc {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    {facts : BitVec 64} {fsCur fs1 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {nVars maxLimbs ss fstr : Nat} {i baseBv dPtr ssBv kind c d : BitVec 64}
    {exitExpr : Expr Val Cont [i64]}
    (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hdAddr : dPtr = facts + BitVec.ofNat 64 (8 * (i.toNat * fstr + 1)))
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length)
    (hfs1Len : fs1.length = fsCur.length)
    (hm1 : (array64 facts fs1 ⋆ R) m1)
    (hfs1Pres : ∀ idx, idx < i.toNat →
      bnFactSlotsWf fs1 nVars maxLimbs ss fstr idx ∧
      decodeBnFact fs1 nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx)
    (hfs1k : fs1.getD (i.toNat * fstr) 0#64 = kind)
    (hFail : ∀ fs' m', fs'.length = fsCur.length →
      (array64 facts fs' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ (fsC : List (BitVec 64)) (mC : Mem 64),
      fsC.length = fsCur.length →
      (array64 facts fsC ⋆ R) mC →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsC nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsC nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fsC.getD (i.toNat * fstr) 0#64 = kind →
      sbnSlotWf fsC (i.toNat * fstr + 1) maxLimbs →
      decodeSbnAt fsC (i.toNat * fstr + 1) = Int.ofNat d.toNat →
      sbnSlotWf fsC (i.toNat * fstr + 1 + ss) maxLimbs →
      decodeSbnAt fsC (i.toNat * fstr + 1 + ss) = c.toInt →
      wp Γ Q X exitExpr mC) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ =>
          Blocks.cons
            (fun _ =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var baseBv, Arg.imm 8, ()) } fun p1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var facts, Arg.var p1.fst, ()) } fun p2 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.imm 1, Arg.imm 8, ()) } fun p3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p2.fst, Arg.var p3.fst, ()) } fun p4 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var ssBv, Arg.imm 8, ()) } fun p5 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var p4.fst, Arg.var p5.fst, ()) } fun p6 =>
              Expr.call (as := [i64, i64]) (bs := [i64]) "sbn_from_i64"
                (Arg.var p6.fst, Arg.var c, ()) fun c1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (Arg.var c1.fst, Arg.imm 0, ()) } fun p7 =>
              Expr.jnz (Arg.var p7.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                exitExpr)
            Blocks.nil)
        fun Jd =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
              args := (Arg.var d, Arg.imm 0, ()) } fun pd =>
          Expr.jnz (Arg.var pd.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.imm 0, Arg.imm 8, ()) } fun q1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var dPtr, Arg.var q1.fst, ()) } fun q2 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var q2.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.imm 1, Arg.imm 8, ()) } fun q3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var dPtr, Arg.var q3.fst, ()) } fun q4 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var q4.fst)
            (Expr.jump Jd.fst ())))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.imm 0, Arg.imm 8, ()) } fun r1 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var dPtr, Arg.var r1.fst, ()) } fun r2 =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var r2.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.imm 1, Arg.imm 8, ()) } fun r3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var dPtr, Arg.var r3.fst, ()) } fun r4 =>
            Expr.store (t := i64) (Arg.imm 1) (Arg.var r4.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.imm 2, Arg.imm 8, ()) } fun r5 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var dPtr, Arg.var r5.fst, ()) } fun r6 =>
            Expr.store (t := i64) (Arg.var d) (Arg.var r6.fst)
            (Expr.jump Jd.fst ()))))) m1 := by
  let P_d : Tup Val [] → Mem 64 → Prop :=
    fun _ mD =>
      ∃ fsD : List (BitVec 64),
        fsD.length = fsCur.length ∧
        (array64 facts fsD ⋆ R) mD ∧
        (∀ idx, idx < i.toNat →
          bnFactSlotsWf fsD nVars maxLimbs ss fstr idx ∧
          decodeBnFact fsD nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) ∧
        fsD.getD (i.toNat * fstr) 0#64 = kind ∧
        sbnSlotWf fsD (i.toNat * fstr + 1) maxLimbs ∧
        decodeSbnAt fsD (i.toNat * fstr + 1) = Int.ofNat d.toNat
  refine wp_join_tup _ _ P_d ?_ ?_
  · rintro ⟨⟩ mD ⟨fsD, hfsDLen, hmD, hDPres, hDk, hDdWf, hDdDec⟩
    sym =>
      fsteps
      · tactic =>
          let offC := i.toNat * fstr + 1 + ss
          have hoffCBnd : offC + ss ≤ fsD.length := by
            have h1 : 2 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
            dsimp only [offC]; omega
          let cSlice := (fsD.drop offC).take ss
          have hcSliceLen : cSlice.length = ss := by
            simp [cSlice,
              List.length_take_of_le (show ss ≤ (fsD.drop offC).length by simp; omega)]
          let cPtr := facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
            ssBv * (8 : BitVec 64)
          have hcAddr : cPtr = facts + BitVec.ofNat 64 (8 * offC) :=
            bn_slot_addr facts baseBv ssBv (i.toNat * fstr) ss hbaseEq hssBv
          let RC := array64 facts (fsD.take offC) ⋆
            array64 (facts + BitVec.ofNat 64 (8 * (offC + ss))) (fsD.drop (offC + ss)) ⋆ R
          have hmDSplit : (array64 cPtr cSlice ⋆ RC) mD := by
            rw [array64_slice_out facts fsD offC ss hoffCBnd, ← hcAddr] at hmD
            dsimp only [RC]; framecalc
          clear hmD
          apply wp_call_of_spec; apply hFrom
          dsimp only [sbnFromI64Spec, vals, Tup.map, Arg.val]
          refine ⟨cSlice, maxLimbs, RC, hmlPos, hmlLe, by omega, by omega, hmDSplit, ?_⟩
          intro retC cSlice' mC hretC hc'Len hmC hCPost
          clear hmDSplit
          let fsC := fsD.take offC ++ cSlice' ++ fsD.drop (offC + ss)
          have hfsCLen : fsC.length = fsCur.length := by
            rw [list_splice_length fsD cSlice' offC ss hoffCBnd (by omega)]; exact hfsDLen
          have hmCRe : (array64 facts fsC ⋆ R) mC := by
            have h1 : ((array64 (facts + BitVec.ofNat 64 (8 * offC)) cSlice' ⋆
                (array64 facts (fsD.take offC) ⋆
                  array64 (facts + BitVec.ofNat 64 (8 * (offC + ss)))
                    (fsD.drop (offC + ss)))) ⋆ R) mC := by
              dsimp only [cPtr] at hcAddr
              rw [hcAddr] at hmC; dsimp only [RC] at hmC; framecalc
            rw [array64_slice_in facts fsD cSlice' offC ss hoffCBnd (by omega)] at h1
            clear hmC; exact h1
          clear hmC
          sym =>
            fsteps_nogrp
            · tactic => exact hFail fsC mC hfsCLen hmCRe
            · tactic =>
                have hretCEq : retC = 1#64 := by
                  rcases hretC with h0 | h1
                  · exact absurd h0 (by assumption)
                  · exact h1
                have ⟨hc'Wf, hc'Dec⟩ := hCPost hretCEq
                have hCOther := bnFact_splice_preserves_other fsD cSlice'
                  nVars maxLimbs ss fstr i.toNat offC hssEq hfstrEq
                  (by omega) (by dsimp only [offC]; omega) hoffCBnd
                have hCSlot := bnFact_splice_slot_wf fsD cSlice' maxLimbs ss
                  (i.toNat * fstr) 1 hssEq
                  (by simpa only [Nat.one_mul] using hoffCBnd) (by omega) hc'Wf
                have hdC := hCSlot.2.2 0 (by omega)
                  (by simpa only [Nat.zero_mul, Nat.add_zero] using hDdWf)
                exact hExit fsC mC hfsCLen hmCRe
                  (fun idx hidx =>
                    let h := hCOther.2.2 idx hidx (hDPres idx hidx).1
                    ⟨h.1, h.2.trans (hDPres idx hidx).2⟩)
                  (by rw [hCOther.2.1]; exact hDk)
                  (by simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using hdC.1)
                  (by simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, hDdDec] using hdC.2)
                  (by simpa only [Nat.one_mul] using hCSlot.1)
                  (by simpa only [Nat.one_mul, hc'Dec] using hCSlot.2.1)
  · intro Jd hJd
    let offD := i.toNat * fstr + 1
    have hoffDBnd : offD + ss ≤ fs1.length := by
      have h1 : 1 * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
      dsimp only [offD]; omega
    let dSlice := (fs1.drop offD).take ss
    have hdSliceLen : dSlice.length = ss := by
      simp [dSlice, List.length_take_of_le (show ss ≤ (fs1.drop offD).length by simp; omega)]
    let RD := array64 facts (fs1.take offD) ⋆
      array64 (facts + BitVec.ofNat 64 (8 * (offD + ss))) (fs1.drop (offD + ss)) ⋆ R
    have hm1Split : (array64 dPtr dSlice ⋆ RD) m1 := by
      rw [array64_slice_out facts fs1 offD ss hoffDBnd, ← hdAddr] at hm1
      dsimp only [RD]; framecalc
    clear hm1
    sym =>
      fsteps
      · tactic =>
          rename_i mD1 d1 d1Eq hd1 hmD1 mD2 d2 d2Eq hd2 hmD2
          have hd0 : d = 0#64 := by assumption
          have hd2Eq : d2 = (dSlice.set 0 0#64).set 1 0#64 := by rw [d2Eq, d1Eq]
          let fsD := fs1.take offD ++ d2 ++ fs1.drop (offD + ss)
          have hmD2Re : (array64 facts fsD ⋆ R) mD2 := by
            have h1 : ((array64 (facts + BitVec.ofNat 64 (8 * offD)) d2 ⋆
                (array64 facts (fs1.take offD) ⋆
                  array64 (facts + BitVec.ofNat 64 (8 * (offD + ss)))
                    (fs1.drop (offD + ss)))) ⋆ R) mD2 := by
              rw [hdAddr] at hmD2; dsimp only [RD] at hmD2; framecalc
            rw [array64_slice_in facts fs1 d2 offD ss hoffDBnd (by omega)] at h1
            clear hmD2; exact h1
          have ⟨hd2Wf, hd2Dec⟩ :=
            sbnSlotWf_zero_write dSlice maxLimbs (by omega)
          rw [← hd2Eq] at hd2Wf hd2Dec
          have hDOther := bnFact_splice_preserves_other fs1 d2 nVars maxLimbs ss fstr
            i.toNat offD hssEq hfstrEq (by omega) (by dsimp only [offD]; omega) hoffDBnd
          have hDSlot := bnFact_splice_slot_wf fs1 d2 maxLimbs ss (i.toNat * fstr) 0 hssEq
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hoffDBnd) (by omega) hd2Wf
          exact hJd () mD2
            ⟨fsD, by rw [list_splice_length fs1 d2 offD ss hoffDBnd (by omega)]; exact hfs1Len,
              hmD2Re,
              fun idx hidx =>
                let h := hDOther.2.2 idx hidx (hfs1Pres idx hidx).1
                ⟨h.1, h.2.trans (hfs1Pres idx hidx).2⟩,
              by rw [hDOther.2.1]; exact hfs1k,
              by simpa only [Nat.zero_mul, Nat.add_zero] using hDSlot.1,
              by rw [hd0]; change decodeSbnAt fsD (i.toNat * fstr + 1) = 0
                 simpa only [Nat.zero_mul, Nat.add_zero, hd2Dec] using hDSlot.2.1⟩
      · tactic =>
          rename_i mD1 d1 d1Eq hd1 hmD1 mD2 d2 d2Eq hd2 hmD2 mD3 d3 d3Eq hd3 hmD3
          have hdNe : d ≠ 0#64 := by assumption
          have hd3Eq : d3 = ((dSlice.set 0 0#64).set 1 1#64).set 2 d := by
            rw [d3Eq, d2Eq, d1Eq]
          let fsD := fs1.take offD ++ d3 ++ fs1.drop (offD + ss)
          have hmD3Re : (array64 facts fsD ⋆ R) mD3 := by
            have h1 : ((array64 (facts + BitVec.ofNat 64 (8 * offD)) d3 ⋆
                (array64 facts (fs1.take offD) ⋆
                  array64 (facts + BitVec.ofNat 64 (8 * (offD + ss)))
                    (fs1.drop (offD + ss)))) ⋆ R) mD3 := by
              rw [hdAddr] at hmD3; dsimp only [RD] at hmD3; framecalc
            rw [array64_slice_in facts fs1 d3 offD ss hoffDBnd (by omega)] at h1
            clear hmD3; exact h1
          have ⟨hd3Wf, hd3Dec⟩ :=
            sbnSlotWf_u64_pos dSlice d maxLimbs hmlPos (by omega) hdNe
          rw [← hd3Eq] at hd3Wf hd3Dec
          have hDOther := bnFact_splice_preserves_other fs1 d3 nVars maxLimbs ss fstr
            i.toNat offD hssEq hfstrEq (by omega) (by dsimp only [offD]; omega) hoffDBnd
          have hDSlot := bnFact_splice_slot_wf fs1 d3 maxLimbs ss (i.toNat * fstr) 0 hssEq
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hoffDBnd) (by omega) hd3Wf
          exact hJd () mD3
            ⟨fsD, by rw [list_splice_length fs1 d3 offD ss hoffDBnd (by omega)]; exact hfs1Len,
              hmD3Re,
              fun idx hidx =>
                let h := hDOther.2.2 idx hidx (hfs1Pres idx hidx).1
                ⟨h.1, h.2.trans (hfs1Pres idx hidx).2⟩,
              by rw [hDOther.2.1]; exact hfs1k,
              by simpa only [Nat.zero_mul, Nat.add_zero] using hDSlot.1,
              by simpa only [Nat.zero_mul, Nat.add_zero, hd3Dec] using hDSlot.2.1⟩

private theorem lia_load_prob_bn_zero_slot {Γ : Env} {Q : Post [i64]} {X : XPost}
    {vsP : BitVec 64} {vSlice : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]}
    (hvS2 : 2 ≤ vSlice.length) (hm : (array64 vsP vSlice ⋆ R) m)
    (hk : ∀ m', (array64 vsP ((vSlice.set 0 0#64).set 1 0#64) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.imm 0) (Arg.var (vsP + (0 : BitVec 64) * (8 : BitVec 64)))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun a1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var vsP, Arg.var a1.fst, ()) } fun p1 =>
      Expr.store (t := i64) (Arg.imm 0) (Arg.var p1.fst) k)) m := by
  sym =>
    fsteps
    · tactic =>
        rename_i m1 v1 v1Eq hv1 hm1 m2 v2 v2Eq hv2 hm2
        have hv2Eq : v2 = (vSlice.set 0 0#64).set 1 0#64 := by rw [v2Eq, v1Eq]
        rw [hv2Eq] at hm2
        exact hk m2 hm2

private theorem lia_load_prob_bn_zero_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fsCur fsC : List (BitVec 64)} {R : Mem 64 → Prop} {mC : Mem 64}
    {nVars maxLimbs ss fstr : Nat} {i baseBv nvBv ssBv kind d : BitVec 64}
    {cInt : Int} {exitExpr : Expr Val Cont [i64]}
    (hnvBv : nvBv.toNat = nVars) (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64) (hnvLe : nVars ≤ 4096)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length)
    (hfsCLen : fsC.length = fsCur.length)
    (hmC : (array64 facts fsC ⋆ R) mC)
    (hCPres : ∀ idx, idx < i.toNat →
      bnFactSlotsWf fsC nVars maxLimbs ss fstr idx ∧
      decodeBnFact fsC nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx)
    (hCk : fsC.getD (i.toNat * fstr) 0#64 = kind)
    (hCdWf : sbnSlotWf fsC (i.toNat * fstr + 1) maxLimbs)
    (hCdDec : decodeSbnAt fsC (i.toNat * fstr + 1) = Int.ofNat d.toNat)
    (hCcWf : sbnSlotWf fsC (i.toNat * fstr + 1 + ss) maxLimbs)
    (hCcDec : decodeSbnAt fsC (i.toNat * fstr + 1 + ss) = cInt)
    (hExit : ∀ (fsV : List (BitVec 64)) (mV : Mem 64),
      fsV.length = fsCur.length →
      (array64 facts fsV ⋆ R) mV →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsV nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsV nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fsV.getD (i.toNat * fstr) 0#64 = kind →
      bnFactSlotsWf fsV nVars maxLimbs ss fstr i.toNat →
      decodeSbnAt fsV (i.toNat * fstr + 1) = Int.ofNat d.toNat →
      decodeSbnAt fsV (i.toNat * fstr + 1 + ss) = cInt →
      (∀ ctx, dotEval ctx (decodeBnFact fsV nVars ss fstr i.toNat).coeffs = 0) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jv =>
          Blocks.cons
            (fun pv =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var pv.fst, Arg.var nvBv, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var baseBv, Arg.imm 8, ()) } fun p1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var facts, Arg.var p1.fst, ()) } fun p2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p2.fst, Arg.var p3.fst, ()) } fun p4 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.imm 2, Arg.var pv.fst, ()) } fun p5 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p5.fst, Arg.var ssBv, ()) } fun p6 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p6.fst, Arg.imm 8, ()) } fun p7 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p4.fst, Arg.var p7.fst, ()) } fun p8 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 0, Arg.imm 8, ()) } fun p9 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p8.fst, Arg.var p9.fst, ()) } fun p10 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p10.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p11 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p8.fst, Arg.var p11.fst, ()) } fun p12 =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p12.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var pv.fst, Arg.imm 1, ()) } fun p13 =>
                Expr.jump Jv.fst (Arg.var p13.fst, ()))))
                exitExpr)
            Blocks.nil)
        fun Jv => Expr.jump Jv.fst (Arg.imm 0, ())) mC := by
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v, ()⟩ mV =>
      ∃ fsV : List (BitVec 64),
        fsV.length = fsCur.length ∧
        (array64 facts fsV ⋆ R) mV ∧
        v.toNat ≤ nVars ∧
        (∀ idx, idx < i.toNat →
          bnFactSlotsWf fsV nVars maxLimbs ss fstr idx ∧
          decodeBnFact fsV nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) ∧
        fsV.getD (i.toNat * fstr) 0#64 = kind ∧
        sbnSlotWf fsV (i.toNat * fstr + 1) maxLimbs ∧
        decodeSbnAt fsV (i.toNat * fstr + 1) = Int.ofNat d.toNat ∧
        sbnSlotWf fsV (i.toNat * fstr + 1 + ss) maxLimbs ∧
        decodeSbnAt fsV (i.toNat * fstr + 1 + ss) = cInt ∧
        ∀ u, u < v.toNat →
          sbnSlotWf fsV (i.toNat * fstr + 1 + (2 + u) * ss) maxLimbs ∧
          decodeSbnAt fsV (i.toNat * fstr + 1 + (2 + u) * ss) = 0
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) mC
      ⟨fsC, hfsCLen, hmC, by bv_omega, hCPres, hCk, hCdWf, hCdDec, hCcWf, hCcDec,
        fun _ hu => by bv_omega⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV
    ⟨fsV, hfsVLen, hmV, hvLe, hVPres, hVk, hVdWf, hVdDec, hVcWf, hVcDec, hVu⟩ hVRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nvBv = true → _) ∧
         (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 v nvBv = false → _)
  constructor
  · intro hvCond
    have hvLt : v.toNat < nVars := by
      have h1 : v.toNat < nvBv.toNat := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvCond
      omega
    let offV := i.toNat * fstr + 1 + (2 + v.toNat) * ss
    have hoffVBnd : offV + ss ≤ fsV.length := by
      have h1 : (2 + v.toNat + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
      have h2 : (2 + v.toNat + 1) * ss = (2 + v.toNat) * ss + ss := Nat.succ_mul _ ss
      dsimp only [offV]; omega
    let vSlice := (fsV.drop offV).take ss
    have hvSliceLen : vSlice.length = ss := by
      simp [vSlice, List.length_take_of_le (show ss ≤ (fsV.drop offV).length by simp; omega)]
    have hidxBv : ((2#64 + v) * ssBv).toNat = (2 + v.toNat) * ss := by
      rw [BitVec.toNat_mul, BitVec.toNat_add, hssBv]
      have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
      rw [h2, Nat.mod_eq_of_lt (show 2 + v.toNat < 2 ^ 64 by omega)]
      have hmul : (2 + v.toNat) * ss ≤ 4098 * 66 := Nat.mul_le_mul (by omega) (by omega)
      exact Nat.mod_eq_of_lt (by omega)
    let vsPtr := facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
      ((2 : BitVec 64) + v) * ssBv * (8 : BitVec 64)
    have hvsAddr : vsPtr = facts + BitVec.ofNat 64 (8 * offV) :=
      bn_slot_addr facts baseBv ((2#64 + v) * ssBv) (i.toNat * fstr) ((2 + v.toNat) * ss)
        hbaseEq hidxBv
    have hmSplit : (array64 (facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
          ((2 : BitVec 64) + v) * ssBv * (8 : BitVec 64)) vSlice ⋆
        (array64 facts (fsV.take offV) ⋆
          array64 (facts + BitVec.ofNat 64 (8 * (offV + ss))) (fsV.drop (offV + ss)) ⋆ R)) mV := by
      rw [array64_slice_out facts fsV offV ss hoffVBnd, ← hvsAddr] at hmV
      dsimp only [vsPtr] at hmV; framecalc
    clear hmV
    have hvS2 : 2 ≤ vSlice.length := by omega
    have hmSplit' := hmSplit; clear hmSplit
    sym =>
      fsteps
      · tactic =>
          refine lia_load_prob_bn_zero_slot hvS2 hmSplit' ?_
          intro m2 hm2
          let v2 := (vSlice.set 0 0#64).set 1 0#64
          have hv2Len : v2.length = ss := by simp [v2, hvSliceLen]
          let fsV' := fsV.take offV ++ v2 ++ fsV.drop (offV + ss)
          have hm2Re : (array64 facts fsV' ⋆ R) m2 := by
            have h1 : ((array64 (facts + BitVec.ofNat 64 (8 * offV)) v2 ⋆
                (array64 facts (fsV.take offV) ⋆
                  array64 (facts + BitVec.ofNat 64 (8 * (offV + ss))) (fsV.drop (offV + ss)))) ⋆
                R) m2 := by
              dsimp only [vsPtr] at hvsAddr; rw [hvsAddr] at hm2; framecalc
            rw [array64_slice_in facts fsV v2 offV ss hoffVBnd hv2Len] at h1
            clear hm2; exact h1
          have ⟨hv2Wf, hv2Dec⟩ : sbnSlotWf v2 0 maxLimbs ∧ decodeSbnAt v2 0 = 0 :=
            sbnSlotWf_zero_write vSlice maxLimbs (by omega)
          have hOther := bnFact_splice_preserves_other fsV v2 nVars maxLimbs ss fstr
            i.toNat offV hssEq hfstrEq hv2Len (by dsimp only [offV]; omega) hoffVBnd
          have hSlot := bnFact_splice_slot_wf fsV v2 maxLimbs ss (i.toNat * fstr) (2 + v.toNat)
            hssEq hoffVBnd hv2Len hv2Wf
          have hd' := hSlot.2.2 0 (by omega)
            (by simpa only [Nat.zero_mul, Nat.add_zero] using hVdWf)
          have hc' := hSlot.2.2 1 (by omega) (by simpa only [Nat.one_mul] using hVcWf)
          sym =>
            fsteps
            · tactic => bv_omega
            · tactic =>
                refine ⟨fsV',
                  by rw [list_splice_length fsV v2 offV ss hoffVBnd hv2Len]; exact hfsVLen,
                  hm2Re, by bv_omega,
                  fun idx hidx =>
                    let h := hOther.2.2 idx hidx (hVPres idx hidx).1
                    ⟨h.1, h.2.trans (hVPres idx hidx).2⟩,
                  by rw [hOther.2.1]; exact hVk,
                  by simpa only [Nat.zero_mul, Nat.add_zero] using hd'.1,
                  by simpa only [Nat.zero_mul, Nat.add_zero, hVdDec] using hd'.2,
                  by simpa only [Nat.one_mul] using hc'.1,
                  by simpa only [Nat.one_mul, hVcDec] using hc'.2,
                  fun u hu => ?_⟩
                have hu' : u < v.toNat + 1 := by bv_omega
                by_cases heq : u = v.toNat
                · subst heq; exact ⟨hSlot.1, by rw [hSlot.2.1]; exact hv2Dec⟩
                · have huLt : u < v.toNat := by omega
                  have hu'2 := hSlot.2.2 (2 + u) (by omega) (hVu u huLt).1
                  exact ⟨hu'2.1, by rw [hu'2.2]; exact (hVu u huLt).2⟩
  · intro hvNotCond
    have hvEq : v.toNat = nVars := by
      have h1 : decide (v.toNat < nvBv.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using hvNotCond
      have h2 := of_decide_eq_false h1; omega
    have hwfI : bnFactSlotsWf fsV nVars maxLimbs ss fstr i.toNat := by
      intro k hk
      match k with
      | 0 => simpa only [Nat.zero_mul, Nat.add_zero] using hVdWf
      | 1 => simpa only [Nat.one_mul] using hVcWf
      | u + 2 =>
        have h := (hVu u (by omega)).1
        simpa [Nat.add_comm] using h
    have hdot0 : ∀ ctx, dotEval ctx (decodeBnFact fsV nVars ss fstr i.toNat).coeffs = 0 := by
      intro ctx
      apply dotEval_zero_of_forall
      intro u hu
      simp only [decodeBnFact, List.length_map, List.length_range] at hu
      simp only [decodeBnFact, List.getElem_map, List.getElem_range]
      exact (hVu u (by omega)).2
    exact hExit fsV mV hfsVLen hmV hVPres hVk hwfI hVdDec hVcDec hdot0

private theorem lia_load_prob_bn_copy_back {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {vsP tmp2 : BitVec 64} {vSlice t2' : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    {maxLimbs : Nat} {k : Expr Val Cont [i64]}
    (hvLen : maxLimbs + 2 ≤ vSlice.length) (ht2Wf : sbnSlotWf t2' 0 maxLimbs)
    (hm2 : (array64 vsP vSlice ⋆ array64 tmp2 t2' ⋆ R) m2)
    (hk : ∀ (vNew : List (BitVec 64)) (m5 : Mem 64),
      vNew.length = vSlice.length → sbnSlotWf vNew 0 maxLimbs →
      decodeSbnAt vNew 0 = decodeSbnAt t2' 0 →
      (array64 vsP vNew ⋆ array64 tmp2 t2' ⋆ R) m5 → wp Γ Q X k m5) :
    wp Γ Q X
      (Expr.store (t := i64) (Arg.var (t2'[0 / 8]'(by have := ht2Wf.1; omega)))
        (Arg.var (vsP + (0 : BitVec 64) * (8 : BitVec 64)))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun p24 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var vsP, Arg.var p24.fst, ()) } fun p25 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun p26 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p26.fst, ()) } fun p27 =>
      Expr.load i64 (Arg.var p27.fst) fun ld3 =>
      Expr.store (t := i64) (Arg.var ld3) (Arg.var p25.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 8, ()) } fun p28 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var vsP, Arg.var p28.fst, ()) } fun p29 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.imm 8, ()) } fun p30 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p30.fst, ()) } fun p31 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 8, ()) } fun p32 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p32.fst, ()) } fun p33 =>
      Expr.load i64 (Arg.var p33.fst) fun ld4 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var p29.fst, Arg.var p31.fst, Arg.var ld4, ()) fun _ => k))) m2 := by
  have ht2Len : maxLimbs + 2 ≤ t2'.length := by have := ht2Wf.1; omega
  sym =>
    fsteps
    · tactic =>
        rename_i m3 v1 v1Eq hv1 hm3 m4 v2 v2Eq hv2 hm4
        let h0 := t2'.getD 0 0#64
        let h1 := t2'.getD 1 0#64
        have h16 : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
        have h88 : (8 : Nat) / 8 = 1 := rfl
        have ht2Get0 : t2'[0]'(by omega) = h0 := by
          simp [h0, List.getD_eq_getElem?_getD, show 0 < t2'.length by omega]
        have ht2Get1 : t2'[1]'(by omega) = h1 := by
          simp [h1, List.getD_eq_getElem?_getD, show 1 < t2'.length by omega]
        have hv2Eq : v2 = h0 :: h1 :: vSlice.drop 2 := by
          rw [v2Eq, v1Eq, list_set01_eq_bn vSlice _ _ (by omega)]
          have : t2'[0 / 8]'(by omega) = h0 := ht2Get0
          have h1' : t2'[8 / 8]'(by omega) = h1 := ht2Get1
          rw [this, h1']
        have hm4Split : (array64 (vsP + (2 : BitVec 64) * (8 : BitVec 64)) (vSlice.drop 2) ⋆
            array64 (tmp2 + (2 : BitVec 64) * (8 : BitVec 64)) (t2'.drop 2) ⋆
            (array64 vsP [h0, h1] ⋆ array64 tmp2 (t2'.take 2) ⋆ R)) m4 := by
          have ha : (array64 vsP (h0 :: h1 :: vSlice.drop 2) ⋆ array64 tmp2 t2' ⋆ R) m4 := by
            rw [← hv2Eq]; framecalc
          rw [← sbnSlot_join2 vsP h0 h1 (vSlice.drop 2),
            sbnSlot_split2 tmp2 t2' (by omega)] at ha
          rw [h16]; clear hm4; framecalc
        clear hm4
        apply wp_call_of_spec; apply hCopy
        dsimp only [bnCopySpec, vals, Tup.map, Arg.val]
        have hh1Le : h1.toNat ≤ maxLimbs := ht2Wf.2.2.1
        refine ⟨vSlice.drop 2, t2'.drop 2,
          array64 vsP [h0, h1] ⋆ array64 tmp2 (t2'.take 2) ⋆ R,
          by simp only [List.length_drop, h88, ht2Get1]; omega,
          by simp only [List.length_drop, h88, ht2Get1]; omega,
          hm4Split, ?_⟩
        intro m5 hm5
        clear hm4Split
        let vNew := h0 :: h1 :: ((t2'.drop 2).take h1.toNat ++ (vSlice.drop 2).drop h1.toNat)
        have ⟨hvNewLen, hvNewWf, hvNewDec⟩ :=
          sbnSlotWf_copy_from_wf t2' vSlice maxLimbs ht2Wf (by omega)
        have hm5Re : (array64 vsP vNew ⋆ array64 tmp2 t2' ⋆ R) m5 := by
          have hm5' : (array64 (vsP + 16#64)
                ((t2'.drop 2).take h1.toNat ++ (vSlice.drop 2).drop h1.toNat) ⋆
              array64 (tmp2 + 16#64) (t2'.drop 2) ⋆
              (array64 vsP [h0, h1] ⋆ array64 tmp2 (t2'.take 2) ⋆ R)) m5 := by
            simpa only [h16, h88, ht2Get1] using hm5
          have hre1 : ((array64 vsP [h0, h1] ⋆
                array64 (vsP + 16#64)
                  ((t2'.drop 2).take h1.toNat ++ (vSlice.drop 2).drop h1.toNat)) ⋆
              (array64 tmp2 (t2'.take 2) ⋆ array64 (tmp2 + 16#64) (t2'.drop 2)) ⋆ R) m5 := by
            framecalc using hm5'
          rw [sbnSlot_join2 vsP h0 h1 _, ← sbnSlot_split2 tmp2 t2' (by omega)] at hre1
          clear hm5 hm5'; framecalc
        exact hk vNew m5 hvNewLen hvNewWf hvNewDec hm5Re

private theorem lia_load_prob_bn_term_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    (hAdd : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {prob facts tmp0 tmp1 tmp2 : BitVec 64}
    {ps fsT t0 t1 t2 : List (BitVec 64)} {R : Mem 64 → Prop} {mT : Mem 64}
    {nVars maxLimbs ss fstr tstr : Nat}
    {i baseBv nvBv mlBv ssBv offT t : BitVec 64} {Jt : Cont [i64, i64]}
    (hnvBv : nvBv.toNat = nVars) (hmlBv : mlBv.toNat = maxLimbs) (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64) (hnvLe : nVars ≤ 4096)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (htstrLo : maxLimbs + 2 ≤ tstr) (htstrHi : tstr < 2 ^ 58)
    (ht0Len : t0.length = tstr) (ht1Len : t1.length = tstr) (ht2Len : t2.length = tstr)
    (hpsLt : ps.length < 2 ^ 58) (hoffTBnd : offT.toNat + 2 ≤ ps.length)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsT.length)
    (hfsTWf : bnFactSlotsWf fsT nVars maxLimbs ss fstr i.toNat)
    (hmT : (array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0 ⋆
      array64 tmp1 t1 ⋆ array64 tmp2 t2 ⋆ R) mT)
    (hFail : ∀ fs' t0' t1' t2' m',
      fs'.length = fsT.length → t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fs' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m' →
      Q (0#64, ()) m')
    (hStep : ∀ (vr cf : BitVec 64) (vNew t0' t1' t2' : List (BitVec 64)) (m' : Mem 64),
      vr = ps.getD offT.toNat 0#64 → cf = ps.getD (offT.toNat + 1) 0#64 →
      vr.toNat < nVars → vNew.length = ss →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      sbnSlotWf vNew 0 maxLimbs →
      decodeSbnAt vNew 0 =
        decodeSbnAt fsT (i.toNat * fstr + 1 + (2 + vr.toNat) * ss) + cf.toInt →
      let offV := i.toNat * fstr + 1 + (2 + vr.toNat) * ss
      (array64 prob ps ⋆ array64 facts (fsT.take offV ++ vNew ++ fsT.drop (offV + ss)) ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m' →
      Jt (offT + 2#64, t + 1#64, ()) m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var offT, Arg.imm 8, ()) } fun p3 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var prob, Arg.var p3.fst, ()) } fun p4 =>
      Expr.load i64 (Arg.var p4.fst) fun ld =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var offT, Arg.imm 1, ()) } fun p5 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p5.fst, Arg.imm 8, ()) } fun p6 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var prob, Arg.var p6.fst, ()) } fun p7 =>
      Expr.load i64 (Arg.var p7.fst) fun ld1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var offT, Arg.imm 2, ()) } fun p8 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
          args := (Arg.var ld, Arg.var nvBv, ()) } fun p9 =>
      Expr.jnz (Arg.var p9.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.call (as := [i64, i64]) (bs := [i64]) "sbn_from_i64"
        (Arg.var tmp1, Arg.var ld1, ()) fun c1 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var c1.fst, Arg.imm 0, ()) } fun p10 =>
      Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var baseBv, Arg.imm 8, ()) } fun p11 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var facts, Arg.var p11.fst, ()) } fun p12 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 1, Arg.imm 8, ()) } fun p13 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p12.fst, Arg.var p13.fst, ()) } fun p14 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.imm 2, Arg.var ld, ()) } fun p15 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p15.fst, Arg.var ssBv, ()) } fun p16 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p16.fst, Arg.imm 8, ()) } fun p17 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p14.fst, Arg.var p17.fst, ()) } fun p18 =>
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
        (Arg.var p18.fst, Arg.var tmp1, Arg.var tmp2, Arg.var tmp0, Arg.var mlBv, ()) fun c2 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
          args := (Arg.var c2.fst, Arg.imm 0, ()) } fun p19 =>
      Expr.jnz (Arg.var p19.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 0, Arg.imm 8, ()) } fun p20 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p18.fst, Arg.var p20.fst, ()) } fun p21 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 0, Arg.imm 8, ()) } fun p22 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p22.fst, ()) } fun p23 =>
      Expr.load i64 (Arg.var p23.fst) fun ld2 =>
      Expr.store (t := i64) (Arg.var ld2) (Arg.var p21.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 1, Arg.imm 8, ()) } fun p24 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p18.fst, Arg.var p24.fst, ()) } fun p25 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 1, Arg.imm 8, ()) } fun p26 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p26.fst, ()) } fun p27 =>
      Expr.load i64 (Arg.var p27.fst) fun ld3 =>
      Expr.store (t := i64) (Arg.var ld3) (Arg.var p25.fst)
      (Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 2, Arg.imm 8, ()) } fun p28 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p18.fst, Arg.var p28.fst, ()) } fun p29 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 2, Arg.imm 8, ()) } fun p30 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p30.fst, ()) } fun p31 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.imm 1, Arg.imm 8, ()) } fun p32 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var tmp2, Arg.var p32.fst, ()) } fun p33 =>
      Expr.load i64 (Arg.var p33.fst) fun ld4 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var p29.fst, Arg.var p31.fst, Arg.var ld4, ()) fun _ =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var t, Arg.imm 1, ()) } fun p34 =>
      Expr.jump Jt (Arg.var p8.fst, Arg.var p34.fst, ()))))))) mT := by
  have h80 : (offT * 8#64).toNat / 8 = offT.toNat := by bv_omega
  have h81 : ((offT + 1#64) * 8#64).toNat / 8 = offT.toNat + 1 := by bv_omega
  have hr0 : offT.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8 = offT.toNat := by bv_omega
  let vr := ps[offT.toNat]'(by omega)
  let cf := ps[offT.toNat + 1]'(by omega)
  have hvrMatch : ps[(offT * 8#64).toNat / 8]'(by bv_omega) = vr := by simp only [h80]; rfl
  have hcfMatch : ps[((offT + 1#64) * 8#64).toNat / 8]'(by bv_omega) = cf := by
    simp only [h81]; rfl
  sym =>
    fsteps
    · tactic => exact hFail fsT t0 t1 t2 mT rfl ht0Len ht1Len ht2Len hmT
    · tactic =>
        have hvrLt : vr.toNat < nVars := by
          have h1 : ¬ nvBv.toNat ≤ vr.toNat := by
            have h0 : ¬ nvBv.toNat ≤ (ps[(offT * 8#64).toNat / 8]'(by bv_omega)).toNat := by
              simpa only [h80, hr0] using hc
            simpa only [hvrMatch] using h0
          omega
        simp only [hvrMatch, hcfMatch]
        apply wp_call_of_spec; apply hFrom
        dsimp only [sbnFromI64Spec, vals, Tup.map, Arg.val]
        refine ⟨t1, maxLimbs,
          array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0 ⋆ array64 tmp2 t2 ⋆ R,
          hmlPos, hmlLe, by omega, by omega, by framecalc, ?_⟩
        intro ret1 t1' m1 hret1 ht1'Len hm1 hFromPost
        clear hmT
        sym =>
          fsteps
          · tactic =>
              exact hFail fsT t0 t1' t2 m1 rfl ht0Len (by omega) ht2Len (by framecalc)
          · tactic =>
              have hret1Eq : ret1 = 1#64 := by
                rcases hret1 with h0 | h1
                · exact absurd h0 (by assumption)
                · exact h1
              have ⟨ht1Wf, ht1Dec⟩ := hFromPost hret1Eq
              let offV := i.toNat * fstr + 1 + (2 + vr.toNat) * ss
              have hoffVBnd : offV + ss ≤ fsT.length := by
                have h1 : (2 + vr.toNat + 1) * ss ≤ (nVars + 2) * ss :=
                  Nat.mul_le_mul_right ss (by omega)
                have h2 : (2 + vr.toNat + 1) * ss = (2 + vr.toNat) * ss + ss := Nat.succ_mul _ ss
                dsimp only [offV]; omega
              let vSlice := (fsT.drop offV).take ss
              have hvSliceLen : vSlice.length = ss := by
                simp [vSlice,
                  List.length_take_of_le (show ss ≤ (fsT.drop offV).length by simp; omega)]
              have hidxBv : ((2#64 + vr) * ssBv).toNat = (2 + vr.toNat) * ss := by
                rw [BitVec.toNat_mul, BitVec.toNat_add, hssBv]
                have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
                rw [h2, Nat.mod_eq_of_lt (show 2 + vr.toNat < 2 ^ 64 by omega)]
                have hmul : (2 + vr.toNat) * ss ≤ 4098 * 66 := Nat.mul_le_mul (by omega) (by omega)
                exact Nat.mod_eq_of_lt (by omega)
              let vsPtr := facts + baseBv * (8 : BitVec 64) + (1 : BitVec 64) * (8 : BitVec 64) +
                ((2 : BitVec 64) + vr) * ssBv * (8 : BitVec 64)
              have hvsAddr : vsPtr = facts + BitVec.ofNat 64 (8 * offV) :=
                bn_slot_addr facts baseBv ((2#64 + vr) * ssBv) (i.toNat * fstr)
                  ((2 + vr.toNat) * ss) hbaseEq hidxBv
              let FRest := array64 prob ps ⋆ array64 facts (fsT.take offV) ⋆
                array64 (facts + BitVec.ofNat 64 (8 * (offV + ss))) (fsT.drop (offV + ss)) ⋆ R
              have hm1Split : (array64 vsPtr vSlice ⋆ array64 tmp1 t1' ⋆
                  array64 tmp2 t2 ⋆ array64 tmp0 t0 ⋆ FRest) m1 := by
                have h1 : (array64 facts fsT ⋆ array64 tmp1 t1' ⋆ array64 tmp2 t2 ⋆
                    array64 tmp0 t0 ⋆ (array64 prob ps ⋆ R)) m1 := by framecalc
                rw [array64_slice_out facts fsT offV ss hoffVBnd, ← hvsAddr] at h1
                clear hm1; dsimp only [FRest]; framecalc
              clear hm1
              have hvSliceWf : sbnSlotWf vSlice 0 maxLimbs :=
                sbnSlotWf_slice_of fsT offV maxLimbs ss hssEq hoffVBnd
                  (hfsTWf (2 + vr.toNat) (by omega))
              have hvSliceDec : decodeSbnAt vSlice 0 = decodeSbnAt fsT offV :=
                decodeSbnAt_slice fsT offV maxLimbs ss hssEq hoffVBnd
                  (hfsTWf (2 + vr.toNat) (by omega)).2.2.1
              apply wp_call_of_spec; apply hAdd
              dsimp only [sbnAddSignedSpec, vals, Tup.map, Arg.val]
              refine ⟨vSlice, t1', t2, t0, FRest,
                by omega, by omega, by rw [hmlBv]; exact hvSliceWf, by rw [hmlBv]; exact ht1Wf,
                by omega, by omega, by omega, by omega, by omega, by omega, hm1Split, ?_⟩
              intro ret2 t2' t0' m2 hret2 ht2'Len ht0'Len hm2 hAddPost
              clear hm1Split
              have ht2'2 : 2 ≤ t2'.length := by omega
              have hvS2 : 2 ≤ vSlice.length := by omega
              sym =>
                fsteps
                · tactic =>
                    have hm2Re : (array64 prob ps ⋆
                        array64 facts (fsT.take offV ++ vSlice ++ fsT.drop (offV + ss)) ⋆
                        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m2 := by
                      have h1 : ((array64 (facts + BitVec.ofNat 64 (8 * offV)) vSlice ⋆
                          (array64 facts (fsT.take offV) ⋆
                            array64 (facts + BitVec.ofNat 64 (8 * (offV + ss)))
                              (fsT.drop (offV + ss)))) ⋆
                          (array64 prob ps ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
                            array64 tmp2 t2' ⋆ R)) m2 := by
                        dsimp only [vsPtr] at hvsAddr
                        rw [hvsAddr] at hm2; dsimp only [FRest] at hm2; framecalc
                      rw [array64_slice_in facts fsT vSlice offV ss hoffVBnd hvSliceLen] at h1
                      clear hm2; framecalc
                    exact hFail _ t0' t1' t2' m2
                      (list_splice_length fsT vSlice offV ss hoffVBnd hvSliceLen)
                      (by omega) (by omega) (by omega) hm2Re
                · tactic =>
                    have hret2Eq : ret2 = 1#64 := by
                      rcases hret2 with h0 | h1
                      · exact absurd h0 (by assumption)
                      · exact h1
                    have ⟨ht2Wf, ht2Dec⟩ := hAddPost hret2Eq
                    rw [hmlBv] at ht2Wf
                    refine lia_load_prob_bn_copy_back hCopy
                      (vSlice := vSlice) (R := array64 tmp1 t1' ⋆ array64 tmp0 t0' ⋆ FRest)
                      (by omega) ht2Wf (by framecalc) ?_
                    intro vNew m5 hvNewLen hvNewWf hvNewDec hm5
                    have hm5Re : (array64 prob ps ⋆
                        array64 facts (fsT.take offV ++ vNew ++ fsT.drop (offV + ss)) ⋆
                        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m5 := by
                      have hre2 : ((array64 (facts + BitVec.ofNat 64 (8 * offV)) vNew ⋆
                          (array64 facts (fsT.take offV) ⋆
                            array64 (facts + BitVec.ofNat 64 (8 * (offV + ss)))
                              (fsT.drop (offV + ss)))) ⋆
                          (array64 prob ps ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
                            array64 tmp2 t2' ⋆ R)) m5 := by
                        dsimp only [vsPtr] at hvsAddr
                        rw [hvsAddr] at hm5; dsimp only [FRest] at hm5; framecalc
                      rw [array64_slice_in facts fsT vNew offV ss hoffVBnd (by omega)] at hre2
                      clear hm5; framecalc
                    clear hm5
                    sym =>
                      fsteps
                      · tactic =>
                          change Jt (offT + 2#64, t + 1#64, ()) m5
                          exact hStep vr cf vNew t0' t1' t2' m5
                            (by simp [vr, List.getD_eq_getElem?_getD,
                              show offT.toNat < ps.length by omega])
                            (by simp [cf, List.getD_eq_getElem?_getD,
                              show offT.toNat + 1 < ps.length by omega])
                            hvrLt (by omega) (by omega) (by omega) (by omega) hvNewWf
                            (by rw [hvNewDec, ht2Dec, hvSliceDec, ht1Dec]) hm5Re

private theorem lia_load_prob_bn_term_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    (hAdd : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    {prob facts tmp0 tmp1 tmp2 : BitVec 64}
    {ps fsCur fsV t0 t1 t2 : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars maxLimbs ss fstr tstr : Nat}
    {off offInit i baseBv nvBv mlBv ssBv nTerms kind d : BitVec 64} {cInt : Int}
    {exitExpr : BitVec 64 × BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hnvBv : nvBv.toNat = nVars) (hmlBv : mlBv.toNat = maxLimbs) (hssBv : ssBv.toNat = ss)
    (hmlPos : 1 ≤ maxLimbs) (hmlLe : maxLimbs ≤ 64) (hnvLe : nVars ≤ 4096)
    (hssEq : ss = maxLimbs + 2) (hfstrEq : fstr = 1 + (nVars + 2) * ss)
    (htstrLo : maxLimbs + 2 ≤ tstr) (htstrHi : tstr < 2 ^ 58)
    (ht0Len : t0.length = tstr) (ht1Len : t1.length = tstr) (ht2Len : t2.length = tstr)
    (hpsLt : ps.length < 2 ^ 58) (hoffInit : offInit.toNat = off.toNat + 3)
    (hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length)
    (hbaseEq : baseBv.toNat = i.toNat * fstr)
    (hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length)
    (hfsVLen : fsV.length = fsCur.length)
    (hmV : (array64 prob ps ⋆ array64 facts fsV ⋆ array64 tmp0 t0 ⋆
      array64 tmp1 t1 ⋆ array64 tmp2 t2 ⋆ R) mV)
    (hVPres : ∀ idx, idx < i.toNat →
      bnFactSlotsWf fsV nVars maxLimbs ss fstr idx ∧
      decodeBnFact fsV nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx)
    (hVk : fsV.getD (i.toNat * fstr) 0#64 = kind)
    (hVwf : bnFactSlotsWf fsV nVars maxLimbs ss fstr i.toNat)
    (hVdDec : decodeSbnAt fsV (i.toNat * fstr + 1) = Int.ofNat d.toNat)
    (hVcDec : decodeSbnAt fsV (i.toNat * fstr + 1 + ss) = cInt)
    (hVdot : ∀ ctx, dotEval ctx (decodeBnFact fsV nVars ss fstr i.toNat).coeffs = 0)
    (hFail : ∀ fs' t0' t1' t2' m',
      fs'.length = fsCur.length → t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fs' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) m' →
      Q (0#64, ()) m')
    (hExit : ∀ (offEnd tEnd : BitVec 64) (fsT t0' t1' t2' : List (BitVec 64)) (mT : Mem 64),
      offEnd.toNat = off.toNat + 3 + 2 * nTerms.toNat →
      fsT.length = fsCur.length →
      t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
      (array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tmp2 t2' ⋆ R) mT →
      (∀ idx, idx < i.toNat →
        bnFactSlotsWf fsT nVars maxLimbs ss fstr idx ∧
        decodeBnFact fsT nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) →
      fsT.getD (i.toNat * fstr) 0#64 = kind →
      bnFactSlotsWf fsT nVars maxLimbs ss fstr i.toNat →
      decodeSbnAt fsT (i.toNat * fstr + 1) = Int.ofNat d.toNat →
      decodeSbnAt fsT (i.toNat * fstr + 1 + ss) = cInt →
      (parseTermsW ps (off.toNat + 3) nTerms.toNat).all (fun p => decide (p.1 < nVars)) = true →
      (∀ ctx, dotEval ctx (decodeBnFact fsT nVars ss fstr i.toNat).coeffs =
        evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) nTerms.toNat)) →
      wp Γ Q X (exitExpr (offEnd, tEnd, ())) mT) :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]])
        (fun Jt =>
          Blocks.cons
            (fun p =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                  args := (Arg.var p.snd.fst, Arg.var nTerms, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p.fst, Arg.imm 8, ()) } fun p3 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var prob, Arg.var p3.fst, ()) } fun p4 =>
                Expr.load i64 (Arg.var p4.fst) fun ld =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.imm 1, ()) } fun p5 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p5.fst, Arg.imm 8, ()) } fun p6 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var prob, Arg.var p6.fst, ()) } fun p7 =>
                Expr.load i64 (Arg.var p7.fst) fun ld1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.fst, Arg.imm 2, ()) } fun p8 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
                    args := (Arg.var ld, Arg.var nvBv, ()) } fun p9 =>
                Expr.jnz (Arg.var p9.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.call (as := [i64, i64]) (bs := [i64]) "sbn_from_i64"
                  (Arg.var tmp1, Arg.var ld1, ()) fun c1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var c1.fst, Arg.imm 0, ()) } fun p10 =>
                Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var baseBv, Arg.imm 8, ()) } fun p11 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var facts, Arg.var p11.fst, ()) } fun p12 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p13 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p12.fst, Arg.var p13.fst, ()) } fun p14 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.imm 2, Arg.var ld, ()) } fun p15 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p15.fst, Arg.var ssBv, ()) } fun p16 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p16.fst, Arg.imm 8, ()) } fun p17 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p14.fst, Arg.var p17.fst, ()) } fun p18 =>
                Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
                  (Arg.var p18.fst, Arg.var tmp1, Arg.var tmp2, Arg.var tmp0, Arg.var mlBv, ())
                  fun c2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (Arg.var c2.fst, Arg.imm 0, ()) } fun p19 =>
                Expr.jnz (Arg.var p19.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 0, Arg.imm 8, ()) } fun p20 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p18.fst, Arg.var p20.fst, ()) } fun p21 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 0, Arg.imm 8, ()) } fun p22 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmp2, Arg.var p22.fst, ()) } fun p23 =>
                Expr.load i64 (Arg.var p23.fst) fun ld2 =>
                Expr.store (t := i64) (Arg.var ld2) (Arg.var p21.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p24 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p18.fst, Arg.var p24.fst, ()) } fun p25 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p26 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmp2, Arg.var p26.fst, ()) } fun p27 =>
                Expr.load i64 (Arg.var p27.fst) fun ld3 =>
                Expr.store (t := i64) (Arg.var ld3) (Arg.var p25.fst)
                (Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 2, Arg.imm 8, ()) } fun p28 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p18.fst, Arg.var p28.fst, ()) } fun p29 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 2, Arg.imm 8, ()) } fun p30 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmp2, Arg.var p30.fst, ()) } fun p31 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.imm 1, Arg.imm 8, ()) } fun p32 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var tmp2, Arg.var p32.fst, ()) } fun p33 =>
                Expr.load i64 (Arg.var p33.fst) fun ld4 =>
                Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (Arg.var p29.fst, Arg.var p31.fst, Arg.var ld4, ()) fun _ =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var p.snd.fst, Arg.imm 1, ()) } fun p34 =>
                Expr.jump Jt.fst (Arg.var p8.fst, Arg.var p34.fst, ())))))))
                (exitExpr p))
            Blocks.nil)
        fun Jt => Expr.jump Jt.fst (Arg.var offInit, Arg.imm 0, ())) mV := by
  let I_t : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨offT, t, ()⟩ mT =>
      ∃ (fsT t0T t1T t2T : List (BitVec 64)),
        fsT.length = fsCur.length ∧
        t0T.length = tstr ∧ t1T.length = tstr ∧ t2T.length = tstr ∧
        (array64 prob ps ⋆ array64 facts fsT ⋆ array64 tmp0 t0T ⋆
          array64 tmp1 t1T ⋆ array64 tmp2 t2T ⋆ R) mT ∧
        t.toNat ≤ nTerms.toNat ∧
        offT.toNat = off.toNat + 3 + 2 * t.toNat ∧
        (∀ idx, idx < i.toNat →
          bnFactSlotsWf fsT nVars maxLimbs ss fstr idx ∧
          decodeBnFact fsT nVars ss fstr idx = decodeBnFact fsCur nVars ss fstr idx) ∧
        fsT.getD (i.toNat * fstr) 0#64 = kind ∧
        bnFactSlotsWf fsT nVars maxLimbs ss fstr i.toNat ∧
        decodeSbnAt fsT (i.toNat * fstr + 1) = Int.ofNat d.toNat ∧
        decodeSbnAt fsT (i.toNat * fstr + 1 + ss) = cInt ∧
        (parseTermsW ps (off.toNat + 3) t.toNat).all (fun p => decide (p.1 < nVars)) = true ∧
        ∀ ctx, dotEval ctx (decodeBnFact fsT nVars ss fstr i.toNat).coeffs =
          evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) t.toNat)
  refine wp_while_record_mem id (fun p => nTerms.toNat - p.2.1.toNat) I_t
    (fun Jt hJt => hJt (offInit, 0#64, ()) mV
      ⟨fsV, t0, t1, t2, hfsVLen, ht0Len, ht1Len, ht2Len, hmV, by bv_omega, by bv_omega,
        hVPres, hVk, hVwf, hVdDec, hVcDec, rfl, fun ctx => by
          simpa [parseTermsW, evalTermsList] using hVdot ctx⟩) ?_
  rintro Jt ⟨offT, t, ⟨⟩⟩ mT
    ⟨fsT, t0T, t1T, t2T, hfsTLen, ht0TLen, ht1TLen, ht2TLen, hmT, htLe, hoffT,
      hTPres, hTk, hTwf, hTdDec, hTcDec, hTall, hTdot⟩ hTRec
  simp only [Blocks.get, id_eq]
  change (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 t nTerms = true → _) ∧
         (liftCmp (fun {n} => CmpOp.ult.evalBits) CmpOp.ult.evalBool i64 t nTerms = false → _)
  constructor
  · intro htCond
    have htLt : t.toNat < nTerms.toNat := by
      simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using htCond
    refine lia_load_prob_bn_term_step hCopy hFrom hAdd
      hnvBv hmlBv hssBv hmlPos hmlLe hnvLe hssEq hfstrEq htstrLo htstrHi
      ht0TLen ht1TLen ht2TLen hpsLt (by omega) hbaseEq (by omega) hTwf hmT
      (fun fs' t0' t1' t2' m' h1 h2 h3 h4 hm' => hFail fs' t0' t1' t2' m' (by omega) h2 h3 h4 hm')
      ?_
    intro vr cf vNew t0' t1' t2' m' hvrGet hcfGet hvrLt hvNewLen ht0'Len ht1'Len ht2'Len
      hvNewWf hvNewDec
    dsimp only
    intro hm'
    let offV := i.toNat * fstr + 1 + (2 + vr.toNat) * ss
    have hoffVBnd : offV + ss ≤ fsT.length := by
      have h1 : (2 + vr.toNat + 1) * ss ≤ (nVars + 2) * ss := Nat.mul_le_mul_right ss (by omega)
      have h2 : (2 + vr.toNat + 1) * ss = (2 + vr.toNat) * ss + ss := Nat.succ_mul _ ss
      dsimp only [offV]; omega
    let fsT' := fsT.take offV ++ vNew ++ fsT.drop (offV + ss)
    have hOther := bnFact_splice_preserves_other fsT vNew nVars maxLimbs ss fstr
      i.toNat offV hssEq hfstrEq hvNewLen (by dsimp only [offV]; omega) hoffVBnd
    have hSlot := bnFact_splice_slot_wf fsT vNew maxLimbs ss (i.toNat * fstr) (2 + vr.toNat)
      hssEq hoffVBnd hvNewLen hvNewWf
    have hwf' : bnFactSlotsWf fsT' nVars maxLimbs ss fstr i.toNat := by
      intro k hk
      by_cases heq : k = 2 + vr.toNat
      · subst heq; exact hSlot.1
      · exact (hSlot.2.2 k heq (hTwf k hk)).1
    have hd' := hSlot.2.2 0 (by omega) (hTwf 0 (by omega))
    have hc' := hSlot.2.2 1 (by omega) (hTwf 1 (by omega))
    have htSucc : (t + 1#64).toNat = t.toNat + 1 := by bv_omega
    refine hTRec (offT + 2#64, t + 1#64, ()) m' (by bv_omega)
      ⟨fsT', t0', t1', t2',
        by rw [list_splice_length fsT vNew offV ss hoffVBnd hvNewLen]; exact hfsTLen,
        ht0'Len, ht1'Len, ht2'Len, hm',
        by omega, by bv_omega,
        fun idx hidx =>
          let h := hOther.2.2 idx hidx (hTPres idx hidx).1
          ⟨h.1, h.2.trans (hTPres idx hidx).2⟩,
        by rw [hOther.2.1]; exact hTk,
        hwf', by simpa only [Nat.zero_mul, Nat.add_zero, hTdDec] using hd'.2,
        by simpa only [Nat.one_mul, hTcDec] using hc'.2, ?_, ?_⟩
    · rw [htSucc, parseTermsW_succ_right, List.all_append, hTall, ← hoffT, ← hvrGet]
      simp [List.all_cons, hvrLt]
    · intro ctx
      rw [htSucc, parseTermsW_succ_right, evalTermsList_append,
        ← hoffT, ← hvrGet, ← hcfGet, ← hTdot ctx,
        decodeBnFact_coeffs_splice fsT vNew nVars maxLimbs ss fstr i.toNat vr.toNat
          hssEq hvrLt hoffVBnd hvNewLen hvNewWf hTwf]
      have hgetC : (decodeBnFact fsT nVars ss fstr i.toNat).coeffs.getD vr.toNat 0 =
          decodeSbnAt fsT offV := by
        simp only [decodeBnFact, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hvrLt, Option.map_some, Option.getD_some, offV]
      rw [hvNewDec, ← hgetC]
      exact dotEval_set_add ctx (decodeBnFact fsT nVars ss fstr i.toNat).coeffs
        vr.toNat cf.toInt (by simp [decodeBnFact, hvrLt])
  · intro htNotCond
    have htEq : t.toNat = nTerms.toNat := by
      have h1 : decide (t.toNat < nTerms.toNat) = false := by
        simpa [liftCmp, CmpOp.evalBits, BitVec.ult] using htNotCond
      have h2 := of_decide_eq_false h1; omega
    exact hExit offT t fsT t0T t1T t2T mT (by omega) hfsTLen ht0TLen ht1TLen ht2TLen hmT
      hTPres hTk hTwf hTdDec hTcDec
      (by rw [← htEq]; exact hTall) (by rw [← htEq]; exact hTdot)

/-! ## 3. `lia_load_prob_bn_wp` -/

/-- WP soundness proof for `lia_load_prob_bn(prob, pwords, meta, facts, tmp)`. -/
public theorem lia_load_prob_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hFrom : Γ.Has "sbn_from_i64" sbnFromI64Spec)
    (hAdd : Γ.Has "sbn_add_signed" sbnAddSignedSpec) :
    ∀ xs m Q X, liaLoadProbBnSpec xs m Q X → Func.wp Γ lia_load_prob_bn_body xs m Q X := by
  rintro ⟨prob, pwords, mPtr, facts, tmp, ⟨⟩⟩ m Q X
    ⟨ps, ms, fs, ts, R, hpwords, hps2, hpsLt, hmagic, hnvEq, hnhEq, hcfg,
      hnhLe, hfsLen, htsLen, hm, hQ⟩
  rcases hcfg with ⟨hmsLen, hmlPos, hmlLe, hnvLe, hmfLe, hmdLe, hmfPos, hmdPos,
    hssEq, hfstrEq, hcapEq, hastrEq⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nHyps := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let maxLimbs := (ms.getD 5 0#64).toNat
  let ss := (ms.getD 6 0#64).toNat
  let fstr := (ms.getD 7 0#64).toNat
  let cap := (ms.getD 8 0#64).toNat
  let tstr := cap + 2
  have hms0 : ms[0]'(by omega) = ms.getD 0 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms1 : ms[8 / 8]'(by omega) = ms.getD 1 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms5 : ms[40 / 8]'(by omega) = ms.getD 5 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms6 : ms[48 / 8]'(by omega) = ms.getD 6 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms7 : ms[56 / 8]'(by omega) = ms.getD 7 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hms8 : ms[64 / 8]'(by omega) = ms.getD 8 0#64 := by simp [List.getD_eq_getElem?_getD, hmsLen]
  have hfstrLe : fstr ≤ 1 + 4098 * 66 := by
    have h1 : (nVars + 2) * ss ≤ 4098 * 66 := Nat.mul_le_mul (by omega) (by omega)
    dsimp only [fstr, nVars, ss] at h1 ⊢; omega
  unfold Func.wp lia_load_prob_bn_body
  sym =>
    fsteps
    · tactic =>
        let tmp1Ptr := tmp + (ms[64 / 8]'(by omega) + 2#64) * 8#64
        let tmp2Ptr := tmp + 2#64 * (ms[64 / 8]'(by omega) + 2#64) * 8#64
        have htmp1Eq : tmp1Ptr = tmp + BitVec.ofNat 64 (8 * tstr) := by
          dsimp only [tmp1Ptr]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hms8]
          have h2 : 2 % 2 ^ 64 = 2 := by decide
          have h8 : 8 % 2 ^ 64 = 8 := by decide
          rw [h2, h8, Nat.mod_eq_of_lt (show cap + 2 < 2 ^ 64 by omega),
            Nat.mul_comm tstr 8]
        have htmp2Eq : tmp2Ptr = tmp + BitVec.ofNat 64 (8 * (2 * tstr)) := by
          dsimp only [tmp2Ptr]; congr 1; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, hms8]
          have h2 : 2 % 2 ^ 64 = 2 := by decide
          have h8 : 8 % 2 ^ 64 = 8 := by decide
          rw [h2, h8, Nat.mod_eq_of_lt (show cap + 2 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 2 * tstr < 2 ^ 64 by omega), Nat.mul_comm (2 * tstr) 8]
        let t0Init := ts.take tstr
        let t1Init := (ts.drop tstr).take tstr
        let t2Init := (ts.drop (2 * tstr)).take tstr
        let t3 := (ts.drop (3 * tstr)).take tstr
        let t4 := (ts.drop (4 * tstr)).take tstr
        let t5 := ts.drop (5 * tstr)
        have ht0Len : t0Init.length = tstr :=
          List.length_take_of_le (by dsimp only [tstr, cap]; omega)
        have ht1Len : t1Init.length = tstr :=
          List.length_take_of_le (by rw [List.length_drop, htsLen]; dsimp only [tstr, cap]; omega)
        have ht2Len : t2Init.length = tstr :=
          List.length_take_of_le (by rw [List.length_drop, htsLen]; dsimp only [tstr, cap]; omega)
        have ht3Len : t3.length = tstr :=
          List.length_take_of_le (by rw [List.length_drop, htsLen]; dsimp only [tstr, cap]; omega)
        have ht4Len : t4.length = tstr :=
          List.length_take_of_le (by rw [List.length_drop, htsLen]; dsimp only [tstr, cap]; omega)
        have ht5Len : t5.length = tstr := by
          dsimp only [t5]; rw [List.length_drop, htsLen]; dsimp only [tstr, cap]; omega
        let R_tmp := array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
          array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
          array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R
        have hmInit : (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs ⋆
            array64 tmp t0Init ⋆ array64 tmp1Ptr t1Init ⋆ array64 tmp2Ptr t2Init ⋆ R_tmp) m := by
          rw [bn_tmp_split6 tmp ts tstr htsLen, ← htmp1Eq, ← htmp2Eq] at hm
          dsimp only [R_tmp, t0Init, t1Init, t2Init, t3, t4, t5]; framecalc
        clear hm
        have hRejoin : ∀ fs' t0' t1' t2' m',
            t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
            (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆
              array64 tmp t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 tmp2Ptr t2' ⋆ R_tmp) m' →
            ∃ ts', ts'.length = ts.length ∧
              (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆
                array64 tmp ts' ⋆ R) m' := by
          intro fs' t0' t1' t2' m' h0 h1 h2 hm'
          refine ⟨t0' ++ t1' ++ t2' ++ t3 ++ t4 ++ t5,
            by simp only [List.length_append, h0, h1, h2, ht3Len, ht4Len, ht5Len, htsLen]
               dsimp only [tstr, cap]; omega, ?_⟩
          have hjoin := bn_tmp_join6 tmp t0' t1' t2' t3 t4 t5 tstr
            h0 h1 h2 ht3Len ht4Len ht5Len
          have hpack : ((array64 tmp t0' ⋆
              array64 (tmp + BitVec.ofNat 64 (8 * tstr)) t1' ⋆
              array64 (tmp + BitVec.ofNat 64 (8 * (2 * tstr))) t2' ⋆
              array64 (tmp + BitVec.ofNat 64 (8 * (3 * tstr))) t3 ⋆
              array64 (tmp + BitVec.ofNat 64 (8 * (4 * tstr))) t4 ⋆
              array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5) ⋆
              (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ R)) m' := by
            rw [htmp1Eq, htmp2Eq] at hm'; dsimp only [R_tmp] at hm'; framecalc
          rw [hjoin] at hpack; framecalc
        have hFail : ∀ fs' t0' t1' t2' m',
            fs'.length = fs.length → t0'.length = tstr → t1'.length = tstr → t2'.length = tstr →
            (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆
              array64 tmp t0' ⋆ array64 tmp1Ptr t1' ⋆ array64 tmp2Ptr t2' ⋆ R_tmp) m' →
            Q (0#64, ()) m' := by
          intro fs' t0' t1' t2' m' hfl h0 h1 h2 hm'
          obtain ⟨ts', hts'Len, hm'Re⟩ := hRejoin fs' t0' t1' t2' m' h0 h1 h2 hm'
          exact hQ 0#64 fs' ts' m' (Or.inl rfl) hfl hts'Len hm'Re (fun h => absurd h (by decide))
        let I_outer : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop :=
          fun ⟨off, i, ()⟩ mCur =>
            ∃ (fsCur t0Cur t1Cur t2Cur : List (BitVec 64)) (hypsCur : List LiaHyp),
              fsCur.length = fs.length ∧
              t0Cur.length = tstr ∧ t1Cur.length = tstr ∧ t2Cur.length = tstr ∧
              (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsCur ⋆
                array64 tmp t0Cur ⋆ array64 tmp1Ptr t1Cur ⋆ array64 tmp2Ptr t2Cur ⋆ R_tmp) mCur ∧
              i.toNat ≤ nHyps ∧ off.toNat ≤ ps.length ∧
              parseHypsW ps nVars 2 i.toNat = some (hypsCur, off.toNat) ∧
              hypsCur.length = i.toNat ∧
              (∀ idx, idx < i.toNat → bnFactSlotsWf fsCur nVars maxLimbs ss fstr idx) ∧
              ∀ (ctx : Context), (∀ h ∈ hypsCur, h.holds ctx) →
                ∀ idx, idx < i.toNat → (decodeBnFact fsCur nVars ss fstr idx).holds ctx
        refine wp_while_record_mem id (fun p => nHyps - p.2.1.toNat) I_outer
          (fun J hJ => hJ (2#64, 0#64, ()) m
            ⟨fs, t0Init, t1Init, t2Init, [], rfl, ht0Len, ht1Len, ht2Len, hmInit,
              by bv_omega, by bv_omega, rfl, rfl,
              fun _ h => by bv_omega, fun _ _ _ h => by bv_omega⟩) ?_
        rintro J ⟨off, i, ⟨⟩⟩ mCur
          ⟨fsCur, t0Cur, t1Cur, t2Cur, hypsCur, hfsCurLen, ht0C, ht1C, ht2C, hmCur,
            hiLe, hoffLe, hparse, hhypsLen, hwfCur, hholdsCur⟩ hRec
        simp only [Blocks.get, id_eq]
        sym =>
          fsteps_nogrp
          · tactic => exact hFail fsCur t0Cur t1Cur t2Cur mCur hfsCurLen ht0C ht1C ht2C hmCur
          · tactic => exact hFail fsCur t0Cur t1Cur t2Cur mCur hfsCurLen ht0C ht1C ht2C hmCur
          · tactic =>
              have hiLt : i.toNat < nHyps := by
                have : i.toNat < (ms[8 / 8]'(by omega)).toNat := by bv_omega
                simpa [hms1, nHyps] using this
              have hiMf : i.toNat < maxFacts := by omega
              have hoff3 : off.toNat + 3 ≤ ps.length := by
                have h3 : BitVec.toNat (OfNat.ofNat 3 : BitVec 64) = 3 := rfl
                have hlt58 : off.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hpsLt
                have h258 : 2 ^ 58 + 3 < 2 ^ 64 := by decide
                have hnot : ¬ pwords.toNat < (BitVec.toNat off + 3) % 2 ^ 64 := by
                  simpa only [h3] using (by assumption :
                    ¬ pwords.toNat <
                      (BitVec.toNat off + BitVec.toNat (OfNat.ofNat 3 : BitVec 64)) % 2 ^ 64)
                omega
              have hidx0 : BitVec.toNat off * (8 % 2 ^ 64) % 2 ^ 64 / 8 = off.toNat := by bv_omega
              have hoff8 : (off * 8#64).toNat / 8 = off.toNat := by bv_omega
              have hoff18 : ((off + 1#64) * 8#64).toNat / 8 = off.toNat + 1 := by bv_omega
              have hoff28 : ((off + 2#64) * 8#64).toNat / 8 = off.toNat + 2 := by bv_omega
              have hps0 : ps[off.toNat]'(by omega) = ps.getD off.toNat 0#64 := by
                simp [List.getD_eq_getElem?_getD, show off.toNat < ps.length by omega]
              have hps1 : ps[off.toNat + 1]'(by omega) = ps.getD (off.toNat + 1) 0#64 := by
                simp [List.getD_eq_getElem?_getD, show off.toNat + 1 < ps.length by omega]
              have hps2' : ps[off.toNat + 2]'(by omega) = ps.getD (off.toNat + 2) 0#64 := by
                simp [List.getD_eq_getElem?_getD, show off.toNat + 2 < ps.length by omega]
              let hw0 := ps[off.toNat]'(by omega)
              let kind := hw0 &&& 255#64
              let nTerms := hw0 >>> 8#64
              let c := ps[off.toNat + 1]'(by omega)
              let d := ps[off.toNat + 2]'(by omega)
              have hhw0Match : ps[(off * 8#64).toNat / 8]'(by bv_omega) = hw0 := by
                simp only [hoff8]; rfl
              have hcMatch : ps[((off + 1#64) * 8#64).toNat / 8]'(by bv_omega) = c := by
                simp only [hoff18]; rfl
              have hdMatch : ps[((off + 2#64) * 8#64).toNat / 8]'(by bv_omega) = d := by
                simp only [hoff28]; rfl
              have hkindEq : kind.toNat = (ps.getD off.toNat 0#64).toNat % 256 := by
                rw [← hps0]
                have : (hw0 &&& 255#64).toNat = hw0.toNat % 2 ^ 8 := by
                  rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 by decide,
                    Nat.and_two_pow_sub_one_eq_mod]
                simpa [kind] using this
              have hntEq : nTerms.toNat = (ps.getD off.toNat 0#64).toNat / 256 := by
                rw [← hps0]
                have : (hw0 >>> (8 : Nat)).toNat = hw0.toNat / 2 ^ 8 := by
                  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                simpa [nTerms] using this
              have hkindLe : kind.toNat ≤ 2 := by
                have hgt : ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) <
                    (ps[off.toNat]'(by omega) &&& 255).toNat := by
                  simpa only [hidx0] using (by assumption :
                    ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) <
                      (ps[BitVec.toNat off * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by bv_omega) &&&
                        255).toNat)
                have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
                have hk : (ps[off.toNat]'(by omega) &&& 255).toNat = kind.toNat := rfl
                omega
              have hbaseEq : (i * ms[56 / 8]'(by omega)).toNat = i.toNat * fstr := by
                rw [hms7, BitVec.toNat_mul, Nat.mod_eq_of_lt]
                exact Nat.lt_of_le_of_lt
                  (Nat.mul_le_mul (show i.toNat ≤ 4096 by omega) hfstrLe) (by decide)
              have hbaseBnd : i.toNat * fstr + fstr ≤ fsCur.length := by
                rw [hfsCurLen, hfsLen]
                calc i.toNat * fstr + fstr = (i.toNat + 1) * fstr := by
                      rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ maxFacts * fstr := Nat.mul_le_mul_right fstr (by omega)
              have hiFstrLt : i.toNat * fstr < 2 ^ 60 := by
                have := Nat.mul_le_mul (show i.toNat ≤ 4096 by omega) hfstrLe; omega
              have hfstrPos : 1 ≤ fstr := by omega
              have hb0 : (i * ms[7]'(by omega) * 8#64).toNat / 8 = i.toNat * fstr := by
                have h7 : ms[7]'(by omega) = ms[56 / 8]'(by omega) := rfl
                rw [h7, BitVec.toNat_mul, hbaseEq]
                have hmod : (i.toNat * fstr * (8#64 : BitVec 64).toNat) % 2 ^ 64 =
                    i.toNat * fstr * 8 := Nat.mod_eq_of_lt (by simp; omega)
                rw [hmod, Nat.mul_div_cancel _ (by decide)]
              simp only [hhw0Match, hcMatch, hdMatch]
              refine wp_join_tup _ _
                (fun _ mJ => mCur = mJ ∧ (kind.toNat = 2 → 0 < d.toNat)) ?_ ?_
              · rintro ⟨⟩ mJ ⟨hmJ, hdivOk⟩
                rcases hmJ with rfl
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      exact hFail fsCur t0Cur t1Cur t2Cur mCur hfsCurLen ht0C ht1C ht2C hmCur
                  · tactic =>
                      exact hFail fsCur t0Cur t1Cur t2Cur mCur hfsCurLen ht0C ht1C ht2C hmCur
                  · tactic =>
                      rename_i m1 pk1 pk1Eq hpk1 hm1
                      have hntLe : nTerms.toNat ≤ 0x0fffffff := by
                        have hgt : ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                            (hw0 >>> OfNat.ofNat 8).toNat := by assumption
                        have hmax : BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) =
                            0x0fffffff := rfl
                        have hnt : (hw0 >>> OfNat.ofNat 8).toNat = nTerms.toNat := rfl
                        omega
                      have hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length := by
                        have hovf : ¬ pwords.toNat <
                            (BitVec.toNat off + BitVec.toNat (OfNat.ofNat 3 : BitVec 64) +
                              BitVec.toNat (OfNat.ofNat 2 : BitVec 64) *
                                (hw0 >>> OfNat.ofNat 8).toNat) % 2 ^ 64 := by assumption
                        have h3 : BitVec.toNat (OfNat.ofNat 3 : BitVec 64) = 3 := rfl
                        have h2 : BitVec.toNat (OfNat.ofNat 2 : BitVec 64) = 2 := rfl
                        have hnt : (hw0 >>> OfNat.ofNat 8).toNat = nTerms.toNat := rfl
                        rw [h3, h2, hnt] at hovf
                        have hlt58 : off.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hpsLt
                        have h258 : 2 ^ 58 + 3 + 2 * 0x0fffffff < 2 ^ 64 := by decide
                        omega
                      have hpk1Eq : pk1 = fsCur.set (i.toNat * fstr) kind := by
                        rw [pk1Eq, hb0]
                      let fs1 := fsCur.set (i.toNat * fstr) kind
                      have hfs1Len : fs1.length = fsCur.length := by simp [fs1]
                      have hm1' : (array64 facts fs1 ⋆
                          (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 tmp t0Cur ⋆
                            array64 tmp1Ptr t1Cur ⋆ array64 tmp2Ptr t2Cur ⋆ R_tmp)) m1 := by
                        have : fs1 = pk1 := hpk1Eq.symm
                        rw [this]; framecalc
                      clear hm1
                      have hfs1Pres : ∀ idx, idx < i.toNat →
                          bnFactSlotsWf fs1 nVars maxLimbs ss fstr idx ∧
                          decodeBnFact fs1 nVars ss fstr idx =
                            decodeBnFact fsCur nVars ss fstr idx := fun idx hidx =>
                        bnFact_set_kind_preserves_other fsCur nVars maxLimbs ss fstr
                          i.toNat idx kind hssEq hfstrEq hidx
                          (by rw [Nat.succ_mul]; exact hbaseBnd) (hwfCur idx hidx)
                      have hfs1k : fs1.getD (i.toNat * fstr) 0#64 = kind := by
                        simp [fs1, List.getD_eq_getElem?_getD,
                          show i.toNat * fstr < fsCur.length by omega]
                      refine lia_load_prob_bn_init_dc hFrom
                        (congrArg BitVec.toNat hms6) hmlPos hmlLe hssEq hfstrEq hbaseEq
                        (bn_dslot_addr facts (i * ms[56 / 8]'(by omega)) (i.toNat * fstr) hbaseEq)
                        hbaseBnd hfs1Len hm1' hfs1Pres hfs1k
                        (fun fs' m' hlen' hm' =>
                          hFail fs' t0Cur t1Cur t2Cur m' (by omega) ht0C ht1C ht2C (by framecalc))
                        ?_
                      intro fsC mC hfsCLen hmC hCPres hCk hCdWf hCdDec hCcWf hCcDec
                      refine lia_load_prob_bn_zero_loop
                        (congrArg BitVec.toNat hms0) (congrArg BitVec.toNat hms6)
                        hmlPos hmlLe hnvLe hssEq hfstrEq hbaseEq hbaseBnd hfsCLen hmC
                        hCPres hCk hCdWf hCdDec hCcWf hCcDec ?_
                      intro fsV mV hfsVLen hmV hVPres hVk hVwf hVdDec hVcDec hVdot
                      refine lia_load_prob_bn_term_loop hCopy hFrom hAdd
                        (R := array64 mPtr ms ⋆ R_tmp)
                        (congrArg BitVec.toNat hms0) (congrArg BitVec.toNat hms5)
                        (congrArg BitVec.toNat hms6)
                        hmlPos hmlLe hnvLe hssEq hfstrEq
                        (by dsimp only [tstr]; omega) (by dsimp only [tstr]; omega)
                        ht0C ht1C ht2C hpsLt (by bv_omega) hntBnd hbaseEq hbaseBnd
                        hfsVLen (by framecalc) hVPres hVk hVwf hVdDec hVcDec hVdot
                        (fun fs' t0' t1' t2' m' h1 h2 h3 h4 hm' =>
                          hFail fs' t0' t1' t2' m' (by omega) h2 h3 h4 (by framecalc))
                        ?_
                      intro offEnd tEnd fsT t0T t1T t2T mT hoffEnd hfsTLen
                        ht0T ht1T ht2T hmT hTPres hTk hTwf hTdDec hTcDec hTall hTdot
                      let hNew : LiaHyp :=
                        ⟨(ps.getD off.toNat 0#64).toNat % 256,
                         (ps.getD (off.toNat + 2) 0#64).toNat,
                         (ps.getD (off.toNat + 1) 0#64).toInt,
                         parseTermsW ps (off.toNat + 3)
                           ((ps.getD off.toNat 0#64).toNat / 256)⟩
                      have h1parse : parseHypsW ps nVars off.toNat 1 =
                          some ([hNew], offEnd.toNat) := by
                        have h := parseHypsW_one ps nVars off.toNat hoff3
                          (by rw [← hkindEq]; exact hkindLe)
                          (by intro hk2; rw [← hps2'];
                              exact hdivOk (by rw [hkindEq]; exact hk2))
                          (by rw [← hntEq]; exact hntBnd)
                          (by rw [← hntEq]; exact hTall)
                        have hntE : (hw0 >>> (OfNat.ofNat 8 : Nat)).toNat =
                            (ps.getD off.toNat 0#64).toNat / 256 := hntEq
                        rw [hoffEnd, hntE]; exact h
                      have hiSucc : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hparseNext : parseHypsW ps nVars 2 (i + 1#64).toNat =
                          some (hypsCur ++ [hNew], offEnd.toNat) := by
                        rw [hiSucc]
                        exact parseHypsW_append ps nVars i.toNat 1 2 off.toNat
                          offEnd.toNat hypsCur [hNew] hparse h1parse
                      change J (offEnd, i + 1#64, ()) mT
                      refine hRec (offEnd, i + 1#64, ()) mT (by dsimp only; rw [hiSucc]; omega)
                        ⟨fsT, t0T, t1T, t2T, hypsCur ++ [hNew], by omega,
                          ht0T, ht1T, ht2T, by framecalc, by rw [hiSucc]; omega,
                          by rw [hoffEnd]; exact hntBnd, hparseNext,
                          by simp [hhypsLen, hiSucc], ?_, ?_⟩
                      · intro idx hidx
                        rw [hiSucc] at hidx
                        by_cases hlt : idx < i.toNat
                        · exact (hTPres idx hlt).1
                        · have heq : idx = i.toNat := by omega
                          rw [heq]; exact hTwf
                      · intro ctx hAll idx hidx
                        rw [hiSucc] at hidx
                        by_cases hlt : idx < i.toNat
                        · rw [(hTPres idx hlt).2]
                          exact hholdsCur ctx
                            (fun h hh => hAll h (List.mem_append_left _ hh)) idx hlt
                        · have heq : idx = i.toNat := by omega
                          rw [heq]
                          apply decodeBnFact_holds_of_hyp ctx fsT nVars ss fstr
                            i.toNat hNew
                            (by dsimp only [hNew]; rw [hTk, hkindEq])
                            (by dsimp only [hNew]; rw [← hkindEq]; exact hkindLe)
                            (by dsimp only [hNew]; intro hk2; rw [← hps2'];
                                exact hdivOk (by rw [hkindEq]; exact hk2))
                            (by dsimp only [hNew]; rw [hTdDec]; dsimp only [d]; rw [hps2'])
                            (by dsimp only [hNew]; rw [hTcDec]; dsimp only [c]; rw [hps1])
                            (by dsimp only [hNew]; rw [← hntEq]; exact hTdot ctx)
                            (hAll hNew (List.mem_append_right _ (by simp)))
              · intro Jsc hJsc
                sym =>
                  fsteps
                  · tactic =>
                      exact hFail fsCur t0Cur t1Cur t2Cur mCur hfsCurLen ht0C ht1C ht2C hmCur
                  · tactic =>
                      have hdNe : d ≠ 0#64 := by assumption
                      exact hJsc () mCur ⟨rfl, fun _ => by bv_omega⟩
                  · tactic =>
                      have hkNe : kind ≠ 2#64 := by assumption
                      exact hJsc () mCur ⟨rfl, fun hk2 => absurd (BitVec.eq_of_toNat_eq hk2) hkNe⟩
          · tactic =>
              have hiEq : i.toNat = nHyps := by
                have : (ms[8 / 8]'(by omega)).toNat ≤ i.toNat := by bv_omega
                rw [hms1] at this; omega
              obtain ⟨tsEnd, htsEndLen, hmEnd⟩ :=
                hRejoin fsCur t0Cur t1Cur t2Cur mCur ht0C ht1C ht2C hmCur
              refine hQ 1#64 fsCur tsEnd mCur (Or.inr rfl) hfsCurLen htsEndLen hmEnd (fun _ => ?_)
              refine ⟨hypsCur, ?_, by rw [hhypsLen, hiEq],
                fun idx hidx => hwfCur idx (by rw [hiEq]; exact hidx),
                fun ctx hall idx hidx => hholdsCur ctx hall idx (by rw [hiEq]; exact hidx)⟩
              unfold parseProbW
              rw [hiEq] at hparse
              simp only [hps2, ↓reduceIte, hmagic, hnvEq, hnhEq]
              change (match parseHypsW ps nVars 2 nHyps with
                | some (hyps, _) => some (nVars, hyps)
                | none => none) = some (nVars, hypsCur)
              rw [hparse]

end LeanQbe.T.Examples.GrindCheckers.Cutsat
