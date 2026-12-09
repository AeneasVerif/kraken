/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# FrameCalc WP Proof for `lia_load_prob_fast` (`GrindCheckers.Cutsat.ProofsFastLoad`)

Proves (`set_option framecalc.check true`, `<= std3`):
- `parseTermsW_succ_right`, `evalTermsList_append`, `evalTermsList_add_const`,
  `parseHypsW_append`, `parseHypsW_one` (also reused by Mode 1 `lia_load_prob_bn_wp`)
- `lia_load_prob_fast_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Reusable `parseTermsW` / `parseHypsW` Snoc Lemmas -/

public theorem parseTermsW_succ_right (ws : List (BitVec 64)) :
    ∀ (off n : Nat),
      parseTermsW ws off (n + 1) =
        parseTermsW ws off n ++
          [((ws.getD (off + 2 * n) 0#64).toNat, (ws.getD (off + 2 * n + 1) 0#64).toInt)]
  | off, 0 => by simp [parseTermsW]
  | off, n + 1 => by
    unfold parseTermsW
    rw [parseTermsW_succ_right ws (off + 2) n]
    simp only [List.cons_append, show off + 2 + 2 * n = off + 2 * (n + 1) by omega]

public theorem evalTermsList_add_const (ctx : Context) :
    ∀ (c : Int) (ts : List (Nat × Int)),
      evalTermsList ctx c ts = c + evalTermsList ctx 0 ts
  | c, [] => by simp [evalTermsList]
  | c, (v, a) :: rest => by
    simp only [evalTermsList]
    rw [evalTermsList_add_const ctx c rest]
    omega

public theorem evalTermsList_append (ctx : Context) :
    ∀ (c : Int) (ts : List (Nat × Int)) (v : Nat) (a : Int),
      evalTermsList ctx c (ts ++ [(v, a)]) = evalTermsList ctx c ts + a * ctx.get v
  | c, [], v, a => by simp [evalTermsList]; omega
  | c, (v0, a0) :: rest, v, a => by
    simp only [List.cons_append, evalTermsList]
    rw [evalTermsList_append ctx c rest v a]
    omega

public theorem parseHypsW_append (ws : List (BitVec 64)) (nVars : Nat) :
    ∀ (n1 n2 off1 off2 off3 : Nat) (hs1 hs2 : List LiaHyp),
      parseHypsW ws nVars off1 n1 = some (hs1, off2) →
      parseHypsW ws nVars off2 n2 = some (hs2, off3) →
      parseHypsW ws nVars off1 (n1 + n2) = some (hs1 ++ hs2, off3)
  | 0, n2, off1, off2, off3, hs1, hs2, h1, h2 => by
    simp only [parseHypsW, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa [Nat.zero_add] using h2
  | n1 + 1, n2, off1, off2, off3, hs1, hs2, h1, h2 => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
    unfold parseHypsW at h1 ⊢
    dsimp only at h1 ⊢
    split at h1
    · rename_i h3
      split at h1
      · rename_i hcond
        split at h1
        · rename_i hall
          cases hm : parseHypsW ws nVars
            (off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256)) n1 with
          | none => rw [hm] at h1; cases h1
          | some p =>
            rcases p with ⟨rest, end1⟩
            rw [hm] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            rcases h1 with ⟨rfl, rfl⟩
            have hih := parseHypsW_append ws nVars n1 n2
              (off1 + 3 + 2 * ((ws.getD off1 0#64).toNat / 256)) end1 off3 rest hs2 hm h2
            rw [ite_eq_left_of_eq_true _ _ (eq_true h3),
              ite_eq_left_of_eq_true _ _ (eq_true hcond),
              ite_eq_left_of_eq_true _ _ (eq_true hall), hih]
            rfl
        · cases h1
      · cases h1
    · cases h1

public theorem parseHypsW_one (ws : List (BitVec 64)) (nVars off : Nat)
    (h3 : off + 3 ≤ ws.length)
    (hkind : (ws.getD off 0#64).toNat % 256 ≤ 2)
    (hdiv : (ws.getD off 0#64).toNat % 256 = 2 → 0 < (ws.getD (off + 2) 0#64).toNat)
    (hbnd : off + 3 + 2 * ((ws.getD off 0#64).toNat / 256) ≤ ws.length)
    (hall : (parseTermsW ws (off + 3) ((ws.getD off 0#64).toNat / 256)).all
      (fun p => decide (p.1 < nVars)) = true) :
    parseHypsW ws nVars off 1 =
      some ([⟨(ws.getD off 0#64).toNat % 256,
              (ws.getD (off + 2) 0#64).toNat,
              (ws.getD (off + 1) 0#64).toInt,
              parseTermsW ws (off + 3) ((ws.getD off 0#64).toNat / 256)⟩],
            off + 3 + 2 * ((ws.getD off 0#64).toNat / 256)) := by
  unfold parseHypsW
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true h3),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hkind, hdiv, hbnd⟩),
    ite_eq_left_of_eq_true _ _ (eq_true hall)]
  rfl

/-! ## 2. `decodeFastFact` Update Helpers -/

public theorem decodeFastFact_set_other (fs : List (BitVec 64))
    (nVars stride idx pos : Nat) (v : BitVec 64)
    (hs : stride = nVars + 3)
    (hdisj : pos < idx * stride ∨ (idx + 1) * stride ≤ pos) :
    decodeFastFact (fs.set pos v) nVars stride idx = decodeFastFact fs nVars stride idx := by
  apply decodeFastFact_eq_of_region _ _ _ _ _ _ hs
  intro k hk
  have hmul : (idx + 1) * stride = idx * stride + stride := by rw [Nat.add_mul, Nat.one_mul]
  have hne : idx * stride + k ≠ pos := by omega
  by_cases hlt : idx * stride + k < fs.length
  · simp [List.getD_eq_getElem?_getD, hlt, List.getElem_set_ne (Ne.symm hne)]
  · have hge1 : (fs.set pos v).length ≤ idx * stride + k := by simp; omega
    have hge2 : fs.length ≤ idx * stride + k := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private theorem decodeFastFact_coeffs_set_coeff (fs : List (BitVec 64))
    (nVars stride idx vr : Nat) (v : BitVec 64)
    (hvr : vr < nVars) (hbound : idx * stride + 3 + vr < fs.length) :
    (decodeFastFact (fs.set (idx * stride + 3 + vr) v) nVars stride idx).coeffs =
      (decodeFastFact fs nVars stride idx).coeffs.set vr v.toInt := by
  apply List.ext_getElem
  · simp [decodeFastFact]
  · intro k hk1 hk2
    simp only [decodeFastFact, List.length_map, List.length_range] at hk1
    by_cases heq : k = vr
    · subst heq
      simp only [decodeFastFact, List.getElem_map, List.getElem_range, List.getElem_set_self]
      simp [List.getD_eq_getElem?_getD, hbound]
    · simp only [decodeFastFact, List.getElem_map, List.getElem_range,
        List.getElem_set_ne (Ne.symm heq)]
      have hne : idx * stride + 3 + vr ≠ idx * stride + 3 + k := by omega
      by_cases hlt : idx * stride + 3 + k < fs.length
      · simp [List.getD_eq_getElem?_getD, hlt, List.getElem_set_ne hne]
      · have hge1 : (fs.set (idx * stride + 3 + vr) v).length ≤ idx * stride + 3 + k := by
          simp; omega
        have hge2 : fs.length ≤ idx * stride + 3 + k := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private theorem decodeFastFact_holds_of_hyp (ctx : Context) (fs : List (BitVec 64))
    (nVars stride idx : Nat) (h : LiaHyp)
    (hkind : (fs.getD (idx * stride) 0#64).toNat = h.kind) (hkindLe : h.kind ≤ 2)
    (hdivPos : h.kind = 2 → 0 < h.div) (hdiv : (fs.getD (idx * stride + 1) 0#64).toNat = h.div)
    (hconst : (fs.getD (idx * stride + 2) 0#64).toInt = h.const)
    (hdot : dotEval ctx (decodeFastFact fs nVars stride idx).coeffs = evalTermsList ctx 0 h.terms)
    (hholds : h.holds ctx) : (decodeFastFact fs nVars stride idx).holds ctx :=
  fact_holds_of_hyp ctx (decodeFastFact fs nVars stride idx) h hkind hkindLe hdivPos
    (by unfold decodeFastFact; dsimp only; rw [hdiv]) hconst hdot hholds

/-! ## 3. Factored Inner Loops for `lia_load_prob_fast` -/

public abbrev eFastLoadTermStep
    (prob facts baseBv nvBv offT t : BitVec 64) (Jt : Cont [i64, i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
    (Arg.var offT, Arg.imm 8, ()) } fun p3 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var prob, Arg.var p3.fst, ()) } fun p4 =>
  Expr.load i64 (Arg.var p4.fst) fun ld =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var offT, Arg.imm 1, ()) } fun p5 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
    (Arg.var p5.fst, Arg.imm 8, ()) } fun p6 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var prob, Arg.var p6.fst, ()) } fun p7 =>
  Expr.load i64 (Arg.var p7.fst) fun ld1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var offT, Arg.imm 2, ()) } fun p8 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl, args :=
    (Arg.var ld, Arg.var nvBv, ()) } fun p9 =>
  Expr.jnz (Arg.var p9.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
    (Arg.var ld1, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun p10 =>
  Expr.jnz (Arg.var p10.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var baseBv, Arg.imm 3, ()) } fun p11 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var p11.fst, Arg.var ld, ()) } fun p12 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
    (Arg.var p12.fst, Arg.imm 8, ()) } fun p13 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var facts, Arg.var p13.fst, ()) } fun p14 =>
  Expr.load i64 (Arg.var p14.fst) fun ld2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var ld2, Arg.var ld1, ()) } fun p15 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.xor i64, args :=
    (Arg.var ld2, Arg.var p15.fst, ()) } fun p16 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.xor i64, args :=
    (Arg.var ld1, Arg.var p15.fst, ()) } fun p17 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.and i64, args :=
    (Arg.var p16.fst, Arg.var p17.fst, ()) } fun p18 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64, args :=
    (Arg.var p18.fst, Arg.imm 63, ()) } fun p19 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args :=
    (Arg.var p19.fst, Arg.imm 0, ()) } fun p20 =>
  Expr.jnz (Arg.var p20.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
  (Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
    (Arg.var p15.fst, Arg.imm (t := i64) 0x8000000000000000#64, ()) } fun p21 =>
  Expr.jnz (Arg.var p21.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var baseBv, Arg.imm 3, ()) } fun p22 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var p22.fst, Arg.var ld, ()) } fun p23 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
    (Arg.var p23.fst, Arg.imm 8, ()) } fun p24 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var facts, Arg.var p24.fst, ()) } fun p25 =>
  Expr.store (t := i64) (Arg.var p15.fst) (Arg.var p25.fst)
  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var t, Arg.imm 1, ()) } fun p26 =>
  Expr.jump Jt (Arg.var p8.fst, Arg.var p26.fst, ()))))))

private theorem lia_load_prob_fast_term_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {prob facts : BitVec 64} {ps fsT : List (BitVec 64)} {R : Mem 64 → Prop} {mT : Mem 64}
    {nVars stride : Nat} {i baseBv nTerms off offT t : BitVec 64}
    {nvBv : BitVec 64}
    {Jt : Cont [i64, i64]}
    (hnvBv : nvBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hpsLt : ps.length < 2 ^ 58)
    (hbaseEq : baseBv.toNat = i.toNat * stride) (hbaseBnd : baseBv.toNat + stride ≤ fsT.length)
    (htLt : t.toNat < nTerms.toNat) (hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length)
    (hoffT : offT.toNat = off.toNat + 3 + 2 * t.toNat)
    (hmT : (array64 prob ps ⋆ array64 facts fsT ⋆ R) mT)
    (hFail : Q (0#64, ()) mT)
    (hStep : ∀ (vr cf cur : BitVec 64) (mT1 : Mem 64),
      vr = ps.getD offT.toNat 0#64 → cf = ps.getD (offT.toNat + 1) 0#64 →
      vr.toNat < nVars → cur = fsT.getD (i.toNat * stride + 3 + vr.toNat) 0#64 →
      (cur + cf).toInt = cur.toInt + cf.toInt →
      (array64 prob ps ⋆ array64 facts (fsT.set (i.toNat * stride + 3 + vr.toNat) (cur + cf)) ⋆
        R) mT1 →
      Jt (offT + 2#64, t + 1#64, ()) mT1) :
    wp Γ Q X (eFastLoadTermStep prob facts baseBv nvBv offT t Jt) mT := by
  have hoffTBnd : offT.toNat + 2 ≤ ps.length := by omega
  obtain ⟨h80, hr0, h81, _⟩ := bv_mul8_div8 (x := offT) rfl (by omega)
  have hr1 := nat_add_k_mul8_div8 offT.toNat 1 (by omega)
  sym =>
    fsteps
    · tactic =>
        rename_i hvrGe _ hovf mT1 pkT pkTEq hpkT hmT1
        let vr := ps[offT.toNat]'(by omega)
        let cf := ps[offT.toNat + 1]'(by omega)
        have hvrLt : vr.toNat < nVars := by
          simp only [hr0] at hvrGe; exact hnvBv ▸ (Nat.lt_of_not_le hvrGe)
        have hfsLe : fsT.length ≤ 2 ^ 61 :=
          array64_length_le_pow61
            (by framecalc using hmT : (array64 facts fsT ⋆ (array64 prob ps ⋆ R)) mT)
        have hpos8 : ((baseBv + 3#64 + ps[offT.toNat]'(by omega)) * 8#64).toNat / 8 =
            i.toNat * stride + 3 + vr.toNat := by
          have hv : (ps[offT.toNat]'(by omega)).toNat = vr.toNat := rfl
          have hle : baseBv.toNat + 3 + vr.toNat < 2 ^ 61 := by omega
          rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hv,
            show (3#64 : BitVec 64).toNat = 3 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mul_div_cancel _ (by decide), hbaseEq]
        have hposRaw : (baseBv.toNat + 3 + (ps[offT.toNat]'(by omega)).toNat) % 2 ^ 64 *
            (8 % 2 ^ 64) % 2 ^ 64 / 8 = i.toNat * stride + 3 + vr.toNat := by
          have hv : (ps[offT.toNat]'(by omega)).toNat = vr.toNat := rfl
          have hle : i.toNat * stride + 3 + vr.toNat < 2 ^ 61 := by omega
          rw [hv, hbaseEq, Nat.mod_eq_of_lt (by omega), show 8 % 2 ^ 64 = 8 by decide,
            Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (by decide)]
        let cur := fsT[i.toNat * stride + 3 + vr.toNat]'(by omega)
        have hsumInt : (cur + cf).toInt = cur.toInt + cf.toInt := by
          simp only [hr0, hr1, hposRaw] at hovf; exact bv64_add_no_ovf_toInt cur cf hovf
        have hpk : pkT = fsT.set (i.toNat * stride + 3 + vr.toNat) (cur + cf) := by
          simp only [h80, h81, hpos8] at pkTEq; exact pkTEq
        apply hStep vr cf cur mT1
          (getD0_eq_getElem ps _ (by omega)).symm (getD0_eq_getElem ps _ (by omega)).symm hvrLt
          (getD0_eq_getElem fsT _ (by omega)).symm hsumInt (by rw [← hpk]; framecalc)

private abbrev eFastZeroStep
    (facts baseBv v : BitVec 64) (Jz : Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var baseBv, Arg.imm 3, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var p2.fst, Arg.var v, ()) } fun p3 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
    (Arg.var p3.fst, Arg.imm 8, ()) } fun p4 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var facts, Arg.var p4.fst, ()) } fun p5 =>
  Expr.store (t := i64) (Arg.imm (t := i64) 0) (Arg.var p5.fst)
  (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
    (Arg.var v, Arg.imm 1, ()) } fun p6 =>
  Expr.jump Jz (Arg.var p6.fst, ()))

private theorem lia_load_prob_fast_zero_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {facts : BitVec 64} {fsZ : List (BitVec 64)} {R : Mem 64 → Prop} {mZ : Mem 64}
    {nVars stride : Nat} {baseBv v : BitVec 64} {Jz : Cont [i64]}
    (hstrEq : stride = nVars + 3) (hvLt : v.toNat < nVars)
    (hbaseBnd : baseBv.toNat + stride ≤ fsZ.length)
    (hmZ : (array64 facts fsZ ⋆ R) mZ)
    (hNext : ∀ mZ1,
      (array64 facts (fsZ.set (baseBv.toNat + 3 + v.toNat) 0#64) ⋆ R) mZ1 →
      Jz (v + 1#64, ()) mZ1) :
    wp Γ Q X (eFastZeroStep facts baseBv v Jz) mZ := by
  have hfsMax : fsZ.length ≤ 2 ^ 61 := array64_length_le_pow61 hmZ
  have hpos8 : ((baseBv + 3#64 + v) * 8#64).toNat / 8 = baseBv.toNat + 3 + v.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add,
      show (3#64 : BitVec 64).toNat = 3 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mul_div_cancel _ (by decide)]
  sym =>
    fsteps
    · tactic =>
        rename_i mZ1 pkZ pkZEq hpkZ hmZ1
        rw [pkZEq, hpos8] at hmZ1
        exact hmZ1

private theorem lia_load_prob_fast_fill_fact {Γ : Env} {Q : Post [i64]} {X : XPost}
    {prob mPtr facts : BitVec 64} {ps ms fsCur fs3 : List (BitVec 64)} {R : Mem 64 → Prop}
    {m3 : Mem 64} {nVars stride : Nat} {off i baseBv nvBv nTerms kind c d : BitVec 64}
    {J : Cont [i64, i64]}
    (hnvBv : nvBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (hpsLt : ps.length < 2 ^ 58)
    (hoff3 : off.toNat + 3 ≤ ps.length)
    (hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length)
    (hbaseEq : baseBv.toNat = i.toNat * stride)
    (hbaseBnd : i.toNat * stride + stride ≤ fs3.length)
    (hfs3Len : fs3.length = fsCur.length)
    (hm3 : (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fs3 ⋆ R) m3)
    (hfs3Pres : ∀ idx, idx < i.toNat →
      decodeFastFact fs3 nVars stride idx = decodeFastFact fsCur nVars stride idx)
    (hfs3k : fs3.getD (i.toNat * stride) 0#64 = kind)
    (hfs3d : fs3.getD (i.toNat * stride + 1) 0#64 = d)
    (hfs3c : fs3.getD (i.toNat * stride + 2) 0#64 = c)
    (hFail : ∀ fsT mT, fsT.length = fsCur.length →
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsT ⋆ R) mT → Q (0#64, ()) mT)
    (hDone : ∀ (offT : BitVec 64) (fsT : List (BitVec 64)) (mT : Mem 64),
      fsT.length = fsCur.length →
      (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsT ⋆ R) mT →
      offT.toNat = off.toNat + 3 + 2 * nTerms.toNat →
      (∀ idx, idx < i.toNat →
        decodeFastFact fsT nVars stride idx = decodeFastFact fsCur nVars stride idx) →
      fsT.getD (i.toNat * stride) 0#64 = kind →
      fsT.getD (i.toNat * stride + 1) 0#64 = d →
      fsT.getD (i.toNat * stride + 2) 0#64 = c →
      (parseTermsW ps (off.toNat + 3) nTerms.toNat).all (fun p => decide (p.1 < nVars)) = true →
      (∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride i.toNat).coeffs =
        evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) nTerms.toNat)) →
      J (offT, i + 1#64, ()) mT) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun p =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var p.fst, Arg.var nvBv, ()) } fun p1 =>
              Expr.jnz (Arg.var p1.fst)
                (eFastZeroStep facts baseBv p.fst Js.fst)
                (Expr.group (sig := [[i64, i64]])
                  (fun Js =>
                    Blocks.cons
                      (fun p =>
                        Expr.let_ { sig := [i64, i64], code :=
                          OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                            (Arg.var p.snd.fst, Arg.var nTerms, ()) } fun p2 =>
                        Expr.jnz (Arg.var p2.fst)
                          (eFastLoadTermStep prob facts baseBv nvBv p.fst p.snd.fst Js.fst)
                          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                            (Arg.var i, Arg.imm 1, ()) } fun p2 =>
                          Expr.jump J (Arg.var p.fst, Arg.var p2.fst, ())))
                      Blocks.nil)
                  fun Js => Expr.jump Js.fst (Arg.var (off + 3#64), Arg.imm 0, ())))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ())) m3 := by
  let I_zero : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v, ()⟩ mZ =>
      ∃ fsZ : List (BitVec 64),
        fsZ.length = fsCur.length ∧
        (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsZ ⋆ R) mZ ∧
        v.toNat ≤ nVars ∧
        (∀ idx, idx < i.toNat →
          decodeFastFact fsZ nVars stride idx = decodeFastFact fsCur nVars stride idx) ∧
        fsZ.getD (i.toNat * stride) 0#64 = kind ∧
        fsZ.getD (i.toNat * stride + 1) 0#64 = d ∧
        fsZ.getD (i.toNat * stride + 2) 0#64 = c ∧
        ∀ u, u < v.toNat → fsZ.getD (i.toNat * stride + 3 + u) 0#64 = 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_zero
    (fun Jz hJz => hJz (0#64, ()) m3
      ⟨fs3, hfs3Len, hm3, Nat.zero_le _, hfs3Pres, hfs3k, hfs3d, hfs3c,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jz ⟨v, ⟨⟩⟩ mZ ⟨fsZ, hfsZLen, hmZ, hvLe, hZPres, hZk, hZd, hZc, hZ0⟩ hZRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (fun hvLt0 => ?_) (fun hvGe => ?_)
  · have hvLt : v.toNat < nVars := hnvBv ▸ hvLt0
    have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
    refine lia_load_prob_fast_zero_step (R := array64 prob ps ⋆ array64 mPtr ms ⋆ R)
      hstrEq hvLt (by rw [hbaseEq, hfsZLen, ← hfs3Len]; exact hbaseBnd) (by framecalc) ?_
    intro mZ1 hmZ1
    rw [hbaseEq] at hmZ1
    refine hZRec (v + 1#64, ()) mZ1 (by dsimp only; rw [hv1]; omega)
      ⟨fsZ.set (i.toNat * stride + 3 + v.toNat) 0#64,
        by simp [hfsZLen], by framecalc, hv1 ▸ hvLt, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx hidx
      have hle : (idx + 1) * stride ≤ i.toNat * stride := Nat.mul_le_mul_right stride hidx
      rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
      exact hZPres idx hidx
    · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hZk
    · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hZd
    · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hZc
    · intro u hu; rw [hv1] at hu
      by_cases heq : u = v.toNat
      · subst heq; exact getD0_set_self _ _ _ (by omega)
      · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hZ0 u (by omega)
  · have hvEq : v.toNat = nVars := Nat.le_antisymm hvLe (hnvBv ▸ hvGe)
    have hdot0 : ∀ ctx,
        dotEval ctx (decodeFastFact fsZ nVars stride i.toNat).coeffs =
          evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) 0) := by
      intro ctx; simp only [parseTermsW, evalTermsList]
      apply dotEval_zero_of_forall; intro u hu
      simp only [decodeFastFact, List.length_map, List.length_range] at hu
      simp only [decodeFastFact, List.getElem_map, List.getElem_range]
      rw [hZ0 u (hvEq ▸ hu)]; rfl
    let I_term : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨offT, t, ()⟩ mT =>
      ∃ fsT : List (BitVec 64), fsT.length = fsCur.length ∧
        (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsT ⋆ R) mT ∧
        t.toNat ≤ nTerms.toNat ∧ offT.toNat = off.toNat + 3 + 2 * t.toNat ∧
        (∀ idx, idx < i.toNat →
          decodeFastFact fsT nVars stride idx = decodeFastFact fsCur nVars stride idx) ∧
        fsT.getD (i.toNat * stride) 0#64 = kind ∧
        fsT.getD (i.toNat * stride + 1) 0#64 = d ∧
        fsT.getD (i.toNat * stride + 2) 0#64 = c ∧
        (parseTermsW ps (off.toNat + 3) t.toNat).all (fun p => decide (p.1 < nVars)) = true ∧
        ∀ ctx, dotEval ctx (decodeFastFact fsT nVars stride i.toNat).coeffs =
          evalTermsList ctx 0 (parseTermsW ps (off.toNat + 3) t.toNat)
    refine wp_while_record_mem id (fun p => nTerms.toNat - p.2.1.toNat) I_term
      (fun Jt hJt => hJt (off + 3#64, 0#64, ()) mZ
        ⟨fsZ, hfsZLen, hmZ, Nat.zero_le _, by simpa using bv64_add_k_toNat off 3 (by omega),
          hZPres, hZk, hZd, hZc, rfl, hdot0⟩) ?_
    rintro Jt ⟨offT, t, ⟨⟩⟩ mT ⟨fsT, hfsTLen, hmT, htLe, hoffT,
      hTPres, hTk, hTd, hTc, hTall, hTdot⟩ hTRec
    dsimp only [Blocks.get, id_eq]
    refine wp_ult_jnz (fun htLt => ?_) (fun htGe => ?_)
    · refine lia_load_prob_fast_term_step (R := array64 mPtr ms ⋆ R)
        hnvBv hnvLe hstrEq hpsLt hbaseEq (by rw [hbaseEq, hfsTLen, ← hfs3Len]; exact hbaseBnd)
        htLt hntBnd hoffT (by framecalc) (hFail fsT mT hfsTLen hmT) ?_
      intro vr cf cur mT1 hvrGet hcfGet hvrLt hcurGet hsumInt hmT1
      have htSucc : (t + 1#64).toNat = t.toNat + 1 := bv64_add1_toNat t (by omega)
      have ho2 : (offT + 2#64).toNat = offT.toNat + 2 := bv64_add_k_toNat offT 2 (by omega)
      refine hTRec (offT + 2#64, t + 1#64, ()) mT1
        (Nat.sub_lt_sub_left htLt (htSucc ▸ Nat.lt_succ_self _))
        ⟨fsT.set (i.toNat * stride + 3 + vr.toNat) (cur + cf),
          by simp [hfsTLen], by framecalc, htSucc ▸ htLt, by rw [ho2, htSucc, hoffT]; omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro idx hidx
        have hle : (idx + 1) * stride ≤ i.toNat * stride := Nat.mul_le_mul_right stride hidx
        rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq (Or.inr (by omega))]
        exact hTPres idx hidx
      · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hTk
      · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hTd
      · rw [getD0_set_ne _ _ _ _ (by omega)]; exact hTc
      · rw [htSucc, parseTermsW_succ_right, List.all_append, hTall, ← hoffT, ← hvrGet]
        simp [List.all_cons, hvrLt]
      · intro ctx
        rw [htSucc, parseTermsW_succ_right, evalTermsList_append,
          ← hoffT, ← hvrGet, ← hcfGet, ← hTdot ctx,
          decodeFastFact_coeffs_set_coeff _ nVars stride i.toNat vr.toNat _ hvrLt (by omega)]
        have hgetC :
            (decodeFastFact fsT nVars stride i.toNat).coeffs.getD vr.toNat 0 = cur.toInt := by
          simp only [decodeFastFact, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hvrLt, Option.map_some, Option.getD_some, hcurGet]
        rw [hsumInt, ← hgetC]
        exact dotEval_set_add ctx (decodeFastFact fsT nVars stride i.toNat).coeffs
          vr.toNat cf.toInt (by simp [decodeFastFact, hvrLt])
    · have htEq : t.toNat = nTerms.toNat := Nat.le_antisymm htLe htGe
      change J (offT, i + 1#64, ()) mT
      exact hDone offT fsT mT hfsTLen hmT (htEq ▸ hoffT) hTPres hTk hTd hTc
        (htEq ▸ hTall) (htEq ▸ hTdot)

/-! ## 4. `lia_load_prob_fast_wp` -/

/-- WP proof for `lia_load_prob_fast(prob, pwords, meta, facts)`. -/
public theorem lia_load_prob_fast_wp (Γ : Env) :
    ∀ xs m Q X, liaLoadProbFastSpec xs m Q X → Func.wp Γ lia_load_prob_fast_body xs m Q X := by
  rintro ⟨prob, pwords, mPtr, facts, ⟨⟩⟩ m Q X
    ⟨ps, ms, fs, R, hpwords, hps2, hpsLt, hmagic, hnvEq, hnhEq, hmsLen,
      hnvLe, hnhLe, hmfLe, hstrEq, hfsLen, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat
  let nHyps := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat
  let stride := (ms.getD 5 0#64).toNat
  obtain ⟨hms0, _, hms1, _, _, _, hms5, _, _⟩ := fast_meta_idx ms hmsLen
  unfold Func.wp lia_load_prob_fast_body
  sym =>
    fsteps
    · tactic =>
        let I_outer : BitVec 64 × BitVec 64 × PUnit → Mem 64 → Prop := fun ⟨off, i, ()⟩ mCur =>
          ∃ (fsCur : List (BitVec 64)) (hypsCur : List LiaHyp),
            fsCur.length = fs.length ∧
            (array64 prob ps ⋆ array64 mPtr ms ⋆ array64 facts fsCur ⋆ R) mCur ∧
            i.toNat ≤ nHyps ∧ off.toNat ≤ ps.length ∧
            parseHypsW ps nVars 2 i.toNat = some (hypsCur, off.toNat) ∧
            hypsCur.length = i.toNat ∧
            ∀ (ctx : Context), (∀ h ∈ hypsCur, h.holds ctx) →
              ∀ idx, idx < i.toNat → (decodeFastFact fsCur nVars stride idx).holds ctx
        refine wp_while_record_mem id (fun p => nHyps - p.2.1.toNat) I_outer
          (fun J hJ => hJ (2#64, 0#64, ()) m
            ⟨fs, [], rfl, hm, Nat.zero_le _, hps2, rfl, rfl,
              fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) ?_
        rintro J ⟨off, i, ⟨⟩⟩ mCur ⟨fsCur, hypsCur, hfsCurLen, hmCur, hiLe, hoffLe, hparse,
          hhypsLen, hholdsCur⟩ hRec
        dsimp only [Blocks.get, id_eq]
        clear hm
        sym =>
          fsteps_nogrp
          · tactic =>
              exact hQ 0#64 fsCur mCur (Or.inl rfl) hfsCurLen hmCur (fun h => absurd h (by decide))
          · tactic =>
              exact hQ 0#64 fsCur mCur (Or.inl rfl) hfsCurLen hmCur (fun h => absurd h (by decide))
          · tactic =>
              exact hQ 0#64 fsCur mCur (Or.inl rfl) hfsCurLen hmCur (fun h => absurd h (by decide))
          · tactic =>
              have hiLt : i.toNat < nHyps := by
                have h := ‹i.toNat < (ms[8 / 8]'_).toNat›; simpa [hms1, nHyps] using h
              have hiMf : i.toNat < maxFacts := Nat.lt_of_lt_of_le hiLt hnhLe
              have hlt58 : off.toNat < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hpsLt
              have hoff3 : off.toNat + 3 ≤ ps.length := by
                have h3 : BitVec.toNat (OfNat.ofNat 3 : BitVec 64) = 3 := rfl
                have hnot : ¬ pwords.toNat < (BitVec.toNat off + 3) % 2 ^ 64 := by
                  simpa only [h3] using (by assumption :
                    ¬ pwords.toNat < (BitVec.toNat off +
                      BitVec.toNat (OfNat.ofNat 3 : BitVec 64)) % 2 ^ 64)
                rw [Nat.mod_eq_of_lt (by omega), hpwords] at hnot; exact Nat.le_of_not_lt hnot
              obtain ⟨hoff8, hidx0, hoff18, hoff28⟩ := bv_mul8_div8 (x := off) rfl hlt58
              have hidx2 := nat_add_k_mul8_div8 off.toNat 2 (by omega)
              have hps0 : ps[off.toNat]'(by omega) = ps.getD off.toNat 0#64 :=
                (getD0_eq_getElem ps _ (by omega)).symm
              have hps1 : ps[off.toNat + 1]'(by omega) = ps.getD (off.toNat + 1) 0#64 :=
                (getD0_eq_getElem ps _ (by omega)).symm
              have hps2' : ps[off.toNat + 2]'(by omega) = ps.getD (off.toNat + 2) 0#64 :=
                (getD0_eq_getElem ps _ (by omega)).symm
              let hw0 := ps[off.toNat]'(by omega)
              let kind := hw0 &&& 255#64
              let nTerms := hw0 >>> 8#64
              let c := ps[off.toNat + 1]'(by omega)
              let d := ps[off.toNat + 2]'(by omega)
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
                have hgt : ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) < (ps[off.toNat]'(by
                  omega) &&& 255).toNat := by
                  simpa only [hidx0] using (by assumption :
                    ¬ BitVec.toNat (OfNat.ofNat 2 : BitVec 64) <
                      (ps[BitVec.toNat off * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                        rw [hidx0]; omega) &&& 255).toNat)
                change ¬ 2 < kind.toNat at hgt; exact Nat.le_of_not_lt hgt
              obtain ⟨hbaseEq, hbaseBnd, hb0, hb1, hb2⟩ := fast_slot_mul_props i
                (ms[40 / 8]'(by omega)) nVars i.toNat maxFacts stride fsCur.length
                hnvLe hmfLe hstrEq hiMf (hfsCurLen.trans hfsLen) rfl (by rw [hms5])
              refine wp_join_tup _ _ (fun _ mJ => mCur = mJ ∧ (kind.toNat = 2 → 0 < d.toNat)) ?_ ?_
              · rintro ⟨⟩ mJ ⟨hmJ, hdivOk⟩
                rcases hmJ with rfl
                sym =>
                  fsteps_nogrp
                  · tactic =>
                      exact hQ 0#64 fsCur mCur (Or.inl rfl) hfsCurLen hmCur
                        (fun h => absurd h (by decide))
                  · tactic =>
                      exact hQ 0#64 fsCur mCur (Or.inl rfl) hfsCurLen hmCur
                        (fun h => absurd h (by decide))
                  · tactic =>
                      rename_i m1 pk1 pk1Eq hpk1 hm1 m2 pk2 pk2Eq hpk2 hm2 m3 pk3 pk3Eq hpk3 hm3
                      have hntLe : nTerms.toNat ≤ 0x0fffffff := by
                        have hgt : ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                            (ps[off.toNat]'(by omega) >>> OfNat.ofNat 8).toNat := by
                          simpa only [hidx0] using (by assumption :
                            ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                              (ps[BitVec.toNat off * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                                rw [hidx0]; omega) >>> OfNat.ofNat 8).toNat)
                        change ¬ 0x0fffffff < nTerms.toNat at hgt; exact Nat.le_of_not_lt hgt
                      have hntBnd : off.toNat + 3 + 2 * nTerms.toNat ≤ ps.length := by
                        have hovf : ¬ pwords.toNat <
                            (BitVec.toNat off + BitVec.toNat (OfNat.ofNat 3 : BitVec 64) +
                              BitVec.toNat (OfNat.ofNat 2 : BitVec 64) *
                                (ps[off.toNat]'(by omega) >>> OfNat.ofNat 8).toNat) % 2 ^ 64 := by
                          simpa only [hidx0] using (by assumption :
                            ¬ pwords.toNat <
                              (BitVec.toNat off + BitVec.toNat (OfNat.ofNat 3 : BitVec 64) +
                                BitVec.toNat (OfNat.ofNat 2 : BitVec 64) *
                                  (ps[BitVec.toNat off * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                                    rw [hidx0]; omega) >>> OfNat.ofNat 8).toNat) % 2 ^ 64)
                        change ¬ pwords.toNat < (off.toNat + 3 + 2 * nTerms.toNat) % 2 ^ 64 at hovf
                        rw [Nat.mod_eq_of_lt (by omega), hpwords] at hovf
                        exact Nat.le_of_not_lt hovf
                      have hpk3Eq : pk3 = ((fsCur.set (i.toNat * stride) kind).set
                          (i.toNat * stride + 1) d).set (i.toNat * stride + 2) c := by
                        rw [pk3Eq, pk2Eq, pk1Eq, hb0, hb1, hb2]
                        simp only [hoff8, hoff18, hoff28, kind, hw0, c, d]
                      let fs3 := ((fsCur.set (i.toNat * stride) kind).set
                        (i.toNat * stride + 1) d).set (i.toNat * stride + 2) c
                      have hfs3Len : fs3.length = fs.length := by simp [fs3, hfsCurLen]
                      have hm3' : (array64 prob ps ⋆ array64 mPtr ms ⋆
                          array64 facts fs3 ⋆ R) m3 := by
                        have : fs3 = pk3 := hpk3Eq.symm; rw [this]; framecalc
                      have hfs3Pres : ∀ idx, idx < i.toNat →
                          decodeFastFact fs3 nVars stride idx =
                            decodeFastFact fsCur nVars stride idx := by
                        intro idx hidx
                        have hle : (idx + 1) * stride ≤ i.toNat * stride :=
                          Nat.mul_le_mul_right stride hidx
                        rw [decodeFastFact_set_other _ nVars stride idx _ _ hstrEq
                              (Or.inr (by omega)),
                          decodeFastFact_set_other _ nVars stride idx _ _ hstrEq
                              (Or.inr (by omega)),
                          decodeFastFact_set_other _ nVars stride idx _ _ hstrEq
                              (Or.inr (by omega))]
                      have hfs3Hdr : fs3.getD (i.toNat * stride) 0#64 = kind ∧
                          fs3.getD (i.toNat * stride + 1) 0#64 = d ∧
                          fs3.getD (i.toNat * stride + 2) 0#64 = c := by
                        refine ⟨?_, ?_, ?_⟩
                        · rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
                            getD0_set_self _ _ _ (by omega)]
                        · rw [getD0_set_ne _ _ _ _ (by omega),
                            getD0_set_self _ _ _ (by simp; omega)]
                        · rw [getD0_set_self _ _ _ (by simp; omega)]
                      have hntMatch : ps[(off * 8#64).toNat / 8]'(by
                          rw [hoff8]; omega) >>> OfNat.ofNat 8 = nTerms := by
                        simp only [hoff8]; rfl
                      rw [hntMatch]
                      refine lia_load_prob_fast_fill_fact
                        (by rw [show ms[0 / 8]'(by omega) = ms.getD 0 0#64 from hms0])
                        hnvLe hstrEq hpsLt hoff3 hntBnd hbaseEq
                        (by rw [hfs3Len, ← hfsCurLen]; exact hbaseBnd)
                        (by rw [hfs3Len, hfsCurLen]) hm3' hfs3Pres hfs3Hdr.1 hfs3Hdr.2.1 hfs3Hdr.2.2
                        (fun fsT mT hlenT hmT =>
                          hQ 0#64 fsT mT (Or.inl rfl) (hlenT.trans hfsCurLen) hmT
                            (fun h => absurd h (by decide))) ?_
                      intro offT fsT mT hlenT hmT hoffT hTPres hTk hTd hTc hTall hTdot
                      let hNew : LiaHyp :=
                        ⟨(ps.getD off.toNat 0#64).toNat % 256,
                         (ps.getD (off.toNat + 2) 0#64).toNat,
                         (ps.getD (off.toNat + 1) 0#64).toInt,
                         parseTermsW ps (off.toNat + 3) ((ps.getD off.toNat 0#64).toNat / 256)⟩
                      have h1parse :
                          parseHypsW ps nVars off.toNat 1 = some ([hNew], offT.toNat) := by
                        have h := parseHypsW_one ps nVars off.toNat hoff3
                          (by rw [← hkindEq]; exact hkindLe)
                          (by intro hk2; rw [← hps2']; exact hdivOk (by rw [hkindEq]; exact hk2))
                          (by rw [← hntEq]; exact hntBnd) (by rw [← hntEq]; exact hTall)
                        simpa [hNew, hoffT, hntEq] using h
                      have hi1 : (i + 1#64).toNat = i.toNat + 1 := bv64_add1_toNat i (by omega)
                      have hparseNext : parseHypsW ps nVars 2 (i + 1#64).toNat =
                          some (hypsCur ++ [hNew], offT.toNat) := by
                        rw [hi1]; exact parseHypsW_append ps nVars i.toNat 1 2 off.toNat offT.toNat
                          hypsCur [hNew] hparse h1parse
                      refine hRec (offT, i + 1#64, ()) mT (by dsimp only; rw [hi1]; omega)
                        ⟨fsT, hypsCur ++ [hNew], hlenT.trans hfsCurLen, hmT,
                          hi1 ▸ hiLt, hoffT ▸ hntBnd, hparseNext,
                          by simp [hhypsLen, hi1], ?_⟩
                      intro ctx hAll idx hidx
                      rw [hi1] at hidx
                      by_cases hlt : idx < i.toNat
                      · rw [hTPres idx hlt]
                        exact hholdsCur ctx
                          (fun h hh => hAll h (List.mem_append_left _ hh)) idx hlt
                      · have heq : idx = i.toNat := by omega
                        rw [heq]
                        exact decodeFastFact_holds_of_hyp ctx fsT nVars stride i.toNat hNew
                          (by dsimp only [hNew]; rw [hTk, hkindEq])
                          (by dsimp only [hNew]; rw [← hkindEq]; exact hkindLe)
                          (by dsimp only [hNew]; intro hk2; rw [← hps2']
                              exact hdivOk (by rw [hkindEq]; exact hk2))
                          (by dsimp only [hNew]; rw [hTd]; dsimp only [d]; rw [hps2'])
                          (by dsimp only [hNew]; rw [hTc]; dsimp only [c]; rw [hps1])
                          (by dsimp only [hNew]; rw [← hntEq]; exact hTdot ctx)
                          (hAll hNew (List.mem_append_right _ (by simp)))
              · intro Jd hJd
                sym =>
                  fsteps
                  · tactic =>
                      exact hQ 0#64 fsCur mCur (Or.inl rfl) hfsCurLen hmCur
                        (fun h => absurd h (by decide))
                  · tactic =>
                      have hdNe : d ≠ 0#64 := by
                        have h : ps[off.toNat + 2]'(by omega) ≠ 0 := by
                          simpa only [hidx2] using (by assumption :
                            ps[(BitVec.toNat off + 2) % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                              rw [hidx2]; omega) ≠ 0)
                        exact h
                      exact hJd () mCur ⟨rfl, fun _ => Nat.pos_of_ne_zero fun h0 =>
                        hdNe (BitVec.eq_of_toNat_eq h0)⟩
                  · tactic =>
                      have hkNe : kind ≠ 2#64 := by
                        have h : ¬ ps[off.toNat]'(by omega) &&& 255 = 2 := by
                          simpa only [hidx0] using (by assumption :
                            ¬ ps[BitVec.toNat off * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by
                              rw [hidx0]; omega) &&& 255 = 2)
                        exact h
                      exact hJd () mCur ⟨rfl, fun hk2 => absurd (BitVec.eq_of_toNat_eq hk2) hkNe⟩
          · tactic =>
              have hiEq : i.toNat = nHyps := by
                have h := ‹¬ i.toNat < (ms[8 / 8]'_).toNat›
                rw [hms1] at h; exact Nat.le_antisymm hiLe (Nat.le_of_not_lt h)
              refine hQ 1#64 fsCur mCur (Or.inr rfl) hfsCurLen hmCur (fun _ => ?_)
              refine ⟨hypsCur, parseProbW_of_hyps ps nVars nHyps hypsCur off.toNat hps2 hmagic
                hnvEq hnhEq (hiEq ▸ hparse), hhypsLen.trans hiEq,
                fun ctx hall idx hidx => hholdsCur ctx hall idx (hiEq ▸ hidx)⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
