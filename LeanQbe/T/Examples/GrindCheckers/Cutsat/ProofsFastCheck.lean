/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsFastLoad
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step

/-!
# Mode 0 Top-Level WP Proof: `lia_check_fast` (`GrindCheckers.Cutsat.ProofsFastCheck`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for `lia_check_fast(prob, pwords, cert, cwords, work, wwords)`, composing all Mode 0 step specs
into `liaCheckWordsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers for Workspace Splitting & `FastSemInv` Preservation -/

private theorem fast_sem_inv_append (ctx : Context) (ms ms' fs fs' bs : List (BitVec 64))
    (hcfg : FastMetaSameCfg ms ms')
    (hsp : ms'.getD 3 0#64 = ms.getD 3 0#64)
    (hnf' : (ms'.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1)
    (hmax : (ms.getD 1 0#64).toNat + 1 ≤ (ms.getD 2 0#64).toNat)
    (hpre : ∀ i, i < (ms.getD 1 0#64).toNat →
      decodeFastFact fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i =
        decodeFastFact fs (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i)
    (hsound : (∀ i, i < (ms.getD 1 0#64).toNat →
        (decodeFastFact fs (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat i).holds ctx) →
      (decodeFastFact fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat
        (ms.getD 1 0#64).toNat).holds ctx)
    (hinv : FastSemInv ctx ms fs bs) :
    FastSemInv ctx ms' fs' bs := by
  unfold FastSemInv at hinv ⊢
  dsimp only at hinv ⊢
  rw [hcfg.2.1, hcfg.2.2.1, hcfg.2.2.2.1, hcfg.2.2.2.2, hsp, hnf']
  refine stackInv_append_derived ctx
    (decodeFastFacts fs (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat (ms.getD 2 0#64).toNat)
    (decodeFastFacts fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat (ms.getD 2 0#64).toNat)
    (ms.getD 1 0#64).toNat
    (decodeFastBStack bs (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat (ms.getD 4 0#64).toNat)
    (ms.getD 3 0#64).toNat
    (decodeFastFact fs' (ms.getD 0 0#64).toNat (ms.getD 5 0#64).toNat (ms.getD 1 0#64).toNat)
    hinv.1 hinv.2
    (fun i hi => by
      rw [decodeFastFacts_getD _ _ _ _ i (by omega), decodeFastFacts_getD _ _ _ _ i (by omega)]
      exact hpre i hi)
    (decodeFastFacts_getD _ _ _ _ (ms.getD 1 0#64).toNat (by omega))
    (fun hAll => hsound fun i hi => by
      have := hAll i hi
      rwa [decodeFastFacts_getD _ _ _ _ i (by omega)] at this)

private theorem array64_split5 (w : BitVec 64) (ws : List (BitVec 64))
    (n0 n1 n2 n3 : Nat) (hsum : n0 + n1 + n2 + n3 ≤ ws.length) :
    array64 w ws =
      (array64 w (ws.take n0) ⋆
        array64 (w + BitVec.ofNat 64 (8 * n0)) ((ws.drop n0).take n1) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) ((ws.drop (n0 + n1)).take n2) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) ((ws.drop (n0 + n1 + n2)).take n3) ⋆
        array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3)))
          (ws.drop (n0 + n1 + n2 + n3))) := by
  have haddr : ∀ a b : Nat,
      w + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        w + BitVec.ofNat 64 (8 * (a + b)) := by
    intro a b; rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.mul_add]
  rw [array64_split_at w ws n0 (by omega)]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * n0)) (ws.drop n0) n1 (by simp; omega)]
  rw [haddr n0 n1, List.drop_drop]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * (n0 + n1))) (ws.drop (n0 + n1)) n2
    (by simp; omega)]
  rw [haddr (n0 + n1) n2, List.drop_drop]
  rw [array64_split_at (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) (ws.drop (n0 + n1 + n2)) n3
    (by simp; omega)]
  rw [haddr (n0 + n1 + n2) n3, List.drop_drop]
  simp only [sep_assoc]

private theorem array64_join5 (w : BitVec 64) {n0 n1 n2 n3 : Nat}
    (l0 l1 l2 l3 l4 : List (BitVec 64))
    (h0 : l0.length = n0) (h1 : l1.length = n1) (h2 : l2.length = n2) (h3 : l3.length = n3) :
    (array64 w l0 ⋆
      array64 (w + BitVec.ofNat 64 (8 * n0)) l1 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1))) l2 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2))) l3 ⋆
      array64 (w + BitVec.ofNat 64 (8 * (n0 + n1 + n2 + n3))) l4) =
      array64 w (l0 ++ l1 ++ l2 ++ l3 ++ l4) := by
  rw [array64_append, array64_append, array64_append, array64_append]
  simp only [List.length_append, h0, h1, h2, h3, sep_assoc]

/-! ## 2. Step-Dispatch Helper for `lia_check_fast` -/

/-- State bundle passed across one iteration of `lia_check_fast`'s replay loop. -/
private def FastStepPost (cert work factsP bstackP accP : BitVec 64)
    (cs : List (BitVec 64)) (R : Mem 64 → Prop)
    (nVarsBv maxFactsBv maxDepthBv : BitVec 64) (offPrev : Nat)
    (hyps : List LiaHyp) : BitVec 64 × PUnit → Mem 64 → Prop :=
  fun ⟨st, ()⟩ m' =>
    let stride := nVarsBv.toNat + 3
    let fWords := maxFactsBv.toNat * stride
    let bWords := maxDepthBv.toNat * (stride + 1)
    let aWords := 4 * (nVarsBv.toNat + 1) + 4
    ∃ ms' fs' bs' as',
      (st = 0#64 ∨ st = 1#64) ∧
      ms'.length = 8 ∧ fs'.length = fWords ∧ bs'.length = bWords ∧ as'.length = aWords ∧
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ R) m' ∧
      (st = 1#64 →
        ms'.getD 0 0#64 = nVarsBv ∧ ms'.getD 2 0#64 = maxFactsBv ∧
        ms'.getD 4 0#64 = maxDepthBv ∧ ms'.getD 5 0#64 = nVarsBv + 3#64 ∧
        (ms'.getD 1 0#64).toNat ≤ maxFactsBv.toNat ∧
        (ms'.getD 3 0#64).toNat ≤ maxDepthBv.toNat ∧
        offPrev + 1 ≤ (ms'.getD 6 0#64).toNat ∧
        (ms'.getD 6 0#64).toNat ≤ cs.length ∧
        (∀ j, j < (ms'.getD 3 0#64).toNat →
          (bs'.getD (j * (stride + 1)) 0#64).toNat < maxFactsBv.toNat) ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx ms' fs' bs')

private theorem lia_check_fast_acc_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    {fn : String} (hFn : Γ.Has fn liaStepFastAccSpec)
    {cert cwords work factsP bstackP accP nVarsBv maxFactsBv maxDepthBv : BitVec 64}
    {cs mp1 fsW bsW asW : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {offPrev : Nat} {hyps : List LiaHyp} {J : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hnvLe : nVarsBv.toNat ≤ 65536) (hmfLe : maxFactsBv.toNat ≤ 65536)
    (hmfPos : 1 ≤ maxFactsBv.toNat)
    (hml : mp1.length = 8)
    (hfl : fsW.length = maxFactsBv.toNat * (nVarsBv.toNat + 3))
    (hbl : bsW.length = maxDepthBv.toNat * (nVarsBv.toNat + 3 + 1))
    (hal : asW.length = 4 * (nVarsBv.toNat + 1) + 4)
    (hm0 : mp1.getD 0 0#64 = nVarsBv) (hm2 : mp1.getD 2 0#64 = maxFactsBv)
    (hm4 : mp1.getD 4 0#64 = maxDepthBv) (hm5 : mp1.getD 5 0#64 = nVarsBv + 3#64)
    (hnf : (mp1.getD 1 0#64).toNat ≤ maxFactsBv.toNat)
    (hsp : (mp1.getD 3 0#64).toNat ≤ maxDepthBv.toNat)
    (hoff : (mp1.getD 6 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hBs : ∀ j, j < (mp1.getD 3 0#64).toNat →
      (bsW.getD (j * (nVarsBv.toNat + 3 + 1)) 0#64).toNat < maxFactsBv.toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ R) m1)
    (hJ : ∀ p m', FastStepPost cert work factsP bstackP accP cs R
      nVarsBv maxFactsBv maxDepthBv offPrev hyps p m' → J p m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) fn
        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP, ())
        fun r => Expr.jump J (Arg.var r.fst, ())) m1 := by
  have hstrBv : (nVarsBv + 3#64).toNat = nVarsBv.toNat + 3 := by bv_omega
  apply wp_call_of_spec; apply hFn
  dsimp only [liaStepFastAccSpec, vals, Tup.map, Arg.val]
  refine ⟨cs, mp1, fsW, asW, array64 bstackP bsW ⋆ R,
    hcw, hcsLt, hml, by rw [hm0]; exact hnvLe, by rw [hm2]; exact hmfLe,
    by rw [hm2]; exact hmfPos, by rw [hm2]; exact hnf,
    by rw [hm5, hm0]; exact hstrBv, by rw [hfl, hm2, hm5, hstrBv],
    by rw [hal, hm0], by omega, by framecalc, ?_⟩
  intro ret ms' fs' as' m' hret hml' hfl' hal' hm' hok
  refine hJ (ret, ()) m' ⟨ms', fs', bsW, as', hret, hml', by omega, hbl, by omega,
    by framecalc, fun hr1 => ?_⟩
  have ⟨hcfg', hsp', hnf', hmax', hoff1, hoff2, hpre', hsnd'⟩ := hok hr1
  refine ⟨by rw [hcfg'.2.1, hm0], by rw [hcfg'.2.2.1, hm2],
    by rw [hcfg'.2.2.2.1, hm4], by rw [hcfg'.2.2.2.2, hm5],
    by rw [hnf', ← hm2]; exact hmax', by rw [hsp']; exact hsp,
    by omega, hoff2, by rw [hsp']; exact hBs,
    fun ctx hh => fast_sem_inv_append ctx mp1 ms' fsW fs' bsW hcfg' hsp' hnf' hmax'
      hpre' (hsnd' ctx) (hInv ctx hh)⟩

private theorem lia_check_fast_dispatch {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFarkas : Γ.Has "lia_farkas_fast" liaStepFastAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_fast" liaCeilDivFastSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_fast" liaStepFastAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_fast" liaStepFastAccSpec)
    (hBranch : Γ.Has "lia_branch_fast" liaBranchFastSpec)
    (hUnsat : Γ.Has "lia_unsat_fast" liaUnsatFastSpec)
    {cert cwords work factsP bstackP accP op nVarsBv maxFactsBv maxDepthBv : BitVec 64}
    {cs mp1 fsW bsW asW : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {offPrev : Nat} {hyps : List LiaHyp} {Jst : Cont [i64]}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hnvLe : nVarsBv.toNat ≤ 65536) (hmfLe : maxFactsBv.toNat ≤ 65536)
    (hmdLe : maxDepthBv.toNat ≤ 4096) (hmfPos : 1 ≤ maxFactsBv.toNat)
    (hmdPos : 1 ≤ maxDepthBv.toNat)
    (hml : mp1.length = 8)
    (hfl : fsW.length = maxFactsBv.toNat * (nVarsBv.toNat + 3))
    (hbl : bsW.length = maxDepthBv.toNat * (nVarsBv.toNat + 3 + 1))
    (hal : asW.length = 4 * (nVarsBv.toNat + 1) + 4)
    (hm0 : mp1.getD 0 0#64 = nVarsBv) (hm2 : mp1.getD 2 0#64 = maxFactsBv)
    (hm4 : mp1.getD 4 0#64 = maxDepthBv) (hm5 : mp1.getD 5 0#64 = nVarsBv + 3#64)
    (hnf : (mp1.getD 1 0#64).toNat ≤ maxFactsBv.toNat)
    (hsp : (mp1.getD 3 0#64).toNat ≤ maxDepthBv.toNat)
    (hoff : (mp1.getD 6 0#64).toNat = offPrev + 1) (hoffLe : offPrev + 1 ≤ cs.length)
    (hBs : ∀ j, j < (mp1.getD 3 0#64).toNat →
      (bsW.getD (j * (nVarsBv.toNat + 3 + 1)) 0#64).toNat < maxFactsBv.toNat)
    (hInv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx mp1 fsW bsW)
    (hm1 : (array64 cert cs ⋆ array64 work mp1 ⋆ array64 factsP fsW ⋆
      array64 bstackP bsW ⋆ array64 accP asW ⋆ R) m1)
    (hFail : Q (0#64, ()) m1)
    (hWin : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fsW.length →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bsW ⋆ array64 accP asW ⋆ R) m' →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m')
    (hJst : ∀ p m', FastStepPost cert work factsP bstackP accP cs R
      nVarsBv maxFactsBv maxDepthBv offPrev hyps p m' → Jst p m') :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
          (Arg.var op, Arg.imm 1, ()) } fun p1 =>
      Expr.jnz (Arg.var p1.fst)
        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_farkas_fast"
          (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP, ())
          fun r => Expr.jump Jst (Arg.var r.fst, ()))
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun p => Expr.jump Jst (Arg.var p.fst, ())) Blocks.nil)
          fun J2 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                (Arg.var op, Arg.imm 2, ()) } fun p2 =>
            Expr.jnz (Arg.var p2.fst)
              (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lia_ceildiv_fast"
                (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, ())
                fun r => Expr.jump J2.fst (Arg.var r.fst, ()))
              (Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun p => Expr.jump J2.fst (Arg.var p.fst, ())) Blocks.nil)
                fun J3 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                      (Arg.var op, Arg.imm 3, ()) } fun p3 =>
                  Expr.jnz (Arg.var p3.fst)
                    (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_dvdcomb_fast"
                      (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP, ())
                      fun r => Expr.jump J3.fst (Arg.var r.fst, ()))
                    (Expr.group (sig := [[i64]])
                      (fun _ => Blocks.cons (fun p =>
                        Expr.jump J3.fst (Arg.var p.fst, ())) Blocks.nil)
                      fun J4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                            (Arg.var op, Arg.imm 4, ()) } fun p4 =>
                        Expr.jnz (Arg.var p4.fst)
                          (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                            [i64]) "lia_dvdtight_fast"
                            (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                              Arg.var accP, ())
                            fun r => Expr.jump J4.fst (Arg.var r.fst, ()))
                          (Expr.group (sig := [[i64]])
                            (fun _ => Blocks.cons (fun p =>
                              Expr.jump J4.fst (Arg.var p.fst, ())) Blocks.nil)
                            fun J5 =>
                              Expr.let_
                                { sig := [i64, i64], code :=
                                  OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                    (Arg.var op, Arg.imm 5, ()) } fun p5 =>
                              Expr.jnz (Arg.var p5.fst)
                                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                                  [i64]) "lia_branch_fast"
                                  (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                    Arg.var bstackP, ())
                                  fun r => Expr.jump J5.fst (Arg.var r.fst, ()))
                                (Expr.let_
                                  { sig := [i64, i64], code :=
                                    OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                      (Arg.var op, Arg.imm 6, ()) } fun p6 =>
                                Expr.jnz (Arg.var p6.fst)
                                  (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                                    [i64]) "lia_unsat_fast"
                                    (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                      Arg.var bstackP, ())
                                    fun r =>
                                      Expr.let_
                                        { sig := [i64, i64], code :=
                                          OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                            (Arg.var r.fst, Arg.imm 2, ()) } fun p2' =>
                                      Expr.jnz (Arg.var p2'.fst) (Expr.ret (Arg.imm (t :=
                                        i64) 1, ()))
                                        (Expr.jump J5.fst (Arg.var r.fst, ())))
                                  (Expr.ret (Arg.imm (t := i64) 0, ())))))))) m1 := by
  have hstrBv : (nVarsBv + 3#64).toNat = nVarsBv.toNat + 3 := by bv_omega
  let Post := FastStepPost cert work factsP bstackP accP cs R nVarsBv maxFactsBv maxDepthBv offPrev
    hyps
  sym =>
    fsteps_nogrp
    · tactic =>
        exact lia_check_fast_acc_call hFarkas hcw hcsLt hnvLe hmfLe hmfPos hml hfl hbl hal
          hm0 hm2 hm4 hm5 hnf hsp hoff hoffLe hBs hInv hm1 hJst
    · tactic =>
        refine wp_join_tup _ _ Post hJst ?_
        intro J2 hJ2
        sym =>
          fsteps_nogrp
          · tactic =>
              apply wp_call_of_spec; apply hCeil
              dsimp only [liaCeilDivFastSpec, vals, Tup.map, Arg.val]
              refine ⟨cs, mp1, fsW, array64 bstackP bsW ⋆ array64 accP asW ⋆ R,
                hcw, hcsLt, hml, by rw [hm0]; exact hnvLe, by rw [hm2]; exact hmfLe,
                by rw [hm2]; exact hmfPos, by rw [hm2]; exact hnf,
                by rw [hm5, hm0]; exact hstrBv, by rw [hfl, hm2, hm5, hstrBv],
                by omega, by framecalc, ?_⟩
              intro ret ms' fs' m' hret hml' hfl' hm' hok
              refine hJ2 (ret, ()) m' ⟨ms', fs', bsW, asW, hret, hml', by omega, hbl, hal,
                by framecalc, fun hr1 => ?_⟩
              have ⟨hcfg', hsp', hnf', hmax', hoff1, hoff2, hpre', hsnd'⟩ := hok hr1
              refine ⟨by rw [hcfg'.2.1, hm0], by rw [hcfg'.2.2.1, hm2],
                by rw [hcfg'.2.2.2.1, hm4], by rw [hcfg'.2.2.2.2, hm5],
                by rw [hnf', ← hm2]; exact hmax', by rw [hsp']; exact hsp,
                by omega, hoff2, by rw [hsp']; exact hBs,
                fun ctx hh => fast_sem_inv_append ctx mp1 ms' fsW fs' bsW hcfg' hsp' hnf' hmax'
                  hpre' (hsnd' ctx) (hInv ctx hh)⟩
          · tactic =>
              refine wp_join_tup _ _ Post hJ2 ?_
              intro J3 hJ3
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact lia_check_fast_acc_call hDvdComb hcw hcsLt hnvLe hmfLe hmfPos hml hfl hbl
                      hal
                      hm0 hm2 hm4 hm5 hnf hsp hoff hoffLe hBs hInv hm1 hJ3
                · tactic =>
                    refine wp_join_tup _ _ Post hJ3 ?_
                    intro J4 hJ4
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          exact lia_check_fast_acc_call hDvdTight hcw hcsLt hnvLe hmfLe hmfPos hml
                            hfl hbl hal
                            hm0 hm2 hm4 hm5 hnf hsp hoff hoffLe hBs hInv hm1 hJ4
                      · tactic =>
                          refine wp_join_tup _ _ Post hJ4 ?_
                          intro J5 hJ5
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                apply wp_call_of_spec; apply hBranch
                                dsimp only [liaBranchFastSpec, vals, Tup.map, Arg.val]
                                refine ⟨cs, mp1, fsW, bsW, array64 accP asW ⋆ R,
                                  hcw, hcsLt, hml, by rw [hm0]; exact hnvLe,
                                  by rw [hm2]; exact hmfLe, by rw [hm4]; exact hmdLe,
                                  by rw [hm2]; exact hmfPos, by rw [hm4]; exact hmdPos,
                                  by rw [hm2]; exact hnf, by rw [hm4]; exact hsp,
                                  by rw [hm5, hm0]; exact hstrBv,
                                  by rw [hfl, hm2, hm5, hstrBv],
                                  by rw [hbl, hm4, hm5, hstrBv],
                                  by omega, by framecalc, ?_⟩
                                intro ret ms' fs' bs' m' hret hml' hfl' hbl' hm' hok
                                refine hJ5 (ret, ()) m' ⟨ms', fs', bs', asW, hret, hml',
                                  by omega, by omega, hal, by framecalc, fun hr1 => ?_⟩
                                have ⟨hcfg', hnf', hmax', hsp', hmd', hoff1, hoff2, hBs', hInv'⟩ :=
                                  hok hr1
                                refine ⟨by rw [hcfg'.2.1, hm0], by rw [hcfg'.2.2.1, hm2],
                                  by rw [hcfg'.2.2.2.1, hm4], by rw [hcfg'.2.2.2.2, hm5],
                                  by rw [hnf', ← hm2]; exact hmax',
                                  by rw [hsp', ← hm4]; exact hmd',
                                  by omega, hoff2, ?_, fun ctx hh => hInv' ctx (hInv ctx hh)⟩
                                rw [hsp']
                                have hBsIn : ∀ j, j < (mp1.getD 3 0#64).toNat →
                                    (bsW.getD (j * ((mp1.getD 5 0#64).toNat + 1)) 0#64).toNat <
                                      (mp1.getD 2 0#64).toNat := by
                                  intro j hj; rw [hm2, hm5, hstrBv]; exact hBs j hj
                                intro j hj
                                have h1 := hBs' hBsIn j hj
                                rwa [hm2, hm5, hstrBv] at h1
                            · tactic =>
                                apply wp_call_of_spec; apply hUnsat
                                dsimp only [liaUnsatFastSpec, vals, Tup.map, Arg.val]
                                refine ⟨cs, mp1, fsW, bsW, array64 accP asW ⋆ R,
                                  hcw, hcsLt, hml, by rw [hm0]; exact hnvLe,
                                  by rw [hm2]; exact hmfLe, by rw [hm4]; exact hmdLe,
                                  by rw [hm2]; exact hmfPos, by rw [hm4]; exact hmdPos,
                                  by rw [hm2]; exact hnf, by rw [hm4]; exact hsp,
                                  by rw [hm5, hm0]; exact hstrBv,
                                  by rw [hfl, hm2, hm5, hstrBv],
                                  by rw [hbl, hm4, hm5, hstrBv],
                                  by omega,
                                  fun j hj => by rw [hm2, hm5, hstrBv]; exact hBs j hj,
                                  by framecalc, ?_⟩
                                intro ret ms' fs' m' hret hml' hfl' hm' hpop hroot
                                sym =>
                                  fsteps_nogrp
                                  · tactic =>
                                      have hr2 : ret = 2#64 := by assumption
                                      exact hWin ms' fs' m' hml' hfl' (by framecalc)
                                        (fun ctx hh => hroot hr2 ctx (hInv ctx hh))
                                  · tactic =>
                                      have hne2 : ret ≠ 2#64 := by assumption
                                      have hret01 : ret = 0#64 ∨ ret = 1#64 := by
                                        rcases hret with rfl | rfl | rfl
                                        · exact Or.inl rfl
                                        · exact Or.inr rfl
                                        · exact absurd rfl hne2
                                      refine hJ5 (ret, ()) m' ⟨ms', fs', bsW, asW,
                                        hret01, hml', by omega, hbl, hal,
                                        by framecalc, fun hr1 => ?_⟩
                                      have ⟨hcfg', hnf', hsp', hoff1, hoff2, hInv'⟩ := hpop hr1
                                      refine ⟨by rw [hcfg'.2.1, hm0],
                                        by rw [hcfg'.2.2.1, hm2],
                                        by rw [hcfg'.2.2.2.1, hm4],
                                        by rw [hcfg'.2.2.2.2, hm5],
                                        by rw [hm2] at hnf'; exact hnf',
                                        by omega, by omega, hoff2,
                                        fun j hj => hBs j (by omega),
                                        fun ctx hh => hInv' ctx (hInv ctx hh)⟩
                            · tactic => exact hFail

/-! ## 3. Main Replay Loop Helper (`lia_check_fast_loop`) & `lia_check_fast_wp` -/

private theorem lia_check_fast_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFarkas : Γ.Has "lia_farkas_fast" liaStepFastAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_fast" liaCeilDivFastSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_fast" liaStepFastAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_fast" liaStepFastAccSpec)
    (hBranch : Γ.Has "lia_branch_fast" liaBranchFastSpec)
    (hUnsat : Γ.Has "lia_unsat_fast" liaUnsatFastSpec)
    {cert cwords work factsP bstackP accP nVarsBv maxFactsBv maxDepthBv : BitVec 64}
    {cs ms0 fs0 bs0 as0 : List (BitVec 64)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {hyps : List LiaHyp}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hnvLe : nVarsBv.toNat ≤ 65536) (hmfLe : maxFactsBv.toNat ≤ 65536)
    (hmdLe : maxDepthBv.toNat ≤ 4096) (hmfPos : 1 ≤ maxFactsBv.toNat)
    (hmdPos : 1 ≤ maxDepthBv.toNat)
    (hml0 : ms0.length = 8)
    (hfl0 : fs0.length = maxFactsBv.toNat * (nVarsBv.toNat + 3))
    (hbl0 : bs0.length = maxDepthBv.toNat * (nVarsBv.toNat + 3 + 1))
    (hal0 : as0.length = 4 * (nVarsBv.toNat + 1) + 4)
    (hm0_0 : ms0.getD 0 0#64 = nVarsBv) (hm0_2 : ms0.getD 2 0#64 = maxFactsBv)
    (hm0_4 : ms0.getD 4 0#64 = maxDepthBv) (hm0_5 : ms0.getD 5 0#64 = nVarsBv + 3#64)
    (hnf0 : (ms0.getD 1 0#64).toNat ≤ maxFactsBv.toNat)
    (hsp0 : (ms0.getD 3 0#64).toNat ≤ maxDepthBv.toNat)
    (hoff0 : (ms0.getD 6 0#64).toNat ≤ cs.length)
    (hBs0 : ∀ j, j < (ms0.getD 3 0#64).toNat →
      (bs0.getD (j * (nVarsBv.toNat + 3 + 1)) 0#64).toNat < maxFactsBv.toNat)
    (hInv0 : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx ms0 fs0 bs0)
    (hm0 : (array64 cert cs ⋆ array64 work ms0 ⋆ array64 factsP fs0 ⋆
      array64 bstackP bs0 ⋆ array64 accP as0 ⋆ R) m0)
    (hFail : ∀ ms' fs' bs' as' m',
      ms'.length = 8 → fs'.length = fs0.length → bs'.length = bs0.length →
      as'.length = as0.length →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ R) m' → Q (0#64, ()) m')
    (hWin : ∀ ms' fs' bs' as' m',
      ms'.length = 8 → fs'.length = fs0.length → bs'.length = bs0.length →
      as'.length = as0.length →
      (array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
        array64 bstackP bs' ⋆ array64 accP as' ⋆ R) m' →
      (∀ ctx, ¬ (∀ h ∈ hyps, h.holds ctx)) → Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun Jw =>
          Blocks.cons
            (fun _ =>
              Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                (Arg.imm 6, Arg.imm 8, ()) } fun p0 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                (Arg.var work, Arg.var p0.fst, ()) } fun p1 =>
              Expr.load i64 (Arg.var p1.fst) fun ld0 =>
              Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args :=
                (Arg.var ld0, Arg.var cwords, ()) } fun pc =>
              Expr.jnz (Arg.var pc.fst)
                (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 6, Arg.imm 8, ()) } fun q0 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var work, Arg.var q0.fst, ()) } fun q1 =>
                Expr.load i64 (Arg.var q1.fst) fun ldOff =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.var ldOff, Arg.imm 8, ()) } fun q2 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var cert, Arg.var q2.fst, ()) } fun q3 =>
                Expr.load i64 (Arg.var q3.fst) fun ldOp =>
                Expr.let_ { sig := [i64, i64], code := OpCode.mul i64, args :=
                  (Arg.imm 6, Arg.imm 8, ()) } fun q4 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var work, Arg.var q4.fst, ()) } fun q5 =>
                Expr.let_ { sig := [i64, i64], code := OpCode.add i64, args :=
                  (Arg.var ldOff, Arg.imm 1, ()) } fun q6 =>
                Expr.store (t := i64) (Arg.var q6.fst) (Arg.var q5.fst)
                (Expr.group (sig := [[i64]])
                  (fun _ =>
                    Blocks.cons
                      (fun pst =>
                        Expr.let_ { sig := [i64, i64], code :=
                          OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                            (Arg.var pst.fst, Arg.imm 0, ()) } fun pz =>
                        Expr.jnz (Arg.var pz.fst) (Expr.ret (Arg.imm (t := i64) 0, ()))
                          (Expr.jump Jw.fst ()))
                      Blocks.nil)
                  fun Jst =>
                    Expr.let_ { sig := [i64, i64], code :=
                      OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                        (Arg.var ldOp, Arg.imm 1, ()) } fun r1 =>
                    Expr.jnz (Arg.var r1.fst)
                      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "lia_farkas_fast"
                        (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, Arg.var accP,
                          ())
                        fun r => Expr.jump Jst.fst (Arg.var r.fst, ()))
                      (Expr.group (sig := [[i64]])
                        (fun _ => Blocks.cons (fun p =>
                          Expr.jump Jst.fst (Arg.var p.fst, ())) Blocks.nil)
                        fun J2 =>
                          Expr.let_ { sig := [i64, i64], code :=
                            OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                              (Arg.var ldOp, Arg.imm 2, ()) } fun r2 =>
                          Expr.jnz (Arg.var r2.fst)
                            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lia_ceildiv_fast"
                              (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP, ())
                              fun r => Expr.jump J2.fst (Arg.var r.fst, ()))
                            (Expr.group (sig := [[i64]])
                              (fun _ => Blocks.cons (fun p =>
                                Expr.jump J2.fst (Arg.var p.fst, ())) Blocks.nil)
                              fun J3 =>
                                Expr.let_ { sig := [i64, i64], code :=
                                  OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                    (Arg.var ldOp, Arg.imm 3, ()) } fun r3 =>
                                Expr.jnz (Arg.var r3.fst)
                                  (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                                    [i64]) "lia_dvdcomb_fast"
                                    (Arg.var cert, Arg.var cwords, Arg.var work, Arg.var factsP,
                                      Arg.var accP, ())
                                    fun r => Expr.jump J3.fst (Arg.var r.fst, ()))
                                  (Expr.group (sig := [[i64]])
                                    (fun _ => Blocks.cons (fun p =>
                                      Expr.jump J3.fst (Arg.var p.fst, ())) Blocks.nil)
                                    fun J4 =>
                                      Expr.let_ { sig := [i64, i64], code :=
                                        OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                          (Arg.var ldOp, Arg.imm 4, ()) } fun r4 =>
                                      Expr.jnz (Arg.var r4.fst)
                                        (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                                          [i64]) "lia_dvdtight_fast"
                                          (Arg.var cert, Arg.var cwords, Arg.var work,
                                            Arg.var factsP, Arg.var accP, ())
                                          fun r => Expr.jump J4.fst (Arg.var r.fst, ()))
                                        (Expr.group (sig := [[i64]])
                                          (fun _ => Blocks.cons (fun p =>
                                            Expr.jump J4.fst (Arg.var p.fst, ())) Blocks.nil)
                                          fun J5 =>
                                            Expr.let_ { sig := [i64, i64], code :=
                                              OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                                (Arg.var ldOp, Arg.imm 5, ()) } fun r5 =>
                                            Expr.jnz (Arg.var r5.fst)
                                              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                                                [i64]) "lia_branch_fast"
                                                (Arg.var cert, Arg.var cwords, Arg.var work,
                                                  Arg.var factsP, Arg.var bstackP, ())
                                                fun r => Expr.jump J5.fst (Arg.var r.fst, ()))
                                              (Expr.let_
                                                { sig := [i64, i64],
                                                  code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                                                  args := (Arg.var ldOp, Arg.imm 6, ()) } fun r6 =>
                                              Expr.jnz (Arg.var r6.fst)
                                                (Expr.call (as := [i64, i64, i64, i64, i64]) (bs :=
                                                  [i64]) "lia_unsat_fast"
                                                  (Arg.var cert, Arg.var cwords, Arg.var work,
                                                    Arg.var factsP, Arg.var bstackP, ())
                                                  fun r =>
                                                    Expr.let_ { sig := [i64, i64], code :=
                                                      OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args :=
                                                        (Arg.var r.fst, Arg.imm 2, ()) } fun r2' =>
                                                    Expr.jnz (Arg.var r2'.fst) (Expr.ret (Arg.imm
                                                      (t := i64) 1, ()))
                                                      (Expr.jump J5.fst (Arg.var r.fst, ())))
                                                (Expr.ret (Arg.imm (t := i64) 0, ())))))))))
                (Expr.ret (Arg.imm (t := i64) 0, ())))
            Blocks.nil)
        fun Jw => Expr.jump Jw.fst ()) m0 := by
  let I_loop : Nat → Mem 64 → Prop :=
    fun offN mW =>
      ∃ (msW fsW bsW asW : List (BitVec 64)),
        msW.length = 8 ∧ fsW.length = fs0.length ∧ bsW.length = bs0.length ∧
        asW.length = as0.length ∧
        (array64 cert cs ⋆ array64 work msW ⋆ array64 factsP fsW ⋆
          array64 bstackP bsW ⋆ array64 accP asW ⋆ R) mW ∧
        msW.getD 0 0#64 = nVarsBv ∧ msW.getD 2 0#64 = maxFactsBv ∧
        msW.getD 4 0#64 = maxDepthBv ∧ msW.getD 5 0#64 = nVarsBv + 3#64 ∧
        (msW.getD 1 0#64).toNat ≤ maxFactsBv.toNat ∧
        (msW.getD 3 0#64).toNat ≤ maxDepthBv.toNat ∧
        (msW.getD 6 0#64).toNat = offN ∧ offN ≤ cs.length ∧
        (∀ j, j < (msW.getD 3 0#64).toNat →
          (bsW.getD (j * (nVarsBv.toNat + 3 + 1)) 0#64).toNat < maxFactsBv.toNat) ∧
        ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx msW fsW bsW
  refine wp_while_record_mem (fun _ => ()) (fun offN => cs.length - offN) I_loop
    (fun Jw hJw => hJw (ms0.getD 6 0#64).toNat m0
      ⟨ms0, fs0, bs0, as0, hml0, rfl, rfl, rfl, hm0,
        hm0_0, hm0_2, hm0_4, hm0_5, hnf0, hsp0, rfl, hoff0, hBs0, hInv0⟩) ?_
  rintro Jw offN mW ⟨msW, fsW, bsW, asW, hmlW, hflW, hblW, halW, hmW,
    hm0W, hm2W, hm4W, hm5W, hnfW, hspW, hoffEq, hoffW, hBsW, hInvW⟩ hWRec
  have hmw6 : msW[48 / 8]'(by omega) = msW.getD 6 0#64 := by
    simp [List.getD_eq_getElem?_getD, hmlW]
  simp only [Blocks.get]
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i m1' mp1' mp1'Eq hmp1' hm1'
        have hoffLt : (msW.getD 6 0#64).toNat < cs.length := by
          have h : (msW[48 / 8]'(by omega)).toNat < cwords.toNat := by assumption
          rw [hmw6, hcw] at h; exact h
        have hoffLt58 : (msW.getD 6 0#64).toNat < 2 ^ 58 := Nat.lt_trans hoffLt hcsLt
        have hmp1Eq : mp1' = msW.set 6 (msW.getD 6 0#64 + 1#64) := by rw [mp1'Eq, hmw6]
        have hmp1Len : mp1'.length = 8 := by rw [hmp1Eq]; simp [hmlW]
        have hmp1_0 : mp1'.getD 0 0#64 = nVarsBv := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW, List.getElem_set_ne]
          simpa [List.getD_eq_getElem?_getD, hmlW] using hm0W
        have hmp1_1 : mp1'.getD 1 0#64 = msW.getD 1 0#64 := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW, List.getElem_set_ne]
        have hmp1_2 : mp1'.getD 2 0#64 = maxFactsBv := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW, List.getElem_set_ne]
          simpa [List.getD_eq_getElem?_getD, hmlW] using hm2W
        have hmp1_3 : mp1'.getD 3 0#64 = msW.getD 3 0#64 := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW, List.getElem_set_ne]
        have hmp1_4 : mp1'.getD 4 0#64 = maxDepthBv := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW, List.getElem_set_ne]
          simpa [List.getD_eq_getElem?_getD, hmlW] using hm4W
        have hmp1_5 : mp1'.getD 5 0#64 = nVarsBv + 3#64 := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW, List.getElem_set_ne]
          simpa [List.getD_eq_getElem?_getD, hmlW] using hm5W
        have hmp1_6 : (mp1'.getD 6 0#64).toNat = offN + 1 := by
          rw [hmp1Eq]; simp [List.getD_eq_getElem?_getD, hmlW]
          have h6 : msW[6]'(by omega) = msW.getD 6 0#64 := hmw6
          rw [h6, hoffEq, Nat.mod_eq_of_lt (by omega)]
        have hmp1Inv : ∀ ctx, (∀ h ∈ hyps, h.holds ctx) → FastSemInv ctx mp1' fsW bsW := by
          intro ctx hh
          have h0 := hInvW ctx hh
          unfold FastSemInv at h0 ⊢; dsimp only at h0 ⊢
          rw [hmp1_0, hmp1_1, hmp1_2, hmp1_3, hmp1_4, hmp1_5, ← hm5W, ← hm0W, ← hm2W, ← hm4W]
          exact h0
        refine wp_join_tup _ _ (FastStepPost cert work factsP bstackP accP cs R
          nVarsBv maxFactsBv maxDepthBv offN hyps) ?_ ?_
        · rintro ⟨st, ⟨⟩⟩ m' ⟨ms', fs', bs', as', hst, hml', hfl', hbl', hal', hm', hok⟩
          sym =>
            fsteps_nogrp
            · tactic => exact hFail ms' fs' bs' as' m' hml' (by omega) (by omega) (by omega) hm'
            · tactic =>
                have hst1 : st = 1#64 := by
                  have hne : st ≠ 0#64 := by assumption
                  rcases hst with rfl | rfl
                  · exact absurd rfl hne
                  · rfl
                have ⟨h0, h2, h4, h5, h1, h3, h6l, h6u, hBs', hInv'⟩ := hok hst1
                refine hWRec (ms'.getD 6 0#64).toNat m' (by omega)
                  ⟨ms', fs', bs', as', hml', by omega, by omega, by omega, hm',
                    h0, h2, h4, h5, h1, h3, rfl, h6u, hBs', hInv'⟩
        · intro Jst hJst
          exact lia_check_fast_dispatch hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
            hcw hcsLt hnvLe hmfLe hmdLe hmfPos hmdPos hmp1Len (by omega) (by omega) (by omega)
            hmp1_0 hmp1_2 hmp1_4 hmp1_5 (by rw [hmp1_1]; exact hnfW) (by rw [hmp1_3]; exact hspW)
            hmp1_6 (by omega) (by rw [hmp1_3]; exact hBsW) hmp1Inv (by framecalc)
            (hFail mp1' fsW bsW asW m1' hmp1Len hflW hblW halW (by framecalc))
            (fun ms' fs' m' hml' hfl' hm' hUns =>
              hWin ms' fs' bsW asW m' hml' (by omega) hblW halW hm' hUns)
            hJst
    · tactic => exact hFail msW fsW bsW asW mW hmlW hflW hblW halW hmW

/-- WP soundness of `lia_check_fast`. -/
public theorem lia_check_fast_wp (Γ : Env)
    (hLoad : Γ.Has "lia_load_prob_fast" liaLoadProbFastSpec)
    (hFarkas : Γ.Has "lia_farkas_fast" liaStepFastAccSpec)
    (hCeil : Γ.Has "lia_ceildiv_fast" liaCeilDivFastSpec)
    (hDvdComb : Γ.Has "lia_dvdcomb_fast" liaStepFastAccSpec)
    (hDvdTight : Γ.Has "lia_dvdtight_fast" liaStepFastAccSpec)
    (hBranch : Γ.Has "lia_branch_fast" liaBranchFastSpec)
    (hUnsat : Γ.Has "lia_unsat_fast" liaUnsatFastSpec) :
    ∀ xs m Q X, liaCheckWordsSpec xs m Q X → Func.wp Γ lia_check_fast_body xs m Q X := by
  rintro ⟨prob, pwords, cert, cwords, work, wwords, ⟨⟩⟩ m Q X
    ⟨ps, cs, ws, R, hpw, hcw, hww, hpsLt, hcsLt, hwsLt, hm, hQ⟩
  have hFailTop : ∀ (ws' : List (BitVec 64)) (m' : Mem 64),
      ws'.length = ws.length →
      (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun ws' m' hwl hm' =>
      hQ 0#64 ws' m' (Or.inl rfl) hwl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_check_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic => exact hFailTop ws m rfl hm
    · tactic =>
        have hps2 : 2 ≤ ps.length := by
          have h : ¬ pwords.toNat < BitVec.toNat (2 : BitVec 64) := by assumption
          have h2 : BitVec.toNat (2 : BitVec 64) = 2 := rfl; omega
        have hcs4 : 4 ≤ cs.length := by
          have h : ¬ cwords.toNat < BitVec.toNat (4 : BitVec 64) := by assumption
          have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl; omega
        let pw0 := ps[0]'(by omega)
        let nVarsBv := pw0 >>> 32#64
        let nHypsBv := ps[1]'(by omega)
        let maxFactsBv := cs[2]'(by omega)
        let maxDepthBv := cs[3]'(by omega)
        have hmagic : pw0.toNat % 2 ^ 32 = LIA_PROB_MAGIC := by
          have h : pw0 &&& (4294967295 : BitVec 64) = (826362188 : BitVec 64) := by assumption
          have h1 := congrArg BitVec.toNat h
          have h2 : (pw0 &&& (4294967295 : BitVec 64)).toNat = pw0.toNat % 2 ^ 32 := by
            rw [BitVec.toNat_and]
            have hm' : (4294967295 : BitVec 64).toNat = 2 ^ 32 - 1 := by decide
            rw [hm', Nat.and_two_pow_sub_one_eq_mod]
          rw [h2] at h1; exact h1
        have hnvDiv : pw0.toNat / 2 ^ 32 = nVarsBv.toNat := by
          dsimp only [nVarsBv]; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hnvLe : nVarsBv.toNat ≤ 65536 := by
          have h : ¬ (65536#64 : BitVec 64).toNat < nVarsBv.toNat := by assumption
          have h6 : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega
        have hnhLe : nHypsBv.toNat ≤ 65536 := by
          have h : ¬ (65536#64 : BitVec 64).toNat < nHypsBv.toNat := by assumption
          have h6 : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega
        have hmfLe : maxFactsBv.toNat ≤ 65536 := by
          have h : ¬ (65536#64 : BitVec 64).toNat < maxFactsBv.toNat := by assumption
          have h6 : (65536#64 : BitVec 64).toNat = 65536 := rfl; omega
        have hmdLe : maxDepthBv.toNat ≤ 4096 := by
          have h : ¬ (4096#64 : BitVec 64).toNat < maxDepthBv.toNat := by assumption
          have h4 : (4096#64 : BitVec 64).toNat = 4096 := rfl; omega
        have hnhMf : nHypsBv.toNat ≤ maxFactsBv.toNat := by
          have h : ¬ maxFactsBv.toNat < nHypsBv.toNat := by assumption
          omega
        have hmfPos : 1 ≤ maxFactsBv.toNat := by
          have h : maxFactsBv ≠ 0#64 := by assumption
          bv_omega
        have hmdPos : 1 ≤ maxDepthBv.toNat := by
          have h : maxDepthBv ≠ 0#64 := by assumption
          bv_omega
        let stride := nVarsBv.toNat + 3
        let fWords := maxFactsBv.toNat * stride
        let bWords := maxDepthBv.toNat * (stride + 1)
        let aWords := 4 * (nVarsBv.toNat + 1) + 4
        have hstrBv : (nVarsBv + 3#64).toNat = stride := by dsimp only [stride]; bv_omega
        have hfwBv : (maxFactsBv * (nVarsBv + 3#64)).toNat = fWords := by
          rw [BitVec.toNat_mul, hstrBv, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show maxFactsBv.toNat ≤ 65536 by omega) (show stride ≤ 65539 by omega))
            (by decide)
        have hbwBv : (maxDepthBv * (nVarsBv + 3#64 + 1#64)).toNat = bWords := by
          have hs1 : (nVarsBv + 3#64 + 1#64).toNat = stride + 1 := by dsimp only [stride]; bv_omega
          rw [BitVec.toNat_mul, hs1, Nat.mod_eq_of_lt]
          exact Nat.lt_of_le_of_lt
            (Nat.mul_le_mul (show maxDepthBv.toNat ≤ 4096 by omega)
              (show stride + 1 ≤ 65540 by omega)) (by decide)
        have htotLt : 8 + fWords + bWords + aWords < 2 ^ 64 := by
          have h1 : fWords ≤ 65536 * 65539 := Nat.mul_le_mul (by omega) (by omega)
          have h2 : bWords ≤ 4096 * 65540 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have htotLe : 8 + fWords + bWords + aWords ≤ ws.length := by
          have h : ¬ wwords.toNat <
              (BitVec.toNat (8 : BitVec 64) +
                maxFactsBv.toNat * ((nVarsBv.toNat + BitVec.toNat (3 : BitVec 64)) % 2 ^ 64) +
                maxDepthBv.toNat * ((nVarsBv.toNat + BitVec.toNat (3 : BitVec 64) +
                  BitVec.toNat (1 : BitVec 64)) % 2 ^ 64) +
                (BitVec.toNat (4 : BitVec 64) *
                  ((nVarsBv.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64) +
                  BitVec.toNat (4 : BitVec 64))) % 2 ^ 64 := by assumption
          have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
          have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
          have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
          have h8 : BitVec.toNat (8 : BitVec 64) = 8 := rfl
          rw [h1, h3, h4, h8] at h
          rw [Nat.mod_eq_of_lt (show nVarsBv.toNat + 3 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show nVarsBv.toNat + 3 + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show nVarsBv.toNat + 1 < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (by dsimp only [fWords, bWords, aWords, stride] at htotLt; omega)] at h
          dsimp only [fWords, bWords, aWords, stride]; omega
        let factsP := work + BitVec.ofNat 64 (8 * 8)
        let bstackP := work + BitVec.ofNat 64 (8 * (8 + fWords))
        let accP := work + BitVec.ofNat 64 (8 * (8 + fWords + bWords))
        let tailP := work + BitVec.ofNat 64 (8 * (8 + fWords + bWords + aWords))
        let tailL := ws.drop (8 + fWords + bWords + aWords)
        have hRejoin : ∀ (ms' fs' bs' as' : List (BitVec 64)) (m' : Mem 64),
            ms'.length = 8 → fs'.length = fWords → bs'.length = bWords → as'.length = aWords →
            (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
              array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tailP tailL ⋆ R) m' →
            ∃ ws' : List (BitVec 64), ws'.length = ws.length ∧
              (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ws' ⋆ R) m' := by
          intro ms' fs' bs' as' m' hml hfl hbl hal hm'
          refine ⟨ms' ++ fs' ++ bs' ++ as' ++ tailL, by simp [tailL, hml, hfl, hbl, hal]; omega, ?_⟩
          have h1 : ((array64 work ms' ⋆ array64 factsP fs' ⋆ array64 bstackP bs' ⋆
              array64 accP as' ⋆ array64 tailP tailL) ⋆
              (array64 prob ps ⋆ array64 cert cs ⋆ R)) m' := by framecalc
          rw [array64_join5 work ms' fs' bs' as' tailL hml hfl hbl hal] at h1
          clear hm'; framecalc
        have hFail5 : ∀ (ms' fs' bs' as' : List (BitVec 64)) (m' : Mem 64),
            ms'.length = 8 → fs'.length = fWords → bs'.length = bWords → as'.length = aWords →
            (array64 prob ps ⋆ array64 cert cs ⋆ array64 work ms' ⋆ array64 factsP fs' ⋆
              array64 bstackP bs' ⋆ array64 accP as' ⋆ array64 tailP tailL ⋆ R) m' →
            Q (0#64, ()) m' := by
          intro ms' fs' bs' as' m' hml hfl hbl hal hm'
          have ⟨ws', hwl, hmw'⟩ := hRejoin ms' fs' bs' as' m' hml hfl hbl hal hm'
          exact hFailTop ws' m' hwl hmw'
        have hm5 : (array64 prob ps ⋆ array64 cert cs ⋆
            array64 work (ws.take 8) ⋆ array64 factsP ((ws.drop 8).take fWords) ⋆
            array64 bstackP ((ws.drop (8 + fWords)).take bWords) ⋆
            array64 accP ((ws.drop (8 + fWords + bWords)).take aWords) ⋆
            array64 tailP tailL ⋆ R) m := by
          have h1 : (array64 work ws ⋆ (array64 prob ps ⋆ array64 cert cs ⋆ R)) m := by framecalc
          rw [array64_split5 work ws 8 fWords bWords aWords htotLe] at h1
          clear hm; framecalc
        have hm0Len : (ws.take 8).length = 8 := List.length_take_of_le (by omega)
        have hf0Len : ((ws.drop 8).take fWords).length = fWords := by simp; omega
        have hb0Len : ((ws.drop (8 + fWords)).take bWords).length = bWords := by simp; omega
        have ha0Len : ((ws.drop (8 + fWords + bWords)).take aWords).length = aWords := by
          simp; omega
        have hfpEq : work + (8 : BitVec 64) * (8 : BitVec 64) = factsP := rfl
        have hbpEq : factsP +
            cs[16 / 8]'(by omega) * (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) +
              (3 : BitVec 64)) * (8 : BitVec 64) = bstackP := by
          dsimp only [factsP, bstackP]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 : cs[16 / 8]'(by omega) = maxFactsBv := rfl
          have h2 : ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) = nVarsBv := rfl
          rw [h1, h2]; bv_omega
        have hapEq : bstackP +
            cs[24 / 8]'(by omega) * (ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) +
              (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64) = accP := by
          dsimp only [bstackP, accP]; rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have h1 : cs[24 / 8]'(by omega) = maxDepthBv := rfl
          have h2 : ps[0 / 8]'(by omega) >>> (OfNat.ofNat 32 : Nat) = nVarsBv := rfl
          rw [h1, h2]; bv_omega
        clear hm
        sym =>
          fsteps
          · tactic =>
              rename_i m1 mp1 mp1Eq hmp1 hm1 m2 mp2 mp2Eq hmp2 hm2 m3 mp3 mp3Eq hmp3 hm3
                m4 mp4 mp4Eq hmp4 hm4 m5 mp5 mp5Eq hmp5 hm5_ m6 mp6 mp6Eq hmp6 hm6
                m7 mp7 mp7Eq hmp7 hm7 m8 mp8 mp8Eq hmp8 hm8
              have hmp8Eq : mp8 = [nVarsBv, nHypsBv, maxFactsBv, 0#64, maxDepthBv,
                  nVarsBv + 3#64, 4#64, 0#64] := by
                rw [mp8Eq, mp7Eq, mp6Eq, mp5Eq, mp4Eq, mp3Eq, mp2Eq, mp1Eq]
                apply List.ext_getElem
                · simp; omega
                · intro k hk1 hk2
                  have hk8 : k < 8 := by simpa using hk2
                  match k with
                  | 0 => simp [List.getElem_set_ne, List.getElem_set_self, nVarsBv, pw0]
                  | 1 => simp [List.getElem_set_ne, List.getElem_set_self, nHypsBv]
                  | 2 => simp [List.getElem_set_ne, List.getElem_set_self, maxFactsBv]
                  | 3 => simp [List.getElem_set_ne, List.getElem_set_self]
                  | 4 => simp [List.getElem_set_ne, List.getElem_set_self, maxDepthBv]
                  | 5 => simp [List.getElem_set_ne, List.getElem_set_self, nVarsBv, pw0]
                  | 6 => simp [List.getElem_set_ne, List.getElem_set_self]
                  | 7 => simp [List.getElem_set_self]
              apply wp_call_of_spec; apply hLoad
              dsimp only [liaLoadProbFastSpec, vals, Tup.map, Arg.val]
              refine ⟨ps, mp8, (ws.drop 8).take fWords,
                array64 cert cs ⋆ array64 bstackP ((ws.drop (8 + fWords)).take bWords) ⋆
                  array64 accP ((ws.drop (8 + fWords + bWords)).take aWords) ⋆
                  array64 tailP tailL ⋆ R,
                hpw, hps2, hpsLt, ?_, ?_, ?_, by rw [hmp8Eq]; rfl, ?_, ?_, ?_, ?_, ?_,
                by simpa only [← hfpEq] using (by framecalc :
                  (array64 prob ps ⋆ array64 work mp8 ⋆
                    array64 factsP ((ws.drop 8).take fWords) ⋆
                    (array64 cert cs ⋆ array64 bstackP ((ws.drop (8 + fWords)).take bWords) ⋆
                      array64 accP ((ws.drop (8 + fWords + bWords)).take aWords) ⋆
                      array64 tailP tailL ⋆ R)) m8), ?_⟩
              · simp [List.getD_eq_getElem?_getD, show 0 < ps.length by omega, pw0, hmagic]
              · simp [hmp8Eq, List.getD_eq_getElem?_getD, show 0 < ps.length by omega, pw0, hnvDiv]
              · simp [hmp8Eq, List.getD_eq_getElem?_getD, show 1 < ps.length by omega, nHypsBv]
              · simp [hmp8Eq, hnvLe]
              · simp [hmp8Eq, hnhMf]
              · simp [hmp8Eq, hmfLe]
              · simp [hmp8Eq, hstrBv, stride]
              · simp [hmp8Eq, hf0Len, fWords, hstrBv, stride]
              intro okLoad fsL mL hokLoad hfsLLen hmL hLoaded
              have hmL' : (array64 prob ps ⋆ array64 cert cs ⋆ array64 work mp8 ⋆
                  array64 factsP fsL ⋆ array64 bstackP ((ws.drop (8 + fWords)).take bWords) ⋆
                  array64 accP ((ws.drop (8 + fWords + bWords)).take aWords) ⋆
                  array64 tailP tailL ⋆ R) mL := by
                rw [hfpEq] at hmL; framecalc
              clear hmL
              sym =>
                fsteps_nogrp
                · tactic =>
                    exact hFail5 mp8 fsL _ _ mL (by rw [hmp8Eq]; rfl)
                      (by rw [hfsLLen, hf0Len]) hb0Len ha0Len hmL'
                · tactic =>
                    have hokL1 : okLoad = 1#64 := by
                      have hne : okLoad ≠ 0#64 := by assumption
                      rcases hokLoad with rfl | rfl
                      · exact absurd rfl hne
                      · rfl
                    have ⟨hyps, hParse, hHypsLen, hInitHolds⟩ := hLoaded hokL1
                    have hParse' : parseProbW ps = some (nVarsBv.toNat, hyps) := by
                      simpa [hmp8Eq] using hParse
                    let R_loop := array64 prob ps ⋆ array64 tailP tailL ⋆ R
                    simp only [hfpEq]
                    refine lia_check_fast_loop hFarkas hCeil hDvdComb hDvdTight hBranch hUnsat
                      (ms0 := mp8) (fs0 := fsL)
                      (bs0 := (ws.drop (8 + fWords)).take bWords)
                      (as0 := (ws.drop (8 + fWords + bWords)).take aWords)
                      (R := R_loop) hcw hcsLt hnvLe hmfLe hmdLe hmfPos hmdPos
                      (by rw [hmp8Eq]; rfl) (by rw [hfsLLen, hf0Len]) hb0Len ha0Len
                      (by simp [hmp8Eq]) (by simp [hmp8Eq]) (by simp [hmp8Eq]) (by simp [hmp8Eq])
                      (by simp [hmp8Eq, hnhMf]) (by simp [hmp8Eq]) (by simp [hmp8Eq, hcs4])
                      (fun _ hj => by simp [hmp8Eq] at hj)
                      (fun ctx hHyps => by
                        unfold FastSemInv; dsimp only
                        simp only [hmp8Eq, List.getD_eq_getElem?_getD,
                          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                        refine ⟨⟨by rw [decodeFastBStack_length]; exact Nat.zero_le _,
                          fun _ hj => by simp at hj, fun _ _ _ hj => by simp at hj⟩, Or.inl ?_⟩
                        intro i hi
                        rw [decodeFastFacts_getD _ _ _ _ i (by omega)]
                        have h1 := hInitHolds ctx hHyps i (by simpa [hmp8Eq] using hi)
                        simpa [hmp8Eq] using h1)
                      ?_ ?_ ?_
                    · dsimp only [R_loop]; rw [hbpEq, hapEq]; framecalc
                    · intro ms' fs' bs' as' m' hml' hfl' hbl' hal' hm'
                      exact hFail5 ms' fs' bs' as' m' hml' (by omega) (by omega) (by omega)
                        (by dsimp only [R_loop] at hm'; rw [hbpEq, hapEq] at hm'; framecalc)
                    · intro ms' fs' bs' as' m' hml' hfl' hbl' hal' hm' hUns
                      have ⟨ws', hwl', hmw'⟩ := hRejoin ms' fs' bs' as' m' hml'
                        (by omega) (by omega) (by omega)
                        (by dsimp only [R_loop] at hm'; rw [hbpEq, hapEq] at hm'; framecalc)
                      exact hQ 1#64 ws' m' (Or.inr rfl) hwl' hmw'
                        (fun _ => ⟨nVarsBv.toNat, hyps, hParse', hUns⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
