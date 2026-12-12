/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_compute_failing_cid
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2FailCid
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Analyze
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Inner Reason-Clause Loop Helpers for `kitten_compute_failing_cid` (`Proofs.Kitten.K2FailCidJ`)

Splits the primitive step lemmas (`kcf_j_step_add_lit`, `kcf_push_ant_wp`) and the inner
reason-clause traversal loop (`KcfJInv`, `kcf_j_step_lvl_wp`, `kcf_j_step_push`, `kcf_j_loop_wp`)
from `kitten_compute_failing_cid.lean` to keep both files well under the P0-5 file-size limit.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Src.Kitten

/-! ## 1. Array-Swap Helpers & Primitive Step Lemmas (`add_lit`, `push_ant`) -/

public theorem kcf_swap_arena
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 AR REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ (AR ⋆ REST)))))))))))) =
    (AR ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (A9 ⋆ (A10 ⋆ REST)))))))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

public theorem kcf_swap_cloff_clsz
    (A0 A1 A2 A3 A4 A5 A6 A7 A8 CO CS REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ (CO ⋆ (CS ⋆ REST))))))))))) =
    (CO ⋆ (CS ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ (A8 ⋆ REST))))))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

public theorem kcf_swap_flags_ana
    (A0 A1 A2 A3 FL AN REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (FL ⋆ (AN ⋆ REST)))))) =
    (FL ⋆ (AN ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ REST)))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem kcf_swap_lvl_rsn
    (A0 LV RS REST : Mem 64 → Prop) :
    (A0 ⋆ (LV ⋆ (RS ⋆ REST))) =
    (LV ⋆ (RS ⋆ (A0 ⋆ REST))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

private theorem kcf_two_mul_or_one (n : Nat) : (2 * n) ||| 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_or]
    simp only [Nat.testBit_succ]
    have hdiv0 : (2 * n) / 2 = n := by omega
    have hdiv1 : (2 * n + 1) / 2 = n := by omega
    rw [hdiv0, hdiv1]
    simp

private theorem kcf_kl_set_step {kl : List (BitVec 32)} {nkl v_lit lit_bv : BitVec 32}
    {effV nv : Nat} (hnkl_kl : nkl.toNat < kl.length) (hkl_len : kl.length = effV)
    (hnkl_pos : 1 ≤ nkl.toNat) (hlit_lt : lit_bv.toNat < 2 * nv)
    (hdiv : lit_bv.toNat / 2 = v_lit.toNat) :
    let kl' := kl.set nkl.toNat lit_bv
    kl'.length = effV ∧ kl'[0]? = kl[0]? ∧ (∀ i < nkl.toNat, kl'[i]? = kl[i]?) ∧
    (kl'[nkl.toNat]?.getD 0#32).toNat < 2 * nv ∧
    (kl'[nkl.toNat]?.getD 0#32).toNat / 2 = v_lit.toNat ∧
    kl'[nkl.toNat]? = some lit_bv := by
  intro kl'
  refine ⟨by simp [kl', hkl_len], by simp [kl', List.getElem?_set_ne (by omega : nkl.toNat ≠ 0)],
    fun i hi => by simp [kl', List.getElem?_set_ne (by omega : nkl.toNat ≠ i)], ?_, ?_, ?_⟩
  · simp only [kl', List.getElem?_set_self hnkl_kl, Option.getD_some]; exact hlit_lt
  · simp only [kl', List.getElem?_set_self hnkl_kl, Option.getD_some]; exact hdiv
  · exact List.getElem?_set_self hnkl_kl

@[reducible, expose] public noncomputable def kcfAddLitExpr (E : KittenSub) (kPtr : BitVec 64)
    (v_lit nkl : BitVec 32) (Js : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
      args := (Arg.var nkl, Arg.var E.mv32, ()) } fun p_300 =>
  Expr.jnz (Arg.var p_300.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var nkl, ()) } fun p_301 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_301.fst, Arg.imm 4, ()) }
      fun p_302 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oKl)), Arg.var p_302.fst, ()) }
      fun p_303 =>
    Expr.group (sig := [[i32]])
      (fun _Js_304 =>
        Blocks.cons
          (fun p_305 =>
            Expr.store (Arg.var (t := i32) p_305.fst) (Arg.var p_303.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var nkl, Arg.imm 1, ()) } fun p_n =>
              Expr.jump Js (Arg.var p_n.fst, ())))
          Blocks.nil)
      fun Js_304 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var v_lit, Arg.imm 1, ()) }
          fun p_306 =>
        Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_306.fst, ()) }
          fun p_307 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)), Arg.var p_307.fst, ()) }
          fun p_308 =>
        Expr.load i8 (Arg.var p_308.fst) fun ld_309 =>
        Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) } fun p_310 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_309, ()) }
          fun p_311 =>
        Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_310.fst, ()) }
          fun p_312 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
            args := (Arg.var p_311.fst, Arg.var p_312.fst, ()) } fun p_313 =>
        Expr.jnz (Arg.var p_313.fst)
          (Expr.let_
            { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var v_lit, Arg.imm 1, ()) }
            fun p_314 =>
          Expr.jump Js_304.fst (Arg.var p_314.fst, ()))
          (Expr.let_
            { sig := [i32, i32], code := OpCode.shl i32, args := (Arg.var v_lit, Arg.imm 1, ()) }
            fun p_314 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.or i32,
              args := (Arg.var p_314.fst, Arg.imm 1, ()) } fun p_315 =>
          Expr.jump Js_304.fst (Arg.var p_315.fst, ())))
    (Expr.jump Js (Arg.var nkl, ()))

public theorem kcf_j_step_add_lit {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fls ana kl ar : List (BitVec 32)} {v_lit nkl : BitVec 32}
    {Js : Cont [i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hv_lt : v_lit.toNat < ks.nv.toNat) (hnkl_lt : nkl.toNat < E.effV)
    (hnkl_pos : 1 ≤ nkl.toNat) (hkl_len : kl.length = E.effV)
    (hm0 : K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m0)
    (hJs : ∀ nkl' kl' m',
      nkl'.toNat = nkl.toNat + 1 → nkl'.toNat ≤ E.effV → 1 ≤ nkl'.toNat →
      kl'.length = E.effV → kl'[0]? = kl[0]? →
      (∀ i < nkl.toNat, kl'[i]? = kl[i]?) →
      (kl'[nkl.toNat]?.getD 0#32).toNat < 2 * ks.nv.toNat →
      (kl'[nkl.toNat]?.getD 0#32).toNat / 2 = v_lit.toNat →
      (ks.vals[2 * v_lit.toNat]? ≠ some 0#8 →
        ks.vals[(kl'[nkl.toNat]?.getD 0#32).toNat]? = some 2#8) →
      K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl', arena := ar } R m' →
      Js (nkl', ()) m') :
    wp Γ Q X (kcfAddLitExpr E kPtr v_lit nkl Js) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hk2v : (v_lit <<< 1#32).toNat = 2 * v_lit.toNat := by
    have : v_lit.toNat < 8192 := by omega
    show (v_lit <<< (1 : Nat)).toNat = 2 * v_lit.toNat
    bv_omega
  have hk2v1 : ((v_lit <<< 1#32) ||| 1#32).toNat = 2 * v_lit.toNat + 1 := by
    rw [BitVec.toNat_or, hk2v, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact kcf_two_mul_or_one v_lit.toNat
  have h2v_lt : (v_lit <<< 1#32).toNat < ks.vals.length := by
    rw [hsh.vals_len, hk2v]; omega
  have h2v1_lt : ((v_lit <<< 1#32) ||| 1#32).toNat < ks.vals.length := by
    rw [hsh.vals_len, hk2v1]; omega
  have hnkl_kl : nkl.toNat < kl.length := by rw [hkl_len]; exact hnkl_lt
  have hnkl1 : (nkl + 1#32).toNat = nkl.toNat + 1 := by
    have : nkl.toNat < 8192 := by omega
    bv_omega
  dsimp only [kcfAddLitExpr, K2CfMem] at hm0 ⊢
  sym =>
    fstep
    ftactic =>
      refine ⟨fun _ => ?_, fun hn_f => ?_⟩
      · sym =>
          fstep; fstep; fstep
          ftactic =>
            refine wp_unroll_group fun Js4 hJs4 => ?_
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
              ftactic =>
                refine ⟨fun hv2_t => ?_, fun hv2_f => ?_⟩
                · have hv2_eq : ks.vals[(v_lit <<< 1#32).toNat]'h2v_lt = 2#8 := by
                    have h1 : BitVec.setWidth 32 (ks.vals[(v_lit <<< 1#32).toNat]'h2v_lt) =
                        BitVec.setWidth 32 (2#8) := by
                      simpa [Arg.val, liftCmp, CmpOp.evalBits] using hv2_t
                    bv_omega
                  sym =>
                    fstep; fstep
                    ftactic =>
                      refine hJs4 (v_lit <<< 1#32, ()) m0 ?_
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fstep; fstep; fstep
                        ftactic =>
                          rename_i _ pKl pKl_h _ hm_kl
                          have hst := kcf_kl_set_step (v_lit := v_lit) (nv := ks.nv.toNat)
                            (lit_bv := v_lit <<< 1#32)
                            hnkl_kl hkl_len hnkl_pos (by rw [hk2v]; omega) (by rw [hk2v]; omega)
                          rw [pKl_h] at hm_kl
                          refine hJs (nkl + 1#32) _ _ hnkl1 (by rw [hnkl1]; omega)
                            (by rw [hnkl1]; omega)
                            hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 ?_ hm_kl
                          intro _
                          rw [hst.2.2.2.2.2, Option.getD_some,
                            List.getElem?_eq_getElem h2v_lt, hv2_eq]
                · have hv2_ne : ks.vals[(v_lit <<< 1#32).toNat]'h2v_lt ≠ 2#8 := by
                    have h1 : BitVec.setWidth 32 (ks.vals[(v_lit <<< 1#32).toNat]'h2v_lt) ≠
                        BitVec.setWidth 32 (2#8) := by
                      simpa [Arg.val, liftCmp, CmpOp.evalBits] using hv2_f
                    intro heq; apply h1; rw [heq]
                  sym =>
                    fstep; fstep; fstep
                    ftactic =>
                      refine hJs4 ((v_lit <<< 1#32) ||| 1#32, ()) m0 ?_
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fstep; fstep; fstep
                        ftactic =>
                          rename_i _ pKl pKl_h _ hm_kl
                          have hst := kcf_kl_set_step (v_lit := v_lit) (nv := ks.nv.toNat)
                            (lit_bv := (v_lit <<< 1#32) ||| 1#32)
                            hnkl_kl hkl_len hnkl_pos (by rw [hk2v1]; omega) (by rw [hk2v1]; omega)
                          rw [pKl_h] at hm_kl
                          refine hJs (nkl + 1#32) _ _ hnkl1 (by rw [hnkl1]; omega)
                            (by rw [hnkl1]; omega)
                            hst.1 hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2.1 ?_ hm_kl
                          intro hnz
                          have hdom := hinv.assign.vals_dom (2 * v_lit.toNat) (by omega)
                          have h2v_lt' : 2 * v_lit.toNat < ks.vals.length := by
                            rw [← hk2v]; exact h2v_lt
                          have hv1 : ks.vals[2 * v_lit.toNat]?.getD 0#8 = 1#8 := by
                            dsimp only at hdom
                            rcases hdom with h0 | h1 | h2
                            · exfalso; apply hnz
                              rw [List.getElem?_eq_getElem h2v_lt', Option.getD_some] at h0
                              rw [List.getElem?_eq_getElem h2v_lt', h0]
                            · exact h1
                            · exfalso; apply hv2_ne
                              rw [List.getElem?_eq_getElem h2v_lt', Option.getD_some] at h2
                              simpa only [hk2v] using h2
                          have hv2_neg := (hinv.assign.vals_neg_iff (2 * v_lit.toNat)
                            (by omega)).mp hv1
                          have hxor : (2 * v_lit.toNat) ^^^ 1 = 2 * v_lit.toNat + 1 := by
                            rcases k1_nat_xor1_cases (2 * v_lit.toNat) with ⟨_, _⟩ | ⟨_, _⟩ <;>
                              omega
                          rw [hxor] at hv2_neg
                          rw [hst.2.2.2.2.2, Option.getD_some, hk2v1]
                          have h2v1_lt' : 2 * v_lit.toNat + 1 < ks.vals.length := by
                            rw [← hk2v1]; exact h2v1_lt
                          rw [List.getElem?_eq_getElem h2v1_lt', Option.getD_some] at hv2_neg
                          rw [List.getElem?_eq_getElem h2v1_lt', hv2_neg]
      · exfalso
        have hc : ¬ nkl.toNat < E.effV := by
          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult, hmv_nat] using hn_f
        exact hc hnkl_lt

@[reducible, expose] public noncomputable def kcfPushAntExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen acap cid nant : BitVec 32) (Js : Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_
    { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var alen, Arg.var nant, ()) }
    fun p_1 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
      args := (Arg.var p_1.fst, Arg.var acap, ()) } fun p_2 =>
  Expr.jnz (Arg.var p_2.fst)
    (Expr.let_
      { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var alen, Arg.var nant, ()) }
      fun p_3 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_3.fst, ()) } fun p_4 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_4.fst, Arg.imm 4, ()) }
      fun p_5 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_5.fst, ()) } fun p_6 =>
    Expr.store (Arg.var (t := i32) cid) (Arg.var p_6.fst)
      (Expr.let_
        { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var nant, Arg.imm 1, ()) }
        fun p_7 =>
      Expr.jump Js (Arg.var p_7.fst, ())))
    (Expr.jump Js (Arg.var nant, ()))

public theorem kcf_push_ant_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {kPtr : BitVec 64} {ar0 ar : List (BitVec 32)}
    {alen acap nc cid nant : BitVec 32} {Js : Cont [i32]} {Rest : Mem 64 → Prop} {m0 : Mem 64}
    (hac : E.acap < dimacsBound) (hca_eq : acap.toNat = E.acap)
    (har_len : ar.length = E.acap) (har_old : ∀ i < alen.toNat, ar[i]? = ar0[i]?)
    (hnant_le : alen.toNat + nant.toNat ≤ E.acap)
    (hant_ok : ∀ j < nant.toNat, (ar[alen.toNat + j]?.getD 0#32).toNat < nc.toNat)
    (hcid_lt : cid.toNat < nc.toNat)
    (hm0 : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆ Rest) m0)
    (hJs : ∀ nant' ar' m',
      ar'.length = E.acap → (∀ i < alen.toNat, ar'[i]? = ar0[i]?) →
      alen.toNat + nant'.toNat ≤ E.acap → nant.toNat ≤ nant'.toNat →
      (alen.toNat + nant.toNat < E.acap → nant'.toNat = nant.toNat + 1) →
      (∀ j < nant'.toNat, (ar'[alen.toNat + j]?.getD 0#32).toNat < nc.toNat) →
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar' ⋆ Rest) m' →
      Js (nant', ()) m') :
    wp Γ Q X (kcfPushAntExpr E kPtr alen acap cid nant Js) m0 := by
  have hadd : (alen + nant).toNat = alen.toNat + nant.toNat := by
    unfold dimacsBound at hac
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  dsimp only [kcfPushAntExpr]
  sym =>
    fstep; fstep
    ftactic =>
      refine ⟨fun hlt_t => ?_, fun hlt_f => ?_⟩
      · have hlt : alen.toNat + nant.toNat < E.acap := by
          have hc : (alen + nant).toNat < acap.toNat := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hlt_t
          omega
        have hpos_ar : (alen + nant).toNat < ar.length := by rw [hadd, har_len]; exact hlt
        have hnant1 : (nant + 1#32).toNat = nant.toNat + 1 := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i _ pAr pAr_h _ hm'
            let ar' := ar.set (alen.toNat + nant.toNat) cid
            have hpAr : pAr = ar' := by rw [pAr_h, hadd]
            rw [hpAr] at hm'
            refine hJs (nant + 1#32) ar' _ (by simp [ar', har_len])
              (fun i hi => by
                dsimp only [ar']; rw [List.getElem?_set_ne (by omega)]; exact har_old i hi)
              (by rw [hnant1]; omega) (by rw [hnant1]; omega) (fun _ => hnant1) ?_ hm'
            intro j hj
            rw [hnant1] at hj
            by_cases hjn : j = nant.toNat
            · subst hjn
              dsimp only [ar']
              rw [List.getElem?_set_self (by rw [har_len]; exact hlt), Option.getD_some]
              exact hcid_lt
            · dsimp only [ar']
              rw [List.getElem?_set_ne (by omega : alen.toNat + nant.toNat ≠ alen.toNat + j)]
              exact hant_ok j (by omega)
      · have hge : ¬ alen.toNat + nant.toNat < E.acap := by
          have hc : ¬ (alen + nant).toNat < acap.toNat := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hlt_f
          omega
        sym =>
          fstep
          ftactic =>
            exact hJs nant ar m0 har_len har_old hnant_le (Nat.le_refl _)
              (fun hlt => absurd hlt hge) hant_ok hm0

/-! ## 2. Inner Reason-Clause Loop (`kcf_j_step_lvl_wp`, `kcf_j_step_push`, `kcf_j_loop_wp`) -/

private theorem kcf_ana_nodup_lt {E : KittenSub} {ks : KittenState}
    {fls ana : List (BitVec 32)} {na : BitVec 32} {v : Nat}
    (hna_le : na.toNat ≤ E.effV) (hana_len : ana.length = E.effV)
    (hv_lt : v < ks.nv.toNat) (hfl0 : (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hana_lt : ∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hana_mk : ∀ i < na.toNat, (fls[(ana[i]?.getD 0#32).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hana_nd : ((ana.take na.toNat).map BitVec.toNat).Nodup) :
    na.toNat < ks.nv.toNat ∧ v ∉ (ana.take na.toNat).map BitVec.toNat := by
  have hnot : v ∉ (ana.take na.toNat).map BitVec.toNat := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    rw [List.mem_take_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi_len : i < ana.length := by rw [hana_len]; omega
    have hmk := hana_mk i (by omega)
    rw [List.getElem?_eq_getElem hi_len, Option.getD_some] at hmk
    exact hmk hfl0
  have hnd' : (v :: (ana.take na.toNat).map BitVec.toNat).Nodup :=
    List.nodup_cons.mpr ⟨hnot, hana_nd⟩
  have hsub : ∀ w ∈ v :: (ana.take na.toNat).map BitVec.toNat, w < ks.nv.toNat := by
    intro w hw
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hv_lt
    · rw [List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      rw [List.mem_take_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi_len : i < ana.length := by rw [hana_len]; omega
      have hlt := hana_lt i (by omega)
      rwa [List.getElem?_eq_getElem hi_len, Option.getD_some] at hlt
  have hlen := kcf_nodup_subset_length hnd' hsub
  simp only [List.length_cons, List.length_map, List.length_take, hana_len] at hlen
  exact ⟨by omega, hnot⟩

private theorem kcf_kl_nodup_lt {E : KittenSub} {ks : KittenState}
    {fls kl : List (BitVec 32)} {nkl : BitVec 32} {v : Nat}
    (hnk_le : nkl.toNat ≤ E.effV) (hkl_len : kl.length = E.effV)
    (hv_lt : v < ks.nv.toNat) (hfl0 : (fls[v]?.getD 0#32 &&& 2#32) = 0#32)
    (hkl_lt : ∀ i < nkl.toNat, (kl[i]?.getD 0#32).toNat < 2 * ks.nv.toNat)
    (hkl_mk : ∀ i < nkl.toNat, (fls[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hkl_nd : ((kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup) :
    nkl.toNat < ks.nv.toNat ∧ v ∉ (kl.take nkl.toNat).map (fun x => x.toNat / 2) := by
  have hnot : v ∉ (kl.take nkl.toNat).map (fun x => x.toNat / 2) := by
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨x, hx, hxv⟩ := hmem
    rw [List.mem_take_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi_len : i < kl.length := by rw [hkl_len]; omega
    have hmk := hkl_mk i (by omega)
    rw [List.getElem?_eq_getElem hi_len, Option.getD_some, hxv] at hmk
    exact hmk hfl0
  have hnd' : (v :: (kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup :=
    List.nodup_cons.mpr ⟨hnot, hkl_nd⟩
  have hsub : ∀ w ∈ v :: (kl.take nkl.toNat).map (fun x => x.toNat / 2), w < ks.nv.toNat := by
    intro w hw
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hv_lt
    · rw [List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      rw [List.mem_take_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hi_len : i < kl.length := by rw [hkl_len]; omega
      have hlt := hkl_lt i (by omega)
      rw [List.getElem?_eq_getElem hi_len, Option.getD_some] at hlt
      omega
  have hlen := kcf_nodup_subset_length hnd' hsub
  simp only [List.length_cons, List.length_map, List.length_take, hkl_len] at hlen
  exact ⟨by omega, hnot⟩

private theorem kcf_take_set_append {α : Type} {xs : List α} {n : Nat} {v : α}
    (hn : n < xs.length) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : n + 1 ≤ xs.length),
      Nat.min_eq_left (by omega : n ≤ xs.length)]
  · intro i hi1 hi2
    simp only [List.length_take, List.length_set] at hi1
    by_cases hin : i = n
    · subst hin
      simp [List.getElem_append_right, List.length_take, Nat.min_eq_left (by omega : i ≤ xs.length)]
    · have hi_lt : i < n := by omega
      rw [List.getElem_take, List.getElem_set_ne (by omega : n ≠ i),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]

public structure KcfJInv (E : KittenSub) (ks : KittenState) (failed tidx' : BitVec 32)
    (fls0 kl0 : List (BitVec 32)) (nkl0 : BitVec 32)
    (na opn nkl nant : BitVec 32) (fls ana kl ar : List (BitVec 32)) : Prop where
  hna_le : na.toNat ≤ E.effV
  hnk_le : nkl.toNat ≤ E.effV
  hnk_pos : 1 ≤ nkl.toNat
  hfl_len : fls.length = E.effV
  hana_len : ana.length = E.effV
  hkl_len : kl.length = E.effV
  har_len : ar.length = E.acap
  har_old : ∀ i < ks.alen.toNat, ar[i]? = ks.arena[i]?
  hnant_le : ks.alen.toNat + nant.toNat ≤ E.acap
  hant_ok : ∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat
  hfl_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls[w]? = ks.flags[w]?
  hfl_mono : ∀ w < ks.nv.toNat, (fls0[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32
  hana_lt : ∀ i < na.toNat, (ana[i]?.getD 0#32).toNat < ks.nv.toNat
  hana_mk : ∀ i < na.toNat, (fls[(ana[i]?.getD 0#32).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32
  hana_nd : ((ana.take na.toNat).map BitVec.toNat).Nodup
  hseen : ∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
    ∃ i < na.toNat, (ana[i]?.getD 0#32).toNat = w
  hkl0 : kl[0]? = some (failed ^^^ 1#32)
  hkl_lt : ∀ k < nkl.toNat, (kl[k]?.getD 0#32).toNat < 2 * ks.nv.toNat
  hkl_mono_n : nkl0.toNat ≤ nkl.toNat
  hkl_mono : ∀ i < nkl0.toNat, kl[i]? = kl0[i]?
  hkl_nd : ((kl.take nkl.toNat).map (fun x => x.toNat / 2)).Nodup
  hkl_mk : ∀ i < nkl.toNat, (fls[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32
  hkl_src : ∀ i < nkl.toNat, (kl[i]?.getD 0#32).toNat / 2 = failed.toNat / 2 ∨
    ks.lvlArr[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 ∨
    ∃ p, tidx'.toNat ≤ p ∧ p < ks.trl_end.toNat ∧
      (ks.trl[p]?.getD 0#32).toNat / 2 = (kl[i]?.getD 0#32).toNat / 2
  hopn_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat →
    opn.toNat = (List.range tidx'.toNat).countP (KcfPos ks fls)
  hopn_zero : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 → opn = 0#32

@[reducible, expose] public noncomputable def kcfJStepLvlExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen acap v_lit opn nkl nant : BitVec 32)
    (Js_282 : Cont [i32, i32, i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_283 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_283.fst, Arg.imm 4, ()) }
    fun p_284 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)), Arg.var p_284.fst, ()) } fun p_285 =>
  Expr.load i32 (Arg.var p_285.fst) fun ld_286 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
      args := (Arg.var ld_286, Arg.imm 0, ()) } fun p_287 =>
  Expr.jnz (Arg.var p_287.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var opn, Arg.imm 1, ()) }
      fun p_288 =>
    Expr.jump Js_282 (Arg.var p_288.fst, Arg.var nkl, Arg.var nant, ()))
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_289 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_289.fst, Arg.imm 4, ()) }
      fun p_290 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)), Arg.var p_290.fst, ()) }
      fun p_291 =>
    Expr.load i32 (Arg.var p_291.fst) fun ld_292 =>
    Expr.group (sig := [[i32, i32]])
      (fun _Js_293 =>
        Blocks.cons
          (fun p_294 =>
            Expr.jump Js_282 (Arg.var opn, Arg.var p_294.fst, Arg.var p_294.snd.fst, ()))
          Blocks.nil)
      fun Js_295 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
            args := (Arg.var ld_292, Arg.imm 4294967295, ()) } fun p_296 =>
        Expr.jnz (Arg.var p_296.fst)
          (Expr.group (sig := [[i32]])
            (fun _Js_297 =>
              Blocks.cons
                (fun p_298 => Expr.jump Js_295.fst (Arg.var p_298.fst, Arg.var nant, ()))
                Blocks.nil)
            fun Js_299 => kcfAddLitExpr E kPtr v_lit nkl Js_299.fst)
          (Expr.group (sig := [[i32]])
            (fun _Js_319 =>
              Blocks.cons
                (fun p_320 => Expr.jump Js_295.fst (Arg.var nkl, Arg.var p_320.fst, ()))
                Blocks.nil)
            fun Js_321 => kcfPushAntExpr E kPtr alen acap ld_292 nant Js_321.fst))

private theorem kcf_j_step_lvl_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed tidx' v_lit na na' opn nkl nant : BitVec 32}
    {fls0 kl0 fls fls' ana ana' kl ar : List (BitVec 32)} {nkl0 : BitVec 32}
    {Js_282 : Cont [i32, i32, i32]} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htidx' : tidx'.toNat ≤ ks.trl_end.toNat)
    (hv_lt : v_lit.toNat < ks.nv.toNat)
    (hfl0 : (fls[v_lit.toNat]?.getD 0#32 &&& 2#32) = 0#32)
    (hv_lvl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
      ks.lvlArr[v_lit.toNat]?.getD 0#32 = 0#32)
    (hji : KcfJInv E ks failed tidx' fls0 kl0 nkl0 na opn nkl nant fls ana kl ar)
    (hna'_le : na'.toNat ≤ E.effV) (hfl'_len : fls'.length = E.effV)
    (hana'_len : ana'.length = E.effV)
    (hfl'_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]?)
    (hfl'_v : (fls'[v_lit.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hfl'_step : ∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hana'_lt : ∀ i < na'.toNat, (ana'[i]?.getD 0#32).toNat < ks.nv.toNat)
    (hana'_mk : ∀ i < na'.toNat,
      (fls'[(ana'[i]?.getD 0#32).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hana'_nd : ((ana'.take na'.toNat).map BitVec.toNat).Nodup)
    (hseen' : ∀ w < ks.nv.toNat, (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      ∃ i < na'.toNat, (ana'[i]?.getD 0#32).toNat = w)
    (hcp : (List.range tidx'.toNat).countP (KcfPos ks fls') =
      (List.range tidx'.toNat).countP (KcfPos ks fls) +
        if 0 < (ks.lvlArr[v_lit.toNat]?.getD 0#32).toNat then 1 else 0)
    (hm2 : K2CfMem E kPtr { ks with flags := fls', ana := ana', kl := kl, arena := ar } R m2)
    (hJs : ∀ opn' nkl' nant' kl' ar' m',
      KcfJInv E ks failed tidx' fls0 kl0 nkl0 na' opn' nkl' nant' fls' ana' kl' ar' →
      K2CfMem E kPtr { ks with flags := fls', ana := ana', kl := kl', arena := ar' } R m' →
      Js_282 (opn', nkl', nant', ()) m') :
    wp Γ Q X (kcfJStepLvlExpr E kPtr ks.alen ks.acap v_lit opn nkl nant Js_282) m2 := by
  have hev := kittenSub_effV_bounds hE
  have hac := kittenSub_acap_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  have hca_eq : ks.acap.toNat = E.acap := by
    rw [hcl.acap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold dimacsBound at hac; omega)]
  have hv_lvl : v_lit.toNat < ks.lvlArr.length := by rw [hsh.lvlArr_len]; omega
  have hv_rsn : v_lit.toNat < ks.rsn.length := by rw [hsh.rsn_len]; omega
  obtain ⟨hnk_lt_nv, hv_not_kl⟩ := kcf_kl_nodup_lt hji.hnk_le hji.hkl_len hv_lt hfl0
    hji.hkl_lt hji.hkl_mk hji.hkl_nd
  have hfl'_mono : ∀ w < ks.nv.toNat, (fls0[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32 := fun w hw h0 => hfl'_step w hw (hji.hfl_mono w hw h0)
  have hkl_mk' : ∀ i < nkl.toNat,
      (fls'[(kl[i]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 :=
    fun i hi => hfl'_step _ (by have := hji.hkl_lt i hi; omega) (hji.hkl_mk i hi)
  dsimp only [kcfJStepLvlExpr, K2CfMem] at hm2 ⊢
  rw [kcf_swap_lvl_rsn] at hm2
  sym =>
    fstep; fstep; fstep; fstep; fstep
    ftactic =>
      refine ⟨fun hl_t => ?_, fun hl_f => ?_⟩
      · rw [← kcf_swap_lvl_rsn] at hm2
        have hl_pos : 0 < (ks.lvlArr[v_lit.toNat]?.getD 0#32).toNat := by
          have hc : (0#32 : BitVec 32).toNat < (ks.lvlArr[v_lit.toNat]'hv_lvl).toNat := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hl_t
          rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]
          simp only [BitVec.toNat_zero] at hc; exact hc
        have hfv_pos : 0 < (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat := by
          by_cases hf0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32
          · exfalso; have hv0 := hv_lvl0 hf0
            rw [hv0, BitVec.toNat_zero] at hl_pos; omega
          · have : (ks.lvlArr[failed.toNat / 2]?.getD 0#32).toNat ≠ 0 :=
              fun hz => hf0 (BitVec.eq_of_toNat_eq hz)
            omega
        have hopn_le : opn.toNat ≤ E.effV := by
          rw [hji.hopn_pos hfv_pos]
          have h1 := List.countP_le_length (l := List.range tidx'.toNat) (p := KcfPos ks fls)
          rw [List.length_range] at h1
          have := hinv.assign.trl_end_le; omega
        have hopn1 : (opn + 1#32).toNat = opn.toNat + 1 := by
          have : opn.toNat ≤ 8192 := by omega
          bv_omega
        sym =>
          fstep; fstep
          ftactic =>
            exact hJs (opn + 1#32) nkl nant kl ar m2
              ⟨hna'_le, hji.hnk_le, hji.hnk_pos, hfl'_len, hana'_len, hji.hkl_len, hji.har_len,
               hji.har_old, hji.hnant_le, hji.hant_ok, hfl'_tail, hfl'_mono, hana'_lt, hana'_mk,
               hana'_nd, hseen', hji.hkl0, hji.hkl_lt, hji.hkl_mono_n, hji.hkl_mono, hji.hkl_nd,
               hkl_mk', hji.hkl_src,
               fun hpos => by
                 rw [hopn1, hji.hopn_pos hpos, hcp]; simp only [hl_pos, ↓reduceIte],
               fun hf0 => absurd (hv_lvl0 hf0) (by
                 intro h0; rw [h0, BitVec.toNat_zero] at hl_pos; omega)⟩ hm2
      · have hl_zero : ks.lvlArr[v_lit.toNat]?.getD 0#32 = 0#32 := by
          have hc : ¬ (0#32 : BitVec 32).toNat < (ks.lvlArr[v_lit.toNat]'hv_lvl).toNat := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hl_f
          rw [List.getElem?_eq_getElem hv_lvl, Option.getD_some]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_zero] at hc ⊢; omega
        sym =>
          fstep; fstep; fstep; fstep
          ftactic =>
            rw [← kcf_swap_lvl_rsn] at hm2
            refine wp_unroll_group fun JsC hJsC => ?_
            sym =>
              fstep
              ftactic =>
                refine ⟨fun _ => ?_, fun hr_f => ?_⟩
                · refine wp_unroll_group fun JsD hJsD => ?_
                  refine kcf_j_step_add_lit hE hinv hmv hv_lt (by omega)
                    hji.hnk_pos hji.hkl_len hm2
                    fun nkl' kl' m3 hnkl1' hnk_le' hnk_pos' hkl'_len hkl'_0
                      hkl'_old hkl'_self hkl'_div _ hm3 => ?_
                  refine hJsD (nkl', ()) m3 ?_
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fstep
                    ftactic =>
                      refine hJsC (nkl', nant, ()) m3 ?_
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fstep
                        ftactic =>
                          have hkl'_nd :
                              ((kl'.take nkl'.toNat).map (fun x => x.toNat / 2)).Nodup := by
                            have hkl'_tk : kl'.take nkl'.toNat =
                                kl.take nkl.toNat ++ [kl'[nkl.toNat]?.getD 0#32] := by
                              apply List.ext_getElem
                              · simp only [List.length_take, List.length_append,
                                  List.length_singleton, hkl'_len, hji.hkl_len, hnkl1']
                                omega
                              · intro i hi1 _
                                simp only [List.length_take, hkl'_len, hnkl1'] at hi1
                                by_cases hin : i = nkl.toNat
                                · subst hin
                                  rw [List.getElem_take, List.getElem_append_right
                                      (by simp [List.length_take, hji.hkl_len]; omega)]
                                  have hlen_tk : (kl.take nkl.toNat).length = nkl.toNat := by
                                    simp [List.length_take, hji.hkl_len, Nat.min_eq_left hji.hnk_le]
                                  simp [hlen_tk, List.getElem?_eq_getElem
                                      (by rw [hkl'_len]; omega : nkl.toNat < kl'.length)]
                                · have hilt : i < nkl.toNat := by omega
                                  have heq := hkl'_old i hilt
                                  rw [List.getElem?_eq_getElem (by rw [hkl'_len]; omega),
                                    List.getElem?_eq_getElem (by rw [hji.hkl_len]; omega),
                                    Option.some.injEq] at heq
                                  rw [List.getElem_take, heq,
                                    List.getElem_append_left
                                      (by simp [List.length_take, hji.hkl_len]; omega),
                                    List.getElem_take]
                            rw [hkl'_tk, List.map_append, List.map_singleton, hkl'_div,
                              List.nodup_append]
                            refine ⟨hji.hkl_nd, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
                            rw [List.mem_singleton] at hy; subst hy
                            intro hxy; subst hxy; exact hv_not_kl hx
                          exact hJs opn nkl' nant kl' ar m3
                            ⟨hna'_le, hnk_le', hnk_pos', hfl'_len, hana'_len, hkl'_len, hji.har_len,
                             hji.har_old, hji.hnant_le, hji.hant_ok, hfl'_tail, hfl'_mono, hana'_lt,
                             hana'_mk, hana'_nd, hseen', by rw [hkl'_0, hji.hkl0],
                             fun k hk => by
                               rw [hnkl1'] at hk
                               by_cases hkn : k = nkl.toNat
                               · subst hkn; exact hkl'_self
                               · rw [hkl'_old k (by omega)]; exact hji.hkl_lt k (by omega),
                             by have := hji.hkl_mono_n; omega,
                             fun i hi => by
                               have := hji.hkl_mono_n
                               rw [hkl'_old i (by omega)]; exact hji.hkl_mono i hi,
                             hkl'_nd,
                             fun i hi => by
                               rw [hnkl1'] at hi
                               by_cases hin : i = nkl.toNat
                               · subst hin; rw [hkl'_div]; exact hfl'_v
                               · rw [hkl'_old i (by omega)]; exact hkl_mk' i (by omega),
                             fun i hi => by
                               rw [hnkl1'] at hi
                               by_cases hin : i = nkl.toNat
                               · subst hin; right; left; rw [hkl'_div]; exact hl_zero
                               · rw [hkl'_old i (by omega)]; exact hji.hkl_src i (by omega),
                             fun hpos => by
                               rw [hji.hopn_pos hpos, hcp, hl_zero, BitVec.toNat_zero]
                               simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero],
                             hji.hopn_zero⟩ hm3
                · have hr_lt : (ks.rsn[v_lit.toNat]'hv_rsn).toNat < ks.nc.toNat := by
                    have hne : ks.rsn[v_lit.toNat]'hv_rsn ≠ 0xFFFFFFFF#32 := by
                      simpa [Arg.val, liftCmp, CmpOp.evalBits] using hr_f
                    have hrb := kcf_rsn_bound hE hinv hmv hv_lt
                    rw [List.getElem?_eq_getElem hv_rsn, Option.getD_some] at hrb
                    rcases hrb with h1 | h2
                    · exact absurd h1 hne
                    · exact h2
                  refine wp_unroll_group fun JsD hJsD => ?_
                  rw [kcf_swap_arena] at hm2
                  refine kcf_push_ant_wp hac.2 hca_eq hji.har_len hji.har_old
                    hji.hnant_le hji.hant_ok hr_lt hm2
                    fun nant' ar' m3 har'_len har'_old hnant'_le _ _ hant'_ok hm3 => ?_
                  rw [← kcf_swap_arena] at hm3
                  refine hJsD (nant', ()) m3 ?_
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fstep
                    ftactic =>
                      refine hJsC (nkl, nant', ()) m3 ?_
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fstep
                        ftactic =>
                          exact hJs opn nkl nant' kl ar' m3
                            ⟨hna'_le, hji.hnk_le, hji.hnk_pos, hfl'_len, hana'_len, hji.hkl_len,
                             har'_len, har'_old, hnant'_le, hant'_ok, hfl'_tail, hfl'_mono,
                             hana'_lt, hana'_mk, hana'_nd, hseen', hji.hkl0, hji.hkl_lt,
                             hji.hkl_mono_n, hji.hkl_mono, hji.hkl_nd, hkl_mk', hji.hkl_src,
                             fun hpos => by
                               rw [hji.hopn_pos hpos, hcp, hl_zero, BitVec.toNat_zero]
                               simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero],
                             hji.hopn_zero⟩ hm3

@[reducible, expose] public noncomputable def kcfJStepPushExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen acap v_lit na opn nkl nant : BitVec 32)
    (Js : Cont [i32, i32, i32, i32]) : Expr Val Cont [i32] :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_264 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_264.fst, Arg.imm 4, ()) }
    fun p_265 =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_265.fst, ()) }
    fun p_266 =>
  Expr.load i32 (Arg.var p_266.fst) fun ld_267 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.and i32, args := (Arg.var ld_267, Arg.imm 2, ()) }
    fun p_268 =>
  Expr.let_
    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
      args := (Arg.var p_268.fst, Arg.imm 0, ()) } fun p_269 =>
  Expr.jnz (Arg.var p_269.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_270 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_270.fst, Arg.imm 4, ()) }
      fun p_271 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_271.fst, ()) }
      fun p_272 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var v_lit, ()) } fun p_273 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_273.fst, Arg.imm 4, ()) }
      fun p_274 =>
    Expr.let_
      { sig := [i64, i64], code := OpCode.add i64,
        args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)), Arg.var p_274.fst, ()) }
      fun p_275 =>
    Expr.load i32 (Arg.var p_275.fst) fun ld_276 =>
    Expr.let_
      { sig := [i32, i32], code := OpCode.or i32, args := (Arg.var ld_276, Arg.imm 2, ()) }
      fun p_277 =>
    Expr.store (Arg.var (t := i32) p_277.fst) (Arg.var p_272.fst)
      (Expr.group (sig := [[i32]])
        (fun _Js_278 =>
          Blocks.cons
            (fun p_279 =>
              Expr.group (sig := [[i32, i32, i32]])
                (fun _Js_280 =>
                  Blocks.cons
                    (fun p_281 =>
                      Expr.jump Js
                        (Arg.var p_279.fst, Arg.var p_281.fst, Arg.var p_281.snd.fst,
                          Arg.var p_281.snd.snd.fst, ()))
                    Blocks.nil)
                fun Js_282 => kcfJStepLvlExpr E kPtr alen acap v_lit opn nkl nant Js_282.fst)
            Blocks.nil)
        fun Js_329 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var na, Arg.var E.mv32, ()) } fun p_330 =>
          Expr.jnz (Arg.var p_330.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var na, ()) }
              fun p_331 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_331.fst, Arg.imm 4, ()) } fun p_332 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAna)), Arg.var p_332.fst, ()) }
              fun p_333 =>
            Expr.store (Arg.var (t := i32) v_lit) (Arg.var p_333.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var na, Arg.imm 1, ()) } fun p_334 =>
              Expr.jump Js_329.fst (Arg.var p_334.fst, ())))
            (Expr.jump Js_329.fst (Arg.var na, ()))))
    (Expr.jump Js (Arg.var na, Arg.var opn, Arg.var nkl, Arg.var nant, ()))

public theorem kcf_j_step_push {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed tidx' v_lit na opn nkl nant : BitVec 32}
    {fls0 kl0 fls ana kl ar : List (BitVec 32)} {nkl0 : BitVec 32}
    {Js : Cont [i32, i32, i32, i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htidx' : tidx'.toNat ≤ ks.trl_end.toNat)
    (hv_lt : v_lit.toNat < ks.nv.toNat)
    (hv_trl : (fls[v_lit.toNat]?.getD 0#32 &&& 2#32) = 0#32 →
      ∃ k < tidx'.toNat, (ks.trl[k]?.getD 0#32).toNat / 2 = v_lit.toNat)
    (hv_lvl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
      (fls[v_lit.toNat]?.getD 0#32 &&& 2#32) = 0#32 →
      ks.lvlArr[v_lit.toNat]?.getD 0#32 = 0#32)
    (hji : KcfJInv E ks failed tidx' fls0 kl0 nkl0 na opn nkl nant fls ana kl ar)
    (hm0 : K2CfMem E kPtr { ks with flags := fls, ana := ana, kl := kl, arena := ar } R m0)
    (hJs : ∀ na' opn' nkl' nant' fls' ana' kl' ar' m',
      KcfJInv E ks failed tidx' fls0 kl0 nkl0 na' opn' nkl' nant' fls' ana' kl' ar' →
      (∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
        (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (fls'[v_lit.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      K2CfMem E kPtr { ks with flags := fls', ana := ana', kl := kl', arena := ar' } R m' →
      Js (na', opn', nkl', nant', ()) m') :
    wp Γ Q X (kcfJStepPushExpr E kPtr ks.alen ks.acap v_lit na opn nkl nant Js) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hnv := hcl.nv_le
  have hmv_nat : E.mv32.toNat = E.effV := kittenSub_mv32_toNat hE
  have hv_fl : v_lit.toNat < fls.length := by rw [hji.hfl_len]; omega
  dsimp only [kcfJStepPushExpr, K2CfMem] at hm0 ⊢
  rw [kcf_swap_flags_ana] at hm0
  sym =>
    fstep; fstep; fstep; fstep; fstep; fstep
    ftactic =>
      refine ⟨fun hfl_t => ?_, fun hfl_f => ?_⟩
      · have hfl0 : (fls[v_lit.toNat]?.getD 0#32 &&& 2#32) = 0#32 := by
          have hc : (fls[v_lit.toNat]'hv_fl &&& 2#32) = 0#32 := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits] using hfl_t
          rw [List.getElem?_eq_getElem hv_fl, Option.getD_some]; exact hc
        obtain ⟨hna_lt_nv, hv_not_ana⟩ := kcf_ana_nodup_lt hji.hna_le hji.hana_len hv_lt hfl0
          hji.hana_lt hji.hana_mk hji.hana_nd
        have hna_ana : na.toNat < ana.length := by rw [hji.hana_len]; omega
        have hna1 : (na + 1#32).toNat = na.toNat + 1 := by
          have : na.toNat < 8192 := by omega
          bv_omega
        sym =>
          fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
          ftactic =>
            rename_i _ pFl pFl_h _ hm1
            clear hm0
            let fls' := fls.set v_lit.toNat (fls[v_lit.toNat]?.getD 0#32 ||| 2#32)
            have hpFl : pFl = fls' := by
              dsimp only [fls']; rw [pFl_h, List.getElem?_eq_getElem hv_fl, Option.getD_some]
            rw [hpFl] at hm1
            have hfl'_len : fls'.length = E.effV := by simp [fls', hji.hfl_len]
            have hfl'_v : (fls'[v_lit.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
              simp only [fls', List.getElem?_set_self hv_fl, Option.getD_some]
              exact k1a_fl_or2_and2_nz _
            have hfl'_step : ∀ w < ks.nv.toNat, (fls[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
                (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32 := fun w _ hnz => by
              by_cases hwv : w = v_lit.toNat
              · subst hwv; exact hfl'_v
              · dsimp only [fls']; rw [List.getElem?_set_ne (Ne.symm hwv)]; exact hnz
            have hfl'_tail : ∀ w, ks.nv.toNat ≤ w → w < E.effV → fls'[w]? = ks.flags[w]? :=
              fun w hw1 hw2 => by
                dsimp only [fls']; rw [List.getElem?_set_ne (by omega : v_lit.toNat ≠ w)]
                exact hji.hfl_tail w hw1 hw2
            refine wp_unroll_group fun JsA hJsA => ?_
            sym =>
              fstep
              ftactic =>
                refine ⟨fun _ => ?_, fun hna_f => ?_⟩
                · sym =>
                    fstep; fstep; fstep; fstep; fstep; fstep
                    ftactic =>
                      rename_i _ pAn pAn_h _ hm2
                      clear hm1
                      let ana' := ana.set na.toNat v_lit
                      have hpAn : pAn = ana' := by rw [pAn_h]
                      rw [hpAn] at hm2
                      rw [← kcf_swap_flags_ana] at hm2
                      have hana'_len : ana'.length = E.effV := by simp [ana', hji.hana_len]
                      have hana'_lt : ∀ i < (na + 1#32).toNat,
                          (ana'[i]?.getD 0#32).toNat < ks.nv.toNat := fun i hi => by
                        rw [hna1] at hi
                        by_cases hin : i = na.toNat
                        · subst hin
                          simp only [ana', List.getElem?_set_self hna_ana, Option.getD_some]
                          exact hv_lt
                        · dsimp only [ana']
                          rw [List.getElem?_set_ne (by omega : na.toNat ≠ i)]
                          exact hji.hana_lt i (by omega)
                      have hana'_mk : ∀ i < (na + 1#32).toNat,
                          (fls'[(ana'[i]?.getD 0#32).toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 :=
                        fun i hi => by
                          rw [hna1] at hi
                          by_cases hin : i = na.toNat
                          · subst hin
                            simp only [ana', List.getElem?_set_self hna_ana, Option.getD_some]
                            exact hfl'_v
                          · dsimp only [ana']
                            rw [List.getElem?_set_ne (by omega : na.toNat ≠ i)]
                            exact hfl'_step _ (hji.hana_lt i (by omega)) (hji.hana_mk i (by omega))
                      have hana'_nd : ((ana'.take (na + 1#32).toNat).map BitVec.toNat).Nodup := by
                        rw [hna1]; dsimp only [ana']
                        rw [kcf_take_set_append hna_ana, List.map_append, List.map_singleton,
                          List.nodup_append]
                        refine ⟨hji.hana_nd, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
                        rw [List.mem_singleton] at hy; subst hy
                        intro hxy; subst hxy; exact hv_not_ana hx
                      have hseen' : ∀ w < ks.nv.toNat, (fls'[w]?.getD 0#32 &&& 2#32) ≠ 0#32 →
                          ∃ i < (na + 1#32).toNat, (ana'[i]?.getD 0#32).toNat = w := by
                        intro w hw hnz
                        by_cases hwv : w = v_lit.toNat
                        · subst hwv
                          refine ⟨na.toNat, by rw [hna1]; omega, ?_⟩
                          simp only [ana', List.getElem?_set_self hna_ana, Option.getD_some]
                        · dsimp only [fls'] at hnz
                          rw [List.getElem?_set_ne (Ne.symm hwv)] at hnz
                          obtain ⟨i, hi, hiv⟩ := hji.hseen w hw hnz
                          refine ⟨i, by rw [hna1]; omega, ?_⟩
                          dsimp only [ana']
                          rw [List.getElem?_set_ne (by omega : na.toNat ≠ i)]
                          exact hiv
                      have hcp := kcf_countP_pos_mark hE hinv hmv hji.hfl_len hv_lt htidx' hfl0
                        (hv_trl hfl0)
                      refine hJsA (na + 1#32, ()) _ ?_
                      rw [Blocks.get_here]; dsimp only
                      refine wp_unroll_group fun JsB hJsB => ?_
                      refine kcf_j_step_lvl_wp hE hinv hmv htidx' hv_lt hfl0
                        (fun hf0 => hv_lvl0 hf0 hfl0) hji (by rw [hna1]; omega) hfl'_len hana'_len
                        hfl'_tail hfl'_v hfl'_step hana'_lt hana'_mk hana'_nd hseen' hcp hm2
                        fun opn' nkl' nant' kl' ar' m3 hji' hm3 => ?_
                      refine hJsB (opn', nkl', nant', ()) m3 ?_
                      rw [Blocks.get_here]; dsimp only
                      sym =>
                        fstep
                        ftactic =>
                          exact hJs (na + 1#32) opn' nkl' nant' fls' ana' kl' ar' m3
                            hji' hfl'_step hfl'_v hm3
                · exfalso
                  have hc : ¬ na.toNat < E.effV := by
                    simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult, hmv_nat] using hna_f
                  omega
      · rw [← kcf_swap_flags_ana] at hm0
        have hfl_nz : (fls[v_lit.toNat]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
          have hc : (fls[v_lit.toNat]'hv_fl &&& 2#32) ≠ 0#32 := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits] using hfl_f
          rw [List.getElem?_eq_getElem hv_fl, Option.getD_some]; exact hc
        sym =>
          fstep
          ftactic =>
            exact hJs na opn nkl nant fls ana kl ar m0 hji (fun _ _ h => h) hfl_nz hm0

@[reducible, expose] public noncomputable def kcfJLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (alen acap c_off c_sz : BitVec 32)
    (na0 opn0 nkl0 nant0 : BitVec 32) (Js_exit : Cont [i32, i32, i32, i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32, i32, i32]])
    (fun Js_251 =>
      Blocks.cons
        (fun p_252 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_252.snd.snd.snd.snd.fst, Arg.var c_sz, ()) } fun p_253 =>
          Expr.jnz (Arg.var p_253.fst)
            (Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var c_off, Arg.var p_252.snd.snd.snd.snd.fst, ()) } fun p_254 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_254.fst, ()) }
              fun p_255 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_255.fst, Arg.imm 4, ()) } fun p_256 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oArena)), Arg.var p_256.fst, ()) }
              fun p_257 =>
            Expr.load i32 (Arg.var p_257.fst) fun ld_258 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.lshr i32,
                args := (Arg.var ld_258, Arg.imm 1, ()) } fun p_259 =>
            Expr.group (sig := [[i32, i32, i32, i32]])
              (fun _Js_260 =>
                Blocks.cons
                  (fun p_261 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_252.snd.snd.snd.snd.fst, Arg.imm 1, ()) } fun p_262 =>
                    Expr.jump Js_251.fst
                      (Arg.var p_261.fst, Arg.var p_261.snd.fst, Arg.var p_261.snd.snd.fst,
                        Arg.var p_261.snd.snd.snd.fst, Arg.var p_262.fst, ()))
                  Blocks.nil)
              fun Js_263 =>
                kcfJStepPushExpr E kPtr alen acap p_259.fst p_252.fst p_252.snd.fst
                  p_252.snd.snd.fst p_252.snd.snd.snd.fst Js_263.fst)
            (Expr.jump Js_exit
              (Arg.var p_252.fst, Arg.var p_252.snd.fst, Arg.var p_252.snd.snd.fst,
                Arg.var p_252.snd.snd.snd.fst, ())))
        Blocks.nil)
    fun Js_335 =>
      Expr.jump Js_335.fst
        (Arg.var na0, Arg.var opn0, Arg.var nkl0, Arg.var nant0, Arg.imm 0, ())

private structure KcfJState where
  na : BitVec 32
  opn : BitVec 32
  nkl : BitVec 32
  nant : BitVec 32
  j : BitVec 32
  fls : List (BitVec 32)
  ana : List (BitVec 32)
  kl : List (BitVec 32)
  ar : List (BitVec 32)

public theorem kcf_j_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {failed tidx' r c_off c_sz na0 opn0 nkl0 nant0 : BitVec 32}
    {fls0 ana0 kl0 ar0 : List (BitVec 32)}
    {Js_exit : Cont [i32, i32, i32, i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (htidx'_lt : tidx'.toNat < ks.trl_end.toNat)
    (hr_eq : ks.rsn[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r)
    (hr_lt : r.toNat < ks.nc.toNat)
    (hcoff : c_off.toNat = kittenClauseOff ks r.toNat)
    (hcsz : c_sz.toNat = kittenClauseSize ks r.toNat)
    (hfl_cur : (fls0[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (htidx_lvl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
      ks.lvlArr[(ks.trl[tidx'.toNat]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32)
    (hji0 : KcfJInv E ks failed tidx' fls0 kl0 nkl0 na0 opn0 nkl0 nant0 fls0 ana0 kl0 ar0)
    (hm0 : K2CfMem E kPtr { ks with flags := fls0, ana := ana0, kl := kl0, arena := ar0 } R m0)
    (hExit : ∀ na' opn' nkl' nant' fls' ana' kl' ar' m',
      KcfJInv E ks failed tidx' fls0 kl0 nkl0 na' opn' nkl' nant' fls' ana' kl' ar' →
      (∀ k < kittenClauseSize ks r.toNat,
        (fls'[(ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32 &&&
          2#32) ≠ 0#32) →
      K2CfMem E kPtr { ks with flags := fls', ana := ana', kl := kl', arena := ar' } R m' →
      Js_exit (na', opn', nkl', nant', ()) m') :
    wp Γ Q X (kcfJLoopExpr E kPtr ks.alen ks.acap c_off c_sz na0 opn0 nkl0 nant0 Js_exit) m0 := by
  have hac := kittenSub_acap_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hcwf := hcl.cl_wf r.toNat hr_lt
  have hcsz_le : c_sz.toNat + c_off.toNat ≤ ks.alen.toNat := by rw [hcoff, hcsz]; omega
  have hal_le := hcl.alen_le
  have hhr_tidx := hinv.reasons tidx'.toNat htidx'_lt
  dsimp only at hhr_tidx
  rw [hr_eq] at hhr_tidx
  have hcl_rsn : (ks.trl[tidx'.toNat]?.getD 0#32).toNat ∈ kittenClauseLits ks r.toNat ∧
      ∀ x ∈ kittenClauseLits ks r.toNat, x ≠ (ks.trl[tidx'.toNat]?.getD 0#32).toNat →
        ∃ k < tidx'.toNat, (ks.trl[k]?.getD 0#32).toNat = x ^^^ 1 := by
    rcases hhr_tidx with hff | ⟨_, h1, h2⟩
    · exfalso; rw [hff] at hr_lt
      have hmc := kittenSub_maxCl_bounds hE
      have := hcl.nc_le
      have : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
      omega
    · exact ⟨h1, h2⟩
  dsimp only [kcfJLoopExpr]
  refine wp_while_state (ts := [i32, i32, i32, i32, i32]) (α := KcfJState)
    (fun s => (s.na, s.opn, s.nkl, s.nant, s.j, ()))
    (fun s => c_sz.toNat - s.j.toNat)
    (fun s m => s.j.toNat ≤ c_sz.toNat ∧
      KcfJInv E ks failed tidx' fls0 kl0 nkl0 s.na s.opn s.nkl s.nant s.fls s.ana s.kl s.ar ∧
      (∀ k < s.j.toNat,
        (s.fls[(ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32).toNat / 2]?.getD
          0#32 &&& 2#32) ≠ 0#32) ∧
      K2CfMem E kPtr { ks with flags := s.fls, ana := s.ana, kl := s.kl, arena := s.ar } R m)
    (fun L hL =>
      wp_jump_state (proj := fun s : KcfJState => (s.na, s.opn, s.nkl, s.nant, s.j, ()))
        ⟨na0, opn0, nkl0, nant0, 0#32, fls0, ana0, kl0, ar0⟩ rfl
        (hL _ m0 ⟨Nat.zero_le _, hji0,
          fun _ hk => by simp only [BitVec.toNat_zero] at hk; omega, hm0⟩)) ?_
  rintro L ⟨na, opn, nkl, nant, j, fls, ana, kl, ar⟩ m_j ⟨hj_le, hji, hj_mk, hm_j⟩ ih
  rw [Blocks.get_here]
  dsimp only at hj_le hji hj_mk hm_j
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hj_t => ?_, fun hj_f => ?_⟩
      · have hj_lt : j.toNat < c_sz.toNat := by
          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hj_t
        have hcj_add : (c_off + j).toNat = kittenClauseOff ks r.toNat + j.toNat := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, hcoff, Nat.mod_eq_of_lt (by omega)]
        have hcj_al : kittenClauseOff ks r.toNat + j.toNat < ks.alen.toNat := by omega
        have hcj_ar : (c_off + j).toNat < ar.length := by rw [hcj_add, hji.har_len]; omega
        have hlit_eq : ar[(c_off + j).toNat]'hcj_ar =
            ks.arena[kittenClauseOff ks r.toNat + j.toNat]?.getD 0#32 := by
          have ho := hji.har_old (kittenClauseOff ks r.toNat + j.toNat) hcj_al
          rw [← hcj_add] at ho
          rw [List.getElem?_eq_getElem hcj_ar] at ho
          rw [← hcj_add, ← ho, Option.getD_some]
        have hlit_mem : (ar[(c_off + j).toNat]'hcj_ar).toNat ∈ kittenClauseLits ks r.toNat := by
          rw [hlit_eq]
          unfold kittenClauseLits
          rw [List.mem_map]
          refine ⟨ks.arena[kittenClauseOff ks r.toNat + j.toNat]?.getD 0#32, ?_, rfl⟩
          rw [List.mem_take_iff_getElem]
          have hsh := kittenInv_shapes_at hE hinv hmv
          have har_ks : kittenClauseOff ks r.toNat + j.toNat < ks.arena.length := by
            rw [hsh.arena_len]; omega
          refine ⟨j.toNat, by rw [List.length_drop, hsh.arena_len]; omega, ?_⟩
          simp [List.getElem_drop, List.getElem?_eq_getElem har_ks]
        have hlit_lt : (ar[(c_off + j).toNat]'hcj_ar).toNat < 2 * ks.nv.toNat :=
          hcwf.2.1 _ hlit_mem
        have hv_div : ((ar[(c_off + j).toNat]'hcj_ar) >>> 1#32).toNat =
            (ar[(c_off + j).toNat]'hcj_ar).toNat / 2 := by
          show ((ar[(c_off + j).toNat]'hcj_ar) >>> (1 : Nat)).toNat = _
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hv_lt : ((ar[(c_off + j).toNat]'hcj_ar) >>> 1#32).toNat < ks.nv.toNat := by
          rw [hv_div]; omega
        have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
          unfold dimacsBound at hac
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        dsimp only [K2CfMem] at hm_j
        rw [kcf_swap_arena] at hm_j
        sym =>
          fstep; fstep; fstep; fstep; fstep; fstep
          ftactic =>
            rw [← kcf_swap_arena] at hm_j
            refine wp_unroll_group fun JsN hJsN => ?_
            have hv_trl : (fls[((ar[(c_off + j).toNat]'hcj_ar) >>> 1#32).toNat]?.getD 0#32 &&&
                2#32) = 0#32 →
                ∃ k < tidx'.toNat,
                  (ks.trl[k]?.getD 0#32).toNat / 2 =
                    ((ar[(c_off + j).toNat]'hcj_ar) >>> 1#32).toNat := by
              intro hfl0
              have hne_cur : (ar[(c_off + j).toNat]'hcj_ar).toNat ≠
                  (ks.trl[tidx'.toNat]?.getD 0#32).toNat := by
                intro heq
                have hmk_cur := hji.hfl_mono _ (by
                  have hsh := kittenInv_shapes_at hE hinv hmv
                  have ht := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt htidx'_lt (by
                    rw [hsh.trl_len]; have := hinv.assign.trl_end_le
                    have := hcl.nv_le; omega))
                  omega) hfl_cur
                rw [hv_div, heq] at hfl0
                exact hmk_cur hfl0
              obtain ⟨k, hk_lt, hk_eq⟩ := hcl_rsn.2 _ hlit_mem hne_cur
              refine ⟨k, hk_lt, ?_⟩
              rw [hk_eq, hv_div]
              rcases k1_nat_xor1_cases (ar[(c_off + j).toNat]'hcj_ar).toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
                omega
            have hv_lvl0 : ks.lvlArr[failed.toNat / 2]?.getD 0#32 = 0#32 →
                (fls[((ar[(c_off + j).toNat]'hcj_ar) >>> 1#32).toNat]?.getD 0#32 &&& 2#32) =
                  0#32 →
                ks.lvlArr[((ar[(c_off + j).toNat]'hcj_ar) >>> 1#32).toNat]?.getD 0#32 = 0#32 := by
              intro hf0 hfl0
              obtain ⟨k, hk_lt, hk_eq⟩ := hv_trl hfl0
              have hm := hinv.assign.trl_lvl_mono k tidx'.toNat (Nat.le_of_lt hk_lt) htidx'_lt
              rw [hk_eq, htidx_lvl0 hf0, BitVec.toNat_zero] at hm
              exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_zero]; omega)
            refine kcf_j_step_push hE hinv hmv (Nat.le_of_lt htidx'_lt) hv_lt hv_trl hv_lvl0
              hji hm_j fun na' opn' nkl' nant' fls' ana' kl' ar' m' hji' hstep hmk_v hm' => ?_
            refine hJsN (na', opn', nkl', nant', ()) m' ?_
            rw [Blocks.get_here]; dsimp only
            sym =>
              fstep; fstep
              ftactic =>
                refine ih ⟨na', opn', nkl', nant', j + 1#32, fls', ana', kl', ar'⟩ m'
                  (by dsimp only; rw [hj1]; omega)
                  ⟨by dsimp only; rw [hj1]; omega, hji', ?_, hm'⟩
                intro k hk
                dsimp only at hk; rw [hj1] at hk
                by_cases hkj : k = j.toNat
                · subst hkj
                  rw [← hlit_eq, ← hv_div]; exact hmk_v
                · have hklit_lt : (ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32).toNat <
                      2 * ks.nv.toNat := by
                    apply hcwf.2.1
                    unfold kittenClauseLits; rw [List.mem_map]
                    refine ⟨ks.arena[kittenClauseOff ks r.toNat + k]?.getD 0#32, ?_, rfl⟩
                    rw [List.mem_take_iff_getElem]
                    have hsh := kittenInv_shapes_at hE hinv hmv
                    have hk_ar : kittenClauseOff ks r.toNat + k < ks.arena.length := by
                      rw [hsh.arena_len]; omega
                    refine ⟨k, by rw [List.length_drop, hsh.arena_len]; omega, ?_⟩
                    simp [List.getElem_drop, List.getElem?_eq_getElem hk_ar]
                  exact hstep _ (by omega) (hj_mk k (by omega))
      · have hj_eq : j.toNat = c_sz.toNat := by
          have hc : ¬ j.toNat < c_sz.toNat := by
            simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hj_f
          omega
        rw [hj_eq, hcsz] at hj_mk
        sym =>
          fstep
          ftactic =>
            exact hExit na opn nkl nant fls ana kl ar m_j hji hj_mk hm_j

/-! ## 3. Assumption Scan Loop (`kcf_assump_loop_wp`) -/

private theorem kcf_swap_assump_vals (A0 A1 A2 A3 A4 A5 A6 AS VL REST : Mem 64 → Prop) :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (AS ⋆ (VL ⋆ REST))))))))) =
    (AS ⋆ (VL ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ REST))))))))) := by
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

@[expose, reducible] public noncomputable def kcfAssumpLoopExpr (E : KittenSub) (kPtr : BitVec 64)
    (nassump fail_lit : BitVec 32) (Js_exit : Cont [i32, i32, i32, i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i32, i32]])
    (fun Js_352 =>
      Blocks.cons
        (fun p_353 =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
              args := (Arg.var p_353.snd.snd.fst, Arg.var nassump, ()) } fun p_354 =>
          Expr.jnz (Arg.var p_354.fst)
            (Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_353.snd.snd.fst, ()) }
              fun p_355 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_355.fst, Arg.imm 4, ()) } fun p_356 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oAssump)),
                  Arg.var p_356.fst, ()) } fun p_357 =>
            Expr.load i32 (Arg.var p_357.fst) fun ld_358 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var p_353.snd.snd.fst, Arg.imm 1, ()) } fun p_359 =>
            Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_358, ()) }
              fun p_360 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oVals)),
                  Arg.var p_360.fst, ()) } fun p_361 =>
            Expr.load i8 (Arg.var p_361.fst) fun ld_362 =>
            Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 2, ()) }
              fun p_363 =>
            Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_362, ()) }
              fun p_364 =>
            Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_363.fst, ()) }
              fun p_365 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                args := (Arg.var p_364.fst, Arg.var p_365.fst, ()) } fun p_366 =>
            Expr.jnz (Arg.var p_366.fst)
              (Expr.jump Js_352.fst
                (Arg.var p_353.fst, Arg.var p_353.snd.fst, Arg.var p_359.fst, ()))
              (Expr.group (sig := [[i32]])
                (fun _Js_367 =>
                  Blocks.cons
                    (fun p_368 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.lshr i32,
                          args := (Arg.var ld_358, Arg.imm 1, ()) } fun p_369 =>
                      Expr.let_
                        { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_369.fst, ()) }
                        fun p_370 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.mul i64,
                          args := (Arg.var p_370.fst, Arg.imm 4, ()) } fun p_371 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oLvl)),
                            Arg.var p_371.fst, ()) } fun p_372 =>
                      Expr.load i32 (Arg.var p_372.fst) fun ld_373 =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                          args := (Arg.var ld_373, Arg.imm 0, ()) } fun p_374 =>
                      Expr.jnz (Arg.var p_374.fst)
                        (Expr.jump Js_exit
                          (Arg.var ld_358, Arg.var p_353.fst, Arg.var p_368.fst,
                            Arg.var p_359.fst, ()))
                        (Expr.group (sig := [[i32]])
                          (fun _Js_375 =>
                            Blocks.cons
                              (fun p_376 =>
                                Expr.jump Js_352.fst
                                  (Arg.var p_376.fst, Arg.var p_368.fst, Arg.var p_359.fst, ()))
                              Blocks.nil)
                          fun Js_377 =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                args := (Arg.var p_353.fst, Arg.imm 4294967295, ()) } fun p_378 =>
                            Expr.jnz (Arg.var p_378.fst)
                              (Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var p_369.fst, ()) } fun p_379 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.mul i64,
                                  args := (Arg.var p_379.fst, Arg.imm 4, ()) } fun p_380 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)),
                                    Arg.var p_380.fst, ()) } fun p_381 =>
                              Expr.load i32 (Arg.var p_381.fst) fun ld_382 =>
                              Expr.let_
                                { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                                  args := (Arg.var ld_382, Arg.imm 4294967295, ()) } fun p_383 =>
                              Expr.jnz (Arg.var p_383.fst)
                                (Expr.jump Js_377.fst (Arg.var ld_358, ()))
                                (Expr.jump Js_377.fst (Arg.var p_353.fst, ())))
                              (Expr.jump Js_377.fst (Arg.var p_353.fst, ()))))
                    Blocks.nil)
                fun Js_384 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool rfl,
                      args := (Arg.var p_353.snd.fst, Arg.imm 4294967295, ()) } fun p_385 =>
                  Expr.jnz (Arg.var p_385.fst)
                    (Expr.jump Js_384.fst (Arg.var ld_358, ()))
                    (Expr.jump Js_384.fst (Arg.var p_353.snd.fst, ()))))
            (Expr.jump Js_exit
              (Arg.imm 4294967295, Arg.var p_353.fst, Arg.var p_353.snd.fst,
                Arg.var p_353.snd.snd.fst, ())))
        Blocks.nil)
    fun Js_386 =>
      Expr.jump Js_386.fst (Arg.imm 4294967295, Arg.var fail_lit, Arg.imm 0, ())

@[expose] public def KcfLitOk (ks : KittenState) (lit : BitVec 32) : Prop :=
  lit = 0xFFFFFFFF#32 ∨ (lit.toNat < 2 * ks.nv.toNat ∧ ks.vals[lit.toNat]? = some 2#8)

public theorem kcf_assump_loop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {fail_lit : BitVec 32}
    {Js_exit : Cont [i32, i32, i32, i32]} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hfl_ok : KcfLitOk ks fail_lit) (hm0 : K2CfMem E kPtr ks R m0)
    (hExit : ∀ z0 dec_f any_f i_out,
      KcfLitOk ks z0 → KcfLitOk ks dec_f → KcfLitOk ks any_f →
      Js_exit (z0, dec_f, any_f, i_out, ()) m0) :
    wp Γ Q X (kcfAssumpLoopExpr E kPtr ks.nassump fail_lit Js_exit) m0 := by
  have hev := kittenSub_effV_bounds hE
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hnv := hcl.nv_le
  have hna_le := hcl.nassump_le
  dsimp only [kcfAssumpLoopExpr]
  refine wp_while_state (ts := [i32, i32, i32]) (α := BitVec 32 × BitVec 32 × BitVec 32)
    (fun s => (s.1, s.2.1, s.2.2, ()))
    (fun s => ks.nassump.toNat - s.2.2.toNat)
    (fun s m => m = m0 ∧ s.2.2.toNat ≤ ks.nassump.toNat ∧
      KcfLitOk ks s.1 ∧ KcfLitOk ks s.2.1)
    (fun L hL =>
      wp_jump_state (proj := fun s : BitVec 32 × BitVec 32 × BitVec 32 => (s.1, s.2.1, s.2.2, ()))
        (0xFFFFFFFF#32, fail_lit, 0#32) rfl
        (hL _ m0 ⟨rfl, Nat.zero_le _, Or.inl rfl, hfl_ok⟩)) ?_
  rintro L ⟨dec_f, any_f, i⟩ m_i ⟨rfl, hi_le, hdec, hany⟩ ih
  rw [Blocks.get_here]
  dsimp only at hi_le hdec hany
  sym =>
    fstep
    ftactic =>
      refine ⟨fun hi_t => ?_, fun _ => ?_⟩
      · have hi_lt : i.toNat < ks.nassump.toNat := by
          simpa [Arg.val, liftCmp, CmpOp.evalBits, BitVec.ult] using hi_t
        have hi_as : i.toNat < ks.assump.length := by rw [hsh.assump_len]; omega
        have ha_lt : (ks.assump[i.toNat]'hi_as).toNat < 2 * ks.nv.toNat := by
          have h := hcl.assump_ok i.toNat hi_lt
          rwa [List.getElem?_eq_getElem hi_as, Option.getD_some] at h
        have ha_vl : (ks.assump[i.toNat]'hi_as).toNat < ks.vals.length := by
          rw [hsh.vals_len]; omega
        have hi1 : (i + 1#32).toNat = i.toNat + 1 := by
          have : ks.nassump.toNat ≤ 8192 := by omega
          bv_omega
        rw [kcf_swap_assump_vals] at hm0
        sym =>
          fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
          ftactic =>
            rw [← kcf_swap_assump_vals] at hm0
            refine ⟨fun _ => ?_, fun hv2_f => ?_⟩
            · sym =>
                fstep
                ftactic =>
                  exact ih (dec_f, any_f, i + 1#32) m_i (by dsimp only; rw [hi1]; omega)
                    ⟨rfl, by dsimp only; rw [hi1]; omega, hdec, hany⟩
            · have ha_val2 : ks.vals[(ks.assump[i.toNat]'hi_as).toNat]? = some 2#8 := by
                have h1 : BitVec.setWidth 32 (ks.vals[(ks.assump[i.toNat]'hi_as).toNat]'ha_vl) =
                    BitVec.setWidth 32 (2#8) := by
                  simpa [Arg.val, liftCmp, CmpOp.evalBits] using hv2_f
                have h2 : ks.vals[(ks.assump[i.toNat]'hi_as).toNat]'ha_vl = 2#8 := by bv_omega
                rw [List.getElem?_eq_getElem ha_vl, h2]
              have ha_ok : KcfLitOk ks (ks.assump[i.toNat]'hi_as) := Or.inr ⟨ha_lt, ha_val2⟩
              have hv_div : ((ks.assump[i.toNat]'hi_as) >>> 1#32).toNat =
                  (ks.assump[i.toNat]'hi_as).toNat / 2 := by
                show ((ks.assump[i.toNat]'hi_as) >>> (1 : Nat)).toNat = _
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              have hv_lvl : ((ks.assump[i.toNat]'hi_as) >>> 1#32).toNat < ks.lvlArr.length := by
                rw [hsh.lvlArr_len, hv_div]; omega
              have hv_rsn : ((ks.assump[i.toNat]'hi_as) >>> 1#32).toNat < ks.rsn.length := by
                rw [hsh.rsn_len, hv_div]; omega
              refine wp_unroll_group fun JsA hJsA => ?_
              have hcont : ∀ any', KcfLitOk ks any' → JsA (any', ()) m_i := by
                intro any' hany'
                refine hJsA (any', ()) m_i ?_
                rw [Blocks.get_here]; dsimp only
                rw [kcf_swap_lvl_rsn] at hm0
                sym =>
                  fstep; fstep; fstep; fstep; fstep; fstep
                  ftactic =>
                    refine ⟨fun _ => ?_, fun _ => ?_⟩
                    · sym =>
                        fstep
                        ftactic =>
                          exact hExit (ks.assump[i.toNat]'hi_as) dec_f any' (i + 1#32)
                            ha_ok hdec hany'
                    · refine wp_unroll_group fun JsD hJsD => ?_
                      have hcontD : ∀ dec', KcfLitOk ks dec' → JsD (dec', ()) m_i := by
                        intro dec' hdec'
                        refine hJsD (dec', ()) m_i ?_
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fstep
                          ftactic =>
                            exact ih (dec', any', i + 1#32) m_i (by dsimp only; rw [hi1]; omega)
                              ⟨rfl, by dsimp only; rw [hi1]; omega, hdec', hany'⟩
                      sym =>
                        fstep
                        ftactic =>
                          refine ⟨fun _ => ?_, fun _ => ?_⟩
                          · sym =>
                              fstep; fstep; fstep; fstep; fstep
                              ftactic =>
                                refine ⟨fun _ => ?_, fun _ => ?_⟩
                                · sym => fstep; ftactic => exact hcontD _ ha_ok
                                · sym => fstep; ftactic => exact hcontD _ hdec
                          · sym => fstep; ftactic => exact hcontD _ hdec
              sym =>
                fstep
                ftactic =>
                  refine ⟨fun _ => ?_, fun _ => ?_⟩
                  · sym => fstep; ftactic => exact hcont _ ha_ok
                  · sym => fstep; ftactic => exact hcont _ hany
      · sym =>
          fstep
          ftactic => exact hExit 0xFFFFFFFF#32 dec_f any_f i (Or.inl rfl) hdec hany

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
