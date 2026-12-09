/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Proofs1
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# `GrindCheckers.AC.Proofs2`: FrameCalc WP proofs for `ac_scan_hyps`, `ac_build_framed`,
`ac_check_mode0`, and `ac_step_mode1`

Verifies (`set_option framecalc.check true`, `<= std3`) the mid-level procedures of `ac_module`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure Helpers -/

public theorem getElem_eq_idx2 {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

private theorem scanHypsRel_bounds {ps : List (BitVec 32)} (hpsLt : ps.length < 4294967296)
    {pos0 posEnd : Nat} {offsL : List (BitVec 32)}
    (hscan : ScanHypsRel ps pos0 posEnd offsL) :
    ∀ k (hk : k < offsL.length),
      ∃ hl : offsL[k].toNat < ps.length,
        ∃ hr : offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat < ps.length,
          offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat + 1 +
            ps[offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat].toNat ≤ ps.length := by
  induction hscan with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | @snoc pos offs0 _ hl hr hend ih =>
    intro k hk
    have hkCases : k < offs0.length ∨ k = offs0.length := by
      rw [List.length_append, List.length_singleton] at hk; omega
    rcases hkCases with hkLt | rfl
    · rw [List.getElem_append_left hkLt]; exact ih k hkLt
    · have hget : (offs0 ++ [BitVec.ofNat 32 pos])[offs0.length] = BitVec.ofNat 32 pos := by
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_singleton]
      have hbv : (BitVec.ofNat 32 pos).toNat = pos := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hpsLt)]
      simp only [hget, hbv]; exact ⟨hl, hr, hend⟩

public theorem ptr_b_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + cap * 4#64 = work + BitVec.ofNat 64 (4 * cap.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; rw [Nat.mul_comm]

public theorem ptr_tmp_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + 2#64 * cap * 4#64 = work + BitVec.ofNat 64 (8 * cap.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_right_comm]

public theorem ptr_offs_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + 3#64 * cap * 4#64 = work + BitVec.ofNat 64 (12 * cap.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_right_comm]

private theorem arg_val_var {t : Ty} (x : Val t) : Arg.val (.var x) = x := rfl
private theorem arg_val_imm {t : Ty} (c : Val t) : Arg.val (.imm c) = c := rfl
private theorem bv64_eq1_of_ne0 {r : BitVec 64} (h01 : r = 0#64 ∨ r = 1#64) (hne : r ≠ 0#64) :
    r = 1#64 := h01.resolve_left hne
private theorem bv64_setWidth32_eq (x : BitVec 64) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
private theorem bv64_add_u32_toNat (a : BitVec 64) (b : BitVec 32) (ha : a.toNat < 2 ^ 60) :
    (a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have := b.isLt; rw [BitVec.toNat_add, setWidth64_toNat_32, Nat.mod_eq_of_lt (by omega)]
private theorem bv64_add1_u32_toNat (a : BitVec 64) (b : BitVec 32) (ha : a.toNat < 2 ^ 59) :
    (a + 1 + BitVec.setWidth 64 b).toNat = a.toNat + 1 + b.toNat := by
  have := b.isLt; have h1 := bv64_add1_toNat a (by omega)
  rw [BitVec.toNat_add, h1, setWidth64_toNat_32, Nat.mod_eq_of_lt (by omega)]
private theorem nat_lt_pow60_of_lt32 {a : Nat} (h : a < 2 ^ 32) : a < 2 ^ 60 :=
  Nat.lt_trans h (by decide)
private theorem nat_sub_add1_lt {k n : Nat} {bv : BitVec 64}
    (hlt : k < n) (heq : bv.toNat = k + 1) : n - bv.toNat < n - k := by rw [heq]; omega
private theorem nat_sub_bv64_step {k n : Nat} {bv : BitVec 64}
    (hlt : k < n) (hbv : bv.toNat = k) (h60 : k < 2 ^ 60) :
    n - (bv + 1#64).toNat < n - k :=
  nat_sub_add1_lt hlt
    (hbv ▸ bv64_add1_toNat bv (hbv ▸ Nat.lt_trans (Nat.succ_lt_succ h60) (by decide)))
private theorem wp_eq_imm_jnz_ac {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {t e : Expr Val Cont [i64]} {m : Mem 64}
    (ht : a = b → wp Γ Q X t m) (hf : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (Expr.let_
      { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
        args := (.var a, .imm b, ()) } fun c => Expr.jnz (.var c.fst) t e) m :=
  ⟨fun h => ht (of_decide_eq_true (by exact h)),
   fun h => hf (of_decide_eq_false (by exact h))⟩

/-! ## 2. `ac_scan_hyps` & `ac_build_framed` WP Proofs -/

/-- `ac_scan_hyps` satisfies `scanHypsSpec`. -/
public theorem ac_scan_hyps_wp (Γ : Env) :
    ∀ xs m Q X, scanHypsSpec xs m Q X → Func.wp Γ ac_scan_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, pos, nHyps, offs, cap, ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, hpwords, hcap, hpsLt, hosLt, hQ⟩
  unfold Func.wp ac_scan_hyps_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ 0#64 os mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
    · ftactic =>
        have hnCap : nHyps.toNat ≤ os.length := hcap ▸ Nat.le_of_not_lt hc
        clear hcap hc
        refine wp_loop_inv (ts := [i64, i64])
          (fun (posCur, k, ()) ml => ∃ os' : List (BitVec 32),
            os'.length = os.length ∧ k.toNat ≤ nHyps.toNat ∧
            ScanHypsRel ps pos.toNat posCur.toNat (os'.take k.toNat) ∧
            (array (t := i32) prob ps ⋆ array (t := i32) offs os' ⋆ R) ml)
          (fun (_, k, ()) _ => nHyps.toNat - k.toNat)
          (fun J hJ => ?_) (fun J (posCur, k, ()) ml hi ih => ?_)
        · sym => fsteps; tactic => exact ⟨os, rfl, Nat.zero_le _, ScanHypsRel.nil, hm⟩
        · rcases hi with ⟨os', hol, hkLe, hscan, hml⟩
          clear hm
          sym =>
            fsteps
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic =>
                rename_i hkLt _ _ _ _ _ _ _ _ _
                exact nat_sub_bv64_step hkLt rfl
                  (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hkLt hnCap) (Nat.le_of_lt hosLt))
            · tactic =>
                rename_i hkLt hposLt hlenLNe hposRLt hlenRNe mm pk hpkeq hpk hmem
                have hposNat : posCur.toNat < ps.length := by wnf_omega
                have hrNat : posCur.toNat + 1 + ps[posCur.toNat].toNat < ps.length := by wnf_omega
                have hidxEq :
                    posCur.toNat + ps[posCur.toNat].toNat + 1 =
                      posCur.toNat + 1 + ps[posCur.toNat].toNat := by omega
                have hpe :
                    ps[posCur.toNat + 1 + ps[posCur.toNat].toNat]'hrNat =
                      ps[posCur.toNat + ps[posCur.toNat].toNat + 1]'(by omega) :=
                  getElem_eq_idx2 ps hrNat (by omega) hidxEq.symm
                have hendNat : posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
                    ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat ≤ ps.length := by
                  rw [hpe]
                  wnf_omega
                have hkLtOs : k.toNat < os'.length := by wnf_omega
                have hk1 : (k + 1).toNat = k.toNat + 1 := by wnf_omega
                refine ⟨pk, hpk.trans hol, hk1 ▸ hkLt, ?_, by framecalc⟩
                rw [hk1, hpkeq, take_set_succ _ _ _ hkLtOs, bv64_setWidth32_eq]
                have hposEnd :
                    (posCur + 1 + BitVec.setWidth 64 ps[posCur.toNat] + 1 +
                      BitVec.setWidth 64 ps[posCur.toNat + ps[posCur.toNat].toNat + 1]).toNat =
                      posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
                        ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat := by
                  rw [hpe]
                  wnf_omega
                rw [hposEnd]
                exact ScanHypsRel.snoc hscan hposNat hrNat hendNat
            · tactic =>
                have hkEq : k.toNat = nHyps.toNat := Nat.le_antisymm hkLe (Nat.le_of_not_lt hc)
                exact hQ 1#64 os' ml hol (Or.inr rfl) hml
                  (fun _ => ⟨hnCap, posCur.toNat, hkEq ▸ hscan⟩)

private theorem ac_build_framed_suf_wp (Γ : Env)
    (prob cert cpos out cap w : BitVec 64)
    (ps cs os os2 : List (BitVec 32)) (patVars : List (BitVec 32))
    (R : Mem 64 → Prop) (ml2 : Mem 64) (Q : Post [i64]) (X : XPost)
    (hc2Lt : cpos.toNat + 2 < cs.length) (hc3 : cpos.toNat + 3 < cs.length)
    (hcEnd : cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat ≤ cs.length)
    (hcap : cap.toNat = os.length) (_hfc : cs.length < 2 ^ 60) (hfo : os.length < 2 ^ 60)
    (hos2L : os2.length = os.length)
    (_hwGt : cs[cpos.toNat + 2].toNat < w.toNat) (hwLe : w.toNat ≤ cap.toNat)
    (hsufCap : cs[cpos.toNat + 3].toNat ≤ cap.toNat - w.toNat)
    (hos2Tk : os2.take w.toNat = slice32 cs (cpos.toNat + 4) cs[cpos.toNat + 2].toNat ++ patVars)
    (hml2 : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
      array (t := i32) out os2 ⋆ R) ml2)
    (hret : ∀ (os3 : List (BitVec 32)) (ml3 : Mem 64),
      os3.length = os.length →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) out os3 ⋆ R) ml3 →
      os3.take (w.toNat + cs[cpos.toNat + 3].toNat) =
        slice32 cs (cpos.toNat + 4) cs[cpos.toNat + 2].toNat ++ patVars ++
          slice32 cs (cpos.toNat + 4 + cs[cpos.toNat + 2].toNat) cs[cpos.toNat + 3].toNat →
      Q (w + BitVec.setWidth 64 cs[cpos.toNat + 3], PUnit.unit) ml3) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Js =>
          Blocks.cons
            (fun p_4 =>
              Expr.let_
                { sig := [Ty.bits 64, Ty.bits 64],
                  code := OpCode.cmp CmpOp.ult (Ty.bits 64) Ty.bool rfl,
                  args := (Arg.var p_4.fst, Arg.var (BitVec.setWidth 64 cs[cpos.toNat + 3]),
                    PUnit.unit) }
                fun p_5 =>
                Expr.jnz (Arg.var p_5.fst)
                  (Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                      args := (Arg.var w, Arg.var p_4.fst, PUnit.unit) }
                    fun p =>
                    Expr.let_
                      { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.mul (Ty.bits 64),
                        args := (Arg.var p.fst, Arg.imm 4, PUnit.unit) }
                      fun p =>
                      Expr.let_
                        { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                          args := (Arg.var out, Arg.var p.fst, PUnit.unit) }
                        fun p =>
                        Expr.let_
                          { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                            args := (Arg.var cpos, Arg.imm 4, PUnit.unit) }
                          fun p_6 =>
                          Expr.let_
                            { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                              args := (Arg.var p_6.fst,
                                Arg.var (BitVec.setWidth 64 cs[cpos.toNat + 2]), PUnit.unit) }
                            fun p_7 =>
                            Expr.let_
                              { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                                args := (Arg.var p_7.fst, Arg.var p_4.fst, PUnit.unit) }
                              fun p_8 =>
                              Expr.let_
                                { sig := [Ty.bits 64, Ty.bits 64],
                                  code := OpCode.mul (Ty.bits 64),
                                  args := (Arg.var p_8.fst, Arg.imm 4, PUnit.unit) }
                                fun p_9 =>
                                Expr.let_
                                  { sig := [Ty.bits 64, Ty.bits 64],
                                    code := OpCode.add (Ty.bits 64),
                                    args := (Arg.var cert, Arg.var p_9.fst, PUnit.unit) }
                                  fun p_10 =>
                                  Expr.load (Ty.bits 32) (Arg.var p_10.fst) fun ld =>
                                    Expr.store (Arg.var ld) (Arg.var p.fst)
                                      (Expr.let_
                                        { sig := [Ty.bits 64, Ty.bits 64],
                                          code := OpCode.add (Ty.bits 64),
                                          args := (Arg.var p_4.fst, Arg.imm 1, PUnit.unit) }
                                        fun p => Expr.jump Js.fst (Arg.var p.fst, PUnit.unit)))
                  (Expr.let_
                    { sig := [Ty.bits 64, Ty.bits 64], code := OpCode.add (Ty.bits 64),
                      args := (Arg.var w, Arg.var (BitVec.setWidth 64 cs[cpos.toNat + 3]),
                        PUnit.unit) }
                    fun p => Expr.ret (Arg.var p.fst, PUnit.unit)))
            Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, PUnit.unit))
      ml2 := by
  let preLen := cs[cpos.toNat + 2].toNat
  let sufLen := cs[cpos.toNat + 3].toNat
  refine wp_loop_inv (ts := [i64])
    (fun (j, ()) ml3 => ∃ os3 : List (BitVec 32),
      os3.length = os.length ∧ j.toNat ≤ sufLen ∧
      os3.take (w.toNat + j.toNat) =
        slice32 cs (cpos.toNat + 4) preLen ++ patVars ++
          slice32 cs (cpos.toNat + 4 + preLen) j.toNat ∧
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) out os3 ⋆ R) ml3)
    (fun (j, ()) _ => sufLen - j.toNat)
    (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml3 hi2 ih2 => ?_)
  · sym =>
      fsteps
      tactic =>
        exact ⟨os2, hos2L, Nat.zero_le _, by
          change os2.take w.toNat = slice32 cs (cpos.toNat + 4) preLen ++ patVars ++ []
          rw [List.append_nil, hos2Tk], hml2⟩
  · rcases hi2 with ⟨os3, hol3, hjle, htk3, hml3⟩
    clear hml2 hos2Tk hos2L
    sym =>
      fsteps
      · tactic =>
          have hjLt : j.toNat < sufLen := by wnf_omega
          exact nat_sub_bv64_step hjLt rfl (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hjLt hsufCap)
            (Nat.le_trans (Nat.sub_le _ _) (hcap ▸ Nat.le_of_lt hfo)))
      · tactic =>
          rename_i mm pk hpkeq hpk hmem
          have hjLt : j.toNat < sufLen := by wnf_omega
          have hltCs : cpos.toNat + 4 + preLen + j.toNat < cs.length := by wnf_omega
          have hltOs : w.toNat + j.toNat < os3.length := by wnf_omega
          have hj1 : (j + 1).toNat = j.toNat + 1 := by wnf_omega
          have heqCs :
              cs[cpos.toNat + j.toNat + cs[cpos.toNat + 2].toNat + 4]'(by omega) =
                cs[cpos.toNat + 4 + preLen + j.toNat]'hltCs :=
            getElem_eq_idx2 cs _ hltCs (by omega)
          refine ⟨pk, hpk.trans hol3, hj1 ▸ hjLt, ?_, by framecalc⟩
          rw [hj1, ← Nat.add_assoc, hpkeq, take_set_succ _ _ _ hltOs,
            heqCs, htk3, slice32_snoc _ _ _ hltCs, List.append_assoc]
      · tactic =>
          have hjEq : j.toNat = sufLen := by wnf_omega
          dsimp only [preLen, sufLen] at htk3 hjEq ⊢
          rw [hjEq] at htk3
          exact hret os3 ml3 hol3 hml3 htk3

private theorem ac_build_framed_mid_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (prob patPos cert cpos out cap : BitVec 64)
    (ps cs os os1 : List (BitVec 32)) (R : Mem 64 → Prop) (ml1 : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hpatLt : patPos.toNat < ps.length)
    (hpatEnd : patPos.toNat + 1 + ps[patPos.toNat].toNat ≤ ps.length)
    (hc2Lt : cpos.toNat + 2 < cs.length) (hc3 : cpos.toNat + 3 < cs.length)
    (hcEnd : cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat ≤ cs.length)
    (hcap : cap.toNat = os.length) (hfp : ps.length < 2 ^ 60)
    (hfc : cs.length < 2 ^ 60) (hfo : os.length < 2 ^ 60)
    (hol1 : os1.length = os.length)
    (_hpreCap : cs[cpos.toNat + 2].toNat ≤ cap.toNat)
    (htk1Pre : os1.take cs[cpos.toNat + 2].toNat =
      slice32 cs (cpos.toNat + 4) cs[cpos.toNat + 2].toNat)
    (hml1 : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
      array (t := i32) out os1 ⋆ R) ml1)
    (hQ : ∀ (r : BitVec 64) (os' : List (BitVec 32)) (mem' : Mem 64),
      os'.length = os.length →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) out os' ⋆ R) mem' →
      (r ≠ 18446744073709551615#64 →
        ∃ patVars : List (BitVec 32),
          1 ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
          ExprFlattensAt ps patPos.toNat patVars ∧
          os'.take r.toNat =
            slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat ++ patVars ++
              slice32 cs (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
                (cs.getD (cpos.toNat + 3) 0#32).toNat) →
      Q (r, PUnit.unit) mem') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "ac_flatten_rpn"
        (.var prob, .var (patPos + 1), .var (BitVec.setWidth 64 ps[patPos.toNat]),
          .var out, .var (BitVec.setWidth 64 cs[cpos.toNat + 2]), .var cap, ()) fun p =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (.var p.fst, .imm 18446744073709551615, ()) } fun p_1 =>
        Expr.jnz (.var p_1.fst) (Expr.ret (.imm (t := i64) 18446744073709551615, ()))
          (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64,
                        args := (.var cap, .var p.fst, ()) } fun p_2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl,
                      args := (.var (BitVec.setWidth 64 cs[cpos.toNat + 3]), .var p_2.fst, ()) }
            fun p_3 =>
          Expr.jnz (.var p_3.fst) (Expr.ret (.imm (t := i64) 18446744073709551615, ()))
            (Expr.group (sig := [[i64]])
              (fun Js =>
                Blocks.cons
                  (fun p_4 =>
                    Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                                args := (.var p_4.fst, .var (BitVec.setWidth 64 cs[cpos.toNat + 3]),
                                  ()) } fun p_5 =>
                    Expr.jnz (.var p_5.fst)
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var p.fst, .var p_4.fst, ()) } fun p =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (.var p.fst, .imm 4, ()) } fun p =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var out, .var p.fst, ()) } fun p =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var cpos, .imm 4, ()) } fun p_6 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var p_6.fst,
                                      .var (BitVec.setWidth 64 cs[cpos.toNat + 2]), ()) } fun p_7 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var p_7.fst, .var p_4.fst, ()) } fun p_8 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (.var p_8.fst, .imm 4, ()) } fun p_9 =>
                        Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var cert, .var p_9.fst, ()) } fun p_10 =>
                        Expr.load (Ty.bits 32) (.var p_10.fst) fun ld =>
                          Expr.store (.var ld) (.var p.fst)
                            (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                          args := (.var p_4.fst, .imm 1, ()) } fun p =>
                              Expr.jump Js.fst (.var p.fst, ())))
                      (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                                    args := (.var p.fst,
                                      .var (BitVec.setWidth 64 cs[cpos.toNat + 3]), ()) } fun p =>
                        Expr.ret (.var p.fst, ())))
                  Blocks.nil)
              fun Js => Expr.jump Js.fst (.imm (t := i64) 0, ()))))
      ml1 := by
  sym =>
    fcall hFlat
    rename_i w os2 ml2 hol2 hwRes
    fsteps_nogrp
    · tactic => exact hQ _ os2 ml2 (hol2.trans hol1) (by framecalc) (fun h => absurd rfl h)
    · tactic => exact hQ _ os2 ml2 (hol2.trans hol1) (by framecalc) (fun h => absurd rfl h)
    · ftactic =>
        have hos2L : os2.length = os.length := hol2.trans hol1
        obtain ⟨patVars, hwGt, hwLe, hflatRun, hos2Tk⟩ :=
          hwRes ‹¬ w = 18446744073709551615#64›
        rw [setWidth64_toNat_32] at hwGt hos2Tk
        have hsufCap : cs[cpos.toNat + 3].toNat ≤ cap.toNat - w.toNat := by wnf_omega
        have hpatIdx : (patPos + 1).toNat = patPos.toNat + 1 := by wnf_omega
        rw [hpatIdx, setWidth64_toNat_32] at hflatRun
        have hexprFlat : ExprFlattensAt ps patPos.toNat patVars := ⟨hpatLt, hpatEnd, hflatRun⟩
        have hos2Tk' : os2.take w.toNat =
            slice32 cs (cpos.toNat + 4) cs[cpos.toNat + 2].toNat ++ patVars := by
          rw [hos2Tk, htk1Pre]
        have hml2 : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
            array (t := i32) out os2 ⋆ R) ml2 := by framecalc
        exact ac_build_framed_suf_wp Γ prob cert cpos out cap w ps cs os os2 patVars R ml2 Q X
          hc2Lt hc3 hcEnd hcap hfc hfo hos2L hwGt hwLe hsufCap
          hos2Tk' hml2 fun os3 ml3 hol3 hml3 htk3 => by
            refine hQ _ os3 ml3 hol3 hml3 fun _ =>
              ⟨patVars, by wnf_omega, by wnf_omega, hexprFlat, ?_⟩
            rw [bv64_add_u32_toNat w _ (Nat.lt_of_le_of_lt hwLe (hcap ▸ hfo)),
              getD_eq_getElem cs (cpos.toNat + 2) 0#32 hc2Lt,
              getD_eq_getElem cs (cpos.toNat + 3) 0#32 hc3]
            exact htk3

/-- `ac_build_framed` satisfies `buildFramedSpec`. -/
public theorem ac_build_framed_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec) :
    ∀ xs m Q X, buildFramedSpec xs m Q X → Func.wp Γ ac_build_framed_body xs m Q X := by
  rintro ⟨prob, patPos, cert, cpos, out, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, os, R, hm, hpatLt, hpatEndD, hc3, hcEndD, hcap, hfp, hfc, hfo, hQ⟩
  have hpatEnd : patPos.toNat + 1 + ps[patPos.toNat].toNat ≤ ps.length := by
    rwa [getD_eq_getElem ps patPos.toNat 0#32 hpatLt] at hpatEndD
  have hc2Lt : cpos.toNat + 2 < cs.length := Nat.lt_of_succ_lt hc3
  have hcEnd :
      cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat ≤ cs.length := by
    rwa [getD_eq_getElem cs (cpos.toNat + 2) 0#32 hc2Lt,
      getD_eq_getElem cs (cpos.toNat + 3) 0#32 hc3] at hcEndD
  have hFlatBox : Unit → Γ.Has "ac_flatten_rpn" flattenRpnSpec := fun _ => hFlat
  clear hpatEndD hcEndD hFlat
  unfold Func.wp ac_build_framed_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ _ os mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        let preLen := cs[cpos.toNat + 2].toNat
        have hpreCap : preLen ≤ cap.toNat := by wnf_omega
        clear hc
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml1 => ∃ os1 : List (BitVec 32),
            os1.length = os.length ∧ i.toNat ≤ preLen ∧
            os1.take i.toNat = slice32 cs (cpos.toNat + 4) i.toNat ∧
            (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
              array (t := i32) out os1 ⋆ R) ml1)
          (fun (i, ()) _ => preLen - i.toNat)
          (fun J1 hJ1 => ?_) (fun J1 (i, ()) ml1 hi1 ih1 => ?_)
        · sym => fsteps; tactic =>
            exact ⟨os, rfl, Nat.zero_le _, by
              change os.take 0 = slice32 cs (cpos.toNat + 4) 0
              simp only [List.take_zero, slice32_zero], hm⟩
        · rcases hi1 with ⟨os1, hol1, hile1, htk1, hml1⟩
          clear hm
          sym =>
            fsteps_nogrp
            · tactic =>
                have hiLt : i.toNat < preLen := by wnf_omega
                exact nat_sub_bv64_step hiLt rfl
                  (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hiLt hpreCap) (hcap ▸ Nat.le_of_lt hfo))
            · tactic =>
                rename_i mm pk hpkeq hpk hmem
                have hiLt : i.toNat < preLen := by wnf_omega
                have hiLtCs : cpos.toNat + 4 + i.toNat < cs.length := by wnf_omega
                have hiLtOs : i.toNat < os1.length := by wnf_omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
                have heqCs : cs[cpos.toNat + i.toNat + 4]'(by omega) =
                    cs[cpos.toNat + 4 + i.toNat]'hiLtCs :=
                  getElem_eq_idx2 cs _ hiLtCs (by omega)
                refine ⟨pk, hpk.trans hol1, hi1 ▸ hiLt, ?_, by framecalc⟩
                rw [hi1, hpkeq, heqCs, take_set_succ _ _ _ hiLtOs, htk1, slice32_snoc _ _ _ hiLtCs]
            · ftactic =>
                dsimp only [Blocks.get_here]
                have hiEq : i.toNat = preLen := by wnf_omega
                have htk1Pre : os1.take preLen = slice32 cs (cpos.toNat + 4) preLen := hiEq ▸ htk1
                exact ac_build_framed_mid_wp Γ (hFlatBox ()) prob patPos cert cpos out cap
                  ps cs os os1
                  R ml1 Q X hpatLt hpatEnd hc2Lt hc3 hcEnd hcap hfp hfc hfo hol1 hpreCap htk1Pre
                  hml1 hQ

/-! ## 3. `ac_check_mode0`, `ac_step_mode1`, & `ac_check_mode1` WP Proofs -/

private theorem ac_mode0_fail {Q : Post [i64]}
    {prob work cap : BitVec 64}
    {ps s3 a' b' t' : List (BitVec 32)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hcapLt : cap.toNat < 2 ^ 58)
    (hQ : ∀ (r : BitVec 64) (s0' s1' s2' s3' : List (BitVec 32)) (mem' : Mem 64),
      s0'.length = cap.toNat → s1'.length = cap.toNat →
      s2'.length = cap.toNat → s3'.length = cap.toNat →
      (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) prob ps ⋆
        array (t := i32) work s0' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3' ⋆ R) mem' →
      (r = 1#64 → AcMode0Valid ps) →
      Q (r, ()) mem')
    (ha : a'.length = cap.toNat) (hb : b'.length = cap.toNat)
    (ht : t'.length = cap.toNat) (hs3 : s3.length = cap.toNat)
    (hm' : (array (t := i32) prob ps ⋆ array (t := i32) work a' ⋆
      array (t := i32) (work + cap * 4) b' ⋆ array (t := i32) (work + 2 * cap * 4) t' ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R) m') :
    Q (0#64, ()) m' := by
  change (array (t := i32) prob ps ⋆ array (t := i32) work a' ⋆
    array (t := i32) (work + cap * 4#64) b' ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
    array (t := i32) (work + 3#64 * cap * 4#64) s3 ⋆ R) m' at hm'
  rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
  exact hQ 0#64 a' b' t' s3 m' ha hb ht hs3 (Or.inl rfl) hm' (fun h => absurd h (by decide))

private theorem ac_check_mode0_cont {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec)
    {prob work cap : BitVec 64} {flags : BitVec 32}
    {ps s0 s1 s2 s3 : List (BitVec 32)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hps5 : 5 ≤ ps.length) (hpsLt : ps.length < 2 ^ 32)
    (hs0 : s0.length = cap.toNat) (hs1 : s1.length = cap.toNat)
    (hs2 : s2.length = cap.toNat) (hs3 : s3.length = cap.toNat)
    (hcapLt : cap.toNat < 2 ^ 58)
    (hp0 : ps[0]? = some (BitVec.ofNat 32 acMagic))
    (hp1 : ps[1]? = some 0#32) (hp2 : ps[2]? = some flags) (hp3 : ps[3]? = some 0#32)
    (hposR : ps[4].toNat + 5 < ps.length)
    (hendB : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length)
    (hm : (array (t := i32) prob ps ⋆ array (t := i32) work s0 ⋆
      array (t := i32) (work + cap * 4) s1 ⋆ array (t := i32) (work + 2 * cap * 4) s2 ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R) mem)
    (hQ : ∀ (r : BitVec 64) (s0' s1' s2' s3' : List (BitVec 32)) (mem' : Mem 64),
      s0'.length = cap.toNat → s1'.length = cap.toNat →
      s2'.length = cap.toNat → s3'.length = cap.toNat →
      (r = 0#64 ∨ r = 1#64) →
      (array (t := i32) prob ps ⋆
        array (t := i32) work s0' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) s1' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) s2' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3' ⋆ R) mem' →
      (r = 1#64 → AcMode0Valid ps) →
      Q (r, ()) mem') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "ac_flatten_rpn"
        (.var prob, .imm 5, .var (BitVec.setWidth 64 ps[4]), .var work, .imm 0, .var cap, ())
        fun p_1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (.var p_1.fst, .imm 18446744073709551615, ()) } fun p_2 =>
      Expr.jnz (.var p_2.fst) (Expr.ret (.imm (t := i64) 0, ()))
        (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (.var (5 + BitVec.setWidth 64 ps[4]), .imm 1, ()) } fun p_2' =>
        Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "ac_flatten_rpn"
          (.var prob, .var p_2'.fst,
            .var (BitVec.setWidth 64 ps[ps[4].toNat + 5]),
            .var (work + cap * 4), .imm 0, .var cap, ()) fun p_3 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (.var p_3.fst, .imm 18446744073709551615, ()) } fun p_4 =>
        Expr.jnz (.var p_4.fst) (Expr.ret (.imm (t := i64) 0, ()))
          (Expr.call (as := [i64, i64, i64, i32]) (bs := [i64]) "ac_norm_seq"
            (.var work, .var (work + 2 * cap * 4), .var p_1.fst, .var flags, ()) fun p_1 =>
          Expr.call (as := [i64, i64, i64, i32]) (bs := [i64]) "ac_norm_seq"
            (.var (work + cap * 4), .var (work + 2 * cap * 4), .var p_3.fst, .var flags, ())
            fun p =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ac_seq_eq"
            (.var work, .var p_1.fst, .var (work + cap * 4), .var p.fst, ()) fun p =>
          Expr.ret (.var p.fst, ())))) mem := by
  have hps60 : ps.length < 2 ^ 60 := nat_lt_pow60_of_lt32 hpsLt
  have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
  have hposR' : 5 + ps[4].toNat < ps.length := by omega
  have hidxEq : ps[4].toNat + 5 = 5 + ps[4].toNat := by omega
  have hpe : ps[ps[4].toNat + 5]'hposR = ps[5 + ps[4].toNat]'hposR' :=
    getElem_eq_idx2 ps hposR hposR' hidxEq
  apply wp_call_of_spec; apply hFlat
  dsimp only [flattenRpnSpec, vals, Tup.map]; simp only [arg_val_var, arg_val_imm]
  refine ⟨ps, s0,
    array (t := i32) (work + cap * 4) s1 ⋆ array (t := i32) (work + 2 * cap * 4) s2 ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R,
    sep_cast hm (by ac_rfl),
    by change 5 + (BitVec.setWidth 64 ps[4]).toNat ≤ ps.length
       rw [setWidth64_toNat_32]; exact Nat.le_of_lt hposR',
    Nat.zero_le _, hs0 ▸ Nat.le_refl _, hps60, hs0 ▸ hcap60, ?_⟩
  intro na a1 ml1 ha1 hm1 hnaRes
  have ha1L : a1.length = cap.toNat := ha1.trans hs0
  refine wp_eq_imm_jnz_ac
    (fun _ => ac_mode0_fail hcapLt hQ ha1L hs1 hs2 hs3 (by framecalc using hm1)) (fun hnaNe => ?_)
  obtain ⟨va, hnaGt, hnaLe, hflA, ha1Tk⟩ := hnaRes hnaNe
  apply wp_call_of_spec; apply hFlat
  dsimp only [flattenRpnSpec, vals, Tup.map]; simp only [arg_val_var, arg_val_imm]
  have hrhsPos : (5#64 + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat :=
    bv64_add_u32_toNat 5#64 ps[4] (by decide)
  have hp1Pos : ((5#64 + BitVec.setWidth 64 ps[4]) + 1).toNat = 5 + ps[4].toNat + 1 := by
    rw [bv64_add1_toNat _ (hrhsPos ▸ Nat.lt_trans (Nat.succ_lt_succ
      (Nat.lt_trans hposR' hpsLt)) (by decide)), hrhsPos]
  refine ⟨ps, s1,
    array (t := i32) work a1 ⋆ array (t := i32) (work + 2 * cap * 4) s2 ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R,
    by framecalc using hm1,
    by change ((5#64 + BitVec.setWidth 64 ps[4]) + 1).toNat +
         (BitVec.setWidth 64 ps[ps[4].toNat + 5]).toNat ≤ ps.length
       rw [hp1Pos, hpe, setWidth64_toNat_32]; exact hendB,
    Nat.zero_le _, hs1 ▸ Nat.le_refl _, hps60, hs1 ▸ hcap60, ?_⟩
  intro nb b1 ml2 hb1 hm2 hnbRes
  have hb1L : b1.length = cap.toNat := hb1.trans hs1
  refine wp_eq_imm_jnz_ac
    (fun _ => ac_mode0_fail hcapLt hQ ha1L hb1L hs2 hs3 (by framecalc using hm2)) (fun hnbNe => ?_)
  obtain ⟨vb, hnbGt, hnbLe, hflB, hb1Tk⟩ := hnbRes hnbNe
  apply wp_call_of_spec; apply hNorm
  dsimp only [normSeqSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨a1, s2,
    array (t := i32) prob ps ⋆ array (t := i32) (work + cap * 4) b1 ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R,
    by framecalc using hm2, hnaGt, ha1L ▸ hnaLe, hs2 ▸ hnaLe,
    ha1L ▸ hcap60, hs2 ▸ hcap60, ?_⟩
  intro na2 a2 t1 ml3 ha2 ht1 _ hna2Le hnA hm3
  have ha2L : a2.length = cap.toNat := ha2.trans ha1L
  have ht1L : t1.length = cap.toNat := ht1.trans hs2
  apply wp_call_of_spec; apply hNorm
  dsimp only [normSeqSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨b1, t1,
    array (t := i32) prob ps ⋆ array (t := i32) work a2 ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R,
    by framecalc using hm3, hnbGt, hb1L ▸ hnbLe, ht1L ▸ hnbLe,
    hb1L ▸ hcap60, ht1L ▸ hcap60, ?_⟩
  intro nb2 b2 t2 ml4 hb2 ht2 _ hnb2Le hnB hm4
  have hb2L : b2.length = cap.toNat := hb2.trans hb1L
  have ht2L : t2.length = cap.toNat := ht2.trans ht1L
  apply wp_call_of_spec; apply hSeqEq
  dsimp only [seqEqSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨a2, b2,
    array (t := i32) prob ps ⋆ array (t := i32) (work + 2 * cap * 4) t2 ⋆
      array (t := i32) (work + 3 * cap * 4) s3 ⋆ R,
    by framecalc using hm4, ha2L ▸ Nat.le_trans hna2Le hnaLe,
    hb2L ▸ Nat.le_trans hnb2Le hnbLe, ha2L ▸ hcap60, hb2L ▸ hcap60, ?_⟩
  intro rEq hr01 hrEq
  have hmFinal : (array (t := i32) prob ps ⋆ array (t := i32) work a2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) b2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) t2 ⋆
      array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3 ⋆ R) ml4 := by
    rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
      ← ptr_offs_eq work cap hcapLt]
    framecalc using hm4
  refine hQ rEq a2 b2 t2 s3 ml4 ha2L hb2L ht2L hs3 hr01 hmFinal fun hr1 => ?_
  have hflA' : ExprFlattensAt ps 4 va := by
    refine ⟨by omega, Nat.le_of_lt hposR', ?_⟩
    change rpnFlatRun (slice32 ps 5 (BitVec.setWidth 64 ps[4]).toNat) = _ at hflA
    rwa [setWidth64_toNat_32] at hflA
  have hflB' : ExprFlattensAt ps (5 + ps[4].toNat) vb := by
    refine ⟨hposR', hendB, ?_⟩
    change rpnFlatRun (slice32 ps ((5#64 + BitVec.setWidth 64 ps[4]) + 1).toNat
      (BitVec.setWidth 64 ps[ps[4].toNat + 5]).toNat) = some (1, vb) at hflB
    rw [hp1Pos, hpe, setWidth64_toNat_32] at hflB
    exact hflB
  change a1.take na.toNat = va at ha1Tk; change b1.take nb.toNat = vb at hb1Tk
  exact ⟨hps5, by rw [hp0]; rfl, by rw [hp1]; rfl, flags, va, vb, a2.take na2.toNat,
    b2.take nb2.toNat, hp2, hp3, hflA', ⟨Nat.lt_of_succ_le hps5, hflB'⟩,
    ha1Tk ▸ hnA, hb1Tk ▸ hnB, hrEq hr1⟩

/-- `ac_check_mode0` satisfies `mode0Spec`. -/
public theorem ac_check_mode0_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, mode0Spec xs m Q X → Func.wp Γ ac_check_mode0_body xs m Q X := by
  rintro ⟨prob, pwords, flags, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, s0, s1, s2, s3, R, hm, hpwords, hps5, hpsLt, hs0, hs1, hs2, hs3, hcapLt,
      hp0, hp1, hp2, hp3, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  change (array (t := i32) prob ps ⋆ array (t := i32) work s0 ⋆
    array (t := i32) (work + cap * 4) s1 ⋆ array (t := i32) (work + 2 * cap * 4) s2 ⋆
    array (t := i32) (work + 3 * cap * 4) s3 ⋆ R) mem at hm
  have hCallees : Unit → (Γ.Has "ac_flatten_rpn" flattenRpnSpec ∧
      Γ.Has "ac_norm_seq" normSeqSpec ∧ Γ.Has "ac_seq_eq" seqEqSpec) :=
    fun _ => ⟨hFlat, hNorm, hSeqEq⟩
  clear hFlat hNorm hSeqEq
  unfold Func.wp ac_check_mode0_body
  sym =>
    fsteps
    · tactic => exact ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm
    · tactic => exact ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm
    · tactic => exact ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm
    · tactic => exact ac_mode0_fail hcapLt hQ hs0 hs1 hs2 hs3 hm
    · tactic =>
        have hposR : ps[4].toNat + 5 < ps.length := by wnf_omega
        have hidxEq : ps[4].toNat + 5 = 5 + ps[4].toNat := by omega
        have hpe : ps[ps[4].toNat + 5]'hposR = ps[5 + ps[4].toNat]'(by omega) :=
          getElem_eq_idx2 ps hposR (by omega) hidxEq
        have hendB : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length := by
          rw [← hpe]; wnf_omega
        have ⟨hFlat, hNorm, hSeqEq⟩ := hCallees ()
        exact ac_check_mode0_cont hFlat hNorm hSeqEq hps5 hpsLt hs0 hs1 hs2 hs3 hcapLt
          hp0 hp1 hp2 hp3 hposR hendB hm hQ

/-- Shared 4-call body (`build -> norm -> seq_eq -> build -> norm`) of `ac_step_mode1`. -/
private theorem ac_step_mode1_run {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hBuild : Γ.Has "ac_build_framed" buildFramedSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec) (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec)
    {prob cert cpos work cap curLen patPos repPos : BitVec 64} {flags : BitVec 32}
    {ps cs curL candL tmpL offsL : List (BitVec 32)} {R : Mem 64 → Prop} {mem : Mem 64}
    (hpsLt : ps.length < 2 ^ 32) (hcsLt : cs.length < 2 ^ 58)
    (hcurL : curL.length = cap.toNat) (hcandL : candL.length = cap.toNat)
    (htmpL : tmpL.length = cap.toNat) (hcapLt : cap.toNat < 2 ^ 58)
    (hcurLe : curLen.toNat ≤ cap.toNat) (hcpos3 : cpos.toNat + 3 < cs.length)
    (hcEndD : cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat +
      (cs.getD (cpos.toNat + 3) 0#32).toNat ≤ cs.length)
    (hpatLt : patPos.toNat < ps.length)
    (hpatEndD : patPos.toNat + 1 + (ps.getD patPos.toNat 0#32).toNat ≤ ps.length)
    (hrepLt : repPos.toNat < ps.length)
    (hrepEndD : repPos.toNat + 1 + (ps.getD repPos.toNat 0#32).toNat ≤ ps.length)
    (hm : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
      array (t := i32) (work + cap * 4#64) candL ⋆
      array (t := i32) (work + 2#64 * cap * 4#64) tmpL ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) mem)
    (herr : ∀ a' b' t' m', a'.length = cap.toNat → b'.length = cap.toNat → t'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work a' ⋆
        array (t := i32) (work + cap * 4#64) b' ⋆ array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (curNext2 clen2 : BitVec 64) (cur3 cand2 tmp3 patVars repVars : List (BitVec 32)) ml4,
      cur3.length = cap.toNat → cand2.length = cap.toNat → tmp3.length = cap.toNat →
      1 ≤ curNext2.toNat → curNext2.toNat ≤ cap.toNat →
      ExprFlattensAt ps patPos.toNat patVars → ExprFlattensAt ps repPos.toNat repVars →
      NormRel flags (cand2.take clen2.toNat)
        (slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat ++ patVars ++
          slice32 cs (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
            (cs.getD (cpos.toNat + 3) 0#32).toNat) →
      curL.take curLen.toNat = cand2.take clen2.toNat →
      NormRel flags (cur3.take curNext2.toNat)
        (slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat ++ repVars ++
          slice32 cs (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
            (cs.getD (cpos.toNat + 3) 0#32).toNat) →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work cur3 ⋆
        array (t := i32) (work + cap * 4#64) cand2 ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) tmp3 ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) ml4 → Q (curNext2, ()) ml4) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "ac_build_framed"
        (.var prob, .var patPos, .var cert, .var cpos, .var (work + cap * 4#64), .var cap, ())
        fun p_1 =>
      Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                  args := (.var p_1.fst, .imm 18446744073709551615, ()) } fun p_2 =>
      Expr.jnz (.var p_2.fst) (Expr.ret (.imm (t := i64) 0, ()))
        (Expr.call (as := [i64, i64, i64, i32]) (bs := [i64]) "ac_norm_seq"
          (.var (work + cap * 4#64), .var (work + 2#64 * cap * 4#64), .var p_1.fst,
            .var flags, ()) fun p_3 =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "ac_seq_eq"
          (.var work, .var curLen, .var (work + cap * 4#64), .var p_3.fst, ()) fun p_4 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                    args := (.var p_4.fst, .imm 0, ()) } fun p_5 =>
        Expr.jnz (.var p_5.fst) (Expr.ret (.imm (t := i64) 0, ()))
          (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "ac_build_framed"
            (.var prob, .var repPos, .var cert, .var cpos, .var work, .var cap, ()) fun p =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                      args := (.var p.fst, .imm 18446744073709551615, ()) } fun p_6 =>
          Expr.jnz (.var p_6.fst) (Expr.ret (.imm (t := i64) 0, ()))
            (Expr.call (as := [i64, i64, i64, i32]) (bs := [i64]) "ac_norm_seq"
              (.var work, .var (work + 2#64 * cap * 4#64), .var p.fst, .var flags, ()) fun p =>
            Expr.ret (.var p.fst, ()))))) mem := by
  have hps60 : ps.length < 2 ^ 60 := Nat.lt_trans hpsLt (by decide)
  have hcs60 : cs.length < 2 ^ 60 := Nat.lt_trans hcsLt (by decide)
  have hcap60 : cap.toNat < 2 ^ 60 := Nat.lt_trans hcapLt (by decide)
  apply wp_call_of_spec; apply hBuild
  dsimp only [buildFramedSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨ps, cs, candL,
    array (t := i32) work curL ⋆ array (t := i32) (work + 2#64 * cap * 4#64) tmpL ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R,
    sep_cast hm (by ac_rfl), hpatLt, hpatEndD, hcpos3, hcEndD, hcandL.symm,
    hps60, hcs60, hcandL ▸ hcap60, ?_⟩
  intro clen1 cand1 ml1 hcand1 hm1 hbuildPat
  have hcand1L := hcand1.trans hcandL
  refine wp_eq_imm_jnz_ac
    (fun _ => herr curL cand1 tmpL ml1 hcurL hcand1L htmpL (sep_cast hm1 (by ac_rfl)))
    (fun hne1 => ?_)
  obtain ⟨patVars, hcl1Ge, hcl1Le, hpatFlat, hcand1Tk⟩ := hbuildPat hne1
  apply wp_call_of_spec; apply hNorm
  dsimp only [normSeqSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨cand1, tmpL,
    array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work curL ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R,
    sep_cast hm1 (by ac_rfl), hcl1Ge, hcand1L ▸ hcl1Le, htmpL ▸ hcl1Le,
    hcand1L ▸ hcap60, htmpL ▸ hcap60, ?_⟩
  intro clen2 cand2 tmp2 ml2 hcand2 htmp2 _ hcl2Le hcandNorm hm2
  have hcand2L := hcand2.trans hcand1L; have htmp2L := htmp2.trans htmpL
  apply wp_call_of_spec; apply hSeqEq
  dsimp only [seqEqSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨curL, cand2,
    array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
      array (t := i32) (work + 2#64 * cap * 4#64) tmp2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R,
    sep_cast hm2 (by ac_rfl), hcurL ▸ hcurLe, hcand2L ▸ Nat.le_trans hcl2Le hcl1Le,
    hcurL ▸ hcap60, hcand2L ▸ hcap60, ?_⟩
  intro rEq1 hrEq01 hrSeqEq
  refine wp_eq_imm_jnz_ac
    (fun _ => herr curL cand2 tmp2 ml2 hcurL hcand2L htmp2L (sep_cast hm2 (by ac_rfl)))
    (fun hne0 => ?_)
  have hseqEq := hrSeqEq (bv64_eq1_of_ne0 hrEq01 hne0)
  apply wp_call_of_spec; apply hBuild
  dsimp only [buildFramedSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨ps, cs, curL,
    array (t := i32) (work + cap * 4#64) cand2 ⋆ array (t := i32) (work + 2#64 * cap * 4#64) tmp2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R,
    sep_cast hm2 (by ac_rfl), hrepLt, hrepEndD, hcpos3, hcEndD, hcurL.symm,
    hps60, hcs60, hcurL ▸ hcap60, ?_⟩
  intro curNext1 cur2 ml3 hcur2 hm3 hbuildRep
  have hcur2L := hcur2.trans hcurL
  refine wp_eq_imm_jnz_ac
    (fun _ => herr cur2 cand2 tmp2 ml3 hcur2L hcand2L htmp2L (sep_cast hm3 (by ac_rfl)))
    (fun hne2 => ?_)
  obtain ⟨repVars, hcn1Ge, hcn1Le, hrepFlat, hcur2Tk⟩ := hbuildRep hne2
  apply wp_call_of_spec; apply hNorm
  dsimp only [normSeqSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨cur2, tmp2,
    array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
      array (t := i32) (work + cap * 4#64) cand2 ⋆
      array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R,
    sep_cast hm3 (by ac_rfl), hcn1Ge, hcur2L ▸ hcn1Le, htmp2L ▸ hcn1Le,
    hcur2L ▸ hcap60, htmp2L ▸ hcap60, ?_⟩
  intro curNext2 cur3 tmp3 ml4 hcur3 htmp3 hcnGe hcnLe hnextNorm hm4
  exact hOk curNext2 clen2 cur3 cand2 tmp3 patVars repVars ml4
    (hcur3.trans hcur2L) hcand2L (htmp3.trans htmp2L) hcnGe (Nat.le_trans hcnLe hcn1Le)
    hpatFlat hrepFlat (hcand1Tk ▸ hcandNorm) hseqEq (hcur2Tk ▸ hnextNorm) (sep_cast hm4 (by ac_rfl))

/-- `ac_step_mode1` satisfies `stepMode1Spec`. -/
public theorem ac_step_mode1_wp (Γ : Env)
    (hBuild : Γ.Has "ac_build_framed" buildFramedSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec) (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, stepMode1Spec xs m Q X → Func.wp Γ ac_step_mode1_body xs m Q X := by
  rintro ⟨prob, cert, cpos, work, cap, curLen, ⟨⟩⟩ mem Q X
    ⟨ps, cs, curL, candL, tmpL, offsL, startPos, endPos, R, hm,
      hps5, hpsLt, hcsLt, hcurL, hcandL, htmpL, hoffsL, hcapLt,
      hcurGe, hcurLe, hnHypsLe, hscanRel, hcpos3, hcEndD, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have hps2Get := getD_eq_getElem ps 2 0#32 (by omega)
  have hps3Get := getD_eq_getElem ps 3 0#32 (by omega)
  rw [hps3Get] at hnHypsLe hscanRel
  have hscanBounds := scanHypsRel_bounds hpsLt hscanRel
  clear hscanRel hcurGe startPos endPos
  have hCallees : Unit → (Γ.Has "ac_build_framed" buildFramedSpec ∧
      Γ.Has "ac_norm_seq" normSeqSpec ∧ Γ.Has "ac_seq_eq" seqEqSpec) :=
    fun _ => ⟨hBuild, hNorm, hSeqEq⟩
  clear hBuild hNorm hSeqEq
  unfold Func.wp ac_step_mode1_body
  sym =>
    fsteps
    · tactic =>
        rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm
        exact hQ 0#64 curL candL tmpL mem hcurL hcandL htmpL hm (fun h => absurd rfl h)
    · tactic =>
        rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm
        exact hQ 0#64 curL candL tmpL mem hcurL hcandL htmpL hm (fun h => absurd rfl h)
    · ftactic =>
        have herr : ∀ a' b' t' m', a'.length = cap.toNat → b'.length = cap.toNat →
            t'.length = cap.toNat →
            (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work a' ⋆
              array (t := i32) (work + cap * 4#64) b' ⋆
              array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
              array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) m' → Q (0#64, ()) m' := by
          intro a' b' t' m' ha hb ht hm'
          rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt,
            ptr_offs_eq work cap hcapLt] at hm'
          exact hQ 0#64 a' b' t' m' ha hb ht hm' (fun h => absurd rfl h)
        have hcposLt : cpos.toNat < cs.length := Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) hcpos3
        have hhypNat : cs[cpos.toNat].toNat < ps[3].toNat := by wnf_omega
        let hypIdx := cs[cpos.toNat].toNat
        have hhypTk : hypIdx < (offsL.take ps[3].toNat).length := by
          rw [List.length_take_of_le hnHypsLe]; exact hhypNat
        obtain ⟨hlTk, hrTk, hendTk⟩ := hscanBounds hypIdx hhypTk
        have hhypOffs : hypIdx < offsL.length := Nat.lt_of_lt_of_le hhypNat hnHypsLe
        have htkElem : (offsL.take ps[3].toNat)[hypIdx] = offsL[hypIdx]'hhypOffs :=
          List.getElem_take
        simp only [htkElem] at hlTk hrTk hendTk
        let lPos := (offsL[hypIdx]'hhypOffs).toNat
        let rPos := lPos + 1 + ps[lPos].toNat
        let pat0 : BitVec 64 := BitVec.setWidth 64 (offsL[hypIdx]'hhypOffs)
        have hpat0Nat : pat0.toNat = lPos := setWidth64_toNat_32 _
        have hlEndD : pat0.toNat + 1 + (ps.getD pat0.toNat 0#32).toNat ≤ ps.length := by
          rw [hpat0Nat, getD_eq_getElem ps lPos 0#32 hlTk]; exact Nat.le_of_lt hrTk
        let pat1 : BitVec 64 := pat0 + 1 + BitVec.setWidth 64 (ps[lPos]'hlTk)
        have hpat1Nat : pat1.toNat = rPos := by
          dsimp only [pat1, pat0, rPos, lPos]
          exact bv64_add1_u32_toNat _ _
            (by rw [setWidth64_toNat_32]; exact Nat.lt_trans (Nat.lt_trans hlTk hpsLt) (by decide))
        have hrEndD : pat1.toNat + 1 + (ps.getD pat1.toNat 0#32).toNat ≤ ps.length := by
          rw [hpat1Nat, getD_eq_getElem ps rPos 0#32 hrTk]; exact hendTk
        have hlPosEq : (offsL.take ps[3].toNat)[hypIdx].toNat = lPos :=
          congrArg BitVec.toNat htkElem
        have hrPosEq :
            (offsL.take ps[3].toNat)[hypIdx].toNat + 1 +
              (ps[(offsL.take ps[3].toNat)[hypIdx].toNat]'(by rw [hlPosEq]; exact hlTk)).toNat =
            rPos := by rw [getElem_eq_idx2 ps _ hlTk hlPosEq, hlPosEq]
        have hFinish : ∀ (dir : Nat) (hdir : dir ≤ 1) (patPos repPos : BitVec 64)
            (_ : patPos.toNat = if dir = 0 then lPos else rPos)
            (_ : repPos.toNat = if dir = 0 then rPos else lPos)
            (curNext2 clen2 : BitVec 64) (cur3 cand2 tmp3 patVars repVars : List (BitVec 32)) ml4,
            cur3.length = cap.toNat → cand2.length = cap.toNat → tmp3.length = cap.toNat →
            1 ≤ curNext2.toNat → curNext2.toNat ≤ cap.toNat →
            ExprFlattensAt ps patPos.toNat patVars → ExprFlattensAt ps repPos.toNat repVars →
            NormRel ps[2] (cand2.take clen2.toNat)
              (slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat ++ patVars ++
                slice32 cs (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
                  (cs.getD (cpos.toNat + 3) 0#32).toNat) →
            curL.take curLen.toNat = cand2.take clen2.toNat →
            NormRel ps[2] (cur3.take curNext2.toNat)
              (slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat ++ repVars ++
                slice32 cs (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
                  (cs.getD (cpos.toNat + 3) 0#32).toNat) →
            (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆ array (t := i32) work cur3 ⋆
              array (t := i32) (work + cap * 4#64) cand2 ⋆
              array (t := i32) (work + 2#64 * cap * 4#64) tmp3 ⋆
              array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) ml4 →
            Q (curNext2, ()) ml4 := by
          intro dir hdir patPos repPos hPatEq hRepEq curNext2 clen2 cur3 cand2 tmp3 patVars repVars
            ml4 h3 hc2 ht3 hge hle hpf hrf hcn hseq hnn hm4
          rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt,
            ptr_offs_eq work cap hcapLt] at hm4
          refine hQ curNext2 cur3 cand2 tmp3 ml4 h3 hc2 ht3 hm4
            fun _ => ⟨hge, hle, fun cur0 hch => ?_⟩
          rw [hps2Get, hps3Get] at hch ⊢; rw [hPatEq] at hpf; rw [hRepEq] at hrf
          exact ChainStepsRel.step hch hypIdx hhypTk (hlPosEq ▸ hlTk) dir hdir _ patVars repVars _
            (cand2.take clen2.toNat) (cur3.take curNext2.toNat)
            (by rw [hrPosEq, hlPosEq]; exact hpf) (by rw [hrPosEq, hlPosEq]; exact hrf) hcn hseq hnn
        clear hc hscanBounds hps2Get hps3Get hhypNat hQ hendTk
        have ⟨hBuild, hNorm, hSeqEq⟩ := hCallees ()
        sym =>
          fsteps
          · tactic =>
              dsimp only [Blocks.get_here]
              exact ac_step_mode1_run hBuild hNorm hSeqEq (patPos := pat0) (repPos := pat1)
                (flags := ps[2]) hpsLt hcsLt hcurL hcandL htmpL hcapLt hcurLe
                hcpos3 hcEndD (hpat0Nat ▸ hlTk) hlEndD (hpat1Nat ▸ hrTk) hrEndD hm herr
                (hFinish 0 (by decide) pat0 pat1 hpat0Nat hpat1Nat)
          · tactic =>
              dsimp only [Blocks.get_here]
              exact ac_step_mode1_run hBuild hNorm hSeqEq (patPos := pat1) (repPos := pat0)
                (flags := ps[2]) hpsLt hcsLt hcurL hcandL htmpL hcapLt hcurLe
                hcpos3 hcEndD (hpat1Nat ▸ hrTk) hrEndD (hpat0Nat ▸ hlTk) hlEndD hm herr
                (hFinish 1 (by decide) pat1 pat0 hpat1Nat hpat0Nat)

end LeanQbe.T.Examples.GrindCheckers.AC
