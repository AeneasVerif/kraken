/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_deriv_steps
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_clear_marks
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivSrcs
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Proof of `vg_check_deriv_steps` (`Vibesat.Proofs.XorGaussWasm.vg_check_deriv_steps`)

Verifies all `nSteps` GF(2) derivation steps in Wasm linear memory using FrameCalc V2 and the
inner loop / source-aggregation lemmas from `DerivLoops` and `DerivSrcs`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

private theorem bv64_add_nat (x : BitVec 64) (k : Nat) (hk : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

private theorem bv64_add_lit (a k : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) :=
  (BitVec.ofNat_add a k).symm

private theorem bv64_mul4_lit (a : Nat) :
    BitVec.ofNat 64 a * 4#64 = BitVec.ofNat 64 (4 * a) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]

private theorem list_splice1_eq_set {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    xs.take i ++ [v] ++ xs.drop (i + 1) = xs.set i v := by
  have hl : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  apply List.ext_getElem
  · simp [hl]; omega
  · intro j hj1 hj2
    by_cases hji : j < i
    · rw [List.getElem_append_left (by simp [hl]; omega),
        List.getElem_append_left (by omega), List.getElem_take,
        List.getElem_set_ne (by omega)]
    · by_cases hje : j = i
      · subst hje
        rw [List.getElem_append_left (by simp [hl]),
          List.getElem_append_right (by omega), List.getElem_set_self]
        simp [hl]
      · have hle1 : (xs.take i ++ [v]).length ≤ j := by simp [hl]; omega
        rw [List.getElem_append_right hle1, List.getElem_drop, List.getElem_set_ne (by omega)]
        congr 1; simp [hl]; omega

private theorem store_wmem_u8_set {base off : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes base bs ⋆ R) m) :
    storeOk m i8 (base + off) ∧
      (wasmMemBytes base (bs.set off.toNat (UInt8.ofBitVec v)) ⋆ R)
        (storeMem m i8 (base + off) v) := by
  obtain ⟨hok, hm'⟩ := store_bytes_u8_bv (base := base) (off := off) (bs := bs) (R := R) v
    (by omega) hlen hm
  rw [list_splice1_eq_set bs off.toNat (UInt8.ofBitVec v) hoff] at hm'
  exact ⟨hok, hm'⟩

private theorem xorVarsSound_of_mrkZero {F_cur : List (List Nat)} {mv : Nat}
    {mrk : List (BitVec 8)} {ovs : List Nat} {rhs : BitVec 8}
    (hzero : ∀ v < mv, mrk[v]?.getD 0#8 = 0#8)
    (hxor : ∀ α, (cnfOfClauses F_cur).Sat α →
      (xorMrkSum mrk α mv != xorEvalVars α ovs) = (rhs == 1#8)) :
    XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8) := by
  intro α hα
  have hz := xorMrkSum_zero α hzero
  have h1 := hxor α hα
  cases h2 : xorEvalVars α ovs <;> simpa [hz, h2] using h1

private theorem vg_deriv_outer_tail_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem1 : List UInt8}
    {memBase : BitVec 64} {baseOff roOff soOff outEnd tqOff tqCap nb ns st scOff : Nat}
    {nSrcs outK : Nat} {rhs8 : BitVec 8} {proven : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64}
    {Js : Cont [i32, i64, i64]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw1Len : wmem1.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]?)
    (hPool1 : XorRowPoolInv wmem1 baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur)
    (hsoSt : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff)
    (hBaseRow : ∀ b < nb, (rdU8 wmem0 (roOff + b)).toNat = 1 →
      1 ≤ baseRecK wmem0 baseOff b ∧ baseRecK wmem0 baseOff b ≤ 5 ∧
      (baseRecRhs wmem0 baseOff b).toNat ≤ 1 ∧
      (∀ v ∈ baseRecVars wmem0 baseOff b, v < h.cur_vars.toNat) ∧
      XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem0 baseOff b)
        (baseRecRhs wmem0 baseOff b == 1#8))
    (hBaseOut : baseOff + 32 * nb ≤ outEnd)
    (houtRo : outEnd ≤ roOff)
    (hroSo : roOff + nb + ns ≤ soOff)
    (hsoTq : soOff + 4 * ns ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hstLt : st < ns)
    (hIdEq : (rdU32At wmem1 scOff).toNat = nb + st)
    (hnSrcs : 1 ≤ nSrcs) (hnSrcsEq : (rdU16At wmem1 (scOff + 4)).toNat = nSrcs)
    (houtKLe : outK ≤ 8) (houtKEq : derivStepOutK wmem1 scOff = outK)
    (hrhsLe : rhs8.toNat ≤ 1) (hrhsEq : derivStepRhs wmem1 scOff = rhs8)
    (hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd)
    (hProv : proven = 0#32 ∨ proven = 1#32)
    (hProvU : proven = 1#32 → ∃ s0 < st,
      let sc0 := (rdU32At wmem1 (soOff + 4 * s0)).toNat
      derivStepOutK wmem1 sc0 = 0 ∧ derivStepRhs wmem1 sc0 = 1#8 ∧
        (cnfOfClauses F_cur).Unsat)
    (hm1 : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hNext : ∀ (proven' : BitVec 32) (wmemNext : List UInt8) (mNext : Mem 64),
      proven' = 0#32 ∨ proven' = 1#32 →
      wmemNext.length = wmem0.length →
      (∀ i < roOff + nb, wmemNext[i]? = wmem0[i]?) →
      XorRowPoolInv wmemNext baseOff roOff soOff outEnd h.cur_vars.toNat nb (st + 1) F_cur →
      (proven' = 1#32 → ∃ s0 < st + 1,
        let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
        derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
          (cnfOfClauses F_cur).Unsat) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemNext ⋆ R) mNext →
      Js (proven', BitVec.ofNat 64 (scOff + (12 + 4 * (nSrcs + outK))),
        BitVec.ofNat 64 (st + 1), ()) mNext) :
    wp Γ Q X
      (vgDerivSrcsLoopExpr memBase (BitVec.ofNat 64 baseOff) (memBase + BitVec.ofNat 64 roOff)
        (memBase + BitVec.ofNat 64 soOff) (memBase + BitVec.ofNat 64 tqOff)
        (BitVec.ofNat 64 tqCap) h.mark (BitVec.ofNat 64 nb) (BitVec.ofNat 64 scOff)
        (BitVec.ofNat 32 nSrcs) (BitVec.ofNat 32 (nb + st))
        fun p_par p_tcnt =>
          .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_par, .var (rhs8.setWidth 32), ()))
            fun p_74 =>
          .jnz (.var p_74.fst)
            (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
              (.var h.mark, .var (memBase + BitVec.ofNat 64 tqOff), .var p_tcnt, ())
              fun (_ : Tup Val []) => .ret (.imm 0#32, ()))
            (.let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 scOff), .imm 12#64, ())) fun p_75 =>
             .let_ (mkOp (.zext 32 64) (.var (BitVec.ofNat 32 nSrcs), ())) fun p_76 =>
             .let_ (mkOp (.mul i64) (.var p_76.fst, .imm 4#64, ())) fun p_77 =>
             .let_ (mkOp (.add i64) (.var p_75.fst, .var p_77.fst, ())) fun p_78 =>
             vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark p_tcnt
               p_78.fst (BitVec.ofNat 32 outK) h.values (BitVec.ofNat 64 h.cur_vars.toNat)
               (vgDerivCheckZeroLoopExpr (memBase + BitVec.ofNat 64 tqOff) h.mark p_tcnt
                 (.let_ (mkOp (.zext 32 64) (.var (BitVec.ofNat 32 (nb + st)), ())) fun p =>
                  .let_ (mkOp (.add i64)
                      (.var (memBase + BitVec.ofNat 64 roOff), .var p.fst, ())) fun p =>
                  .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_82 =>
                  .store (t := i8) (.var p_82.fst) (.var p.fst)
                    (.group (fun _Js_4 =>
                       .cons (fun (p : Tup Val [i32]) =>
                         .let_ (mkOp (.add i64)
                             (.var (BitVec.ofNat 64 scOff),
                               .var (BitVec.ofNat 64 (12 + 4 * (nSrcs + outK))), ())) fun p_83 =>
                         .let_ (mkOp (.add i64)
                             (.var (BitVec.ofNat 64 st), .imm 1#64, ())) fun p_84 =>
                         .jump Js (.var p.fst, .var p_83.fst, .var p_84.fst, ())) .nil)
                     fun Js_4 =>
                     .let_ (mkOp (.cmp .eq i32 .bool rfl)
                         (.var (BitVec.ofNat 32 outK), .imm 0#32, ())) fun p =>
                     .jnz (.var p.fst)
                       (.let_ (mkOp (.cmp .eq i32 .bool rfl)
                           (.var (rhs8.setWidth 32), .imm 1#32, ())) fun p =>
                        .jnz (.var p.fst)
                          (.jump Js_4.fst (.imm 1#32, ()))
                          (.jump Js_4.fst (.var proven, ())))
                       (.jump Js_4.fst (.var proven, ()))))))) m1 := by
  have hnSrcsLt : nSrcs < 2 ^ 16 := by
    rw [← hnSrcsEq]; exact rdU16At_lt16 wmem1 (scOff + 4)
  have hOutId : nb + st < 2 ^ 32 := by omega
  have hw1_lt64 : wmem1.length < 2 ^ 64 := by omega
  refine vg_deriv_srcs_loop_wp hRd32 hRd8 hClr hx hw1Len hwlt hpres0 hPool1 hBaseRow hBaseOut
    houtRo (by omega) (by omega) htqFit (by omega) hnSrcsLt hOutId hm1 hFail ?_
  intro parity8 tcnt mrkSrcs wmemS mS hpar8 hxorS hwSLen htcntLe hwPresTq hwPres0 htqLtS
    hmrkLenS hmrkZeroS hmrkTailS hmS
  have hPoolS : XorRowPoolInv wmemS baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur :=
    xorRowPoolInv_congr hPool1 hBaseOut houtRo
      (fun i hi => hwPresTq i (by omega))
      (fun s0 hs0 k hk => hwPresTq _ (by omega))
  have hsoSt_S : (rdU32At wmemS (soOff + 4 * st)).toNat = scOff := by
    rw [rdU32At_congr fun k hk => hwPresTq _ (by omega)]; exact hsoSt
  have hProvU_S : proven = 1#32 → ∃ s0 < st,
      let sc0 := (rdU32At wmemS (soOff + 4 * s0)).toNat
      derivStepOutK wmemS sc0 = 0 ∧ derivStepRhs wmemS sc0 = 1#8 ∧
        (cnfOfClauses F_cur).Unsat := by
    intro hpr
    rcases hProvU hpr with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
    have hso0 : (rdU32At wmemS (soOff + 4 * s0)).toNat =
        (rdU32At wmem1 (soOff + 4 * s0)).toNat := by
      rw [rdU32At_congr fun k hk => hwPresTq _ (by omega)]
    have hsc0_end : (rdU32At wmem1 (soOff + 4 * s0)).toNat + 12 +
        4 * ((rdU16At wmem1 ((rdU32At wmem1 (soOff + 4 * s0)).toNat + 4)).toNat +
          derivStepOutK wmem1 (rdU32At wmem1 (soOff + 4 * s0)).toNat) ≤ outEnd :=
      (hPool1.2 s0 hs0).2.2.2.2.2.1
    refine ⟨s0, hs0, ?_, ?_, hunsat⟩
    · dsimp only [derivStepOutK] at hok0 ⊢
      rw [hso0, rdU8_congr (hwPresTq _ (by omega))]; exact hok0
    · dsimp only [derivStepRhs] at hrhs0 ⊢
      rw [hso0, rdU8_congr (hwPresTq _ (by omega))]; exact hrhs0
  have hIdS : (rdU32At wmemS scOff).toNat = nb + st := by
    rw [rdU32At_congr fun k hk => hwPresTq _ (by omega)]; exact hIdEq
  have hnSrcsS : (rdU16At wmemS (scOff + 4)).toNat = nSrcs := by
    rw [rdU16At_congr fun k hk => hwPresTq _ (by omega)]; exact hnSrcsEq
  have houtKS : derivStepOutK wmemS scOff = outK := by
    dsimp only [derivStepOutK] at houtKEq ⊢
    rw [rdU8_congr (hwPresTq _ (by omega))]; exact houtKEq
  have hrhsS : derivStepRhs wmemS scOff = rhs8 := by
    dsimp only [derivStepRhs] at hrhsEq ⊢
    rw [rdU8_congr (hwPresTq _ (by omega))]; exact hrhsEq
  sym =>
    fsteps_nogrp
    · ftactic =>
        have htc_w : tqOff + 4 * tcnt ≤ wmemS.length := by
          rw [hwSLen]; have : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe; omega
        have hwSLt : wmemS.length < 2 ^ 32 := by rw [hwSLen]; exact hwlt
        exact vg_clear_marks_deriv_step hClr hx hwSLen hwPres0 hwSLt htc_w hmrkLenS hmrkZeroS
          hmrkTailS htqLtS hmS
          fun wmem'' m'' hw'' hpres'' hm'' => hFail wmem'' m'' hw'' hpres'' hm''
    · ftactic =>
        have hpar_eq : parity8 = rhs8 := by
          apply BitVec.eq_of_toNat_eq
          have h1 := congrArg BitVec.toNat hc
          simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : parity8.toNat < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : rhs8.toNat < 2 ^ 32)] at h1
          exact h1
        subst parity8
        have hovOff_eq : BitVec.ofNat 64 scOff + 12#64 +
            (BitVec.ofNat 32 nSrcs).setWidth 64 * 4#64 =
            BitVec.ofNat 64 (scOff + 12 + 4 * nSrcs) := by
          have hnSrcs_lt32 : nSrcs < 2 ^ 32 := by omega
          have h64 : scOff + 12 + 4 * nSrcs < 2 ^ 64 := by omega
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : scOff < 2 ^ 64),
            Nat.mod_eq_of_lt (by decide : 12 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : scOff + 12 < 2 ^ 64),
            Nat.mod_eq_of_lt hnSrcs_lt32,
            Nat.mod_eq_of_lt (by omega : nSrcs < 2 ^ 64),
            Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : nSrcs * 4 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : scOff + 12 + nSrcs * 4 < 2 ^ 64),
            Nat.mod_eq_of_lt h64]
          omega
        rw [hovOff_eq]
        have hovEnd : scOff + 12 + 4 * nSrcs + 4 * (BitVec.ofNat 32 outK).toNat ≤
            wmem0.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : outK < 2 ^ 32)]; omega
        have htqEndS : tqOff + 4 * tcnt ≤ wmem0.length := by
          have : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe; omega
        refine vg_deriv_out_loop_wp hRd32 hClr hx hwSLen hwlt hwPres0 htqEndS htqLtS hovEnd hrhsLe
          hmrkLenS hmrkZeroS hmrkTailS hxorS hmS hFail ?_
        intro mrkAfter mAfter
        dsimp only
        intro hpairOvs hovsLt hmrkAfterLen hmrkAfterZero hmrkAfterTail hxorAfter hmAfter
        refine vg_deriv_check_zero_loop_wp hClr hx hwSLen hwlt hwPres0 htqEndS htqLtS
          hmrkAfterLen hmrkAfterZero hmrkAfterTail hmAfter hFail ?_
        intro mZero _ hmrkZeroAll hmZero
        have hovsSnd : XorVarsSound (cnfOfClauses F_cur)
            (List.map (fun oi => (rdU32At wmemS (scOff + 12 + 4 * nSrcs + 4 * oi)).toNat)
              (List.range (BitVec.ofNat 32 outK).toNat)) (rhs8 == 1#8) :=
          xorVarsSound_of_mrkZero hmrkZeroAll hxorAfter
        have hok32 : outK < 2 ^ 32 := by omega
        have hok_bv : (BitVec.ofNat 32 outK).toNat = outK := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hok32]
        rw [hok_bv] at hpairOvs hovsLt hovsSnd
        have hro_addr_eq : memBase + BitVec.ofNat 64 roOff +
            (BitVec.ofNat 32 (nb + st)).setWidth 64 =
            memBase + BitVec.ofNat 64 (roOff + (nb + st)) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          have hnbst_lt32 : nb + st < 2 ^ 32 := by omega
          have hro64 : roOff + (nb + st) < 2 ^ 64 := by omega
          simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : roOff < 2 ^ 64),
            Nat.mod_eq_of_lt hnbst_lt32, Nat.mod_eq_of_lt (by omega : nb + st < 2 ^ 64),
            Nat.mod_eq_of_lt hro64]
        have hro_in : (BitVec.ofNat 64 (roOff + (nb + st))).toNat < wmemS.length := by
          have h64 : roOff + (nb + st) < 2 ^ 64 := by omega
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]; rw [hwSLen]; omega
        have hws_lt64 : wmemS.length ≤ 2 ^ 64 := by rw [hwSLen]; omega
        obtain ⟨hst_ok, hmSt⟩ := store_wmem_u8_set (base := memBase)
          (off := BitVec.ofNat 64 (roOff + (nb + st))) (bs := wmemS)
          (R := SearchPrepMem hp h ext vs ⋆ R)
          (BitVec.truncate 8 1#32) hro_in hws_lt64 (sep_cast hmZero (by ac_rfl))
        have hro_off_eq : (BitVec.ofNat 64 (roOff + (nb + st))).toNat = roOff + nb + st := by
          have h64 : roOff + (nb + st) < 2 ^ 64 := by omega
          simp [BitVec.toNat_ofNat]; omega
        let wmemNext := wmemS.set (roOff + nb + st) (UInt8.ofBitVec (BitVec.truncate 8 1#32))
        have hwNext_eq : wmemS.set (BitVec.ofNat 64 (roOff + (nb + st))).toNat
            (UInt8.ofBitVec (BitVec.truncate 8 1#32)) = wmemNext := by
          rw [hro_off_eq]
        rw [hwNext_eq] at hmSt
        let mNext := storeMem mZero i8 (memBase + BitVec.ofNat 64 (roOff + (nb + st)))
          (BitVec.truncate 8 1#32)
        have hwNextLen : wmemNext.length = wmem0.length := by simp [wmemNext, hwSLen]
        have hwNextSet : ∀ i, i ≠ roOff + nb + st → wmemNext[i]? = wmemS[i]? := fun i hi =>
          List.getElem?_set_ne hi.symm
        have hwNextPres0 : ∀ i < roOff + nb, wmemNext[i]? = wmem0[i]? := fun i hi => by
          rw [hwNextSet i (by omega)]; exact hwPres0 i hi
        have houtK_rd : (rdU8 wmemS (scOff + 6)).toNat = outK := houtKS
        have hDerivS : DerivStepSound wmemS outEnd h.cur_vars.toNat nb st scOff F_cur := by
          dsimp only [DerivStepSound, derivStepOutVars]
          rw [hnSrcsS, houtK_rd, houtKS, hrhsS]
          exact ⟨hIdS, hnSrcs, houtKLe, hrhsLe, hscEnd, hpairOvs, hovsLt, hovsSnd⟩
        have hDerivNext : DerivStepSound wmemNext outEnd h.cur_vars.toNat nb st scOff F_cur :=
          derivStepSound_congr hDerivS (fun i hi => hwNextSet i (by omega))
        have hPoolS_st :
            XorRowPoolInv wmemNext baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur :=
          xorRowPoolInv_congr hPoolS hBaseOut houtRo
            (fun i hi => hwNextSet i (by omega))
            (fun s0 hs0 k hk => hwNextSet _ (by omega))
        have hroAt : (rdU8 wmemNext (roOff + nb + st)).toNat = 1 := by
          dsimp only [rdU8, wmemNext]
          rw [List.getElem?_set_self (by rw [hwSLen]; omega)]
          simp [UInt8.toNat]
        have hsoAt : (rdU32At wmemNext (soOff + 4 * st)).toNat = scOff := by
          rw [rdU32At_congr fun k hk => hwNextSet _ (by omega)]; exact hsoSt_S
        have hPoolNext : XorRowPoolInv wmemNext baseOff roOff soOff outEnd h.cur_vars.toNat
            nb (st + 1) F_cur := by
          refine ⟨hPoolS_st.1, fun s0 hs0 => ?_⟩
          by_cases hlt : s0 < st
          · exact hPoolS_st.2 s0 hlt
          · have hs0_eq : s0 = st := by omega
            subst hs0_eq; rw [hsoAt]; exact ⟨hroAt, hDerivNext⟩
        have hmNext : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemNext ⋆ R) mNext := by
          dsimp only [mNext]
          exact sep_cast hmSt (by ac_rfl)
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hro_addr_eq, wp_store]
            refine ⟨hst_ok, ?_⟩
            refine wp_join_group (fun xs m_ => m_ = mNext ∧
                (xs.fst = 0#32 ∨ xs.fst = 1#32) ∧
                (xs.fst = 1#32 → ∃ s0 < st + 1,
                  let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
                  derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
                    (cnfOfClauses F_cur).Unsat)) ?_ fun Js4 hJs4 => ?_
            · rintro _ xs m_ ⟨rfl, hpx, hpU⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [bv64_add_nat_eq, bv64_add_nat_eq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : 12 + 4 * (nSrcs + outK) < 2 ^ 64),
                    show (1#64 : BitVec 64).toNat = 1 from rfl]
                  exact hNext xs.fst wmemNext mNext hpx hwNextLen hwNextPres0 hPoolNext hpU hmNext
            · have hpU_next : proven = 1#32 → ∃ s0 < st + 1,
                  let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
                  derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
                    (cnfOfClauses F_cur).Unsat := by
                intro hpr
                rcases hProvU_S hpr with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
                have hso0 : (rdU32At wmemNext (soOff + 4 * s0)).toNat =
                    (rdU32At wmemS (soOff + 4 * s0)).toNat := by
                  rw [rdU32At_congr fun k hk => hwNextSet _ (by omega)]
                have hsc0_end : (rdU32At wmemS (soOff + 4 * s0)).toNat + 12 +
                    4 * ((rdU16At wmemS ((rdU32At wmemS (soOff + 4 * s0)).toNat + 4)).toNat +
                      derivStepOutK wmemS (rdU32At wmemS (soOff + 4 * s0)).toNat) ≤ outEnd :=
                  (hPoolS.2 s0 hs0).2.2.2.2.2.1
                refine ⟨s0, by omega, ?_, ?_, hunsat⟩
                · dsimp only [derivStepOutK] at hok0 ⊢
                  rw [hso0, rdU8_congr (hwNextSet _ (by omega))]; exact hok0
                · dsimp only [derivStepRhs] at hrhs0 ⊢
                  rw [hso0, rdU8_congr (hwNextSet _ (by omega))]; exact hrhs0
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hok_z : outK = 0 := by
                      have h1 := congrArg BitVec.toNat (by assumption : BitVec.ofNat 32 outK = 0#32)
                      simpa [hok_bv] using h1
                    have hrhs_1 : rhs8 = 1#8 := by
                      have h1 := congrArg BitVec.toNat (by assumption : rhs8.setWidth 32 = 1#32)
                      apply BitVec.eq_of_toNat_eq
                      simpa [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (by omega : rhs8.toNat < 2 ^ 32)] using h1
                    refine ⟨rfl, Or.inr rfl, fun _ => ⟨st, by omega, ?_, ?_, ?_⟩⟩
                    · rw [hsoAt]
                      dsimp only [derivStepOutK] at houtKS ⊢
                      rw [rdU8_congr (hwNextSet _ (by omega)), houtKS]; exact hok_z
                    · rw [hsoAt]
                      dsimp only [derivStepRhs] at hrhsS ⊢
                      rw [rdU8_congr (hwNextSet _ (by omega)), hrhsS]; exact hrhs_1
                    · rw [hok_z, hrhs_1] at hovsSnd
                      exact unsat_of_xorVars_nil (by simpa using hovsSnd)
                · ftactic => exact ⟨rfl, hProv, hpU_next⟩
                · ftactic => exact ⟨rfl, hProv, hpU_next⟩

private def vgDerivOuterLoopExpr
    (memBase : BitVec 64) (baseOff stepsOff outEnd roOff soOff tqOff tqCap nb ns : Nat)
    (h : FullHdr) : Expr Val Cont [i32] :=
  .group (fun Js =>
    .cons (fun (p : Tup Val [i32, i64, i64]) =>
      .let_ (mkOp (.cmp .ult i64 .bool rfl)
          (.var p.snd.snd.fst, .var (BitVec.ofNat 64 ns), ())) fun p_1 =>
      .jnz (.var p_1.fst)
        (.let_ (mkOp (.add i64) (.var p.snd.fst, .imm 12#64, ())) fun p_2 =>
         .let_ (mkOp (.cmp .ugt i64 .bool rfl)
             (.var p_2.fst, .var (BitVec.ofNat 64 outEnd), ())) fun p_3 =>
         .jnz (.var p_3.fst) (.ret (.imm 0#32, ()))
           (.let_ (mkOp (.mul i64) (.var p.snd.snd.fst, .imm 4#64, ())) fun p_4 =>
            .let_ (mkOp (.add i64)
                (.var (memBase + BitVec.ofNat 64 soOff), .var p_4.fst, ())) fun p_5 =>
            .let_ (mkOp (.trunc 64 32) (.var p.snd.fst, ())) fun p_6 =>
            .store (t := i32) (.var p_6.fst) (.var p_5.fst)
              (.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
                 (.var memBase, .var p.snd.fst, ()) fun p_7 =>
               .let_ (mkOp (.add i64) (.var memBase, .var p.snd.fst, ())) fun p_8 =>
               .let_ (mkOp (.add i64) (.var p_8.fst, .imm 4#64, ())) fun p_9 =>
               .load i16 (.var p_9.fst) fun ld =>
               .let_ (mkOp (.zext 16 32) (.var ld, ())) fun p_10 =>
               .let_ (mkOp (.add i64) (.var p.snd.fst, .imm 6#64, ())) fun p_11 =>
               .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                 (.var memBase, .var p_11.fst, ()) fun p_12 =>
               .let_ (mkOp (.add i64) (.var p.snd.fst, .imm 7#64, ())) fun p_13 =>
               .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                 (.var memBase, .var p_13.fst, ()) fun p_14 =>
               .let_ (mkOp (.zext 32 64) (.var p_7.fst, ())) fun p_15 =>
               .let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 nb), .var p.snd.snd.fst, ()))
                 fun p_16 =>
               .let_ (mkOp (.cmp .ne i64 .bool rfl) (.var p_15.fst, .var p_16.fst, ()))
                 fun p_17 =>
               .jnz (.var p_17.fst) (.ret (.imm 0#32, ()))
                 (.let_ (mkOp (.cmp .eq i32 .bool rfl) (.var p_10.fst, .imm 0#32, ())) fun p_18 =>
                  .jnz (.var p_18.fst) (.ret (.imm 0#32, ()))
                    (.let_ (mkOp (.cmp .ugt i32 .bool rfl) (.var p_12.fst, .imm 8#32, ()))
                       fun p_19 =>
                     .jnz (.var p_19.fst) (.ret (.imm 0#32, ()))
                       (.let_ (mkOp (.cmp .ugt i32 .bool rfl) (.var p_14.fst, .imm 1#32, ()))
                          fun p_20 =>
                        .jnz (.var p_20.fst) (.ret (.imm 0#32, ()))
                          (.let_ (mkOp (.zext 32 64) (.var p_10.fst, ())) fun p_21 =>
                           .let_ (mkOp (.zext 32 64) (.var p_12.fst, ())) fun p_22 =>
                           .let_ (mkOp (.add i64) (.var p_21.fst, .var p_22.fst, ())) fun p_23 =>
                           .let_ (mkOp (.mul i64) (.var p_23.fst, .imm 4#64, ())) fun p_24 =>
                           .let_ (mkOp (.add i64) (.imm 12#64, .var p_24.fst, ())) fun p_25 =>
                           .let_ (mkOp (.add i64) (.var p.snd.fst, .var p_25.fst, ())) fun p_26 =>
                           .let_ (mkOp (.cmp .ugt i64 .bool rfl)
                               (.var p_26.fst, .var (BitVec.ofNat 64 outEnd), ())) fun p_27 =>
                           .jnz (.var p_27.fst) (.ret (.imm 0#32, ()))
                             (vgDerivSrcsLoopExpr memBase (BitVec.ofNat 64 baseOff)
                               (memBase + BitVec.ofNat 64 roOff)
                               (memBase + BitVec.ofNat 64 soOff)
                               (memBase + BitVec.ofNat 64 tqOff)
                               (BitVec.ofNat 64 tqCap) h.mark (BitVec.ofNat 64 nb)
                               p.snd.fst p_10.fst p_7.fst
                               fun p_par p_tcnt =>
                                 .let_ (mkOp (.cmp .ne i32 .bool rfl)
                                     (.var p_par, .var p_14.fst, ())) fun p_74 =>
                                 .jnz (.var p_74.fst)
                                   (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
                                     (.var h.mark, .var (memBase + BitVec.ofNat 64 tqOff),
                                       .var p_tcnt, ())
                                     fun (_ : Tup Val []) => .ret (.imm 0#32, ()))
                                   (.let_ (mkOp (.add i64) (.var p.snd.fst, .imm 12#64, ()))
                                      fun p_75 =>
                                    .let_ (mkOp (.zext 32 64) (.var p_10.fst, ())) fun p_76 =>
                                    .let_ (mkOp (.mul i64) (.var p_76.fst, .imm 4#64, ()))
                                      fun p_77 =>
                                    .let_ (mkOp (.add i64) (.var p_75.fst, .var p_77.fst, ()))
                                      fun p_78 =>
                                    vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff)
                                      h.mark p_tcnt p_78.fst p_12.fst h.values h.cur_vars
                                      (vgDerivCheckZeroLoopExpr
                                        (memBase + BitVec.ofNat 64 tqOff) h.mark p_tcnt
                                        (.let_ (mkOp (.zext 32 64) (.var p_7.fst, ())) fun p_ov =>
                                         .let_ (mkOp (.add i64)
                                             (.var (memBase + BitVec.ofNat 64 roOff),
                                               .var p_ov.fst, ())) fun p_ad =>
                                         .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_82 =>
                                         .store (t := i8) (.var p_82.fst) (.var p_ad.fst)
                                           (.group (fun _Js_4 =>
                                              .cons (fun (p_u : Tup Val [i32]) =>
                                                .let_ (mkOp (.add i64)
                                                    (.var p.snd.fst, .var p_25.fst, ())) fun p_83 =>
                                                .let_ (mkOp (.add i64)
                                                    (.var p.snd.snd.fst, .imm 1#64, ())) fun p_84 =>
                                                .jump Js.fst (.var p_u.fst, .var p_83.fst,
                                                  .var p_84.fst, ())) .nil)
                                            fun Js_4 =>
                                            .let_ (mkOp (.cmp .eq i32 .bool rfl)
                                                (.var p_12.fst, .imm 0#32, ())) fun p_k0 =>
                                            .jnz (.var p_k0.fst)
                                              (.let_ (mkOp (.cmp .eq i32 .bool rfl)
                                                  (.var p_14.fst, .imm 1#32, ())) fun p_r1 =>
                                               .jnz (.var p_r1.fst)
                                                 (.jump Js_4.fst (.imm 1#32, ()))
                                                 (.jump Js_4.fst (.var p.fst, ())))
                                              (.jump Js_4.fst (.var p.fst, ()))))))))))))))
        (.let_ (mkOp (.cmp .ne i64 .bool rfl)
             (.var p.snd.fst, .var (BitVec.ofNat 64 outEnd), ())) fun p_2 =>
         .jnz (.var p_2.fst) (.ret (.imm 0#32, ()))
           (.group (fun _Js => .cons (fun (p : Tup Val [i32]) => .ret (.var p.fst, ())) .nil)
              fun Js =>
            .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p.fst, .imm 0#32, ())) fun p =>
            .jnz (.var p.fst) (.jump Js.fst (.imm 2#32, ())) (.jump Js.fst (.imm 1#32, ())))))
      .nil)
    fun Js => .jump Js.fst (.imm 0#32, .var (BitVec.ofNat 64 stepsOff), .imm 0#64, ())

private theorem vg_deriv_outer_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 : List UInt8}
    {memBase : BitVec 64} {nb ns outEnd baseOff stepsOff roOff soOff tqOff tqCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlt : wmem0.length < 2 ^ 32)
    (hhdr_le : stepsOff ≤ outEnd)
    (hout_le_so : outEnd ≤ soOff)
    (houtRo : outEnd ≤ roOff)
    (hroSo : roOff + nb + ns ≤ soOff)
    (hsoTq : soOff + 4 * ns ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hBaseOut : baseOff + 32 * nb ≤ outEnd)
    (hns64 : ns < 2 ^ 64)
    (hout64 : outEnd < 2 ^ 64)
    (hBaseRow : ∀ b < nb, (rdU8 wmem0 (roOff + b)).toNat = 1 →
      1 ≤ baseRecK wmem0 baseOff b ∧ baseRecK wmem0 baseOff b ≤ 5 ∧
      (baseRecRhs wmem0 baseOff b).toNat ≤ 1 ∧
      (∀ v ∈ baseRecVars wmem0 baseOff b, v < h.cur_vars.toNat) ∧
      XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem0 baseOff b)
        (baseRecRhs wmem0 baseOff b == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m)
    (hPost : ∀ (res : BitVec 32) (wmem' : List UInt8) (m' : Mem 64),
      wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
      (res ≠ 0#32 →
        XorRowPoolInv wmem' baseOff roOff soOff outEnd h.cur_vars.toNat nb ns F_cur ∧
        (res = 2#32 → ∃ st < ns,
          let sc := (rdU32At wmem' (soOff + 4 * st)).toNat
          derivStepOutK wmem' sc = 0 ∧ derivStepRhs wmem' sc = 1#8 ∧
          (cnfOfClauses F_cur).Unsat)) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X
      (vgDerivOuterLoopExpr memBase baseOff stepsOff outEnd roOff soOff tqOff tqCap nb ns h)
      m := by
  have hfail0 : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m' :=
    fun wmem' m' hw' hp' hm' =>
      hPost 0#32 wmem' m' hw' hp' (Or.inl rfl) (fun hne => absurd rfl hne) hm'
  let St : Type := { p : Nat × BitVec 32 × Nat × List UInt8 //
    p.1 ≤ ns ∧ (p.2.1 = 0#32 ∨ p.2.1 = 1#32) ∧
    stepsOff ≤ p.2.2.1 ∧ p.2.2.1 ≤ outEnd ∧ p.2.2.2.length = wmem0.length ∧
    (∀ i < roOff + nb, p.2.2.2[i]? = wmem0[i]?) ∧
    XorRowPoolInv p.2.2.2 baseOff roOff soOff outEnd h.cur_vars.toNat nb p.1 F_cur ∧
    (p.2.1 = 1#32 → ∃ s0 < p.1,
      let sc0 := (rdU32At p.2.2.2 (soOff + 4 * s0)).toNat
      derivStepOutK p.2.2.2 sc0 = 0 ∧ derivStepRhs p.2.2.2 sc0 = 1#8 ∧
        (cnfOfClauses F_cur).Unsat) }
  unfold vgDerivOuterLoopExpr
  refine wp_while_state (α := St)
    (fun st => (st.1.2.1, BitVec.ofNat 64 st.1.2.2.1, BitVec.ofNat 64 st.1.1, ()))
    (fun st => ns - st.1.1)
    (fun st m' => (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase st.1.2.2.2 ⋆ R) m') ?_ ?_
  · intro Js hJ
    sym =>
      fsteps_nogrp
      ftactic =>
        have hPool0 : XorRowPoolInv wmem0 baseOff roOff soOff outEnd h.cur_vars.toNat nb 0 F_cur :=
          ⟨hBaseRow, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
        exact hJ ⟨(0, 0#32, stepsOff, wmem0), Nat.zero_le _, Or.inl rfl,
          Nat.le_refl _, hhdr_le, rfl, fun _ _ => rfl, hPool0, fun h0 => by cases h0⟩
          m (sep_cast hm (by ac_rfl))
  · rintro Js ⟨⟨st, proven, scOff, wmemCur⟩,
        hstLe, hProv, hscGe, hscLe, hwLen, hPres0, hPoolCur, hProvU⟩ m' hm' ih
    rw [Blocks.get_here]; dsimp only
    dsimp only at hstLe hProv hscGe hscLe hwLen hPres0 hPoolCur hProvU hm'
    have hst64 : st < 2 ^ 64 := by omega
    have hw_lt64' : wmemCur.length ≤ 2 ^ 64 := by omega
    sym =>
      fsteps_nogrp
      · ftactic =>
          exact hPost 0#32 wmemCur m' hwLen hPres0 (Or.inl rfl)
            (fun hne => absurd rfl hne) hm'
      · ftactic =>
          have hstLt : st < ns := by
            have hlt_bv : st % 2 ^ 64 < ns % 2 ^ 64 := by assumption
            rw [Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hns64] at hlt_bv
            exact hlt_bv
          have hsc12 : scOff + 12 ≤ outEnd := by
            have hsc12_64 : scOff + 12 < 2 ^ 64 := by omega
            rw [Nat.mod_eq_of_lt hsc12_64, Nat.mod_eq_of_lt hout64] at hc
            omega
          have hso_addr_eq : memBase + BitVec.ofNat 64 soOff +
              BitVec.ofNat 64 st * 4#64 = memBase + BitVec.ofNat 64 (soOff + 4 * st) := by
            rw [BitVec.add_assoc, bv64_mul4_lit, bv64_add_nat_eq,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * st < 2 ^ 64)]
          have hso_fit : soOff + 4 * st + 4 ≤ wmemCur.length := by rw [hwLen]; omega
          obtain ⟨hst_ok, hmSt, hw1Len, hw1Pre, hw1Post, hsoAt1⟩ :=
            store_bytes_u32_deriv (base := memBase) (bs := wmemCur)
              (off := soOff + 4 * st) (R := SearchPrepMem hp h ext vs ⋆ R)
              (BitVec.truncate 32 (BitVec.ofNat 64 scOff))
              hso_fit hw_lt64'
              (by unfold SearchPrepMem FullHdr.At; exact sep_cast hm' (by ac_rfl))
          rw [hso_addr_eq, wp_store]
          refine ⟨hst_ok, ?_⟩
          let v32 := BitVec.truncate 32 (BitVec.ofNat 64 scOff)
          let wmem1 := List.take (soOff + 4 * st) wmemCur ++
            [UInt8.ofNat (v32.toNat % 256), UInt8.ofNat (v32.toNat >>> 8 % 256),
             UInt8.ofNat (v32.toNat >>> 16 % 256), UInt8.ofNat (v32.toNat >>> 24 % 256)] ++
            List.drop (soOff + 4 * st + 4) wmemCur
          let m1 := storeMem m' i32 (memBase + BitVec.ofNat 64 (soOff + 4 * st)) v32
          have hw1Len0 : wmem1.length = wmem0.length := hw1Len.trans hwLen
          have hw1_lt64 : wmem1.length < 2 ^ 64 := by omega
          have hsc12_wmem : scOff + 12 ≤ wmem1.length := by
            rw [hw1Len0, ← hwLen]; exact Nat.le_trans hsc12 (Nat.le_trans hout_le_so (by omega))
          have hw1Pres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]? := fun i hi =>
            (hw1Pre i (by omega)).trans (hPres0 i hi)
          have hsoAt1_nat : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff := by
            have hsc_lt32 : scOff < 2 ^ 32 := by omega
            rw [hsoAt1]
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : scOff < 2 ^ 64), Nat.mod_eq_of_lt hsc_lt32]
          have hPool1 : XorRowPoolInv wmem1 baseOff roOff soOff outEnd
              h.cur_vars.toNat nb st F_cur :=
            xorRowPoolInv_congr hPoolCur hBaseOut houtRo
              (fun i hi => hw1Pre i (by omega))
              (fun s0 hs0 k hk => hw1Pre _ (by omega))
          have hProvU1 : proven = 1#32 → ∃ s0 < st,
              let sc0 := (rdU32At wmem1 (soOff + 4 * s0)).toNat
              derivStepOutK wmem1 sc0 = 0 ∧ derivStepRhs wmem1 sc0 = 1#8 ∧
                (cnfOfClauses F_cur).Unsat := by
            intro hpr
            rcases hProvU hpr with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
            have hso0 : (rdU32At wmem1 (soOff + 4 * s0)).toNat =
                (rdU32At wmemCur (soOff + 4 * s0)).toNat := by
              rw [rdU32At_congr fun k hk => hw1Pre _ (by omega)]
            have hsc0_end : (rdU32At wmemCur (soOff + 4 * s0)).toNat + 12 +
                4 * ((rdU16At wmemCur ((rdU32At wmemCur (soOff + 4 * s0)).toNat + 4)).toNat +
                  derivStepOutK wmemCur (rdU32At wmemCur (soOff + 4 * s0)).toNat) ≤ outEnd :=
              (hPoolCur.2 s0 hs0).2.2.2.2.2.1
            refine ⟨s0, hs0, ?_, ?_, hunsat⟩
            · dsimp only [derivStepOutK] at hok0 ⊢
              rw [hso0, rdU8_congr (hw1Pre _ (by omega))]; exact hok0
            · dsimp only [derivStepRhs] at hrhs0 ⊢
              rw [hso0, rdU8_congr (hw1Pre _ (by omega))]; exact hrhs0
          have hm1 : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 :=
            sep_cast hmSt (by dsimp only [wmem1]; ac_rfl)
          have hfail1 := hfail0
          sym =>
            fsteps_nogrp
            ftactic =>
              c0_hcall hRd32
              refine ⟨wmem1, SearchPrepMem hp h ext vs ⋆ R,
                by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
                hw1_lt64, by unfold SearchPrepMem FullHdr.At; exact sep_cast hm1 (by ac_rfl),
                ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [bv64_add_base_eq, show (4#64 : BitVec 64).toNat = 4 from rfl]
                  have hld_nsrcs := load_wmem_u16_at (memBase := memBase) (wmem := wmem1)
                    (off := scOff + 4) (R := SearchPrepMem hp h ext vs ⋆ R)
                    (by omega) hw1_lt64 rfl
                    (by unfold SearchPrepMem FullHdr.At; exact sep_cast hm1 (by ac_rfl))
                  rw [wp_load]
                  refine ⟨BitVec.ofNat 16 (rdU16At wmem1 (scOff + 4)).toNat, hld_nsrcs, ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rw [bv64_add_nat_eq, show (6#64 : BitVec 64).toNat = 6 from rfl]
                      c0_hcall hRd8
                      refine ⟨wmem1, SearchPrepMem hp h ext vs ⋆ R,
                        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
                        hw1_lt64,
                        by unfold SearchPrepMem FullHdr.At; exact sep_cast hm1 (by ac_rfl), ?_⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rw [bv64_add_nat_eq, show (7#64 : BitVec 64).toNat = 7 from rfl]
                          c0_hcall hRd8
                          refine ⟨wmem1, SearchPrepMem hp h ext vs ⋆ R,
                            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
                            hw1_lt64,
                            by unfold SearchPrepMem FullHdr.At; exact sep_cast hm1 (by ac_rfl),
                            ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1
                            · ftactic => exact hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1
                            · ftactic => exact hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1
                            · ftactic => exact hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1
                            · ftactic => exact hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1
                            · ftactic =>
                                rename_i _ hIdC hNsC hOkC hRhsC
                                have hsc_bv : (BitVec.ofNat 64 scOff).toNat = scOff :=
                                  Nat.mod_eq_of_lt (by omega)
                                have hsc6_bv : (BitVec.ofNat 64 (scOff + 6)).toNat =
                                    scOff + 6 := Nat.mod_eq_of_lt (by omega)
                                have hsc7_bv : (BitVec.ofNat 64 (scOff + 7)).toNat =
                                    scOff + 7 := Nat.mod_eq_of_lt (by omega)
                                have hsc_m : scOff % 2 ^ 64 = scOff :=
                                  Nat.mod_eq_of_lt (by omega)
                                have hsc6_m : (scOff + 6) % 2 ^ 64 = scOff + 6 :=
                                  Nat.mod_eq_of_lt (by omega)
                                have hsc7_m : (scOff + 7) % 2 ^ 64 = scOff + 7 :=
                                  Nat.mod_eq_of_lt (by omega)
                                rw [hsc_bv, hsc6_bv, hsc7_bv, rdU16At_ofNat16_setWidth]
                                rw [hsc_m] at hIdC
                                rw [rdU16At_ofNat16_setWidth] at hNsC
                                rw [hsc6_m] at hOkC
                                rw [hsc7_m] at hRhsC
                                have hIdEq : (rdU32At wmem1 scOff).toNat = nb + st := by
                                  have h1 := congrArg BitVec.toNat hIdC
                                  have hr_lt64 : (rdU32At wmem1 scOff).toNat < 2 ^ 64 :=
                                    Nat.lt_trans (rdU32At _ _).isLt (by decide)
                                  simp only [BitVec.toNat_setWidth, BitVec.toNat_add,
                                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr_lt64,
                                    Nat.mod_eq_of_lt (by omega : nb < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : st < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : nb + st < 2 ^ 64)] at h1
                                  exact h1
                                let nSrcs := (rdU16At wmem1 (scOff + 4)).toNat
                                have hnSrcs1 : 1 ≤ nSrcs := by
                                  exact Nat.pos_of_ne_zero fun hz =>
                                    hNsC (BitVec.eq_of_toNat_eq (by simpa [nSrcs] using hz))
                                let outK := derivStepOutK wmem1 scOff
                                have hok8 : (rdU8 wmem1 (scOff + 6)).toNat < 256 :=
                                  (rdU8 _ _).toBitVec.isLt
                                have houtKLe : outK ≤ 8 := by
                                  have hok_lt32 : (rdU8 wmem1 (scOff + 6)).toNat < 2 ^ 32 :=
                                    Nat.lt_trans hok8 (by decide)
                                  rw [Nat.mod_eq_of_lt hok_lt32,
                                    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 32)] at hOkC
                                  dsimp only [outK, derivStepOutK]; omega
                                let rhs8 := derivStepRhs wmem1 scOff
                                have hrhsLe : rhs8.toNat ≤ 1 := by
                                  have hr8 : (rdU8 wmem1 (scOff + 7)).toNat < 256 :=
                                    (rdU8 _ _).toBitVec.isLt
                                  have hr_lt32 : (rdU8 wmem1 (scOff + 7)).toNat < 2 ^ 32 :=
                                    Nat.lt_trans hr8 (by decide)
                                  rw [Nat.mod_eq_of_lt hr_lt32,
                                    Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32)] at hRhsC
                                  dsimp only [rhs8, derivStepRhs]
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr8]
                                  omega
                                have hnSrcs16 := rdU16At_lt16 wmem1 (scOff + 4)
                                have hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd := by
                                  rw [Nat.mod_eq_of_lt hnSrcs16] at hc
                                  dsimp only [nSrcs, outK, derivStepOutK]; omega
                                have hstepSz_eq : 12#64 +
                                    ((BitVec.ofNat 32 nSrcs).setWidth 64 +
                                      (BitVec.ofNat 32 outK).setWidth 64) * 4#64 =
                                    BitVec.ofNat 64 (12 + 4 * (nSrcs + outK)) := by
                                  have hns_lt32 : nSrcs < 2 ^ 32 :=
                                    Nat.lt_trans hnSrcs16 (by decide)
                                  have hok_lt32 : outK < 2 ^ 32 := by omega
                                  apply BitVec.eq_of_toNat_eq
                                  simp only [BitVec.toNat_add, BitVec.toNat_mul,
                                    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                  rw [Nat.mod_eq_of_lt hns_lt32,
                                    Nat.mod_eq_of_lt (by omega : nSrcs < 2 ^ 64),
                                    Nat.mod_eq_of_lt hok_lt32,
                                    Nat.mod_eq_of_lt (by omega : outK < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : nSrcs + outK < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : (nSrcs + outK) * 4 < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by decide : 12 < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : 12 + (nSrcs + outK) * 4 < 2 ^ 64),
                                    Nat.mod_eq_of_lt (by omega : 12 + 4 * (nSrcs + outK) < 2 ^ 64)]
                                  omega
                                have hId_bv : rdU32At wmem1 scOff =
                                    BitVec.ofNat 32 (nb + st) := by
                                  apply BitVec.eq_of_toNat_eq
                                  have hlt32 : nb + st < 2 ^ 32 := by
                                    rw [← hIdEq]; exact (rdU32At wmem1 scOff).isLt
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hIdEq]
                                have hnSrcs_bv : rdU16At wmem1 (scOff + 4) =
                                    BitVec.ofNat 32 nSrcs := by
                                  apply BitVec.eq_of_toNat_eq
                                  rw [BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (Nat.lt_trans hnSrcs16 (by decide))]
                                have houtK_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 6)).toNat =
                                    BitVec.ofNat 32 outK := rfl
                                have hrhs_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 7)).toNat =
                                    rhs8.setWidth 32 := by
                                  dsimp only [rhs8, derivStepRhs]
                                  exact bv32_ofNat_u8 (rdU8 wmem1 (scOff + 7)).toNat_lt
                                rw [hId_bv, hnSrcs_bv, houtK_bv, hrhs_bv, hstepSz_eq]
                                have hcurVars_bv : h.cur_vars = BitVec.ofNat 64 h.cur_vars.toNat :=
                                  (bv64_ofNat_toNat_id h.cur_vars).symm
                                refine hcurVars_bv ▸ ?_
                                exact vg_deriv_outer_tail_wp hRd32 hRd8 hClr hx hw1Len0 hwlt
                                  hw1Pres0 hPool1 hsoAt1_nat hBaseRow hBaseOut houtRo
                                  (by omega) (by omega) htqFit hstLt hIdEq hnSrcs1 rfl houtKLe
                                  rfl hrhsLe rfl hscEnd hProv hProvU1 hm1 hfail1
                                  (fun proven' wmemNext mNext hpx hwNextLen hwNextPres0
                                      hPoolNext hpU hmNext =>
                                    ih ⟨(st + 1, proven', scOff +
                                          (12 + 4 * (nSrcs + outK)), wmemNext),
                                        by omega, hpx,
                                        Nat.le_trans hscGe (Nat.le_add_right _ _),
                                        by rw [← Nat.add_assoc]; exact hscEnd,
                                        hwNextLen, hwNextPres0, hPoolNext, hpU⟩
                                      mNext (by dsimp only; omega) hmNext)
      · ftactic =>
          exact hPost 0#32 wmemCur m' hwLen hPres0 (Or.inl rfl)
            (fun hne0 => absurd rfl hne0) hm'
      · ftactic =>
          have hstGe : ns ≤ st := by
            have hge : ¬ st % 2 ^ 64 < ns % 2 ^ 64 := by assumption
            rw [Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hns64] at hge
            omega
          have hstEq : st = ns := Nat.le_antisymm hstLe hstGe
          subst hstEq
          refine wp_join_group (fun xs m_ => m_ = m' ∧
              (xs.fst = 1#32 ∨ xs.fst = 2#32) ∧
              (xs.fst = 2#32 → proven ≠ 0#32)) ?_ fun JsRet hJsRet => ?_
          · rintro _ xs m_ ⟨hmEq, h12, h2⟩
            subst m_
            sym =>
              fsteps_nogrp
              ftactic =>
                have hres : xs.fst = 0#32 ∨ xs.fst = 1#32 ∨ xs.fst = 2#32 := by
                  rcases h12 with h | h <;> simp [h]
                refine hPost xs.fst wmemCur m' hwLen hPres0 hres ?_ hm'
                intro _
                refine ⟨hPoolCur, fun h2eq => ?_⟩
                have hprNe : proven ≠ 0#32 := h2 h2eq
                have hpr1 : proven = 1#32 := by
                  rcases hProv with h0 | h1
                  · exact absurd h0 hprNe
                  · exact h1
                exact hProvU hpr1
          · sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, Or.inr rfl, fun _ => hc⟩
              · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩

public theorem vg_check_deriv_steps_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    (a : Tup Val [i64, i64, i64, i64]) (m : Mem 64)
    (Q : Post [i32]) (X : XPost) (hPre : vgCheckDerivStepsSpec a m Q X) :
    Func.wp Γ Part2.vg_check_deriv_steps_body a m Q X := by
  rcases a with ⟨hp, memBase, memBytes, outOff, ⟨⟩⟩
  rcases hPre with ⟨F0, F_cur, h, ext, vs, wmem0, R, hx, hwlt, hLay, hBaseRow, hm, hPost⟩
  let outLen := vxgOutLen wmem0 outOff.toNat
  let nb := vxgNBase wmem0 outOff.toNat
  let nc := vxgNCev wmem0 outOff.toNat
  let nbev := vxgNBev wmem0 outOff.toNat
  let ns := vxgNSteps wmem0 outOff.toNat
  let outEnd := outOff.toNat + outLen
  let baseOff := vxgBaseOff outOff.toNat
  let stepsOff := vxgStepsOff outOff.toNat nb nc nbev
  let scBase := vxgScBase outOff.toNat outLen
  let roSz := vxgRowOkSz nb ns
  let roOff := vxgRowOkOff outOff.toNat outLen nb
  let soOff := vxgStepOffOff outOff.toNat outLen nb ns
  let tqOff := vxgTqOff outOff.toNat outLen nb ns
  let tqCap := (memBytes.toNat - tqOff) / 4
  have hw0_len := hLay.wmem_len
  have hbytes_le := hLay.bytes_le_cap
  have hbytes_lt32 := hLay.bytes_lt32
  have houtLen_ge32 := hLay.outLen_ge32
  have hout_in := hLay.out_in_bytes
  have hhdr_le := hLay.hdr_le_out
  have hsc_in := hLay.sc_in_bytes
  have hw_lt64 : wmem0.length < 2 ^ 64 := by omega
  have hro_le_tq : roOff + roSz ≤ tqOff := by
    dsimp only [tqOff, vxgTqOff, soOff, vxgStepOffOff]; omega
  have hnb_ns_le : nb + ns ≤ roSz := by dsimp only [roSz, vxgRowOkSz]; omega
  have houtEnd_le_sc : outEnd ≤ scBase := by dsimp only [scBase, vxgScBase]; omega
  have houtRo : outEnd ≤ roOff := by
    dsimp only [roOff, vxgRowOkOff, scBase, vxgScBase]; omega
  have hout_le_so : outEnd ≤ soOff := by
    dsimp only [soOff, vxgStepOffOff, roOff, vxgRowOkOff, scBase, vxgScBase]; omega
  have hroSo : roOff + nb + ns ≤ soOff := by
    dsimp only [soOff, vxgStepOffOff, roSz, vxgRowOkSz]; omega
  have hBaseOut : baseOff + 32 * nb ≤ outEnd := by
    have : vxgBaseOff outOff.toNat + 32 * nb ≤ vxgStepsOff outOff.toNat nb nc nbev := by
      dsimp only [vxgBaseOff, vxgStepsOff]; omega
    exact Nat.le_trans this hhdr_le
  have htq_le : tqOff + 64 ≤ memBytes.toNat := hsc_in
  have htqFit : tqOff + 4 * tqCap ≤ wmem0.length := by dsimp only [tqCap]; omega
  have hout32_fit : outOff.toNat + 32 ≤ wmem0.length := by
    have h1 : outOff.toNat + 32 ≤ outOff.toNat + vxgOutLen wmem0 outOff.toNat :=
      Nat.add_le_add_left houtLen_ge32 _
    exact Nat.le_trans h1 (Nat.le_trans hout_in hbytes_le)
  have hfit (k : Nat) (hk : k + 4 ≤ 32) : outOff.toNat + k + 4 ≤ wmem0.length :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hk _) hout32_fit
  unfold Func.wp Part2.vg_check_deriv_steps_body
  have houtOff_eq : outOff = BitVec.ofNat 64 outOff.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hr8 : (outOff + 8).toNat = outOff.toNat + 8 := bv64_add_nat outOff 8 (by omega)
  have hr12 : (outOff + 12).toNat = outOff.toNat + 12 := bv64_add_nat outOff 12 (by omega)
  have hr16 : (outOff + 16).toNat = outOff.toNat + 16 := bv64_add_nat outOff 16 (by omega)
  have hr20 : (outOff + 20).toNat = outOff.toNat + 20 := bv64_add_nat outOff 20 (by omega)
  have hr24 : (outOff + 24).toNat = outOff.toNat + 24 := bv64_add_nat outOff 24 (by omega)
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hRd32
      refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R,
        by rw [hr8]; exact hfit 8 (by decide),
        hw_lt64, by unfold SearchPrepMem FullHdr.At; exact sep_cast hm (by ac_rfl), ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          c0_hcall hRd32
          refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R,
            by rw [hr12]; exact hfit 12 (by decide),
            hw_lt64, by unfold SearchPrepMem FullHdr.At; exact sep_cast hm (by ac_rfl), ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              c0_hcall hRd32
              refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R,
                by rw [hr16]; exact hfit 16 (by decide),
                hw_lt64, by unfold SearchPrepMem FullHdr.At; exact sep_cast hm (by ac_rfl), ?_⟩
              sym =>
                fsteps_nogrp
                ftactic =>
                  c0_hcall hRd32
                  refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R,
                    by rw [hr20]; exact hfit 20 (by decide),
                    hw_lt64, by unfold SearchPrepMem FullHdr.At; exact sep_cast hm (by ac_rfl), ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      c0_hcall hRd32
                      refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ R,
                        by rw [hr24]; exact hfit 24 (by decide),
                        hw_lt64,
                        by unfold SearchPrepMem FullHdr.At; exact sep_cast hm (by ac_rfl), ?_⟩
                      have hz32 {off val : Nat}
                          (hv : (rdU32At wmem0 (outOff.toNat + off)).toNat = val) :
                          (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 =
                            BitVec.ofNat 64 val := by
                        apply BitVec.eq_of_toNat_eq; simp [hv]
                      have hsteps_bv : BitVec.ofNat 64 outOff.toNat + 32 +
                          BitVec.ofNat 64 nb * 32 + BitVec.ofNat 64 nc * 12 +
                          BitVec.ofNat 64 nbev * 16 = BitVec.ofNat 64 stepsOff := by
                        apply BitVec.eq_of_toNat_eq
                        simp [stepsOff, vxgStepsOff,
                          BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm]
                      have houtEnd_bv : BitVec.ofNat 64 outOff.toNat + BitVec.ofNat 64 outLen =
                          BitVec.ofNat 64 outEnd := by
                        apply BitVec.eq_of_toNat_eq
                        simp [outEnd, BitVec.toNat_add, BitVec.toNat_ofNat]
                      have hsc_bv : BitVec.ofNat 64 outEnd + 15 &&& ~~~15 =
                          BitVec.ofNat 64 scBase := by
                        simpa [scBase, vxgScBase, outLen, outEnd] using
                          bv64_align_up_pow2 (n := outEnd) (k := 4) (by decide) (by omega)
                      have hroSz_bv :
                          (BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3) &&& ~~~3 =
                          BitVec.ofNat 64 roSz := by
                        have hnb_lt : nb < 2 ^ 32 := (rdU32At _ _).isLt
                        have hns_lt : ns < 2 ^ 32 := (rdU32At _ _).isLt
                        rw [bv64_add_nat_eq, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : ns < 2 ^ 64)]
                        simpa [roSz, vxgRowOkSz] using
                          bv64_align_up_pow2 (n := nb + ns) (k := 2) (by decide) (by omega)
                      have hroAddr_bv :
                          memBase + BitVec.ofNat 64 scBase + BitVec.ofNat 64 nb * 4 =
                          memBase + BitVec.ofNat 64 roOff := by
                        rw [BitVec.add_assoc, show BitVec.ofNat 64 nb * (4 : BitVec 64) =
                            BitVec.ofNat 64 (4 * nb) from by
                          apply BitVec.eq_of_toNat_eq
                          simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm],
                          bv64_add_nat_eq, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : 4 * nb < 2 ^ 64)]
                        rfl
                      have hsoAddr_bv :
                          memBase + BitVec.ofNat 64 roOff + BitVec.ofNat 64 roSz =
                          memBase + BitVec.ofNat 64 soOff := by
                        rw [bv64_add_base_eq, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by dsimp only [roSz, vxgRowOkSz]; omega)]
                        rfl
                      have htqAddr_bv :
                          memBase + BitVec.ofNat 64 soOff + BitVec.ofNat 64 ns * 4 =
                          memBase + BitVec.ofNat 64 tqOff := by
                        rw [BitVec.add_assoc, show BitVec.ofNat 64 ns * (4 : BitVec 64) =
                            BitVec.ofNat 64 (4 * ns) from by
                          apply BitVec.eq_of_toNat_eq
                          simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm],
                          bv64_add_nat_eq, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (by omega : 4 * ns < 2 ^ 64)]
                        rfl
                      have hbaseOff_bv :
                          BitVec.ofNat 64 outOff.toNat + (32 : BitVec 64) =
                          BitVec.ofNat 64 baseOff := by
                        rw [bv64_add_nat_eq]; rfl
                      have htqCap_bv :
                          ((memBase + memBytes) - (memBase + BitVec.ofNat 64 tqOff)) >>>
                            (2 : Nat) = BitVec.ofNat 64 tqCap := by
                        simpa using bv64_sub_shr2_eq (memBase := memBase) (memBytes := memBytes)
                          (off := tqOff) (by omega)
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rw [hr8, hr12, hr16, hr20, hr24,
                            hz32 (rfl : _ = nb), hz32 (rfl : _ = nc), hz32 (rfl : _ = nbev),
                            hz32 (rfl : _ = ns), hz32 (rfl : _ = outLen), houtOff_eq,
                            hsteps_bv, houtEnd_bv, hbaseOff_bv, hsc_bv, hroSz_bv, hroAddr_bv,
                            hsoAddr_bv, htqAddr_bv, htqCap_bv]
                          exact vg_deriv_outer_loop_wp hRd32 hRd8 hClr hx hwlt hhdr_le hout_le_so
                            houtRo hroSo (by dsimp only [tqOff, vxgTqOff]; omega) htqFit
                            hBaseOut (by omega) (by omega) hBaseRow
                            (by unfold SearchPrepMem FullHdr.At
                                exact sep_cast hm (by ac_rfl))
                            hPost

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
