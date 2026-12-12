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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.BytesUnaligned
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Proof of `vg_check_deriv_steps` (`Vibesat.Proofs.XorGaussWasm.vg_check_deriv_steps`)

Verifies all `nSteps` GF(2) derivation steps in Wasm linear memory using FrameCalc V2 and the
inner loop / source-aggregation lemmas from `DerivLoops` and `DerivSrcs`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

private theorem deriv_load_u16_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase addr : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i16 → Expr Val Cont rs}
    (hoff : off + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 16 (rdU16At wmem off).toNat)) m) :
    wp Γ Q X (.load i16 (.var addr) k) m := by
  have hm' : (wasmMemBytes memBase wmem ⋆ (SearchPrepMem hp h ext vs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  rw [wp_load]
  exact ⟨_, load_wmem_u16_at hoff hw64 haddr hm', hk⟩

private theorem deriv_store_u32_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase addr : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {bs : List UInt8} {off : Nat} (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hlen : off + 4 ≤ bs.length) (hcap : bs.length ≤ 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase bs ⋆ R) m)
    (hk : let bs' := wrU32Bytes bs off v
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase bs' ⋆ R) (storeMem m i32 addr v) →
      wp Γ Q X k (storeMem m i32 addr v)) :
    wp Γ Q X (.store (t := i32) (.var v) (.var addr) k) m := by
  subst haddr
  have hm1 : (wasmMemBytes memBase bs ⋆ (SearchPrepMem hp h ext vs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_bytes_u32 (base := memBase) (bs := bs) (off := off) v hlen hcap hm1
  have hwr : List.take off bs ++
      [UInt8.ofBitVec (BitVec.setWidth 8 v), UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))] ++
      List.drop (off + 4) bs = wrU32Bytes bs off v := rfl
  rw [hwr] at hm'
  rw [wp_store]
  exact ⟨hok, hk (sep_cast hm' (by ac_rfl))⟩

private theorem deriv_store_u8_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase addr : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {bs : List UInt8} {off : Nat} (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hoff : off < bs.length) (h64 : off < 2 ^ 64) (hcap : bs.length ≤ 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase bs ⋆ R) m)
    (hk : (SearchPrepMem hp h ext vs ⋆
        wasmMemBytes memBase (bs.set off (UInt8.ofBitVec v)) ⋆ R)
        (storeMem m i8 addr v) →
      wp Γ Q X k (storeMem m i8 addr v)) :
    wp Γ Q X (.store (t := i8) (.var v) (.var addr) k) m := by
  subst haddr
  have h1 : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  have hm1 : (wasmMemBytes memBase bs ⋆ (SearchPrepMem hp h ext vs ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  obtain ⟨hok, hm'⟩ := store_wmem_u8_set v (by rw [h1]; exact hoff) hcap hm1
  rw [h1] at hm'
  rw [wp_store]
  exact ⟨hok, hk (sep_cast hm' (by ac_rfl))⟩

private theorem deriv_lt_of_ult_true {a b : BitVec 64} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem deriv_le_of_ult_false {a b : BitVec 64} (h : ¬ BitVec.ult a b = true) :
    b.toNat ≤ a.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq, Nat.not_lt] using h

private theorem deriv_le_of_ule_false {a b : BitVec 64} (h : ¬ BitVec.ule b a = true) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ule, decide_eq_true_eq, Nat.not_le] using h

private theorem deriv_bv8_eq_of_ne_false {a b : BitVec 8}
    (hc : a.setWidth 32 = b.setWidth 32) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have h2 := congrArg BitVec.toNat hc
  have ha32 : a.toNat < 2 ^ 32 := Nat.lt_trans a.isLt (by decide : 2 ^ 8 < 2 ^ 32)
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans b.isLt (by decide : 2 ^ 8 < 2 ^ 32)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt ha32, Nat.mod_eq_of_lt hb32] at h2
  exact h2

private theorem deriv_bv32_add_toNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hab : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem deriv_bv64_add_mul4_eq (a : Nat) (b : BitVec 32) (ha : a < 2 ^ 64)
    (_hb : b.toNat < 2 ^ 61) (hab : a + 4 * b.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.setWidth 64 b * 4#64).toNat = a + 4 * b.toNat := by
  have hb64 : b.toNat < 2 ^ 64 := Nat.lt_trans b.isLt (by decide : 2 ^ 32 < 2 ^ 64)
  have h4b : 4 * b.toNat < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, show (4 : Nat) % 2 ^ 64 = 4 from rfl,
    Nat.mod_eq_of_lt hb64, Nat.mul_comm b.toNat 4,
    Nat.mod_eq_of_lt h4b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hab]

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
          .let_ (Op.mk (.cmp .ne i32 .bool rfl)
              (.var p_par, .var (rhs8.setWidth 32), ())) fun p_74 =>
          .jnz (.var p_74.fst)
            (.call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
              (.var h.mark, .var (memBase + BitVec.ofNat 64 tqOff), .var p_tcnt, ())
              fun (_ : Tup Val []) => .ret (.imm 0#32, ()))
            (.let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 scOff), .imm 12#64, ())) fun p_75 =>
             .let_ (Op.mk (.zext 32 64) (.var (BitVec.ofNat 32 nSrcs), ())) fun p_76 =>
             .let_ (Op.mk (.mul i64) (.var p_76.fst, .imm 4#64, ())) fun p_77 =>
             .let_ (Op.mk (.add i64) (.var p_75.fst, .var p_77.fst, ())) fun p_78 =>
             vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark p_tcnt
               p_78.fst (BitVec.ofNat 32 outK) h.values (BitVec.ofNat 64 h.cur_vars.toNat)
               (vgDerivCheckZeroLoopExpr (memBase + BitVec.ofNat 64 tqOff) h.mark p_tcnt
                 (.let_ (Op.mk (.zext 32 64) (.var (BitVec.ofNat 32 (nb + st)), ())) fun p =>
                  .let_ (Op.mk (.add i64)
                      (.var (memBase + BitVec.ofNat 64 roOff), .var p.fst, ())) fun p =>
                  .let_ (Op.mk (.trunc 32 8) (.imm 1#32, ())) fun p_82 =>
                  .store (t := i8) (.var p_82.fst) (.var p.fst)
                    (.group (fun _Js_4 =>
                       .cons (fun (p : Tup Val [i32]) =>
                         .let_ (Op.mk (.add i64) (.var (BitVec.ofNat 64 scOff),
                             .var (BitVec.ofNat 64 (12 + 4 * (nSrcs + outK))), ())) fun p_83 =>
                         .let_ (Op.mk (.add i64)
                             (.var (BitVec.ofNat 64 st), .imm 1#64, ())) fun p_84 =>
                         .jump Js (.var p.fst, .var p_83.fst, .var p_84.fst, ())) .nil)
                     fun Js_4 =>
                     .let_ (Op.mk (.cmp .eq i32 .bool rfl)
                         (.var (BitVec.ofNat 32 outK), .imm 0#32, ())) fun p =>
                     .jnz (.var p.fst)
                       (.let_ (Op.mk (.cmp .eq i32 .bool rfl)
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
  t_wp_unfold
  refine ⟨fun _ => ?_, fun hc => ?_⟩
  · have htc_w : tqOff + 4 * tcnt ≤ wmemS.length := by
      rw [hwSLen]; have : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe; omega
    have hwSLt : wmemS.length < 2 ^ 32 := by rw [hwSLen]; exact hwlt
    exact vg_clear_marks_deriv_step hClr hx hwSLen hwPres0 hwSLt htc_w hmrkLenS hmrkZeroS
      hmrkTailS htqLtS hmS fun wmem'' m'' hw'' hpres'' hm'' => hFail wmem'' m'' hw'' hpres'' hm''
  · have hpar_eq : parity8 = rhs8 := deriv_bv8_eq_of_ne_false hc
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
    have hovEnd : scOff + 12 + 4 * nSrcs + 4 * (BitVec.ofNat 32 outK).toNat ≤ wmem0.length := by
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
    have hro_in : roOff + (nb + st) < wmemS.length := by rw [hwSLen]; omega
    have hws_lt64 : wmemS.length ≤ 2 ^ 64 := by rw [hwSLen]; omega
    let wmemNext := wmemS.set (roOff + nb + st) (UInt8.ofBitVec (BitVec.truncate 8 1#32))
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
    have hpU_next : proven = 1#32 → ∃ s0 < st + 1,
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
    t_wp_unfold
    rw [hro_addr_eq]
    refine deriv_store_u8_step (BitVec.truncate 8 1#32) hro_in (by omega) hws_lt64 rfl hmZero
      fun hmSt => ?_
    rw [show roOff + (nb + st) = roOff + nb + st from by omega] at hmSt ⊢
    let mNext := storeMem mZero i8 (memBase + BitVec.ofNat 64 (roOff + nb + st))
      (BitVec.truncate 8 1#32)
    refine wp_join_group (fun (xs : Tup Val [i32]) m_ => m_ = mNext ∧
        (xs.fst = 0#32 ∨ xs.fst = 1#32) ∧
        (xs.fst = 1#32 → ∃ s0 < st + 1,
          let sc0 := (rdU32At wmemNext (soOff + 4 * s0)).toNat
          derivStepOutK wmemNext sc0 = 0 ∧ derivStepRhs wmemNext sc0 = 1#8 ∧
            (cnfOfClauses F_cur).Unsat)) ?_ ?_
    · rintro _ ⟨x, ⟨⟩⟩ m_ ⟨rfl, hpx, hpU⟩
      t_wp_unfold
      rw [bv64_add_nat_eq, bv64_add_nat_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 12 + 4 * (nSrcs + outK) < 2 ^ 64),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
      exact hNext x wmemNext mNext hpx hwNextLen hwNextPres0 hPoolNext hpU hmSt
    · intro Js4 hJs4
      t_wp_unfold
      refine ⟨fun hokz => ?_, fun _ => hJs4 (proven, ()) mNext ⟨rfl, hProv, hpU_next⟩⟩
      refine ⟨fun hrhs => ?_, fun _ => hJs4 (proven, ()) mNext ⟨rfl, hProv, hpU_next⟩⟩
      have hok_z : outK = 0 := by
        have h1 := congrArg BitVec.toNat hokz
        simpa [hok_bv] using h1
      have hrhs_1 : rhs8 = 1#8 := by
        have h1 := congrArg BitVec.toNat hrhs
        apply BitVec.eq_of_toNat_eq
        simpa [BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt (by omega : rhs8.toNat < 2 ^ 32)] using h1
      refine hJs4 (1#32, ()) mNext ⟨rfl, Or.inr rfl, fun _ => ⟨st, by omega, ?_, ?_, ?_⟩⟩
      · rw [hsoAt]
        dsimp only [derivStepOutK] at houtKS ⊢
        rw [rdU8_congr (hwNextSet _ (by omega)), houtKS]; exact hok_z
      · rw [hsoAt]
        dsimp only [derivStepRhs] at hrhsS ⊢
        rw [rdU8_congr (hwNextSet _ (by omega)), hrhsS]; exact hrhs_1
      · rw [hok_z, hrhs_1] at hovsSnd
        exact unsat_of_xorVars_nil (by simpa using hovsSnd)

c0_subexpr! vgDerivOuterLoopSub from Part2.vg_check_deriv_steps_body at
  [letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, callSkip 1,
   letSkip 2, callSkip 1, letSkip 2, callSkip 1, letSkip 27,
   loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1]

private noncomputable abbrev vgDerivOuterLoopExpr
    (memBase : BitVec 64) (baseOff stepsOff outEnd roOff soOff tqOff tqCap nb ns : Nat)
    (h : FullHdr) : Expr Val Cont [i32] :=
  vgDerivOuterLoopSub memBase
    (BitVec.ofNat 64 nb) (BitVec.ofNat 64 ns) (BitVec.ofNat 64 outEnd)
    (BitVec.ofNat 64 baseOff) (BitVec.ofNat 64 stepsOff)
    (memBase + BitVec.ofNat 64 roOff) (memBase + BitVec.ofNat 64 soOff)
    (memBase + BitVec.ofNat 64 tqOff) (BitVec.ofNat 64 tqCap)
    h.cur_vars h.values h.mark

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
  let hPool0 : XorRowPoolInv wmem0 baseOff roOff soOff outEnd h.cur_vars.toNat nb 0 F_cur :=
    ⟨hBaseRow, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  let Inv : Tup Val [i32, i64, i64] → Mem 64 → Prop := fun (proven, sc64, st64, ()) m' =>
    ∃ (st scOff : Nat) (wmemCur : List UInt8),
      sc64 = BitVec.ofNat 64 scOff ∧ st64 = BitVec.ofNat 64 st ∧
      st ≤ ns ∧ (proven = 0#32 ∨ proven = 1#32) ∧
      stepsOff ≤ scOff ∧ scOff ≤ outEnd ∧ wmemCur.length = wmem0.length ∧
      (∀ i < roOff + nb, wmemCur[i]? = wmem0[i]?) ∧
      XorRowPoolInv wmemCur baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur ∧
      (proven = 1#32 → ∃ s0 < st,
        let sc0 := (rdU32At wmemCur (soOff + 4 * s0)).toNat
        derivStepOutK wmemCur sc0 = 0 ∧ derivStepRhs wmemCur sc0 = 1#8 ∧
          (cnfOfClauses F_cur).Unsat) ∧
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemCur ⋆ R) m'
  unfold vgDerivOuterLoopExpr
  refine wp_loop_inv Inv (fun (_, _, st64, ()) _ => ns - st64.toNat) ?_ ?_
  · intro _ hJ
    t_wp_unfold
    exact hJ (0#32, BitVec.ofNat 64 stepsOff, 0#64, ()) m
      ⟨0, stepsOff, wmem0, rfl, rfl, Nat.zero_le _, Or.inl rfl, Nat.le_refl _, hhdr_le, rfl,
        fun _ _ => rfl, hPool0, fun h0 => absurd h0 (by decide), hm⟩
  · rintro _ ⟨proven, sc64, st64, ⟨⟩⟩ m' hInv ih
    rcases hInv with ⟨st, scOff, wmemCur, rfl, rfl, hstLe, hProv, hscGe, hscLe, hwLen, hPres0,
      hPoolCur, hProvU, hm'_fold⟩
    have hst64 : st < 2 ^ 64 := by omega
    have hw_lt64' : wmemCur.length ≤ 2 ^ 64 := by omega
    have hst_bv : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt hst64
    peel_blocks
    t_wp_unfold
    refine ⟨fun hst_lt => ?_, fun hst_ge => ?_⟩
    · have hstLt : st < ns := by
        have hlt := deriv_lt_of_ult_true hst_lt
        rw [hst_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hns64] at hlt; exact hlt
      refine ⟨fun _ => hPost 0#32 wmemCur m' hwLen hPres0 (Or.inl rfl)
          (fun hne => absurd rfl hne) hm'_fold, fun hsc_le => ?_⟩
      have hsc12 : scOff + 12 ≤ outEnd := by
        have hle := deriv_le_of_ult_false (by rw [hsc_le]; decide)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (12 : BitVec 64).toNat = 12 from rfl,
          Nat.mod_eq_of_lt (by omega : scOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : scOff + 12 < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout64] at hle
        exact hle
      have hsc12' := hsc12
      have hso_addr_eq : memBase + BitVec.ofNat 64 soOff +
          BitVec.ofNat 64 st * 4 = memBase + BitVec.ofNat 64 (soOff + 4 * st) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hst64, Nat.mul_comm st 4,
          Nat.mod_eq_of_lt (by omega : 4 * st < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : soOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : soOff + 4 * st < 2 ^ 64)]
      have hso_fit : soOff + 4 * st + 4 ≤ wmemCur.length := by rw [hwLen]; omega
      let v32 := BitVec.truncate 32 (BitVec.ofNat 64 scOff)
      let wmem1 := wrU32Bytes wmemCur (soOff + 4 * st) v32
      let m1 := storeMem m' i32 (memBase + BitVec.ofNat 64 (soOff + 4 * st)) v32
      rw [hso_addr_eq]
      refine deriv_store_u32_step v32 hso_fit hw_lt64' rfl hm'_fold fun hm1 => ?_
      change wp Γ Q X _ m1
      have hw1Len : wmem1.length = wmemCur.length := wrU32Bytes_length hso_fit
      have hw1Pre : ∀ i < soOff + 4 * st, wmem1[i]? = wmemCur[i]? := fun i hi =>
        wrU32Bytes_getElem?_ne hso_fit (Or.inl hi)
      have hsoAt1 : rdU32At wmem1 (soOff + 4 * st) = v32 := rdU32At_wrU32Bytes_self hso_fit
      have hw1Len0 : wmem1.length = wmem0.length := hw1Len.trans hwLen
      have hw1_lt64 : wmem1.length < 2 ^ 64 := by omega
      have hsc12_wmem : scOff + 12 ≤ wmem1.length := by
        rw [hw1Len0, ← hwLen]; exact Nat.le_trans hsc12' (Nat.le_trans hout_le_so (by omega))
      have hw1Pres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]? := fun i hi =>
        (hw1Pre i (by omega)).trans (hPres0 i hi)
      have hsoAt1_nat : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff := by
        have hsc_lt32 : scOff < 2 ^ 32 := by omega
        rw [hsoAt1]
        simp only [v32, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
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
      have hfail1 := hfail0
      refine prep_vg_rd32 hRd32
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hw1_lt64 hm1 ?_
      t_wp_unfold
      rw [bv64_add_base_eq, show ((4 : BitVec 64)).toNat = 4 from rfl]
      refine deriv_load_u16_step (off := scOff + 4) (by omega) hw1_lt64 rfl hm1 ?_
      rw [bv64_add_nat_eq, show ((6 : BitVec 64)).toNat = 6 from rfl]
      refine prep_vg_rd8 hRd8
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hw1_lt64 hm1 ?_
      t_wp_unfold
      rw [bv64_add_nat_eq, show ((7 : BitVec 64)).toNat = 7 from rfl]
      refine prep_vg_rd8 hRd8
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hw1_lt64 hm1 ?_
      t_wp_unfold
      have hsc_bv : (BitVec.ofNat 64 scOff).toNat = scOff := Nat.mod_eq_of_lt (by omega)
      have hsc6_bv : (BitVec.ofNat 64 (scOff + 6)).toNat = scOff + 6 :=
        Nat.mod_eq_of_lt (by omega)
      have hsc7_bv : (BitVec.ofNat 64 (scOff + 7)).toNat = scOff + 7 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hsc_bv, hsc6_bv, hsc7_bv, rdU16At_ofNat16_setWidth]
      refine ⟨fun _ => hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1, fun hIdC => ?_⟩
      refine ⟨fun _ => hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1, fun hNsC => ?_⟩
      refine ⟨fun _ => hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1, fun hOkC => ?_⟩
      refine ⟨fun _ => hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1, fun hRhsC => ?_⟩
      refine ⟨fun _ => hfail1 wmem1 m1 hw1Len0 hw1Pres0 hm1, fun hStepFit => ?_⟩
      have hIdEq : (rdU32At wmem1 scOff).toNat = nb + st := by
        have h1 : (rdU32At wmem1 scOff).setWidth 64 =
            BitVec.ofNat 64 nb + BitVec.ofNat 64 st := by simpa [bne_iff_ne] using hIdC
        have h2 := congrArg BitVec.toNat h1
        wnf_omega
      let nSrcs := (rdU16At wmem1 (scOff + 4)).toNat
      have hnSrcs1 : 1 ≤ nSrcs :=
        Nat.pos_of_ne_zero fun hz => by
          have h1 : rdU16At wmem1 (scOff + 4) ≠ 0#32 := by simpa using hNsC
          exact h1 (BitVec.eq_of_toNat_eq (by simpa [nSrcs] using hz))
      let outK := derivStepOutK wmem1 scOff
      have houtKLe : outK ≤ 8 := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hOkC
        dsimp only [outK, derivStepOutK]; wnf_omega
      let rhs8 := derivStepRhs wmem1 scOff
      have hrhsLe : rhs8.toNat ≤ 1 := by
        simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hRhsC
        dsimp only [rhs8, derivStepRhs]; wnf_omega
      have hnSrcs16 := rdU16At_lt16 wmem1 (scOff + 4)
      have hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd := by
        have hnotlt : ¬ BitVec.toNat (BitVec.ofNat 64 outEnd) <
            BitVec.toNat (BitVec.ofNat 64 scOff + ((12 : BitVec 64) +
              ((rdU16At wmem1 (scOff + 4)).setWidth 64 +
               (BitVec.ofNat 32 (rdU8 wmem1 (scOff + 6)).toNat).setWidth 64) *
                (4 : BitVec 64))) := by
          simpa only [BitVec.ult, decide_eq_false_iff_not] using hStepFit
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout64] at hnotlt
        have hn_lt : nSrcs < 2 ^ 32 := Nat.lt_trans hnSrcs16 (by decide)
        have hok_lt : outK < 2 ^ 32 := by omega
        have hlhs : (BitVec.ofNat 64 scOff + ((12 : BitVec 64) +
            ((rdU16At wmem1 (scOff + 4)).setWidth 64 +
             (BitVec.ofNat 32 (rdU8 wmem1 (scOff + 6)).toNat).setWidth 64) *
              (4 : BitVec 64))).toNat =
            scOff + 12 + 4 * (nSrcs + outK) := by
          dsimp only [nSrcs, outK, derivStepOutK]; wnf_omega
        rw [hlhs] at hnotlt; omega
      have hstepSz_eq : (12 : BitVec 64) +
          ((BitVec.ofNat 32 nSrcs).setWidth 64 +
            (BitVec.ofNat 32 outK).setWidth 64) * (4 : BitVec 64) =
          BitVec.ofNat 64 (12 + 4 * (nSrcs + outK)) := by
        have hns_lt32 : nSrcs < 2 ^ 32 := Nat.lt_trans hnSrcs16 (by decide)
        have hok_lt32 : outK < 2 ^ 32 := by omega
        wnf_omega
      have hId_bv : rdU32At wmem1 scOff = BitVec.ofNat 32 (nb + st) := by
        apply BitVec.eq_of_toNat_eq
        have hlt32 : nb + st < 2 ^ 32 := by
          rw [← hIdEq]; exact (rdU32At wmem1 scOff).isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hIdEq]
      have hnSrcs_bv : rdU16At wmem1 (scOff + 4) = BitVec.ofNat 32 nSrcs := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hnSrcs16 (by decide))]
      have houtK_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 6)).toNat = BitVec.ofNat 32 outK := rfl
      have hrhs_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 7)).toNat = rhs8.setWidth 32 := by
        dsimp only [rhs8, derivStepRhs]
        exact bv32_ofNat_u8 _ (rdU8 wmem1 (scOff + 7)).toNat_lt
      try dsimp only
      rw [hId_bv, hnSrcs_bv, houtK_bv, hrhs_bv, hstepSz_eq]
      have hcurVars_bv : h.cur_vars = BitVec.ofNat 64 h.cur_vars.toNat :=
        (bv64_ofNat_toNat_id h.cur_vars).symm
      rw [hcurVars_bv]
      exact vg_deriv_outer_tail_wp hRd32 hRd8 hClr hx hw1Len0 hwlt
        hw1Pres0 hPool1 hsoAt1_nat hBaseRow hBaseOut houtRo
        (by omega) (by omega) htqFit hstLt hIdEq hnSrcs1 rfl houtKLe
        rfl hrhsLe rfl hscEnd hProv hProvU1 hm1 hfail1
        (fun proven' wmemNext mNext hpx hwNextLen hwNextPres0 hPoolNext hpU hmNext =>
          ih (proven', BitVec.ofNat 64 (scOff + (12 + 4 * (nSrcs + outK))),
              BitVec.ofNat 64 (st + 1), ()) mNext
            (by dsimp only; rw [hst_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            ⟨st + 1, scOff + (12 + 4 * (nSrcs + outK)), wmemNext, rfl, rfl,
              by omega, hpx, Nat.le_trans hscGe (Nat.le_add_right _ _),
              by rw [← Nat.add_assoc]; exact hscEnd,
              hwNextLen, hwNextPres0, hPoolNext, hpU, hmNext⟩)
    · have hstGe : ns ≤ st := by
        have hge := deriv_le_of_ult_false (by rw [hst_ge]; decide)
        rw [hst_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hns64] at hge; exact hge
      have hstEq : st = ns := Nat.le_antisymm hstLe hstGe
      subst hstEq
      refine ⟨fun _ => hPost 0#32 wmemCur m' hwLen hPres0 (Or.inl rfl)
          (fun hne => absurd rfl hne) hm'_fold, fun _ => ?_⟩
      refine wp_join_group (fun (xs : Tup Val [i32]) m_ => m_ = m' ∧
          (xs.fst = 1#32 ∨ xs.fst = 2#32) ∧ (xs.fst = 2#32 → proven ≠ 0#32)) ?_ ?_
      · rintro _ ⟨xs, ⟨⟩⟩ m_ ⟨hm_eq, h12, h2⟩
        t_wp_unfold
        have hres : xs = 0#32 ∨ xs = 1#32 ∨ xs = 2#32 := by
          rcases h12 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        refine hPost xs wmemCur m_ hwLen hPres0 hres ?_ (hm_eq ▸ hm'_fold)
        intro _
        refine ⟨hPoolCur, fun h2eq => ?_⟩
        have hprNe : proven ≠ 0#32 := h2 h2eq
        have hpr1 : proven = 1#32 := by
          rcases hProv with h0 | h1
          · exact absurd h0 hprNe
          · exact h1
        exact hProvU hpr1
      · intro Js hJs
        t_wp_unfold
        refine ⟨fun hne0 => hJs (2#32, ()) m' ⟨rfl, Or.inr rfl, fun _ => by simpa using hne0⟩,
          fun _ => hJs (1#32, ()) m' ⟨rfl, Or.inl rfl, fun h => by cases h⟩⟩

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
  have hr8 : (outOff + 8).toNat = outOff.toNat + 8 := bv64_add_nat_k outOff 8 (by omega)
  have hr12 : (outOff + 12).toNat = outOff.toNat + 12 := bv64_add_nat_k outOff 12 (by omega)
  have hr16 : (outOff + 16).toNat = outOff.toNat + 16 := bv64_add_nat_k outOff 16 (by omega)
  have hr20 : (outOff + 20).toNat = outOff.toNat + 20 := bv64_add_nat_k outOff 20 (by omega)
  have hr24 : (outOff + 24).toNat = outOff.toNat + 24 := bv64_add_nat_k outOff 24 (by omega)
  rw [wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine prep_vg_rd32 hRd32 (by rw [hr8]; exact hfit 8 (by decide)) hw_lt64 hm ?_
  rw [wp_let_zext_eq, wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine prep_vg_rd32 hRd32 (by rw [hr12]; exact hfit 12 (by decide)) hw_lt64 hm ?_
  rw [wp_let_zext_eq, wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine prep_vg_rd32 hRd32 (by rw [hr16]; exact hfit 16 (by decide)) hw_lt64 hm ?_
  rw [wp_let_zext_eq, wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine prep_vg_rd32 hRd32 (by rw [hr20]; exact hfit 20 (by decide)) hw_lt64 hm ?_
  rw [wp_let_zext_eq, wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine prep_vg_rd32 hRd32 (by rw [hr24]; exact hfit 24 (by decide)) hw_lt64 hm ?_
  have hl_cv : loadVal (h.At hp) i64 (hp + 776#64) = some h.cur_vars := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.cur_vars) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 776#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hl_vals : loadVal (h.At hp) i64 (hp + 64#64) = some h.values := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.values) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 64#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hl_mark : loadVal (h.At hp) i64 (hp + 72#64) = some h.mark := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.mark) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 72#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hm0_c : (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
      swpSchedRegion h ⋆ wasmMemBytes memBase wmem0 ⋆ R)) m := by
    dsimp only [SearchPrepMem] at hm; exact sep_cast hm (by ac_rfl)
  repeat (first | rw [wp_let_zext_eq] | rw [wp_let_sext_eq] | rw [wp_let_add_eq] |
    rw [wp_let_sub_eq] | rw [wp_let_mul_eq] | rw [wp_let_not_eq] | rw [wp_let_and_eq] |
    rw [wp_let_lshr_eq])
  rw [wp_load]; refine ⟨h.cur_vars, by dsimp only; exact loadVal_frame hm0_c hl_cv, ?_⟩
  rw [wp_let_add_eq, wp_load]
  refine ⟨h.values, by dsimp only; exact loadVal_frame hm0_c hl_vals, ?_⟩
  rw [wp_let_add_eq, wp_load]
  refine ⟨h.mark, by dsimp only; exact loadVal_frame hm0_c hl_mark, ?_⟩
  dsimp (config := { zeta := false }) only [Arg.val_var, Arg.val_imm, lift1, lift2, cast_eq,
    Prod.fst, Prod.snd]
  have hz32 {off val : Nat} (hv : (rdU32At wmem0 (outOff.toNat + off)).toNat = val) :
      (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 = BitVec.ofNat 64 val := by
    apply BitVec.eq_of_toNat_eq; simp [hv]
  have hsteps_bv : BitVec.ofNat 64 outOff.toNat + 32 +
      BitVec.ofNat 64 nb * 32 + BitVec.ofNat 64 nc * 12 +
      BitVec.ofNat 64 nbev * 16 = BitVec.ofNat 64 stepsOff := by
    apply BitVec.eq_of_toNat_eq
    simp [stepsOff, vxgStepsOff, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mul_comm]
  have houtEnd_bv : BitVec.ofNat 64 outOff.toNat + BitVec.ofNat 64 outLen =
      BitVec.ofNat 64 outEnd := by
    apply BitVec.eq_of_toNat_eq; simp [outEnd, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hsc_bv : BitVec.ofNat 64 outEnd + 15 &&& ~~~15 = BitVec.ofNat 64 scBase := by
    simpa [scBase, vxgScBase, outLen, outEnd] using
      bv64_align_up_pow2 (n := outEnd) (k := 4) (by decide) (by omega)
  have hroSz_bv :
      (BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3) &&& ~~~3 = BitVec.ofNat 64 roSz := by
    have hnb_lt : nb < 2 ^ 32 := (rdU32At _ _).isLt
    have hns_lt : ns < 2 ^ 32 := (rdU32At _ _).isLt
    rw [bv64_add_nat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ns < 2 ^ 64)]
    simpa [roSz, vxgRowOkSz] using
      bv64_align_up_pow2 (n := nb + ns) (k := 2) (by decide) (by omega)
  have hroAddr_bv :
      memBase + BitVec.ofNat 64 scBase + BitVec.ofNat 64 nb * 4 =
      memBase + BitVec.ofNat 64 roOff := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 nb * (4 : BitVec 64) =
        BitVec.ofNat 64 (4 * nb) from by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm],
      bv64_add_nat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * nb < 2 ^ 64)]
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
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm],
      bv64_add_nat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * ns < 2 ^ 64)]
    rfl
  have hbaseOff_bv : BitVec.ofNat 64 outOff.toNat + (32 : BitVec 64) =
      BitVec.ofNat 64 baseOff := by
    rw [bv64_add_nat_eq]; rfl
  have htqCap_bv :
      ((memBase + memBytes) - (memBase + BitVec.ofNat 64 tqOff)) >>> (2 : Nat) =
      BitVec.ofNat 64 tqCap := by
    simpa using bv64_sub_shr2_eq (memBase := memBase) (memBytes := memBytes)
      (off := tqOff) (by omega)
  rw [hr8, hr12, hr16, hr20, hr24,
    hz32 (rfl : _ = nb), hz32 (rfl : _ = nc), hz32 (rfl : _ = nbev),
    hz32 (rfl : _ = ns), hz32 (rfl : _ = outLen), houtOff_eq,
    hsteps_bv, houtEnd_bv, hbaseOff_bv, hsc_bv, hroSz_bv, hroAddr_bv,
    hsoAddr_bv, htqAddr_bv]
  try rw [show (BitVec.signExtend 64 (2 : BitVec 32)).toNat % 64 = 2 from rfl]
  try rw [show ((2 : BitVec 64)).toNat % 64 = 2 from rfl]
  rw [htqCap_bv]
  exact vg_deriv_outer_loop_wp hRd32 hRd8 hClr hx hwlt hhdr_le hout_le_so
    houtRo hroSo (by dsimp only [tqOff, vxgTqOff]; omega) htqFit
    hBaseOut (by omega) (by omega) hBaseRow hm hPost

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
