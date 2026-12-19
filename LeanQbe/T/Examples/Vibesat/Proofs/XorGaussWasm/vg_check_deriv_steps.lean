/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivSrcs
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Proof of `vg_check_deriv_steps` (`Vibesat.Proofs.XorGaussWasm.vg_check_deriv_steps`)

Verifies all `nSteps` GF(2) derivation steps in Wasm linear memory using FrameCalc V2, `FC.Head`,
and the inner loop / source-aggregation lemmas from `DerivLoops` and `DerivSrcs`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Private Pure Arithmetic, Layout, BitVec, & Memory Helpers -/

private def DerivPrepMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  SearchPrepMem hp h ext vs

private def BaseRowOk (wmem : List UInt8) (baseOff roOff curVars nb : Nat)
    (F_cur : List (List Nat)) : Prop :=
  ∀ b < nb, (rdU8 wmem (roOff + b)).toNat = 1 →
    1 ≤ baseRecK wmem baseOff b ∧ baseRecK wmem baseOff b ≤ 5 ∧
    (baseRecRhs wmem baseOff b).toNat ≤ 1 ∧
    (∀ v ∈ baseRecVars wmem baseOff b, v < curVars) ∧
    XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem baseOff b)
      (baseRecRhs wmem baseOff b == 1#8)

private def DerivProvUnsat (wmem : List UInt8) (soOff st : Nat)
    (F_cur : List (List Nat)) : Prop :=
  ∃ s0 < st,
    let sc0 := (rdU32At wmem (soOff + 4 * s0)).toNat
    derivStepOutK wmem sc0 = 0 ∧ derivStepRhs wmem sc0 = 1#8 ∧ (cnfOfClauses F_cur).Unsat

private def DerivLayout (baseOff outEnd roOff soOff tqOff tqCap nb ns wlen : Nat) : Prop :=
  wlen < 2 ^ 32 ∧ baseOff + 32 * nb ≤ outEnd ∧ outEnd ≤ roOff ∧
    roOff + nb + ns ≤ soOff ∧ soOff + 4 * ns ≤ tqOff ∧ tqOff + 4 * tqCap ≤ wlen

private theorem lt64_of_lt32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 64 := Nat.lt_trans h (by decide)
private theorem bv32_ofNat_setWidth64 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, bv32_ofNat_toNat hn, bv64_ofNat_toNat (lt64_of_lt32 hn),
      Nat.mod_eq_of_lt (lt64_of_lt32 hn)])
private theorem bv64_base_add_mul4 (memBase : BitVec 64) (a b : Nat) :
    memBase + BitVec.ofNat 64 a + BitVec.ofNat 64 b * 4 =
      memBase + BitVec.ofNat 64 (a + 4 * b) := by
  rw [BitVec.add_assoc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
    ← BitVec.ofNat_mul, Nat.mul_comm b 4, ← BitVec.ofNat_add]
private theorem deriv_bv8_eq_of_ne_false {a b : BitVec 8}
    (hc : a.setWidth 32 = b.setWidth 32) : a = b := by
  have h2 := congrArg BitVec.toNat hc
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))] at h2
  exact BitVec.eq_of_toNat_eq h2
private theorem mul4_step_le {a b j n : Nat} (hj : j < n) (h : a + 4 * n ≤ b) :
    a + 4 * j + 4 ≤ b :=
  Nat.le_trans (by rw [Nat.add_assoc, ← Nat.mul_succ]
                   exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hj) a) h
private theorem add_k_lt {a b k c : Nat} (hk : k < c) (h : a + c ≤ b) : a + k < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h
private theorem add_add_le {a b c d e : Nat} (hbc : b + c ≤ d) (hd : a + d ≤ e) :
    a + b + c ≤ e := by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hbc a) hd
private theorem u8_le_of_not_lt {x : UInt8} {k : BitVec 32}
    (h : ¬k.toNat < x.toNat % 2 ^ 32) : x.toNat ≤ k.toNat := by
  have hle := Nat.le_of_not_lt h
  rwa [Nat.mod_eq_of_lt (Nat.lt_trans x.toNat_lt (by decide))] at hle

private theorem le_align_up (n m : Nat) (hm : 0 < m) : n ≤ (n + (m - 1)) / m * m := by
  have h1 := Nat.div_add_mod (n + (m - 1)) m
  have hmod : (n + (m - 1)) % m ≤ m - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hm)
  rw [Nat.mul_comm] at h1
  exact Nat.le_of_add_le_add_right (h1 ▸ Nat.add_le_add_left hmod _)

section DerivLayoutLemmas
variable {baseOff outEnd roOff soOff tqOff tqCap nb ns wlen : Nat}
private theorem dl_wlt64 (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    wlen < 2 ^ 64 := lt64_of_lt32 L.1
private theorem dl_soLeTq (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    soOff ≤ tqOff := Nat.le_trans (Nat.le_add_right soOff _) L.2.2.2.2.1
private theorem dl_tqLeW (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    tqOff ≤ wlen := Nat.le_trans (Nat.le_add_right tqOff _) L.2.2.2.2.2
private theorem dl_outLeSo (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    outEnd ≤ soOff := Nat.le_trans L.2.2.1
  (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) L.2.2.2.1))
private theorem dl_outLeTq (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    outEnd ≤ tqOff := Nat.le_trans (dl_outLeSo L) (dl_soLeTq L)
private theorem dl_outLeW (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    outEnd ≤ wlen := Nat.le_trans (dl_outLeTq L) (dl_tqLeW L)
private theorem dl_out32 (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen) :
    outEnd < 2 ^ 32 := Nat.lt_of_le_of_lt (dl_outLeW L) L.1
private theorem dl_roStLtSo (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen)
    {st : Nat} (h : st < ns) : roOff + nb + st < soOff :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (roOff + nb)) L.2.2.2.1
private theorem dl_roStLeSo (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen)
    {st : Nat} (h : st ≤ ns) : roOff + nb + st ≤ soOff :=
  Nat.le_trans (Nat.add_le_add_left h (roOff + nb)) L.2.2.2.1
private theorem dl_roStLtW (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen)
    {st : Nat} (h : st < ns) : roOff + nb + st < wlen :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (dl_roStLtSo L h) (dl_soLeTq L)) (dl_tqLeW L)
private theorem dl_soSt4 (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wlen)
    {st : Nat} (h : st < ns) : soOff + 4 * st + 4 ≤ tqOff := mul4_step_le h L.2.2.2.2.1
end DerivLayoutLemmas

private theorem derivProvUnsat_congr {w1 w2 : List UInt8}
    {baseOff roOff soOff outEnd mv nb st : Nat} {F_cur : List (List Nat)}
    (hPool : XorRowPoolInv w1 baseOff roOff soOff outEnd mv nb st F_cur)
    (hOut : ∀ i < outEnd, w2[i]? = w1[i]?)
    (hSo : ∀ s0 < st, ∀ k < 4, w2[soOff + 4 * s0 + k]? = w1[soOff + 4 * s0 + k]?)
    (hU : DerivProvUnsat w1 soOff st F_cur) : DerivProvUnsat w2 soOff st F_cur := by
  rcases hU with ⟨s0, hs0, hok0, hrhs0, hunsat⟩
  have hso0 : (rdU32At w2 (soOff + 4 * s0)).toNat = (rdU32At w1 (soOff + 4 * s0)).toNat :=
    congrArg BitVec.toNat (rdU32At_congr (hSo s0 hs0))
  have ⟨_, hok_eq, hrhs_eq, _⟩ := derivStep_congr hOut (hPool.2 s0 hs0).2.2.2.2.2.1
  exact ⟨s0, hs0, by rw [hso0, hok_eq]; exact hok0, by rw [hso0, hrhs_eq]; exact hrhs0, hunsat⟩

private theorem wp_store_wasm_u8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase addr : BitVec 64} {wmem : List UInt8}
    {off : Nat} {v : BitVec 8} {k : Expr Val Cont rs} {m : Mem 64}
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hoff : off < wmem.length) (hfit : wmem.length ≤ 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ m', (P ⋆ wasmMemBytes memBase (wmem.set off (UInt8.ofBitVec v)) ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (.store (t := i8) (.var v) (.var addr) k) m := by
  have hmid : ∀ W, (P ⋆ W ⋆ R) = (W ⋆ (P ⋆ R)) := fun W => by rw [sep_assoc P W R, sep_comm_l P W R]
  rw [hmid, wasmMemBytes, FC.bytes_slice memBase wmem off 1 hoff hfit, sep_assoc] at hm
  have hlen1 : ((wmem.drop off).take 1).length = 1 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  rw [show bytes (memBase + BitVec.ofNat 64 off) ((wmem.drop off).take 1) =
      cell (t := i8) (memBase + BitVec.ofNat 64 off) (BitVec.ofNat 8 (rdU8 wmem off).toNat) by
    rw [← int_ofBytes_take1_drop_eq_rdU8 hoff, cell_i8_eq_bytes,
      toBytes_ofInt_ofBytes 8 1 rfl hlen1]] at hm
  refine wp_store_cell (t := i8) (a := .var addr) (v := .var v) (by decide)
    (haddr.symm ▸ hm) fun m' hm' => hk m' ?_
  dsimp only [Arg.val] at hm'
  rw [haddr, cell_i8_eq_bytes, ← sep_assoc,
    ← FC.bytes_slice_replace memBase wmem (Int.toBytes 1 v.toInt) off 1 hoff
      (Int.toBytes_length 1 v.toInt) hfit, take_toBytes1_drop_eq_set hoff] at hm'
  rw [hmid]; exact hm'

/-! ## 2. Outer Derivation Tail (`vg_deriv_outer_tail_wp`) -/

private theorem vg_deriv_outer_tail_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem1 : List UInt8}
    {memBase : BitVec 64} {baseOff roOff soOff outEnd tqOff tqCap nb ns st scOff : Nat}
    {nSrcs outK : Nat} {rhs8 : BitVec 8} {proven : BitVec 32}
    {R : Mem 64 → Prop} {m1 : Mem 64} {Js : Cont [i32, i64, i64]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wmem0.length)
    (hw1Len : wmem1.length = wmem0.length)
    (hpres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]?)
    (hPool1 : XorRowPoolInv wmem1 baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur)
    (hsoSt : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff)
    (hBaseRow : BaseRowOk wmem0 baseOff roOff h.cur_vars.toNat nb F_cur)
    (hstLt : st < ns) (hIdEq : (rdU32At wmem1 scOff).toNat = nb + st)
    (hnSrcs : 1 ≤ nSrcs) (hnSrcsEq : (rdU16At wmem1 (scOff + 4)).toNat = nSrcs)
    (houtKLe : outK ≤ 8) (houtKEq : derivStepOutK wmem1 scOff = outK)
    (hrhsLe : rhs8.toNat ≤ 1) (hrhsEq : derivStepRhs wmem1 scOff = rhs8)
    (hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd)
    (hProv : proven = 0#32 ∨ proven = 1#32)
    (hProvU : proven = 1#32 → DerivProvUnsat wmem1 soOff st F_cur)
    (hm1 : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hNext : ∀ (proven' : BitVec 32) (wmemNext : List UInt8) (mNext : Mem 64),
      proven' = 0#32 ∨ proven' = 1#32 → wmemNext.length = wmem0.length →
      (∀ i < roOff + nb, wmemNext[i]? = wmem0[i]?) →
      XorRowPoolInv wmemNext baseOff roOff soOff outEnd h.cur_vars.toNat nb (st + 1) F_cur →
      (proven' = 1#32 → DerivProvUnsat wmemNext soOff (st + 1) F_cur) →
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
  have hnSrcsLt : nSrcs < 2 ^ 16 := hnSrcsEq ▸ rdU16At_lt16 wmem1 (scOff + 4)
  have hOutId : nb + st < 2 ^ 32 := Nat.lt_trans (Nat.lt_of_le_of_lt
    (by rw [Nat.add_assoc]; exact Nat.le_add_left (nb + st) roOff) (dl_roStLtW L hstLt)) L.1
  have hscSrcs : scOff + 12 + 4 * nSrcs ≤ outEnd := Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_add_right nSrcs outK)) (scOff + 12)) hscEnd
  refine vg_deriv_srcs_loop_wp hRd32 hRd8 hClr hx hw1Len L.1 hpres0 hPool1 hBaseRow L.2.1
    L.2.2.1 (dl_roStLeSo L (Nat.le_of_lt hstLt))
    (Nat.le_trans (Nat.le_add_right _ 4) (dl_soSt4 L hstLt)) L.2.2.2.2.2 hscSrcs hnSrcsLt hOutId
    hm1 hFail ?_
  intro parity8 tcnt mrkSrcs wmemS mS hpar8 hxorS hwSLen htcntLe hwPresTq hwPres0 htqLtS
    hmrkLenS hmrkZeroS hmrkTailS hmS
  have hwPresOut : ∀ i < outEnd, wmemS[i]? = wmem1[i]? := fun i hi =>
    hwPresTq i (Nat.lt_of_lt_of_le hi (dl_outLeTq L))
  have hwPresSo : ∀ s0 < st, ∀ k < 4, wmemS[soOff + 4 * s0 + k]? = wmem1[soOff + 4 * s0 + k]? :=
    fun s0 hs0 k hk => hwPresTq _ (add_k_lt hk (mul4_step_le (Nat.lt_trans hs0 hstLt) L.2.2.2.2.1))
  have hPoolS := xorRowPoolInv_congr hPool1 L.2.1 L.2.2.1
    (fun i hi => hwPresTq i (Nat.lt_trans hi (Nat.lt_of_lt_of_le (dl_roStLtSo L hstLt)
      (dl_soLeTq L))))
    hwPresSo
  have hsoSt_S : (rdU32At wmemS (soOff + 4 * st)).toNat = scOff := by
    rw [rdU32At_congr fun k hk => hwPresTq _ (add_k_lt hk (dl_soSt4 L hstLt))]; exact hsoSt
  have hProvU_S : proven = 1#32 → DerivProvUnsat wmemS soOff st F_cur := fun hpr =>
    derivProvUnsat_congr hPool1 hwPresOut hwPresSo (hProvU hpr)
  have ⟨hnSrcs_eq, houtK_eq, hrhs_eq, _⟩ :=
    derivStep_congr (sc := scOff) hwPresOut (by rw [hnSrcsEq, houtKEq]; exact hscEnd)
  have hIdS : (rdU32At wmemS scOff).toNat = nb + st := by
    rw [rdU32At_eq_of_lt hwPresOut (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 12) scOff)
      (Nat.le_trans (Nat.le_add_right _ _) hscEnd))]
    exact hIdEq
  have hnSrcsS : (rdU16At wmemS (scOff + 4)).toNat = nSrcs := by rw [hnSrcs_eq]; exact hnSrcsEq
  have houtKS : derivStepOutK wmemS scOff = outK := houtK_eq.trans houtKEq
  have hrhsS : derivStepRhs wmemS scOff = rhs8 := hrhs_eq.trans hrhsEq
  have htqEndS : tqOff + 4 * tcnt ≤ wmem0.length :=
    Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 htcntLe) tqOff) L.2.2.2.2.2
  refine head_wp_cmp_ne (va := parity8.setWidth 32) (vb := rhs8.setWidth 32) rfl rfl <|
    head_wp_jnz rfl (fun _ => ?_) (fun hne => ?_)
  · exact vg_clear_marks_deriv_step hClr hx hwSLen hwPres0 (hwSLen.symm ▸ L.1)
      (hwSLen.symm ▸ htqEndS) hmrkLenS hmrkZeroS hmrkTailS htqLtS hmS hFail
  · have hpar_eq : parity8 = rhs8 := deriv_bv8_eq_of_ne_false (bne_eq_false_iff_eq.mp hne)
    subst parity8
    have hovOff_eq : BitVec.ofNat 64 scOff + 12#64 +
        (BitVec.ofNat 32 nSrcs).setWidth 64 * 4#64 = BitVec.ofNat 64 (scOff + 12 + 4 * nSrcs) := by
      rw [bv32_ofNat_setWidth64 (Nat.lt_trans hnSrcsLt (by decide)),
        show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
        show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm nSrcs 4, ← BitVec.ofNat_add]
    have hok_bv : (BitVec.ofNat 32 outK).toNat = outK :=
      bv32_ofNat_toNat (Nat.lt_of_le_of_lt houtKLe (by decide))
    have hovEnd : scOff + 12 + 4 * nSrcs + 4 * (BitVec.ofNat 32 outK).toNat ≤ wmem0.length := by
      rw [hok_bv, Nat.add_assoc (scOff + 12), ← Nat.mul_add]
      exact Nat.le_trans hscEnd (dl_outLeW L)
    refine head_wp_add (va := BitVec.ofNat 64 scOff) (vb := 12#64) rfl rfl <|
      head_wp_zext (va := BitVec.ofNat 32 nSrcs) rfl (by decide) <|
      head_wp_mul (va := (BitVec.ofNat 32 nSrcs).setWidth 64) (vb := 4#64) rfl rfl <|
      head_wp_add rfl rfl ?_
    dsimp only [Arg.val]; rw [hovOff_eq]
    refine vg_deriv_out_loop_wp hRd32 hClr hx hwSLen L.1 hwPres0 htqEndS htqLtS hovEnd hrhsLe
      hmrkLenS hmrkZeroS hmrkTailS hxorS hmS hFail ?_
    intro mrkAfter mAfter; dsimp only
    intro hpairOvs hovsLt hmrkAfterLen hmrkAfterZero hmrkAfterTail hxorAfter hmAfter
    refine vg_deriv_check_zero_loop_wp hClr hx hwSLen L.1 hwPres0 htqEndS htqLtS
      hmrkAfterLen hmrkAfterZero hmrkAfterTail hmAfter hFail ?_
    intro mZero _ hmrkZeroAll hmZero
    have hovsSnd : XorVarsSound (cnfOfClauses F_cur)
        (List.map (fun oi => (rdU32At wmemS (scOff + 12 + 4 * nSrcs + 4 * oi)).toNat)
          (List.range (BitVec.ofNat 32 outK).toNat)) (rhs8 == 1#8) :=
      xorVarsSound_of_mrkZero hmrkZeroAll hxorAfter
    rw [hok_bv] at hpairOvs hovsLt hovsSnd
    have hro_in : roOff + nb + st < wmemS.length := hwSLen.symm ▸ dl_roStLtW L hstLt
    let wmemNext := wmemS.set (roOff + nb + st) (UInt8.ofBitVec 1#8)
    have hwNextLen : wmemNext.length = wmem0.length := List.length_set.trans hwSLen
    have hwNextSet : ∀ i, i ≠ roOff + nb + st → wmemNext[i]? = wmemS[i]? := fun i hi =>
      List.getElem?_set_ne hi.symm
    have hwNextPres0 : ∀ i < roOff + nb, wmemNext[i]? = wmem0[i]? := fun i hi =>
      (hwNextSet i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ st)))).trans
        (hwPres0 i hi)
    have hwNextOut : ∀ i < outEnd, wmemNext[i]? = wmemS[i]? := fun i hi =>
      hwNextSet i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi
        (Nat.le_trans L.2.2.1 (Nat.le_trans (Nat.le_add_right _ nb) (Nat.le_add_right _ st)))))
    have hwNextSo : ∀ s0 k, wmemNext[soOff + 4 * s0 + k]? = wmemS[soOff + 4 * s0 + k]? :=
      fun s0 k => hwNextSet _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (dl_roStLtSo L hstLt)
        (Nat.le_trans (Nat.le_add_right soOff _) (Nat.le_add_right _ k))))
    have hDerivS : DerivStepSound wmemS outEnd h.cur_vars.toNat nb st scOff F_cur := by
      dsimp only [DerivStepSound, derivStepOutVars]
      have houtK_rd : (rdU8 wmemS (scOff + 6)).toNat = outK := houtKS
      rw [hnSrcsS, houtK_rd, houtKS, hrhsS]
      exact ⟨hIdS, hnSrcs, houtKLe, hrhsLe, hscEnd, hpairOvs, hovsLt, hovsSnd⟩
    have hPoolS_st := xorRowPoolInv_congr hPoolS L.2.1 L.2.2.1
      (fun i hi => hwNextSet i (Nat.ne_of_lt hi)) (fun s0 _ k _ => hwNextSo s0 k)
    have hroAt : (rdU8 wmemNext (roOff + nb + st)).toNat = 1 := by
      dsimp only [rdU8, wmemNext]; rw [List.getElem?_set_self hro_in]; rfl
    have hsoAt : (rdU32At wmemNext (soOff + 4 * st)).toNat = scOff := by
      rw [rdU32At_congr fun k _ => hwNextSo st k]; exact hsoSt_S
    have hPoolNext : XorRowPoolInv wmemNext baseOff roOff soOff outEnd h.cur_vars.toNat
        nb (st + 1) F_cur := ⟨hPoolS_st.1, fun s0 hs0 => by
      by_cases hlt : s0 < st
      · exact hPoolS_st.2 s0 hlt
      · have hs0_eq : s0 = st := Nat.le_antisymm (Nat.le_of_lt_succ hs0) (Nat.le_of_not_lt hlt)
        subst hs0_eq; rw [hsoAt]; exact ⟨hroAt, derivStepSound_congr hDerivS hwNextOut⟩⟩
    have hpU_next : proven = 1#32 → DerivProvUnsat wmemNext soOff (st + 1) F_cur := fun hpr =>
      let ⟨s0, hs0, hok0, hrhs0, hunsat⟩ :=
        derivProvUnsat_congr hPoolS hwNextOut (fun s0 _ k _ => hwNextSo s0 k) (hProvU_S hpr)
      ⟨s0, Nat.lt_succ_of_lt hs0, hok0, hrhs0, hunsat⟩
    refine head_wp_zext (va := BitVec.ofNat 32 (nb + st)) rfl (by decide) <|
      head_wp_add rfl rfl <|
      head_wp_trunc_lit (by decide) (by decide : (1#32 : BitVec 32).setWidth 8 = 1#8) <|
      wp_store_wasm_u8 (by
        dsimp only [Arg.val]
        rw [bv32_ofNat_setWidth64 hOutId, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc])
        hro_in (Nat.le_of_lt (hwSLen.symm ▸ dl_wlt64 L)) hmZero fun mNext hmNext => ?_
    refine wp_join_group (fun (xs : Tup Val [i32]) m_ => m_ = mNext ∧
        (xs.fst = 0#32 ∨ xs.fst = 1#32) ∧
        (xs.fst = 1#32 → DerivProvUnsat wmemNext soOff (st + 1) F_cur)) ?_ ?_
    · rintro _ ⟨x, ⟨⟩⟩ m_ ⟨rfl, hpx, hpU⟩
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <| head_wp_jump rfl ?_
        (hNext x wmemNext m_ hpx hwNextLen hwNextPres0 hPoolNext hpU hmNext)
      change (x, BitVec.ofNat 64 scOff + BitVec.ofNat 64 (12 + 4 * (nSrcs + outK)),
        BitVec.ofNat 64 st + 1#64, ()) = _
      rw [← BitVec.ofNat_add, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add]
    · intro Js4 hJs4
      refine head_wp_cmp_eq (va := BitVec.ofNat 32 outK) (vb := 0#32) rfl rfl <|
        head_wp_jnz rfl (fun hok => ?_)
          (fun _ => head_wp_jump rfl rfl (hJs4 _ _ ⟨rfl, hProv, hpU_next⟩))
      refine head_wp_cmp_eq (va := rhs8.setWidth 32) (vb := 1#32) rfl rfl <|
        head_wp_jnz rfl (fun hrhs => head_wp_jump rfl rfl ?_)
          (fun _ => head_wp_jump rfl rfl (hJs4 _ _ ⟨rfl, hProv, hpU_next⟩))
      have hok_z : outK = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hok); rwa [hok_bv] at ht
      have hrhs_1 : rhs8 = 1#8 := deriv_bv8_eq_of_ne_false (b := 1#8) (beq_iff_eq.mp hrhs)
      have ⟨_, hok_next, hrhs_next, _⟩ :=
        derivStep_congr (sc := scOff) hwNextOut (by rw [hnSrcsS, houtKS]; exact hscEnd)
      refine hJs4 _ _ ⟨rfl, Or.inr rfl, fun _ => ⟨st, Nat.lt_succ_self st, ?_, ?_, ?_⟩⟩
      · rw [hsoAt, hok_next, houtKS]; exact hok_z
      · rw [hsoAt, hrhs_next, hrhsS]; exact hrhs_1
      · rw [hok_z, hrhs_1] at hovsSnd; exact unsat_of_xorVars_nil (by simpa using hovsSnd)

/-! ## 3. Outer Derivation Loop (`vg_deriv_outer_loop_wp`) -/

private c0_subexpr! vgDerivOuterLoopSub from Part2.vg_check_deriv_steps_body at
  [letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, callSkip 1,
   letSkip 2, callSkip 1, letSkip 2, callSkip 1, letSkip 27,
   loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1]

private noncomputable def vgDerivOuterLoopK := vgDerivOuterLoopSub

private c0_subexpr_slice! vgDerivEntrySlice from Part2.vg_check_deriv_steps_body at []
  cut [kLoop at [letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, callSkip 1,
         letSkip 2, callSkip 1, letSkip 2, callSkip 1, letSkip 27,
         loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1]]

private c0_subexpr! vgDerivTailSub from vgDerivOuterLoopSub at [to_loop 2]
private noncomputable def vgDerivTailK := vgDerivTailSub

private c0_subexpr_slice! vgDerivOuterLoopSlice from vgDerivOuterLoopSub at []
  cut [kTail at [to_loop 2]]

private theorem vg_deriv_outer_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 : List UInt8}
    {memBase : BitVec 64} {nb ns outEnd baseOff stepsOff roOff soOff tqOff tqCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (L : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wmem0.length)
    (hhdr_le : stepsOff ≤ outEnd) (hns64 : ns < 2 ^ 64)
    (hBaseRow : BaseRowOk wmem0 baseOff roOff h.cur_vars.toNat nb F_cur)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m)
    (hPost : ∀ (res : BitVec 32) (wmem' : List UInt8) (m' : Mem 64),
      wmem'.length = wmem0.length → (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) →
      (res ≠ 0#32 →
        XorRowPoolInv wmem' baseOff roOff soOff outEnd h.cur_vars.toNat nb ns F_cur ∧
        (res = 2#32 → DerivProvUnsat wmem' soOff ns F_cur)) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (res, ()) m') :
    wp Γ Q X (vgDerivOuterLoopSub memBase
      (BitVec.ofNat 64 nb) (BitVec.ofNat 64 ns) (BitVec.ofNat 64 outEnd)
      (BitVec.ofNat 64 baseOff) (BitVec.ofNat 64 stepsOff)
      (memBase + BitVec.ofNat 64 roOff) (memBase + BitVec.ofNat 64 soOff)
      (memBase + BitVec.ofNat 64 tqOff) (BitVec.ofNat 64 tqCap) h.cur_vars h.values h.mark) m := by
  have hout64 : outEnd < 2 ^ 64 := lt64_of_lt32 (dl_out32 L)
  have hwlt := L.1; have hsoTq := L.2.2.2.2.1; have htqFit := L.2.2.2.2.2
  have hfail0 : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m' :=
    fun wmem' m' hw' hp' hm' =>
      hPost 0#32 wmem' m' hw' hp' (Or.inl rfl) (fun hne => absurd rfl hne) hm'
  let Inv : Tup Val [i32, i64, i64] → Mem 64 → Prop := fun (proven, sc64, st64, ()) m' =>
    ∃ (st scOff : Nat) (wmemCur : List UInt8),
      sc64 = BitVec.ofNat 64 scOff ∧ st64 = BitVec.ofNat 64 st ∧
      st ≤ ns ∧ (proven = 0#32 ∨ proven = 1#32) ∧
      stepsOff ≤ scOff ∧ scOff ≤ outEnd ∧ wmemCur.length = wmem0.length ∧
      (∀ i < roOff + nb, wmemCur[i]? = wmem0[i]?) ∧
      XorRowPoolInv wmemCur baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur ∧
      (proven = 1#32 → DerivProvUnsat wmemCur soOff st F_cur) ∧
      (DerivPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemCur ⋆ R) m'
  refine wp_slice_opaque
    (k0 := vgDerivTailK memBase (BitVec.ofNat 64 nb) (BitVec.ofNat 64 baseOff)
      (memBase + BitVec.ofNat 64 roOff) (memBase + BitVec.ofNat 64 soOff)
      (memBase + BitVec.ofNat 64 tqOff) (BitVec.ofNat 64 tqCap) h.cur_vars h.values h.mark)
    (vgDerivOuterLoopSlice_eq memBase
      (BitVec.ofNat 64 nb) (BitVec.ofNat 64 ns) (BitVec.ofNat 64 outEnd)
      (BitVec.ofNat 64 baseOff) (BitVec.ofNat 64 stepsOff)
      (memBase + BitVec.ofNat 64 roOff) (memBase + BitVec.ofNat 64 soOff)
      (memBase + BitVec.ofNat 64 tqOff) (BitVec.ofNat 64 tqCap) h.cur_vars h.values h.mark)
    fun kTail hkTail => ?_
  unfold vgDerivOuterLoopSlice
  refine wp_loop_inv Inv (fun (_, _, st64, ()) _ => ns - st64.toNat) ?_ ?_
  · intro _ hJ; sym => fsteps_nogrp; ftactic =>
      exact ⟨0, stepsOff, wmem0, rfl, rfl, Nat.zero_le _, Or.inl rfl, Nat.le_refl _, hhdr_le,
        rfl, fun _ _ => rfl, ⟨hBaseRow, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩,
        fun h0 => absurd h0 (by decide), hm⟩
  · rintro _ ⟨proven, sc64, st64, ⟨⟩⟩ m' hInv ih
    rcases hInv with ⟨st, scOff, wmemCur, rfl, rfl, hstLe, hProv, hscGe, hscLe, hwLen, hPres0,
      hPoolCur, hProvU, hm'_fold⟩
    have hst64 : st < 2 ^ 64 := Nat.lt_of_le_of_lt hstLe hns64
    have hwCur_lt64 : wmemCur.length < 2 ^ 64 := hwLen.symm ▸ dl_wlt64 L
    have hst_bv : (BitVec.ofNat 64 st).toNat = st := bv64_ofNat_toNat hst64
    have hsc32 : scOff < 2 ^ 32 := Nat.lt_of_le_of_lt hscLe (dl_out32 L)
    have hsc64 : scOff < 2 ^ 64 := lt64_of_lt32 hsc32
    have hsc12_64 : scOff + 12 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right hsc32 12) (by decide)
    peel_blocks
    sym =>
      fsteps_nogrp
      · ftactic => exact hfail0 wmemCur m' hwLen hPres0 hm'_fold
      · ftactic =>
          have hstLt : st < ns := by
            have h := ‹st % 2 ^ 64 < ns % 2 ^ 64›
            rwa [Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hns64] at h
          have hsc12 : scOff + 12 ≤ outEnd := ‹scOff + 12 ≤ outEnd›
          have hso_fit : soOff + 4 * st + 4 ≤ wmemCur.length :=
            hwLen.symm ▸ Nat.le_trans (dl_soSt4 L hstLt) (dl_tqLeW L)
          let v32 := BitVec.truncate 32 (BitVec.ofNat 64 scOff)
          let wmem1 := wrU32Bytes wmemCur (soOff + 4 * st) v32
          rename_i m1 pk hpk _ hm1_raw
          have hpk_eq : pk = wmem1 := by
            try rw [Nat.add_comm (4 * st) soOff] at hpk
            rw [hpk, take_toBytes4_drop_eq_wrU32Bytes]
          rw [hpk_eq] at hm1_raw
          have hm1 : (DerivPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem1 ⋆ R) m1 := by
            fperm hm1_raw
          clear hm1_raw
          have hw1Pre : ∀ i < soOff + 4 * st, wmem1[i]? = wmemCur[i]? := fun i hi =>
            wrU32Bytes_getElem?_ne hso_fit (Or.inl hi)
          have hw1Len0 : wmem1.length = wmem0.length := (wrU32Bytes_length hso_fit).trans hwLen
          have hw1_lt64 : wmem1.length < 2 ^ 64 := hw1Len0.symm ▸ dl_wlt64 L
          have hsc12_wmem : scOff + 12 ≤ wmem1.length :=
            hw1Len0.symm ▸ Nat.le_trans hsc12 (dl_outLeW L)
          have hw1Pres0 : ∀ i < roOff + nb, wmem1[i]? = wmem0[i]? := fun i hi =>
            (hw1Pre i (Nat.lt_of_lt_of_le hi (Nat.le_trans
              (Nat.le_trans (Nat.le_add_right _ ns) L.2.2.2.1) (Nat.le_add_right soOff _)))).trans
              (hPres0 i hi)
          have hsoAt1_nat : (rdU32At wmem1 (soOff + 4 * st)).toNat = scOff := by
            rw [rdU32At_wrU32Bytes_self hso_fit]
            simp only [v32, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hsc64, Nat.mod_eq_of_lt hsc32]
          have hw1So : ∀ s0 < st, ∀ k < 4,
              wmem1[soOff + 4 * s0 + k]? = wmemCur[soOff + 4 * s0 + k]? :=
            fun s0 hs0 k hk => hw1Pre _ (add_k_lt hk (mul4_step_le hs0 (Nat.le_refl _)))
          have hPool1 := xorRowPoolInv_congr hPoolCur L.2.1 L.2.2.1
            (fun i hi => hw1Pre i (Nat.lt_of_lt_of_le hi
              (Nat.le_trans (dl_roStLeSo L hstLe) (Nat.le_add_right soOff _)))) hw1So
          have hProvU1 : proven = 1#32 → DerivProvUnsat wmem1 soOff st F_cur := fun hpr =>
            derivProvUnsat_congr hPoolCur (fun i hi =>
              hw1Pre i (Nat.lt_of_lt_of_le hi
                (Nat.le_trans (dl_outLeSo L) (Nat.le_add_right soOff _))))
              hw1So (hProvU hpr)
          have hsc_bv : (BitVec.ofNat 64 scOff).toNat = scOff := bv64_ofNat_toNat hsc64
          have hsc_k_bv (k : Nat) (hk : k ≤ 12) :
              (BitVec.ofNat 64 (scOff + k)).toNat = scOff + k :=
            bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk scOff) hsc12_64)
          have hsc_off_fit (k sz : Nat) (hks : k + sz ≤ 12) :
              (BitVec.ofNat 64 (scOff + k)).toNat + sz ≤ wmem1.length := by
            rw [hsc_k_bv k (Nat.le_trans (Nat.le_add_right k sz) hks)]
            exact add_add_le hks hsc12_wmem
          refine prep_vg_rd32 hRd32 (by
            rw [hsc_bv]; exact Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 12) scOff)
              hsc12_wmem) hw1_lt64 hm1 ?_
          dsimp only
          sym =>
            fsteps_nogrp
            ftactic =>
              dsimp +zetaDelta only
              rw [int_ofBytes_take2_drop_eq_rdU16At (by
                  simpa [wmem1, v32] using add_add_le (by decide : 4 + 2 ≤ 12) hsc12_wmem),
                rdU16At_ofNat16_setWidth,
                bv64_add_nat_eq, show ((6 : BitVec 64)).toNat = 6 from rfl]
              refine prep_vg_rd8 hRd8 (hsc_off_fit 6 1 (by decide)) hw1_lt64 hm1 ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  rw [bv64_add_nat_eq, show ((7 : BitVec 64)).toNat = 7 from rfl]
                  refine prep_vg_rd8 hRd8 (hsc_off_fit 7 1 (by decide)) hw1_lt64 hm1 ?_
                  rw [hsc_bv, hsc_k_bv 6 (by decide), hsc_k_bv 7 (by decide)]
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact hfail0 wmem1 m1 hw1Len0 hw1Pres0 hm1
                    · ftactic => exact hfail0 wmem1 m1 hw1Len0 hw1Pres0 hm1
                    · ftactic => exact hfail0 wmem1 m1 hw1Len0 hw1Pres0 hm1
                    · ftactic => exact hfail0 wmem1 m1 hw1Len0 hw1Pres0 hm1
                    · ftactic => exact hfail0 wmem1 m1 hw1Len0 hw1Pres0 hm1
                    · ftactic =>
                        have hIdEq : (rdU32At wmem1 scOff).toNat = nb + st := by
                          have h1 : (rdU32At wmem1 scOff).setWidth 64 =
                              BitVec.ofNat 64 nb + BitVec.ofNat 64 st := ‹_›
                          have h2 := congrArg BitVec.toNat h1
                          have hnbSt64 : nb + st < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans
                            (by rw [Nat.add_assoc]; exact Nat.le_add_left (nb + st) roOff)
                            (Nat.le_trans (dl_roStLeSo L hstLe)
                              (Nat.le_trans (dl_soLeTq L) (dl_tqLeW L))))
                            (dl_wlt64 L)
                          rwa [bv_sw64_nat, ← BitVec.ofNat_add, bv64_ofNat_toNat hnbSt64] at h2
                        let nSrcs := (rdU16At wmem1 (scOff + 4)).toNat
                        have hnSrcs1 : 1 ≤ nSrcs := Nat.pos_of_ne_zero fun hz =>
                          ‹rdU16At wmem1 (scOff + 4) ≠ 0#32›
                            (BitVec.eq_of_toNat_eq (by simpa [nSrcs] using hz))
                        let outK := derivStepOutK wmem1 scOff
                        have houtKLe : outK ≤ 8 := u8_le_of_not_lt (k := 8#32) ‹_›
                        let rhs8 := derivStepRhs wmem1 scOff
                        have hrhsLe : rhs8.toNat ≤ 1 := by
                          dsimp only [rhs8, derivStepRhs]
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
                          exact u8_le_of_not_lt (k := 1#32) ‹_›
                        have hnSrcs16 := rdU16At_lt16 wmem1 (scOff + 4)
                        have hns_lt32 : nSrcs < 2 ^ 32 := Nat.lt_trans hnSrcs16 (by decide)
                        have hok_lt32 : outK < 2 ^ 32 := Nat.lt_of_le_of_lt houtKLe (by decide)
                        have hscEnd : scOff + 12 + 4 * (nSrcs + outK) ≤ outEnd := by
                          have hstep : scOff + (12 + (nSrcs + outK) * 4) ≤ outEnd := ‹_›
                          rwa [Nat.mul_comm (nSrcs + outK) 4, ← Nat.add_assoc] at hstep
                        have hstepSz_eq : (12 : BitVec 64) +
                            ((BitVec.ofNat 32 nSrcs).setWidth 64 +
                              (BitVec.ofNat 32 outK).setWidth 64) * (4 : BitVec 64) =
                            BitVec.ofNat 64 (12 + 4 * (nSrcs + outK)) := by
                          rw [bv32_ofNat_setWidth64 hns_lt32, bv32_ofNat_setWidth64 hok_lt32,
                            show (12 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
                            show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
                            ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm _ 4,
                            ← BitVec.ofNat_add]
                        have hId_bv : rdU32At wmem1 scOff = BitVec.ofNat 32 (nb + st) :=
                          BitVec.eq_of_toNat_eq (by
                            rw [bv32_ofNat_toNat (hIdEq ▸ (rdU32At wmem1 scOff).isLt), hIdEq])
                        have hnSrcs_bv : rdU16At wmem1 (scOff + 4) = BitVec.ofNat 32 nSrcs :=
                          BitVec.eq_of_toNat_eq (bv32_ofNat_toNat hns_lt32).symm
                        have hrhs_bv : BitVec.ofNat 32 (rdU8 wmem1 (scOff + 7)).toNat =
                            rhs8.setWidth 32 :=
                          bv32_ofNat_u8 _ (rdU8 wmem1 (scOff + 7)).toNat_lt
                        rw [hkTail.eq]; unfold vgDerivTailK vgDerivTailSub
                        rw [hId_bv, hnSrcs_bv,
                          show BitVec.ofNat 32 (rdU8 wmem1 (scOff + 6)).toNat =
                            BitVec.ofNat 32 outK from rfl,
                          hrhs_bv, hstepSz_eq, (bv64_ofNat_toNat_id h.cur_vars).symm]
                        exact vg_deriv_outer_tail_wp hRd32 hRd8 hClr hx L hw1Len0 hw1Pres0
                          hPool1 hsoAt1_nat hBaseRow hstLt hIdEq hnSrcs1 rfl houtKLe
                          rfl hrhsLe rfl hscEnd hProv hProvU1 hm1 hfail0
                          (fun proven' wmemNext mNext hpx hwNextLen hwNextPres0 hPoolNext hpU
                              hmNext =>
                            ih (proven', BitVec.ofNat 64 (scOff + (12 + 4 * (nSrcs + outK))),
                                BitVec.ofNat 64 (st + 1), ()) mNext
                              (by dsimp only
                                  rw [hst_bv, bv64_ofNat_toNat (Nat.lt_of_le_of_lt hstLt hns64)]
                                  exact Nat.sub_succ_lt_self ns st hstLt)
                              ⟨st + 1, scOff + (12 + 4 * (nSrcs + outK)), wmemNext, rfl, rfl,
                                hstLt, hpx, Nat.le_trans hscGe (Nat.le_add_right _ _),
                                by rw [← Nat.add_assoc]; exact hscEnd,
                                hwNextLen, hwNextPres0, hPoolNext, hpU, hmNext⟩)
      · ftactic => exact hfail0 wmemCur m' hwLen hPres0 hm'_fold
      · ftactic =>
          have hstEq : st = ns := Nat.le_antisymm hstLe (Nat.le_of_not_lt (by
            have h := ‹¬st % 2 ^ 64 < ns % 2 ^ 64›
            rwa [Nat.mod_eq_of_lt hst64, Nat.mod_eq_of_lt hns64] at h))
          subst hstEq
          refine wp_join_group (fun (xs : Tup Val [i32]) m_ => m_ = m' ∧
              (xs.fst = 1#32 ∨ xs.fst = 2#32) ∧ (xs.fst = 2#32 → proven ≠ 0#32)) ?_ ?_
          · rintro _ ⟨xs, ⟨⟩⟩ m_ ⟨hm_eq, h12, h2⟩
            peel_blocks; sym => fsteps_nogrp; ftactic =>
              refine hPost xs wmemCur m_ hwLen hPres0
                (h12.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
                (fun _ => ⟨hPoolCur, fun h2eq => hProv.elim (fun h0 => absurd h0 (h2 h2eq)) hProvU⟩)
                (hm_eq ▸ hm'_fold)
          · intro Js hJs
            sym =>
              fsteps_nogrp
              · ftactic => exact ⟨rfl, Or.inr rfl, fun _ => ‹_›⟩
              · ftactic => exact ⟨rfl, Or.inl rfl, fun h => by cases h⟩

/-! ## 4. Main Entry Point (`vg_check_deriv_steps_wp`) -/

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
  have hw_lt64 : wmem0.length < 2 ^ 64 := lt64_of_lt32 hwlt
  have hnb_lt : nb < 2 ^ 32 := (rdU32At _ _).isLt
  have hns_lt : ns < 2 ^ 32 := (rdU32At _ _).isLt
  have houtEnd_lt32 : outEnd < 2 ^ 32 := Nat.lt_of_le_of_lt hLay.out_in_bytes hLay.bytes_lt32
  have htq_le_bytes : tqOff ≤ memBytes.toNat :=
    Nat.le_trans (Nat.le_add_right tqOff 64) hLay.sc_in_bytes
  have hL : DerivLayout baseOff outEnd roOff soOff tqOff tqCap nb ns wmem0.length :=
    ⟨hwlt,
      Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (12 * nc)) (Nat.le_add_right _ (16 * nbev)))
        hLay.hdr_le_out,
      Nat.le_trans (le_align_up outEnd 16 (by decide)) (Nat.le_add_right scBase _),
      by rw [Nat.add_assoc]; exact Nat.add_le_add_left (le_align_up (nb + ns) 4 (by decide)) _,
      Nat.le_refl _,
      Nat.le_trans (Nat.add_le_add_left (Nat.mul_div_le (memBytes.toNat - tqOff) 4) tqOff)
        ((Nat.add_sub_of_le htq_le_bytes).symm ▸ hLay.bytes_le_cap)⟩
  have hout32_fit : outOff.toNat + 32 ≤ wmem0.length :=
    Nat.le_trans (Nat.add_le_add_left hLay.outLen_ge32 _)
      (Nat.le_trans hLay.out_in_bytes hLay.bytes_le_cap)
  have hfit (k : Nat) (hk : k + 4 ≤ 32) : outOff.toNat + k + 4 ≤ wmem0.length :=
    add_add_le hk hout32_fit
  have hrk (k : Nat) (hk : k ≤ 32) : (outOff + BitVec.ofNat 64 k).toNat = outOff.toNat + k :=
    bv64_add_nat_k outOff k
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left hk _) hout32_fit) hw_lt64)
  refine FC.Ext.func_wp_eq (vgDerivEntrySlice_eq hp memBase memBytes outOff) ?_
  refine wp_slice_opaque (k0 := vgDerivOuterLoopK memBase) rfl fun kLoop hkLoop => ?_
  unfold vgDerivEntrySlice
  have hr8 : (outOff + 8).toNat = outOff.toNat + 8 := hrk 8 (by decide)
  have hr12 : (outOff + 12).toNat = outOff.toNat + 12 := hrk 12 (by decide)
  have hr16 : (outOff + 16).toNat = outOff.toNat + 16 := hrk 16 (by decide)
  have hr20 : (outOff + 20).toNat = outOff.toNat + 20 := hrk 20 (by decide)
  have hr24 : (outOff + 24).toNat = outOff.toNat + 24 := hrk 24 (by decide)
  unfold SearchPrepMem at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      change (DerivPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m at hm
      refine prep_vg_rd32 hRd32 (hr8.symm ▸ hfit 8 (by decide)) hw_lt64 hm ?_
      sym => fsteps_nogrp; ftactic =>
        refine prep_vg_rd32 hRd32 (hr12.symm ▸ hfit 12 (by decide)) hw_lt64 hm ?_
        sym => fsteps_nogrp; ftactic =>
          refine prep_vg_rd32 hRd32 (hr16.symm ▸ hfit 16 (by decide)) hw_lt64 hm ?_
          sym => fsteps_nogrp; ftactic =>
            refine prep_vg_rd32 hRd32 (hr20.symm ▸ hfit 20 (by decide)) hw_lt64 hm ?_
            sym => fsteps_nogrp; ftactic =>
              refine prep_vg_rd32 hRd32 (hr24.symm ▸ hfit 24 (by decide)) hw_lt64 hm ?_
              unfold DerivPrepMem SearchPrepMem at hm
              sym =>
                fsteps_nogrp
                ftactic =>
                  dsimp only
                  have hz32 {off val : Nat}
                      (hv : (rdU32At wmem0 (outOff.toNat + off)).toNat = val) :
                      (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 = BitVec.ofNat 64 val :=
                    BitVec.eq_of_toNat_eq (by simp [hv])
                  have hsteps_bv : BitVec.ofNat 64 outOff.toNat + 32 +
                      BitVec.ofNat 64 nb * 32 + BitVec.ofNat 64 nc * 12 +
                      BitVec.ofNat 64 nbev * 16 = BitVec.ofNat 64 stepsOff := by
                    apply BitVec.eq_of_toNat_eq
                    simp [stepsOff, vxgStepsOff, BitVec.toNat_add, BitVec.toNat_mul,
                      BitVec.toNat_ofNat, Nat.mul_comm]
                  have hsc_bv : BitVec.ofNat 64 outEnd + 15 &&& ~~~15 = BitVec.ofNat 64 scBase := by
                    simpa [scBase, vxgScBase, outLen, outEnd] using
                      bv64_align_up_pow2 (n := outEnd) (k := 4) (by decide)
                        (Nat.lt_trans (Nat.add_lt_add_right houtEnd_lt32 15) (by decide))
                  have hroSz_bv : (BitVec.ofNat 64 nb + BitVec.ofNat 64 ns + 3) &&& ~~~3 =
                      BitVec.ofNat 64 roSz := by
                    rw [← BitVec.ofNat_add]
                    simpa [roSz, vxgRowOkSz] using
                      bv64_align_up_pow2 (n := nb + ns) (k := 2) (by decide)
                        (Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add hnb_lt hns_lt) 3)
                          (by decide))
                  have hsoAddr_bv : memBase + BitVec.ofNat 64 roOff + BitVec.ofNat 64 roSz =
                      memBase + BitVec.ofNat 64 soOff := by
                    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
                  have htqCap_bv :
                      ((memBase + memBytes) - (memBase + BitVec.ofNat 64 tqOff)) >>> (2 : Nat) =
                      BitVec.ofNat 64 tqCap :=
                    bv64_sub_shr2_eq (memBase := memBase) (memBytes := memBytes) htq_le_bytes
                  rw [hkLoop.eq]; unfold vgDerivOuterLoopK
                  rw [hr8, hr12, hr16, hr20, hr24,
                    hz32 (rfl : _ = nb), hz32 (rfl : _ = nc), hz32 (rfl : _ = nbev),
                    hz32 (rfl : _ = ns), hz32 (rfl : _ = outLen),
                    (bv64_ofNat_toNat_id outOff).symm, hsteps_bv,
                    show BitVec.ofNat 64 outOff.toNat + BitVec.ofNat 64 outLen =
                      BitVec.ofNat 64 outEnd from (BitVec.ofNat_add _ _).symm,
                    show BitVec.ofNat 64 outOff.toNat + (32 : BitVec 64) =
                      BitVec.ofNat 64 baseOff from (BitVec.ofNat_add outOff.toNat 32).symm,
                    hsc_bv, hroSz_bv,
                    show memBase + BitVec.ofNat 64 scBase + BitVec.ofNat 64 nb * 4 =
                      memBase + BitVec.ofNat 64 roOff from bv64_base_add_mul4 memBase scBase nb,
                    hsoAddr_bv,
                    show memBase + BitVec.ofNat 64 soOff + BitVec.ofNat 64 ns * 4 =
                      memBase + BitVec.ofNat 64 tqOff from bv64_base_add_mul4 memBase soOff ns,
                    htqCap_bv]
                  change (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m at hm
                  exact vg_deriv_outer_loop_wp hRd32 hRd8 hClr hx hL hLay.hdr_le_out
                    (lt64_of_lt32 hns_lt) hBaseRow hm hPost

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
