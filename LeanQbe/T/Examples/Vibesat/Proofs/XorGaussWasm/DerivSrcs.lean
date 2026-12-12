/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_clear_marks
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Derivation Source & Output Loop Helpers (`Vibesat.Proofs.XorGaussWasm.DerivSrcs`)

WP lemmas for the output-clearing loop (`vg_deriv_out_loop_wp`) and source-aggregation loop
(`vg_deriv_srcs_loop_wp`, splitting base vs. prior-step cases) of `vg_check_deriv_steps`.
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
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

/-! ## 1. Small Pure BitVec & Decoder Helpers -/

public theorem bv8_zext32_xor (a b : BitVec 8) :
    (a.setWidth 32 ^^^ b.setWidth 32) = (a ^^^ b).setWidth 32 := by
  ext i _; simp

public theorem rdU16At_ofNat16_setWidth (wmem : List UInt8) (off : Nat) :
    (BitVec.ofNat 16 (rdU16At wmem off).toNat).setWidth 32 = rdU16At wmem off := by
  have := rdU16At_lt16 wmem off; wnf_omega

private theorem src_load_vals_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrkCur : List (BitVec 8)} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 64} {k : Val i8 → Expr Val Cont rs}
    (hv : v.toNat < vs.values.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (vs.values[v.toNat]'hv)) m) :
    wp Γ Q X (.load i8 (.var (h.values + v)) k) m := by
  rw [wp_load]
  exact ⟨_, searchPrepMem_load_vals (R := wasmMemBytes memBase wmem ⋆ R) hv
    (sep_cast hm (by ac_rfl)), hk⟩

private theorem src_load_mrk_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrkCur : List (BitVec 8)} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 64} {k : Val i8 → Expr Val Cont rs}
    (hv : v.toNat < mrkCur.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (mrkCur[v.toNat]'hv)) m) :
    wp Γ Q X (.load i8 (.var (h.mark + v)) k) m := by
  rw [wp_load]
  exact ⟨_, searchPrepMem_load_mrk (R := wasmMemBytes memBase wmem ⋆ R) hv
    (sep_cast hm (by ac_rfl)), hk⟩

private theorem src_store_mrk_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrkCur : List (BitVec 8)} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 64} (val : BitVec 8) {k : Expr Val Cont rs}
    (hv : v.toNat < mrkCur.length)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : (SearchPrepMem hp h ext (vs.set .mark (mrkCur.set v.toNat val)) ⋆
        wasmMemBytes memBase wmem ⋆ R) (storeMem m i8 (h.mark + v) val) →
      wp Γ Q X k (storeMem m i8 (h.mark + v) val)) :
    wp Γ Q X (.store (t := i8) (.var val) (.var (h.mark + v)) k) m := by
  obtain ⟨hok, hst⟩ := searchPrepMem_store_mrk (R := wasmMemBytes memBase wmem ⋆ R) val hv
    (sep_cast hm (by ac_rfl))
  rw [wp_store]
  exact ⟨hok, hk (sep_cast hst (by ac_rfl))⟩

private theorem src_lt_of_ult_true {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem src_le_of_ult_false {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using h

private theorem src_lt_of_ule_false {w : Nat} {a b : BitVec w} (h : BitVec.ule b a = false) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] using h

private theorem src_load_u8_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase addr : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrkCur : List (BitVec 8)} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i8 → Expr Val Cont rs}
    (hoff : off + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 8 (rdU8 wmem off).toNat)) m) :
    wp Γ Q X (.load i8 (.var addr) k) m := by
  have hm' : (wasmMemBytes memBase wmem ⋆
      (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [wp_load]
  exact ⟨_, load_wmem_u8_at hoff hw64 haddr hm', hk⟩

private theorem src_load_u16_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase addr : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrkCur : List (BitVec 8)} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i16 → Expr Val Cont rs}
    (hoff : off + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 16 (rdU16At wmem off).toNat)) m) :
    wp Γ Q X (.load i16 (.var addr) k) m := by
  have hm' : (wasmMemBytes memBase wmem ⋆
      (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [wp_load]
  exact ⟨_, load_wmem_u16_at hoff hw64 haddr hm', hk⟩

private theorem src_load_u32_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase addr : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {mrkCur : List (BitVec 8)} {wmem : List UInt8} {off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Val i32 → Expr Val Cont rs}
    (hoff : off + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (rdU32At wmem off)) m) :
    wp Γ Q X (.load i32 (.var addr) k) m := by
  have hm' : (wasmMemBytes memBase wmem ⋆
      (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R)) m := sep_cast hm (by ac_rfl)
  rw [wp_load]
  exact ⟨_, load_wmem_u32_at hoff hw64 haddr hm', hk⟩

/-! ## 2. Output-Clearing Loop (`vg_deriv_out_loop_wp`) -/

local macro "mkOp" c:term:arg args:term:arg : term =>
  `({ sig := _, code := $c, args := $args })

@[expose] public def vgDerivOutLoopExpr (memBase tqAddr mrkPtr tcnt ovBase : Val i64)
    (outK : Val i32) (pVals curVars : Val i64) (afterLoop : Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .group (fun Js_2 =>
    .cons (fun (p_79 : Tup Val [i32, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl) (.var p_79.snd.fst, .var outK, ())) fun p_80 =>
      .jnz (.var p_80.fst)
        (.let_ (mkOp (.zext 32 64) (.var p_79.snd.fst, ())) fun p_81 =>
         .let_ (mkOp (.mul i64) (.var p_81.fst, .imm 4#64, ())) fun p_82 =>
         .let_ (mkOp (.add i64) (.var ovBase, .var p_82.fst, ())) fun p_83 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
           (.var memBase, .var p_83.fst, ()) fun p =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var mrkPtr, .var tqAddr, .var tcnt, ()) fun (_ : Tup Val []) =>
               .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_84 =>
         .let_ (mkOp (.cmp .uge i64 .bool rfl) (.var p_84.fst, .var curVars, ())) fun p_85 =>
         .jnz (.var p_85.fst) (.jump Js.fst ())
           (.group (fun _Js_3 =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_86 =>
                .let_ (mkOp (.sext 32 64) (.imm 1#32, ())) fun p_87 =>
                .let_ (mkOp (.shl i64) (.var p_86.fst, .var p_87.fst, ())) fun p_88 =>
                .let_ (mkOp (.add i64) (.var pVals, .var p_88.fst, ())) fun p_89 =>
                .load i8 (.var p_89.fst) fun ld =>
                .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_90 =>
                .let_ (mkOp (.sext 8 32) (.var ld, ())) fun p_91 =>
                .let_ (mkOp (.sext 8 32) (.var p_90.fst, ())) fun p_92 =>
                .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_91.fst, .var p_92.fst, ())) fun p_93 =>
                .jnz (.var p_93.fst) (.jump Js.fst ())
                  (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_94 =>
                   .let_ (mkOp (.add i64) (.var mrkPtr, .var p_94.fst, ())) fun p_95 =>
                   .load i8 (.var p_95.fst) fun ld =>
                   .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_96 =>
                   .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_97 =>
                   .let_ (mkOp (.zext 8 32) (.var p_96.fst, ())) fun p_98 =>
                   .let_ (mkOp (.cmp .ne i32 .bool rfl) (.var p_97.fst, .var p_98.fst, ()))
                     fun p_99 =>
                   .jnz (.var p_99.fst) (.jump Js.fst ())
                     (.let_ (mkOp (.zext 32 64) (.var p.fst, ())) fun p_100 =>
                      .let_ (mkOp (.add i64) (.var mrkPtr, .var p_100.fst, ())) fun p_101 =>
                      .let_ (mkOp (.trunc 32 8) (.imm 0#32, ())) fun p_102 =>
                      .store (t := i8) (.var p_102.fst) (.var p_101.fst)
                        (.let_ (mkOp (.add i32) (.var p_79.snd.fst, .imm 1#32, ())) fun p_103 =>
                         .jump Js_2.fst (.var p.fst, .var p_103.fst, ()))))) .nil)
            fun Js_3 =>
            .let_ (mkOp (.cmp .ugt i32 .bool rfl) (.var p_79.snd.fst, .imm 0#32, ())) fun p_86 =>
            .jnz (.var p_86.fst)
              (.let_ (mkOp (.cmp .ule i32 .bool rfl) (.var p.fst, .var p_79.fst, ())) fun p =>
               .jnz (.var p.fst) (.jump Js.fst ()) (.jump Js_3.fst ()))
              (.jump Js_3.fst ())))
        afterLoop) .nil) fun Js_2 => .jump Js_2.fst (.imm 0#32, .imm 0#32, ())

public theorem vg_deriv_out_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff nb tqOff tcnt ovOff : Nat}
    {outK : BitVec 32} {rhs : BitVec 8}
    {mrkInit : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (htqEnd : tqOff + 4 * tcnt ≤ wmem0.length)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hovEnd : ovOff + 4 * outK.toNat ≤ wmem0.length)
    (_hrhs : rhs.toNat ≤ 1)
    (hmrkLen : mrkInit.length = h.max_vars.toNat)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkInit[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkInit[v]? = vs.mark[v]?)
    (hxorInit : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkInit α h.cur_vars.toNat = (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkInit) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Q (0#32, ()) m')
    (hAfter : ∀ (mrkEnd : List (BitVec 8)) (mAfter : Mem 64),
      let ovs := (List.range outK.toNat).map fun oi => (rdU32At wmem (ovOff + 4 * oi)).toNat
      List.Pairwise (fun a b => a < b) ovs →
      (∀ v ∈ ovs, v < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        (xorMrkSum mrkEnd α h.cur_vars.toNat != xorEvalVars α ovs) = (rhs == 1#8)) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmem ⋆ R) mAfter →
      wp Γ Q X afterLoop mAfter) :
    wp Γ Q X
      (vgDerivOutLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark
        (BitVec.ofNat 64 tcnt) (BitVec.ofNat 64 ovOff) outK
        h.values (BitVec.ofNat 64 h.cur_vars.toNat) afterLoop) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hmv_lt := hx.bounds.dense.max_vars_lt
  have hcv_lt64 : h.cur_vars.toNat < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat :=
    hx.lens .values preprocessArrs_has_values
  let ovs : List Nat := (List.range outK.toNat).map fun oi => (rdU32At wmem (ovOff + 4 * oi)).toNat
  let Inv : Tup Val [i32, i32] → Mem 64 → Prop := fun (prev, oi32, ()) m' =>
    ∃ (oi : Nat) (mrkCur : List (BitVec 8)),
      oi32 = BitVec.ofNat 32 oi ∧ oi ≤ outK.toNat ∧
      (0 < oi → prev.toNat = (rdU32At wmem (ovOff + 4 * (oi - 1))).toNat) ∧
      List.Pairwise (fun a b => a < b) (ovs.take oi) ∧
      (∀ v ∈ ovs.take oi, v < h.cur_vars.toNat) ∧
      mrkCur.length = h.max_vars.toNat ∧
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8) ∧
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?) ∧
      (∀ α, CNF.Sat α (cnfOfClauses F_cur) →
        (xorMrkSum mrkCur α h.cur_vars.toNat != xorEvalVars α (ovs.take oi)) = (rhs == 1#8)) ∧
      (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m'
  unfold vgDerivOutLoopExpr
  refine wp_loop_inv Inv (fun (_, oi32, ()) _ => outK.toNat - oi32.toNat) ?_ ?_
  · intro _ hJ
    t_wp_unfold
    exact hJ (0#32, 0#32, ()) m ⟨0, mrkInit, rfl, Nat.zero_le _, fun h0 => by omega, by simp,
      fun _ h0 => by simp at h0, hmrkLen, hmrkZeroOut, hmrkTail,
      fun α hα => by simp [hxorInit α hα], hm⟩
  · rintro _ ⟨prev, oi32, ⟨⟩⟩ m' hInv ih
    rcases hInv with ⟨oi, mrkCur, rfl, hoiLe, hprevEq, hpairC, hovLtC, hmrkLenC, hmrkZeroC,
      hmrkTailC, hxorC, hm'_fold⟩
    have hoi_lt32 : oi < 2 ^ 32 := Nat.lt_of_le_of_lt hoiLe outK.isLt
    have hoi_bv : (BitVec.ofNat 32 oi).toNat = oi := Nat.mod_eq_of_lt hoi_lt32
    peel_blocks
    t_wp_unfold
    refine ⟨fun hoi_ult => ?_, fun hoi_ge => ?_⟩
    · have hoi_lt : oi < outK.toNat := by
        simpa only [BitVec.ult, decide_eq_true_eq, hoi_bv] using hoi_ult
      have haddr_ov : BitVec.ofNat 64 ovOff + (BitVec.ofNat 32 oi).setWidth 64 * 4#64 =
          BitVec.ofNat 64 (ovOff + 4 * oi) := by wnf_omega
      rw [haddr_ov]
      refine prep_vg_rd32 hRd32
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by omega) hm'_fold ?_
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ovOff + 4 * oi < 2 ^ 64)]
      let v32 := rdU32At wmem (ovOff + 4 * oi)
      refine wp_join_group (fun (_ : Tup Val []) mFail =>
          (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) mFail)
        (fun _ _ mFail hmFail => by
          t_wp_unfold
          exact vg_clear_marks_deriv_step hClr hx hwlen hpres (by omega) (by omega)
            hmrkLenC hmrkZeroC hmrkTailC htqLt hmFail hFail)
        fun Js hJs => ?_
      t_wp_unfold
      refine ⟨fun _ => hJs () m' hm'_fold, fun hv_ult => ?_⟩
      have hv_lt_cv : v32.toNat < h.cur_vars.toNat := by
        have hlt := src_lt_of_ule_false hv_ult
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v32.isLt (by decide)),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt64] at hlt
        exact hlt
      have hv_lt_mv : v32.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hv_lt_cv hcm
      refine wp_join_group (fun (_ : Tup Val []) mOk => (0 < oi → prev < v32) ∧ mOk = m')
        (fun _ _ mOk ⟨hinc, hmEq⟩ => ?_) (fun Js_3 hJs_3 => ?_)
      · subst mOk
        have haddr_vals :
            (v32.setWidth 64 <<< ((BitVec.signExtend 64 1#32).toNat % 64)) =
              BitVec.ofNat 64 (2 * v32.toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        have hvals_lt : (BitVec.ofNat 64 (2 * v32.toNat)).toNat < vs.values.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * v32.toNat < 2 ^ 64), hvals_len]
          omega
        have hv64_nat : (v32.setWidth 64).toNat = v32.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v32.isLt (by decide))]
        have hv64_lt : (v32.setWidth 64).toNat < mrkCur.length := by
          rw [hv64_nat, hmrkLenC]; exact hv_lt_mv
        t_wp_unfold
        rw [haddr_vals]
        have hld_vals := searchPrepMem_load_vals (R := wasmMemBytes memBase wmem ⋆ R) hvals_lt
          (sep_cast hm'_fold (by ac_rfl))
        have hld_mrk := searchPrepMem_load_mrk (R := wasmMemBytes memBase wmem ⋆ R) hv64_lt
          (sep_cast hm'_fold (by ac_rfl))
        obtain ⟨hst_ok, hst_m⟩ := searchPrepMem_store_mrk
          (R := wasmMemBytes memBase wmem ⋆ R) 0#8 hv64_lt (sep_cast hm'_fold (by ac_rfl))
        refine ⟨_, hld_vals, fun _ => hJs () m' hm'_fold, fun _ =>
          ⟨_, hld_mrk, fun _ => hJs () m' hm'_fold, fun hmrk_eq => ⟨hst_ok, ?_⟩⟩⟩
        have hmNext : (SearchPrepMem hp h ext (vs.set .mark (mrkCur.set v32.toNat 0#8)) ⋆
            wasmMemBytes memBase wmem ⋆ R) (storeMem m' i8 (h.mark + v32.setWidth 64) 0#8) := by
          rw [hv64_nat] at hst_m; exact sep_cast hst_m (by ac_rfl)
        have hmrk1 : mrkCur[v32.toNat]'(by omega) = 1#8 := by
          have h1 : (mrkCur[v32.toNat]'(by omega)).setWidth 32 = 1#32 := by
            have h0 : (mrkCur[(v32.setWidth 64).toNat]'hv64_lt).setWidth 32 = 1#32 :=
              hmrk_eq.trans rfl
            simpa only [hv64_nat] using h0
          apply BitVec.eq_of_toNat_eq
          have ht := congrArg BitVec.toNat h1
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
          have h8lt : (mrkCur[v32.toNat]'(by omega)).toNat < 2 ^ 32 :=
            Nat.lt_trans (BitVec.isLt _) (by decide)
          simpa [Nat.mod_eq_of_lt h8lt] using ht
        let mrkNext := mrkCur.set v32.toNat 0#8
        let mNext := storeMem m' i8 (h.mark + v32.setWidth 64) 0#8
        have hinc_nat : ∀ k (hk : k < oi), ovs[k]'(by simp [ovs]; omega) < v32.toNat := by
          intro k hk
          have hprev_lt : prev.toNat < v32.toNat := BitVec.lt_def.mp (hinc (by omega))
          have hpk : ovs[k]'(by simp [ovs]; omega) ≤ prev.toNat := by
            have hpl := hprevEq (by omega)
            rw [hpl]
            by_cases hkeq : k = oi - 1
            · subst hkeq; simp [ovs]
            · have hk1 : k < oi - 1 := by omega
              have hrel := List.pairwise_iff_getElem.mp hpairC
              have hlt' := hrel k (oi - 1)
                (by simp [List.length_take, ovs]; omega)
                (by simp [List.length_take, ovs]; omega) hk1
              dsimp only [ovs] at hlt' ⊢
              simp only [List.getElem_take, List.getElem_map, List.getElem_range] at hlt' ⊢
              exact Nat.le_of_lt hlt'
          omega
        have hovs_succ : ovs.take (oi + 1) = ovs.take oi ++ [v32.toNat] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ovs]; omega),
            Option.toList_some]
          simp [ovs, v32]
        have hpair' : List.Pairwise (fun a b => a < b) (ovs.take (oi + 1)) := by
          rw [hovs_succ, List.pairwise_append]
          refine ⟨hpairC, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
          simp only [List.length_take, ovs, List.length_map, List.length_range] at hk
          simp only [List.getElem_take]
          exact hinc_nat k (by omega)
        have hovLt' : ∀ v ∈ ovs.take (oi + 1), v < h.cur_vars.toNat := by
          rw [hovs_succ]; intro v hv
          rcases List.mem_append.mp hv with h1 | h2
          · exact hovLtC v h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hv_lt_cv
        have hmrkLen' : mrkNext.length = h.max_vars.toNat := by simp [mrkNext, hmrkLenC]
        have hmrkZero' : ∀ v < h.cur_vars.toNat,
            (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) →
            mrkNext[v]?.getD 0#8 = 0#8 := by
          intro v hv hnot
          by_cases hveq : v = v32.toNat
          · subst hveq
            simp [mrkNext, List.getElem?_set_self (by omega : v32.toNat < mrkCur.length)]
          · rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hveq)]
            exact hmrkZeroC v hv hnot
        have hmrkTail' : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat →
            mrkNext[v]? = vs.mark[v]? := by
          intro v hv1 hv2
          have hne : v ≠ v32.toNat := by omega
          rw [show mrkNext[v]? = mrkCur[v]? from List.getElem?_set_ne (Ne.symm hne)]
          exact hmrkTailC v hv1 hv2
        have hxor' : ∀ α, CNF.Sat α (cnfOfClauses F_cur) →
            (xorMrkSum mrkNext α h.cur_vars.toNat != xorEvalVars α (ovs.take (oi + 1))) =
              (rhs == 1#8) := by
          intro α hα
          have hclear := xorMrkSum_clear1 mrkCur α hv_lt_cv
            (by rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hmrk1)
          rw [hovs_succ, xorEvalVars_append, xorEvalVars_singleton,
            show mrkNext = mrkCur.set v32.toNat 0#8 from rfl, hclear]
          have hbase := hxorC α hα
          cases hx1 : xorMrkSum mrkCur α h.cur_vars.toNat <;>
            cases hx2 : xorEvalVars α (ovs.take oi) <;>
            cases hαv : α v32.toNat <;>
            cases hrhs1 : (rhs == 1#8) <;> simp_all
        have hoi_succ : BitVec.ofNat 32 oi + 1#32 = BitVec.ofNat 32 (oi + 1) := by wnf_omega
        rw [hoi_succ]
        exact ih (v32, BitVec.ofNat 32 (oi + 1), ()) mNext
          (by dsimp only; rw [hoi_bv, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : oi + 1 < 2 ^ 32)]; omega)
          ⟨oi + 1, mrkNext, rfl, hoi_lt, fun _ => by simp [v32], hpair', hovLt', hmrkLen',
            hmrkZero', hmrkTail', hxor', hmNext⟩
      · t_wp_unfold
        refine ⟨fun _ => ?_, fun hoi0 => hJs_3 () m' ⟨fun h => absurd h (by
          have h0 := src_le_of_ult_false hoi0
          rw [hoi_bv, show (0#32 : BitVec 32).toNat = 0 from rfl] at h0; omega), rfl⟩⟩
        refine ⟨fun _ => hJs () m' hm'_fold, fun hgt => ?_⟩
        refine hJs_3 () m' ⟨fun _ => ?_, rfl⟩
        exact BitVec.lt_def.mpr (src_lt_of_ule_false hgt)
    · have hoi_ge' : outK.toNat ≤ oi := by
        have hge := src_le_of_ult_false hoi_ge
        rw [hoi_bv] at hge; exact hge
      have hoi_eq : oi = outK.toNat := Nat.le_antisymm hoiLe hoi_ge'
      subst hoi_eq
      have htake : ovs.take outK.toNat = ovs := List.take_of_length_le (by simp [ovs])
      rw [htake] at hpairC hovLtC hxorC
      exact hAfter mrkCur m' hpairC hovLtC hmrkLenC hmrkZeroC hmrkTailC hxorC hm'_fold

/-! ## 3. Source-Aggregation Loop (`vg_deriv_srcs_loop_wp`) -/

@[expose] public def vgDerivSrcsLoopExpr
    (memBase baseOff roAddr soAddr tqAddr tqCap pMark nb stepCur : Val i64)
    (nSrcs outId : Val i32)
    (afterLoop : Val i32 → Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  .group (fun Js_1 =>
    .cons (fun (p_72 : Tup Val [i32, i64, i32, i32]) =>
      .let_ (mkOp (.cmp .ult i32 .bool rfl)
          (.var p_72.snd.snd.snd.fst, .var nSrcs, ())) fun p_73 =>
      .jnz (.var p_73.fst)
        (.let_ (mkOp (.add i64) (.var stepCur, .imm 12#64, ())) fun p_74 =>
         .let_ (mkOp (.zext 32 64) (.var p_72.snd.snd.snd.fst, ())) fun p_75 =>
         .let_ (mkOp (.mul i64) (.var p_75.fst, .imm 4#64, ())) fun p_76 =>
         .let_ (mkOp (.add i64) (.var p_74.fst, .var p_76.fst, ())) fun p_77 =>
         .call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
           (.var memBase, .var p_77.fst, ()) fun p_78 =>
         .group (fun _Js =>
           .cons (fun (_ : Tup Val []) =>
             .call (as := [i64, i64, i64]) (bs := []) "vg_clear_marks"
               (.var pMark, .var tqAddr, .var p_72.snd.fst, ())
               fun (_ : Tup Val []) => .ret (.imm 0#32, ())) .nil) fun Js =>
         .let_ (mkOp (.cmp .uge i32 .bool rfl)
             (.var p_78.fst, .var outId, ())) fun p_79 =>
         .jnz (.var p_79.fst) (.jump Js.fst ())
           (.group (fun _Js_2 =>
              .cons (fun (_ : Tup Val []) =>
                .let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_80 =>
                .let_ (mkOp (.add i64) (.var roAddr, .var p_80.fst, ())) fun p_82 =>
                .load i8 (.var p_82.fst) fun ld =>
                .let_ (mkOp (.trunc 32 8) (.imm 1#32, ())) fun p_83 =>
                .let_ (mkOp (.zext 8 32) (.var ld, ())) fun p_84 =>
                .let_ (mkOp (.zext 8 32) (.var p_83.fst, ())) fun p_85 =>
                .let_ (mkOp (.cmp .ne i32 .bool rfl)
                    (.var p_84.fst, .var p_85.fst, ())) fun p_86 =>
                .jnz (.var p_86.fst) (.jump Js.fst ())
                  (.group (fun _Js =>
                     .cons (fun (p : Tup Val [i32, i64]) =>
                       .let_ (mkOp (.add i32)
                           (.var p_72.snd.snd.snd.fst, .imm 1#32, ())) fun p_87 =>
                       .jump Js_1.fst
                         (.var p.fst, .var p.snd.fst, .var p_78.fst, .var p_87.fst, ()))
                     .nil) fun Js =>
                   .let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_87 =>
                   .let_ (mkOp (.cmp .ult i64 .bool rfl)
                       (.var p_87.fst, .var nb, ())) fun p_88 =>
                   .jnz (.var p_88.fst)
                     (.let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_89 =>
                      .let_ (mkOp (.mul i64) (.var p_89.fst, .imm 32#64, ())) fun p_90 =>
                      .let_ (mkOp (.add i64) (.var baseOff, .var p_90.fst, ())) fun p_91 =>
                      .let_ (mkOp (.add i64) (.var p_91.fst, .imm 1#64, ())) fun p_92 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_92.fst, ()) fun p_93 =>
                      .let_ (mkOp (.add i64) (.var p_91.fst, .imm 2#64, ())) fun p_94 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_94.fst, ()) fun p_95 =>
                      .let_ (mkOp (.xor i32)
                          (.var p_72.fst, .var p_95.fst, ())) fun p_96 =>
                      vgDerivBaseToggleLoopExpr memBase tqAddr pMark tqCap p_91.fst p_93.fst
                        (fun p_tcnt => .jump Js.fst (.var p_96.fst, .var p_tcnt, ()))
                        p_72.snd.fst)
                     (.let_ (mkOp (.zext 32 64) (.var p_78.fst, ())) fun p_89 =>
                      .let_ (mkOp (.sub i64) (.var p_89.fst, .var nb, ())) fun p_90 =>
                      .let_ (mkOp (.mul i64) (.var p_90.fst, .imm 4#64, ())) fun p_91 =>
                      .let_ (mkOp (.add i64) (.var soAddr, .var p_91.fst, ())) fun p_92 =>
                      .load i32 (.var p_92.fst) fun ld =>
                      .let_ (mkOp (.zext 32 64) (.var ld, ())) fun p_93 =>
                      .let_ (mkOp (.add i64) (.var memBase, .var p_93.fst, ())) fun p_94 =>
                      .let_ (mkOp (.add i64) (.var p_94.fst, .imm 4#64, ())) fun p_95 =>
                      .load i16 (.var p_95.fst) fun ld =>
                      .let_ (mkOp (.zext 16 32) (.var ld, ())) fun p_96 =>
                      .let_ (mkOp (.add i64) (.var p_93.fst, .imm 6#64, ())) fun p_97 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_97.fst, ()) fun p_98 =>
                      .let_ (mkOp (.add i64) (.var p_93.fst, .imm 7#64, ())) fun p_99 =>
                      .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
                        (.var memBase, .var p_99.fst, ()) fun p_100 =>
                      .let_ (mkOp (.xor i32)
                          (.var p_72.fst, .var p_100.fst, ())) fun p_101 =>
                      .let_ (mkOp (.add i64) (.var p_93.fst, .imm 12#64, ())) fun p_102 =>
                      .let_ (mkOp (.zext 32 64) (.var p_96.fst, ())) fun p_103 =>
                      .let_ (mkOp (.mul i64) (.var p_103.fst, .imm 4#64, ())) fun p_104 =>
                      .let_ (mkOp (.add i64) (.var p_102.fst, .var p_104.fst, ())) fun p_105 =>
                      vgDerivToggleLoopExpr false memBase tqAddr pMark tqCap p_105.fst p_98.fst
                        (fun p_tcnt => .jump Js.fst (.var p_101.fst, .var p_tcnt, ()))
                        p_72.snd.fst))) .nil) fun Js_2 =>
            .let_ (mkOp (.cmp .ugt i32 .bool rfl)
                (.var p_72.snd.snd.snd.fst, .imm 0#32, ())) fun p =>
            .jnz (.var p.fst)
              (.let_ (mkOp (.cmp .ule i32 .bool rfl)
                  (.var p_78.fst, .var p_72.snd.snd.fst, ())) fun p =>
               .jnz (.var p.fst) (.jump Js.fst ()) (.jump Js_2.fst ()))
              (.jump Js_2.fst ())))
        (afterLoop p_72.fst p_72.snd.fst)) .nil)
    fun Js_1 => .jump Js_1.fst (.imm 0#32, .imm 0#64, .imm 0#32, .imm 0#32, ())

private theorem vg_deriv_srcs_base_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {baseOff roOff tqOff tqCap nb tcnt src : Nat}
    {parity8 : BitVec 8} {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont [i32, i64]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (hBaseOut : baseOff + 32 * nb ≤ roOff)
    (hroFit : roOff + nb ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcntLe : tcnt ≤ tqCap)
    (hsrcLt : src < nb)
    (hBaseRow : let k := baseRecK wmem0 baseOff src
      let vs := baseRecVars wmem0 baseOff src
      let rhs := baseRecRhs wmem0 baseOff src
      1 ≤ k ∧ k ≤ 5 ∧ rhs.toNat ≤ 1 ∧ (∀ v ∈ vs, v < h.cur_vars.toNat) ∧
        XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8))
    (hpar8 : parity8.toNat ≤ 1)
    (hxorInit : ∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkCur α h.cur_vars.toNat = (parity8 == 1#8))
    (hmrkLen : mrkCur.length = h.max_vars.toNat)
    (hmrkDom : ∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hCont : ∀ (parity8' : BitVec 8) (tcnt' : Nat) (mrk' : List (BitVec 8))
      (wmem' : List UInt8) (m' : Mem 64),
      parity8'.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrk' α h.cur_vars.toNat = (parity8' == 1#8)) →
      wmem'.length = wmem0.length →
      tcnt' ≤ tqCap →
      (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmem[i]?) →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrk'.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) → mrk'[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrk'[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrk') ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Js (parity8'.setWidth 32, BitVec.ofNat 64 tcnt', ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var (BitVec.ofNat 64 baseOff +
           (BitVec.ofNat 32 src).setWidth 64 * 32#64 + 1#64), ()) fun p_93 =>
       .let_ (mkOp (.add i64) (.var (BitVec.ofNat 64 baseOff +
           (BitVec.ofNat 32 src).setWidth 64 * 32#64), .imm 2#64, ())) fun p_94 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_94.fst, ()) fun p_95 =>
       .let_ (mkOp (.xor i32) (.var (parity8.setWidth 32), .var p_95.fst, ())) fun p_96 =>
       vgDerivBaseToggleLoopExpr memBase (memBase + BitVec.ofNat 64 tqOff) h.mark
         (BitVec.ofNat 64 tqCap) (BitVec.ofNat 64 baseOff +
           (BitVec.ofNat 32 src).setWidth 64 * 32#64) p_93.fst
         (fun p_tcnt => .jump Js (.var p_96.fst, .var p_tcnt, ()))
         (BitVec.ofNat 64 tcnt)) m := by
  rcases hBaseRow with ⟨_, hkLe5, hrhsLe, hvsLt, hvsSnd⟩
  have hwlen_lt64 : wmem.length < 2 ^ 64 := by omega
  have hrow_fit : baseOff + 32 * src + 32 ≤ roOff := by
    have : 32 * src + 32 ≤ 32 * nb := by omega
    omega
  have hrow_le_w : baseOff + 32 * src + 32 ≤ wmem.length := by omega
  have hrow_off_eq : BitVec.ofNat 64 baseOff + (BitVec.ofNat 32 src).setWidth 64 * 32#64 =
      BitVec.ofNat 64 (baseOff + 32 * src) := by
    have hsrc_lt32 : src < 2 ^ 32 := by omega
    have h64 : baseOff + 32 * src < 2 ^ 64 := by omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mul_comm]
    omega
  have hk_rd_eq : rdU8 wmem (baseOff + 32 * src + 1) = rdU8 wmem0 (baseOff + 32 * src + 1) :=
    rdU8_congr (hpres0 _ (by omega))
  have hrhs_rd_eq : rdU8 wmem (baseOff + 32 * src + 2) = rdU8 wmem0 (baseOff + 32 * src + 2) :=
    rdU8_congr (hpres0 _ (by omega))
  have hk_eq : (rdU8 wmem (baseOff + 32 * src + 1)).toNat = baseRecK wmem0 baseOff src := by
    dsimp only [baseRecK]; rw [hk_rd_eq]
  have hrhs_eq_0 : baseRecRhs wmem baseOff src = baseRecRhs wmem0 baseOff src := by
    dsimp only [baseRecRhs]; rw [hrhs_rd_eq]
  have hvs_eq_0 : baseRecVars wmem baseOff src = baseRecVars wmem0 baseOff src := by
    dsimp only [baseRecVars, baseRecK]
    rw [hk_rd_eq]
    refine List.map_congr_left fun t ht => ?_
    simp only [List.mem_range] at ht
    have ht_lt : t < baseRecK wmem0 baseOff src := ht
    rw [rdU32At_congr fun q hq => hpres0 (baseOff + 32 * src + 12 + 4 * t + q) (by omega)]
  have hk_nat : (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat =
      baseRecK wmem0 baseOff src := by
    have hk256 : (rdU8 wmem (baseOff + 32 * src + 1)).toNat < 2 ^ 32 :=
      Nat.lt_trans (rdU8 _ _).toBitVec.isLt (by decide : 256 < 2 ^ 32)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk256, hk_eq]
  have hvsLt_w : ∀ t < (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat,
      (rdU32At wmem (baseOff + 32 * src + 12 + 4 * t)).toNat < h.cur_vars.toNat := by
    intro t ht
    rw [hk_nat] at ht
    rw [rdU32At_congr fun q hq => hpres0 (baseOff + 32 * src + 12 + 4 * t + q) (by omega)]
    exact hvsLt _ (by
      dsimp only [baseRecVars]
      exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  rw [hrow_off_eq, bv64_add_nat_eq, show (1#64 : BitVec 64).toNat = 1 from rfl]
  refine prep_vg_rd8 hRd8
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hwlen_lt64 hm ?_
  t_wp_unfold
  rw [bv64_add_nat_eq, show (2#64 : BitVec 64).toNat = 2 from rfl]
  refine prep_vg_rd8 hRd8
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hwlen_lt64 hm ?_
  t_wp_unfold
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseOff + 32 * src + 1 < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : baseOff + 32 * src + 2 < 2 ^ 64)]
  have hsrcOff : baseOff + 32 * src + 12 +
      4 * (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat ≤ wmem0.length := by
    rw [hk_nat]; omega
  have hsrcDisj : baseOff + 32 * src + 12 +
      4 * (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat ≤ tqOff := by
    rw [hk_nat]; omega
  have hrhs_8 : BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 2)).toNat =
      (baseRecRhs wmem0 baseOff src).setWidth 32 := by
    rw [← hrhs_eq_0]; dsimp only [baseRecRhs]
    have h256 : (rdU8 wmem (baseOff + 32 * src + 2)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
    rw [bv32_ofNat_u8 _ h256]
  have hxor_parity : (parity8.setWidth 32 ^^^
      BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 2)).toNat) =
      (parity8 ^^^ baseRecRhs wmem0 baseOff src).setWidth 32 := by
    rw [hrhs_8, bv8_zext32_xor]
  rw [hxor_parity]
  have hmv_ge : h.cur_vars.toNat ≤ mrkCur.length := by
    rw [hmrkLen]; exact hx.bounds.dense.cur_vars_le
  have htog := xorVarsSound_of_mrkToggle hrhsLe hvsSnd hvsLt mrkCur parity8 hpar8
    hmv_ge hmrkDom hxorInit
  refine vg_deriv_base_toggle_loop_wp hRd32 hClr hx hwlen hwlt hpres0 hroFit htqFit
    htcntLe hsrcOff hsrcDisj hvsLt_w hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm hFail ?_
  intro wmemEnd mEnd
  dsimp only
  intro hwEndLen htcntEndLe hwPresInit hwPres0 htqLtEnd hmrkEndLen hmrkEndZero hmrkEndTail hmEnd
  t_wp_unfold
  have hsrcVars_eq : List.map (fun t => (rdU32At wmem (baseOff + 32 * src + 12 + 4 * t)).toNat)
      (List.range (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat) =
      baseRecVars wmem0 baseOff src := by
    rw [hk_nat, ← hvs_eq_0]; dsimp only [baseRecVars]; rw [← hk_eq]
  have hmrkEnd_eq : List.foldl
      (fun mrk v => if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk) mrkCur
      (List.map (fun t => (rdU32At wmem (baseOff + 32 * src + 12 + 4 * t)).toNat)
        (List.range (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat)) =
      List.foldl (fun mrk v =>
        if h : v < mrk.length then mrk.set v (mrk[v] ^^^ 1#8) else mrk)
        mrkCur (baseRecVars wmem0 baseOff src) := by
    rw [hsrcVars_eq]
  rw [hmrkEnd_eq] at hmEnd hmrkEndLen hmrkEndZero hmrkEndTail
  exact hCont (parity8 ^^^ baseRecRhs wmem0 baseOff src)
    (tcnt + (BitVec.ofNat 32 (rdU8 wmem (baseOff + 32 * src + 1)).toNat).toNat) _
    wmemEnd mEnd htog.2.1 htog.2.2.2 hwEndLen htcntEndLe hwPresInit hwPres0
    htqLtEnd hmrkEndLen htog.2.2.1 hmrkEndZero hmrkEndTail hmEnd

private theorem vg_deriv_srcs_deriv_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmem : List UInt8}
    {memBase : BitVec 64} {roOff soOff outEnd tqOff tqCap nb st tcnt src : Nat}
    {parity8 : BitVec 8} {mrkCur : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    {Js : Cont [i32, i64]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmem.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmem[i]? = wmem0[i]?)
    (houtRo : outEnd ≤ roOff)
    (hroFit : roOff + nb ≤ tqOff)
    (hsoEnd : soOff + 4 * st ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (htcntLe : tcnt ≤ tqCap)
    (hsLo : nb ≤ src)
    (hsHi : src < nb + st)
    (hDeriv : let sc := (rdU32At wmem (soOff + 4 * (src - nb))).toNat
      DerivStepSound wmem outEnd h.cur_vars.toNat nb (src - nb) sc F_cur)
    (hpar8 : parity8.toNat ≤ 1)
    (hxorInit : ∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
      xorMrkSum mrkCur α h.cur_vars.toNat = (parity8 == 1#8))
    (hmrkLen : mrkCur.length = h.max_vars.toNat)
    (hmrkDom : ∀ v < h.cur_vars.toNat, mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8)
    (hmrkZeroOut : ∀ v < h.cur_vars.toNat,
      (∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat ≠ v) → mrkCur[v]?.getD 0#8 = 0#8)
    (hmrkTail : ∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?)
    (htqLt : ∀ j < tcnt, (rdU32At wmem (tqOff + 4 * j)).toNat < h.cur_vars.toNat)
    (hm : (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hCont : ∀ (parity8' : BitVec 8) (tcnt' : Nat) (mrk' : List (BitVec 8))
      (wmem' : List UInt8) (m' : Mem 64),
      parity8'.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrk' α h.cur_vars.toNat = (parity8' == 1#8)) →
      wmem'.length = wmem0.length →
      tcnt' ≤ tqCap →
      (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmem[i]?) →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrk'.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) → mrk'[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrk'[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrk') ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
      Js (parity8'.setWidth 32, BitVec.ofNat 64 tcnt', ()) m') :
    wp Γ Q X
      (.load i32 (.var ((memBase + BitVec.ofNat 64 soOff) +
         ((BitVec.ofNat 32 src).setWidth 64 - BitVec.ofNat 64 nb) * 4#64)) fun ld =>
       .let_ (mkOp (.zext 32 64) (.var ld, ())) fun p_93 =>
       .let_ (mkOp (.add i64) (.var memBase, .var p_93.fst, ())) fun p_94 =>
       .let_ (mkOp (.add i64) (.var p_94.fst, .imm 4#64, ())) fun p_95 =>
       .load i16 (.var p_95.fst) fun ld =>
       .let_ (mkOp (.zext 16 32) (.var ld, ())) fun p_96 =>
       .let_ (mkOp (.add i64) (.var p_93.fst, .imm 6#64, ())) fun p_97 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_97.fst, ()) fun p_98 =>
       .let_ (mkOp (.add i64) (.var p_93.fst, .imm 7#64, ())) fun p_99 =>
       .call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
         (.var memBase, .var p_99.fst, ()) fun p_100 =>
       .let_ (mkOp (.xor i32) (.var (parity8.setWidth 32), .var p_100.fst, ())) fun p_101 =>
       .let_ (mkOp (.add i64) (.var p_93.fst, .imm 12#64, ())) fun p_102 =>
       .let_ (mkOp (.zext 32 64) (.var p_96.fst, ())) fun p_103 =>
       .let_ (mkOp (.mul i64) (.var p_103.fst, .imm 4#64, ())) fun p_104 =>
       .let_ (mkOp (.add i64) (.var p_102.fst, .var p_104.fst, ())) fun p_105 =>
       vgDerivToggleLoopExpr false memBase (memBase + BitVec.ofNat 64 tqOff) h.mark
         (BitVec.ofNat 64 tqCap) p_105.fst p_98.fst
         (fun p_tcnt => .jump Js (.var p_101.fst, .var p_tcnt, ()))
         (BitVec.ofNat 64 tcnt)) m := by
  dsimp only [DerivStepSound] at hDeriv
  rcases hDeriv with ⟨_, _, _, hrhsLe, hscEnd, _, hovsLt, hovsSnd⟩
  let sIdx := src - nb
  let sc := (rdU32At wmem (soOff + 4 * sIdx)).toNat
  let nSrcs_s := (rdU16At wmem (sc + 4)).toNat
  let outK_s := derivStepOutK wmem sc
  let rhs_s := derivStepRhs wmem sc
  have hwlen_lt64 : wmem.length < 2 ^ 64 := by omega
  have hsIdx_lt : sIdx < st := by omega
  have hso_fit : soOff + 4 * sIdx + 4 ≤ wmem.length := by omega
  have hsc_end : sc + 12 + 4 * (nSrcs_s + outK_s) ≤ outEnd := hscEnd
  have hsc_le_w : sc + 12 + 4 * (nSrcs_s + outK_s) ≤ wmem.length := by omega
  have hso_addr_eq : (memBase + BitVec.ofNat 64 soOff) +
      ((BitVec.ofNat 32 src).setWidth 64 - BitVec.ofNat 64 nb) * 4#64 =
      memBase + BitVec.ofNat 64 (soOff + 4 * sIdx) := by
    have hsrc_lt32 : src < 2 ^ 32 := by omega
    have hnb_lt64 : nb < 2 ^ 64 := by omega
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp [sIdx, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hmul : (src - nb) * 4 = 4 * (src - nb) := Nat.mul_comm _ _
    omega
  have hsc_bv64 : (rdU32At wmem (soOff + 4 * sIdx)).setWidth 64 = BitVec.ofNat 64 sc := by
    apply BitVec.eq_of_toNat_eq; simp [sc]
  refine src_load_u32_step hso_fit hwlen_lt64 hso_addr_eq hm ?_
  t_wp_unfold
  rw [hsc_bv64, bv64_add_base_eq]
  refine src_load_u16_step (off := sc + 4) (by omega) hwlen_lt64 rfl hm ?_
  rw [bv64_add_nat_eq, show (6#64 : BitVec 64).toNat = 6 from rfl]
  refine prep_vg_rd8 hRd8
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hwlen_lt64 hm ?_
  t_wp_unfold
  rw [bv64_add_nat_eq, show (7#64 : BitVec 64).toNat = 7 from rfl]
  refine prep_vg_rd8 hRd8
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) hwlen_lt64 hm ?_
  t_wp_unfold
  rw [rdU16At_ofNat16_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc + 6 < 2 ^ 64),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sc + 7 < 2 ^ 64)]
  have hnsrcs_lt32 : (rdU16At wmem (sc + 4)).toNat < 2 ^ 32 :=
    Nat.lt_trans (rdU16At_lt16 wmem (sc + 4)) (by omega)
  have hovOff_eq : BitVec.ofNat 64 sc + 12#64 + (rdU16At wmem (sc + 4)).setWidth 64 * 4#64 =
      BitVec.ofNat 64 (sc + 12 + 4 * nSrcs_s) := by
    apply BitVec.eq_of_toNat_eq
    simp [nSrcs_s, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mul_comm]
  rw [hovOff_eq]
  have houtK_nat : (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat = outK_s := by
    simp [outK_s, derivStepOutK, BitVec.toNat_ofNat]
  have hovOff_len : sc + 12 + 4 * nSrcs_s +
      4 * (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat ≤ wmem0.length := by
    rw [houtK_nat]; omega
  have hovOff_disj : sc + 12 + 4 * nSrcs_s +
      4 * (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat ≤ tqOff := by
    rw [houtK_nat]; omega
  have hovsLt_w : ∀ t < (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat,
      (rdU32At wmem (sc + 12 + 4 * nSrcs_s + 4 * t)).toNat < h.cur_vars.toNat := by
    intro t ht
    rw [houtK_nat] at ht
    exact hovsLt _
      (by dsimp only [derivStepOutVars]; exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  have hrhs_8 : BitVec.ofNat 32 (rdU8 wmem (sc + 7)).toNat = rhs_s.setWidth 32 := by
    dsimp only [rhs_s, derivStepRhs]
    have h256 : (rdU8 wmem (sc + 7)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
    rw [bv32_ofNat_u8 _ h256]
  have hxor_parity : (parity8.setWidth 32 ^^^ BitVec.ofNat 32 (rdU8 wmem (sc + 7)).toNat) =
      (parity8 ^^^ rhs_s).setWidth 32 := by
    rw [hrhs_8, bv8_zext32_xor]
  rw [hxor_parity]
  have hmv_ge : h.cur_vars.toNat ≤ mrkCur.length := by
    rw [hmrkLen]; exact hx.bounds.dense.cur_vars_le
  have htog := xorVarsSound_of_mrkToggle hrhsLe hovsSnd hovsLt mrkCur parity8
    hpar8 hmv_ge hmrkDom hxorInit
  refine vg_deriv_toggle_loop_wp hRd32 hClr false (srcVarsOff := sc + 12 + 4 * nSrcs_s)
    hx hwlen hwlt hpres0 hroFit htqFit htcntLe hovOff_len hovOff_disj
    hovsLt_w hmrkLen hmrkDom hmrkZeroOut hmrkTail htqLt hm hFail ?_
  intro wmemEnd mEnd
  dsimp only
  intro hwEndLen htcntEndLe hwPresInit hwPres0 htqLtEnd hmrkEndLen hmrkEndZero hmrkEndTail hmEnd
  t_wp_unfold
  have hovs_eq : List.map (fun t => (rdU32At wmem (sc + 12 + 4 * nSrcs_s + 4 * t)).toNat)
      (List.range (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat) =
      derivStepOutVars wmem sc := by
    rw [houtK_nat]; rfl
  rw [hovs_eq] at hmEnd hmrkEndLen hmrkEndZero hmrkEndTail
  exact hCont (parity8 ^^^ rhs_s)
    (tcnt + (BitVec.ofNat 32 (rdU8 wmem (sc + 6)).toNat).toNat) _
    wmemEnd mEnd htog.2.1 htog.2.2.2 hwEndLen htcntEndLe hwPresInit hwPres0
    htqLtEnd hmrkEndLen htog.2.2.1 hmrkEndZero hmrkEndTail hmEnd

public theorem vg_deriv_srcs_loop_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hClr : Γ.Has "vg_clear_marks" vgClearMarksSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {wmem0 wmemInit : List UInt8}
    {memBase : BitVec 64} {baseOff roOff soOff outEnd tqOff tqCap nb st scOff nSrcs : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {afterLoop : Val i32 → Val i64 → Expr Val Cont [i32]} {Q : Post [i32]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwlen : wmemInit.length = wmem0.length)
    (hwlt : wmem0.length < 2 ^ 32)
    (hpres0 : ∀ i < roOff + nb, wmemInit[i]? = wmem0[i]?)
    (hPool : XorRowPoolInv wmemInit baseOff roOff soOff outEnd h.cur_vars.toNat nb st F_cur)
    (hBaseRow : ∀ b < nb, (rdU8 wmem0 (roOff + b)).toNat = 1 →
      1 ≤ baseRecK wmem0 baseOff b ∧ baseRecK wmem0 baseOff b ≤ 5 ∧
      (baseRecRhs wmem0 baseOff b).toNat ≤ 1 ∧
      (∀ v ∈ baseRecVars wmem0 baseOff b, v < h.cur_vars.toNat) ∧
      XorVarsSound (cnfOfClauses F_cur) (baseRecVars wmem0 baseOff b)
        (baseRecRhs wmem0 baseOff b == 1#8))
    (hBaseOut : baseOff + 32 * nb ≤ outEnd)
    (houtRo : outEnd ≤ roOff)
    (hroSo : roOff + nb + st ≤ soOff)
    (hsoTq : soOff + 4 * st ≤ tqOff)
    (htqFit : tqOff + 4 * tqCap ≤ wmem0.length)
    (hscSrcs : scOff + 12 + 4 * nSrcs ≤ outEnd)
    (hnSrcsLt : nSrcs < 2 ^ 16)
    (hOutId : nb + st < 2 ^ 32)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmemInit ⋆ R) m)
    (hFail : ∀ wmem' m', wmem'.length = wmem0.length →
      (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' → Q (0#32, ()) m')
    (hAfter : ∀ (parity8 : BitVec 8) (tcnt : Nat) (mrkEnd : List (BitVec 8))
      (wmemEnd : List UInt8) (mEnd : Mem 64),
      parity8.toNat ≤ 1 →
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrkEnd α h.cur_vars.toNat = (parity8 == 1#8)) →
      wmemEnd.length = wmem0.length →
      tcnt ≤ tqCap →
      (∀ i < tqOff, wmemEnd[i]? = wmemInit[i]?) →
      (∀ i < roOff + nb, wmemEnd[i]? = wmem0[i]?) →
      (∀ j < tcnt, (rdU32At wmemEnd (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
      mrkEnd.length = h.max_vars.toNat →
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt, (rdU32At wmemEnd (tqOff + 4 * j)).toNat ≠ v) → mrkEnd[v]?.getD 0#8 = 0#8) →
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkEnd[v]? = vs.mark[v]?) →
      (SearchPrepMem hp h ext (vs.set .mark mrkEnd) ⋆ wasmMemBytes memBase wmemEnd ⋆ R) mEnd →
      wp Γ Q X (afterLoop (parity8.setWidth 32) (BitVec.ofNat 64 tcnt)) mEnd) :
    wp Γ Q X
      (vgDerivSrcsLoopExpr memBase (BitVec.ofNat 64 baseOff) (memBase + BitVec.ofNat 64 roOff)
        (memBase + BitVec.ofNat 64 soOff) (memBase + BitVec.ofNat 64 tqOff)
        (BitVec.ofNat 64 tqCap) h.mark (BitVec.ofNat 64 nb) (BitVec.ofNat 64 scOff)
        (BitVec.ofNat 32 nSrcs) (BitVec.ofNat 32 (nb + st)) afterLoop) m := by
  have hcm := hx.bounds.dense.cur_vars_le
  have hmrk0_len : vs.mark.length = h.max_vars.toNat :=
    hx.lens .mark preprocessArrs_has_mark
  have hmrk0_zero : ∀ v < h.cur_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 := fun v hv =>
    hx.inv.marks_clear.1 v (Nat.lt_of_lt_of_le hv hcm)
  let Inv : Tup Val [i32, i64, i32, i32] → Mem 64 → Prop :=
    fun (p8_32, tc64, prevSrc, si32, ()) m' =>
    ∃ (si : Nat) (parity8 : BitVec 8) (tcnt : Nat) (mrkCur : List (BitVec 8))
      (wmemCur : List UInt8),
      p8_32 = parity8.setWidth 32 ∧ tc64 = BitVec.ofNat 64 tcnt ∧
      si32 = BitVec.ofNat 32 si ∧ si ≤ nSrcs ∧ parity8.toNat ≤ 1 ∧ tcnt ≤ tqCap ∧
      wmemCur.length = wmem0.length ∧
      (∀ i < tqOff, wmemCur[i]? = wmemInit[i]?) ∧
      (∀ i < roOff + nb, wmemCur[i]? = wmem0[i]?) ∧
      (∀ j < tcnt, (rdU32At wmemCur (tqOff + 4 * j)).toNat < h.cur_vars.toNat) ∧
      mrkCur.length = h.max_vars.toNat ∧
      (∀ v < h.cur_vars.toNat,
        mrkCur[v]?.getD 0#8 = 0#8 ∨ mrkCur[v]?.getD 0#8 = 1#8) ∧
      (∀ v < h.cur_vars.toNat,
        (∀ j < tcnt, (rdU32At wmemCur (tqOff + 4 * j)).toNat ≠ v) →
        mrkCur[v]?.getD 0#8 = 0#8) ∧
      (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrkCur[v]? = vs.mark[v]?) ∧
      (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
        xorMrkSum mrkCur α h.cur_vars.toNat = (parity8 == 1#8)) ∧
      (SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ wasmMemBytes memBase wmemCur ⋆ R) m'
  unfold vgDerivSrcsLoopExpr
  refine wp_loop_inv Inv (fun (_, _, _, si32, ()) _ => nSrcs - si32.toNat) ?_ ?_
  · intro _ hJ
    t_wp_unfold
    have hvs_eq : vs.set .mark vs.mark = vs := by cases vs; rfl
    exact hJ (0#32, 0#64, 0#32, 0#32, ()) m
      ⟨0, 0#8, 0, vs.mark, wmemInit, rfl, rfl, rfl, Nat.zero_le _, by simp, Nat.zero_le _,
        hwlen, fun _ _ => rfl, hpres0, fun j (hj : j < 0) => absurd hj (Nat.not_lt_zero _),
        hmrk0_len, fun v hv => Or.inl (hmrk0_zero v hv), fun v hv _ => hmrk0_zero v hv,
        fun _ _ _ => rfl, fun α _ => by simp [xorMrkSum_zero α hmrk0_zero],
        by rw [hvs_eq]; exact hm⟩
  · rintro _ ⟨p8_32, tc64, prevSrc, si32, ⟨⟩⟩ m' hInv ih
    rcases hInv with ⟨si, parity8, tcnt, mrkCur, wmemCur, rfl, rfl, rfl, hsiLe, hpar8,
      htcntLe, hwCurLen, hwPresTq, hwPres0, htqLt, hmrkLen, hmrkDom, hmrkZeroOut, hmrkTail,
      hxorCur, hm'_fold⟩
    have hsi_lt32 : si < 2 ^ 32 := by omega
    have hnSrcs_lt32 : nSrcs < 2 ^ 32 := by omega
    have hsi_bv : (BitVec.ofNat 32 si).toNat = si := Nat.mod_eq_of_lt hsi_lt32
    have hwCur_lt32 : wmemCur.length < 2 ^ 32 := by rw [hwCurLen]; exact hwlt
    have hwCur_lt64 : wmemCur.length < 2 ^ 64 := Nat.lt_trans hwCur_lt32 (by decide)
    peel_blocks
    t_wp_unfold
    refine ⟨fun hsi_ult => ?_, fun hsi_ge => ?_⟩
    · have hsi_lt : si < nSrcs := by
        have hlt : BitVec.toNat (BitVec.ofNat 32 si) < BitVec.toNat (BitVec.ofNat 32 nSrcs) := by
          simpa only [BitVec.ult, decide_eq_true_eq] using hsi_ult
        rw [hsi_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnSrcs_lt32] at hlt; exact hlt
      have hsrcAddr_eq : BitVec.ofNat 64 scOff + 12#64 +
          (BitVec.ofNat 32 si).setWidth 64 * 4#64 = BitVec.ofNat 64 (scOff + 12 + 4 * si) := by
        wnf_omega
      have hsrcAddr_fit : scOff + 12 + 4 * si + 4 ≤ wmemCur.length := by rw [hwCurLen]; omega
      rw [hsrcAddr_eq]
      refine prep_vg_rd32 hRd32
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsrcAddr_fit)
        hwCur_lt64 hm'_fold ?_
      refine wp_join_group (fun (_ : Tup Val []) m_ => m_ = m')
        (fun _ _ m_ hm_ => by
          subst m_; t_wp_unfold
          have htc4 : 4 * tcnt ≤ 4 * tqCap := Nat.mul_le_mul_left 4 htcntLe
          have htq_w : tqOff + 4 * tcnt ≤ wmemCur.length := by rw [hwCurLen]; omega
          exact vg_clear_marks_deriv_step hClr hx hwCurLen hwPres0 hwCur_lt32 htq_w
            hmrkLen hmrkZeroOut hmrkTail htqLt hm'_fold
            fun wmem'' m'' hw'' hpres'' hm'' => hFail wmem'' m'' hw'' hpres'' hm'')
        fun JsFail hJsFail => ?_
      have hsc_nat : (BitVec.ofNat 64 (scOff + 12 + 4 * si)).toNat = scOff + 12 + 4 * si :=
        Nat.mod_eq_of_lt (by omega)
      rw [hsc_nat]
      let srcBv := rdU32At wmemCur (scOff + 12 + 4 * si)
      let src := srcBv.toNat
      have hsrc_lt32 : src < 2 ^ 32 := srcBv.isLt
      t_wp_unfold
      refine ⟨fun _ => hJsFail () m' rfl, fun hlt_out => ?_⟩
      have hsrc_lt_out : src < nb + st := by
        have hlt := src_lt_of_ule_false hlt_out
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutId] at hlt; exact hlt
      refine wp_join_group (fun (_ : Tup Val []) m_ => m_ = m')
        (fun _ _ m_ hmEq => ?_) (fun JsOrd hJsOrd => ?_)
      · subst m_
        have hro_addr_eq : (memBase + BitVec.ofNat 64 roOff) + srcBv.setWidth 64 =
            memBase + BitVec.ofNat 64 (roOff + src) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [src, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have h64 : roOff + src < 2 ^ 64 := by omega
        have hro_in : roOff + src + 1 ≤ wmemCur.length := by rw [hwCurLen]; omega
        t_wp_unfold
        refine ⟨_, load_wmem_u8_at (R := SearchPrepMem hp h ext (vs.set .mark mrkCur) ⋆ R)
            hro_in hwCur_lt64 hro_addr_eq (sep_cast hm'_fold (by ac_rfl)),
          fun _ => hJsFail () m' rfl, fun hro1 => ?_⟩
        have hro_eq1 : (rdU8 wmemCur (roOff + src)).toNat = 1 := by
          have hnat := congrArg BitVec.toNat hro1
          have h256 : (rdU8 wmemCur (roOff + src)).toNat < 256 := (rdU8 _ _).toBitVec.isLt
          simpa [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h256,
            Nat.mod_eq_of_lt (Nat.lt_trans h256 (by decide : 256 < 2 ^ 32))] using hnat
        let InvNext : Tup Val [i32, i64] → Mem 64 → Prop := fun xs mNext =>
          ∃ (parity8' : BitVec 8) (tcnt' : Nat) (mrk' : List (BitVec 8)) (wmem' : List UInt8),
            xs = (parity8'.setWidth 32, BitVec.ofNat 64 tcnt', ()) ∧
            parity8'.toNat ≤ 1 ∧
            (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
              xorMrkSum mrk' α h.cur_vars.toNat = (parity8' == 1#8)) ∧
            wmem'.length = wmem0.length ∧ tcnt' ≤ tqCap ∧
            (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmemCur[i]?) ∧
            (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) ∧
            (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat < h.cur_vars.toNat) ∧
            mrk'.length = h.max_vars.toNat ∧
            (∀ v < h.cur_vars.toNat, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) ∧
            (∀ v < h.cur_vars.toNat,
              (∀ j < tcnt', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) →
              mrk'[v]?.getD 0#8 = 0#8) ∧
            (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrk'[v]? = vs.mark[v]?) ∧
            (SearchPrepMem hp h ext (vs.set .mark mrk') ⋆ wasmMemBytes memBase wmem' ⋆ R) mNext
        refine wp_join_group InvNext (fun _ xs mNext hInvN => ?_) (fun JsNext hJsNext => ?_)
        · rcases hInvN with ⟨p8', tc', mrk', wmem', rfl, hp8', hxor', hwLen', htcLe',
            hwPresC', hwPres0', htqLt', hmLen', hmDom', hmZ', hmT', hmNext⟩
          t_wp_unfold
          have hsi_succ : BitVec.ofNat 32 si + 1#32 = BitVec.ofNat 32 (si + 1) := by wnf_omega
          rw [hsi_succ]
          exact ih (_, _, _, BitVec.ofNat 32 (si + 1), ()) mNext
            (by dsimp only; rw [hsi_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            ⟨si + 1, p8', tc', mrk', wmem', rfl, rfl, rfl, by omega, hp8', htcLe', hwLen',
              fun i hi => (hwPresC' i (by omega)).trans (hwPresTq i hi), hwPres0', htqLt',
              hmLen', hmDom', hmZ', hmT', hxor', hmNext⟩
        · have hsrc_bv_eq : srcBv = BitVec.ofNat 32 src := by
            apply BitVec.eq_of_toNat_eq; simp [src]
          have hPoolCur : XorRowPoolInv wmemCur baseOff roOff soOff outEnd
              h.cur_vars.toNat nb st F_cur :=
            xorRowPoolInv_congr hPool hBaseOut houtRo
              (fun i hi => hwPresTq i (by omega))
              (fun s' hs' k hk => hwPresTq _ (by omega))
          have hCont' : ∀ (p8' : BitVec 8) (tc' : Nat) (mrk' : List (BitVec 8))
              (wmem' : List UInt8) (mNext : Mem 64),
              p8'.toNat ≤ 1 →
              (∀ α : Nat → Bool, CNF.Sat α (cnfOfClauses F_cur) →
                xorMrkSum mrk' α h.cur_vars.toNat = (p8' == 1#8)) →
              wmem'.length = wmem0.length → tc' ≤ tqCap →
              (∀ i < tqOff + 4 * tcnt, wmem'[i]? = wmemCur[i]?) →
              (∀ i < roOff + nb, wmem'[i]? = wmem0[i]?) →
              (∀ j < tc', (rdU32At wmem' (tqOff + 4 * j)).toNat < h.cur_vars.toNat) →
              mrk'.length = h.max_vars.toNat →
              (∀ v < h.cur_vars.toNat, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) →
              (∀ v < h.cur_vars.toNat,
                (∀ j < tc', (rdU32At wmem' (tqOff + 4 * j)).toNat ≠ v) →
                mrk'[v]?.getD 0#8 = 0#8) →
              (∀ v, h.cur_vars.toNat ≤ v → v < h.max_vars.toNat → mrk'[v]? = vs.mark[v]?) →
              (SearchPrepMem hp h ext (vs.set .mark mrk') ⋆ wasmMemBytes memBase wmem' ⋆ R) mNext →
              JsNext (p8'.setWidth 32, BitVec.ofNat 64 tc', ()) mNext :=
            fun p8' tc' mrk' wmem' mNext a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
              hJsNext _ mNext ⟨p8', tc', mrk', wmem', rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9,
                a10, a11, a12⟩
          simp only [wp_let_zext_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_add_eq,
            wp_let_cmp_eq, wp_jnz, evalBits_ult_eq, liftCmp, lift2, Arg.val_var, Arg.val_imm,
            cast_eq]
          refine ⟨fun hlt_nb => ?_, fun hge_nb => ?_⟩
          · have hsrc_lt_nb : src < nb := by
              have hlt := src_lt_of_ult_true hlt_nb
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hsrc_lt32 (by decide)),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hlt
              exact hlt
            have hro_eq1_0 : (rdU8 wmem0 (roOff + src)).toNat = 1 := by
              rw [← rdU8_congr (hwPres0 (roOff + src) (by omega))]; exact hro_eq1
            rw [show rdU32At wmemCur (scOff + 12 + 4 * si) = BitVec.ofNat 32 src from hsrc_bv_eq]
            exact vg_deriv_srcs_base_wp hRd32 hRd8 hClr hx hwCurLen hwlt
              hwPres0 (by omega) (by omega) htqFit htcntLe hsrc_lt_nb
              (hBaseRow src hsrc_lt_nb hro_eq1_0) hpar8 hxorCur hmrkLen
              hmrkDom hmrkZeroOut hmrkTail htqLt hm'_fold hFail hCont'
          · have hnb_le_src : nb ≤ src := by
              have hge := src_le_of_ult_false hge_nb
              rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hsrc_lt32 (by decide)),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hge
              exact hge
            have hDeriv_s := (hPoolCur.2 (src - nb) (by omega)).2
            rw [show rdU32At wmemCur (scOff + 12 + 4 * si) = BitVec.ofNat 32 src from hsrc_bv_eq]
            exact vg_deriv_srcs_deriv_wp hRd32 hRd8 hClr hx hwCurLen
              hwlt hwPres0 houtRo (by omega) hsoTq htqFit htcntLe
              hnb_le_src hsrc_lt_out hDeriv_s hpar8 hxorCur hmrkLen
              hmrkDom hmrkZeroOut hmrkTail htqLt hm'_fold hFail hCont'
      · t_wp_unfold
        refine ⟨fun _ => ?_, fun _ => hJsOrd () m' rfl⟩
        refine ⟨fun _ => hJsFail () m' rfl, fun _ => hJsOrd () m' rfl⟩
    · have hsi_ge' : nSrcs ≤ si := by
        have hge := src_le_of_ult_false hsi_ge
        rw [hsi_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnSrcs_lt32] at hge; exact hge
      have hsi_eq : si = nSrcs := Nat.le_antisymm hsiLe hsi_ge'
      subst hsi_eq
      exact hAfter parity8 tcnt mrkCur wmemCur m' hpar8 hxorCur hwCurLen htcntLe hwPresTq
        hwPres0 htqLt hmrkLen hmrkZeroOut hmrkTail hm'_fold

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
