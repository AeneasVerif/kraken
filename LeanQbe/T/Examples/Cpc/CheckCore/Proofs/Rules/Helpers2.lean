/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDtWalk
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import Init.Omega

/-!
# FrameCalc WP Proofs: Algebraic Datatype Rules (`Cpc.CheckCore.Proofs.Rules.Helpers2`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for the 6 datatype rule checkers of
`Cpc.CheckCore.Src.Rules`:
`cpc_dt_find_ctor_wp`, `cpc_dt_find_pair_wp`, `cpc_dt_term_ctor_wp`,
`cpc_check_dt_split_wp`, `cpc_check_dt_core_wp`, and `cpc_check_dt_cycle_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

private theorem symKind_toUInt8_of_ofUInt8? {b : UInt8} {sk : SymKind}
    (h : SymKind.ofUInt8? b = some sk) : sk.toUInt8 = b := by
  unfold SymKind.ofUInt8? SymKind.ofUInt8?.match_1 at h; dsimp only at h
  by_cases h0 : b = 0; · subst h0; cases h; rfl
  rw [dite_eq_right h0] at h
  by_cases h1 : b = 1; · subst h1; cases h; rfl
  rw [dite_eq_right h1] at h
  by_cases h2 : b = 2; · subst h2; cases h; rfl
  rw [dite_eq_right h2] at h
  by_cases h3 : b = 3; · subst h3; cases h; rfl
  rw [dite_eq_right h3] at h; cases h

/-! ## 1. Pure `PROB.DT`, `RawDagCtx`, `BitVec`, & Call/Load Helpers -/

private theorem rawProbFramedMode2_of_rawProbFramed {in0 : List UInt8}
    (hpf : RawProbFramed in0) : RawProbFramedMode 2#64 in0 :=
  ⟨hpf, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

private theorem decodeDtTable_of_dtDeclsWf {p : Prob} (hwf : Wire.DtDeclsWf p) :
    ∃ dts : Array DtDeclWire,
      decodeDtTable? p.dt = some dts ∧ DtDeclsAt p.dt 0 dts.toList p.dt.size := by
  rcases hwf with ⟨_, _, _, _, hdtB⟩
  unfold dtDeclsWfWithTablesB at hdtB
  cases hdec : decodeDtTable? p.dt with
  | none => simp [hdec] at hdtB
  | some dts => exact ⟨dts, rfl, dtDeclsAt_of_decodeDtTable p.dt dts hdec⟩

private theorem prob_dt_setup {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob}
    {rom : List UInt8} (hsp : splitIn0 in0 = some (p, rom)) :
    let ph := probHdrAt in0
    let dtWordOff := p.header.layout.dtOff / 4
    p.header = ph.toWire ∧ 64 ≤ in0.length ∧ p.dt.size = ph.n_dt.toNat ∧
    p.header.layout.dtOff = 4 * dtWordOff ∧
    in0Ptr + BitVec.ofNat 64 ph.toWire.layout.dtOff = in0Ptr + BitVec.ofNat 64 (4 * dtWordOff) ∧
    4 * (dtWordOff + p.dt.size) ≤ in0.length ∧
    ∀ i (hi : i < p.dt.size),
      BitVec.ofNat 32 (u32AtBytes in0 (dtWordOff + i)) = (p.dt[i]'hi).toBitVec := by
  dsimp only
  rcases probHeader_of_splitIn0 hsp with ⟨hpHdr, h64⟩
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases prob_dt_eq_u32AtBytes hsp with ⟨hmod4, hbnd, hget⟩
  have hdtSz : p.dt.size = (probHdrAt in0).n_dt.toNat := by
    unfold Prob.WellFramed Prob.wellFramedB at hpWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
    have h1 := hpWf.1.1.2; rw [hpHdr] at h1; exact h1
  refine ⟨hpHdr, h64, hdtSz, by omega, ?_, by omega, fun i hi => ?_⟩
  · rw [← hpHdr]; congr 1; congr 1; omega
  · rw [hget i hi]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']

private theorem rawDtCtorFound_sel_props {in0Ptr : BitVec 64} {in0 : List UInt8}
    {p : Prob} {rom : List UInt8} {sortId csym : UInt32} {selPos1 : BitVec 64} {cw : DtCtorWire}
    (hsp : splitIn0 in0 = some (p, rom)) (hge1 : 1 ≤ selPos1.toNat)
    (hfound : RawDtCtorFound p sortId csym (selPos1.toNat - 1) cw) :
    let selOff := selPos1.toNat - 1
    2 ≤ selOff ∧ selOff + cw.selSyms.size ≤ p.dt.size ∧
    p.dt.size < 2 ^ 32 ∧ cw.selSyms.size < 2 ^ 32 - 1 ∧
    (selPos1 - (1 : Val i64)).toNat = selOff ∧
    ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat = selOff - 1 ∧
    selOff - 1 < p.dt.size ∧
    (p.dt[selOff - 1]'(by
      rcases hfound with ⟨_, _, _, _, _, _, _, h1, h2, _⟩; omega)).toBitVec.toNat =
      cw.selSyms.size ∧
    (∀ j (hj : j < cw.selSyms.size),
      ((selPos1 - (1 : Val i64)) + BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat = selOff + j ∧
      (p.dt[selOff + j]'(by
        rcases hfound with ⟨_, _, _, _, _, _, _, _, h2, _⟩; omega)) = (cw.selSyms[j]'hj)) := by
  dsimp only
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, _, hdtSz, _, _, _, _⟩
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact (probHdrAt in0).n_dt.isLt
  rcases hfound with ⟨_, _, _, _, _, _, _, hge2, hfit, hnsAt, hselsAt⟩
  have hsub1 : (selPos1 - (1 : Val i64)).toNat = selPos1.toNat - 1 := by
    change (selPos1 - 1#64).toNat = selPos1.toNat - 1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; exact hge1))]; rfl
  have hsub2 : ((selPos1 - (1 : Val i64)) - (1 : Val i64)).toNat = selPos1.toNat - 1 - 1 := by
    change ((selPos1 - 1#64) - 1#64).toNat = selPos1.toNat - 1 - 1
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      change 1 ≤ (selPos1 - (1 : Val i64)).toNat; rw [hsub1]; omega))]
    change (selPos1 - (1 : Val i64)).toNat - 1 = _; rw [hsub1]
  have hltM1 : selPos1.toNat - 1 - 1 < p.dt.size := by omega
  rw [Array.getElem?_eq_getElem hltM1, Option.some.injEq] at hnsAt
  refine ⟨hge2, hfit, hnDt32, by omega, hsub1, hsub2, hltM1, ?_, fun j hj => ?_⟩
  · rw [hnsAt, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · have hjSw : (BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat = j := by
      rw [bv32_setWidth64_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have haddJ : ((selPos1 - (1 : Val i64)) + BitVec.setWidth 64 (BitVec.ofNat 32 j)).toNat =
        selPos1.toNat - 1 + j := by
      rw [bv64_add_toNat (by rw [hsub1, hjSw]; omega), hsub1, hjSw]
    have hgj := hselsAt j hj
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj, Option.some.injEq]
      at hgj
    exact ⟨haddJ, hgj⟩

private theorem dtCtorWire_step_props {dt : Array UInt32} {pCur : BitVec 64} {mid : Nat}
    {cw : DtCtorWire} {crest : List DtCtorWire}
    (_hmidLe : mid ≤ dt.size) (hnDt32 : dt.size < 2 ^ 32)
    (hcremAt : DtCtorsAt dt pCur.toNat (cw :: crest) mid) :
    ∃ mid2 : Nat,
      pCur.toNat + 2 + cw.selSyms.size ≤ dt.size ∧
      pCur.toNat + 2 + cw.selSyms.size = mid2 ∧ mid2 ≤ mid ∧
      (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 ∧
      (dt[pCur.toNat]'(by
        rcases hcremAt with ⟨_, ⟨hf, _⟩, _⟩; omega)) = cw.ctorSym ∧
      (dt[pCur.toNat + 1]'(by
        rcases hcremAt with ⟨_, ⟨hf, _⟩, _⟩; omega)) = UInt32.ofNat cw.selSyms.size ∧
      (∀ j (hj : j < cw.selSyms.size),
        dt[pCur.toNat + 2 + j]? = some (cw.selSyms[j]'hj)) ∧
      (pCur + (2 : Val i64) +
        BitVec.setWidth 64 (dt[pCur.toNat + 1]'(by
          rcases hcremAt with ⟨_, ⟨hf, _⟩, _⟩; omega)).toBitVec).toNat = mid2 ∧
      DtCtorsAt dt mid2 crest mid := by
  rcases hcremAt with ⟨mid2, ⟨hfitC, hcw0, hcw1, hcwSels, hmid2Eq⟩, hcrestAt⟩
  have hmid2Le : mid2 ≤ mid := (dtCtorsAt_pos_le hcrestAt).1
  have hpAdd1 : (pCur + (1 : Val i64)).toNat = pCur.toNat + 1 := bv64_add1_val_toNat (by omega)
  have hpAdd2 : (pCur + (2 : Val i64)).toNat = pCur.toNat + 2 := bv64_add2_val_toNat (by omega)
  have hnsNat : (dt[pCur.toNat + 1]'(by omega)).toBitVec.toNat = cw.selSyms.size := by
    rw [hcw1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hpNext : (pCur + (2 : Val i64) +
      BitVec.setWidth 64 (dt[pCur.toNat + 1]'(by omega)).toBitVec).toNat = mid2 := by
    rw [bv64_add_toNat (by rw [hpAdd2, bv32_setWidth64_toNat, hnsNat]; omega),
      hpAdd2, bv32_setWidth64_toNat, hnsNat, hmid2Eq]
  refine ⟨mid2, hfitC, hmid2Eq.symm, hmid2Le, hpAdd1, hcw0, hcw1, fun j hj => ?_, hpNext, hcrestAt⟩
  rw [Array.getElem?_eq_getElem (by omega), hcwSels j hj]

private theorem wp_ld_nr_sort_id {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (ha : a.val = addr + 12#64)
    (hk : wp Γ Q X (k nr.sort_id) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk

private theorem wp_nr_ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a1) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_a1 hm rfl hk

private theorem wp_nr_ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.op_ar) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_opar hm rfl hk

private theorem wp_nr_ld_sort_id {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.sort_id) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p => .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_ld_nr_sort_id hm rfl hk

private theorem wp_hdr64_ld_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (hlen : bs.length = 64) (hoff : off + 4 ≤ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var base, .imm (BitVec.ofNat 64 off), ())⟩ fun p =>
      .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound; exact wp_load_hdr64_u32 off hm rfl hlen hoff hslice hk

private theorem wp_st_ld_cert {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.cert_ptr) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun p =>
      .load i64 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound
  exact wp_load_state_u64 16 hm rfl (by decide) st.slice_cert_ptr hk

private theorem wp_st_ld_totn {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.total_nodes) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p =>
      .load i32 (.var p.1) k) m := by
  c0_hfast_nogrp_nobound
  exact wp_load_state_u32 108 hm rfl (by decide) st.slice_total_nodes hk

private theorem wp_st_ld_in0_cert {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {k : Val i64 → Val i64 → Expr Val Cont rs}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (hk : wp Γ Q X (k st.in0_ptr st.cert_ptr) m) :
    wp Γ Q X (.load i64 (.var workPtr) fun p0 =>
      .let_ ⟨.add i64, (.var workPtr, .imm 16, ())⟩ fun a =>
      .load i64 (.var a.1) fun p1 => k p0 p1) m :=
  wp_load_state_0 hm rfl (wp_st_ld_cert hm hk)

private theorem wp_ld_stepHdr_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {addr : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes addr sh.toBytes ⋆ R) m) (ha : a.val = addr + BitVec.ofNat 64 off)
    (hoff : off + 4 ≤ 16) (hslice : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; omega)
    (by rw [sh.toBytes_length]; decide) hslice hk

private theorem wp_cmp_eq_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {hmC : Ty.bool = (Ty.bits n).mask} {a b : Arg Val (.bits n)}
    {eF : Expr Val Cont [i64]} (herr0 : Q (0#64, ()) m)
    (hF : a.val ≠ b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool hmC, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m := by
  cases a <;> cases b <;> (
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; exact herr0
    · exact hF hc)

private theorem wp_cmp_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {hmC : Ty.bool = (Ty.bits n).mask} {a b : Arg Val (.bits n)}
    {eF : Expr Val Cont [i64]} (herr0 : Q (0#64, ()) m)
    (hF : a.val = b.val → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool hmC, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m := by
  cases a <;> cases b <;> (
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; exact herr0
    · exact hF hc)

private theorem wp_cmp_ult32_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hmC : Ty.bool = i32.mask} {a b : Arg Val i32} {eF : Expr Val Cont [i64]}
    (herr0 : Q (0#64, ()) m) (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X eF m) :
    wp Γ Q X (.let_ ⟨.cmp .ult i32 .bool hmC, (a, b, ())⟩ fun c =>
      .jnz (.var c.1) (.ret (.imm 0, ())) eF) m := by
  cases a <;> cases b <;> (
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; exact herr0
    · exact hF (Nat.le_of_not_lt hc))

private theorem wp_nr_opar_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hEq : nr.op_ar = b.val → wp Γ Q X eF m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var addr, .imm 8, ())⟩ fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ ⟨.cmp .ne i32 .bool hmC, (.var ld, b, ())⟩ fun c =>
       .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_nr_ld_opar hm (wp_cmp_ne_ret0 herr0 hEq)

private theorem wp_nr_a1_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hEq : nr.a1 = b.val → wp Γ Q X eF m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ ⟨.cmp .ne i32 .bool hmC, (.var ld, b, ())⟩ fun c =>
       .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_nr_ld_a1 hm (wp_cmp_ne_ret0 herr0 hEq)

private theorem wp_nr_a1_ult_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {b : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hGe : b.val.toNat ≤ nr.a1.toNat → wp Γ Q X eF m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ ⟨.cmp .ult i32 .bool hmC, (.var ld, b, ())⟩ fun c =>
       .jnz (.var c.1) (.ret (.imm 0, ())) eF) m :=
  wp_nr_ld_a1 hm (wp_cmp_ult32_ret0 herr0 hGe)

private theorem wp_nr_ld_a0_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} {nr : CpcNodeRec} {R : Mem 64 → Prop}
    {k : Val i32 → Val i32 → Expr Val Cont rs}
    (hm : (bytes addr nr.toBytes ⋆ R) m) (hk : wp Γ Q X (k nr.a0 nr.a1) m) :
    wp Γ Q X (.load i32 (.var addr) fun p0 =>
      .let_ ⟨.add i64, (.var addr, .imm 4, ())⟩ fun a =>
      .load i32 (.var a.1) fun p1 => k p0 p1) m :=
  wp_ld_nr_a0 hm rfl (wp_nr_ld_a1 hm hk)

private theorem wp_st_totn_uge_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr : BitVec 64} {st : CpcState} {R : Mem 64 → Prop}
    {a : Arg Val i32} {hmC : Ty.bool = i32.mask} {eF : Expr Val Cont [i64]}
    (hm : (bytes workPtr st.toBytes ⋆ R) m) (herr0 : Q (0#64, ()) m)
    (hLt : a.val.toNat < st.total_nodes.toNat → wp Γ Q X eF m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var workPtr, .imm 108, ())⟩ fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ ⟨.cmp .uge i32 .bool hmC, (a, .var ld, ())⟩ fun c =>
       .jnz (.var c.1) (.ret (.imm 0, ())) eF) m := by
  refine wp_st_ld_totn hm ?_
  cases a
  · c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; exact herr0
    · exact hLt (Nat.lt_of_not_ge hc)
  · c0_hsplit_nobound
    · c0_hfast_nogrp_nobound; exact herr0
    · exact hLt (Nat.lt_of_not_ge hc)

private theorem wp_call_unwrap_not_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {hmC : Ty.bool = i32.mask} {eF : Tup Val [i32] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (herr0 : Q (0#64, ()) m)
    (hk : ∀ a : UInt32, dagUnwrapNot? ⟨p, c⟩ nid = some a → a ≠ noneId →
      a.toNat < p.nodes.size + c.nodesX.size → wp Γ Q X (eF (a.toBitVec, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_unwrap_not" (aIn0, aCert, aNid, ()) fun r =>
        .let_ ⟨.cmp .eq i32 .bool hmC, (.var r.1, .imm 4294967295, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m := by
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm haIn0 haCert hnid haNid fun r _ hSome => ?_
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact herr0
  · rcases hSome hc with ⟨a, hu, hne, rfl, hlt⟩; exact hk a hu hne hlt

private theorem wp_call_bin_or_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid aOp : Arg Val i32}
    {hmC : Ty.bool = i64.mask} {eF : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (haOp : aOp.val = 0x000A#32) (herr0 : Q (0#64, ()) m)
    (hk : ∀ pq : BitVec 64, ∀ l0 l1 : UInt32,
      dagBinChildren? ⟨p, c⟩ nid NodeOp.or.toUInt16 = some (l0, l1) →
      BitVec.setWidth 32 pq = l0.toBitVec →
      BitVec.setWidth 32 (pq >>> (32 : BitVec 64)) = l1.toBitVec →
      l0.toNat < p.nodes.size + c.nodesX.size → l1.toNat < p.nodes.size + c.nodesX.size →
      wp Γ Q X (eF (pq, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32, i32]) (bs := [i64]) "cpc_bin_children"
        (aIn0, aCert, aNid, aOp, ()) fun r =>
        .let_ ⟨.cmp .eq i64 .bool hmC, (.var r.1, .imm 18446744073709551615, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m := by
  refine wp_call_bin_children_or_ctx hBin hctx hm haIn0 haCert hnid haNid haOp fun pq hOk => ?_
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact herr0
  · rcases hOk hc with ⟨l0, l1, hb, hlo, hhi, hl0, hl1⟩
    exact hk pq l0 l1 hb hlo hhi hl0 hl1

private theorem wp_ld_nr_a0_rd_pool {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr addr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {R Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {nid : Nat} {nrA0 : UInt32}
    {aBase : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (hidxEq : nr.a0 = nrA0.toBitVec) (hidx : nrA0.toNat < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nrA0.toNat]'hidx).toBitVec, ())) m) :
    wp Γ Q X
      (.load i32 (.var addr) fun ld =>
       .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z =>
       .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var z.1, ()) k) m := by
  refine wp_ld_nr_a0 hmNr rfl ?_
  c0_hfast_nogrp_nobound
  exact wp_call_rd_pool_at hRd32 hctx hm hbase
    (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hidxEq]; rfl) hidx hk

private theorem wp_ld_nr_a0_add_rd_pool {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {wfMode : WfMode} {in0Ptr certPtr addr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {R Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {nid off : Nat} {nrA0 : UInt32}
    {aBase : Arg Val i64} {aAdd : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m)
    (hbase : aBase.val = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid))
      in0Ptr certPtr in0 cert)
    (haddEq : aAdd.val.toNat = off) (hoffFit : nrA0.toNat + off < 2 ^ 64)
    (hidxEq : nr.a0 = nrA0.toBitVec)
    (hidx : nrA0.toNat + off < ((⟨p, c⟩ : DagView).poolForNode nid).size)
    (hk : wp Γ Q X
      (k ((((⟨p, c⟩ : DagView).poolForNode nid)[nrA0.toNat + off]'hidx).toBitVec, ())) m) :
    wp Γ Q X
      (.load i32 (.var addr) fun ld =>
       .let_ ⟨.zext 32 64, (.var ld, ())⟩ fun z =>
       .let_ ⟨.add i64, (.var z.1, aAdd, ())⟩ fun s =>
       .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, .var s.1, ()) k) m := by
  refine wp_ld_nr_a0 hmNr rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_call_rd_pool_at hRd32 hctx hm hbase ?_ hidx hk
  cases aAdd <;> (
    dsimp [Arg.val] at haddEq ⊢
    rw [bv32_setWidth64_toNat, hidxEq, haddEq]; exact Nat.mod_eq_of_lt hoffFit)

private theorem wp_call_dt_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {R : Mem 64 → Prop}
    {aIn0 : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hpf : RawProbFramed in0) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff, ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "cpc_prob_dt_off" (aIn0, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hDtOff
  exact ⟨2#64, in0, R, rawProbFramedMode2_of_rawProbFramed hpf, hfit, hm, hk⟩

local fc_recipe! ld_nr (hm) := "
  first
  | refine wp_nr_ld_opar $hm ?_
  | refine wp_nr_ld_a1 $hm ?_
  | refine wp_nr_ld_sort_id $hm ?_
  | ((try c0_hfast_nogrp_nobound); first
    | refine wp_ld_nr_a0 $hm rfl ?_
    | refine wp_ld_nr_a1 $hm rfl ?_
    | refine wp_ld_nr_opar $hm rfl ?_
    | refine wp_ld_nr_sort_id $hm rfl ?_)"

local fc_recipe! guard0 := "
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact hret0"

local fc_recipe! guard0_r := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact hret0"

local fc_recipe! ld_nr_guard0 (hm) := "
  frecipe ld_nr $hm
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact hret0"

local fc_recipe! split_j_r (hJ) := "
  c0_hsplit_nobound
  rotate_left
  · c0_hfast_nogrp_nobound; exact $hJ"

private theorem wp_call_rd_dt_at {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {in0Ptr : BitVec 64} {in0 : List UInt8} {p : Prob} {rom : List UInt8} {R : Mem 64 → Prop}
    {idx : Nat} {aBase aWord : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hsp : splitIn0 in0 = some (p, rom)) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64)
    (hm : (bytes in0Ptr in0 ⋆ R) m)
    (hbase : aBase.val = in0Ptr + BitVec.ofNat 64 (probHdrAt in0).toWire.layout.dtOff)
    (hword : aWord.val.toNat = idx) (hidx : idx < p.dt.size)
    (hk : wp Γ Q X (k ((p.dt[idx]'hidx).toBitVec, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (aBase, aWord, ()) k) m := by
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, _, _, _, hdtBaseEq, hdtBnd, hdtGet⟩
  apply wp_call_of_spec; dsimp only [vals]; apply hRd32
  refine ⟨in0Ptr, in0, p.header.layout.dtOff / 4, R, hbase.trans hdtBaseEq, hfit,
    by rw [hword]; omega, hm, ?_⟩
  rw [hword, hdtGet idx hidx]; exact hk

section DagCtxSteppers

variable {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
  {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
  {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}

private theorem wp_call_spack_dt_ctx (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : (((rawNodeSpack in0 cert nid) >>> (32 : Val i64)) = 9#64 →
            ∃ dtId, (⟨p, c⟩ : DagView).nodeSortExt nid = .dt dtId) →
          wp Γ Q X (k (rawNodeSpack in0 cert nid, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack"
      (aIn0, aCert, aNid, ()) k) m :=
  wp_call_spack_ctx hSpack hctx hm haIn0 haCert hnid haNid fun hspMatch =>
    hk fun h9 => by
      have h9' : (rawNodeSpack in0 cert nid >>> 32) = 9#64 := by
        change (rawNodeSpack in0 cert nid >>> 32#64) = 9#64 at h9
        rwa [BitVec.ushiftRight_eq'] at h9
      rcases hspMatch.2.2.2.2.2.2.mp h9' with ⟨dtId, _, hsDt, _⟩; exact ⟨dtId, hsDt⟩

private theorem wp_call_term_ctor_ctx (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec)
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (hk : ∀ r : BitVec 32,
      (r ≠ 0xFFFFFFFF#32 → ∃ csym : UInt32,
        dagDtTermCtor? ⟨p, c⟩ nid = some csym ∧ r = csym.toBitVec) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [i32]) "cpc_dt_term_ctor"
      (aIn0, aCert, aNid, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0, haCert]; apply hTermCtor
  refine ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, by rwa [haNid], hm, ?_⟩
  rw [haNid]
  cases htc : dagDtTermCtor? ⟨p, c⟩ nid with
  | none => exact hk 0xFFFFFFFF#32 (fun h => absurd rfl h)
  | some csym => exact hk csym.toBitVec (fun _ => ⟨csym, htc, rfl⟩)

private theorem wp_call_find_pair_ctx (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
    {aIn0 : Arg Val i64} {aSid aC1 aC2 : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawDtPairFound p (UInt32.ofBitVec aSid.val)
        (UInt32.ofBitVec aC1.val) (UInt32.ofBitVec aC2.val)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32, i32]) (bs := [i64]) "cpc_dt_find_pair"
      (aIn0, aSid, aC1, aC2, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hFindPair
  exact ⟨in0, p, rom, bytes certPtr cert ⋆ R, hctx.1.1, hctx.1.2.1, hctx.2.1,
    (hctx.2.2.2.2.2 rfl).1, (by fperm hm), hk⟩

private theorem wp_call_find_ctor_ctx (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    {aIn0 : Arg Val i64} {aSid aCsym : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m) (haIn0 : aIn0.val = in0Ptr)
    (hk : ∀ r : BitVec 64, (r ≠ 0#64 → 1 ≤ r.toNat ∧ ∃ cw : DtCtorWire,
        RawDtCtorFound p (UInt32.ofBitVec aSid.val) (UInt32.ofBitVec aCsym.val)
          (r.toNat - 1) cw) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := [i64]) "cpc_dt_find_ctor"
      (aIn0, aSid, aCsym, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]; rw [haIn0]; apply hFindCtor
  exact ⟨in0, p, rom, bytes certPtr cert ⋆ R, hctx.1.1, hctx.1.2.1, hctx.2.1,
    (hctx.2.2.2.2.2 rfl).1, (by fperm hm), hk⟩

end DagCtxSteppers

private theorem wp_call_spack_dt_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
    {nid : Nat} {aIn0 aCert : Arg Val i64} {aNid : Arg Val i32}
    {hmC : Ty.bool = i64.mask} {eF : Expr Val Cont [i64]}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr)
    (hnid : nid < p.nodes.size + c.nodesX.size) (haNid : aNid.val.toNat = nid)
    (herr0 : Q (0#64, ()) m)
    (hk : (∃ dtId, (⟨p, c⟩ : DagView).nodeSortExt nid = .dt dtId) → wp Γ Q X eF m) :
    wp Γ Q X
      (.call (as := [i64, i64, i32]) (bs := [i64]) "cpc_node_spack" (aIn0, aCert, aNid, ()) fun r =>
        .let_ ⟨.lshr i64, (.var r.1, .imm 32, ())⟩ fun sh =>
        .let_ ⟨.cmp .ne i64 .bool hmC, (.var sh.1, .imm 9, ())⟩ fun cmp =>
        .jnz (.var cmp.1) (.ret (.imm 0, ())) eF) m := by
  refine wp_call_spack_dt_ctx hSpack hctx hm haIn0 haCert hnid haNid fun hsp => ?_
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact herr0
  · exact hk (hsp hc)

private theorem wp_ld_sort_find_ctor_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    {in0Ptr certPtr addr : BitVec 64} {in0 cert : List UInt8}
    {p : Prob} {rom : List UInt8} {c : Cert} {allSorts : Array SmtSort}
    {allSyms : Array (SymKind × FunSig)} {allNodes : Array ValidNodeInfo}
    {R Rnr : Mem 64 → Prop} {nr : CpcNodeRec} {aIn0 : Arg Val i64} {aCsym : Arg Val i32}
    {hmC : Ty.bool = i64.mask} {eF : Tup Val [i64] → Expr Val Cont [i64]}
    (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hmNr : (bytes addr nr.toBytes ⋆ Rnr) m) (haIn0 : aIn0.val = in0Ptr)
    (herr0 : Q (0#64, ()) m)
    (hk : ∀ fcR : BitVec 64, 1 ≤ fcR.toNat → ∀ cw : DtCtorWire,
      RawDtCtorFound p (UInt32.ofBitVec nr.sort_id) (UInt32.ofBitVec aCsym.val)
        (fcR.toNat - 1) cw →
      wp Γ Q X (eF (fcR, ())) m) :
    wp Γ Q X
      (.let_ ⟨.add i64, (.var addr, .imm 12, ())⟩ fun p =>
       .load i32 (.var p.1) fun ld =>
       .call (as := [i64, i32, i32]) (bs := [i64]) "cpc_dt_find_ctor"
         (aIn0, .var ld, aCsym, ()) fun r =>
       .let_ ⟨.cmp .eq i64 .bool hmC, (.var r.1, .imm 0, ())⟩ fun cmp =>
       .jnz (.var cmp.1) (.ret (.imm 0, ())) (eF r)) m := by
  refine wp_nr_ld_sort_id hmNr (wp_call_find_ctor_ctx hFindCtor hctx hm haIn0 fun fcR hOk => ?_)
  c0_hsplit_nobound
  · c0_hfast_nogrp_nobound; exact herr0
  · rcases hOk hc with ⟨hge1, cw, hfound⟩; exact hk fcR hge1 cw hfound

/-! ## 2. `cpc_dt_find_ctor`, `cpc_dt_find_pair`, and `cpc_dt_term_ctor` WP Proofs -/

public theorem cpc_dt_find_ctor_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtFindCtorSpec xs m Q X → Func.wp Γ cpc_dt_find_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, sortId, ctorSym, ⟨⟩⟩ m Q X ⟨in0, p, rom, R, hpf, hfit, hsp, hdtWf, hm, hQ⟩
  rcases decodeDtTable_of_dtDeclsWf hdtWf with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, h64, hdtSz, _, _, _, _⟩
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr h64 (by omega) hm
  unfold Func.wp cpc_dt_find_ctor_body
  refine wp_call_dt_off hDtOff hpf hfit hm rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_hdr64_ld_u32 36 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
    (CpcProbHdr.slice_n_dt ph) ?_
  clear hmPh; c0_hfast_nogrp_nobound
  have hnDtVal : (BitVec.setWidth 64 ph.n_dt).toNat = p.dt.size := by
    rw [bv32_setWidth64_toNat, hdtSz]
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact ph.n_dt.isLt
  refine wp_loop_inv_same (ts := [i64])
    (fun (pos, ()) => pos.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
      (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt pos.toNat rem p.dt.size)
    (fun (pos, ()) => p.dt.size - pos.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩)
    (fun J (pos, ()) ⟨hposLe, rem, hremSub, hremAt⟩ ih => ?_)
  c0_hsplit_nobound
  · have hposLt : pos.toNat < p.dt.size := by
      rw [Nat.mod_eq_of_lt (by omega), ← hdtSz] at hc; exact hc
    cases rem with
    | nil => have := hremAt.1; omega
    | cons dw rest =>
      have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      have hmidLe : pos.toNat + 2 ≤ mid ∧ mid ≤ p.dt.size := dtCtorsAt_pos_le hctAt
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_val_toNat (by omega)
      refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat) rfl (by omega) ?_
      c0_hfast_nogrp_nobound
      refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat + 1)
        (by dsimp [Arg.val]; exact hposAdd1) (by omega) ?_
      have hctSz32 : dw.ctors.size < 2 ^ 32 := by
        have h1 := dtCtorsAt_len_le hctAt; simp at h1; omega
      have hncNat : (p.dt[pos.toNat + 1]'(by omega)).toBitVec.toNat = dw.ctors.size := by
        rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32]
      c0_hfast_nogrp_nobound
      refine wp_loop_inv_same (ts := [i64, i32])
        (fun (pCur, c, ()) => pos.toNat + 2 ≤ pCur.toNat ∧ pCur.toNat ≤ mid ∧
          c.toNat ≤ dw.ctors.size ∧ ∃ crem : List DtCtorWire,
            (∀ cw ∈ crem, cw ∈ dw.ctors.toList) ∧
            DtCtorsAt p.dt pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size)
        (fun (_, c, ()) => dw.ctors.size - c.toNat)
        (fun JI hJI => by
          c0_hfast_nogrp_nobound
          exact hJI (pos + (2 : Val i64), 0#32, ())
            ⟨by rw [hposAdd2]; exact Nat.le_refl _, by rw [hposAdd2]; exact hmidLe.1,
             Nat.zero_le _, dw.ctors.toList, fun _ h => h, by rwa [hposAdd2], by simp⟩)
        (fun JI (pCur, c, ()) ⟨hpGe2, hpLeMid, hcLe, crem, hcremSub, hcremAt, hcLen⟩ ihI => ?_)
      c0_hsplit_nobound
      · have hcLt : c.toNat < dw.ctors.size := by rwa [hncNat] at hc
        cases crem with
        | nil => simp at hcLen; omega
        | cons cw crest =>
          have hcwMem : cw ∈ dw.ctors.toList := hcremSub cw (List.mem_cons_self ..)
          rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
            ⟨mid2, hfitC, hmid2Eq, hmid2Le, hpAdd1, hcw0, hcw1, hcwSels, hpNext, hcrestAt⟩
          refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat) rfl (by omega) ?_
          c0_hfast_nogrp_nobound
          refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat + 1)
            (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
          have hcSucc : (c + (1 : Val i32)).toNat = c.toNat + 1 :=
            cpc_bv32_succ_val_toNat (by omega)
          have hpAdd3 : (pCur + (3 : Val i64)).toNat = pCur.toNat + 3 :=
            bv64_add_const_toNat (c := 3) (by omega)
          refine wp_join0_same_unit
            (fun _ => by
              (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
              exact ihI (_, c + (1 : Val i32), ()) (by dsimp only; rw [hcSucc]; omega)
                ⟨by change (pCur + (2 : Val i64) + _).toNat ≥ _; rw [hpNext]; omega,
                 by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
                 by rw [hcSucc]; omega, crest,
                 fun x hx => hcremSub x (List.mem_cons_of_mem _ hx),
                 by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid; rwa [hpNext],
                 by simp at hcLen; rw [hcSucc]; omega⟩)
            (fun _ hJskip => ?_)
          frecipe split_j_r hJskip; have hdsEq := hc
          frecipe split_j_r hJskip; have hcsEq := hc
          have hdsMatch : dw.sortId = UInt32.ofBitVec sortId := by
            rw [hws0] at hdsEq; exact UInt32.toBitVec_inj.mp hdsEq
          have hcsMatch : cw.ctorSym = UInt32.ofBitVec ctorSym := by
            rw [hcw0] at hcsEq; exact UInt32.toBitVec_inj.mp hcsEq
          c0_hfast_nogrp_nobound; apply hQ (pCur + (3 : Val i64)); intro _; rw [hpAdd3]
          refine ⟨by omega, cw, dts, hdec, dw, hdwMem, hdsMatch, hcwMem, hcsMatch,
            by omega, by omega, ?_, fun j hj => ?_⟩
          · rw [show pCur.toNat + 3 - 1 - 1 = pCur.toNat + 1 by omega,
              Array.getElem?_eq_getElem (by omega), hcw1]
          · rw [show pCur.toNat + 3 - 1 + j = pCur.toNat + 2 + j by omega,
              hcwSels j hj, Array.getElem?_eq_getElem hj]
      · have hcGe : dw.ctors.size ≤ c.toNat := by
          have h1 := Nat.le_of_not_lt hc; rwa [hncNat] at h1
        cases crem with
        | cons _ _ => simp at hcLen; omega
        | nil =>
          c0_hfast_nogrp_nobound
          exact ih (pCur, ()) (by dsimp only; have := hcremAt.1; omega)
            ⟨by have := hcremAt.1; omega, rest,
             fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [← hcremAt.1]⟩
  · c0_hfast_nogrp_nobound; exact hQ 0#64 (fun h => absurd rfl h)

public theorem cpc_dt_find_pair_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtFindPairSpec xs m Q X → Func.wp Γ cpc_dt_find_pair_body xs m Q X := by
  rintro ⟨in0Ptr, sortId, c1, c2, ⟨⟩⟩ m Q X ⟨in0, p, rom, R, hpf, hfit, hsp, hdtWf, hm, hQ⟩
  rcases decodeDtTable_of_dtDeclsWf hdtWf with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hsp with ⟨_, h64, hdtSz, _, _, _, _⟩
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr h64 (by omega) hm
  unfold Func.wp cpc_dt_find_pair_body
  refine wp_call_dt_off hDtOff hpf hfit hm rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_hdr64_ld_u32 36 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
    (CpcProbHdr.slice_n_dt ph) ?_
  clear hmPh; c0_hfast_nogrp_nobound
  have hnDtVal : (BitVec.setWidth 64 ph.n_dt).toNat = p.dt.size := by
    rw [bv32_setWidth64_toNat, hdtSz]
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact ph.n_dt.isLt
  refine wp_loop_inv_same (ts := [i64])
    (fun (pos, ()) => pos.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
      (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt pos.toNat rem p.dt.size)
    (fun (pos, ()) => p.dt.size - pos.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩)
    (fun J (pos, ()) ⟨hposLe, rem, hremSub, hremAt⟩ ih => ?_)
  c0_hsplit_nobound
  · have hposLt : pos.toNat < p.dt.size := by
      rw [Nat.mod_eq_of_lt (by omega), ← hdtSz] at hc; exact hc
    cases rem with
    | nil => have := hremAt.1; omega
    | cons dw rest =>
      have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      have hmidLe : pos.toNat + 2 ≤ mid ∧ mid ≤ p.dt.size := dtCtorsAt_pos_le hctAt
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_val_toNat (by omega)
      refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat) rfl (by omega) ?_
      c0_hfast_nogrp_nobound
      refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pos.toNat + 1)
        (by dsimp [Arg.val]; exact hposAdd1) (by omega) ?_
      have hctSz32 : dw.ctors.size < 2 ^ 32 := by
        have h1 := dtCtorsAt_len_le hctAt; simp at h1; omega
      have hncNat : (p.dt[pos.toNat + 1]'(by omega)).toBitVec.toNat = dw.ctors.size := by
        rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32]
      c0_hfast_nogrp_nobound
      refine wp_loop_inv_same (ts := [i64, i32, i32, i32])
        (fun (pCur, f1, f2, c, ()) =>
          pos.toNat + 2 ≤ pCur.toNat ∧ pCur.toNat ≤ mid ∧ c.toNat ≤ dw.ctors.size ∧
          (f1 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
            ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1) ∧
          (f2 = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
            ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2) ∧
          ∃ crem : List DtCtorWire, (∀ cw ∈ crem, cw ∈ dw.ctors.toList) ∧
            DtCtorsAt p.dt pCur.toNat crem mid ∧ c.toNat + crem.length = dw.ctors.size)
        (fun (_, _, _, c, ()) => dw.ctors.size - c.toNat)
        (fun JI hJI => by
          c0_hfast_nogrp_nobound
          exact hJI (pos + (2 : Val i64), 0#32, 0#32, 0#32, ())
            ⟨by rw [hposAdd2]; exact Nat.le_refl _, by rw [hposAdd2]; exact hmidLe.1, Nat.zero_le _,
             fun h => absurd h (by decide), fun h => absurd h (by decide),
             dw.ctors.toList, fun _ h => h, by rwa [hposAdd2], by simp⟩)
        (fun JI (pCur, f1, f2, c, ())
          ⟨hpGe2, hpLeMid, hcLe, hf1, hf2, crem, hcremSub, hcremAt, hcLen⟩ ihI => ?_)
      c0_hsplit_nobound
      · have hcLt : c.toNat < dw.ctors.size := by rwa [hncNat] at hc
        cases crem with
        | nil => simp at hcLen; omega
        | cons cw crest =>
          have hcwMem : cw ∈ dw.ctors.toList := hcremSub cw (List.mem_cons_self ..)
          rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
            ⟨mid2, hfitC, _, hmid2Le, hpAdd1, hcw0, _, _, hpNext, hcrestAt⟩
          refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat) rfl (by omega) ?_
          c0_hfast_nogrp_nobound
          refine wp_call_rd_dt_at hRd32 hsp hfit hm rfl (idx := pCur.toNat + 1)
            (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
          have hcSucc : (c + (1 : Val i32)).toNat = c.toNat + 1 :=
            cpc_bv32_succ_val_toNat (by omega)
          refine wp_join_same (ts := [i32, i32])
            (fun (f1', f2', ()) =>
              (f1' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
                ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1) ∧
              (f2' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
                ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2))
            (fun _ (f1', f2', ()) ⟨hf1', hf2'⟩ => by
              (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
              exact ihI (_, f1', f2', c + (1 : Val i32), ()) (by dsimp only; rw [hcSucc]; omega)
                ⟨by change (pCur + (2 : Val i64) + _).toNat ≥ _; rw [hpNext]; omega,
                 by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
                 by rw [hcSucc]; omega, hf1', hf2', crest,
                 fun x hx => hcremSub x (List.mem_cons_of_mem _ hx),
                 by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid; rwa [hpNext],
                 by simp at hcLen; rw [hcSucc]; omega⟩)
            (fun _ hJf => ?_)
          frecipe split_j_r (hJf (f1, f2, ()) ⟨hf1, hf2⟩)
          have hdsMatch : dw.sortId = UInt32.ofBitVec sortId := by
            rw [hws0] at hc; exact UInt32.toBitVec_inj.mp hc
          refine wp_join_same (ts := [i32])
            (fun (f1', ()) => f1' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
              ∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = UInt32.ofBitVec c1)
            (fun _ (f1', ()) hf1' => by
              (try dsimp (config := { zeta := false }) only [Blocks.get])
              refine wp_join_same (ts := [i32])
                (fun (f2', ()) => f2' = 1#32 → dw.sortId = UInt32.ofBitVec sortId ∧
                  ∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = UInt32.ofBitVec c2)
                (fun _ (f2', ()) hf2' => by
                  (try dsimp (config := { zeta := false }) only [Blocks.get])
                  c0_hfast_nogrp_nobound
                  exact hJf (f1', f2', ()) ⟨hf1', hf2'⟩)
                (fun _ hJf2 => ?_)
              c0_hsplit_nobound
              · rw [hcw0] at hc; c0_hfast_nogrp_nobound
                exact hJf2 (1#32, ()) (fun _ => ⟨hdsMatch, cw, hcwMem, UInt32.toBitVec_inj.mp hc⟩)
              · c0_hfast_nogrp_nobound; exact hJf2 (f2, ()) hf2)
            (fun _ hJf1 => ?_)
          c0_hsplit_nobound
          · rw [hcw0] at hc; c0_hfast_nogrp_nobound
            exact hJf1 (1#32, ()) (fun _ => ⟨hdsMatch, cw, hcwMem, UInt32.toBitVec_inj.mp hc⟩)
          · c0_hfast_nogrp_nobound; exact hJf1 (f1, ()) hf1
      · have hcGe : dw.ctors.size ≤ c.toNat := by
          have h1 := Nat.le_of_not_lt hc; rwa [hncNat] at h1
        cases crem with
        | cons _ _ => simp at hcLen; omega
        | nil =>
          have hpEqMid : pCur.toNat = mid := hcremAt.1.symm
          c0_hfast_nobound
          · refine hQ 1#64 (Or.inr rfl) fun _ => ?_
            rcases hf1 (by wnf_omega) with ⟨hdsM, cw1, hcw1M, hc1E⟩
            rcases hf2 (by wnf_omega) with ⟨_, cw2, hcw2M, hc2E⟩
            exact ⟨dts, hdec, dw, hdwMem, hdsM, ⟨cw1, hcw1M, hc1E⟩, ⟨cw2, hcw2M, hc2E⟩⟩
          · exact ih (pCur, ()) (by dsimp only; omega)
              ⟨by omega, rest, fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [hpEqMid]⟩
          · exact ih (pCur, ()) (by dsimp only; omega)
              ⟨by omega, rest, fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [hpEqMid]⟩
  · c0_hfast_nogrp_nobound; exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))

public theorem cpc_dt_term_ctor_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcDtTermCtorSpec xs m Q X → Func.wp Γ cpc_dt_term_ctor_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, htid, hm, hQ⟩
  rcases rawDagCtx_inv hctx with ⟨_, _, hpHdr, _, hsP, hsyP, _⟩
  let ph := probHdrAt in0
  have hin0Le : in0.length ≤ 2 ^ 64 := by have := hctx.1.2.1; omega
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by fperm hm
  have hmPh := bytes_focus_probHdr hctx.1.1.1 hin0Le hmIn0
  unfold Func.wp cpc_dt_term_ctor_body
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htid rfl fun wnr _ hwnr hmNode => ?_
  have hnb := nodeRec_bounds_of_rawDagCtx hctx htid hwnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, _, _, hsymRefB, hsymAppB⟩
  rcases cpc_raw_op_ar_decode hopEq harEq with ⟨_, hopIff, harIff⟩
  have hopRefIff := hopIff NodeOp.symRef.toUInt16
  have hopAppIff := hopIff NodeOp.symApp.toUInt16
  have harRefIff := harIff .symRef
  have harAppIff := harIff .symApp
  frecipe ld_nr hmNode; frecipe ld_nr hmNode
  c0_hfast_nogrp_nobound
  refine wp_join_same (ts := [i32])
    (fun (csymW, ()) => ∃ csym : UInt32, csymW = csym.toBitVec ∧
      (if wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0 then some wnr.a0
       else if wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 && 2 ≤ wnr.a1.toNat then
         ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[wnr.a0.toNat]?
       else none) = some csym)
    (fun _ (csymW, ()) ⟨csym, hcsymBv, hcsymOpt⟩ => ?_)
    (fun _ hJcs => ?_)
  · (try dsimp (config := { zeta := false }) only [Blocks.get]); subst hcsymBv
    refine wp_hdr64_ld_u32 12 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
      (CpcProbHdr.slice_n_syms ph) ?_
    have hnSymsEq : ph.n_syms.toNat = p.syms.size := by rw [hsyP, hpHdr]; rfl
    c0_hsplit_nobound
    · have hge : p.syms.size ≤ csym.toNat := by
        have h1 : ph.n_syms.toNat ≤ csym.toBitVec.toNat := hc
        rwa [hnSymsEq] at h1
      c0_hfast_nogrp_nobound
      have hnone : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
        unfold dagDtTermCtor?; simp only [hwnr, hcsymOpt]; simp [Nat.not_lt.mpr hge]
      simpa [hnone] using hQ
    · have hltSyms : csym.toNat < p.syms.size := by
        have h1 : csym.toBitVec.toNat < ph.n_syms.toNat := Nat.lt_of_not_ge hc
        rwa [hnSymsEq] at h1
      refine wp_hdr64_ld_u32 8 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
        (CpcProbHdr.slice_n_sorts ph) ?_
      c0_hfast_nogrp_nobound
      have hnSortsRaw : ph.n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := rfl
      have hnSymsRaw : ph.n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := rfl
      have hpb := probLayout_bounds hctx.1.1
      have hyOff : 64 + 16 * (ph.n_sorts.toNat + csym.toNat) + 16 ≤ in0.length := by
        dsimp only at hpb; omega
      have hmYr := bytes_focus_symRec hyOff hin0Le hmIn0
      let yr := symRecAt in0 (64 + 16 * (ph.n_sorts.toNat + csym.toNat))
      have hyrAddr :
          (in0Ptr + (64 : Val i64) +
            ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 csym.toBitVec) <<<
              (4 : Val i64))) + (4 : Val i64) =
          in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + csym.toNat)) +
            BitVec.ofNat 64 4 := by
        congr 1; rw [BitVec.add_assoc]; congr 1
        simpa [Nat.add_zero] using bv64_hdr_off3_eq ph.n_sorts csym.toBitVec 0#32
      refine wp_load_bytes_off 4 rfl (by decide) hmYr hyrAddr
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
        yr.slice_kind_arity ?_
      have hyrWire : yr.toWire? = some (p.syms[csym.toNat]'hltSyms) := by
        have hw := rawSymRec_toWire?_of_decode hctx.2.1 hctx.2.2.1 (sid := csym.toNat) (by omega)
        unfold rawSymRec DagView.symRec? at hw
        have hltP : csym.toNat < (probHdrAt in0).toWire.nSyms.toNat := by omega
        simp only [hltP, hltSyms, ↓reduceIte, ↓reduceDIte] at hw; exact hw
      have hctorIff : (yr.kind_arity &&& 0xFF#32) = 2#32 ↔
          (p.syms[csym.toNat]'hltSyms).kind = .ctorSym := by
        unfold CpcSymRec.toWire? SymRec.ofRaw? at hyrWire
        dsimp only [Bind.bind, Option.bind] at hyrWire
        cases hsk : SymKind.ofUInt8? (UInt32.ofBitVec yr.kind_arity).toUInt8 with
        | none => rw [hsk] at hyrWire; cases hyrWire
        | some sk =>
          rw [hsk] at hyrWire; rw [← Option.some.inj hyrWire]; dsimp only
          have hlo8 : (yr.kind_arity &&& 0xFF#32).toNat =
              (UInt32.ofBitVec yr.kind_arity).toUInt8.toNat := by
            rw [BitVec.toNat_and, show (0xFF#32 : BitVec 32).toNat = 2 ^ 8 - 1 from rfl,
              Nat.and_two_pow_sub_one_eq_mod]; rfl
          have hcode := symKind_toUInt8_of_ofUInt8? hsk
          refine ⟨fun h2 => ?_, fun hkc => ?_⟩
          · have hb2 : (UInt32.ofBitVec yr.kind_arity).toUInt8 = 2 :=
              UInt8.toNat_inj.mp (by rw [← hlo8, h2]; rfl)
            rw [hb2] at hsk; exact (Option.some.inj hsk).symm
          · rw [hkc] at hcode
            exact BitVec.eq_of_toNat_eq (hlo8.trans (congrArg UInt8.toNat hcode.symm))
      c0_hfast_nobound
      · have hnotC : (p.syms[csym.toNat]'hltSyms).kind ≠ .ctorSym :=
          fun hk => (by wnf_omega : (yr.kind_arity &&& 0xFF#32) ≠ 2#32) (hctorIff.mpr hk)
        have hnone : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
          unfold dagDtTermCtor?
          have hkcF : ((p.syms[csym.toNat]'hltSyms).kind == .ctorSym) = false :=
            Bool.eq_false_iff.mpr fun h => hnotC ((symKind_beq_iff _ _).mp h)
          rw [hwnr]; dsimp only; rw [hcsymOpt]; dsimp only; simp [hltSyms, hkcF]
        simpa [hnone] using hQ
      · have hisC : (p.syms[csym.toNat]'hltSyms).kind = .ctorSym := hctorIff.mp (by wnf_omega)
        have hsome : dagDtTermCtor? ⟨p, c⟩ tid.toNat = some csym := by
          unfold dagDtTermCtor?
          have hkcT : ((p.syms[csym.toNat]'hltSyms).kind == .ctorSym) = true :=
            (symKind_beq_iff _ _).mpr hisC
          rw [hwnr]; dsimp only; rw [hcsymOpt]; dsimp only; simp [hltSyms, hkcT]
        simpa [hsome] using hQ
  · have hretNone (hnone :
        (if wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0 then some wnr.a0
         else if wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 && 2 ≤ wnr.a1.toNat then
           ((⟨p, c⟩ : DagView).poolForNode tid.toNat)[wnr.a0.toNat]?
         else none) = none) : Q (0xFFFFFFFF#32, ()) m := by
      have hd : dagDtTermCtor? ⟨p, c⟩ tid.toNat = none := by
        unfold dagDtTermCtor?; rw [hwnr]; dsimp only; rw [hnone]
      simpa [hd] using hQ
    refine wp_join0_same (¬ (wnr.ar = .symRef ∧ wnr.op = NodeOp.symRef.toUInt16 ∧ wnr.a1 = 0))
      (fun _ hnotRef => ?_) (fun _ hJelse => ?_)
    · (try dsimp (config := { zeta := false }) only [Blocks.get])
      have hrefB : (wnr.ar == .symRef && wnr.op == NodeOp.symRef.toUInt16 && wnr.a1 == 0) =
          false := Bool.eq_false_iff.mpr fun ht => by
        simp only [Bool.and_eq_true, arityCode_beq_iff, beq_iff_eq] at ht
        exact hnotRef ⟨ht.1.1, ht.1.2, ht.2⟩
      c0_hsplit_nobound
      · have harA : wnr.ar = .symApp := harAppIff.mp hc
        rcases hsymAppB harA with ⟨hopA, ha1Ge2, hpoolLe, _⟩
        c0_hsplit_nobound
        · frecipe ld_nr hmNode; c0_hsplit_nobound
          · refine wp_call_pool_base_ctx hPoolBase tid.toNat hctx hm rfl rfl rfl ?_
            frecipe ld_nr hmNode; c0_hfast_nogrp_nobound
            have ha0LtPool : wnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode tid.toNat).size := by
              omega
            refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wnr.a0.toNat)
              (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, ha0Eq, UInt32.toNat_toBitVec])
              ha0LtPool ?_
            c0_hfast_nogrp_nobound
            refine hJcs (_, ()) ⟨_, rfl, ?_⟩
            have happB : (wnr.ar == .symApp && wnr.op == NodeOp.symApp.toUInt16 &&
                decide (2 ≤ wnr.a1.toNat)) = true := by simp [harA, hopA, ha1Ge2, arityCode_beq_iff]
            simp only [hrefB, Bool.false_eq_true, ↓reduceIte, happB,
              Array.getElem?_eq_getElem ha0LtPool]
          · exfalso; have hlt2 := Nat.lt_of_not_ge hc; rw [ha1Eq] at hlt2
            change wnr.a1.toNat < 2 at hlt2; omega
        · exfalso; exact hc (hopAppIff.mpr hopA)
      · c0_hfast_nogrp_nobound; apply hretNone
        have hna : wnr.ar ≠ .symApp := fun h => hc (harAppIff.mpr h)
        have haF : (wnr.ar == .symApp) = false :=
          Bool.eq_false_iff.mpr fun h => hna ((arityCode_beq_iff _ _).mp h)
        simp [hrefB, haF]
    · c0_hsplit_nobound
      · have harR : wnr.ar = .symRef := harRefIff.mp hc
        rcases hsymRefB harR with ⟨hopR, ha1R, _⟩
        c0_hsplit_nobound
        · frecipe ld_nr hmNode; c0_hsplit_nobound
          · frecipe ld_nr hmNode; c0_hfast_nogrp_nobound; rw [ha0Eq]
            refine hJcs (wnr.a0.toBitVec, ()) ⟨wnr.a0, rfl, ?_⟩
            simp [harR, hopR, ha1R, arityCode_beq_iff]
          · exfalso; exact hc (by rw [ha1Eq, ha1R]; rfl)
        · exfalso; exact hc (hopRefIff.mpr hopR)
      · c0_hfast_nogrp_nobound
        exact hJelse fun ⟨harR, _, _⟩ => hc (harRefIff.mpr harR)

/-! ## 3. `cpc_check_dt_split` WP Proof -/

private theorem filterMap_range_pool_eq {pool : Array UInt32} {off cnt : Nat}
    (hbnd : off + cnt ≤ pool.size) :
    let lits := (List.range cnt).filterMap fun k => pool[off + k]?
    lits.length = cnt ∧ ∀ k (_hk : k < cnt), lits[k]? = some (pool[off + k]'(by omega)) := by
  dsimp only
  have heq : ((List.range cnt).filterMap fun k => pool[off + k]?) =
      (List.range cnt).map fun k => pool[off + k]?.getD 0 := by
    induction cnt with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, ih (by omega)]
      simp [Array.getElem?_eq_getElem (show off + n < pool.size by omega)]
  rw [heq]; refine ⟨by simp, fun k hk => ?_⟩
  rw [List.getElem?_map, List.getElem?_range hk]
  simp [Array.getElem?_eq_getElem (show off + k < pool.size by omega)]

private theorem dtCtors_getElem_of_at {ws : Array UInt32} :
    ∀ (crem : List DtCtorWire) (pCur mid : Nat), DtCtorsAt ws pCur crem mid →
      ∀ (ctors : Array DtCtorWire) (c : Nat), ctors.toList.drop c = crem →
        ∀ cw crest, crem = cw :: crest → ∃ hc : c < ctors.size, ctors[c]'hc = cw := by
  intro crem _ _ _ ctors c hdrop cw crest hcons
  rw [hcons] at hdrop
  have hltL : c < ctors.toList.length := Classical.byContradiction fun hge => by
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)] at hdrop; cases hdrop
  have hc : c < ctors.size := by simpa using hltL
  have h1 := List.drop_eq_getElem_cons hltL; rw [hdrop] at h1
  exact ⟨hc, by simpa [Array.getElem_toList] using (List.cons.inj h1).1.symm⟩

private def DtSplitShape (in0Ptr certPtr : BitVec 64) (in0 cert : List UInt8)
    (p : Prob) (c : Cert) (concl carVal : BitVec 32) (wcnr : NodeRec) :
    Tup Val [i32, i32, i64] → Prop :=
  fun (clen, t0, cpbase, ()) =>
    t0.toNat < p.nodes.size + c.nodesX.size ∧
    ∃ lits : List UInt32, lits.length = clen.toNat ∧
      ((clen = 1#32 ∧ lits = [UInt32.ofNat concl.toNat]) ∨
       (clen = 2#32 ∧ carVal = 2#32 ∧ wcnr.ar = .inline2 ∧ wcnr.op = NodeOp.or.toUInt16 ∧
         wcnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
         wcnr.a1.toNat < p.nodes.size + c.nodesX.size ∧ lits = [wcnr.a0, wcnr.a1]) ∨
       (2 ≤ clen.toNat ∧ carVal ≠ 2#32 ∧ clen = wcnr.a1.toBitVec ∧
         wcnr.ar = .pooled ∧ wcnr.op = NodeOp.or.toUInt16 ∧
         cpbase = rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ concl.toNat))
           in0Ptr certPtr in0 cert ∧
         wcnr.a0.toNat + wcnr.a1.toNat ≤ ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size ∧
         (∀ j (_hj : j < wcnr.a1.toNat)
           (h0 : wcnr.a0.toNat + j < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size),
           (((⟨p, c⟩ : DagView).poolForNode concl.toNat)[wcnr.a0.toNat + j]'h0).toNat <
             p.nodes.size + c.nodesX.size) ∧
         lits = ((List.range wcnr.a1.toNat).filterMap fun k =>
           ((⟨p, c⟩ : DagView).poolForNode concl.toNat)[wcnr.a0.toNat + k]?)))

public theorem cpc_check_dt_split_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckDtSplitSpec xs m Q X → Func.wp Γ cpc_check_dt_split_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, concl, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconcl, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases decodeDtTable_of_dtDeclsWf (hctx.2.2.2.2.2 rfl).1 with ⟨dts, hdec, hdtAt0⟩
  rcases prob_dt_setup (in0Ptr := in0Ptr) hctx.2.1 with ⟨_, h64, hdtSz, _, _, _, _⟩
  let ph := probHdrAt in0
  have hin0Fit : in0Ptr.toNat + in0.length < 2 ^ 64 := hctx.1.2.1
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by fperm hm
  have hmPh := bytes_focus_probHdr h64 (by omega) hmIn0
  have hnDtVal : (BitVec.setWidth 64 ph.n_dt).toNat = p.dt.size := by
    rw [bv32_setWidth64_toNat, hdtSz]
  have hnDt32 : p.dt.size < 2 ^ 32 := by rw [hdtSz]; exact ph.n_dt.isLt
  unfold Func.wp cpc_check_dt_split_body
  refine wp_call_dt_off hDtOff hctx.1.1 hin0Fit hmIn0 rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_hdr64_ld_u32 36 hmPh (CpcProbHdr.toBytes_length ph) (by decide)
    (CpcProbHdr.slice_n_dt ph) ?_
  clear hmPh; c0_hfast_nogrp_nobound
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconcl rfl fun wcnr _ hwcnr hmCnr => ?_
  let cnr := rawNodeRec in0 cert concl.toNat
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hconcl hwcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0Eq, hca1Eq, _, hcopEq, hcarEq, _, _, _, hcInl2B, hcPoolB, _⟩
  rcases cpc_raw_op_ar_decode hcopEq hcarEq with ⟨_, hcopIff, hcarIff⟩
  have hcopOrIff := hcopIff NodeOp.or.toUInt16
  have hcarInl2Iff := hcarIff .inline2
  have hcarPoolIff := hcarIff .pooled
  frecipe ld_nr hmCnr; frecipe ld_nr hmCnr
  c0_hfast_nogrp_nobound
  let carVal : BitVec 32 := cnr.op_ar >>> (16 : Val i32)
  have hcarValInl2Iff : carVal = 2#32 ↔ wcnr.ar = .inline2 := by
    change (cnr.op_ar >>> 16#32) = 2#32 ↔ wcnr.ar = .inline2
    rw [BitVec.ushiftRight_eq']; exact hcarInl2Iff
  have hcarValPoolIff : carVal = 3#32 ↔ wcnr.ar = .pooled := by
    change (cnr.op_ar >>> 16#32) = 3#32 ↔ wcnr.ar = .pooled
    rw [BitVec.ushiftRight_eq']; exact hcarPoolIff
  let Pshape := DtSplitShape in0Ptr certPtr in0 cert p c concl carVal wcnr
  refine wp_join_same (ts := [i32, i32, i64]) Pshape
    (fun _ (clen, t0, cpbase, ()) ⟨ht0Lt, lits, hlitsLen, hshape⟩ => ?_)
    (fun _ hJshape => ?_)
  · (try dsimp (config := { zeta := false }) only [Blocks.get])
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht0Lt rfl fun wt0nr _ hwt0nr hmT0 => ?_
    let t0nr := rawNodeRec in0 cert t0.toNat
    have ht0nb := nodeRec_bounds_of_rawDagCtx hctx ht0Lt hwt0nr; dsimp only at ht0nb
    rcases ht0nb with ⟨_, _, _, _, _, ht0a1Eq, _, ht0opEq, ht0arEq, _, _, _, ht0Inl2B, _⟩
    rcases cpc_raw_op_ar_decode ht0opEq ht0arEq with ⟨ht0Exact, _, _⟩
    frecipe ld_nr_guard0 hmT0
    have ht0Test : wt0nr.ar = .inline2 ∧ wt0nr.op = NodeOp.dtTester.toUInt16 :=
      (ht0Exact NodeOp.dtTester.toUInt16 .inline2).mp hc
    have hxTidLt : wt0nr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases ht0Inl2B ht0Test.1 with ⟨_, _, _, hlt⟩ | ⟨hne, _⟩
      · exact Nat.lt_trans hlt ht0Lt
      · exact absurd ht0Test.2 hne
    frecipe ld_nr hmT0
    have hxBvLt : t0nr.a1.toNat < p.nodes.size + c.nodesX.size := by rw [ht0a1Eq]; exact hxTidLt
    refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hxBvLt rfl fun wxnr _ hwxnr hmX => ?_
    let xnr := rawNodeRec in0 cert t0nr.a1.toNat
    have hxnb := nodeRec_bounds_of_rawDagCtx hctx hxBvLt hwxnr; dsimp only at hxnb
    have hxSortEq : xnr.sort_id = wxnr.sortId.toBitVec := hxnb.2.2.2.2.2.2.1
    frecipe ld_nr hmX
    refine wp_loop_inv_same (ts := [i64])
      (fun (pos, ()) => pos.toNat ≤ p.dt.size ∧ ∃ rem : List DtDeclWire,
        (∀ d ∈ rem, d ∈ dts.toList) ∧ DtDeclsAt p.dt pos.toNat rem p.dt.size)
      (fun (pos, ()) => p.dt.size - pos.toNat)
      (fun J hJ => by
        c0_hfast_nogrp_nobound
        exact hJ (0#64, ()) ⟨Nat.zero_le _, dts.toList, fun _ h => h, hdtAt0⟩)
      (fun J (pos, ()) ⟨hposLe, rem, hremSub, hremAt⟩ ih => ?_)
    frecipe guard0_r
    have hposLt : pos.toNat < p.dt.size := by
      rw [Nat.mod_eq_of_lt (by omega), ← hdtSz] at hc; exact hc
    cases rem with
    | nil => have := hremAt.1; omega
    | cons dw rest =>
      have hdwMem : dw ∈ dts.toList := hremSub dw (List.mem_cons_self ..)
      rcases hremAt with ⟨h2ws, hws0, hws1, mid, hctAt, hrestAt⟩
      have hmidLe : pos.toNat + 2 ≤ mid ∧ mid ≤ p.dt.size := dtCtorsAt_pos_le hctAt
      have hposAdd1 : (pos + (1 : Val i64)).toNat = pos.toNat + 1 := bv64_add1_val_toNat (by omega)
      have hposAdd2 : (pos + (2 : Val i64)).toNat = pos.toNat + 2 := bv64_add2_val_toNat (by omega)
      refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl (idx := pos.toNat) rfl (by omega) ?_
      c0_hfast_nogrp_nobound
      refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
        (idx := pos.toNat + 1) (by dsimp [Arg.val]; exact hposAdd1) (by omega) ?_
      have hctSz32 : dw.ctors.size < 2 ^ 32 := by
        have h1 := dtCtorsAt_len_le hctAt; simp at h1; omega
      have hdsidW : (p.dt[pos.toNat]'(by omega)).toBitVec = dw.sortId.toBitVec := by rw [hws0]
      have hncNat : (p.dt[pos.toNat + 1]'(by omega)).toBitVec.toNat = dw.ctors.size := by
        rw [hws1, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hctSz32]
      refine wp_join_same (ts := [i64]) (fun (pNext, ()) => pNext.toNat = mid)
        (fun _ (pNext, ()) hpEqMid => by
          (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
          exact ih (pNext, ()) (by dsimp only; omega)
            ⟨by omega, rest, fun d hd => hremSub d (List.mem_cons_of_mem _ hd), by rwa [hpEqMid]⟩)
        (fun _ hJnext => ?_)
      refine wp_join0_same_unit
        (fun _ => by
          (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
          refine wp_loop_inv_same (ts := [i64, i32])
            (fun (pCur, cIdx, ()) => pCur.toNat ≤ mid ∧ cIdx.toNat ≤ dw.ctors.size ∧
              ∃ crem : List DtCtorWire,
                DtCtorsAt p.dt pCur.toNat crem mid ∧ cIdx.toNat + crem.length = dw.ctors.size)
            (fun (_, cIdx, ()) => dw.ctors.size - cIdx.toNat)
            (fun JI hJI => by
              c0_hfast_nogrp_nobound
              exact hJI (pos + (2 : Val i64), 0#32, ())
                ⟨by rw [hposAdd2]; exact hmidLe.1, Nat.zero_le _, dw.ctors.toList,
                 by rwa [hposAdd2], by simp⟩)
            (fun JI (pCur, cIdx, ()) ⟨hpLeMid, hcLe, crem, hcremAt, hcLen⟩ ihI => ?_)
          c0_hsplit_nobound
          · have hcLt : cIdx.toNat < dw.ctors.size := by rwa [hncNat] at hc
            cases crem with
            | nil => simp at hcLen; omega
            | cons cw crest =>
              rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
                ⟨mid2, hfitC, _, hmid2Le, hpAdd1, _, _, _, hpNext, hcrestAt⟩
              c0_hfast_nogrp_nobound
              refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
                (idx := pCur.toNat + 1) (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
              have hcSucc : (cIdx + (1 : Val i32)).toNat = cIdx.toNat + 1 :=
                cpc_bv32_succ_val_toNat (by omega)
              c0_hfast_nogrp_nobound
              exact ihI (_, cIdx + (1 : Val i32), ()) (by dsimp only; rw [hcSucc]; omega)
                ⟨by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
                 by rw [hcSucc]; omega, crest,
                 by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid; rwa [hpNext],
                 by simp at hcLen; rw [hcSucc]; omega⟩
          · have hcGe : dw.ctors.size ≤ cIdx.toNat := by
              have h1 := Nat.le_of_not_lt hc; rwa [hncNat] at h1
            cases crem with
            | cons _ _ => simp at hcLen; omega
            | nil => c0_hfast_nogrp_nobound; exact hJnext (pCur, ()) hcremAt.1.symm)
        (fun _ hJelse => ?_)
      frecipe split_j_r hJelse; have hdsEq := hc
      frecipe split_j_r hJelse; have hncEq := hc
      have hdsMatch : dw.sortId = wxnr.sortId := by
        rw [hdsidW, hxSortEq] at hdsEq; exact UInt32.toBitVec_inj.mp hdsEq
      have hncMatch : dw.ctors.size = clen.toNat := by rw [← hncNat, hncEq]
      c0_hfast_nogrp_nobound
      refine wp_loop_inv_same (ts := [i64, i32, i32])
        (fun (pCur, ok, cIdx, ()) =>
          pCur.toNat ≤ mid ∧ cIdx.toNat ≤ dw.ctors.size ∧
          (ok = 1#32 → ∀ j (_hj : j < cIdx.toNat) (hjSz : j < dw.ctors.size),
            ∃ (lc : UInt32) (lnr : NodeRec), lits[j]? = some lc ∧
              (⟨p, c⟩ : DagView).nodeRec? lc.toNat = some lnr ∧
              lnr.ar = .inline2 ∧ lnr.op = NodeOp.dtTester.toUInt16 ∧
              lnr.a0 = (dw.ctors[j]'hjSz).ctorSym ∧ lnr.a1 = wt0nr.a1) ∧
          ∃ crem : List DtCtorWire, dw.ctors.toList.drop cIdx.toNat = crem ∧
            DtCtorsAt p.dt pCur.toNat crem mid ∧ cIdx.toNat + crem.length = dw.ctors.size)
        (fun (_, _, cIdx, ()) => dw.ctors.size - cIdx.toNat)
        (fun JI hJI => by
          c0_hfast_nogrp_nobound
          exact hJI (pos + (2 : Val i64), 1#32, 0#32, ())
            ⟨by rw [hposAdd2]; exact hmidLe.1, Nat.zero_le _,
             fun _ _ hj _ => absurd hj (Nat.not_lt_zero _),
             dw.ctors.toList, List.drop_zero, by rwa [hposAdd2], by simp⟩)
        (fun JI (pCur, ok, cIdx, ())
          ⟨hpLeMid, hcLe, hokInv, crem, hdropC, hcremAt, hcLen⟩ ihI => ?_)
      c0_hsplit_nobound
      · have hcLt : cIdx.toNat < dw.ctors.size := by rwa [hncNat] at hc
        cases crem with
        | nil => simp at hcLen; omega
        | cons cw crest =>
          obtain ⟨_, hctorEq⟩ := dtCtors_getElem_of_at (cw :: crest) pCur.toNat mid hcremAt
            dw.ctors cIdx.toNat hdropC cw crest rfl
          rcases dtCtorWire_step_props hmidLe.2 hnDt32 hcremAt with
            ⟨mid2, hfitC, _, hmid2Le, hpAdd1, hcw0, _, _, hpNext, hcrestAt⟩
          refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl (idx := pCur.toNat) rfl
            (by omega) ?_
          c0_hfast_nogrp_nobound
          refine wp_call_rd_dt_at hRd32 hctx.2.1 hin0Fit hmIn0 rfl
            (idx := pCur.toNat + 1) (by dsimp [Arg.val]; exact hpAdd1) (by omega) ?_
          have hcsymW : (p.dt[pCur.toNat]'(by omega)).toBitVec = cw.ctorSym.toBitVec := by rw [hcw0]
          have hcSucc : (cIdx + (1 : Val i32)).toNat = cIdx.toNat + 1 :=
            cpc_bv32_succ_val_toNat (by omega)
          let Plc : Tup Val [i32] → Prop := fun (lcW, ()) =>
            lcW.toNat < p.nodes.size + c.nodesX.size ∧
            lits[cIdx.toNat]? = some (UInt32.ofBitVec lcW)
          refine wp_join_same (ts := [i32]) Plc
            (fun _ (lcW, ()) ⟨hlcLt, hlcAt⟩ => ?_) (fun _ hJlc => ?_)
          · (try dsimp (config := { zeta := false }) only [Blocks.get])
            refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlcLt rfl
              fun wlnr _ hwlnr hmLnr => ?_
            have hlnb := nodeRec_bounds_of_rawDagCtx hctx hlcLt hwlnr; dsimp only at hlnb
            rcases hlnb with ⟨_, _, _, _, hla0Eq, hla1Eq, _, hlopEq, hlarEq, _⟩
            rcases cpc_raw_op_ar_decode hlopEq hlarEq with ⟨hlExact, _, _⟩
            refine wp_join_same (ts := [i32])
              (fun (ok', ()) => ok' = 1#32 → ok = 1#32 ∧ wlnr.ar = .inline2 ∧
                wlnr.op = NodeOp.dtTester.toUInt16 ∧ wlnr.a0 = cw.ctorSym ∧ wlnr.a1 = wt0nr.a1)
              (fun _ (ok', ()) hok' => by
                (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
                refine ihI (_, ok', cIdx + (1 : Val i32), ())
                  (by dsimp only; rw [hcSucc]; omega)
                  ⟨by change (pCur + (2 : Val i64) + _).toNat ≤ mid; rw [hpNext]; exact hmid2Le,
                   by rw [hcSucc]; omega, fun h1 j hj hjSz => ?_, crest, ?_,
                   by change DtCtorsAt p.dt (pCur + (2 : Val i64) + _).toNat crest mid
                      rwa [hpNext],
                   by simp at hcLen; rw [hcSucc]; omega⟩
                · rw [hcSucc] at hj
                  rcases hok' h1 with ⟨hok1, hlAr, hlOp, hlA0, hlA1⟩
                  by_cases hjlt : j < cIdx.toNat
                  · exact hokInv hok1 j hjlt hjSz
                  · have hjEq : j = cIdx.toNat := by omega
                    subst hjEq
                    exact ⟨UInt32.ofBitVec lcW, wlnr, hlcAt, hwlnr, hlAr, hlOp,
                      by rw [hctorEq]; exact hlA0, hlA1⟩
                · rw [hcSucc]
                  have hltL : cIdx.toNat < dw.ctors.toList.length := by simpa using hcLt
                  have h1 := List.drop_eq_getElem_cons hltL; rw [hdropC] at h1
                  exact (List.cons.inj h1).2.symm)
              (fun Jok hJok => ?_)
            have hbadOk : wp Γ Q X (.jump Jok (Arg.imm 0, ())) m := by
              c0_hfast_nogrp_nobound; exact hJok (0#32, ()) (fun h => absurd h (by decide))
            frecipe ld_nr hmLnr; c0_hsplit_nobound
            · exact hbadOk
            · have hlTest : wlnr.ar = .inline2 ∧ wlnr.op = NodeOp.dtTester.toUInt16 :=
                (hlExact NodeOp.dtTester.toUInt16 .inline2).mp hc
              frecipe ld_nr hmLnr; c0_hsplit_nobound
              · exact hbadOk
              · have hlA0 : wlnr.a0 = cw.ctorSym := by
                  rw [hla0Eq, hcsymW] at hc; exact UInt32.toBitVec_inj.mp hc
                frecipe ld_nr hmLnr; c0_hsplit_nobound
                · exact hbadOk
                · have hlA1 : wlnr.a1 = wt0nr.a1 := by
                    rw [hla1Eq, ht0a1Eq] at hc; exact UInt32.toBitVec_inj.mp hc
                  c0_hfast_nogrp_nobound
                  exact hJok (ok, ()) (fun h1 => ⟨h1, hlTest.1, hlTest.2, hlA0, hlA1⟩)
          · refine wp_join0_same (¬ (clen = 2#32 ∧ carVal = 2#32))
              (fun _ hnotInl2 => ?_) (fun _ hJnotInl2 => ?_)
            · (try dsimp (config := { zeta := false }) only [Blocks.get])
              refine wp_join_same (ts := [i32]) Plc
                (fun _ (lcW, ()) hlc => by
                  (try dsimp (config := { zeta := false }) only [Blocks.get])
                  c0_hfast_nogrp_nobound; exact hJlc (lcW, ()) hlc)
                (fun _ hJlc2 => ?_)
              c0_hsplit_nobound
              · have hge2 : 2 ≤ clen.toNat := hc
                rcases hshape with ⟨hcl1, _⟩ | ⟨hcl2, hcar2, _⟩ |
                  ⟨_, _, hclEqA1, _, _, hcpbEq, hpoolLe, hchildLt, hlitsPool⟩
                · rw [hcl1] at hge2; exact absurd hge2 (by decide)
                · exact absurd ⟨hcl2, hcar2⟩ hnotInl2
                · frecipe ld_nr hmCnr; c0_hfast_nogrp_nobound
                  have hcLtA1 : cIdx.toNat < wcnr.a1.toNat := by
                    have : clen.toNat = wcnr.a1.toNat := by rw [hclEqA1]; rfl
                    omega
                  refine wp_call_rd_pool_at hRd32 hctx hm hcpbEq (idx := wcnr.a0.toNat + cIdx.toNat)
                    ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hca0Eq, UInt32.toNat_toBitVec]))
                    (by omega) ?_
                  c0_hfast_nogrp_nobound
                  rcases filterMap_range_pool_eq hpoolLe with ⟨_, hfmGet⟩
                  have hlitsAt :=
                    (congrArg (fun xs : List UInt32 => xs[cIdx.toNat]?) hlitsPool).trans
                      (hfmGet cIdx.toNat hcLtA1)
                  exact hJlc2 (_, ())
                    ⟨hchildLt cIdx.toNat hcLtA1 (by omega), by simpa using hlitsAt⟩
              · have hlt2 : clen.toNat < 2 := Nat.lt_of_not_ge hc
                rcases hshape with ⟨hcl1, hlits1⟩ | ⟨hcl2, hcar2, _⟩ | ⟨hge2, _⟩
                · have hc0 : cIdx.toNat = 0 := by omega
                  c0_hfast_nogrp_nobound
                  refine hJlc2 (concl, ()) ⟨hconcl, ?_⟩; rw [hlits1, hc0]; simp; try rfl
                · exact absurd ⟨hcl2, hcar2⟩ hnotInl2
                · omega
            · c0_hsplit_nobound
              · have hcl2 : clen = 2#32 := hc
                c0_hsplit_nobound
                · have hcar2 : carVal = 2#32 := hc
                  rcases hshape with ⟨hcl1, _⟩ | ⟨_, _, _, _, ha0LtN, ha1LtN, hlits2⟩ |
                    ⟨_, hcarNe2, _⟩
                  · rw [hcl1] at hcl2; cases hcl2
                  · refine wp_join_same (ts := [i32]) Plc
                      (fun _ (lcW, ()) hlc => by
                        (try dsimp (config := { zeta := false }) only [Blocks.get])
                        c0_hfast_nogrp_nobound; exact hJlc (lcW, ()) hlc)
                      (fun _ hJlcT => ?_)
                    c0_hsplit_nobound
                    · frecipe ld_nr hmCnr; c0_hfast_nogrp_nobound; rw [hca0Eq]
                      exact hJlcT (wcnr.a0.toBitVec, ()) ⟨ha0LtN, by rw [hlits2, hc]; simp⟩
                    · have hc1 : cIdx.toNat = 1 := by
                        have : cIdx.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq hz)
                        have : dw.ctors.size = 2 := by rw [hncMatch, hcl2]; rfl
                        omega
                      frecipe ld_nr hmCnr; c0_hfast_nogrp_nobound; rw [hca1Eq]
                      exact hJlcT (wcnr.a1.toBitVec, ()) ⟨ha1LtN, by rw [hlits2, hc1]; simp⟩
                  · exact absurd hcar2 hcarNe2
                · c0_hfast_nogrp_nobound; exact hJnotInl2 fun ⟨_, h2⟩ => hc h2
              · c0_hfast_nogrp_nobound; exact hJnotInl2 fun ⟨h1, _⟩ => hc h1
      · have hcGe : dw.ctors.size ≤ cIdx.toNat := by
          have h1 := Nat.le_of_not_lt hc; rwa [hncNat] at h1
        cases crem with
        | cons _ _ => simp at hcLen; omega
        | nil =>
          frecipe split_j_r (hJnext (pCur, ()) hcremAt.1.symm)
          c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
          refine ⟨dts, dw, wt0nr.a1, wxnr, lits, hdec, hdwMem,
            by rwa [ht0a1Eq] at hwxnr, hdsMatch, hlitsLen.trans hncMatch.symm, ?_,
            fun j hj => hokInv hc j (by omega) hj⟩
          rcases hshape with ⟨hcl1, hlits1⟩ | ⟨hcl2, _, har2, hopO, _, _, hlits2⟩ |
            ⟨hge2, _, hclA1, harP, hopO, _, _, _, hlitsP⟩
          · exact Or.inl ⟨by rw [hncMatch, hcl1]; rfl, hlits1⟩
          · exact Or.inr ⟨wcnr, hwcnr, hopO, Or.inl ⟨har2, by rw [hncMatch, hcl2]; rfl, hlits2⟩⟩
          · have ha1Sz : clen.toNat = wcnr.a1.toNat := by rw [hclA1]; rfl
            exact Or.inr ⟨wcnr, hwcnr, hopO, Or.inr ⟨harP, by omega, hncMatch.trans ha1Sz, hlitsP⟩⟩
  · frecipe ld_nr hmCnr
    c0_hsplit_nobound
    · c0_hfast_nogrp_nobound
      exact hJshape (1#32, concl, 0#64, ())
        ⟨hconcl, [UInt32.ofNat concl.toNat], rfl, Or.inl ⟨rfl, rfl⟩⟩
    · refine wp_join_same (ts := [i32, i32, i64]) Pshape
        (fun _ (clen, t0, cpbase, ()) hxs => by
          (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
          exact hJshape (clen, t0, cpbase, ()) hxs)
        (fun _ hJshape2 => ?_)
      refine wp_join0_same (¬ (wcnr.op = NodeOp.or.toUInt16 ∧ wcnr.ar = .inline2))
        (fun _ hnotOrInl2 => ?_) (fun _ hJorPool => ?_)
      · (try dsimp (config := { zeta := false }) only [Blocks.get])
        frecipe guard0_r; have hcopEq' := hc
        frecipe guard0_r; have hcarEq' := hc
        have hopO : wcnr.op = NodeOp.or.toUInt16 := hcopOrIff.mp hcopEq'
        have harP : wcnr.ar = .pooled := hcarValPoolIff.mp hcarEq'
        have hcarNe2 : carVal ≠ 2#32 := fun h2 => by
          have := hcarValInl2Iff.mp h2; rw [harP] at this; cases this
        frecipe ld_nr hmCnr; frecipe guard0_r
        rcases hcPoolB harP with ⟨hpoolLe, ⟨hopUpd, _⟩ | ⟨_, ha1Ge2, hchildLt⟩⟩
        · rw [hopO] at hopUpd; cases hopUpd
        · frecipe ld_nr hmCnr
          refine wp_call_pool_base_ctx hPoolBase concl.toNat hctx hm rfl rfl rfl ?_
          frecipe ld_nr hmCnr; c0_hfast_nogrp_nobound
          refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wcnr.a0.toNat)
            (by dsimp [Arg.val]; rw [bv32_setWidth64_toNat, hca0Eq, UInt32.toNat_toBitVec])
            (by omega) ?_
          c0_hfast_nogrp_nobound
          rcases filterMap_range_pool_eq hpoolLe with ⟨hfmLen, _⟩
          rw [hca1Eq]
          exact hJshape2 (wcnr.a1.toBitVec, _, _, ())
            ⟨Nat.lt_trans (hchildLt 0 (by omega) (by omega)) hconcl, _, hfmLen,
             Or.inr (Or.inr ⟨ha1Ge2, hcarNe2, rfl, harP, hopO, rfl, hpoolLe,
               fun j hj h0 => Nat.lt_trans (hchildLt j hj h0) hconcl, rfl⟩)⟩
      · c0_hsplit_nobound
        · have hopO : wcnr.op = NodeOp.or.toUInt16 := hcopOrIff.mp hc
          c0_hsplit_nobound
          · have har2 : wcnr.ar = .inline2 := hcarValInl2Iff.mp hc
            rcases hcInl2B har2 with ⟨hopT, _⟩ | ⟨_, ha0LtC, ha1LtC⟩
            · rw [hopO] at hopT; cases hopT
            · frecipe ld_nr hmCnr; c0_hfast_nogrp_nobound; rw [hca0Eq]
              exact hJshape2 (2#32, wcnr.a0.toBitVec, 0#64, ())
                ⟨Nat.lt_trans ha0LtC hconcl, [wcnr.a0, wcnr.a1], rfl,
                 Or.inr (Or.inl ⟨rfl, hcarValInl2Iff.mpr har2, har2, hopO,
                   Nat.lt_trans ha0LtC hconcl, Nat.lt_trans ha1LtC hconcl, rfl⟩)⟩
          · c0_hfast_nogrp_nobound
            exact hJorPool fun ⟨_, h2⟩ => hc (hcarValInl2Iff.mpr h2)
        · c0_hfast_nogrp_nobound
          exact hJorPool fun ⟨h1, _⟩ => hc (hcopOrIff.mpr h1)

/-! ## 4. `cpc_check_dt_core` WP Proof (`dtClash`, `dtInjective`, `dtCollapse*`, `dtConsEq`) -/

private def wpDtCoreBranch (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) (m : Mem 64) :
    Nat → Expr Val Cont rs → Prop
  | n, .let_ op k => op.wp fun r => wpDtCoreBranch Γ Q X m n (k r)
  | 0, .jnz _ t _ => wp Γ Q X t m
  | n + 1, .jnz _ _ f => wpDtCoreBranch Γ Q X m n f
  | _, e => wp Γ Q X e m

section DtCore

variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
  (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
  (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
  (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
  (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
  (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
  (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
  (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
  (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
  (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
  (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec)
  {in0Ptr certPtr : BitVec 64} {opc concl : BitVec 32}
  {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
  {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop}
  (hctx : RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
  (hconcl : concl.toNat < p.nodes.size + c.nodesX.size)
  (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
  (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opc.toNat) concl.toNat) → Q (r, ()) m)

include hAddr hSpack hUnwrap hFindPair hTermCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_clash (hopc : opc = 0x00D2#32) :
    wpDtCoreBranch Γ Q X m 0
      (cpc_check_dt_core_body Val Cont (in0Ptr, certPtr, opc, concl, ())) := by
  subst hopc
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_dt_core_body, wpDtCoreBranch, Op.wp, OpCode.wp, vals]
  refine wp_call_unwrap_not_ret0 hUnwrap hctx hm rfl rfl hconcl rfl hret0
    fun eqTid heqUnw heqNe heqLt => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl heqLt rfl fun wenr _ hwenr hmEnr => ?_
  have henb := nodeRec_bounds_of_rawDagCtx hctx heqLt hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _, _, _, heInl2B, _⟩
  rcases cpc_raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmEnr hret0 fun heEqRaw => ?_
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp heEqRaw
  have ht12Lt : wenr.a0.toNat < p.nodes.size + c.nodesX.size ∧
      wenr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases heInl2B heEq.1 with ⟨hT, _⟩ | ⟨_, h0, h1⟩
    · rw [heEq.2] at hT; cases hT
    · exact ⟨Nat.lt_trans h0 heqLt, Nat.lt_trans h1 heqLt⟩
  refine wp_nr_ld_a0_a1 hmEnr ?_
  refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) hret0 fun ⟨dtId, hdtSort⟩ => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun wnr1 _ hwnr1 hmNr1 => ?_
  let nr1 := rawNodeRec in0 cert wenr.a0.toNat
  have hn1b := nodeRec_bounds_of_rawDagCtx hctx ht12Lt.1 hwnr1; dsimp only at hn1b
  have hn1SortEq : nr1.sort_id = wnr1.sortId.toBitVec := hn1b.2.2.2.2.2.2.1
  refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun c1W hc1Ok => ?_
  refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl ht12Lt.2
    (by dsimp [Arg.val]; rw [hea1Eq]; rfl) fun c2W hc2Ok => ?_
  refine wp_cmp_eq_ret0 hret0 fun hc1Nz => wp_cmp_eq_ret0 hret0 fun hc2Nz =>
    wp_cmp_eq_ret0 hret0 fun hcNe => ?_
  rcases hc1Ok hc1Nz with ⟨c1, hc1At, hc1Bv⟩
  rcases hc2Ok hc2Nz with ⟨c2, hc2At, hc2Bv⟩
  have hc12Ne : c1 ≠ c2 := fun he => hcNe (by dsimp [Arg.val]; rw [hc1Bv, hc2Bv, he])
  refine wp_nr_ld_sort_id hmNr1 ?_
  refine wp_call_find_pair_ctx hFindPair hctx hm rfl fun r hr01 hrOk => ?_
  c0_hfast_nogrp_nobound
  refine hQ r hr01 fun h1 => ?_
  have hrP := hrOk h1; dsimp only [Arg.val] at hrP; rw [hn1SortEq, hc1Bv, hc2Bv] at hrP
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D2#32 : BitVec 32).toNat) = some .dtClash from rfl]
  exact ⟨eqTid, c1, c2, wenr, wnr1, dtId, heqUnw, heqNe, hwenr, heEq.1, heEq.2, hdtSort, hwnr1,
    hc1At, hc2At, hc12Ne, hrP⟩

include hAddr hSpack hRd32 hPoolBase hUnwrap hBin hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_inj (hopc : opc = 0x00D1#32) :
    wpDtCoreBranch Γ Q X m 1
      (cpc_check_dt_core_body Val Cont (in0Ptr, certPtr, opc, concl, ())) := by
  subst hopc
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_dt_core_body, wpDtCoreBranch, Op.wp, OpCode.wp, vals]
  refine wp_call_bin_or_ret0 hBin hctx hm rfl rfl hconcl rfl rfl hret0
    fun l01W l0 l1 hbinOr hlo0 hhi1 hl0Lt hl1Lt => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hl0Lt
    (by dsimp [Arg.val]; rw [hlo0]; rfl) fun eqTopW _ heqTopOk => ?_
  frecipe guard0
  rcases heqTopOk hc with ⟨eqTop, heqTopUnw, heqTopNe, heqTopBv, heqTopLt⟩
  subst heqTopBv
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl heqTopLt rfl fun wtnr _ hwtnr hmTnr => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hl1Lt
    (by dsimp [Arg.val]; exact (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
    fun wanr _ hwanr hmAnr => ?_
  have htnb := nodeRec_bounds_of_rawDagCtx hctx heqTopLt hwtnr; dsimp only at htnb
  have hanb := nodeRec_bounds_of_rawDagCtx hctx hl1Lt hwanr; dsimp only at hanb
  rcases htnb with ⟨_, _, _, _, hta0Eq, hta1Eq, _, htopEq, htarEq, _, _, _, htInl2B, _⟩
  rcases hanb with ⟨_, _, _, _, haa0Eq, haa1Eq, _, haopEq, haarEq, _⟩
  rcases cpc_raw_op_ar_decode htopEq htarEq with ⟨htExact, _, _⟩
  rcases cpc_raw_op_ar_decode haopEq haarEq with ⟨haExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmTnr hret0 fun htEqRaw =>
    wp_nr_opar_ne_ret0 hmAnr hret0 fun haEqRaw => ?_
  have htEq : wtnr.ar = .inline2 ∧ wtnr.op = NodeOp.eq.toUInt16 :=
    (htExact NodeOp.eq.toUInt16 .inline2).mp htEqRaw
  have haEq : wanr.ar = .inline2 ∧ wanr.op = NodeOp.eq.toUInt16 :=
    (haExact NodeOp.eq.toUInt16 .inline2).mp haEqRaw
  have ht12Lt : wtnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
      wtnr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases htInl2B htEq.1 with ⟨hT, _⟩ | ⟨_, h0, h1⟩
    · rw [htEq.2] at hT; cases hT
    · exact ⟨Nat.lt_trans h0 heqTopLt, Nat.lt_trans h1 heqTopLt⟩
  refine wp_nr_ld_a0_a1 hmTnr ?_
  refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hta0Eq]; rfl) hret0 fun ⟨dtId, hdtSort⟩ => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht12Lt.1
    (by dsimp [Arg.val]; rw [hta0Eq]; rfl) fun wr1 _ hwr1 hmR1 => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl ht12Lt.2
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wr2 _ hwr2 hmR2 => ?_
  have hr1b := nodeRec_bounds_of_rawDagCtx hctx ht12Lt.1 hwr1; dsimp only at hr1b
  have hr2b := nodeRec_bounds_of_rawDagCtx hctx ht12Lt.2 hwr2; dsimp only at hr2b
  rcases hr1b with ⟨_, _, _, _, hr1a0Eq, hr1a1Eq, hr1sEq, hr1opEq, hr1arEq, _, _, _, _, _, _, _,
    hr1AppB⟩
  rcases hr2b with ⟨_, _, _, _, hr2a0Eq, hr2a1Eq, _, hr2opEq, hr2arEq, _, _, _, _, _, _, _, hr2AppB⟩
  rcases cpc_raw_op_ar_decode hr1opEq hr1arEq with ⟨hr1Exact, _, _⟩
  rcases cpc_raw_op_ar_decode hr2opEq hr2arEq with ⟨hr2Exact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmR1 hret0 fun hr1AppRaw =>
    wp_nr_opar_ne_ret0 hmR2 hret0 fun hr2AppRaw =>
    wp_nr_ld_a1 hmR1 (wp_nr_ld_a1 hmR2 (wp_cmp_ne_ret0 hret0 fun ha1Same =>
    wp_nr_a1_ult_ret0 hmR1 hret0 fun _ => ?_))
  have hr1App : wr1.ar = .symApp ∧ wr1.op = NodeOp.symApp.toUInt16 :=
    (hr1Exact NodeOp.symApp.toUInt16 .symApp).mp hr1AppRaw
  have hr2App : wr2.ar = .symApp ∧ wr2.op = NodeOp.symApp.toUInt16 :=
    (hr2Exact NodeOp.symApp.toUInt16 .symApp).mp hr2AppRaw
  have hr12A1 : wr1.a1 = wr2.a1 := by
    dsimp [Arg.val] at ha1Same; rw [hr1a1Eq, hr2a1Eq] at ha1Same
    exact UInt32.toBitVec_inj.mp ha1Same
  rcases hr1AppB hr1App.1 with ⟨_, ha1Ge2, hp1Le, _⟩
  rcases hr2AppB hr2App.1 with ⟨_, _, hp2Le, _⟩
  refine wp_call_pool_base_ctx hPoolBase wtnr.a0.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hta0Eq, UInt32.toNat_toBitVec]) ?_
  refine wp_call_pool_base_ctx hPoolBase wtnr.a1.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hta1Eq, UInt32.toNat_toBitVec]) ?_
  refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmR1 rfl hr1a0Eq (by omega) ?_
  refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmR2 rfl hr2a0Eq
    (by have := congrArg UInt32.toNat hr12A1; omega) ?_
  refine wp_cmp_ne_ret0 hret0 fun hcsSame => ?_
  let csym := ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat)[wr1.a0.toNat]'(by omega)
  have hcsEq2 : ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat)[wr2.a0.toNat]'(by omega) = csym :=
    (UInt32.toBitVec_inj.mp hcsSame).symm
  refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hm hmR1 rfl hret0 fun fcR _ cw hfcFound => ?_
  dsimp only [Arg.val] at hfcFound; rw [hr1sEq] at hfcFound
  refine wp_loop_inv_same (ts := [i32])
    (fun (kW, ()) => 1 ≤ kW.toNat ∧ kW.toNat ≤ wr1.a1.toNat)
    (fun (kW, ()) => wr1.a1.toNat - kW.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound; exact hJ (1#32, ()) ⟨by decide, show 1 ≤ wr1.a1.toNat by omega⟩)
    (fun J (kW, ()) ⟨hk1, hkLe⟩ ih => ?_)
  refine wp_nr_ld_a1 hmR1 ?_; frecipe guard0_r
  have hkLt : kW.toNat < wr1.a1.toNat := by rwa [hr1a1Eq] at hc
  have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 := by
    have := wr1.a1.toBitVec.isLt
    exact cpc_bv32_succ_val_toNat (by change wr1.a1.toNat < 2 ^ 32 at this; omega)
  refine wp_join0_same_unit
    (fun _ => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
      exact ih (kW + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
        ⟨by rw [hkSucc]; omega, by rw [hkSucc]; omega⟩)
    (fun _ hJstep => ?_)
  frecipe ld_nr hmR1; c0_hfast_nogrp_nobound
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wr1.a0.toNat + kW.toNat)
    ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hr1a0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
  refine wp_ld_nr_a0 hmAnr rfl ?_; frecipe split_j_r hJstep; have hm1Raw := hc
  frecipe ld_nr hmR2; c0_hfast_nogrp_nobound
  have hp2kLt : wr2.a0.toNat + kW.toNat < ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat).size := by
    have := congrArg UInt32.toNat hr12A1; omega
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wr2.a0.toNat + kW.toNat)
    ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hr2a0Eq, UInt32.toNat_toBitVec])) hp2kLt ?_
  refine wp_nr_ld_a1 hmAnr ?_; frecipe split_j_r hJstep; have hm2Raw := hc
  have hm1Eq :
      ((⟨p, c⟩ : DagView).poolForNode wtnr.a0.toNat)[wr1.a0.toNat + kW.toNat]'(by omega) =
        wanr.a0 := by rw [haa0Eq] at hm1Raw; exact UInt32.toBitVec_inj.mp hm1Raw
  have hm2Eq :
      ((⟨p, c⟩ : DagView).poolForNode wtnr.a1.toNat)[wr2.a0.toNat + kW.toNat]'hp2kLt =
        wanr.a1 := by rw [haa1Eq] at hm2Raw; exact UInt32.toBitVec_inj.mp hm2Raw
  c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D1#32 : BitVec 32).toNat) =
    some .dtInjective from rfl]
  exact ⟨l0, l1, eqTop, csym, wtnr, wanr, wr1, wr2, dtId, fcR.toNat - 1, kW.toNat, cw,
    hbinOr, heqTopUnw, heqTopNe, hwtnr, hwanr, htEq.1, htEq.2, haEq.1, haEq.2,
    hdtSort, hwr1, hwr2, hr1App.1, hr1App.2, hr2App.1, hr2App.2, hr12A1, ha1Ge2,
    Array.getElem?_eq_getElem (by omega),
    (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hcsEq2),
    hfcFound, hk1, hkLt,
    (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hm1Eq),
    (Array.getElem?_eq_getElem hp2kLt).trans (congrArg some hm2Eq)⟩

include hDtOff hAddr hSpack hRd32 hPoolBase hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_sel (hopc : opc = 0x00D3#32) :
    wpDtCoreBranch Γ Q X m 2
      (cpc_check_dt_core_body Val Cont (in0Ptr, certPtr, opc, concl, ())) := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by fperm hm
  dsimp (config := { zeta := false }) only
    [cpc_check_dt_core_body, wpDtCoreBranch, Op.wp, OpCode.wp, vals]
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hconcl rfl fun wenr _ hwenr hmEnr => ?_
  have henb := nodeRec_bounds_of_rawDagCtx hctx hconcl hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _, _, _, heInl2B, _⟩
  rcases cpc_raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmEnr hret0 fun heEqRaw => ?_
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp heEqRaw
  have hlhsLt : wenr.a0.toNat < p.nodes.size + c.nodesX.size := by
    rcases heInl2B heEq.1 with ⟨hT, _⟩ | ⟨_, h0, _⟩
    · rw [heEq.2] at hT; cases hT
    · exact Nat.lt_trans h0 hconcl
  refine wp_ld_nr_a0 hmEnr rfl ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hlhsLt
    (by dsimp [Arg.val]; rw [hea0Eq]; rfl) fun wlnr _ hwlnr hmLnr => ?_
  have hlnb := nodeRec_bounds_of_rawDagCtx hctx hlhsLt hwlnr; dsimp only at hlnb
  rcases hlnb with ⟨_, _, _, _, hla0Eq, hla1Eq, _, hlopEq, hlarEq, _, _, _, _, _, _, _, hlAppB⟩
  rcases cpc_raw_op_ar_decode hlopEq hlarEq with ⟨hlExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmLnr hret0 fun hlAppRaw =>
    wp_nr_a1_ne_ret0 hmLnr hret0 fun hlA1Raw => ?_
  have hlApp : wlnr.ar = .symApp ∧ wlnr.op = NodeOp.symApp.toUInt16 :=
    (hlExact NodeOp.symApp.toUInt16 .symApp).mp hlAppRaw
  have hlA1Eq2 : wlnr.a1 = 2 := by rw [hla1Eq] at hlA1Raw; exact UInt32.toBitVec_inj.mp hlA1Raw
  rcases hlAppB hlApp.1 with ⟨_, _, hlpLe, hlChildren⟩
  have hlp2 : wlnr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat).size := by
    have : wlnr.a1.toNat = 2 := by rw [hlA1Eq2]; rfl
    omega
  refine wp_ld_nr_a0 hmEnr rfl ?_
  refine wp_call_pool_base_ctx hPoolBase wenr.a0.toNat hctx hm rfl rfl
    (by dsimp [Arg.val]; rw [hea0Eq, UInt32.toNat_toBitVec]) ?_
  refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmLnr rfl hla0Eq (by omega) ?_
  refine wp_ld_nr_a0_add_rd_pool hRd32 hctx hm hmLnr rfl (off := 1) rfl
    (by have := wlnr.a0.toNat_lt; omega) hla0Eq (by omega) ?_
  let selSym := ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat)[wlnr.a0.toNat]'(by omega)
  let appTid := ((⟨p, c⟩ : DagView).poolForNode wenr.a0.toNat)[wlnr.a0.toNat + 1]'(by omega)
  have happLt : appTid.toNat < p.nodes.size + c.nodesX.size :=
    Nat.lt_trans ((hlChildren (by omega)).2 0 (by rw [hlA1Eq2]; decide) (by omega)) hlhsLt
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl happLt rfl fun wanr _ hwanr hmAnr => ?_
  have hanb := nodeRec_bounds_of_rawDagCtx hctx happLt hwanr; dsimp only at hanb
  rcases hanb with ⟨_, _, _, _, haa0Eq, haa1Eq, hasEq, haopEq, haarEq, _, _, _, _, _, _, _, haAppB⟩
  rcases cpc_raw_op_ar_decode haopEq haarEq with ⟨haExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmAnr hret0 fun haAppRaw =>
    wp_nr_a1_ult_ret0 hmAnr hret0 fun _ => ?_
  have haApp : wanr.ar = .symApp ∧ wanr.op = NodeOp.symApp.toUInt16 :=
    (haExact NodeOp.symApp.toUInt16 .symApp).mp haAppRaw
  rcases haAppB haApp.1 with ⟨_, haGe2, hapLe, _⟩
  refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl happLt rfl hret0 fun ⟨dtId, hdtSort⟩ => ?_
  refine wp_call_pool_base_ctx hPoolBase appTid.toNat hctx hm rfl rfl
    (UInt32.toNat_toBitVec appTid) ?_
  refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmAnr rfl haa0Eq (by omega) ?_
  let csym := ((⟨p, c⟩ : DagView).poolForNode appTid.toNat)[wanr.a0.toNat]'(by omega)
  refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hm hmAnr rfl hret0
    fun selPos1 hspGe1 cw hfound => ?_
  rw [hasEq] at hfound
  rcases rawDtCtorFound_sel_props (in0Ptr := in0Ptr) hctx.2.1 hspGe1 hfound with
    ⟨_, _, _, hnsLtMax, _, hsub2, hltM1, hnsVal, hselsGet⟩
  refine wp_call_dt_off hDtOff hctx.1.1 hctx.1.2.1 hmIn0 rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 - 1) (by dsimp [Arg.val]; exact hsub2) hltM1 ?_
  refine wp_loop_inv_same (ts := [i32])
    (fun (jW, ()) => jW.toNat ≤ cw.selSyms.size) (fun (jW, ()) => cw.selSyms.size - jW.toNat)
    (fun J hJ => by c0_hfast_nogrp_nobound; exact hJ (0#32, ()) (Nat.zero_le _))
    (fun J (jW, ()) _ ih => ?_)
  frecipe guard0_r
  have hjLtNs : jW.toNat < cw.selSyms.size := by rwa [hnsVal] at hc
  have hjSucc : (jW + 1#32).toNat = jW.toNat + 1 := cpc_bv32_succ_toNat (by omega)
  have hjSuccV : (jW + (1 : Val i32)).toNat = jW.toNat + 1 := hjSucc
  c0_hfast_nogrp_nobound; refine wp_nr_ld_a1 hmAnr ?_; frecipe guard0_r
  have hj1LtA1 : jW.toNat + 1 < wanr.a1.toNat := by
    rw [← BitVec.toNat_add, hjSuccV, haa1Eq, UInt32.toNat_toBitVec] at hc; exact hc
  rcases hselsGet jW.toNat hjLtNs with ⟨hselAddJ, hdtSelJ⟩
  have hjBvEq : BitVec.ofNat 32 jW.toNat = jW :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jW.isLt])
  rw [hjBvEq] at hselAddJ
  refine wp_join0_same_unit
    (fun _ => by
      (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
      exact ih (jW + (1 : Val i32), ()) (by dsimp only; rw [hjSuccV]; omega)
        (by dsimp only; rw [hjSuccV]; omega))
    (fun _ hJstep => ?_)
  c0_hfast_nogrp_nobound
  refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 + jW.toNat) (by dsimp [Arg.val]; exact hselAddJ) (by omega) ?_
  frecipe split_j_r hJstep; have hselRaw := hc
  frecipe ld_nr hmAnr; c0_hfast_nogrp_nobound
  refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wanr.a0.toNat + 1 + jW.toNat)
    ((cpc_bv64_sw_add1_add_toNat _ _).trans (by rw [haa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
  refine wp_nr_ld_a1 hmEnr ?_; frecipe split_j_r hJstep; have hrhsRaw := hc
  have hselEq : cw.selSyms[jW.toNat]'hjLtNs = selSym := by
    rw [hdtSelJ] at hselRaw; exact UInt32.toBitVec_inj.mp hselRaw
  have hrhsEq :
      ((⟨p, c⟩ : DagView).poolForNode appTid.toNat)[wanr.a0.toNat + 1 + jW.toNat]'(by omega) =
        wenr.a1 := by rw [hea1Eq] at hrhsRaw; exact UInt32.toBitVec_inj.mp hrhsRaw
  c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
  unfold DagDtCoreOk
  rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D3#32 : BitVec 32).toNat) =
    some .dtCollapseSelector from rfl]
  exact ⟨wenr, wlnr, wanr, selSym, appTid, csym, dtId, selPos1.toNat - 1, jW.toNat, cw,
    hwenr, heEq.1, heEq.2, hwlnr, hlApp.1, hlApp.2, hlA1Eq2,
    Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega),
    hwanr, haApp.1, haApp.2, haGe2, hdtSort, Array.getElem?_eq_getElem (by omega),
    hfound, hjLtNs, hj1LtA1,
    (Array.getElem?_eq_getElem hjLtNs).trans (congrArg some hselEq),
    (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hrhsEq)⟩

include hAddr hSpack hUnwrap hFindCtor hFindPair hTermCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_test (hopc : opc = 0x00D4#32) :
    wpDtCoreBranch Γ Q X m 3
      (cpc_check_dt_core_body Val Cont (in0Ptr, certPtr, opc, concl, ())) := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_dt_core_body, wpDtCoreBranch, Op.wp, OpCode.wp, vals]
  refine wp_call_unwrap_not_ctx hUnwrap hctx hm rfl rfl hconcl rfl fun innerW _ hSome => ?_
  refine wp_join_same (ts := [i32])
    (fun (isNegW, ()) => (isNegW = 0#32 ∧ innerW = 0xFFFFFFFF#32) ∨
      (isNegW = 1#32 ∧ ∃ inner : UInt32,
        dagUnwrapNot? ⟨p, c⟩ concl.toNat = some inner ∧ inner ≠ noneId ∧
        innerW = inner.toBitVec ∧ inner.toNat < p.nodes.size + c.nodesX.size))
    (fun _ (isNegW, ()) hisNeg => ?_)
    (fun _ hJneg => by
      c0_hsplit_nobound
      · c0_hfast_nogrp_nobound; exact hJneg (1#32, ()) (Or.inr ⟨rfl, hSome hc⟩)
      · c0_hfast_nogrp_nobound; exact hJneg (0#32, ()) (Or.inl ⟨rfl, hc⟩))
  (try dsimp (config := { zeta := false }) only [Blocks.get])
  refine wp_join_same (ts := [i32])
    (fun (testW, ()) => testW.toNat < p.nodes.size + c.nodesX.size ∧
      ((isNegW = 0#32 ∧ testW = concl) ∨ (isNegW = 1#32 ∧ ∃ inner : UInt32,
        dagUnwrapNot? ⟨p, c⟩ concl.toNat = some inner ∧ inner ≠ noneId ∧ testW = inner.toBitVec)))
    (fun _ (testW, ()) ⟨htestLt, htestCases⟩ => ?_)
    (fun _ hJtest => by
      c0_hsplit_nobound
      · rcases hisNeg with ⟨h0, _⟩ | ⟨_, inner, hu, hne, hbv, hlt⟩
        · rw [h0] at hc; cases hc
        · c0_hfast_nogrp_nobound
          exact hJtest (innerW, ()) ⟨by rwa [hbv], Or.inr ⟨hc, inner, hu, hne, hbv⟩⟩
      · rcases hisNeg with ⟨h0, _⟩ | ⟨h1, _⟩
        · c0_hfast_nogrp_nobound; exact hJtest (concl, ()) ⟨hconcl, Or.inl ⟨h0, rfl⟩⟩
        · exact absurd h1 hc)
  (try dsimp (config := { zeta := false }) only [Blocks.get])
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htestLt rfl fun wtnr _ hwtnr hmTnr => ?_
  have htnb := nodeRec_bounds_of_rawDagCtx hctx htestLt hwtnr; dsimp only at htnb
  rcases htnb with ⟨_, _, _, _, hta0Eq, hta1Eq, _, htopEq, htarEq, _, _, _, htInl2B, _⟩
  rcases cpc_raw_op_ar_decode htopEq htarEq with ⟨htExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmTnr hret0 fun htOkRaw => ?_
  have htTest : wtnr.ar = .inline2 ∧ wtnr.op = NodeOp.dtTester.toUInt16 :=
    (htExact NodeOp.dtTester.toUInt16 .inline2).mp htOkRaw
  have hargLt : wtnr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases htInl2B htTest.1 with ⟨_, _, _, h1⟩ | ⟨hne, _⟩
    · exact Nat.lt_trans h1 htestLt
    · exact absurd htTest.2 hne
  refine wp_nr_ld_a0_a1 hmTnr ?_
  refine wp_call_spack_dt_ret0 hSpack hctx hm rfl rfl hargLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) hret0 fun ⟨dtId, hdtSort⟩ => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hargLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wanr _ hwanr hmAnr => ?_
  let anr := rawNodeRec in0 cert wtnr.a1.toNat
  have hanb := nodeRec_bounds_of_rawDagCtx hctx hargLt hwanr; dsimp only at hanb
  have haSortEq : anr.sort_id = wanr.sortId.toBitVec := hanb.2.2.2.2.2.2.1
  refine wp_call_term_ctor_ctx hTermCtor hctx hm rfl rfl hargLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun gotW hgotOk => ?_
  refine wp_cmp_eq_ret0 hret0 fun hgotNz => ?_
  rcases hgotOk hgotNz with ⟨gotC, hgotAt, hgotBv⟩
  c0_hsplit_nobound
  · have htestConcl : testW = concl := by
      rcases htestCases with ⟨_, he⟩ | ⟨h1, _⟩
      · exact he
      · rw [hc] at h1; cases h1
    refine wp_cmp_ne_ret0 hret0 fun hwcEqRaw => ?_
    have hwcEq : wtnr.a0 = gotC := by
      dsimp [Arg.val] at hwcEqRaw; rw [hta0Eq, hgotBv] at hwcEqRaw
      exact UInt32.toBitVec_inj.mp hwcEqRaw
    refine wp_join_same (ts := [i64])
      (fun (rc, ()) => (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 → ∃ off cw, RawDtCtorFound p wanr.sortId wtnr.a0 off cw))
      (fun _ (rc, ()) ⟨hrc01, hrcOk⟩ => by
        (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
        refine hQ rc hrc01 fun h1 => ?_
        rcases hrcOk h1 with ⟨off, cw, hfound⟩
        unfold DagDtCoreOk
        rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D4#32 : BitVec 32).toNat) =
          some .dtCollapseTester from rfl]
        refine ⟨false, UInt32.ofNat concl.toNat, gotC, wtnr, wanr, dtId,
          Or.inl ⟨rfl, rfl⟩, ?_, htTest.1, htTest.2, hdtSort, hwanr, hgotAt,
          by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hwcEq, off, cw, hfound⟩⟩
        have huEq : (UInt32.ofNat concl.toNat).toNat = testW.toNat := by
          rw [htestConcl, UInt32.toNat_ofNat', Nat.mod_eq_of_lt concl.isLt]
        rwa [huEq])
      (fun _ hJrc => ?_)
    refine wp_nr_ld_sort_id hmAnr ?_
    refine wp_call_find_ctor_ctx hFindCtor hctx hm rfl fun fcR hfcOk => ?_
    c0_hsplit_nobound
    · rcases hfcOk hc with ⟨_, cw, hfound⟩
      dsimp only [Arg.val] at hfound; rw [haSortEq, hta0Eq] at hfound; c0_hfast_nogrp_nobound
      exact hJrc (1#64, ()) ⟨Or.inr rfl, fun _ => ⟨fcR.toNat - 1, cw, hfound⟩⟩
    · c0_hfast_nogrp_nobound
      exact hJrc (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
  · rcases htestCases with ⟨h0, _⟩ | ⟨_, inner, hUnw, hNe, htestBv⟩
    · exact absurd h0 hc
    · refine wp_cmp_eq_ret0 hret0 fun hwcNeRaw => ?_
      have hwcNe : wtnr.a0 ≠ gotC := fun he =>
        hwcNeRaw (by dsimp [Arg.val]; rw [hta0Eq, hgotBv, he])
      refine wp_nr_ld_sort_id hmAnr ?_
      refine wp_call_find_pair_ctx hFindPair hctx hm rfl fun r hr01 hrOk => ?_
      c0_hfast_nogrp_nobound; refine hQ r hr01 fun h1 => ?_
      have hrP := hrOk h1; dsimp only [Arg.val] at hrP; rw [haSortEq, hta0Eq, hgotBv] at hrP
      unfold DagDtCoreOk
      rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D4#32 : BitVec 32).toNat) =
        some .dtCollapseTester from rfl]
      exact ⟨true, inner, gotC, wtnr, wanr, dtId, Or.inr ⟨rfl, hUnw, hNe⟩,
        by rwa [htestBv] at hwtnr, htTest.1, htTest.2, hdtSort, hwanr, hgotAt,
        by simp only [↓reduceIte]; exact ⟨hwcNe, hrP⟩⟩

include hDtOff hAddr hRd32 hPoolBase hUnwrap hBin hFindCtor hctx hconcl hm hQ in
private theorem cpc_check_dt_core_cons_eq (hopc : opc = 0x00D8#32) :
    wpDtCoreBranch Γ Q X m 4
      (cpc_check_dt_core_body Val Cont (in0Ptr, certPtr, opc, concl, ())) := by
  subst hopc; have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ R)) m := by fperm hm
  dsimp (config := { zeta := false }) only
    [cpc_check_dt_core_body, wpDtCoreBranch, Op.wp, OpCode.wp, vals]
  refine wp_call_bin_or_ret0 hBin hctx hm rfl rfl hconcl rfl rfl hret0
    fun l01W l0 l1 hbinOr hlo0 hhi1 hl0Lt hl1Lt => ?_
  c0_hfast_nogrp_nobound
  refine wp_call_unwrap_not_ret0 hUnwrap hctx hm rfl rfl hl0Lt
    (by dsimp [Arg.val]; rw [hlo0]; rfl) hret0 fun testTid htestUnw htestNe htestLt => ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl htestLt rfl fun wtnr _ hwtnr hmTnr => ?_
  have htnb := nodeRec_bounds_of_rawDagCtx hctx htestLt hwtnr; dsimp only at htnb
  rcases htnb with ⟨_, _, _, _, hta0Eq, hta1Eq, _, htopEq, htarEq, _, _, _, htInl2B, _⟩
  rcases cpc_raw_op_ar_decode htopEq htarEq with ⟨htExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmTnr hret0 fun htOkRaw => ?_
  have htTest : wtnr.ar = .inline2 ∧ wtnr.op = NodeOp.dtTester.toUInt16 :=
    (htExact NodeOp.dtTester.toUInt16 .inline2).mp htOkRaw
  have hxLt : wtnr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases htInl2B htTest.1 with ⟨_, _, _, h1⟩ | ⟨hne, _⟩
    · exact Nat.lt_trans h1 htestLt
    · exact absurd htTest.2 hne
  refine wp_nr_ld_a0_a1 hmTnr ?_; c0_hfast_nogrp_nobound
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hl1Lt
    (by dsimp [Arg.val]; exact (congrArg BitVec.toNat hhi1).trans (UInt32.toNat_toBitVec l1))
    fun wenr _ hwenr hmEnr => ?_
  have henb := nodeRec_bounds_of_rawDagCtx hctx hl1Lt hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _, _, _, heInl2B, _⟩
  rcases cpc_raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  refine wp_nr_opar_ne_ret0 hmEnr hret0 fun heEqRaw =>
    wp_ld_nr_a0 hmEnr rfl (wp_cmp_ne_ret0 hret0 fun heA0Raw => ?_)
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp heEqRaw
  have heA0Eq : wenr.a0 = wtnr.a1 := by
    dsimp [Arg.val] at heA0Raw; rw [hea0Eq, hta1Eq] at heA0Raw; exact UInt32.toBitVec_inj.mp heA0Raw
  have hrhsLt : wenr.a1.toNat < p.nodes.size + c.nodesX.size := by
    rcases heInl2B heEq.1 with ⟨hT, _⟩ | ⟨_, _, h1⟩
    · rw [heEq.2] at hT; cases hT
    · exact Nat.lt_trans h1 hl1Lt
  refine wp_nr_ld_a1 hmEnr ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hxLt
    (by dsimp [Arg.val]; rw [hta1Eq]; rfl) fun wxnr _ hwxnr hmXnr => ?_
  let xnr := rawNodeRec in0 cert wtnr.a1.toNat
  have hxnb := nodeRec_bounds_of_rawDagCtx hctx hxLt hwxnr; dsimp only at hxnb
  have hxSortEq : xnr.sort_id = wxnr.sortId.toBitVec := hxnb.2.2.2.2.2.2.1
  refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hm hmXnr rfl hret0
    fun selPos1 hspGe1 cw hfound => ?_
  dsimp only [Arg.val] at hfound; rw [hxSortEq, hta0Eq] at hfound
  rcases rawDtCtorFound_sel_props (in0Ptr := in0Ptr) hctx.2.1 hspGe1 hfound with
    ⟨_, _, _, hnsLtMax, _, hsub2, hltM1, hnsVal, hselsGet⟩
  refine wp_call_dt_off hDtOff hctx.1.1 hctx.1.2.1 hmIn0 rfl ?_
  c0_hfast_nogrp_nobound
  refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
    (idx := selPos1.toNat - 1 - 1) (by dsimp [Arg.val]; exact hsub2) hltM1 ?_
  refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hrhsLt
    (by dsimp [Arg.val]; rw [hea1Eq]; rfl) fun wrnr _ hwrnr hmRnr => ?_
  have hrnb := nodeRec_bounds_of_rawDagCtx hctx hrhsLt hwrnr; dsimp only at hrnb
  rcases hrnb with ⟨_, _, _, _, hra0Eq, hra1Eq, _, hropEq, hrarEq, _, _, _, _, _, _, _, hrAppB⟩
  rcases cpc_raw_op_ar_decode hropEq hrarEq with ⟨hrExact, _, _⟩
  c0_hsplit_nobound
  · have hns0 : cw.selSyms.size = 0 := by rw [← hnsVal, hc]; rfl
    refine wp_join_same (ts := [i64])
      (fun (rc, ()) => (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 → wrnr.ar = .symRef ∧ wrnr.op = NodeOp.symRef.toUInt16 ∧
          wrnr.a0 = wtnr.a0 ∧ wrnr.a1 = 0))
      (fun _ (rc, ()) ⟨hrc01, hrcOk⟩ => by
        (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
        refine hQ rc hrc01 fun h1 => ?_
        rcases hrcOk h1 with ⟨hrAr, hrOp, hrA0, hrA1⟩
        unfold DagDtCoreOk
        rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D8#32 : BitVec 32).toNat) =
          some .dtConsEq from rfl]
        exact ⟨l0, l1, testTid, wtnr, wenr, wxnr, wrnr, selPos1.toNat - 1, cw,
          hbinOr, htestUnw, htestNe, hwtnr, htTest.1, htTest.2, hwenr, heEq.1, heEq.2, heA0Eq,
          hwxnr, hfound, hwrnr, Or.inl ⟨hns0, hrAr, hrOp, hrA0, hrA1⟩⟩)
      (fun Jrc hJrc => ?_)
    have hfail0 : wp Γ Q X (.jump Jrc (Arg.imm 0, ())) m := by
      c0_hfast_nogrp_nobound; exact hJrc (0#64, ()) ⟨Or.inl rfl, fun h => absurd h (by decide)⟩
    refine wp_nr_ld_opar hmRnr ?_; c0_hsplit_nobound
    · have hrRef : wrnr.ar = .symRef ∧ wrnr.op = NodeOp.symRef.toUInt16 :=
        (hrExact NodeOp.symRef.toUInt16 .symRef).mp hc
      refine wp_ld_nr_a0 hmRnr rfl ?_; c0_hsplit_nobound
      · have hrA0 : wrnr.a0 = wtnr.a0 := by
          rw [hra0Eq, hta0Eq] at hc; exact UInt32.toBitVec_inj.mp hc
        refine wp_nr_ld_a1 hmRnr ?_; c0_hsplit_nobound
        · have hrA1 : wrnr.a1 = 0 := by rw [hra1Eq] at hc; exact UInt32.toBitVec_inj.mp hc
          c0_hfast_nogrp_nobound
          exact hJrc (1#64, ()) ⟨Or.inr rfl, fun _ => ⟨hrRef.1, hrRef.2, hrA0, hrA1⟩⟩
        · exact hfail0
      · exact hfail0
    · exact hfail0
  · have hnsPos : 0 < cw.selSyms.size := by
      have : cw.selSyms.size ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by rw [hnsVal, hz]; rfl))
      omega
    refine wp_nr_opar_ne_ret0 hmRnr hret0 fun hrAppRaw => ?_
    frecipe ld_nr_guard0 hmRnr; have hrA1Raw := hc
    have hrApp : wrnr.ar = .symApp ∧ wrnr.op = NodeOp.symApp.toUInt16 :=
      (hrExact NodeOp.symApp.toUInt16 .symApp).mp hrAppRaw
    have hrA1Sz : wrnr.a1.toNat = cw.selSyms.size + 1 := by
      have h1 := congrArg BitVec.toNat hrA1Raw
      rw [bv32_setWidth64_toNat, hra1Eq, UInt32.toNat_toBitVec] at h1
      change wrnr.a1.toNat = (BitVec.setWidth 64 _ + 1#64).toNat at h1
      rw [Index64.bv64_add1_toNat (by rw [bv32_setWidth64_toNat, hnsVal]; omega),
        bv32_setWidth64_toNat, hnsVal] at h1
      exact h1
    rcases hrAppB hrApp.1 with ⟨_, _, hrpLe, hrChildren⟩
    refine wp_call_pool_base_ctx hPoolBase wenr.a1.toNat hctx hm rfl rfl
      (by dsimp [Arg.val]; rw [hea1Eq, UInt32.toNat_toBitVec]) ?_
    refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmRnr rfl hra0Eq (by omega) ?_
    refine wp_cmp_ne_ret0 hret0 fun hrCsRaw => ?_
    have hrCsym :
        ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat]'(by omega) = wtnr.a0 := by
      dsimp [Arg.val] at hrCsRaw; rw [hta0Eq] at hrCsRaw; exact UInt32.toBitVec_inj.mp hrCsRaw
    refine wp_loop_inv_same (ts := [i32])
      (fun (jW, ()) => jW.toNat ≤ cw.selSyms.size ∧ ∀ i < jW.toNat,
        ∃ (argI : UInt32) (inr : NodeRec),
          ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat + 1 + i]? = some argI ∧
          (⟨p, c⟩ : DagView).nodeRec? argI.toNat = some inr ∧
          inr.ar = .symApp ∧ inr.op = NodeOp.symApp.toUInt16 ∧ inr.a1 = 2 ∧
          ((⟨p, c⟩ : DagView).poolForNode argI.toNat)[inr.a0.toNat]? = cw.selSyms[i]? ∧
          ((⟨p, c⟩ : DagView).poolForNode argI.toNat)[inr.a0.toNat + 1]? = some wtnr.a1)
      (fun (jW, ()) => cw.selSyms.size - jW.toNat)
      (fun J hJ => by
        c0_hfast_nogrp_nobound
        exact hJ (0#32, ()) ⟨Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
      (fun J (jW, ()) ⟨hjLe, hjInv⟩ ih => ?_)
    c0_hsplit_nobound
    · have hjLtNs : jW.toNat < cw.selSyms.size := by rwa [hnsVal] at hc
      have hjSucc : (jW + (1 : Val i32)).toNat = jW.toNat + 1 := cpc_bv32_succ_val_toNat (by omega)
      frecipe ld_nr hmRnr; c0_hfast_nogrp_nobound
      refine wp_call_rd_pool_at hRd32 hctx hm rfl (idx := wrnr.a0.toNat + 1 + jW.toNat)
        ((cpc_bv64_sw_add1_add_toNat _ _).trans (by rw [hra0Eq, UInt32.toNat_toBitVec]))
        (by omega) ?_
      let argJ :=
        ((⟨p, c⟩ : DagView).poolForNode wenr.a1.toNat)[wrnr.a0.toNat + 1 + jW.toNat]'(by omega)
      have hargJLt : argJ.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans ((hrChildren (by omega)).2 jW.toNat (by omega) (by omega)) hrhsLt
      refine wp_call_node_addr_ctx hAddr hctx hm rfl rfl hargJLt rfl fun wjnr _ hwjnr hmJnr => ?_
      have hjnb := nodeRec_bounds_of_rawDagCtx hctx hargJLt hwjnr; dsimp only at hjnb
      rcases hjnb with ⟨_, _, _, _, hja0Eq, hja1Eq, _, hjopEq, hjarEq, _, _, _, _, _, _, _, hjAppB⟩
      rcases cpc_raw_op_ar_decode hjopEq hjarEq with ⟨hjExact, _, _⟩
      refine wp_nr_opar_ne_ret0 hmJnr hret0 fun hjAppRaw =>
        wp_nr_a1_ne_ret0 hmJnr hret0 fun hjA1Raw => ?_
      have hjApp : wjnr.ar = .symApp ∧ wjnr.op = NodeOp.symApp.toUInt16 :=
        (hjExact NodeOp.symApp.toUInt16 .symApp).mp hjAppRaw
      have hjA1Eq2 : wjnr.a1 = 2 := by rw [hja1Eq] at hjA1Raw; exact UInt32.toBitVec_inj.mp hjA1Raw
      rcases hjAppB hjApp.1 with ⟨_, _, hjpLe, _⟩
      have hjp2 : wjnr.a0.toNat + 2 ≤ ((⟨p, c⟩ : DagView).poolForNode argJ.toNat).size := by
        have : wjnr.a1.toNat = 2 := by rw [hjA1Eq2]; rfl
        omega
      refine wp_call_pool_base_ctx hPoolBase argJ.toNat hctx hm rfl rfl
        (UInt32.toNat_toBitVec argJ) ?_
      refine wp_ld_nr_a0_rd_pool hRd32 hctx hm hmJnr rfl hja0Eq (by omega) ?_
      rcases hselsGet jW.toNat hjLtNs with ⟨hselAddJ, hdtSelJ⟩
      have hjBvEq : BitVec.ofNat 32 jW.toNat = jW :=
        BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt jW.isLt])
      rw [hjBvEq] at hselAddJ; c0_hfast_nogrp_nobound
      refine wp_call_rd_dt_at hRd32 hctx.2.1 hctx.1.2.1 hmIn0 rfl
        (idx := selPos1.toNat - 1 + jW.toNat) (by dsimp [Arg.val]; exact hselAddJ) (by omega) ?_
      refine wp_cmp_ne_ret0 hret0 fun hjselRaw => ?_
      refine wp_ld_nr_a0_add_rd_pool hRd32 hctx hm hmJnr rfl (off := 1) rfl
        (by have := wjnr.a0.toNat_lt; omega) hja0Eq (by omega) ?_
      refine wp_cmp_ne_ret0 hret0 fun hjxRaw => ?_
      have hjselEq :
          ((⟨p, c⟩ : DagView).poolForNode argJ.toNat)[wjnr.a0.toNat]'(by omega) =
            (cw.selSyms[jW.toNat]'hjLtNs) := by
        dsimp [Arg.val] at hjselRaw; rw [hdtSelJ] at hjselRaw; exact UInt32.toBitVec_inj.mp hjselRaw
      have hjxEq :
          ((⟨p, c⟩ : DagView).poolForNode argJ.toNat)[wjnr.a0.toNat + 1]'(by omega) = wtnr.a1 := by
        dsimp [Arg.val] at hjxRaw; rw [hta1Eq] at hjxRaw; exact UInt32.toBitVec_inj.mp hjxRaw
      c0_hfast_nogrp_nobound
      refine ih (jW + (1 : Val i32), ()) (by dsimp only; rw [hjSucc]; omega)
        ⟨by rw [hjSucc]; omega, fun i hi => ?_⟩
      rw [hjSucc] at hi
      by_cases hilt : i < jW.toNat
      · exact hjInv i hilt
      · have hiEq : i = jW.toNat := by omega
        subst hiEq
        exact ⟨argJ, wjnr, Array.getElem?_eq_getElem (by omega), hwjnr, hjApp.1, hjApp.2, hjA1Eq2,
          (Array.getElem?_eq_getElem (by omega)).trans
            ((congrArg some hjselEq).trans (Array.getElem?_eq_getElem hjLtNs).symm),
          (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hjxEq)⟩
    · have hjGe : cw.selSyms.size ≤ jW.toNat := by
        have h1 := Nat.le_of_not_lt hc; rwa [hnsVal] at h1
      c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold DagDtCoreOk
      rw [show StepOp.ofUInt16? (UInt16.ofNat (0x00D8#32 : BitVec 32).toNat) =
        some .dtConsEq from rfl]
      exact ⟨l0, l1, testTid, wtnr, wenr, wxnr, wrnr, selPos1.toNat - 1, cw,
        hbinOr, htestUnw, htestNe, hwtnr, htTest.1, htTest.2, hwenr, heEq.1, heEq.2, heA0Eq,
        hwxnr, hfound, hwrnr, Or.inr ⟨hnsPos, hrApp.1, hrApp.2, hrA1Sz,
          (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hrCsym),
          fun j hj => hjInv j (by omega)⟩⟩

end DtCore

public theorem cpc_check_dt_core_wp (Γ : Env)
    (hDtOff : Γ.Has "cpc_prob_dt_off" cpcProbDtOffSpec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec)
    (hFindPair : Γ.Has "cpc_dt_find_pair" cpcDtFindPairSpec)
    (hTermCtor : Γ.Has "cpc_dt_term_ctor" cpcDtTermCtorSpec) :
    ∀ xs m Q X, cpcCheckDtCoreSpec xs m Q X → Func.wp Γ cpc_check_dt_core_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, concl, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, allSorts, allSyms, allNodes, R, hctx, hconcl, _hopc16, hm, hQ⟩
  unfold Func.wp cpc_check_dt_core_body
  c0_hsplit_nobound
  · exact cpc_check_dt_core_clash hAddr hSpack hUnwrap hFindPair hTermCtor hctx hconcl hm hQ hc
  · c0_hsplit_nobound
    · exact cpc_check_dt_core_inj hAddr hSpack hRd32 hPoolBase hUnwrap hBin hFindCtor
        hctx hconcl hm hQ hc
    · c0_hsplit_nobound
      · exact cpc_check_dt_core_sel hDtOff hAddr hSpack hRd32 hPoolBase hFindCtor
          hctx hconcl hm hQ hc
      · c0_hsplit_nobound
        · exact cpc_check_dt_core_test hAddr hSpack hUnwrap hFindCtor hFindPair hTermCtor
            hctx hconcl hm hQ hc
        · c0_hsplit_nobound
          · exact cpc_check_dt_core_cons_eq hDtOff hAddr hRd32 hPoolBase hUnwrap hBin hFindCtor
              hctx hconcl hm hQ hc
          · c0_hfast_nogrp_nobound; exact hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))

/-! ## 5. `cpc_check_dt_cycle` WP Proof -/

public theorem cpc_check_dt_cycle_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hFindCtor : Γ.Has "cpc_dt_find_ctor" cpcDtFindCtorSpec) :
    ∀ xs m Q X, cpcCheckDtCycleSpec xs m Q X → Func.wp Γ cpc_check_dt_cycle_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, concl, ⟨⟩⟩ m Q X
    ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F, hstepBase, hconclEq, hact, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, _, _, hstTotN, _,
     hstepMod4, hshEnd, hnextEnd, hhdrMatch, hpremSz, hargSz, _, hargAt⟩
  have hctx := hact.1
  have hconclLt : concl.toNat < p.nodes.size + c.nodesX.size := by
    have hinv := rawDagCtx_inv hctx
    have hconclLtH := hact.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hconclEq]; change s.header.concl.toNat < _
    have := hinv.2.2.2.2.2.2.1; have := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  let stepOff := c.header.layout.stepOff; let stepWordOff := stepOff / 4
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hshFields := stepHdr_fields_of_toWire (sh := sh) hhdrMatch
  have hnpEq : sh.n_prem = s.header.nPrem.toBitVec :=
    (congrArg UInt32.toBitVec hshFields.2.2.2.2.1).symm
  have hnaEq : sh.n_arg = s.header.nArg.toBitVec :=
    (congrArg UInt32.toBitVec hshFields.2.2.2.2.2).symm
  have hstepBase4 : stepBase = certPtr + BitVec.ofNat 64 (4 * stepWordOff) := by
    rw [hstepBase]; congr 1; congr 1; dsimp [stepWordOff, stepOff]; omega
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let Rbuf : Mem 64 → Prop := CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F
  have hmBuf : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ Rbuf) m := by fperm hm
  have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ Rbuf)) m := by fperm hm
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd (by omega) hmCert
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  have hshAddr : stepBase + (pos <<< (2 : BitVec 64)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (2 : BitVec 64) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by have := c.header.stepWords.toBitVec.isLt; omega), ptr_add_ofNat_assoc]
  have hstepWords32 : c.header.stepWords.toNat < 2 ^ 32 := c.header.stepWords.toBitVec.isLt
  have wpRdStepArg : ∀ {rs : List Ty} {Q' : Post rs} {aWord : Arg Val i64} {j : Nat}
      {k : Tup Val [i32] → Expr Val Cont rs}, (hj : j < s.args.size) →
      aWord.val.toNat = pos.toNat + 4 + s.header.nPrem.toNat + j →
      wp Γ Q' X (k ((s.args[j]'hj).toBitVec, ())) m →
      wp Γ Q' X (.call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32"
        (Arg.var stepBase, aWord, ()) k) m := by
    intro rs Q' aWord j k hj hword hk
    apply wp_call_of_spec; dsimp only [vals]; apply hRd32
    refine ⟨certPtr, cert, stepWordOff, bytes in0Ptr in0 ⋆ Rbuf, hstepBase4, hcertFit,
      by rw [hword]; omega, hmCert, ?_⟩
    have helem : BitVec.ofNat 32 (u32AtBytes cert (stepWordOff + aWord.val.toNat)) =
        (s.args[j]'hj).toBitVec := by
      rw [hword, show stepWordOff + (pos.toNat + 4 + s.header.nPrem.toNat + j) =
          stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + j by dsimp [stepWordOff]; omega,
        hargAt j hj]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_ofNat']
    rwa [helem]
  unfold Func.wp cpc_check_dt_cycle_body
  refine wp_st_ld_in0_cert hmSt ?_; rw [hstIn0, hstCert]
  refine wp_call_unwrap_not_ret0 hUnwrap hctx hmBuf rfl rfl hconclLt rfl hret0
    fun eqTid heqUnw heqNe heqLt => ?_
  refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl heqLt rfl fun wenr _ hwenr hmEnr => ?_
  have henb := nodeRec_bounds_of_rawDagCtx hctx heqLt hwenr; dsimp only at henb
  rcases henb with ⟨_, _, _, _, hea0Eq, hea1Eq, _, heopEq, hearEq, _⟩
  rcases cpc_raw_op_ar_decode heopEq hearEq with ⟨heExact, _, _⟩
  frecipe ld_nr_guard0 hmEnr
  have heEq : wenr.ar = .inline2 ∧ wenr.op = NodeOp.eq.toUInt16 :=
    (heExact NodeOp.eq.toUInt16 .inline2).mp hc
  c0_hfast_nogrp_nobound
  refine wp_ld_stepHdr_u32 8 hmSh (by dsimp [Arg.val]; exact congrArg (· + 8#64) hshAddr)
    (by decide) sh.slice_n_prem ?_
  c0_hfast_nogrp_nobound
  refine wp_ld_stepHdr_u32 12 hmSh (by dsimp [Arg.val]; exact congrArg (· + 12#64) hshAddr)
    (by decide) sh.slice_n_arg ?_
  refine wp_cmp_ult32_ret0 hret0 fun hnaGe2Raw => ?_
  have hnaSz : sh.n_arg.toNat = s.args.size := by rw [hnaEq, hargSz]; rfl
  have hnaGe2 : 2 ≤ s.args.size := by dsimp [Arg.val] at hnaGe2Raw; rwa [hnaSz] at hnaGe2Raw
  have hargsIdxNat : ((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat := by
    have hp4 : (pos + (4 : Val i64)).toNat = pos.toNat + 4 :=
      bv64_add_const_toNat (c := 4) (by omega)
    rw [bv64_add_toNat (by rw [hp4, bv32_setWidth64_toNat, hnpEq]; change _ < 2 ^ 64; omega),
      hp4, bv32_setWidth64_toNat, hnpEq]; rfl
  c0_hfast_nogrp_nobound
  refine wpRdStepArg (j := 0) (by omega) (by dsimp [Arg.val]; exact hargsIdxNat) ?_
  refine wp_ld_nr_a0 hmEnr rfl (wp_cmp_ne_ret0 hret0 fun harg0Raw => ?_)
  have harg0Eq : s.args[0]'(by omega) = wenr.a0 := by
    dsimp [Arg.val] at harg0Raw; rw [hea0Eq] at harg0Raw; exact UInt32.toBitVec_inj.mp harg0Raw
  c0_hfast_nogrp_nobound
  have hlastIdxNat : ((((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
      BitVec.setWidth 64 sh.n_arg) - (1 : Val i64)).toNat =
      pos.toNat + 4 + s.header.nPrem.toNat + (s.args.size - 1) := by
    have hsum : (((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 sh.n_arg).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat + s.args.size := by
      rw [bv64_add_toNat (by rw [hargsIdxNat, bv32_setWidth64_toNat, hnaSz]; omega),
        hargsIdxNat, bv32_setWidth64_toNat, hnaSz]
    have hge1 : 1#64 ≤ ((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 sh.n_arg := by rw [BitVec.le_def, hsum]; show 1 ≤ _; omega
    change (_ - 1#64).toNat = _
    rw [BitVec.toNat_sub_of_le hge1, hsum, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine wpRdStepArg (j := s.args.size - 1) (by omega) (by dsimp [Arg.val]; exact hlastIdxNat) ?_
  refine wp_nr_ld_a1 hmEnr (wp_cmp_ne_ret0 hret0 fun hargLRaw => ?_)
  have hargLEq : s.args[s.args.size - 1]'(by omega) = wenr.a1 := by
    dsimp [Arg.val] at hargLRaw; rw [hea1Eq] at hargLRaw; exact UInt32.toBitVec_inj.mp hargLRaw
  c0_hfast_nogrp_nobound
  refine wp_loop_inv_same (ts := [i32])
    (fun (rW, ()) => rW.toNat + 1 ≤ s.args.size ∧ ∀ i, i < rW.toNat →
      ∃ subTid parTid, s.args[i]? = some subTid ∧ s.args[i + 1]? = some parTid ∧
        DagDtDirectSub ⟨p, c⟩ subTid parTid)
    (fun (rW, ()) => s.args.size - rW.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#32, ()) ⟨show 0 + 1 ≤ s.args.size by omega,
        fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun J (rW, ()) ⟨hr1Le, hrInv⟩ ih => ?_)
  have hrSucc : (rW + 1#32).toNat = rW.toNat + 1 := cpc_bv32_succ_toNat (by omega)
  have hrSuccV : (rW + (1 : Val i32)).toNat = rW.toNat + 1 := hrSucc
  c0_hsplit_nobound
  · have hr1Lt : rW.toNat + 1 < s.args.size := by
      rw [← BitVec.toNat_add, hrSuccV, hnaSz] at hc; exact hc
    have haddR : (((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 rW).toNat = pos.toNat + 4 + s.header.nPrem.toNat + rW.toNat := by
      rw [bv64_add_toNat (by rw [hargsIdxNat, bv32_setWidth64_toNat]; omega),
        hargsIdxNat, bv32_setWidth64_toNat]
    have haddR1 : ((((pos + (4 : Val i64)) + BitVec.setWidth 64 sh.n_prem) +
        BitVec.setWidth 64 rW) + (1 : Val i64)).toNat =
        pos.toNat + 4 + s.header.nPrem.toNat + (rW.toNat + 1) := by
      rw [bv64_add1_val_toNat (by rw [haddR]; omega), haddR]; omega
    c0_hfast_nogrp_nobound
    refine wpRdStepArg (j := rW.toNat) (by omega) (by dsimp [Arg.val]; exact haddR) ?_
    c0_hfast_nogrp_nobound
    refine wpRdStepArg (j := rW.toNat + 1) hr1Lt (by dsimp [Arg.val]; exact haddR1) ?_
    let subTid := s.args[rW.toNat]'(by omega); let parTid := s.args[rW.toNat + 1]'hr1Lt
    refine wp_st_totn_uge_ret0 hmSt hret0 fun hsubLtRaw =>
      wp_st_totn_uge_ret0 hmSt hret0 fun hparLtRaw => ?_
    have hsubLt : subTid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp [Arg.val] at hsubLtRaw; rwa [hstTotN] at hsubLtRaw
    have hparLt : parTid.toNat < p.nodes.size + c.nodesX.size := by
      dsimp [Arg.val] at hparLtRaw; rwa [hstTotN] at hparLtRaw
    refine wp_call_spack_dt_ret0 hSpack hctx hmBuf rfl rfl hsubLt rfl hret0
      fun ⟨dtSub, hdtSubSort⟩ =>
      wp_call_spack_dt_ret0 hSpack hctx hmBuf rfl rfl hparLt rfl hret0
      fun ⟨dtPar, hdtParSort⟩ => ?_
    refine wp_call_node_addr_ctx hAddr hctx hmBuf rfl rfl hparLt rfl fun wpnr _ hwpnr hmPnr => ?_
    have hpnb := nodeRec_bounds_of_rawDagCtx hctx hparLt hwpnr; dsimp only at hpnb
    rcases hpnb with ⟨_, _, _, _, hpa0Eq, hpa1Eq, hpsEq, hpopEq, hparEq, _, _, _, _, _, _, _,
      hpAppB⟩
    rcases cpc_raw_op_ar_decode hpopEq hparEq with ⟨hpExact, _, _⟩
    refine wp_nr_opar_ne_ret0 hmPnr hret0 fun hpAppRaw =>
      wp_nr_a1_ult_ret0 hmPnr hret0 fun _ => ?_
    have hpApp : wpnr.ar = .symApp ∧ wpnr.op = NodeOp.symApp.toUInt16 :=
      (hpExact NodeOp.symApp.toUInt16 .symApp).mp hpAppRaw
    rcases hpAppB hpApp.1 with ⟨_, hpGe2, hppLe, _⟩
    refine wp_call_pool_base_ctx hPoolBase parTid.toNat hctx hmBuf rfl rfl
      (UInt32.toNat_toBitVec parTid) ?_
    refine wp_ld_nr_a0_rd_pool hRd32 hctx hmBuf hmPnr rfl hpa0Eq (by omega) ?_
    let csym := ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat]'(by omega)
    refine wp_ld_sort_find_ctor_ret0 hFindCtor hctx hmBuf hmPnr rfl hret0
      fun fcR _ cw hfoundC => ?_
    dsimp only [Arg.val] at hfoundC; rw [hpsEq] at hfoundC
    refine wp_loop_inv_same (ts := [i32, i32])
      (fun (foundW, kW, ()) => 1 ≤ kW.toNat ∧ kW.toNat ≤ wpnr.a1.toNat ∧
        (foundW ≠ 0#32 → ∃ k, 1 ≤ k ∧ k < wpnr.a1.toNat ∧
          ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + k]? = some subTid))
      (fun (_, kW, ()) => wpnr.a1.toNat - kW.toNat)
      (fun JI hJI => by
        c0_hfast_nogrp_nobound
        exact hJI (0#32, 1#32, ()) ⟨by decide, show 1 ≤ wpnr.a1.toNat by omega,
          fun h => absurd rfl h⟩)
      (fun JI (foundW, kW, ()) ⟨hk1, hkLe, hfoundInv⟩ ihI => ?_)
    refine wp_nr_ld_a1 hmPnr ?_; c0_hsplit_nobound
    · have hkLt : kW.toNat < wpnr.a1.toNat := by rwa [hpa1Eq] at hc
      have hkSucc : (kW + (1 : Val i32)).toNat = kW.toNat + 1 := by
        have := wpnr.a1.toBitVec.isLt
        exact cpc_bv32_succ_val_toNat (by change wpnr.a1.toNat < 2 ^ 32 at this; omega)
      refine wp_join_same (ts := [i32])
        (fun (fNext, ()) => fNext ≠ 0#32 → ∃ k, 1 ≤ k ∧ k < wpnr.a1.toNat ∧
          ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + k]? = some subTid)
        (fun _ (fNext, ()) hfNext => by
          (try dsimp (config := { zeta := false }) only [Blocks.get]); c0_hfast_nogrp_nobound
          exact ihI (fNext, kW + (1 : Val i32), ()) (by dsimp only; rw [hkSucc]; omega)
            ⟨by rw [hkSucc]; omega, by rw [hkSucc]; omega, hfNext⟩)
        (fun _ hJf => ?_)
      frecipe ld_nr hmPnr; c0_hfast_nogrp_nobound
      refine wp_call_rd_pool_at hRd32 hctx hmBuf rfl (idx := wpnr.a0.toNat + kW.toNat)
        ((cpc_bv64_sw_add_toNat _ _).trans (by rw [hpa0Eq, UInt32.toNat_toBitVec])) (by omega) ?_
      c0_hsplit_nobound
      · have heqSub :
            ((⟨p, c⟩ : DagView).poolForNode parTid.toNat)[wpnr.a0.toNat + kW.toNat]'(by omega) =
              subTid := UInt32.toBitVec_inj.mp hc
        c0_hfast_nogrp_nobound
        exact hJf (1#32, ()) fun _ => ⟨kW.toNat, hk1, hkLt,
          (Array.getElem?_eq_getElem (by omega)).trans (congrArg some heqSub)⟩
      · c0_hfast_nogrp_nobound; exact hJf (foundW, ()) hfoundInv
    · refine wp_cmp_eq_ret0 hret0 fun hfNz => ?_
      rcases hfoundInv hfNz with ⟨k, hk1', hkLt', hkAt⟩
      c0_hfast_nogrp_nobound
      refine ih (rW + (1 : Val i32), ()) (by dsimp only; rw [hrSuccV]; omega)
        ⟨by rw [hrSuccV]; omega, fun i hi => ?_⟩
      rw [hrSuccV] at hi
      by_cases hilt : i < rW.toNat
      · exact hrInv i hilt
      · have hiEq : i = rW.toNat := by omega
        subst hiEq
        exact ⟨subTid, parTid, Array.getElem?_eq_getElem (by omega),
          Array.getElem?_eq_getElem hr1Lt,
          ⟨wpnr, dtSub, dtPar, fcR.toNat - 1, k, csym, cw,
           hsubLt, hparLt, hdtSubSort, hdtParSort, hwpnr, hpApp.1, hpApp.2, hpGe2,
           Array.getElem?_eq_getElem (by omega), hfoundC, hk1', hkLt', hkAt⟩⟩
  · have hrGe : s.args.size ≤ rW.toNat + 1 := by
      have h1 := Nat.le_of_not_lt hc; rwa [← BitVec.toNat_add, hrSuccV, hnaSz] at h1
    c0_hfast_nogrp_nobound; refine hQ 1#64 (Or.inr rfl) fun _ => ?_
    exact ⟨eqTid, wenr, heqUnw, heqNe, hwenr, heEq.1, heEq.2, hnaGe2,
      (Array.getElem?_eq_getElem (by omega)).trans (congrArg some harg0Eq),
      (Array.getElem?_eq_getElem (by omega)).trans (congrArg some hargLEq),
      fun r hr => hrInv r (by omega)⟩

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
