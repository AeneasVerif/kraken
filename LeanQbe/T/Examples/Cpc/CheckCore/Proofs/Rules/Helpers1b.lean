/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.DagProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.CpcWpKit
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.StepInv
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
# FrameCalc WP Proofs: 3-Lit, N-ary, & Top-Level Tseitin (`Cpc.CheckCore.Proofs.Rules.Helpers1b`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` overrides) FrameCalc WP soundness for functions 8–10 of
`Cpc.CheckCore.Src.Rules`:
8. `cpc_check_tseitin_3lit_wp` (`cpcCheckTseitin3LitSpec`)
9. `cpc_check_tseitin_nary_wp` (`cpcCheckTseitinNarySpec`)
10. `cpc_check_tseitin_wp` (`cpcCheckTseitinSpec`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
open scoped LeanQbe.T.FC

/-! ## 1. Pure `RawDagCtx` & `BitVec` Helpers -/

private instance : LawfulBEq ArityCode where
  eq_of_beq h := (ArityCode.beq_iff _ _).mp h
  rfl := (ArityCode.beq_iff _ _).mpr rfl

private instance : LawfulBEq SmtSort where
  eq_of_beq {_ _} h := eq_of_beq h
  rfl {a} := beq_self_eq_true a

private theorem arg_ule32_true {a b : BitVec 32}
    (h : (Arg.var (t := .bool) (BitVec.ule a b, ()).fst).val = true) : a.toNat ≤ b.toNat := by
  dsimp only [Arg.val] at h; simpa [BitVec.ule] using h

private theorem arg_ule32_false {a b : BitVec 32}
    (h : (Arg.var (t := .bool) (BitVec.ule a b, ()).fst).val = false) : b.toNat < a.toNat := by
  dsimp only [Arg.val] at h; simpa [BitVec.ule] using h

private theorem c0_ceq {n : Nat} {a b : BitVec n} {v : Bool}
    (h : (Arg.var (t := .bool) (a == b, ()).fst).val = v) : (a == b) = v := h

private theorem c0_eq {n : Nat} {a b : BitVec n}
    (h : (Arg.var (t := .bool) (a == b, ()).fst).val = true) : a = b := eq_of_beq h

private theorem c0_ne {n : Nat} {a b : BitVec n}
    (h : (Arg.var (t := .bool) (a == b, ()).fst).val = false) : a ≠ b :=
  fun he => by subst he; simp [Arg.val] at h

private theorem c0_bne_eq {n : Nat} {a b : BitVec n}
    (h : (Arg.var (t := .bool) (a != b, ()).fst).val = false) : a = b := bne_eq_false_iff_eq.mp h

private theorem sw64_add_u32_eq {rawA k : BitVec 32} {a : UInt32} (ha : rawA = a.toBitVec) :
    (BitVec.setWidth 64 rawA + BitVec.setWidth 64 k).toNat = a.toNat + k.toNat := by
  have h1 : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  have h2 : k.toNat < 4294967296 := k.isLt
  rw [ha, BitVec.toNat_add, bv32_setWidth64_toNat, bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (show a.toBitVec.toNat + k.toNat < 2 ^ 64 by
      show _ < 18446744073709551616; omega)]; rfl

private theorem sw64_add_imm_eq {rawA : BitVec 32} {a : UInt32} (c : Nat)
    (ha : rawA = a.toBitVec) (hc : c < 4294967296) :
    (BitVec.setWidth 64 rawA + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have h1 : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  rw [ha, BitVec.toNat_add, bv32_setWidth64_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show c < 2 ^ 64 by show _ < 18446744073709551616; omega),
    Nat.mod_eq_of_lt (show a.toBitVec.toNat + c < 2 ^ 64 by
      show _ < 18446744073709551616; omega)]; rfl

private theorem sw64_add1_add_u32_eq {rawA k : BitVec 32} {a : UInt32} (ha : rawA = a.toBitVec) :
    ((BitVec.setWidth 64 rawA + 1#64) + BitVec.setWidth 64 k).toNat = a.toNat + 1 + k.toNat := by
  have h1 : a.toNat < 4294967296 := a.toBitVec.isLt
  have h2 : k.toNat < 4294967296 := k.isLt
  rw [BitVec.toNat_add, sw64_add_imm_eq 1 ha (by decide), bv32_setWidth64_toNat,
    Nat.mod_eq_of_lt (show a.toNat + 1 + k.toNat < 2 ^ 64 by
      show _ < 18446744073709551616; omega)]

private theorem raw_op_ar_iff {raw : CpcNodeRec} {nr : NodeRec}
    (hop : (raw.op_ar &&& 0xFFFF#32) = BitVec.ofNat 32 nr.op.toNat)
    (har : (raw.op_ar >>> 16) = BitVec.ofNat 32 nr.ar.toUInt16.toNat) :
    (∀ (opC : UInt16) (arC : ArityCode),
      raw.op_ar = BitVec.ofNat 32 (opC.toNat + arC.toUInt16.toNat * 65536) ↔
        (nr.ar = arC ∧ nr.op = opC)) ∧
    (∀ (wantOp : BitVec 32), wantOp.toNat < 2 ^ 16 →
      ((raw.op_ar &&& 0xFFFF#32) = wantOp ↔ nr.op = UInt16.ofNat wantOp.toNat)) ∧
    (((raw.op_ar >>> 16) = 2#32 ↔ nr.ar = .inline2) ∧
     ((raw.op_ar >>> 16) = 3#32 ↔ nr.ar = .pooled)) := by
  rcases cpc_raw_op_ar_decode hop har with ⟨hexact, hopIff, harIff⟩
  refine ⟨hexact, fun wantOp hwLt => ?_, harIff .inline2, harIff .pooled⟩
  simpa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] using hopIff (UInt16.ofNat wantOp.toNat)

/-! ## 2. `O(1)` C0 Ternary & Call Steppers -/

private theorem wp_ret_ternary {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hentry : ∀ JT : Cont [i64], (∀ r : BitVec 64, Q (r, ()) m → JT (r, ()) m) →
      wp Γ Q X (entry (JT, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        entry) m :=
  wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
    (fun r m' => m' = m ∧ Q (r, ()) m)
    (fun _ r m' ⟨hm', hq⟩ => by subst m'; c0_hfast_nogrp_nobound; exact hq)
    (fun JT hJT => hentry JT fun r hq => hJT r m ⟨rfl, hq⟩)

private theorem wp_call_unwrap_not {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    {aIn0 aCert : Arg Val i64} {aTid : Arg Val i32}
    {k : Tup Val [i32] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} (tid : Nat) {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ res : BitVec 32,
      (res ≠ 0xFFFFFFFF#32 →
        dagUnwrapNot? ⟨p, c⟩ tid = some (UInt32.ofBitVec res) ∧
        res.toNat < tid ∧
        res.toNat < p.nodes.size + c.nodesX.size ∧
        (UInt32.ofBitVec res != noneId) = true) →
      wp Γ Q X (k (res, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i32]) "cpc_unwrap_not" (aIn0, aCert, aTid, ()) k) m :=
  wp_call_unwrap_not_ctx hUnwrap hctx hm haIn0 haCert htid haTid fun res _ hSome =>
    hk res fun hne => by
      rcases hSome hne with ⟨a, hu, haNe, rfl, haLt⟩
      exact ⟨hu, (cpc_dagUnwrapNot?_bounds hctx htid hu).1, haLt, bne_iff_ne.mpr haNe⟩

private theorem wp_call_bin_children {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {aIn0 aCert : Arg Val i64} {aTid aWant : Arg Val i32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} (tid : Nat) (wantU : UInt16) {R : Mem 64 → Prop}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (haIn0 : aIn0.val = in0Ptr) (haCert : aCert.val = certPtr) (haTid : aTid.val.toNat = tid)
    (htid : tid < p.nodes.size + c.nodesX.size)
    (hwantLt : aWant.val.toNat < 2 ^ 16)
    (hwantU : UInt16.ofNat aWant.val.toNat = wantU)
    (hnoDtT : wantU ≠ NodeOp.dtTester.toUInt16)
    (_hnoDtU : wantU ≠ NodeOp.dtUpdater.toUInt16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hk : ∀ pq : BitVec 64,
      (pq ≠ 0xFFFFFFFFFFFFFFFF#64 →
        dagBinChildren? ⟨p, c⟩ tid wantU =
          some (UInt32.ofBitVec (BitVec.setWidth 32 pq),
                UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> (32 : Nat)))) ∧
        (BitVec.setWidth 32 pq).toNat < p.nodes.size + c.nodesX.size ∧
        (BitVec.setWidth 32 (pq >>> (32 : Nat))).toNat < p.nodes.size + c.nodesX.size) →
      wp Γ Q X (k (pq, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i32, i32]) "cpc_bin_children"
        (aIn0, aCert, aTid, aWant, ()) k) m := by
  have haOp : aWant.val.toNat = wantU.toNat := by
    rw [← hwantU, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hwantLt]
  refine wp_call_bin_children_ctx hBin hctx hm haIn0 haCert htid haTid haOp hnoDtT
    fun pq hOk => hk pq fun hne => ?_
  rcases hOk hne with ⟨l0, l1, hb, hlo, hhi, hl0, hl1⟩
  have hhi' : BitVec.setWidth 32 (pq >>> (32 : Nat)) = l1.toBitVec := by
    rw [← hhi]; change BitVec.setWidth 32 (pq >>> (32 : Nat)) = BitVec.setWidth 32 (pq >>> 32#64)
    rw [BitVec.ushiftRight_eq']; rfl
  rw [hlo, hhi']; exact ⟨hb, hl0, hl1⟩

private theorem if_bool_eq_zero64_false {b : Bool}
    (h : ((if b then 1#64 else 0#64) == 0#64) = false) : b = true := by
  cases b
  · simp at h
  · rfl

private theorem stepOp_of_opc_eq {opc : BitVec 32} {code : Nat} {op : StepOp}
    (heq : opc = BitVec.ofNat 32 code)
    (hdec : StepOp.ofUInt16? (UInt16.ofNat code) = some op)
    (hlt : code < 2 ^ 32) :
    StepOp.ofUInt16? (UInt16.ofNat opc.toNat) = some op := by
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hdec

/-! ## 3. `cpc_check_tseitin_3lit_wp` -/

private theorem dagTseitin3LitB_eqv (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x0047 ≤ opc.toNat) (hhi : opc.toNat ≤ 0x004A) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfEquivPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match d.nodeRec? f.toNat with
        | some nr =>
          nr.ar == .inline2 && nr.op == NodeOp.eq.toUInt16 &&
          d.nodeSortExt nr.a0.toNat == .bool &&
          if u == StepOp.cnfEquivPos1.toUInt16 then
            l2 == nr.a1 && dagMatchNotB d l1.toNat nr.a0
          else if u == StepOp.cnfEquivPos2.toUInt16 then
            l1 == nr.a0 && dagMatchNotB d l2.toNat nr.a1
          else if u == StepOp.cnfEquivNeg1.toUInt16 then
            l1 == nr.a0 && l2 == nr.a1
          else
            dagMatchNotB d l1.toNat nr.a0 && dagMatchNotB d l2.toNat nr.a1
        | none => false
      | none => false := by
  have _ := hopc16
  rcases (show opc.toNat = 0x0047 ∨ opc.toNat = 0x0048 ∨
      opc.toNat = 0x0049 ∨ opc.toNat = 0x004A by omega) with h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem dagTseitin3LitB_xor (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x004B ≤ opc.toNat) (hhi : opc.toNat ≤ 0x004E) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfXorPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
        | some (p, q) =>
          if u == StepOp.cnfXorPos1.toUInt16 then l1 == p && l2 == q
          else if u == StepOp.cnfXorPos2.toUInt16 then
            dagMatchNotB d l1.toNat p && dagMatchNotB d l2.toNat q
          else if u == StepOp.cnfXorNeg1.toUInt16 then
            l2 == q && dagMatchNotB d l1.toNat p
          else
            l1 == p && dagMatchNotB d l2.toNat q
        | none => false
      | none => false := by
  have _ := hopc16
  rcases (show opc.toNat = 0x004B ∨ opc.toNat = 0x004C ∨
      opc.toNat = 0x004D ∨ opc.toNat = 0x004E by omega) with h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem dagTseitin3LitB_ite (d : DagView) {opc : BitVec 32} (l0 l1 l2 : UInt32)
    (hopc16 : opc.toNat < 2 ^ 16) (hlo : 0x004F ≤ opc.toNat) (hhi : opc.toNat ≤ 0x0054) :
    let u := UInt16.ofNat opc.toNat
    dagTseitin3LitB d u l0 l1 l2 =
      let f? := if u ≤ StepOp.cnfItePos3.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
      match f? with
      | some f =>
        f != noneId &&
        match d.nodeRec? f.toNat with
        | some nr =>
          if nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16 && nr.a1 == 3 then
            let pool := d.poolForNode f.toNat
            match pool[nr.a0.toNat]?, pool[nr.a0.toNat + 1]?, pool[nr.a0.toNat + 2]? with
            | some c, some t, some e =>
              if u == StepOp.cnfItePos1.toUInt16 then l2 == t && dagMatchNotB d l1.toNat c
              else if u == StepOp.cnfItePos2.toUInt16 then l1 == c && l2 == e
              else if u == StepOp.cnfItePos3.toUInt16 then l1 == t && l2 == e
              else if u == StepOp.cnfIteNeg1.toUInt16 then
                dagMatchNotB d l1.toNat c && dagMatchNotB d l2.toNat t
              else if u == StepOp.cnfIteNeg2.toUInt16 then l1 == c && dagMatchNotB d l2.toNat e
              else dagMatchNotB d l1.toNat t && dagMatchNotB d l2.toNat e
            | _, _, _ => false
          else false
        | none => false
      | none => false := by
  have _ := hopc16
  rcases (show opc.toNat = 0x004F ∨ opc.toNat = 0x0050 ∨ opc.toNat = 0x0051 ∨
      opc.toNat = 0x0052 ∨ opc.toNat = 0x0053 ∨ opc.toNat = 0x0054 by omega) with
    h | h | h | h | h | h <;>
    (dsimp only; rw [h]; unfold dagTseitin3LitB; rfl)

private theorem u16_opc_beq_iff {opc : BitVec 32} {code : UInt16}
    (hopc16 : opc.toNat < 2 ^ 16) :
    (UInt16.ofNat opc.toNat == code) = (opc == BitVec.ofNat 32 code.toNat) := by
  have hcLt : code.toNat < 2 ^ 32 := Nat.lt_trans code.toBitVec.isLt (by decide)
  by_cases h : opc.toNat = code.toNat
  · have h1 : UInt16.ofNat opc.toNat = code :=
      UInt16.toNat_inj.mp (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, h])
    have h2 : opc = BitVec.ofNat 32 code.toNat :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt, h])
    rw [h1, h2]; simp
  · have h1 : UInt16.ofNat opc.toNat ≠ code := fun he =>
      h (by have := congrArg UInt16.toNat he
            rwa [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16] at this)
    have h2 : opc ≠ BitVec.ofNat 32 code.toNat := fun he =>
      h (by have := congrArg BitVec.toNat he
            rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt] at this)
    rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

private def FUnwrapInv (p : Prob) (c : Cert) (opc l0 : BitVec 32) (posMax : UInt16)
    (f : BitVec 32) : Prop :=
  f ≠ 0xFFFFFFFF#32 →
    (if UInt16.ofNat opc.toNat ≤ posMax then
       dagUnwrapNot? ⟨p, c⟩ (UInt32.ofBitVec l0).toNat
     else some (UInt32.ofBitVec l0)) = some (UInt32.ofBitVec f) ∧
    f.toNat < p.nodes.size + c.nodesX.size ∧
    (UInt32.ofBitVec f != noneId) = true

private theorem fUnwrapInv_of_le {p : Prob} {c : Cert} {opc l0 f : BitVec 32}
    {posMax : UInt16} {maxN : Nat} (hmax : posMax.toNat = maxN)
    (hopc16 : opc.toNat < 2 ^ 16) (hle : opc.toNat ≤ maxN)
    (hOk : f ≠ 0xFFFFFFFF#32 →
      dagUnwrapNot? ⟨p, c⟩ l0.toNat = some (UInt32.ofBitVec f) ∧
      f.toNat < l0.toNat ∧
      f.toNat < p.nodes.size + c.nodesX.size ∧
      (UInt32.ofBitVec f != noneId) = true) :
    FUnwrapInv p c opc l0 posMax f := by
  intro hne
  rcases hOk hne with ⟨hu, _, hfLt, hneId⟩
  have hleU : UInt16.ofNat opc.toNat ≤ posMax := by
    change (UInt16.ofNat opc.toNat).toNat ≤ posMax.toNat
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, hmax]; exact hle
  exact ⟨by simp only [hleU, ↓reduceIte]; exact hu, hfLt, hneId⟩

private theorem fUnwrapInv_of_gt {wfMode : WfMode} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {opc l0 : BitVec 32} {posMax : UInt16} {maxN : Nat}
    (hmax : posMax.toNat = maxN)
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hgt : maxN < opc.toNat) :
    FUnwrapInv p c opc l0 posMax l0 := by
  intro _
  have hgtU : ¬ (UInt16.ofNat opc.toNat ≤ posMax) := by
    change ¬ ((UInt16.ofNat opc.toNat).toNat ≤ posMax.toNat)
    rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hopc16, hmax]; omega
  rcases cpc_rawDagCtx_node_lookup hctx hl0 with ⟨_, hl0D, nr, hnr⟩
  have hnLt : p.nodes.size + c.nodesX.size < noneId.toNat :=
    (nodeRec_bounds_of_rawDagCtx hctx hl0D hnr).2.2.1
  have hl0NeId : (UInt32.ofBitVec l0 != noneId) = true := bne_iff_ne.mpr fun he => by
    have : l0.toNat = noneId.toNat := congrArg UInt32.toNat he; omega
  exact ⟨by simp only [hgtU, ↓reduceIte], hl0, hl0NeId⟩

private theorem wp_pair_eq_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]} {P : Prop}
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) → (r = 1#64 → P) → Q (r, ()) m)
    (herr0 : Q (0#64, ()) m)
    (hentry : ∀ JT : Cont [i64],
      (P → JT (1#64, ()) m) → JT (0#64, ()) m → wp Γ Q X (entry (JT, ())) m) :
    wp Γ Q X
      (.group (sig := [[i64]])
        (fun _ => Blocks.cons (fun p => .ret (Arg.var p.fst, ())) Blocks.nil)
        entry) m :=
  wp_ret_ternary fun JT hJT =>
    hentry JT (fun hp => hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => hp)) (hJT 0#64 herr0)

private def wp3LitAt (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (J : Cont []) : Nat → Expr Val Cont [i64] → Prop
  | n, .let_ op k => op.wp fun r => wp3LitAt Γ Q X m J n (k r)
  | 0, .jnz _ t _ => wp Γ Q X t m
  | n + 1, .jnz _ _ f => wp3LitAt Γ Q X m J n f
  | 0, .group (sig := [[]]) _ entry => wp Γ Q X (entry (J, ())) m
  | 1, .group (sig := [[]]) bs _ =>
    match bs (J, ()) with
    | .cons b0 _ =>
      match b0 () with
      | .group (sig := [[]]) _ entry2 => wp Γ Q X (entry2 (J, ())) m
      | e => wp Γ Q X e m
  | _, .group (sig := [[]]) bs _ =>
    match bs (J, ()) with
    | .cons b0 _ =>
      match b0 () with
      | .group (sig := [[]]) bs2 _ =>
        match bs2 (J, ()) with
        | .cons b2 _ => wp Γ Q X (b2 ()) m
      | e => wp Γ Q X e m
  | _, e => wp Γ Q X e m

private theorem tseitin_3lit_and_neg_wp (Γ : Env)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc : opc = 0x0041#32)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 0
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hso := stepOp_of_opc_eq hopc (op := .cnfAndNeg) rfl (by decide)
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  (try c0_hstraight)
  refine wp_call_bin_children hBin l0.toNat NodeOp.and.toUInt16 hctx rfl rfl rfl hl0
    (by decide) rfl (by decide) (by decide) hm fun pq hpqOk => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpqNeB => ?_)
  rcases hpqOk (c0_ne hpqNeB) with ⟨hbin, _, _⟩
  (try c0_hstraight)
  refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
  have hm1 := if_bool_eq_zero64_false (c0_ceq hm1B)
  (try c0_hstraight)
  refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
  c0_hfast_nogrp_nobound
  refine cpc_bool_ret_sound hQ fun hm2 => ?_
  dsimp only [Arg.val] at hm2
  unfold dagTseitin3LitB
  rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hbin]
  exact Bool.and_eq_true_iff.mpr ⟨hm1, hm2⟩

private theorem tseitin_3lit_or_pos_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hopc : opc = 0x0042#32)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 1
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hso := stepOp_of_opc_eq hopc (op := .cnfOrPos) rfl (by decide)
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  (try c0_hstraight)
  refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun oBv hoOk => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hoNeB => ?_)
  rcases hoOk (c0_ne hoNeB) with ⟨hu0, _, hoLt, hoNeId⟩
  (try c0_hstraight)
  refine wp_call_bin_children hBin oBv.toNat NodeOp.or.toUInt16 hctx rfl rfl rfl hoLt
    (by decide) rfl (by decide) (by decide) hm fun pq hpqOk => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpqNeB => ?_)
  rcases hpqOk (c0_ne hpqNeB) with ⟨hbin, _, _⟩
  refine wp_pair_eq_ret hQ herr0 fun _ h1ok h0err => ?_
  c0_hstraight
  refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
  c0_hstraight
  refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
  have he1 : BitVec.setWidth 32 pq = BitVec.setWidth 32 l12 := c0_eq he1B
  have he2 : BitVec.setWidth 32 (pq >>> 32) = BitVec.setWidth 32 (l12 >>> 32) := c0_eq he2B
  c0_hstraight
  refine h1ok ?_
  unfold dagTseitin3LitB
  rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
  dsimp only; rw [show (UInt32.ofBitVec oBv).toNat = oBv.toNat from rfl, hbin]
  dsimp only; rw [he1, he2]; simp [hoNeId]

private theorem tseitin_3lit_imp_pos_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hopc : opc = 0x0044#32)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 2
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hso := stepOp_of_opc_eq hopc (op := .cnfImpliesPos) rfl (by decide)
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  (try c0_hstraight)
  refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fBv hfOk => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
  rcases hfOk (c0_ne hfNeB) with ⟨hu0, _, hfLt, hfNeId⟩
  rcases cpc_rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr fBv.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopIB => ?_)
  rcases (hopArIff NodeOp.implies.toUInt16 .inline2).mp (c0_bne_eq hopIB) with ⟨har2, hopI⟩
  (try c0_hstraight); refine wp_ld_nr_a1 hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2EqB => ?_)
  have hl2Eq : UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32)) = nr.a1 :=
    UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact c0_bne_eq hl2EqB)
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
  c0_hfast_nogrp_nobound
  refine cpc_bool_ret_sound hQ fun hmn => ?_
  dsimp only [Arg.val] at hmn; rw [ha0Eq] at hmn
  unfold dagTseitin3LitB
  rw [hso, show (UInt32.ofBitVec l0).toNat = l0.toNat from rfl, hu0]
  dsimp only; rw [show (UInt32.ofBitVec fBv).toNat = fBv.toNat from rfl, hnr]; dsimp only
  have hl1Nat : (UInt32.ofBitVec (BitVec.setWidth 32 l12)).toNat =
      (BitVec.setWidth 32 l12).toNat := rfl
  rw [hl1Nat]; simp [hfNeId, har2, hopI, hl2Eq]; exact hmn

private theorem tseitin_3lit_xor_wp (Γ : Env)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {JafterXor : Cont []}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m)
    (hJafterXor : JafterXor () m) :
    wp3LitAt Γ Q X m JafterXor 4
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  c0_hstraight
  refine wp_jnz_split' (fun hloB => ?_) (fun _ => by c0_hstraight; exact hJafterXor)
  c0_hstraight
  refine wp_jnz_split' (fun hhiB => ?_) (fun _ => by c0_hstraight; exact hJafterXor)
  have hloX : 0x004B ≤ opc.toNat := arg_ule32_true hloB
  have hhiX : opc.toNat ≤ 0x004E := arg_ule32_true hhiB
  refine wp_join_state (ts := [i32]) (fun f : BitVec 32 => (f, ()))
    (fun f mF => mF = m ∧ FUnwrapInv p c opc l0 StepOp.cnfXorPos2.toUInt16 f)
    (fun _ f mF ⟨hmF, hfInv⟩ => ?_)
    (fun JF hJF => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hleB => by
          have hle : opc.toNat ≤ 0x004C := arg_ule32_true hleB
          (try c0_hstraight)
          refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fv hfOk => ?_
          c0_hstraight
          exact hJF fv m ⟨rfl, fUnwrapInv_of_le rfl hopc16 hle hfOk⟩)
        (fun hgtB => by
          have hgt : 0x004C < opc.toNat := arg_ule32_false hgtB
          c0_hstraight
          exact hJF l0 m ⟨rfl, fUnwrapInv_of_gt rfl hctx hl0 hopc16 hgt⟩))
  subst mF
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
  rcases hfInv (c0_ne hfNeB) with ⟨hfOpt, hfLt, hfNeId⟩
  (try c0_hstraight)
  refine wp_call_bin_children hBin f.toNat NodeOp.xor.toUInt16 hctx rfl rfl rfl hfLt
    (by decide) rfl (by decide) (by decide) hm fun pq hpqOk => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpqNeB => ?_)
  rcases hpqOk (c0_ne hpqNeB) with ⟨hbin, _, _⟩
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  let pU := UInt32.ofBitVec (BitVec.setWidth 32 pq)
  let qU := UInt32.ofBitVec (BitVec.setWidth 32 (pq >>> 32))
  have hXorBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x004B#32 then l1U == pU && l2U == qU
         else if opc == 0x004C#32 then
           dagMatchNotB ⟨p, c⟩ l1U.toNat pU && dagMatchNotB ⟨p, c⟩ l2U.toNat qU
         else if opc == 0x004D#32 then l2U == qU && dagMatchNotB ⟨p, c⟩ l1U.toNat pU
         else l1U == pU && dagMatchNotB ⟨p, c⟩ l2U.toNat qU) = true) →
      Q (r, ()) m := by
    intro r hr01 hok
    refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_xor ⟨p, c⟩ _ _ _ hopc16 hloX hhiX]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hbin]; dsimp only
    rw [Bool.and_eq_true_iff]; refine ⟨hfNeId, ?_⟩
    simp only [u16_opc_beq_iff hopc16]; exact hok hr1
  c0_hstraight
  refine wp_jnz_split' (fun h1B => ?_) (fun hnot1B => ?_)
  · have h1 : (opc == 0x004B#32) = true := c0_ceq h1B
    refine wp_pair_eq_ret hXorBase herr0 fun _ h1ok h0err => ?_
    c0_hstraight
    refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
    c0_hstraight
    refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
    have hu1 : (l1U == pU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he1B))
    have hu2 : (l2U == qU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he2B))
    c0_hstraight; refine h1ok ?_; simp [h1, hu1, hu2]
  · have hnot1 : (opc == 0x004B#32) = false := c0_ceq hnot1B
    c0_hstraight
    refine wp_jnz_split' (fun h2B => ?_) (fun hnot2B => ?_)
    · have h2 : (opc == 0x004C#32) = true := c0_ceq h2B
      (try c0_hstraight)
      refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
      have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat pU = true := if_bool_eq_zero64_false (c0_ceq hm1B)
      (try c0_hstraight)
      refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
      c0_hfast_nogrp_nobound
      refine cpc_bool_ret_sound hXorBase fun hm2 => ?_
      dsimp only [Arg.val] at hm2; simp [hnot1, h2, hm1]; exact hm2
    · have hnot2 : (opc == 0x004C#32) = false := c0_ceq hnot2B
      c0_hstraight
      refine wp_jnz_split' (fun h3B => ?_) (fun hnot3B => ?_)
      · have h3 : (opc == 0x004D#32) = true := c0_ceq h3B
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2qB => ?_)
        have hl2q : (l2U == qU) = true :=
          beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl2qB))
        (try c0_hstraight)
        refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
        c0_hfast_nogrp_nobound
        refine cpc_bool_ret_sound hXorBase fun hm1 => ?_
        dsimp only [Arg.val] at hm1; simp [hnot1, hnot2, h3, hl2q]; exact hm1
      · have hnot3 : (opc == 0x004D#32) = false := c0_ceq hnot3B
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl1pB => ?_)
        have hl1p : (l1U == pU) = true :=
          beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl1pB))
        (try c0_hstraight)
        refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
        c0_hfast_nogrp_nobound
        refine cpc_bool_ret_sound hXorBase fun hm2 => ?_
        dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hl1p]; exact hm2

private theorem tseitin_3lit_eqv_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {JafterEqv : Cont []}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m)
    (hJafterEqv : JafterEqv () m) :
    wp3LitAt Γ Q X m JafterEqv 3
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  c0_hstraight
  refine wp_jnz_split' (fun hloB => ?_) (fun _ => by c0_hstraight; exact hJafterEqv)
  c0_hstraight
  refine wp_jnz_split' (fun hhiB => ?_) (fun _ => by c0_hstraight; exact hJafterEqv)
  have hloE : 0x0047 ≤ opc.toNat := arg_ule32_true hloB
  have hhiE : opc.toNat ≤ 0x004A := arg_ule32_true hhiB
  refine wp_join_state (ts := [i32]) (fun f : BitVec 32 => (f, ()))
    (fun f mF => mF = m ∧ FUnwrapInv p c opc l0 StepOp.cnfEquivPos2.toUInt16 f)
    (fun _ f mF ⟨hmF, hfInv⟩ => ?_)
    (fun JF hJF => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hleB => by
          have hle : opc.toNat ≤ 0x0048 := arg_ule32_true hleB
          (try c0_hstraight)
          refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fv hfOk => ?_
          c0_hstraight
          exact hJF fv m ⟨rfl, fUnwrapInv_of_le rfl hopc16 hle hfOk⟩)
        (fun hgtB => by
          have hgt : 0x0048 < opc.toNat := arg_ule32_false hgtB
          c0_hstraight
          exact hJF l0 m ⟨rfl, fUnwrapInv_of_gt rfl hctx hl0 hopc16 hgt⟩))
  subst mF
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
  rcases hfInv (c0_ne hfNeB) with ⟨hfOpt, hfLt, hfNeId⟩
  rcases cpc_rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, hinline2B, _, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr f.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopEqvB => ?_)
  rcases (hopArIff NodeOp.eq.toUInt16 .inline2).mp (c0_bne_eq hopEqvB) with ⟨har2, hopEqOp⟩
  have hpLt : nr.a0.toNat < p.nodes.size + c.nodesX.size := by
    rcases hinline2B har2 with hdt | ⟨_, h0, _⟩
    · exfalso; have h := hdt.1; rw [hopEqOp] at h; cases h
    · exact Nat.lt_trans h0 hfLt
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_a1 hmNode rfl ?_; (try c0_hstraight)
  have hpArgN : (rawNodeRec in0 cert f.toNat).a0.toNat = nr.a0.toNat := by rw [ha0Eq]; rfl
  refine wp_call_spack_ctx hSpack hctx hm rfl rfl hpLt hpArgN fun hspm => ?_
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hsp0B => ?_)
  have hboolP : ((⟨p, c⟩ : DagView).nodeSortExt nr.a0.toNat == .bool) = true :=
    beq_iff_eq.mpr (hspm.1.mp (c0_bne_eq hsp0B))
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  have hEqvBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x0047#32 then l2U == nr.a1 && dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0
         else if opc == 0x0048#32 then l1U == nr.a0 && dagMatchNotB ⟨p, c⟩ l2U.toNat nr.a1
         else if opc == 0x0049#32 then l1U == nr.a0 && l2U == nr.a1
         else dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0 && dagMatchNotB ⟨p, c⟩ l2U.toNat nr.a1) =
          true) →
      Q (r, ()) m := by
    intro r hr01 hok
    refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_eqv ⟨p, c⟩ _ _ _ hopc16 hloE hhiE]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hnr]; dsimp only
    simp only [hfNeId, har2, hopEqOp, hboolP, beq_self_eq_true, Bool.true_and,
      u16_opc_beq_iff hopc16]
    exact hok hr1
  c0_hstraight
  refine wp_jnz_split' (fun h1B => ?_) (fun hnot1B => ?_)
  · have h1 : (opc == 0x0047#32) = true := c0_ceq h1B
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2qB => ?_)
    have hl2q : (l2U == nr.a1) = true :=
      beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact c0_bne_eq hl2qB))
    (try c0_hstraight)
    refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
    c0_hfast_nogrp_nobound
    refine cpc_bool_ret_sound hEqvBase fun hm1 => ?_
    dsimp only [Arg.val] at hm1; rw [ha0Eq] at hm1; simp [h1, hl2q]; exact hm1
  · have hnot1 : (opc == 0x0047#32) = false := c0_ceq hnot1B
    c0_hstraight
    refine wp_jnz_split' (fun h2B => ?_) (fun hnot2B => ?_)
    · have h2 : (opc == 0x0048#32) = true := c0_ceq h2B
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl1pB => ?_)
      have hl1p : (l1U == nr.a0) = true :=
        beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha0Eq]; exact c0_bne_eq hl1pB))
      (try c0_hstraight)
      refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
      c0_hfast_nogrp_nobound
      refine cpc_bool_ret_sound hEqvBase fun hm2 => ?_
      dsimp only [Arg.val] at hm2; rw [ha1Eq] at hm2; simp [hnot1, h2, hl1p]; exact hm2
    · have hnot2 : (opc == 0x0048#32) = false := c0_ceq hnot2B
      c0_hstraight
      refine wp_jnz_split' (fun h3B => ?_) (fun hnot3B => ?_)
      · have h3 : (opc == 0x0049#32) = true := c0_ceq h3B
        refine wp_pair_eq_ret hEqvBase herr0 fun _ h1ok h0err => ?_
        c0_hstraight
        refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
        c0_hstraight
        refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
        have hu1 : (l1U == nr.a0) = true :=
          beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha0Eq]; exact c0_eq he1B))
        have hu2 : (l2U == nr.a1) = true :=
          beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (by rw [← ha1Eq]; exact c0_eq he2B))
        c0_hstraight; refine h1ok ?_; simp [hnot1, hnot2, h3, hu1, hu2]
      · have hnot3 : (opc == 0x0049#32) = false := c0_ceq hnot3B
        (try c0_hstraight)
        refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
        c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
        have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat nr.a0 = true := by
          have h := if_bool_eq_zero64_false (c0_ceq hm1B); rwa [ha0Eq] at h
        (try c0_hstraight)
        refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
        c0_hfast_nogrp_nobound
        refine cpc_bool_ret_sound hEqvBase fun hm2 => ?_
        dsimp only [Arg.val] at hm2; rw [ha1Eq] at hm2; simp [hnot1, hnot2, hnot3, hm1]; exact hm2

private theorem tseitin_3lit_ite_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    {wfMode : WfMode} {in0Ptr certPtr : Val i64} {opc l0 : Val i32} {l12 : Val i64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes)
    (hl0 : l0.toNat < p.nodes.size + c.nodesX.size)
    (hl1 : (BitVec.setWidth 32 l12).toNat < p.nodes.size + c.nodesX.size)
    (hl2 : (BitVec.setWidth 32 (l12 >>> 32)).toNat < p.nodes.size + c.nodesX.size)
    (hopc16 : opc.toNat < 2 ^ 16)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
        (UInt32.ofBitVec l0) (UInt32.ofBitVec (BitVec.setWidth 32 l12))
        (UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))) = true) →
      Q (r, ()) m) :
    wp3LitAt Γ Q X m (fun _ _ => True) 5
      (cpc_check_tseitin_3lit_body Val Cont (in0Ptr, certPtr, opc, l0, l12, ())) := by
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_3lit_body, wp3LitAt, Op.wp, OpCode.wp, vals]
  -- ITE (`0x004F .. 0x0054`)
  c0_hstraight
  refine wp_jnz_split' (fun hloB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  c0_hstraight
  refine wp_jnz_split' (fun hhiB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
  have hloI : 0x004F ≤ opc.toNat := arg_ule32_true hloB
  have hhiI : opc.toNat ≤ 0x0054 := arg_ule32_true hhiB
  refine wp_join_state (ts := [i32]) (fun f : BitVec 32 => (f, ()))
    (fun f mF => mF = m ∧ FUnwrapInv p c opc l0 StepOp.cnfItePos3.toUInt16 f)
    (fun _ f mF ⟨hmF, hfInv⟩ => ?_)
    (fun JF hJF => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hleB => by
          have hle : opc.toNat ≤ 0x0051 := arg_ule32_true hleB
          (try c0_hstraight)
          refine wp_call_unwrap_not hUnwrap l0.toNat hctx rfl rfl rfl hl0 hm fun fv hfOk => ?_
          c0_hstraight
          exact hJF fv m ⟨rfl, fUnwrapInv_of_le rfl hopc16 hle hfOk⟩)
        (fun hgtB => by
          have hgt : 0x0051 < opc.toNat := arg_ule32_false hgtB
          c0_hstraight
          exact hJF l0 m ⟨rfl, fUnwrapInv_of_gt rfl hctx hl0 hopc16 hgt⟩))
  subst mF
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfNeB => ?_)
  rcases hfInv (of_decide_eq_false
    (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hfNeB; exact hfNeB)) with
    ⟨hfOpt, hfLt, hfNeId⟩
  rcases cpc_rawDagCtx_node_lookup hctx hfLt with ⟨hfBnd, hfD, nr, hnr⟩
  have hnb := nodeRec_bounds_of_rawDagCtx hctx hfD hnr; dsimp only at hnb
  rcases hnb with ⟨_, _, _, _, ha0Eq, ha1Eq, _, hopEq, harEq, _, _, _, _, hpoolB, _, _, _⟩
  rcases raw_op_ar_iff hopEq harEq with ⟨hopArIff, _, _⟩
  let fraw := rawNodeRec in0 cert f.toNat
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr f.toNat hctx.1 rfl rfl rfl hfBnd hm fun _ hmNode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hopIteB => ?_)
  rcases (hopArIff NodeOp.ite.toUInt16 .pooled).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hopIteB; exact hopIteB)) with ⟨harP, hopIte⟩
  (try c0_hstraight); refine wp_ld_nr_a1 hmNode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun ha13B => ?_)
  have ha1_3 : nr.a1 = 3 := UInt32.toBitVec_inj.mp (by
    rw [← ha1Eq]; exact bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at ha13B; exact ha13B))
  have hpoolLe : nr.a0.toNat + 3 ≤ ((⟨p, c⟩ : DagView).poolForNode f.toNat).size := by
    have := (hpoolB harP).1; rw [show nr.a1.toNat = 3 by rw [ha1_3]; rfl] at this; exact this
  let fpool := (⟨p, c⟩ : DagView).poolForNode f.toNat
  have hi0N : (BitVec.setWidth 64 fraw.a0).toNat = nr.a0.toNat := by
    rw [ha0Eq, bv32_setWidth64_toNat]; rfl
  have hi1N := sw64_add_imm_eq 1 ha0Eq (by decide)
  have hi2N := sw64_add_imm_eq 2 ha0Eq (by decide)
  have h0L : nr.a0.toNat < fpool.size := by
    show nr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode f.toNat).size; omega
  have h1L : nr.a0.toNat + 1 < fpool.size := by
    show nr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode f.toNat).size; omega
  have h2L : nr.a0.toNat + 2 < fpool.size := by
    show nr.a0.toNat + 2 < ((⟨p, c⟩ : DagView).poolForNode f.toNat).size; omega
  (try c0_hstraight)
  refine wp_call_pool_base_ctx hPoolBase f.toNat hctx hm rfl rfl rfl ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_rd_pool_at hRd32 hctx hm rfl hi0N h0L ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_rd_pool_at hRd32 hctx hm rfl hi1N h1L ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmNode rfl ?_; (try c0_hstraight)
  refine wp_call_rd_pool_at hRd32 hctx hm rfl hi2N h2L ?_
  let l1U := UInt32.ofBitVec (BitVec.setWidth 32 l12)
  let l2U := UInt32.ofBitVec (BitVec.setWidth 32 (l12 >>> 32))
  let cU := fpool[nr.a0.toNat]'h0L
  let tU := fpool[nr.a0.toNat + 1]'h1L
  let eU := fpool[nr.a0.toNat + 2]'h2L
  have hIteBase : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (if opc == 0x004F#32 then l2U == tU && dagMatchNotB ⟨p, c⟩ l1U.toNat cU
         else if opc == 0x0050#32 then l1U == cU && l2U == eU
         else if opc == 0x0051#32 then l1U == tU && l2U == eU
         else if opc == 0x0052#32 then
           dagMatchNotB ⟨p, c⟩ l1U.toNat cU && dagMatchNotB ⟨p, c⟩ l2U.toNat tU
         else if opc == 0x0053#32 then l1U == cU && dagMatchNotB ⟨p, c⟩ l2U.toNat eU
         else dagMatchNotB ⟨p, c⟩ l1U.toNat tU && dagMatchNotB ⟨p, c⟩ l2U.toNat eU) = true) →
      Q (r, ()) m := by
    intro r hr01 hok
    refine hQ r hr01 fun hr1 => ?_
    rw [dagTseitin3LitB_ite ⟨p, c⟩ _ _ _ hopc16 hloI hhiI]
    dsimp only at hfOpt ⊢; rw [hfOpt]; dsimp only
    rw [show (UInt32.ofBitVec f).toNat = f.toNat from rfl, hnr]; dsimp only
    have hc? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat]? = some cU :=
      Array.getElem?_eq_getElem h0L
    have ht? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat + 1]? = some tU :=
      Array.getElem?_eq_getElem h1L
    have he? : ((⟨p, c⟩ : DagView).poolForNode f.toNat)[nr.a0.toNat + 2]? = some eU :=
      Array.getElem?_eq_getElem h2L
    simp only [hfNeId, harP, hopIte, ha1_3, beq_self_eq_true, Bool.true_and, ↓reduceIte,
      hc?, ht?, he?, u16_opc_beq_iff hopc16]
    exact hok hr1
  c0_hstraight
  refine wp_jnz_split' (fun h1B => ?_) (fun hnot1B => ?_)
  · have h1 : (opc == 0x004F#32) = true := c0_ceq h1B
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl2tB => ?_)
    have hl2t : (l2U == tU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl2tB))
    (try c0_hstraight)
    refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
    c0_hfast_nogrp_nobound
    refine cpc_bool_ret_sound hIteBase fun hmn => ?_
    dsimp only [Arg.val] at hmn; simp [h1, hl2t]; exact hmn
  · have hnot1 : (opc == 0x004F#32) = false := c0_ceq hnot1B
    c0_hstraight
    refine wp_jnz_split' (fun h2B => ?_) (fun hnot2B => ?_)
    · have h2 : (opc == 0x0050#32) = true := c0_ceq h2B
      refine wp_pair_eq_ret hIteBase herr0 fun _ h1ok h0err => ?_
      c0_hstraight
      refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
      c0_hstraight
      refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
      have hu1 : (l1U == cU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he1B))
      have hu2 : (l2U == eU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he2B))
      c0_hstraight; refine h1ok ?_; simp [hnot1, h2, hu1, hu2]
    · have hnot2 : (opc == 0x0050#32) = false := c0_ceq hnot2B
      c0_hstraight
      refine wp_jnz_split' (fun h3B => ?_) (fun hnot3B => ?_)
      · have h3 : (opc == 0x0051#32) = true := c0_ceq h3B
        refine wp_pair_eq_ret hIteBase herr0 fun _ h1ok h0err => ?_
        c0_hstraight
        refine wp_jnz_split' (fun he1B => ?_) (fun _ => by c0_hstraight; exact h0err)
        c0_hstraight
        refine wp_jnz_split' (fun he2B => ?_) (fun _ => by c0_hstraight; exact h0err)
        have hu1 : (l1U == tU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he1B))
        have hu2 : (l2U == eU) = true := beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_eq he2B))
        c0_hstraight; refine h1ok ?_; simp [hnot1, hnot2, h3, hu1, hu2]
      · have hnot3 : (opc == 0x0051#32) = false := c0_ceq hnot3B
        c0_hstraight
        refine wp_jnz_split' (fun h4B => ?_) (fun hnot4B => ?_)
        · have h4 : (opc == 0x0052#32) = true := c0_ceq h4B
          (try c0_hstraight)
          refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
          have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat cU = true :=
            if_bool_eq_zero64_false (c0_ceq hm1B)
          (try c0_hstraight)
          refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
          c0_hfast_nogrp_nobound
          refine cpc_bool_ret_sound hIteBase fun hm2 => ?_
          dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, h4, hm1]; exact hm2
        · have hnot4 : (opc == 0x0052#32) = false := c0_ceq hnot4B
          c0_hstraight
          refine wp_jnz_split' (fun h5B => ?_) (fun hnot5B => ?_)
          · have h5 : (opc == 0x0053#32) = true := c0_ceq h5B
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hl1cB => ?_)
            have hl1c : (l1U == cU) = true :=
              beq_iff_eq.mpr (UInt32.toBitVec_inj.mp (c0_bne_eq hl1cB))
            (try c0_hstraight)
            refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
            c0_hfast_nogrp_nobound
            refine cpc_bool_ret_sound hIteBase fun hm2 => ?_
            dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hnot4, h5, hl1c]; exact hm2
          · have hnot5 : (opc == 0x0053#32) = false := c0_ceq hnot5B
            (try c0_hstraight)
            refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl1 rfl ?_
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hm1B => ?_)
            have hm1 : dagMatchNotB ⟨p, c⟩ l1U.toNat tU = true :=
              if_bool_eq_zero64_false (c0_ceq hm1B)
            (try c0_hstraight)
            refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hl2 rfl ?_
            c0_hfast_nogrp_nobound
            refine cpc_bool_ret_sound hIteBase fun hm2 => ?_
            dsimp only [Arg.val] at hm2; simp [hnot1, hnot2, hnot3, hnot4, hnot5, hm1]; exact hm2

public theorem cpc_check_tseitin_3lit_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec)
    (hBin : Γ.Has "cpc_bin_children" cpcBinChildrenSpec) :
    ∀ xs m Q X, cpcCheckTseitin3LitSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_3lit_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, l0, l12, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hl0, hl1, hl2, hopc16, hm, hQ⟩
  unfold Func.wp cpc_check_tseitin_3lit_body
  c0_hstraight
  refine wp_jnz_split'
    (fun hB => tseitin_3lit_and_neg_wp Γ hMatch hBin hctx hl0 hl1 hl2 (c0_eq hB) hm hQ)
    (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split'
    (fun hB => tseitin_3lit_or_pos_wp Γ hUnwrap hBin hctx hl0 (c0_eq hB) hm hQ)
    (fun _ => ?_)
  c0_hstraight
  refine wp_jnz_split'
    (fun hB => tseitin_3lit_imp_pos_wp Γ hAddr hUnwrap hMatch hctx hl0 hl1 (c0_eq hB) hm hQ)
    (fun _ => ?_)
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => ?_)
    (fun JafterEqv hJ => tseitin_3lit_eqv_wp Γ hAddr hSpack hUnwrap hMatch
      hctx hl0 hl1 hl2 hopc16 hm hQ (hJ () m rfl))
  subst m'
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => by
      subst m'
      exact tseitin_3lit_ite_wp Γ hAddr hPoolBase hRd32 hUnwrap hMatch
        hctx hl0 hl1 hl2 hopc16 hm hQ)
    (fun JafterXor hJ => tseitin_3lit_xor_wp Γ hUnwrap hMatch hBin
      hctx hl0 hl1 hl2 hopc16 hm hQ (hJ () m rfl))

/-! ## 4. `cpc_check_tseitin_nary_wp` -/

public theorem cpc_check_tseitin_nary_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hUnwrap : Γ.Has "cpc_unwrap_not" cpcUnwrapNotSpec)
    (hMatch : Γ.Has "cpc_match_not" cpcMatchNotSpec) :
    ∀ xs m Q X, cpcCheckTseitinNarySpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_nary_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, opc, concl, ⟨⟩⟩ m Q X
    ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, R,
     hctx, hconcl, _, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases cpc_rawDagCtx_node_lookup hctx hconcl with ⟨hcBnd, hcD, cnr, hcnr⟩
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcD hcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0, hca1, _, hcop, hcar, _, _, _, _, hcpoolB, _, _, _⟩
  rcases raw_op_ar_iff hcop hcar with ⟨hcopArIff, _, _⟩
  let craw := rawNodeRec in0 cert concl.toNat
  unfold Func.wp cpc_check_tseitin_nary_body
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr concl.toNat hctx.1 rfl rfl rfl hcBnd hm
    fun _ hmCnode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmCnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcopOkB => ?_)
  rcases (hcopArIff NodeOp.or.toUInt16 .pooled).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcopOkB; exact hcopOkB)) with ⟨hcarP, hcopOr⟩
  (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hclenGe2B => ?_)
  have hclenGe2 : 2 ≤ cnr.a1.toNat := by
    have := bv32_ult_false (by dsimp [Arg.val] at hclenGe2B; exact hclenGe2B)
    rwa [hca1] at this
  rcases hcpoolB hcarP with ⟨hcpoolLe, hdtU | ⟨_, _, hcChildLt⟩⟩
  · exfalso; have h := hdtU.1; rw [hcopOr] at h; cases h
  let cpool := (⟨p, c⟩ : DagView).poolForNode concl.toNat
  (try c0_hstraight)
  refine wp_call_pool_base_ctx hPoolBase concl.toNat hctx hm rfl rfl rfl ?_
  (try c0_hstraight); refine wp_ld_nr_a0 hmCnode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; (try c0_hstraight)
  have hcpo0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
    rw [hca0, bv32_setWidth64_toNat]; rfl
  have h0LtCpool : cnr.a0.toNat < cpool.size := by
    show cnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size; omega
  refine wp_call_rd_pool_at hRd32 hctx hm rfl hcpo0N h0LtCpool ?_
  let l0U := cpool[cnr.a0.toNat]'h0LtCpool
  have hl0LtNodes : l0U.toNat < p.nodes.size + c.nodesX.size := by
    have h0' : cnr.a0.toNat + 0 < cpool.size := by omega
    have h1 := hcChildLt 0 (by omega) h0'
    have hEq : cpool[cnr.a0.toNat + 0]'h0' = l0U := by congr 1
    rw [hEq] at h1; exact Nat.lt_trans h1 hconcl
  have hl0At : cpool[cnr.a0.toNat]? = some l0U := Array.getElem?_eq_getElem h0LtCpool
  c0_hstraight
  refine wp_jnz_split' (fun hopcAndB => ?_) (fun _ => ?_)
  · have hopcAnd : opc = 0x0041#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopcAndB; exact hopcAndB)
    have hopcU16 : UInt16.ofNat opc.toNat = StepOp.cnfAndNeg.toUInt16 := by rw [hopcAnd]; rfl
    rcases cpc_rawDagCtx_node_lookup hctx hl0LtNodes with ⟨hl0Bnd, hl0D, anr, hanr⟩
    have hanb := nodeRec_bounds_of_rawDagCtx hctx hl0D hanr; dsimp only at hanb
    rcases hanb with ⟨_, _, _, _, haa0, haa1, _, haop, haar, _, _, _, _, hapoolB, _, _, _⟩
    rcases raw_op_ar_iff haop haar with ⟨haopArIff, _, _⟩
    let araw := rawNodeRec in0 cert l0U.toNat
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr l0U.toNat hctx.1 rfl rfl rfl hl0Bnd hm
      fun _ hmAnode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun haopOkB => ?_)
    rcases (haopArIff NodeOp.and.toUInt16 .pooled).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at haopOkB; exact haopOkB)) with ⟨haarP, haopAnd⟩
    have hapoolLe : anr.a0.toNat + anr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode l0U.toNat).size := (hapoolB haarP).1
    (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hlenEqB => ?_)
    have hclenEq : cnr.a1.toNat = anr.a1.toNat + 1 := by
      have h1 : BitVec.setWidth 64 craw.a1 = BitVec.setWidth 64 araw.a1 + 1#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlenEqB; exact hlenEqB)
      have htn := congrArg BitVec.toNat h1
      have haLt32 : anr.a1.toBitVec.toNat < 4294967296 := anr.a1.toBitVec.isLt
      rw [hca1, haa1, bv32_setWidth64_toNat, BitVec.toNat_add, bv32_setWidth64_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show anr.a1.toBitVec.toNat + 1 < 2 ^ 64 by
          show _ < 18446744073709551616; omega)] at htn
      exact htn
    (try c0_hstraight)
    refine wp_call_pool_base_ctx hPoolBase l0U.toNat hctx hm rfl rfl rfl ?_
    let apool := (⟨p, c⟩ : DagView).poolForNode l0U.toNat
    refine wp_loop_inv (ts := [i32])
      (fun (k, ()) mL => mL = m ∧ k.toNat ≤ anr.a1.toNat ∧
        ∀ j < k.toNat,
          (match apool[anr.a0.toNat + j]?, cpool[cnr.a0.toNat + 1 + j]? with
           | some pk, some lk => dagMatchNotB ⟨p, c⟩ lk.toNat pk
           | _, _ => false) = true)
      (fun (k, ()) _ => anr.a1.toNat - k.toNat)
      (fun JL hJL => by
        c0_hfast_nogrp_nobound
        exact hJL (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
      (fun _ (k, ()) mL ⟨hmL, hkLe, hprev⟩ ih => ?_)
    subst mL
    (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => by
      have hkGe : anr.a1.toNat ≤ k.toNat := by
        have := bv32_ult_false (by dsimp [Arg.val] at hkGeB; exact hkGeB)
        rwa [haa1] at this
      have hkEq : k.toNat = anr.a1.toNat := by omega
      c0_hfast_nogrp_nobound
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold dagTseitinNaryB; rw [hcnr, hopcU16]; dsimp only
      dsimp only [apool, cpool] at hprev hl0At
      have hbadC : (cnr.ar != .pooled || cnr.op != NodeOp.or.toUInt16 ||
          decide (cnr.a1.toNat < 2)) = false := by
        rw [hcarP, hcopOr, decide_eq_false (by omega)]; rfl
      have hbadA : (anr.ar != .pooled || anr.op != NodeOp.and.toUInt16 ||
          cnr.a1.toNat != anr.a1.toNat + 1) = false := by
        rw [haarP, haopAnd, hclenEq]; simp [bne]
      rw [ite_eq_right (by rw [hbadC]; decide), hl0At]; dsimp only
      rw [ite_eq_left (by decide), hanr]; dsimp only
      rw [ite_eq_right (by rw [hbadA]; decide)]
      exact List.all_eq_true.mpr fun j hj => hprev j (hkEq ▸ List.mem_range.mp hj))
    have hkLt : k.toNat < anr.a1.toNat := by
      have := bv32_ult_true (by dsimp [Arg.val] at hkLtB; exact hkLtB); rwa [haa1] at this
    (try c0_hstraight); refine wp_ld_nr_a0 hmAnode rfl ?_; (try c0_hstraight)
    have haIdxLt : anr.a0.toNat + k.toNat < apool.size := by
      show anr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode l0U.toNat).size; omega
    refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add_u32_eq haa0) haIdxLt ?_
    (try c0_hstraight)
    have hcIdxLt : cnr.a0.toNat + 1 + k.toNat < cpool.size := by
      show cnr.a0.toNat + 1 + k.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size; omega
    refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add1_add_u32_eq hca0) hcIdxLt ?_
    let pk := apool[anr.a0.toNat + k.toNat]'haIdxLt
    let lk := cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt
    have hlkLtNodes : lk.toNat < p.nodes.size + c.nodesX.size := by
      have hidxEq : cnr.a0.toNat + (1 + k.toNat) = cnr.a0.toNat + 1 + k.toNat := by omega
      have hlt' : cnr.a0.toNat + (1 + k.toNat) < cpool.size := by rw [hidxEq]; exact hcIdxLt
      have hltC := hcChildLt (1 + k.toNat) (by omega) hlt'
      have hEqElem : cpool[cnr.a0.toNat + (1 + k.toNat)]'hlt' = lk := by congr 1
      rw [hEqElem] at hltC; exact Nat.lt_trans hltC hconcl
    (try c0_hstraight)
    refine wp_call_match_not_ctx hMatch hctx hm rfl rfl hlkLtNodes rfl ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hmnOkB => ?_)
    have hmnOk : dagMatchNotB ⟨p, c⟩ lk.toNat pk = true :=
      if_bool_eq_zero64_false (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hmnOkB; exact hmnOkB)
    have ha1Lt32 : anr.a1.toNat < 4294967296 := anr.a1.toBitVec.isLt
    have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
      change (k + 1#32).toNat = k.toNat + 1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k.toNat + 1 < 2 ^ 32 by show _ < 4294967296; omega)]
    c0_hstraight
    refine ih (k + (1 : Val i32), ()) m (by dsimp only; rw [hk1]; omega)
      ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
    rw [hk1] at hj
    by_cases hjk : j = k.toNat
    · subst hjk
      rw [Array.getElem?_eq_getElem haIdxLt, Array.getElem?_eq_getElem hcIdxLt]
      exact hmnOk
    · exact hprev j (by omega)
  · c0_hstraight
    refine wp_jnz_split' (fun hopcOrB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hopcOr : opc = 0x0042#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopcOrB; exact hopcOrB)
    have hopcU16 : UInt16.ofNat opc.toNat = StepOp.cnfOrPos.toUInt16 := by rw [hopcOr]; rfl
    (try c0_hstraight)
    refine wp_call_unwrap_not hUnwrap l0U.toNat hctx rfl rfl rfl hl0LtNodes hm fun oBv hoOk => ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hoNeB => ?_)
    rcases hoOk (of_decide_eq_false
      (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hoNeB; exact hoNeB)) with
      ⟨huL0, _, hoLtNodes, hoNeId⟩
    rcases cpc_rawDagCtx_node_lookup hctx hoLtNodes with ⟨hoBnd, hoD, onr, honr⟩
    have honb := nodeRec_bounds_of_rawDagCtx hctx hoD honr; dsimp only at honb
    rcases honb with ⟨_, _, _, _, hoa0, hoa1, _, hoop, hoar, _, _, _, _, hopoolB, _, _, _⟩
    rcases raw_op_ar_iff hoop hoar with ⟨hoopArIff, _, _⟩
    let oraw := rawNodeRec in0 cert oBv.toNat
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr oBv.toNat hctx.1 rfl rfl rfl hoBnd hm
      fun _ hmOnode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmOnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hoopOkB => ?_)
    rcases (hoopArIff NodeOp.or.toUInt16 .pooled).mp
      (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hoopOkB; exact hoopOkB)) with ⟨hoarP, hoopOr⟩
    have hopoolLe : onr.a0.toNat + onr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode oBv.toNat).size := (hopoolB hoarP).1
    (try c0_hstraight); refine wp_ld_nr_a1 hmOnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hlenEqB => ?_)
    have hclenEq : cnr.a1.toNat = onr.a1.toNat + 1 := by
      have h1 : BitVec.setWidth 64 craw.a1 = BitVec.setWidth 64 oraw.a1 + 1#64 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hlenEqB; exact hlenEqB)
      have htn := congrArg BitVec.toNat h1
      have hoLt32 : onr.a1.toBitVec.toNat < 4294967296 := onr.a1.toBitVec.isLt
      rw [hca1, hoa1, bv32_setWidth64_toNat, BitVec.toNat_add, bv32_setWidth64_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show onr.a1.toBitVec.toNat + 1 < 2 ^ 64 by
          show _ < 18446744073709551616; omega)] at htn
      exact htn
    (try c0_hstraight)
    refine wp_call_pool_base_ctx hPoolBase oBv.toNat hctx hm rfl rfl rfl ?_
    let opool := (⟨p, c⟩ : DagView).poolForNode oBv.toNat
    refine wp_loop_inv (ts := [i32])
      (fun (k, ()) mL => mL = m ∧ k.toNat ≤ onr.a1.toNat ∧
        ∀ j < k.toNat,
          (match opool[onr.a0.toNat + j]?, cpool[cnr.a0.toNat + 1 + j]? with
           | some pk, some lk => lk == pk
           | _, _ => false) = true)
      (fun (k, ()) _ => onr.a1.toNat - k.toNat)
      (fun JL hJL => by
        c0_hfast_nogrp_nobound
        exact hJL (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
      (fun _ (k, ()) mL ⟨hmL, hkLe, hprev⟩ ih => ?_)
    subst mL
    (try c0_hstraight); refine wp_ld_nr_a1 hmOnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hkLtB => ?_) (fun hkGeB => by
      have hkGe : onr.a1.toNat ≤ k.toNat := by
        have := bv32_ult_false (by dsimp [Arg.val] at hkGeB; exact hkGeB); rwa [hoa1] at this
      have hkEq : k.toNat = onr.a1.toNat := by omega
      c0_hfast_nogrp_nobound
      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
      unfold dagTseitinNaryB; rw [hcnr, hopcU16]; dsimp only
      dsimp only [opool, cpool] at hprev hl0At
      have hbadC : (cnr.ar != .pooled || cnr.op != NodeOp.or.toUInt16 ||
          decide (cnr.a1.toNat < 2)) = false := by
        rw [hcarP, hcopOr, decide_eq_false (by omega)]; rfl
      have hbadO : (onr.ar != .pooled || onr.op != NodeOp.or.toUInt16 ||
          cnr.a1.toNat != onr.a1.toNat + 1) = false := by
        rw [hoarP, hoopOr, hclenEq]; simp [bne]
      rw [ite_eq_right (by rw [hbadC]; decide), hl0At]; dsimp only
      rw [ite_eq_right (by decide), ite_eq_left (by decide), huL0]; dsimp only
      rw [hoNeId, Bool.true_and, show (UInt32.ofBitVec oBv).toNat = oBv.toNat from rfl, honr]
      dsimp only; rw [ite_eq_right (by rw [hbadO]; decide)]
      exact List.all_eq_true.mpr fun j hj => hprev j (hkEq ▸ List.mem_range.mp hj))
    have hkLt : k.toNat < onr.a1.toNat := by
      have := bv32_ult_true (by dsimp [Arg.val] at hkLtB; exact hkLtB); rwa [hoa1] at this
    (try c0_hstraight); refine wp_ld_nr_a0 hmOnode rfl ?_; (try c0_hstraight)
    have hoIdxLt : onr.a0.toNat + k.toNat < opool.size := by
      show onr.a0.toNat + k.toNat < ((⟨p, c⟩ : DagView).poolForNode oBv.toNat).size; omega
    refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add_u32_eq hoa0) hoIdxLt ?_
    (try c0_hstraight)
    have hcIdxLt : cnr.a0.toNat + 1 + k.toNat < cpool.size := by
      show cnr.a0.toNat + 1 + k.toNat < ((⟨p, c⟩ : DagView).poolForNode concl.toNat).size; omega
    refine wp_call_rd_pool_at hRd32 hctx hm rfl (sw64_add1_add_u32_eq hca0) hcIdxLt ?_
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun heqPkB => ?_)
    have heqPkU : ((cpool[cnr.a0.toNat + 1 + k.toNat]'hcIdxLt) ==
        (opool[onr.a0.toNat + k.toNat]'hoIdxLt)) = true :=
      beq_iff_eq.mpr (UInt32.toBitVec_inj.mp
        (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heqPkB; exact heqPkB)))
    have ho1Lt32 : onr.a1.toNat < 4294967296 := onr.a1.toBitVec.isLt
    have hk1 : (k + (1 : Val i32)).toNat = k.toNat + 1 := by
      change (k + 1#32).toNat = k.toNat + 1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show k.toNat + 1 < 2 ^ 32 by show _ < 4294967296; omega)]
    c0_hstraight
    refine ih (k + (1 : Val i32), ()) m (by dsimp only; rw [hk1]; omega)
      ⟨rfl, by rw [hk1]; omega, fun j hj => ?_⟩
    rw [hk1] at hj
    by_cases hjk : j = k.toNat
    · subst hjk
      rw [Array.getElem?_eq_getElem hoIdxLt, Array.getElem?_eq_getElem hcIdxLt]
      exact heqPkU
    · exact hprev j (by omega)

/-! ## 5. `cpc_check_tseitin_wp` -/

private theorem wp_call_step_rd_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {m : Mem 64} (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    {aBase aIdx : Arg Val i64} {k : Tup Val [i32] → Expr Val Cont rs}
    {certPtr : BitVec 64} {cert : List UInt8} (stepOff idx : Nat) {R : Mem 64 → Prop}
    (hm : (bytes certPtr cert ⋆ R) m)
    (hstep4 : stepOff % 4 = 0)
    (hsub : aBase.val = certPtr + BitVec.ofNat 64 stepOff)
    (haIdx : aIdx.val.toNat = idx)
    (hfit : certPtr.toNat + cert.length < 2 ^ 64)
    (hbnd : stepOff + 4 * (idx + 1) ≤ cert.length)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + idx)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) "cpc_rd_u32" (aBase, aIdx, ()) k) m := by
  apply wp_call_of_spec; dsimp only [vals]
  refine hRd32 _ m _ X ⟨certPtr, cert, stepOff / 4, R,
    by rw [hsub]; congr 1; congr 1; omega, hfit, by rw [haIdx]; omega, hm, ?_⟩
  change wp Γ Q X (k (BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + aIdx.val.toNat)), ())) m
  rwa [haIdx]

private theorem array_toList_len1 {α : Type} {a : Array α} (h1 : a.size = 1) :
    a.toList = [a[0]'(by omega)] := by
  cases h : a.toList with
  | nil => have := congrArg List.length h; simp [h1] at this
  | cons x xs =>
    have hlen := congrArg List.length h
    simp only [Array.length_toList, h1, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    have h0 : a.toList[0]? = some x := by rw [h]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h0
    rw [Option.some.inj h0]

private theorem args_toList_len2 {s : StepRec} (h2 : s.args.size = 2) :
    s.args.toList = [s.args[0]'(by omega), s.args[1]'(by omega)] := by
  rcases h : s.args.toList with _ | ⟨x, _ | ⟨y, xs⟩⟩
  · have := congrArg List.length h; simp [h2] at this
  · have := congrArg List.length h; simp [h2] at this
  · have hlen := congrArg List.length h
    simp only [Array.length_toList, h2, List.length_cons] at hlen
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    have h0 : s.args.toList[0]? = some x := by rw [h]; rfl
    have h1 : s.args.toList[1]? = some y := by rw [h]; rfl
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h0
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at h1
    rw [Option.some.inj h0, Option.some.inj h1]

private def wpTseitinBranch (Γ : Env) (Q : Post [i64]) (X : XPost) (m : Mem 64)
    (clausal : Bool) :
    List (BitVec 64) → List (BitVec 32) → Expr Val Cont [i64] → Prop
  | v64s, v32s, .let_ op k => op.wp fun r => wpTseitinBranch Γ Q X m clausal v64s v32s (k r)
  | v :: v64s, v32s, .load (.bits 64) _ k => wpTseitinBranch Γ Q X m clausal v64s v32s (k v)
  | v64s, v :: v32s, .load (.bits 32) _ k => wpTseitinBranch Γ Q X m clausal v64s v32s (k v)
  | v64s, v32s, .jnz _ _ f => wpTseitinBranch Γ Q X m clausal v64s v32s f
  | _, _, .group (sig := [[]]) bs entry =>
    let J0 : Cont [] := fun _ _ => True
    if clausal then
      match bs (J0, ()) with | .cons b0 _ => wp Γ Q X (b0 ()) m
    else
      let rec peelFast : Expr Val Cont [i64] → Prop
        | .let_ op k => op.wp fun r => peelFast (k r)
        | .jnz _ t _ => peelFast t
        | .group (sig := [[]]) bs1 _ =>
          match bs1 (J0, ()) with | .cons b1 _ => wp Γ Q X (b1 ()) m
        | e => wp Γ Q X e m
      peelFast (entry (J0, ()))
  | _, _, e => wp Γ Q X e m

private theorem tseitin_fast_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    {workPtr stepBase pos : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    (hstepBase : stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff)
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hfast : s.header.opc = StepOp.cnfAndPos.toUInt16 ∧ s.header.nPrem = 1 ∧
      (s.header.nArg = 1 ∨ s.header.nArg = 2))
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawTseitinStepOk p c s premTerms) → Q (r, ()) m) :
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)
    wpTseitinBranch Γ Q X m false [in0Ptr, certPtr]
      [sh.opc_flags, sh.concl, sh.n_prem, sh.n_arg]
      (cpc_check_tseitin_body Val Cont (workPtr, stepBase, pos, ())) := by
  dsimp only
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, _, _, _, hstFactOff, _, _, hfactCapGe,
     hstep4, _, hnextEnd, hhdrMatch, hsPremSz, hsArgSz, hpremAt, hargAt⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨_, _, _, hconclW, _, hnArgW⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, hfactBnd, _, _, _, _, _, hprems⟩
  have hinv := rawDagCtx_inv hctx
  have hnP : p.nodes.size = p.header.nNodes.toNat := hinv.2.2.2.2.2.2.1
  have hnC : c.nodesX.size = c.header.nNodesX.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m := sep_cast hm (by ac_rfl)
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  let factBase := workPtr + BitVec.ofNat 64 wl.factOff
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  rcases cpcWork_focus_fact hm with ⟨_, hmFact⟩
  have hopcLo : 0x0040 ≤ s.header.opc.toNat := by rw [hfast.1]; decide
  have hopcHi : s.header.opc.toNat ≤ 0x0054 := by rw [hfast.1]; decide
  have hshNa12 : sh.n_arg = 1#32 ∨ sh.n_arg = 2#32 := by
    rcases hfast.2.2 with h1 | h2
    · rw [hnArgW] at h1; exact Or.inl (congrArg UInt32.toBitVec h1)
    · rw [hnArgW] at h2; exact Or.inr (congrArg UInt32.toBitVec h2)
  have hpremsSz1 : s.prems.size = 1 := by rw [hsPremSz, hfast.2.1]; rfl
  have hnPrem1 : s.header.nPrem.toNat = 1 := by rw [hfast.2.1]; rfl
  rcases rawResolvePrems?_one_of_active hpremsSz1 hfactCapGe hfactBnd hprems with
    ⟨hpfLtF, _, haTidLtHdr, hptEq⟩
  have h0Prem : 0 < s.prems.size := by omega
  have haTidLtNodes : (ws.fact[(s.prems[0]'h0Prem).toNat]'hpfLtF).toNat <
      p.nodes.size + c.nodesX.size := by rw [hnP, hnC]; exact haTidLtHdr
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_body, wpTseitinBranch, wpTseitinBranch.peelFast,
     Op.wp, OpCode.wp, vals, Bool.false_eq_true, ↓reduceIte]
  (try c0_hstraight)
  refine wp_load_state_u64 48 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_fact_off ?_
  rw [hstFactOff]
  (try c0_hstraight)
  refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 4) hmCertOnly hstep4 hstepBase
    (by dsimp [Arg.val]; show (pos.toNat + 4) % 18446744073709551616 = pos.toNat + 4; omega)
    hcertFit (by dsimp [stepOff] at *; omega) ?_
  let prem0W := u32AtBytes cert (stepOff / 4 + (pos.toNat + 4))
  have hprem0Eq : prem0W = (s.prems[0]'h0Prem).toNat := by
    rw [hpremAt 0 h0Prem, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    dsimp [prem0W]; congr 1
  have hprem0BvN : (BitVec.ofNat 32 prem0W).toNat = prem0W := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
  have hprem0LtF : prem0W < ws.fact.length := by rw [hprem0Eq]; exact hpfLtF
  have hfactAddr :
      (workPtr + BitVec.ofNat 64 wl.factOff) +
        (BitVec.setWidth 64 (BitVec.ofNat 32 prem0W)) * (4 : Val i64) =
      factBase + BitVec.ofNat 64 (4 * prem0W) := by
    dsimp only [factBase]; congr 1
    have hpLt32 : prem0W < 4294967296 := u32AtBytes_lt _ _
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (BitVec.ofNat 32 prem0W) * 4#64).toNat = _
    rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hprem0BvN, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show prem0W * 4 % 18446744073709551616 = 4 * prem0W % 18446744073709551616; omega
  (try c0_hstraight)
  refine wp_load_array32 hmFact hfactAddr hprem0LtF ?_
  let aBv := ws.fact[prem0W]'hprem0LtF
  let aTid := UInt32.ofBitVec aBv
  have haBvEq : aBv = ws.fact[(s.prems[0]'h0Prem).toNat]'hpfLtF := by dsimp [aBv]; congr 1
  have hptA : premTerms = [aTid] := by rw [hptEq, ← haBvEq]
  have haBvLtNodes : aBv.toNat < p.nodes.size + c.nodesX.size := by rw [haBvEq]; exact haTidLtNodes
  refine wp_join_state (ts := [i32]) (fun cIdx : BitVec 32 => (cIdx, ()))
    (fun cIdx mC => mC = m ∧
      (s.args.toList = [UInt32.ofNat cIdx.toNat] ∨
       s.args.toList = [aTid, UInt32.ofNat cIdx.toNat]))
    (fun _ cIdx mC ⟨hmC, hargsOk⟩ => ?_)
    (fun JC hJC => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hna1B => by
          have hna1 : sh.n_arg = 1#32 := c0_eq hna1B
          have hargs1 : s.args.size = 1 := by rw [hsArgSz, hnArgW, hna1]; rfl
          (try c0_hstraight)
          refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 5) hmCertOnly hstep4 hstepBase
            (by dsimp [Arg.val]; show (pos.toNat + 5) % 18446744073709551616 = pos.toNat + 5; omega)
            hcertFit (by dsimp [stepOff] at *; omega) ?_
          let w5 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 5))
          have hw5N : (BitVec.ofNat 32 w5).toNat = w5 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
          have ha0W : s.args[0]'(by omega) = UInt32.ofNat (BitVec.ofNat 32 w5).toNat := by
            rw [hw5N, hargAt 0 (by omega)]; dsimp only [w5, stepOff]; congr 2; omega
          c0_hstraight
          exact hJC _ m ⟨rfl, Or.inl (by rw [array_toList_len1 hargs1, ha0W])⟩)
        (fun hnaNe1B => by
          have hna2 : sh.n_arg = 2#32 := hshNa12.resolve_left (c0_ne hnaNe1B)
          have hargs2 : s.args.size = 2 := by rw [hsArgSz, hnArgW, hna2]; rfl
          (try c0_hstraight)
          refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 5) hmCertOnly hstep4 hstepBase
            (by dsimp [Arg.val]; show (pos.toNat + 5) % 18446744073709551616 = pos.toNat + 5; omega)
            hcertFit (by dsimp [stepOff] at *; omega) ?_
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
            (fun hargEqB => ?_)
          let w5 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 5))
          have hw5Eq : BitVec.ofNat 32 w5 = aBv := c0_bne_eq hargEqB
          have ha0W : s.args[0]'(by omega) = aTid := by
            rw [hargAt 0 (by omega)]
            have hidx : stepOff / 4 + pos.toNat + 4 + s.header.nPrem.toNat + 0 =
                stepOff / 4 + (pos.toNat + 5) := by omega
            rw [hidx]; dsimp [aTid]; rw [← hw5Eq]
            apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
            change (UInt32.ofNat w5).toNat = (BitVec.ofNat 32 w5).toNat
            rw [UInt32.toNat_ofNat', BitVec.toNat_ofNat]
          (try c0_hstraight)
          refine wp_call_step_rd_u32 hRd32 stepOff (pos.toNat + 6) hmCertOnly hstep4 hstepBase
            (by dsimp [Arg.val]; show (pos.toNat + 6) % 18446744073709551616 = pos.toNat + 6; omega)
            hcertFit (by dsimp [stepOff] at *; omega) ?_
          let w6 := u32AtBytes cert (stepOff / 4 + (pos.toNat + 6))
          have hw6N : (BitVec.ofNat 32 w6).toNat = w6 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
          have ha1W : s.args[1]'(by omega) = UInt32.ofNat (BitVec.ofNat 32 w6).toNat := by
            rw [hw6N, hargAt 1 (by omega)]; dsimp only [w6, stepOff]; congr 2; omega
          c0_hstraight
          exact hJC _ m ⟨rfl, Or.inr (by rw [args_toList_len2 hargs2, ha0W, ha1W])⟩))
  subst mC
  rcases cpc_rawDagCtx_node_lookup hctx haBvLtNodes with ⟨haBnd, haD, anr, hanr⟩
  have hanb := nodeRec_bounds_of_rawDagCtx hctx haD hanr; dsimp only at hanb
  rcases hanb with ⟨_, _, _, _, haa0, haa1, _, haop, haar, _, _, _, _, hapoolB, _, _, _⟩
  rcases raw_op_ar_iff haop haar with ⟨_, haopWant, haar2Iff, haar3Iff⟩
  let araw := rawNodeRec in0 cert aBv.toNat
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr aBv.toNat hctx.1 rfl rfl rfl haBnd hmDag
    fun _ hmAnode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmAnode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmAnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun haopAndB => ?_)
  have haopAnd : anr.op = NodeOp.and.toUInt16 := (haopWant 0x0009#32 (by decide)).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at haopAndB; exact haopAndB))
  c0_hstraight
  refine wp_jnz_split' (fun haar2B => ?_) (fun _ => ?_)
  · have haar2 : anr.ar = .inline2 := haar2Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at haar2B; exact haar2B))
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcLt2B => ?_)
    have hcLt2 : cIdx.toNat < 2 := arg_ule32_false hcLt2B
    refine wp_join_state (ts := [i32]) (fun ch : BitVec 32 => (ch, ()))
      (fun ch mCh => mCh = m ∧ ch = (if cIdx.toNat = 0 then anr.a0 else anr.a1).toBitVec)
      (fun _ ch mCh ⟨hmCh, hchEq⟩ => by
        subst mCh
        refine wp_ret_ternary fun _ hJT => ?_
        c0_hstraight
        refine wp_jnz_split'
          (fun hchConclB => by
            have hchConcl : (if cIdx.toNat = 0 then anr.a0 else anr.a1) = s.header.concl := by
              have h1 : ch = sh.concl :=
                of_decide_eq_true
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hchConclB; exact hchConclB)
              rw [hchEq] at h1; rw [hconclW]; exact UInt32.toBitVec_inj.mp h1
            c0_hstraight
            refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ⟨hopcLo, hopcHi, Or.inl ⟨hfast.1,
              aTid, cIdx.toNat, hptA, hargsOk, ?_⟩⟩)
            change match (⟨p, c⟩ : DagView).nodeRec? aBv.toNat with
              | some anr => _
              | none => False
            rw [hanr]; exact ⟨haopAnd, Or.inl ⟨haar2, hcLt2, hchConcl⟩⟩)
          (fun _ => by c0_hstraight; exact hJT 0#64 herr0))
      (fun JCh hJCh => by
        c0_hstraight
        refine wp_jnz_split'
          (fun hc0B => by
            have hc0 : cIdx.toNat = 0 := by
              have h1 : cIdx = 0#32 :=
                of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hc0B; exact hc0B)
              rw [h1]; rfl
            (try c0_hstraight); refine wp_ld_nr_a0 hmAnode rfl ?_; c0_hstraight
            exact hJCh _ m ⟨rfl, by simp [hc0, haa0]⟩)
          (fun hcNe0B => by
            have hcNe0 : cIdx.toNat ≠ 0 := fun h0 =>
              (of_decide_eq_false
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcNe0B; exact hcNe0B))
                (BitVec.eq_of_toNat_eq h0)
            (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
            exact hJCh _ m ⟨rfl, by simp [hcNe0, haa1]⟩))
  · c0_hstraight
    refine wp_jnz_split' (fun haar3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have haar3 : anr.ar = .pooled := haar3Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at haar3B; exact haar3B))
    have hapoolLe : anr.a0.toNat + anr.a1.toNat ≤
        ((⟨p, c⟩ : DagView).poolForNode aBv.toNat).size := (hapoolB haar3).1
    (try c0_hstraight); refine wp_ld_nr_a1 hmAnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcLtA1B => ?_)
    have hcLtA1 : cIdx.toNat < anr.a1.toNat := by
      have := arg_ule32_false hcLtA1B; rwa [haa1] at this
    (try c0_hstraight)
    refine wp_call_pool_base_ctx hPoolBase aBv.toNat hctx hmDag rfl rfl rfl ?_
    refine wp_ret_ternary fun _ hJT => ?_
    (try c0_hstraight); refine wp_ld_nr_a0 hmAnode rfl ?_; (try c0_hstraight)
    let apool := (⟨p, c⟩ : DagView).poolForNode aBv.toNat
    have haIdxLt : anr.a0.toNat + cIdx.toNat < apool.size := by
      show anr.a0.toNat + cIdx.toNat < ((⟨p, c⟩ : DagView).poolForNode aBv.toNat).size; omega
    refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_u32_eq haa0) haIdxLt ?_
    c0_hstraight
    refine wp_jnz_split'
      (fun hchConclB => by
        have hchConcl : apool[anr.a0.toNat + cIdx.toNat]'haIdxLt = s.header.concl := by
          have h1 : (apool[anr.a0.toNat + cIdx.toNat]'haIdxLt).toBitVec = sh.concl :=
            of_decide_eq_true
              (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hchConclB; exact hchConclB)
          rw [hconclW]; exact UInt32.toBitVec_inj.mp h1
        c0_hstraight
        refine hJT 1#64 (hQ 1#64 (Or.inr rfl) fun _ => ⟨hopcLo, hopcHi, Or.inl ⟨hfast.1,
          aTid, cIdx.toNat, hptA, hargsOk, ?_⟩⟩)
        change match (⟨p, c⟩ : DagView).nodeRec? aBv.toNat with
          | some anr => _
          | none => False
        rw [hanr]
        refine ⟨haopAnd, Or.inr ⟨haar3, hcLtA1, ?_⟩⟩
        change apool[anr.a0.toNat + cIdx.toNat]? = some s.header.concl
        rw [Array.getElem?_eq_getElem haIdxLt, hchConcl])
      (fun _ => by c0_hstraight; exact hJT 0#64 herr0)

private theorem tseitin_clausal_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (h2Lit : Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    (hNary : Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec)
    {workPtr stepBase pos : Val i64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {wfMode : WfMode} {in0Ptr in0Len certPtr certLen workLen : BitVec 64}
    {in0 cert : List UInt8} {p : Prob} {rom : List UInt8} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo} {stepIdx : Nat}
    {ws : CpcWork} {s : StepRec} {premTerms : List TermId} {F : Mem 64 → Prop}
    (hact : RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
      in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms)
    (hopcLo : 0x0040 ≤ s.header.opc.toNat) (hopcHi : s.header.opc.toNat ≤ 0x0054)
    (hm : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      CpcWork.At workPtr (computeWorkLayout p.header.nNodes.toNat c.header)
        (workLen.toNat - (computeWorkLayout p.header.nNodes.toNat c.header).scratchOff) ws ⋆ F) m)
    (hQ : ∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → RawTseitinStepOk p c s premTerms) → Q (r, ()) m) :
    let sh := stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)
    wpTseitinBranch Γ Q X m true [in0Ptr, certPtr]
      [sh.opc_flags, sh.concl, sh.n_prem, sh.n_arg]
      (cpc_check_tseitin_body Val Cont (workPtr, stepBase, pos, ())) := by
  dsimp only
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhdrMatch, _, _, _, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨hopcU16, hopcNat, _, hconclW, _, _⟩
  rcases hact with ⟨hctx, _, _, _, _, _, _, _, _, _, _, _, hconclLtHdr, _⟩
  have hinv := rawDagCtx_inv hctx
  have hnP : p.nodes.size = p.header.nNodes.toNat := hinv.2.2.2.2.2.2.1
  have hnC : c.nodesX.size = c.header.nNodesX.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmDag : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
      (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hopc16 : (sh.opc_flags &&& (65535 : BitVec 32)).toNat < 2 ^ 16 := by
    change (sh.opc_flags &&& 0xFFFF#32).toNat < 2 ^ 16; rw [← hopcNat]; omega
  have hopcW' : UInt16.ofNat (lift2 (fun {n} x1 x2 => x1 &&& x2) (fun x1 x2 => x1 && x2)
      (Ty.bits 32) (stepHdrAt cert (c.header.layout.stepOff + 4 * pos.toNat)).opc_flags
      (65535 : Val i32)).toNat = s.header.opc :=
    hopcU16.symm
  have hconclLtNodes : sh.concl.toNat < p.nodes.size + c.nodesX.size := by
    rw [hnP, hnC]; rw [hconclW] at hconclLtHdr; exact hconclLtHdr
  dsimp (config := { zeta := false }) only
    [cpc_check_tseitin_body, wpTseitinBranch, Op.wp, OpCode.wp, vals, lift2, Arg.val, i32,
     ↓reduceIte]
  rcases cpc_rawDagCtx_node_lookup hctx hconclLtNodes with ⟨hcBnd, hcD, cnr, hcnr⟩
  have hcnb := nodeRec_bounds_of_rawDagCtx hctx hcD hcnr; dsimp only at hcnb
  rcases hcnb with ⟨_, _, _, _, hca0, hca1, _, hcop, hcar, _, _, _, hcin2B, hcpoolB, _, _, _⟩
  rcases raw_op_ar_iff hcop hcar with ⟨_, hcopWant, hcar2Iff, hcar3Iff⟩
  let craw := rawNodeRec in0 cert sh.concl.toNat
  have hcnrAt : (⟨p, c⟩ : DagView).nodeRec? s.header.concl.toNat = some cnr := by rwa [hconclW]
  (try c0_hstraight)
  refine wp_call_node_addr_focus hAddr sh.concl.toNat hctx.1 rfl rfl rfl hcBnd hmDag
    fun _ hmCnode => ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmCnode rfl ?_
  (try c0_hstraight); refine wp_ld_nr_opar hmCnode rfl ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hcopOrB => ?_)
  have hcopOr : cnr.op = NodeOp.or.toUInt16 := (hcopWant 0x000A#32 (by decide)).mp
    (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hcopOrB; exact hcopOrB))
  c0_hstraight
  refine wp_jnz_split' (fun hcar2B => ?_) (fun _ => ?_)
  · have hcar2 : cnr.ar = .inline2 := hcar2Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcar2B; exact hcar2B))
    have hl01Lt : cnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
        cnr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases hcin2B hcar2 with hdt | ⟨_, h0, h1⟩
      · exfalso; have h := hdt.1; rw [hcopOr] at h; cases h
      · exact ⟨Nat.lt_trans h0 hconclLtNodes, Nat.lt_trans h1 hconclLtNodes⟩
    (try c0_hstraight); refine wp_ld_nr_a0 hmCnode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; (try c0_hstraight)
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h2Lit
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, by rw [hca0]; exact hl01Lt.1, by rw [hca1]; exact hl01Lt.2, hopc16, hmDag,
      fun r2 _ hr2Ok => ?_⟩
    c0_hstraight
    refine wp_jnz_split'
      (fun hr21B => by
        have hr21 : r2 = 1#64 :=
          of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hr21B; exact hr21B)
        have h2ok := hr2Ok hr21; rw [hopcW', hca0, hca1] at h2ok
        c0_hfast_nogrp_nobound
        exact hQ 1#64 (Or.inr rfl) fun _ =>
          ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inl ⟨hcar2, Or.inl h2ok⟩⟩⟩)
      (fun _ => ?_)
    rcases cpc_rawDagCtx_node_lookup hctx hl01Lt.2 with ⟨hrBnd, hrD, rnr, hrnr⟩
    have hrnb := nodeRec_bounds_of_rawDagCtx hctx hrD hrnr; dsimp only at hrnb
    rcases hrnb with ⟨_, _, _, _, hra0, hra1, _, hrop, hrar, _, _, _, hrin2B, _, _, _, _⟩
    rcases raw_op_ar_iff hrop hrar with ⟨hropArIff, _, _⟩
    (try c0_hstraight)
    refine wp_call_node_addr_focus hAddr cnr.a1.toNat hctx.1 rfl rfl
      (by dsimp [Arg.val]; rw [hca1]; rfl) hrBnd hmDag fun _ hmRnode => ?_
    (try c0_hstraight); refine wp_ld_nr_opar hmRnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hropOrB => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    rcases (hropArIff NodeOp.or.toUInt16 .inline2).mp
      (of_decide_eq_true
        (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hropOrB; exact hropOrB)) with
      ⟨hrar2, hropOr⟩
    have hr01Lt : rnr.a0.toNat < p.nodes.size + c.nodesX.size ∧
        rnr.a1.toNat < p.nodes.size + c.nodesX.size := by
      rcases hrin2B hrar2 with hdt | ⟨_, h0, h1⟩
      · exfalso; have h := hdt.1; rw [hropOr] at h; cases h
      · exact ⟨Nat.lt_trans h0 hl01Lt.2, Nat.lt_trans h1 hl01Lt.2⟩
    (try c0_hstraight); refine wp_ld_nr_a0 hmRnode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmRnode rfl ?_; (try c0_hstraight)
    rcases cpc_pack_u32_pair_props rnr.a0.toBitVec rnr.a1.toBitVec with ⟨hpkLo, _, hpkHi, _⟩
    change BitVec.setWidth 32
      (BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) =
      rnr.a0.toBitVec at hpkLo
    change BitVec.setWidth 32
      ((BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) >>> 32) =
      rnr.a1.toBitVec at hpkHi
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; rw [hca0, hra0, hra1]; apply h3Lit
    refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
      hctx, hl01Lt.1, ?_, ?_, hopc16, hmDag, fun r3 hr301 hr3Ok => ?_⟩
    · change (BitVec.setWidth 32
        (BitVec.setWidth 64 rnr.a0.toBitVec |||
          BitVec.setWidth 64 rnr.a1.toBitVec <<< 32)).toNat < _
      rw [hpkLo]; exact hr01Lt.1
    · change (BitVec.setWidth 32
        ((BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) >>>
          32)).toNat < _
      rw [hpkHi]; exact hr01Lt.2
    · c0_hfast_nogrp_nobound
      refine hQ r3 hr301 fun hr31 => ?_
      have h3ok := hr3Ok hr31
      change dagTseitin3LitB ⟨p, c⟩ _ cnr.a0
        (UInt32.ofBitVec (BitVec.setWidth 32
          (BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32)))
        (UInt32.ofBitVec (BitVec.setWidth 32
          ((BitVec.setWidth 64 rnr.a0.toBitVec ||| BitVec.setWidth 64 rnr.a1.toBitVec <<< 32) >>>
            32))) = true at h3ok
      rw [hopcW', hpkLo, hpkHi] at h3ok
      exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr,
        Or.inl ⟨hcar2, Or.inr ⟨rnr, hrnr, hrar2, hropOr, h3ok⟩⟩⟩⟩
  · c0_hstraight
    refine wp_jnz_split' (fun hcar3B => ?_) (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
    have hcar3 : cnr.ar = .pooled := hcar3Iff.mp
      (of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcar3B; exact hcar3B))
    rcases hcpoolB hcar3 with ⟨hcpoolLe, hdtU | ⟨_, _, hcChLt⟩⟩
    · exfalso; have h := hdtU.1; rw [hcopOr] at h; cases h
    let cpool := (⟨p, c⟩ : DagView).poolForNode sh.concl.toNat
    have hcpoolEq : (⟨p, c⟩ : DagView).poolForNode s.header.concl.toNat = cpool := by
      rw [hconclW]; rfl
    have hca0Lt32 : cnr.a0.toBitVec.toNat < 4294967296 := cnr.a0.toBitVec.isLt
    (try c0_hstraight)
    refine wp_call_pool_base_ctx hPoolBase sh.concl.toNat hctx hmDag rfl rfl rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a0 hmCnode rfl ?_
    (try c0_hstraight); refine wp_ld_nr_a1 hmCnode rfl ?_; c0_hstraight
    refine wp_jnz_split' (fun hclen2B => ?_) (fun _ => ?_)
    · have hclen2 : cnr.a1 = 2 := UInt32.toBitVec_inj.mp (by
        rw [← hca1]
        exact of_decide_eq_true
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hclen2B; exact hclen2B))
      have hlen2N : cnr.a1.toNat = 2 := by rw [hclen2]; rfl
      have h0L : cnr.a0.toNat < cpool.size := by
        show cnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have h1L : cnr.a0.toNat + 1 < cpool.size := by
        show cnr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have hi0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
        rw [hca0, bv32_setWidth64_toNat]; rfl
      (try c0_hstraight)
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl hi0N h0L ?_
      (try c0_hstraight)
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_imm_eq 1 hca0 (by decide)) h1L ?_
      let l0U := cpool[cnr.a0.toNat]'h0L
      let l1U := cpool[cnr.a0.toNat + 1]'h1L
      have hl0Lt : l0U.toNat < p.nodes.size + c.nodesX.size := by
        have h0' : cnr.a0.toNat + 0 < cpool.size := by omega
        have h1 := hcChLt 0 (by omega) h0'
        have hEq : cpool[cnr.a0.toNat + 0]'h0' = l0U := by congr 1
        rw [hEq] at h1; exact Nat.lt_trans h1 hconclLtNodes
      have hl1Lt : l1U.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hcChLt 1 (by omega) h1L) hconclLtNodes
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h2Lit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, hl0Lt, hl1Lt, hopc16, hmDag, fun r2 hr201 hr2Ok => ?_⟩
      c0_hfast_nogrp_nobound
      refine hQ r2 hr201 fun hr21 => ?_
      have h2ok := hr2Ok hr21; rw [hopcW'] at h2ok
      refine ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3, Or.inl ⟨hclen2,
        l0U, l1U, ?_, ?_, h2ok⟩⟩⟩⟩
      · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h0L
      · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h1L
    · refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
        (fun _ _ m' hm' => by
          subst m'
          (try c0_hstraight)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNary
          refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
            hctx, hconclLtNodes, hopc16, hmDag, fun rn hrn01 hrnOk => ?_⟩
          c0_hfast_nogrp_nobound
          refine hQ rn hrn01 fun hrn1 => ?_
          have hnok := hrnOk hrn1; rw [hopcW'] at hnok
          have hnok' : dagTseitinNaryB ⟨p, c⟩ s.header.opc s.header.concl.toNat = true := by
            rwa [hconclW]
          exact ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr,
            Or.inr ⟨hcar3, Or.inr (Or.inr hnok')⟩⟩⟩)
        (fun Jnary hJnary => ?_)
      c0_hstraight
      refine wp_jnz_split' (fun hclen3B => ?_) (fun _ => by c0_hstraight; exact hJnary () m rfl)
      have hclen3 : cnr.a1 = 3 := UInt32.toBitVec_inj.mp (by
        rw [← hca1]
        exact of_decide_eq_true
          (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hclen3B; exact hclen3B))
      have hlen3N : cnr.a1.toNat = 3 := by rw [hclen3]; rfl
      have h0L : cnr.a0.toNat < cpool.size := by
        show cnr.a0.toNat < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have h1L : cnr.a0.toNat + 1 < cpool.size := by
        show cnr.a0.toNat + 1 < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have h2L : cnr.a0.toNat + 2 < cpool.size := by
        show cnr.a0.toNat + 2 < ((⟨p, c⟩ : DagView).poolForNode sh.concl.toNat).size; omega
      have hi0N : (BitVec.setWidth 64 craw.a0).toNat = cnr.a0.toNat := by
        rw [hca0, bv32_setWidth64_toNat]; rfl
      (try c0_hstraight)
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl hi0N h0L ?_
      (try c0_hstraight)
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_imm_eq 1 hca0 (by decide)) h1L ?_
      (try c0_hstraight)
      refine wp_call_rd_pool_at hRd32 hctx hmDag rfl (sw64_add_imm_eq 2 hca0 (by decide)) h2L ?_
      let l0U := cpool[cnr.a0.toNat]'h0L
      let l1U := cpool[cnr.a0.toNat + 1]'h1L
      let l2U := cpool[cnr.a0.toNat + 2]'h2L
      have hl0Lt : l0U.toNat < p.nodes.size + c.nodesX.size := by
        have h0' : cnr.a0.toNat + 0 < cpool.size := by omega
        have h1 := hcChLt 0 (by omega) h0'
        have hEq : cpool[cnr.a0.toNat + 0]'h0' = l0U := by congr 1
        rw [hEq] at h1; exact Nat.lt_trans h1 hconclLtNodes
      have hl1Lt : l1U.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hcChLt 1 (by omega) h1L) hconclLtNodes
      have hl2Lt : l2U.toNat < p.nodes.size + c.nodesX.size :=
        Nat.lt_trans (hcChLt 2 (by omega) h2L) hconclLtNodes
      rcases cpc_pack_u32_pair_props l1U.toBitVec l2U.toBitVec with ⟨hpkLo, _, hpkHi, _⟩
      change BitVec.setWidth 32
        (BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) =
        l1U.toBitVec at hpkLo
      change BitVec.setWidth 32
        ((BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) >>> 32) =
        l2U.toBitVec at hpkHi
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply h3Lit
      refine ⟨wfMode, in0, cert, p, rom, c, allSorts, allSyms, allNodes, _,
        hctx, hl0Lt, ?_, ?_, hopc16, hmDag, fun r3 _ hr3Ok => ?_⟩
      · change (BitVec.setWidth 32
          (BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32)).toNat < _
        rw [hpkLo]; exact hl1Lt
      · change (BitVec.setWidth 32
          ((BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) >>>
            32)).toNat < _
        rw [hpkHi]; exact hl2Lt
      · c0_hstraight
        refine wp_jnz_split'
          (fun hr31B => by
            have hr31 : r3 = 1#64 :=
              of_decide_eq_true
                (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hr31B; exact hr31B)
            have h3ok := hr3Ok hr31
            change dagTseitin3LitB ⟨p, c⟩ _ l0U
              (UInt32.ofBitVec (BitVec.setWidth 32
                (BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32)))
              (UInt32.ofBitVec (BitVec.setWidth 32
                ((BitVec.setWidth 64 l1U.toBitVec ||| BitVec.setWidth 64 l2U.toBitVec <<< 32) >>>
                  32))) = true at h3ok
            rw [hopcW', hpkLo, hpkHi] at h3ok
            c0_hfast_nogrp_nobound
            refine hQ 1#64 (Or.inr rfl) fun _ =>
              ⟨hopcLo, hopcHi, Or.inr ⟨cnr, hcnrAt, hcopOr, Or.inr ⟨hcar3,
                Or.inr (Or.inl ⟨hclen3, l0U, l1U, l2U, ?_, ?_, ?_, h3ok⟩)⟩⟩⟩
            · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h0L
            · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h1L
            · rw [hcpoolEq]; exact Array.getElem?_eq_getElem h2L)
          (fun _ => by c0_hstraight; exact hJnary () m rfl)

public theorem cpc_check_tseitin_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hPoolBase : Γ.Has "cpc_node_pool_base" cpcNodePoolBaseSpec)
    (h2Lit : Γ.Has "cpc_check_tseitin_2lit" cpcCheckTseitin2LitSpec)
    (h3Lit : Γ.Has "cpc_check_tseitin_3lit" cpcCheckTseitin3LitSpec)
    (hNary : Γ.Has "cpc_check_tseitin_nary" cpcCheckTseitinNarySpec) :
    ∀ xs m Q X, cpcCheckTseitinSpec xs m Q X →
      Func.wp Γ cpc_check_tseitin_body xs m Q X := by
  rintro ⟨workPtr, stepBase, pos, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, ws, s, premTerms, F,
     hstepBase, hact, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  rcases rawStepRuleActiveCtx_unpack hact with
    ⟨_, hcertFit, _, _, _, _, _, hstIn0, hstCert, _, _, _, _, _,
     _, hshEnd, _, hhdrMatch, _, _, _, _⟩
  rcases stepHdr_fields_of_toWire hhdrMatch with ⟨hopcU16, hopcNat, _, _, hnPremW, hnArgW⟩
  let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let stepOff := c.header.layout.stepOff
  let sh := stepHdrAt cert (stepOff + 4 * pos.toNat)
  have hmCertOnly : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F)) m :=
    sep_cast hm (by ac_rfl)
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat) hshEnd (by omega) hmCertOnly
  rcases cpcWork_focus_state hm with ⟨_, hmSt⟩
  have hshAddr : stepBase + (pos <<< (OfNat.ofNat 2 : Nat)) =
      certPtr + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
    rw [hstepBase, show pos <<< (OfNat.ofNat 2 : Nat) = pos <<< 2#64 from rfl,
      bv64_shl2_eq (by dsimp [stepOff] at *; omega), ptr_add_ofNat_assoc]
  unfold Func.wp cpc_check_tseitin_body
  (try c0_hstraight); refine wp_load_state_0 hmSt rfl ?_; (try c0_hstraight)
  refine wp_load_state_u64 16 hmSt (congrArg (_ + ·) rfl) (by decide) ws.state.slice_cert_ptr ?_
  (try c0_hstraight)
  refine wp_load_bytes_zero rfl (by decide) hmSh hshAddr
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 4 rfl (by decide) hmSh (congrArg (· + 4#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_concl ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 8 rfl (by decide) hmSh (congrArg (· + 8#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_prem ?_
  (try c0_hstraight)
  refine wp_load_bytes_off 12 rfl (by decide) hmSh (congrArg (· + 12#64) hshAddr)
    (by rw [sh.toBytes_length]; decide) (by rw [sh.toBytes_length]; decide) sh.slice_n_arg ?_
  rw [hstIn0, hstCert]
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hge40B => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hle54B => ?_)
  have hopcLo : 0x0040 ≤ s.header.opc.toNat := by
    have := bv32_ult_false (by dsimp [Arg.val] at hge40B; exact hge40B); rwa [hopcNat]
  have hopcHi : s.header.opc.toNat ≤ 0x0054 := by
    have := bv32_ult_false (by dsimp [Arg.val] at hle54B; exact hle54B); rwa [hopcNat]
  refine wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m)
    (fun _ _ m' hm' => by
      subst m'
      exact tseitin_clausal_wp (stepBase := stepBase) (X := X) Γ hRd32 hAddr hPoolBase
        h2Lit h3Lit hNary hact hopcLo hopcHi hm hQ)
    (fun Jclausal hJclausal => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun hopcB => ?_) (fun _ => by c0_hstraight; exact hJclausal () m rfl)
  have hopcA : s.header.opc = StepOp.cnfAndPos.toUInt16 := by
    have h1 : (sh.opc_flags &&& 0xFFFF#32) = 0x0040#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hopcB; exact hopcB)
    rw [hopcU16, h1]; rfl
  c0_hstraight
  refine wp_jnz_split' (fun hnpB => ?_) (fun _ => by c0_hstraight; exact hJclausal () m rfl)
  have hnp1 : s.header.nPrem = 1 := by
    have h1 : sh.n_prem = 1#32 :=
      of_decide_eq_true (by dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hnpB; exact hnpB)
    rw [hnPremW, h1]; rfl
  refine wp_join_state (fun _ : Unit => ())
    (fun _ mF => mF = m ∧ (s.header.nArg = 1 ∨ s.header.nArg = 2))
    (fun _ _ mF ⟨hmF, hna12⟩ => by
      subst mF
      exact tseitin_fast_wp Γ hRd32 hAddr hPoolBase hstepBase hact ⟨hopcA, hnp1, hna12⟩ hm hQ)
    (fun Jfast hJfast => by
      c0_hstraight
      refine wp_jnz_split'
        (fun hna1B => by
          have h1 : sh.n_arg = 1#32 := c0_eq hna1B
          have hna1 : s.header.nArg = 1 := by rw [hnArgW, h1]; rfl
          c0_hstraight; exact hJfast () m ⟨rfl, Or.inl hna1⟩)
        (fun _ => by
          c0_hstraight
          refine wp_jnz_split'
            (fun hna2B => by
              have h1 : sh.n_arg = 2#32 := c0_eq hna2B
              have hna2 : s.header.nArg = 2 := by rw [hnArgW, h1]; rfl
              c0_hstraight; exact hJfast () m ⟨rfl, Or.inr hna2⟩)
            (fun _ => by c0_hstraight; exact hJclausal () m rfl)))

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Rules
