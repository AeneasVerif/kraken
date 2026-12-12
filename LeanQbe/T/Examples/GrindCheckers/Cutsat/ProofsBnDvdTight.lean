/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnDiv
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2cHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 1 WP Proof: `lia_dvdtight_bn` (`GrindCheckers.Cutsat.ProofsBnDvdTight`)

Complete FrameCalc WP soundness proof (`set_option framecalc.check true`) for Mode 1
(`LcnfC0BigNum`) divisibility tightening (`OP_DVD_TIGHT`: `dvd_le_tight_mod`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Expression Abbreviations & Load Helper -/

private abbrev opXor (a b : Arg Val i64) : Op Val [i64] :=
  { sig := [i64, i64], code := OpCode.xor i64, args := (a, b, ()) }

private theorem wp_eMul_tup {Γ : Env} {Q : Post [i64]} {X : XPost} {a b : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (Expr.let_ (opMul (.var a) (.var b)) k) m := h

private theorem wp_eIdx_tup {Γ : Env} {Q : Post [i64]} {X : XPost} {p i : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]} {m : Mem 64}
    (h : wp Γ Q X (k (p + i * 8#64, ())) m) :
    wp Γ Q X (Expr.let_ (opMul (.imm i) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var p) (.var p1.fst)) k) m := h

private theorem wp_load_idx {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hidx : idxBv.toNat = idx) (hlt : idx < xs.length) (h40 : idx < 2 ^ 40)
    (hm : (array64 p xs ⋆ R) m)
    (hK : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (eIdx p idxBv fun pa => Expr.load i64 (.var pa) k) m :=
  wp_load_array64_at hidx hlt h40 hm hK

private theorem wp_load_var_idx {Γ : Env} {Q : Post [i64]} {X : XPost}
    {p idxBv : BitVec 64} {xs : List (BitVec 64)} {idx : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hidx : idxBv.toNat = idx) (hlt : idx < xs.length) (h40 : idx < 2 ^ 40)
    (hm : (array64 p xs ⋆ R) m)
    (hK : wp Γ Q X (k (xs.getD idx 0#64)) m) :
    wp Γ Q X (Expr.let_ (opMul (.var idxBv) (.imm 8)) fun p1 =>
      Expr.let_ (opAdd (.var p) (.var p1.fst)) fun p2 =>
      Expr.load i64 (.var p2.fst) k) m :=
  wp_load_array64_at hidx hlt h40 hm hK

private abbrev eOcTail (c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => exitExpr) Blocks.nil) fun Jif =>
  eIdx remP 1#64 fun r1A => Expr.load i64 (.var r1A) fun r1 =>
  Expr.let_ (opCmp .eq (.var r1) (.imm 0)) fun pEq => Expr.jnz (.var pEq.fst)
    (eIdx ocP 0#64 fun o0 => eIdx c2P 0#64 fun c0A => Expr.load i64 (.var c0A) fun c0 =>
     Expr.store (t := i64) (.var c0) (.var o0) <|
     eIdx ocP 1#64 fun o1 => eIdx c2P 1#64 fun c1A => Expr.load i64 (.var c1A) fun c1 =>
     Expr.store (t := i64) (.var c1) (.var o1) <|
     eIdx ocP 2#64 fun o2 => eIdx c2P 2#64 fun c2A => eIdx c2P 1#64 fun c1B =>
     Expr.load i64 (.var c1B) fun c1' => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
       (.var o2, .var c2A, .var c1', ()) fun _ => Expr.jump Jif.fst ())
    (eIdx gP 2#64 fun g2 => eIdx remP 2#64 fun rm2 => eIdx remP 1#64 fun r1B =>
     Expr.load i64 (.var r1B) fun r1' =>
     Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
       (.var g2, .var gnBv, .var rm2, .var r1', .var tmp1, ()) fun dlen =>
     eStoreAt remP (.imm 0) (.imm 0) <| eStoreAt remP (.imm 1) (.var dlen.fst) <|
     eIdx remP 2#64 fun rm2' => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
       (.var rm2', .var tmp1, .var dlen.fst, ()) fun _ =>
     Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_add_signed"
       (.var c2P, .var remP, .var ocP, .var tmp0, .var maxLimbsBv, ()) fun okA =>
     eJnz0 okA.fst (Expr.jump Jif.fst ()))

private abbrev eCopyLoop (facts nVarsBv ssBv bleBv dstBv : BitVec 64)
    (exitExpr : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
    Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
      (eSlotV facts bleBv ssBv pv.fst fun srcV => eSlotV facts dstBv ssBv pv.fst fun dstV =>
       eIdx dstV 0#64 fun d0 => eIdx srcV 0#64 fun s0A => Expr.load i64 (.var s0A) fun s0 =>
       Expr.store (t := i64) (.var s0) (.var d0)
      (eIdx dstV 1#64 fun d1 => eIdx srcV 1#64 fun s1A => Expr.load i64 (.var s1A) fun s1 =>
       Expr.store (t := i64) (.var s1) (.var d1)
      (eIdx dstV 2#64 fun d2 => eIdx srcV 2#64 fun s2 => eIdx srcV 1#64 fun s1B =>
       Expr.load i64 (.var s1B) fun s1' => Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
         (.var d2, .var s2, .var s1', ()) fun _ =>
       Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 => Expr.jump Jv.fst (.var pv1.fst, ()))))
      exitExpr) Blocks.nil) fun Jv => Expr.jump Jv.fst (.imm 0, ())

private abbrev ePostV (mPtr facts acc tmp0 tmp1 oneP tP gP remP
    nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv : BitVec 64) :
    Expr Val Cont [i64] :=
  eStoreAt acc (.imm 0) (.imm 0) <|
  Expr.let_ (opAdd (.var capBv) (.imm 1)) fun c1 => eStoreAt acc (.var c1.fst) (.imm 0) <|
  eSlotC facts bleBv ssBv fun c2P => eSlotC facts bdvdBv ssBv fun c1P =>
  eAccModPair acc oneP tP gP remP tmp0 tmp1 capBv c2P c1P
    (Expr.let_ (opMul (.var nfBv) (.var fstrBv)) fun dstP =>
     eStoreAt facts (.var dstP.fst) (.imm 0) <|
     Expr.let_ (opAdd (.var dstP.fst) (.imm 1)) fun d1a =>
     eStoreAt facts (.var d1a.fst) (.imm 0) <|
     Expr.let_ (opAdd (.var dstP.fst) (.imm 2)) fun d2a =>
     eStoreAt facts (.var d2a.fst) (.imm 0) <|
     eSlotC facts dstP.fst ssBv fun ocP => eOcTail c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv
       (eCopyLoop facts nVarsBv ssBv bleBv dstP.fst (eIdx mPtr 1#64 fun m1 =>
         Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
         Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ())))))

private abbrev eVLoop (mPtr facts acc tmp0 tmp1 oneP tP gP remP
    nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv : BitVec 64) :
    Expr Val Cont [i64] :=
  eStoreAt oneP (.imm 0) (.imm 0) <|
  eStoreAt oneP (.imm 1) (.imm 1) <|
  eStoreAt oneP (.imm 2) (.imm 1) <|
  Expr.group (sig := [[i64]]) (fun Jv => Blocks.cons (fun pv =>
    Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pLt => Expr.jnz (.var pLt.fst)
      (eStoreAt acc (.imm 0) (.imm 0) <|
       Expr.let_ (opAdd (.var capBv) (.imm 1)) fun c1 => eStoreAt acc (.var c1.fst) (.imm 0) <|
       eSlotV facts bleBv ssBv pv.fst fun a2P => eSlotV facts bdvdBv ssBv pv.fst fun a1P =>
       eAccModPair acc oneP tP gP remP tmp0 tmp1 capBv a2P a1P
         (eIdx remP 1#64 fun r1A => Expr.load i64 (.var r1A) fun r1 =>
          eJnzNe0 r1
            (Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 =>
              Expr.jump Jv.fst (.var pv1.fst, ()))))
      (ePostV mPtr facts acc tmp0 tmp1 oneP tP gP remP
        nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv))
    Blocks.nil) fun Jv => Expr.jump Jv.fst (.imm 0, ())

private abbrev eAfterKind (mPtr facts acc tmp0 tmp1 oneP tP gP remP
    nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv : BitVec 64) :
    Expr Val Cont [i64] :=
  eSlotD facts bdvdBv fun dSlot =>
  eIdx dSlot 0#64 fun d0A => Expr.load i64 (.var d0A) fun d0 =>
  Expr.let_ (opCmp .ne (.var d0) (.imm 0)) fun pD0 =>
  Expr.jnz (.var pD0.fst) eDivRet0 <|
  eIdx dSlot 1#64 fun d1A => Expr.load i64 (.var d1A) fun d1 =>
  Expr.let_ (opCmp .eq (.var d1) (.imm 0)) fun pD1 =>
  Expr.jnz (.var pD1.fst) eDivRet0 <|
  eIdx dSlot 2#64 fun d2 => eIdx dSlot 1#64 fun d1B => Expr.load i64 (.var d1B) fun dn =>
  eIdx gP 2#64 fun g2 =>
  Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
    (.var d2, .var dn, .var g2, .var gnBv, .var tmp0, .var tmp1, ()) fun _ =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
    (.var tmp1, .var gnBv, ()) fun rRem => eJnzNe0 rRem.fst <|
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
    eVLoop mPtr facts acc tmp0 tmp1 oneP tP gP remP
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv) Blocks.nil) fun Jneg =>
    eIdx tP 1#64 fun t1A => Expr.load i64 (.var t1A) fun tn =>
    Expr.let_ (opCmp .ugt (.var tn) (.imm 0)) fun pGt =>
    Expr.jnz (.var pGt.fst)
      (eIdx tP 0#64 fun t0A => eIdx tP 0#64 fun t0B => Expr.load i64 (.var t0B) fun tv0 =>
       Expr.let_ (opXor (.var tv0) (.imm 1)) fun tv1 =>
       Expr.store (t := i64) (.var tv1.fst) (.var t0A) (Expr.jump Jneg.fst ()))
      (Expr.jump Jneg.fst ())

private theorem dt_sep_am_c1 {A O T G RM T0 T1 S2 S1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ S2 ⋆ S1 ⋆ R) m) :
    (A ⋆ O ⋆ S2 ⋆ T0 ⋆ T1 ⋆ (T ⋆ G ⋆ RM ⋆ S1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_am_f1 {A O S2 T0 T1 T G RM S1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ S2 ⋆ T0 ⋆ T1 ⋆ (T ⋆ G ⋆ RM ⋆ S1 ⋆ R)) m) :
    (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ S2 ⋆ S1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_am_c2 {A O S2 T0 T1 T G RM S1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ S2 ⋆ T0 ⋆ T1 ⋆ (T ⋆ G ⋆ RM ⋆ S1 ⋆ R)) m) :
    (A ⋆ T ⋆ S1 ⋆ T0 ⋆ T1 ⋆ (O ⋆ G ⋆ RM ⋆ S2 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_am_f2 {A T S1 T0 T1 O G RM S2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ T ⋆ S1 ⋆ T0 ⋆ T1 ⋆ (O ⋆ G ⋆ RM ⋆ S2 ⋆ R)) m) :
    (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ S2 ⋆ S1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_am_c3 {A T S1 T0 T1 O G RM S2 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ T ⋆ S1 ⋆ T0 ⋆ T1 ⋆ (O ⋆ G ⋆ RM ⋆ S2 ⋆ R)) m) :
    (A ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ (O ⋆ T ⋆ S2 ⋆ S1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_am_out {A G RM T0 T1 O T S2 S1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ (O ⋆ T ⋆ S2 ⋆ S1 ⋆ R)) m) :
    (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ S2 ⋆ S1 ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_cp_in {C2 OC G RM T0 T1 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ (OC ⋆ (G ⋆ (RM ⋆ (T0 ⋆ (T1 ⋆ R1)))))) m) :
    (OC ⋆ C2 ⋆ (G ⋆ RM ⋆ T0 ⋆ T1 ⋆ R1)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_cp_out {OC C2 G RM T0 T1 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (OC ⋆ C2 ⋆ (G ⋆ RM ⋆ T0 ⋆ T1 ⋆ R1)) m) :
    (C2 ⋆ OC ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ R1) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_sub_in {C2 OC G1 G2 RM1 RM2 T0 T1 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ OC ⋆ (G1 ⋆ G2) ⋆ (RM1 ⋆ RM2) ⋆ T0 ⋆ T1 ⋆ R1) m) :
    (G2 ⋆ RM2 ⋆ T1 ⋆ (G1 ⋆ RM1 ⋆ C2 ⋆ OC ⋆ T0 ⋆ R1)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_sub_out {G2 RM2 T1 G1 RM1 C2 OC T0 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (G2 ⋆ RM2 ⋆ T1 ⋆ (G1 ⋆ RM1 ⋆ C2 ⋆ OC ⋆ T0 ⋆ R1)) m) :
    (C2 ⋆ OC ⋆ (G1 ⋆ G2) ⋆ (RM1 ⋆ RM2) ⋆ T0 ⋆ T1 ⋆ R1) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_rem_cp {C2 OC G RM T0 T1 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ (OC ⋆ (G ⋆ (RM ⋆ (T0 ⋆ (T1 ⋆ R1)))))) m) :
    (RM ⋆ T1 ⋆ (C2 ⋆ OC ⋆ G ⋆ T0 ⋆ R1)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_adds_in {RM T1 C2 OC G T0 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (RM ⋆ T1 ⋆ (C2 ⋆ OC ⋆ G ⋆ T0 ⋆ R1)) m) :
    (C2 ⋆ RM ⋆ OC ⋆ T0 ⋆ (G ⋆ T1 ⋆ R1)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_oc_adds_out {C2 RM OC T0 G T1 R1 : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ RM ⋆ OC ⋆ T0 ⋆ (G ⋆ T1 ⋆ R1)) m) :
    (C2 ⋆ OC ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ R1) m := sep_cast h (by ac_rfl)
private theorem dt_sep_cl_in {M SP DP Gf Rc : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (SP ⋆ DP ⋆ Gf) ⋆ Rc) m) : (SP ⋆ DP ⋆ Gf ⋆ (M ⋆ Rc)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_cl_cp {SP DP Gf M Rc : Mem 64 → Prop} {m : Mem 64}
    (h : (SP ⋆ (DP ⋆ (Gf ⋆ (M ⋆ Rc)))) m) : (DP ⋆ SP ⋆ (Gf ⋆ (M ⋆ Rc))) m :=
  sep_cast h (by ac_rfl)
private theorem dt_sep_cl_out {DP SP Gf M Rc : Mem 64 → Prop} {m : Mem 64}
    (h : (DP ⋆ SP ⋆ (Gf ⋆ (M ⋆ Rc))) m) : (M ⋆ (SP ⋆ DP ⋆ Gf) ⋆ Rc) m := sep_cast h (by ac_rfl)
private theorem dt_sep_pv_am_in {M C2 C1 Gc A T0 T1 O T G RM R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ ((C2 ⋆ C1 ⋆ Gc) ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (O ⋆ (T ⋆ (G ⋆ (RM ⋆ R))))))))) m) :
    (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ C2 ⋆ C1 ⋆ (M ⋆ Gc ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_pv_am_out {A O T G RM T0 T1 C2 C1 M Gc R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ C2 ⋆ C1 ⋆ (M ⋆ Gc ⋆ R)) m) :
    (M ⋆ (C2 ⋆ C1 ⋆ Gc) ⋆ A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_pv_oc_in {M C2 OC Go A T0 T1 O T G RM R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ ((C2 ⋆ OC ⋆ Go) ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (O ⋆ (T ⋆ (G ⋆ (RM ⋆ R))))))))) m) :
    (C2 ⋆ OC ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ O ⋆ T ⋆ Go ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_pv_oc_fail {C2 OC G RM T0 T1 M A O T Go R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ OC ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ O ⋆ T ⋆ Go ⋆ R)) m) :
    (M ⋆ (C2 ⋆ OC ⋆ Go) ⋆ A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_pv_copy_in {C2 OC G RM T0 T1 M A O T Go R : Mem 64 → Prop} {m : Mem 64}
    (h : (C2 ⋆ OC ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ O ⋆ T ⋆ Go ⋆ R)) m) :
    (M ⋆ (C2 ⋆ OC ⋆ Go) ⋆ (A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_pv_done {M F A T0 T1 O T G RM R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ (A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R)) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_vl_am_in {M A2 A1 Gf A T0 T1 T G RM O R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ ((A2 ⋆ A1 ⋆ Gf) ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (T ⋆ (G ⋆ (RM ⋆ (O ⋆ R))))))))) m) :
    (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ A2 ⋆ A1 ⋆ (M ⋆ Gf ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_vl_am_out {A O T G RM T0 T1 A2 A1 M Gf R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ T0 ⋆ T1 ⋆ A2 ⋆ A1 ⋆ (M ⋆ Gf ⋆ R)) m) :
    (M ⋆ (A2 ⋆ A1 ⋆ Gf) ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_vl_post_in {M F A T0 T1 T G RM O R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_vl_post_out {M F A T0 T1 O T G RM R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ O ⋆ T ⋆ G ⋆ RM ⋆ R) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_vl_init {M F A T0 T1 T G RM O R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (T ⋆ (G ⋆ (RM ⋆ (O ⋆ R))))))))) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_ak_d_in {M D Gd A T0 T1 T G RM O R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (D ⋆ Gd) ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m) :
    (D ⋆ G ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ T ⋆ RM ⋆ O ⋆ Gd ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_ak_d_ld {D G T0 T1 M A T RM O Gd R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ G ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ T ⋆ RM ⋆ O ⋆ Gd ⋆ R)) m) :
    (D ⋆ (G ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ T ⋆ RM ⋆ O ⋆ Gd ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem dt_sep_ak_d_out {D G T0 T1 M A T RM O Gd R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ G ⋆ T0 ⋆ T1 ⋆ (M ⋆ A ⋆ T ⋆ RM ⋆ O ⋆ Gd ⋆ R)) m) :
    (M ⋆ (D ⋆ Gd) ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_ak_trim {M F A T0 T1 T G RM O R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R) m) :
    (T1 ⋆ (M ⋆ F ⋆ A ⋆ T0 ⋆ T ⋆ G ⋆ RM ⋆ O ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_mn_rd1 {M F A T0 T1 T2 T3 T4 T5 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m) :
    (C ⋆ M ⋆ T2 ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_mn_f1 {C M T2 F A T0 T1 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ T2 ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ R)) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_mn_rd2 {C M T2 F A T0 T1 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ T2 ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ R)) m) :
    (C ⋆ M ⋆ T3 ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T4 ⋆ T5 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_mn_f2 {C M T3 F A T0 T1 T2 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ T3 ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T4 ⋆ T5 ⋆ R)) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_mn_g {M F A T0 T1 T2 T3 T4 T5 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m) :
    (T3 ⋆ (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem dt_sep_mn_f {M F A T0 T1 T2 T3 T4 T5 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m) :
    (F ⋆ (M ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem dt_sep_wp_f1 {C M F A T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T ⋆ R))))) m) : (C ⋆ M ⋆ F ⋆ A ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem dt_sep_wp_rejoin {M F A T0 T1 T2 T3 T4 T5 C R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m) :
    (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dt_sep_wp_rejoin_out {T C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ A ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dt_sep_wp_split {C M F A T0 T1 T2 T3 T4 T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ R))))) m) :
    (M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ T2 ⋆ T3 ⋆ T4 ⋆ T5 ⋆ (C ⋆ R)) m := sep_cast h (by ac_rfl)

/-! ## 2. Stage Helpers (`acc_mod_pair`, `copy_loop`, `oc_tail`, `post_v`) -/

private theorem lia_dvdtight_bn_acc_mod_pair {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {acc oneP tP gP remP tmp0 tmp1 capBv s2P s1P : BitVec 64}
    {as0 oneXs tNeg gXs remXs t0 t1 s2Sl s1Sl : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {tVal : Int} {exitExpr : Expr Val Cont [i64]}
    (hcapBv : capBv.toNat = c.cap) (hasL : as0.length = (c.nVars + 1) * c.astr)
    (haccWf : accBnWf as0 0 c.cap) (hacc0 : accBnVal as0 0 c.cap = 0)
    (honeL : oneXs.length = c.tstr) (htL : tNeg.length = c.tstr) (hgL : gXs.length = c.tstr)
    (hremL : remXs.length = c.tstr) (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr)
    (hs2L : s2Sl.length = c.ss) (hs1L : s1Sl.length = c.ss)
    (honeWf : sbnSlotWf oneXs 0 c.maxLimbs) (honeV : decodeSbnAt oneXs 0 = 1)
    (htWf : sbnSlotWf tNeg 0 c.maxLimbs) (htV : decodeSbnAt tNeg 0 = -tVal)
    (hgWf : sbnSlotWf gXs 0 c.maxLimbs) (hs2Wf : sbnSlotWf s2Sl 0 c.maxLimbs)
    (hs1Wf : sbnSlotWf s1Sl 0 c.maxLimbs)
    (hm : (array64 acc as0 ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
      array64 remP remXs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      array64 s2P s2Sl ⋆ array64 s1P s1Sl ⋆ R) m)
    (hFail : ∀ (as' rem' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      as'.length = as0.length → rem'.length = c.tstr → t0'.length = c.tstr → t1'.length = c.tstr →
      (array64 acc as' ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
        array64 remP rem' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 s2P s2Sl ⋆ array64 s1P s1Sl ⋆ R) m' → Q (0#64, ()) m')
    (hDone : ∀ (as' rem' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      as'.length = as0.length → rem'.length = c.tstr → t0'.length = c.tstr → t1'.length = c.tstr →
      sbnSlotWf rem' 0 c.maxLimbs →
      decodeSbnAt rem' 0 =
        (decodeSbnAt s2Sl 0 - tVal * decodeSbnAt s1Sl 0).emod (decodeSbnAt gXs 0) →
      (array64 acc as' ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
        array64 remP rem' ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 s2P s2Sl ⋆ array64 s1P s1Sl ⋆ R) m' → wp Γ Q X exitExpr m') :
    wp Γ Q X (eAccModPair acc oneP tP gP remP tmp0 tmp1 capBv s2P s1P exitExpr) m := by
  have := c.hnv; have := c.hcap; have := c.hastr; have := c.htstr; have := c.hssLe
  have := c.hcapLe; have := c.htstrLe; have := c.hmlTstr
  have hasLt58 : as0.length < 2 ^ 58 := by
    have := Nat.mul_le_mul (show c.nVars + 1 ≤ 4097 by omega) (show c.astr ≤ 262 by omega); omega
  unfold eAccModPair eJnz0; apply wp_call_of_spec; apply hMulAcc
  dsimp only [sbnMulAccSpec, vals, Tup.map]; simp only [arg_val_var]
  have hcapEq : capBv.toNat = 2 * c.maxLimbs + 2 := by omega
  have hcap2t : capBv.toNat + 2 ≤ c.tstr := by omega
  have htstr58 : c.tstr < 2 ^ 58 := by omega
  have hss58 : c.ss < 2 ^ 58 := by omega
  have hml2t : c.maxLimbs + 2 ≤ c.tstr := c.hmlTstr
  refine ⟨as0, oneXs, s2Sl, t0, t1, c.maxLimbs, array64 tP tNeg ⋆ array64 gP gXs ⋆
      array64 remP remXs ⋆ array64 s1P s1Sl ⋆ R, c.hml1, c.hml64, hcapEq, by rwa [hcapBv],
    honeWf, hs2Wf, ht0L.symm ▸ hcap2t, ht1L.symm ▸ hcap2t, hasLt58, honeL.symm ▸ htstr58,
    hs2L.symm ▸ hss58, ht0L.symm ▸ htstr58, ht1L.symm ▸ htstr58, dt_sep_am_c1 hm, ?_⟩
  intro r1 as1 t01 t11 m1 hr1 has1L ht01L ht11L hm1 hok1; clear hm
  have ht01C : t01.length = c.tstr := ht01L.trans ht0L
  have ht11C : t11.length = c.tstr := ht11L.trans ht1L
  refine wp_eq_imm_jnz
    (fun _ => hFail as1 remXs t01 t11 m1 has1L hremL ht01C ht11C (dt_sep_am_f1 hm1))
    (fun hr1Ne => ?_)
  have ⟨hacc1Wf, hacc1V⟩ := hok1 (bv64_eq1 hr1 hr1Ne)
  rw [hcapBv, hacc0, honeV, Int.one_mul, Int.zero_add] at hacc1V
  apply wp_call_of_spec; apply hMulAcc
  dsimp only [sbnMulAccSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨as1, tNeg, s1Sl, t01, t11, c.maxLimbs, array64 oneP oneXs ⋆ array64 gP gXs ⋆
      array64 remP remXs ⋆ array64 s2P s2Sl ⋆ R, c.hml1, c.hml64, hcapEq, hacc1Wf, htWf, hs1Wf,
    ht01C.symm ▸ hcap2t, ht11C.symm ▸ hcap2t, has1L.symm ▸ hasLt58, htL.symm ▸ htstr58,
    hs1L.symm ▸ hss58, ht01C.symm ▸ htstr58, ht11C.symm ▸ htstr58, dt_sep_am_c2 hm1, ?_⟩
  intro r2 as2 t02 t12 m2 hr2 has2L ht02L ht12L hm2 hok2; clear hm1
  have has2C : as2.length = as0.length := has2L.trans has1L
  have ht02C : t02.length = c.tstr := ht02L.trans ht01C
  have ht12C : t12.length = c.tstr := ht12L.trans ht11C
  refine wp_eq_imm_jnz
    (fun _ => hFail as2 remXs t02 t12 m2 has2C hremL ht02C ht12C (dt_sep_am_f2 hm2))
    (fun hr2Ne => ?_)
  have ⟨hacc2Wf, hacc2V⟩ := hok2 (bv64_eq1 hr2 hr2Ne)
  rw [hcapBv, hacc1V, htV, Int.neg_mul] at hacc2V
  apply wp_call_of_spec; apply hFinMod
  dsimp only [sbnFinishModSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨as2, gXs, remXs, t02, t12, c.maxLimbs, array64 oneP oneXs ⋆ array64 tP tNeg ⋆
      array64 s2P s2Sl ⋆ array64 s1P s1Sl ⋆ R, c.hml1, c.hml64, hcapEq, hacc2Wf, hgWf,
    hremL.symm ▸ hml2t, ht02C.symm ▸ hcap2t, ht12C.symm ▸ hcap2t, has2C.symm ▸ hasLt58,
    hgL.symm ▸ htstr58, hremL.symm ▸ htstr58, ht02C.symm ▸ htstr58, ht12C.symm ▸ htstr58,
    dt_sep_am_c3 hm2, ?_⟩
  intro r3 rem' t03 t13 m3 hr3 hrem'L ht03L ht13L hm3 hok3; clear hm2
  refine wp_eq_imm_jnz (fun _ => hFail as2 rem' t03 t13 m3 has2C (hrem'L.trans hremL)
      (ht03L.trans ht02C) (ht13L.trans ht12C) (dt_sep_am_out hm3)) (fun hr3Ne => ?_)
  have ⟨_, hremWf, hremV⟩ := hok3 (bv64_eq1 hr3 hr3Ne); rw [hcapBv, hacc2V] at hremV
  exact hDone as2 rem' t03 t13 m3 has2C (hrem'L.trans hremL) (ht03L.trans ht02C)
    (ht13L.trans ht12C) hremWf (by rw [hremV, Int.sub_eq_add_neg]) (dt_sep_am_out hm3)

private theorem lia_dvdtight_bn_oc_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec) (c : DivCfg)
    {c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv : BitVec 64}
    {c2Sl3 ocSl gXs remC t0C t1C : List (BitVec 64)}
    {R1 : Mem 64 → Prop} {m12 : Mem 64} {rVal : Int} {exitExpr : Expr Val Cont [i64]}
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hgnBv : gnBv = gXs.getD 1 0#64)
    (hc23L : c2Sl3.length = c.ss) (hocSlL : ocSl.length = c.ss)
    (hgL : gXs.length = c.tstr) (hremCL : remC.length = c.tstr)
    (ht0CL : t0C.length = c.tstr) (ht1CL : t1C.length = c.tstr)
    (hc23Wf : sbnSlotWf c2Sl3 0 c.maxLimbs) (hgWf : sbnSlotWf gXs 0 c.maxLimbs)
    (hg0 : gXs.getD 0 0#64 = 0#64)
    (hremCWf : sbnSlotWf remC 0 c.maxLimbs) (hremCV : decodeSbnAt remC 0 = rVal)
    (hr0 : 0 ≤ rVal) (hrLt : rVal < decodeSbnAt gXs 0)
    (hmOc0 : (array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆ array64 remP remC ⋆
      array64 tmp0 t0C ⋆ array64 tmp1 t1C ⋆ R1) m12)
    (hFail : ∀ (oc' t0' t1' rm' : List (BitVec 64)) (m' : Mem 64),
      oc'.length = c.ss → t0'.length = c.tstr → t1'.length = c.tstr → rm'.length = c.tstr →
      (array64 c2P c2Sl3 ⋆ array64 ocP oc' ⋆ array64 gP gXs ⋆ array64 remP rm' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R1) m' → Q (0#64, ()) m')
    (hDone : ∀ (oc' rem' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      oc'.length = c.ss → rem'.length = c.tstr → t0'.length = c.tstr → t1'.length = c.tstr →
      sbnSlotWf oc' 0 c.maxLimbs →
      decodeSbnAt oc' 0 =
        decodeSbnAt c2Sl3 0 + (if rVal = 0 then 0 else decodeSbnAt gXs 0 - rVal) →
      (array64 c2P c2Sl3 ⋆ array64 ocP oc' ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R1) m' → wp Γ Q X exitExpr m') :
    wp Γ Q X (eOcTail c2P ocP gP remP tmp0 tmp1 gnBv maxLimbsBv exitExpr) m12 := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hssLe
  have := c.hmlTstr; have := c.htstrLe
  refine wp_join_unit _ _ (fun mJ => ∃ oc' rem' t0' t1' : List (BitVec 64),
    oc'.length = c.ss ∧ rem'.length = c.tstr ∧ t0'.length = c.tstr ∧ t1'.length = c.tstr ∧
    sbnSlotWf oc' 0 c.maxLimbs ∧
    decodeSbnAt oc' 0 =
      decodeSbnAt c2Sl3 0 + (if rVal = 0 then 0 else decodeSbnAt gXs 0 - rVal) ∧
    (array64 c2P c2Sl3 ⋆ array64 ocP oc' ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆
      array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R1) mJ)
    (fun mJ ⟨oc', rem', t0', t1', hl1, hl2, hl3, hl4, hwf, hdec, hmJ⟩ =>
      hDone oc' rem' t0' t1' mJ hl1 hl2 hl3 hl4 hwf hdec hmJ) ?_
  intro Jif hJif
  have hc2L2 : 2 ≤ c2Sl3.length := by rw [hc23L]; omega
  have ⟨hc20, hc20', hc21⟩ := slot_idx01 c2Sl3 hc2L2
  have ⟨_, _, hrm1⟩ := slot_idx01 remC (by omega); sym =>
    fsteps_nogrp
    · ftactic => {
  rename_i m1 o1 o1Eq ho1 hm1 m2 o2 o2Eq ho2 hm2
  have hr0N : (remC.getD 1 0#64).toNat = 0 := by rw [hrm1] at hc; rw [hc]; rfl
  have hrVal0 : rVal = 0 := by rw [← hremCV]; exact sbnSlot_zero_dec remC c.maxLimbs hremCWf hr0N
  have ho2Eq : o2 = c2Sl3.getD 0 0#64 :: c2Sl3.getD 1 0#64 :: ocSl.drop 2 := by
    rw [o2Eq, o1Eq, hc20, hc21]; exact list_set01_eq ocSl _ _ (by omega)
  have hc2nLe := hc23Wf.2.2.1; simp only [Nat.zero_add] at hc2nLe
  rw [ho2Eq] at hm2; rw [hc21]; clear hm1 hmOc0
  refine bn_copy_slot_to_slot_wp (body := ocSl.drop 2) hCopy
    (by simp only [List.length_drop]; omega) (by omega)
    (dt_sep_oc_cp_in hm2) fun m3 hm3 => ?_
  have ⟨_, hwf', hdec'⟩ := sbn_slot_copy_wf c2Sl3 ocSl c.maxLimbs c.hml64 hc23Wf (by omega)
  refine hJif m3 ⟨_, remC, t0C, t1C,
    (by simp only [List.length_cons, List.length_append, List.length_drop,
          List.length_take_of_le (show (c2Sl3.getD 1 0#64).toNat ≤ (c2Sl3.drop 2).length by
            simp only [List.length_drop]; omega)]; omega),
    hremCL, ht0CL, ht1CL, hwf',
    by rw [hdec', hrVal0]; simp only [↓reduceIte, Int.add_zero], dt_sep_oc_cp_out hm3⟩ }
    · ftactic => {
  have hrnPos : 0 < (remC.getD 1 0#64).toNat := by rw [hrm1] at hc; exact bv64_toNat_pos_of_ne hc
  have ⟨_, hgnLe, _, _, _, hgDec0⟩ := decodeSbnAt_eq_of_wf gXs c.maxLimbs hgWf
  have ⟨hrNeg01, hrnLe, _, _, _, hrDec0⟩ := decodeSbnAt_eq_of_wf remC c.maxLimbs hremCWf
  let gMag := limbsVal ((gXs.drop 2).take gnBv.toNat)
  let rMag := limbsVal ((remC.drop 2).take (remC.getD 1 0#64).toNat)
  have hgVal : decodeSbnAt gXs 0 = Int.ofNat gMag := by
    rw [hgDec0]; have h0n : (gXs.getD 0 0#64).toNat = 0 := by rw [hg0]; rfl
    simp only [h0n, ↓reduceIte, gMag, hgnBv]
  have hrNeg0 : (remC.getD 0 0#64).toNat = 0 := by
    rcases hrNeg01 with h0 | h1; · exact h0
    · exfalso; rw [hrDec0] at hremCV
      simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hremCV
      have hpos := Int.ofNat_lt.mpr (sbnSlot_msb_nz remC c.maxLimbs hremCWf hrnPos).2.1
      simp only [Int.ofNat_eq_natCast] at hpos hremCV; omega
  have hrValEq : rVal = Int.ofNat rMag := by
    rw [← hremCV, hrDec0]; simp only [hrNeg0, ↓reduceIte, rMag]
  have hrNe0 : rVal ≠ 0 := by
    have ⟨_, hmp, _⟩ := sbnSlot_msb_nz remC c.maxLimbs hremCWf hrnPos
    rw [hrValEq]; exact Int.ofNat_ne_zero.mpr (by dsimp only [rMag]; omega)
  have hrgLe : rMag ≤ gMag := by
    have hlt' : Int.ofNat rMag < Int.ofNat gMag := by rw [← hrValEq, ← hgVal]; exact hrLt
    exact Nat.le_of_lt (Int.ofNat_lt.mp hlt')
  have h16 : (2#64 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
  rw [hrm1]; apply wp_call_of_spec; apply hSub
  dsimp only [bnSubSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨gXs.drop 2, remC.drop 2, t1C, array64 gP (gXs.take 2) ⋆ array64 remP (remC.take 2) ⋆
      array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 tmp0 t0C ⋆ R1,
    by simp only [List.length_drop]; rw [hgnBv]; omega, by simp only [List.length_drop]; omega,
    by rw [hgnBv]; omega, hrgLe, by
      rw [sbnSlot_split2 gP gXs (by omega), sbnSlot_split2 remP remC (by omega)] at hmOc0
      rw [h16]; exact dt_sep_oc_sub_in hmOc0, ?_⟩
  intro t1' m1 ht1' htnLe hdiffVal hm1
  have hm1Re : (array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆ array64 remP remC ⋆
      array64 tmp0 t0C ⋆ array64 tmp1 t1' ⋆ R1) m1 := by
    rw [sbnSlot_split2 gP gXs (by omega), sbnSlot_split2 remP remC (by omega)]
    rw [h16] at hm1; exact dt_sep_oc_sub_out hm1
  let tn := limbLenNat (gMag - rMag); have htnMl : tn ≤ c.maxLimbs := by
    have hlt := limbsVal_lt_pow ((gXs.drop 2).take gnBv.toNat)
    rw [List.length_take_of_le (by simp only [List.length_drop]; rw [hgnBv]; omega)] at hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 * gnBv.toNat ≤ 64 * c.maxLimbs by rw [hgnBv]; omega)
    exact limbLenNat_le_of_lt_pow_lia (show gMag - rMag < 2 ^ (64 * c.maxLimbs) by omega)
  have htnBv : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  clear hmOc0 hm1; sym => fsteps_nogrp; ftactic =>
  rename_i m2 r1 r1Eq hr1 hm2 m3 r2 r2Eq hr2 hm3
  have hr2Eq : r2 = 0#64 :: BitVec.ofNat 64 tn :: remC.drop 2 := by
    rw [r2Eq, r1Eq]; exact list_set01_eq remC 0#64 _ (by omega)
  rw [hr2Eq] at hm3; clear hm2 hm1Re
  refine bn_copy_into_slot_wp (body := remC.drop 2) hCopy
    (by simp only [List.length_drop]; dsimp only [tn] at htnBv; rw [htnBv]; omega)
    (by dsimp only [tn] at htnBv; rw [htnBv]; omega)
    (dt_sep_oc_rem_cp hm3)
    fun m4 hm4 => ?_
  rw [htnBv] at hm4
  let rem' := 0#64 :: BitVec.ofNat 64 tn :: (t1'.take tn ++ (remC.drop 2).drop tn)
  have hrem'L : rem'.length = c.tstr := by
    simp only [rem', List.length_cons, List.length_append, List.length_drop,
      List.length_take_of_le (show tn ≤ t1'.length by omega)]; omega
  have ⟨hrem'Wf, hrem'Dec⟩ := sbnSlotWf_of_trimmed_copy 0#64 t1' (remC.drop 2) c.maxLimbs tn
    c.hml64 htnMl (by omega) (by simp only [List.length_drop]; omega) (Or.inl rfl) (fun _ => rfl)
    (by rw [hdiffVal])
  rw [hdiffVal] at hrem'Dec; simp only [↓reduceIte] at hrem'Dec
  apply wp_call_of_spec; apply hAddS
  dsimp only [sbnAddSignedSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨c2Sl3, rem', ocSl, t0C, array64 gP gXs ⋆ array64 tmp1 t1' ⋆ R1, by omega, by omega,
    by rwa [hmlBv], by rwa [hmlBv], by omega, by omega, by omega, by omega, by omega, by omega,
    dt_sep_oc_adds_in hm4, ?_⟩
  intro ok oc' t0' m5 hok hoc'L ht0'L hm5 hokPost; clear hm4; sym =>
    fsteps
    · ftactic =>
        exact hFail oc' t0' t1' rem' m5 (by wnf_omega) (by wnf_omega) (by wnf_omega) hrem'L
          (dt_sep_oc_adds_out hm5)
    · ftactic =>
        have ⟨hoc'Wf, hoc'Dec⟩ := hokPost (bv64_eq1 hok hc); rw [hmlBv] at hoc'Wf
        refine hJif m5 ⟨oc', rem', t0', t1', by wnf_omega, hrem'L,
          by wnf_omega, by wnf_omega, hoc'Wf, ?_,
          dt_sep_oc_adds_out hm5⟩
        simp only [hrNe0, ↓reduceIte]; rw [hoc'Dec, hrem'Dec, hgVal, hrValEq]
        simp only [Int.ofNat_eq_natCast]; dsimp only [gMag, rMag]; wnf_omega }

private theorem lia_dvdtight_bn_copy_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (c : DivCfg)
    {mPtr facts nVarsBv nfBv ssBv bleBv dstBv : BitVec 64}
    {ms0 ms3 fs fs4 : List (BitVec 64)} {Rc : Mem 64 → Prop} {m13 : Mem 64}
    {idDvd idLe : Nat} {tVal gInt rVal : Int}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts) (hssBv : ssBv.toNat = c.ss)
    (hblBv : bleBv.toNat = idLe * c.fstr) (hdstBv : dstBv.toNat = c.nFacts * c.fstr)
    (hidDvdLt : idDvd < c.nFacts) (hidLeLt : idLe < c.nFacts) (hnfLt : c.nFacts < c.maxFacts)
    (hms0L : ms0.length = 16) (hms3L : ms3.length = 16)
    (hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms0.getD k 0#64)
    (hfsL : fs.length = c.maxFacts * c.fstr) (hfs4L : fs4.length = fs.length)
    (hgIntPos : 0 < gInt) (hkDvd : fs.getD (idDvd * c.fstr) 0#64 = 2#64)
    (hkLe : fs.getD (idLe * c.fstr) 0#64 = 0#64)
    (hgdDvd : gInt ∣ decodeSbnAt fs (idDvd * c.fstr + 1))
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hDvdV : ∀ u, u < c.nVars → gInt ∣
      (decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss) -
        tVal * decodeSbnAt fs (idDvd * c.fstr + 1 + (2 + u) * c.ss)))
    (hfs4Lt : ∀ k, k < c.nFacts * c.fstr → fs4.getD k 0#64 = fs.getD k 0#64)
    (hfs4K : fs4.getD (c.nFacts * c.fstr) 0#64 = 0#64)
    (hfs4Div : sbnSlotWf fs4 (c.nFacts * c.fstr + 1) c.maxLimbs)
    (hfs4Oc : sbnSlotWf fs4 (c.nFacts * c.fstr + 1 + c.ss) c.maxLimbs)
    (hrValEq : rVal = (decodeSbnAt fs (idLe * c.fstr + 1 + c.ss) -
      tVal * decodeSbnAt fs (idDvd * c.fstr + 1 + c.ss)).emod gInt)
    (hfs4OcDec : decodeSbnAt fs4 (c.nFacts * c.fstr + 1 + c.ss) =
      decodeSbnAt fs (idLe * c.fstr + 1 + c.ss) + (if rVal = 0 then 0 else gInt - rVal))
    (hm4Re : (array64 mPtr ms3 ⋆ array64 facts fs4 ⋆ Rc) m13)
    (hOk : ∀ (ms4 fsE : List (BitVec 64)) (mF : Mem 64), ms4.length = 16 →
      fsE.length = fs.length → (array64 mPtr ms4 ⋆ array64 facts fsE ⋆ Rc) mF →
      BnMetaSameCfg ms0 ms4 → ms4.getD 3 0#64 = ms0.getD 3 0#64 →
      (ms4.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms4.getD 10 0#64 = ms3.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (∀ i, i < c.nFacts → (decodeBnFact fs c.nVars c.ss c.fstr i).holds ctx) →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X (eCopyLoop facts nVarsBv ssBv bleBv dstBv (eIdx mPtr 1#64 fun m1 =>
      Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun nf1 =>
      Expr.store (t := i64) (.var nf1.fst) (.var m1) (Expr.ret (.imm (t := i64) 1, ())))) m13 := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hssLe; have := c.h2ssLe
  have := c.hnv; have := c.hmf; have := c.hmfFstr; have := c.hfstr
  have hleDst := mul_step_le (k := c.fstr) hidLeLt
  have hdstBnd : c.nFacts * c.fstr + c.fstr ≤ fs.length := by
    have := mul_step_le (k := c.fstr) hnfLt; omega
  let ocOff := c.nFacts * c.fstr + 1 + c.ss
  let InvC : Tup Val [i64] → Mem 64 → Prop := fun ⟨v, ()⟩ mC => ∃ fsV : List (BitVec 64),
    v.toNat ≤ c.nVars ∧ fsV.length = fs.length ∧ (array64 mPtr ms3 ⋆ array64 facts fsV ⋆ Rc) mC ∧
    (∀ k, k < c.nFacts * c.fstr → fsV.getD k 0#64 = fs.getD k 0#64) ∧
    fsV.getD (c.nFacts * c.fstr) 0#64 = 0#64 ∧
    sbnSlotWf fsV (c.nFacts * c.fstr + 1) c.maxLimbs ∧
    sbnSlotWf fsV ocOff c.maxLimbs ∧
    decodeSbnAt fsV ocOff = decodeSbnAt fs4 ocOff ∧
    (∀ u, u < v.toNat → sbnSlotWf fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) c.maxLimbs ∧
      decodeSbnAt fsV (c.nFacts * c.fstr + 1 + (2 + u) * c.ss) =
        decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss))
  refine wp_loop_tup _ _ InvC (fun ⟨v, ()⟩ => c.nVars - v.toNat) ?_ ?_
  · rintro ⟨v, ⟨⟩⟩ mC ⟨fsV, hvLe, hfsVL, hmC, hLtV, hKV, hDivV, hOcV, hOcDecV, hDoneV⟩
    intro Jv hJv; refine wp_ult_jnz (fun hvLt' => ?_) (fun hvGe => ?_)
    · have hvLt : v.toNat < c.nVars := by rwa [hnvBv] at hvLt'
      let sOff := idLe * c.fstr + 1 + (2 + v.toNat) * c.ss
      let dOff := c.nFacts * c.fstr + 1 + (2 + v.toNat) * c.ss
      have h2vLe := mul_step_le (k := c.ss) (show 2 + v.toNat < c.nVars + 2 by omega)
      have h2vGe := Nat.mul_le_mul_right c.ss (show 2 ≤ 2 + v.toNat by omega)
      let srcP := facts + bleBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
      let dstP := facts + dstBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
      let srcSl := (fsV.drop sOff).take c.ss; let dstSl := (fsV.drop dOff).take c.ss
      have ⟨hsL, hsWf, hsDec⟩ := bn_slot_of_lt_dst fs fsV sOff c.maxLimbs c.ss
        (c.nFacts * c.fstr) c.hss (by omega) (by omega) hLtV
        (hfWfAll idLe hidLeLt (2 + v.toNat) (by omega))
      have hsL' : srcSl.length = c.ss := hsL
      have hdL : dstSl.length = c.ss := by
        simp only [dstSl, List.length_take, List.length_drop]; omega
      obtain ⟨Gf, hOut, hIn⟩ := bn_slice2_ex facts srcP dstP fsV sOff dOff c.ss (by omega)
        (by omega) (addr_slot_v facts bleBv ssBv v _ c.ss hblBv hssBv (by omega) c.hssLe
          (by omega)) (addr_slot_v facts dstBv ssBv v _ c.ss hdstBv hssBv (by omega) c.hssLe
          (by omega))
      have hmSl : (array64 srcP srcSl ⋆ array64 dstP dstSl ⋆ Gf ⋆ (array64 mPtr ms3 ⋆ Rc)) mC := by
        rw [hOut] at hmC; exact dt_sep_cl_in hmC
      have hsL2 : 2 ≤ srcSl.length := by rw [hsL]; omega
      have ⟨hs0, hs0', hs1⟩ := slot_idx01 srcSl hsL2; clear hmC
      dsimp only [srcP, dstP] at hmSl hOut hIn
      apply wp_eSlotV; apply wp_eSlotV
      generalize facts + bleBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64 = srcP'
        at hmSl hOut hIn ⊢
      generalize facts + dstBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64 = dstP'
        at hmSl hOut hIn ⊢
      sym => fsteps_nogrp; ftactic => {
  rename_i m1 d1 d1Eq hd1 hm1 m2 d2 d2Eq hd2 hm2
  have hd2Eq : d2 = srcSl.getD 0 0#64 :: srcSl.getD 1 0#64 :: dstSl.drop 2 := by
    rw [d2Eq, d1Eq, hs0', hs1]; exact list_set01_eq dstSl _ _ (by omega)
  have hsnLe : (srcSl.getD 1 0#64).toNat ≤ c.maxLimbs := by
    simpa only [Nat.zero_add] using hsWf.2.2.1
  rw [hd2Eq] at hm2; rw [hs1]; clear hm1 hmSl
  refine bn_copy_slot_to_slot_wp (body := dstSl.drop 2) hCopy
    (by simp only [List.length_drop]; omega) (by omega)
    (dt_sep_cl_cp hm2) fun m3 hm3 => ?_
  have ⟨_, hd'Wf, hd'Dec⟩ := sbn_slot_copy_wf srcSl dstSl c.maxLimbs c.hml64 hsWf (by omega)
  let sn := (srcSl.getD 1 0#64).toNat
  let dst' := srcSl.getD 0 0#64 :: srcSl.getD 1 0#64 ::
    ((srcSl.drop 2).take sn ++ (dstSl.drop 2).drop sn)
  have hd'L : dst'.length = c.ss := by
    simp only [dst', List.length_cons, List.length_append, List.length_drop,
      List.length_take_of_le (show sn ≤ (srcSl.drop 2).length by
        simp only [List.length_drop]; omega)]; omega
  have hdB : dOff + c.ss ≤ fsV.length := by omega
  let fs' := fsV.take dOff ++ dst' ++ fsV.drop (dOff + c.ss)
  have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
  sym => fsteps; ftactic =>
  refine hJv (v + 1#64, ()) m3 ⟨fs', by omega,
    by rw [list_splice_length fsV dst' dOff c.ss hdB hd'L, hfsVL],
    by dsimp only [fs']; rw [← hIn dst' hd'L]; exact dt_sep_cl_out hm3, fun k hk => by
      rw [list_splice_getD_lt fsV dst' dOff c.ss k hdB (by omega)]; exact hLtV k hk,
    by rw [list_splice_getD_lt fsV dst' dOff c.ss _ hdB (by omega)]; exact hKV,
    sbnSlotWf_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl (by omega)) hDivV,
    sbnSlotWf_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl (by omega)) hOcV,
    by rw [decodeSbnAt_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl (by omega))
      hOcV, hOcDecV], fun u hu => ?_⟩ (by dsimp only; omega)
  by_cases heq : u = v.toNat
  · subst heq
    exact ⟨sbnSlotWf_splice_self fsV dst' dOff c.maxLimbs c.ss c.hss hdB hd'L hd'Wf,
      by rw [decodeSbnAt_splice_self fsV dst' dOff c.maxLimbs c.ss c.hss hdB hd'L hd'Wf,
        hd'Dec, hsDec]⟩
  · have ⟨hwu, hdu⟩ := hDoneV u (by omega)
    have hdisj : c.nFacts * c.fstr + 1 + (2 + u) * c.ss + c.maxLimbs + 2 ≤ dOff := by
      have := mul_step_le (k := c.ss) (show 2 + u < 2 + v.toNat by omega); omega
    exact ⟨sbnSlotWf_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl hdisj) hwu,
      by rw [decodeSbnAt_splice_disjoint fsV dst' dOff c.ss _ c.maxLimbs hdB hd'L (Or.inl hdisj)
        hwu]; exact hdu⟩ }
    · have hvGe' : c.nVars ≤ v.toNat := by dsimp only at hvGe; omega
      have hEWf : bnFactSlotsWf fsV c.nVars c.maxLimbs c.ss c.fstr c.nFacts := fun k hk => by
        match k with
        | 0 => simpa only [Nat.zero_mul, Nat.add_zero] using hDivV
        | 1 => simpa only [Nat.one_mul] using hOcV
        | u + 2 => rw [show u + 2 = 2 + u by omega]; exact (hDoneV u (by omega)).1
      sym => fsteps; ftactic =>
      rename_i mF ms4 ms4Eq hms4L hmF
      have ⟨hms4L', hSame, hSp, hNf, hOff4⟩ := bn_meta_finish_set1 ms0 ms3 hms0L hms3L
        (by wnf_omega) hms3Pres
      rw [hnfBv] at ms4Eq; rw [← ms4Eq] at hms4L' hSame hSp hNf hOff4
      have ⟨hPresDec, hPresWf⟩ := bnFact_pres_of_lt_dst c fs fsV hfsVL (by wnf_omega) hLtV hfWfAll
      refine hOk ms4 fsV mF hms4L' hfsVL (by clear hmC; exact sep_assoc_l3 hmF)
        hSame hSp hNf hOff4 hPresDec
        (fun i hi => by
          by_cases hlt : i < c.nFacts; · exact hPresWf i hlt
          · rw [show i = c.nFacts by wnf_omega]; exact hEWf)
        (fun ctx hAll => (GrindScalarCoeff.bigNum c.nVars c.maxFacts 0 c.maxLimbs c.ss c.fstr
          c.cap c.astr).dvdtight_rule_holds ctx fs fsV idDvd idLe c.nFacts tVal gInt hgIntPos
          (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hkDvd]; rfl)
          (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hkLe]; rfl)
          (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hKV]; rfl)
          (hAll idDvd hidDvdLt) (hAll idLe hidLeLt) hgdDvd
          (fun u hu => by
            have hu' : u < c.nVars := hu
            unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu',
              Option.map_some, Option.getD_some]
            exact (hDoneV u (Nat.lt_of_lt_of_le hu' hvGe')).2)
          (fun u hu => by
            have hu' : u < c.nVars := hu
            unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu',
              Option.map_some, Option.getD_some]
            exact hDvdV u hu')
          (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
              rw [hOcDecV, hfs4OcDec, hrValEq]))
  · intro Jv hJv; sym => fsteps; ftactic =>
    exact hJv (0#64, ()) m13 ⟨fs4, Nat.zero_le _, hfs4L, hm4Re, hfs4Lt, hfs4K, hfs4Div, hfs4Oc,
      rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩

private theorem lia_dvdtight_bn_post_v {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {mPtr facts acc tmp0 tmp1 oneP tP gP remP nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv
      bdvdBv bleBv gnBv : BitVec 64}
    {ms0 ms3 fs asV t0V t1V oneXs tNeg gXs remV : List (BitVec 64)}
    {R : Mem 64 → Prop} {mV : Mem 64} {idDvd idLe : Nat} {tVal : Int}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hssBv : ssBv.toNat = c.ss)
    (hfstrBv : fstrBv.toNat = c.fstr) (hcapBv : capBv.toNat = c.cap)
    (hbdBv : bdvdBv.toNat = idDvd * c.fstr) (hblBv : bleBv.toNat = idLe * c.fstr)
    (hgnBv : gnBv = gXs.getD 1 0#64) (hidDvdLt : idDvd < c.nFacts) (hidLeLt : idLe < c.nFacts)
    (hidNe : idDvd ≠ idLe) (hnfLt : c.nFacts < c.maxFacts) (hms0L : ms0.length = 16)
    (hms3L : ms3.length = 16) (hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms0.getD k 0#64)
    (hfsL : fs.length = c.maxFacts * c.fstr) (hasVL : asV.length = (c.nVars + 1) * c.astr)
    (ht0VL : t0V.length = c.tstr) (ht1VL : t1V.length = c.tstr) (honeL : oneXs.length = c.tstr)
    (htNegL : tNeg.length = c.tstr) (hgL : gXs.length = c.tstr) (hremVL : remV.length = c.tstr)
    (honeWf : sbnSlotWf oneXs 0 c.maxLimbs) (honeV : decodeSbnAt oneXs 0 = 1)
    (htNegWf : sbnSlotWf tNeg 0 c.maxLimbs) (htNegV : decodeSbnAt tNeg 0 = -tVal)
    (hgWf : sbnSlotWf gXs 0 c.maxLimbs) (hg0 : gXs.getD 0 0#64 = 0#64)
    (hgIntPos : (0 : Int) < decodeSbnAt gXs 0)
    (hkDvd : fs.getD (idDvd * c.fstr) 0#64 = 2#64) (hkLe : fs.getD (idLe * c.fstr) 0#64 = 0#64)
    (hgdDvd : decodeSbnAt gXs 0 ∣ decodeSbnAt fs (idDvd * c.fstr + 1))
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hDvdV : ∀ u, u < c.nVars → decodeSbnAt gXs 0 ∣
      (decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss) -
        tVal * decodeSbnAt fs (idDvd * c.fstr + 1 + (2 + u) * c.ss)))
    (hmV : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asV ⋆ array64 tmp0 t0V ⋆
      array64 tmp1 t1V ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
      array64 remP remV ⋆ R) mV)
    (hFail : ∀ (fs' as' t0' t1' rm' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = asV.length → t0'.length = c.tstr →
      t1'.length = c.tstr → rm'.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
        array64 remP rm' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms4 fsE asC t0' t1' rm' : List (BitVec 64)) (mF : Mem 64), ms4.length = 16 →
      fsE.length = fs.length → asC.length = asV.length → t0'.length = c.tstr → t1'.length = c.tstr →
      rm'.length = c.tstr → (array64 mPtr ms4 ⋆ array64 facts fsE ⋆ array64 acc asC ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆
        array64 gP gXs ⋆ array64 remP rm' ⋆ R) mF → BnMetaSameCfg ms0 ms4 →
      ms4.getD 3 0#64 = ms0.getD 3 0#64 → (ms4.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms4.getD 10 0#64 = ms3.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (∀ i, i < c.nFacts → (decodeBnFact fs c.nVars c.ss c.fstr i).holds ctx) →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X (ePostV mPtr facts acc tmp0 tmp1 oneP tP gP remP
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv) mV := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hcap; have := c.hastr; have := c.h2ssLe
  have := c.hssLe; have := c.hcapLe; have := c.hmf; have := c.hmfFstr; have := c.hmlTstr
  have := c.htstrLe
  have has2Cap : 2 * (c.cap + 1) ≤ asV.length := by
    have := Nat.mul_le_mul_right c.astr (show 1 ≤ c.nVars + 1 by omega); omega
  have h1Bnd : idDvd * c.fstr + c.fstr ≤ fs.length := by
    have := mul_step_le (k := c.fstr) (show idDvd < c.maxFacts by omega); omega
  have h2Bnd : idLe * c.fstr + c.fstr ≤ fs.length := by
    have := mul_step_le (k := c.fstr) (show idLe < c.maxFacts by omega); omega
  unfold ePostV; sym => fsteps; ftactic =>
  rename_i m8 a1 a1Eq ha1 hm8 m9 a2 a2Eq ha2 hm9
  have ha2Eq : a2 = (asV.set 0 0#64).set (c.cap + 1) 0#64 := by rw [a2Eq, a1Eq, hcapBv]
  have ⟨ha2L', haccWf, hacc0⟩ := accBn_zero_write asV c.cap has2Cap
  rw [← ha2Eq] at ha2L' haccWf hacc0
  let c2Off := idLe * c.fstr + 1 + c.ss; let c1Off := idDvd * c.fstr + 1 + c.ss
  let c2P := facts + bleBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  let c1P := facts + bdvdBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  have hc2Eq := addr_slot_c facts bleBv ssBv (idLe * c.fstr) c.ss hblBv hssBv (by omega) c.hssLe
  obtain ⟨Gc, hCOut⟩ := bn_slice2_ne_ex facts c2P c1P fs c2Off c1Off c.ss (by
    simpa only [c1Off, c2Off, Nat.add_assoc] using
      bn_disj_fact_slots idDvd idLe c.fstr (1 + c.ss) c.ss hidNe (by omega)) (by omega) (by omega)
    hc2Eq (addr_slot_c facts bdvdBv ssBv (idDvd * c.fstr) c.ss hbdBv hssBv (by omega) c.hssLe)
  have ⟨hc2L, hc2Wf, hc2Dec⟩ := bn_slot_slice_wf_dec fs c2Off c.maxLimbs c.ss c.hss (by wnf_omega)
    (by simpa only [c2Off, Nat.one_mul] using hfWfAll idLe hidLeLt 1 (by wnf_omega))
  have ⟨hc1L, hc1Wf, hc1Dec⟩ := bn_slot_slice_wf_dec fs c1Off c.maxLimbs c.ss c.hss (by wnf_omega)
    (by simpa only [c1Off, Nat.one_mul] using hfWfAll idDvd hidDvdLt 1 (by wnf_omega))
  clear hm8 hmV
  refine lia_dvdtight_bn_acc_mod_pair hMulAcc hFinMod c (R := array64 mPtr ms3 ⋆ Gc ⋆ R) hcapBv
    (by wnf_omega) haccWf hacc0 honeL htNegL hgL hremVL ht0VL ht1VL hc2L hc1L
    honeWf honeV htNegWf htNegV hgWf hc2Wf hc1Wf (by rw [hCOut] at hm9; exact dt_sep_pv_am_in hm9)
    (fun as' rm' t0' t1' m' hal hrm h0 h1 hm' =>
      hFail fs as' t0' t1' rm' m' rfl (by wnf_omega) h0 h1
      hrm (by rw [hCOut]; exact dt_sep_pv_am_out hm')) ?_
  intro asC remC t0C t1C mC hasCL hremCL ht0CL ht1CL hremCWf hremCV hmC
  have hmCRe : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asC ⋆ array64 tmp0 t0C ⋆
      array64 tmp1 t1C ⋆ array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆
      array64 remP remC ⋆ R) mC := by rw [hCOut]; exact dt_sep_pv_am_out hmC
  have hnfNat : nfBv.toNat = c.nFacts := by rw [hnfBv, hnfEq]
  have ⟨hdstBv, hdstLt, hdstBnd⟩ := bn_fact_base_bounds nfBv fstrBv c fs.length hfstrBv
    (by omega) hfsL
  rw [hnfNat] at hdstBv hdstLt hdstBnd
  clear hm9 hmC; sym => fsteps_nogrp; ftactic =>
  rename_i m10 fs1 fs1Eq hfs1L hm10 m11 fs2 fs2Eq hfs2L hm11 m12 fs3 fs3Eq hfs3L hm12
  have hfs3Eq : fs3 = ((fs.set (c.nFacts * c.fstr) 0#64).set (c.nFacts * c.fstr + 1) 0#64).set
      (c.nFacts * c.fstr + 2) 0#64 := by rw [fs3Eq, fs2Eq, fs1Eq, hnfNat, hfstrBv]
  have ⟨h3L, h3Lt, _, h3K, h3Div⟩ := bnFact_set_kind_div0 c fs 0#64 hdstBnd
  rw [← hfs3Eq] at h3L h3Lt h3K h3Div; have hleDst := mul_step_le (k := c.fstr) hidLeLt
  let dstBv := nfBv * fstrBv
  let ocOff := c.nFacts * c.fstr + 1 + c.ss
  let ocP := facts + dstBv * 8#64 + 1#64 * 8#64 + ssBv * 8#64
  obtain ⟨Go, hOOut, hOIn⟩ := bn_slice2_ex facts c2P ocP fs3 c2Off ocOff c.ss
    (by wnf_omega) (by wnf_omega)
    hc2Eq (addr_slot_c facts dstBv ssBv (c.nFacts * c.fstr) c.ss hdstBv hssBv hdstLt c.hssLe)
  let c2Sl3 := (fs3.drop c2Off).take c.ss; let ocSl := (fs3.drop ocOff).take c.ss
  have hocSlL : ocSl.length = c.ss := by
    simp only [ocSl, List.length_take, List.length_drop]; wnf_omega
  have ⟨hc23L, hc23Wf, hc23Dec⟩ := bn_slot_of_lt_dst fs fs3 c2Off c.maxLimbs c.ss
    (c.nFacts * c.fstr) c.hss (by wnf_omega) (by wnf_omega) h3Lt
    (by simpa only [c2Off, Nat.one_mul] using hfWfAll idLe hidLeLt 1 (by wnf_omega))
  rw [hc2Dec, hc1Dec] at hremCV
  let rVal := (decodeSbnAt fs c2Off - tVal * decodeSbnAt fs c1Off).emod (decodeSbnAt gXs 0)
  have hr0 := Int.emod_nonneg (decodeSbnAt fs c2Off - tVal * decodeSbnAt fs c1Off)
    (Int.ne_of_gt hgIntPos)
  have hrLt := Int.emod_lt_of_pos (decodeSbnAt fs c2Off - tVal * decodeSbnAt fs c1Off) hgIntPos
  let R1 : Mem 64 → Prop := array64 mPtr ms3 ⋆ array64 acc asC ⋆ array64 oneP oneXs ⋆
    array64 tP tNeg ⋆ Go ⋆ R
  have hmOc0 : (array64 c2P c2Sl3 ⋆ array64 ocP ocSl ⋆ array64 gP gXs ⋆ array64 remP remC ⋆
      array64 tmp0 t0C ⋆ array64 tmp1 t1C ⋆ R1) m12 := by
    rw [hOOut] at hm12; dsimp only [R1]; clear hm10 hm11 hmCRe; exact dt_sep_pv_oc_in hm12
  clear hm10 hm11 hm12 hmCRe
  refine lia_dvdtight_bn_oc_tail hCopy hSub hAddS c hmlBv hgnBv hc23L hocSlL hgL hremCL ht0CL ht1CL
    hc23Wf hgWf hg0 hremCWf hremCV hr0 hrLt hmOc0
    (fun oc' t0' t1' rm' m' hoc' ht0' ht1' hrm' hm' =>
      hFail (fs3.take ocOff ++ oc' ++ fs3.drop (ocOff + c.ss)) asC t0' t1' rm' m'
        (by rw [list_splice_length fs3 oc' ocOff c.ss (by omega) hoc', h3L]) (by omega) ht0' ht1'
        hrm' (by dsimp only [R1] at hm'; rw [← hOIn oc' hoc']; exact dt_sep_pv_oc_fail hm')) ?_
  intro oc' rem' t0' t1' m13 hoc'L hrem'L ht0'L ht1'L hoc'Wf hoc'Dec hm13
  let fs4 := fs3.take ocOff ++ oc' ++ fs3.drop (ocOff + c.ss)
  have hfs4L : fs4.length = fs.length := (list_splice_length fs3 oc' ocOff c.ss (by omega)
    hoc'L).trans h3L
  have hfs4Lt : ∀ k, k < c.nFacts * c.fstr → fs4.getD k 0#64 = fs.getD k 0#64 := fun k hk =>
    (list_splice_getD_lt fs3 oc' ocOff c.ss k (by omega) (by omega)).trans (h3Lt k hk)
  have hfs4K : fs4.getD (c.nFacts * c.fstr) 0#64 = 0#64 :=
    (list_splice_getD_lt fs3 oc' ocOff c.ss _ (by omega) (by omega)).trans h3K
  have hfs4Div := sbnSlotWf_splice_disjoint fs3 oc' ocOff c.ss _ c.maxLimbs (by omega) hoc'L
    (Or.inl (by omega)) h3Div
  have hfs4Oc := sbnSlotWf_splice_self fs3 oc' ocOff c.maxLimbs c.ss c.hss (by omega) hoc'L hoc'Wf
  have hfs4OcDec : decodeSbnAt fs4 ocOff =
      decodeSbnAt fs c2Off + (if rVal = 0 then 0 else decodeSbnAt gXs 0 - rVal) := by
    rw [decodeSbnAt_splice_self fs3 oc' ocOff c.maxLimbs c.ss c.hss (by omega) hoc'L hoc'Wf,
      hoc'Dec, hc23Dec]
  let Rc : Mem 64 → Prop := array64 acc asC ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
    array64 oneP oneXs ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆ R
  have hm4Re : (array64 mPtr ms3 ⋆ array64 facts fs4 ⋆ Rc) m13 := by
    dsimp only [fs4, Rc]; dsimp only [R1] at hm13; rw [← hOIn oc' hoc'L]
    exact dt_sep_pv_copy_in hm13
  exact lia_dvdtight_bn_copy_loop hCopy c hnvBv hnfBv hnfEq hssBv hblBv hdstBv
    hidDvdLt hidLeLt hnfLt hms0L hms3L hms3Pres hfsL hfs4L hgIntPos hkDvd hkLe hgdDvd hfWfAll
    hDvdV hfs4Lt hfs4K hfs4Div hfs4Oc rfl hfs4OcDec hm4Re
    (fun ms4 fsE mF hms4L hfsEL hmF hSame hSp hNf hOff4 hPresDec hPresWf hSnd =>
      hOk ms4 fsE asC t0' t1' rem' mF hms4L hfsEL (by omega) ht0'L ht1'L hrem'L
        (by dsimp only [Rc] at hmF; exact dt_sep_pv_done hmF)
        hSame hSp hNf hOff4 hPresDec hPresWf hSnd)

/-! ## 3. Variable Loop, Divisibility Check & Top-Level `lia_dvdtight_bn_wp` -/

private theorem lia_dvdtight_bn_v_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {mPtr facts acc tmp0 tmp1 oneP tP gP remP nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv
      bdvdBv bleBv gnBv : BitVec 64}
    {ms0 ms3 fs as0 t01 t11 t5 tNeg gXs t4 : List (BitVec 64)}
    {R : Mem 64 → Prop} {mN : Mem 64} {idDvd idLe : Nat} {tVal : Int}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hssBv : ssBv.toNat = c.ss)
    (hfstrBv : fstrBv.toNat = c.fstr) (hcapBv : capBv.toNat = c.cap)
    (hbdBv : bdvdBv.toNat = idDvd * c.fstr) (hblBv : bleBv.toNat = idLe * c.fstr)
    (hgnBv : gnBv = gXs.getD 1 0#64) (hidDvdLt : idDvd < c.nFacts) (hidLeLt : idLe < c.nFacts)
    (hidNe : idDvd ≠ idLe) (hnfLt : c.nFacts < c.maxFacts) (hms0L : ms0.length = 16)
    (hms3L : ms3.length = 16) (hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms0.getD k 0#64)
    (hfsL : fs.length = c.maxFacts * c.fstr) (has0L : as0.length = (c.nVars + 1) * c.astr)
    (ht01L : t01.length = c.tstr) (ht11L : t11.length = c.tstr) (ht5L : t5.length = c.tstr)
    (htNegL : tNeg.length = c.tstr) (hgL : gXs.length = c.tstr) (ht4L : t4.length = c.tstr)
    (htNegWf : sbnSlotWf tNeg 0 c.maxLimbs) (htNegV : decodeSbnAt tNeg 0 = -tVal)
    (hgWf : sbnSlotWf gXs 0 c.maxLimbs) (hg0 : gXs.getD 0 0#64 = 0#64)
    (hgIntPos : (0 : Int) < decodeSbnAt gXs 0)
    (hkDvd : fs.getD (idDvd * c.fstr) 0#64 = 2#64) (hkLe : fs.getD (idLe * c.fstr) 0#64 = 0#64)
    (hgdDvd : decodeSbnAt gXs 0 ∣ decodeSbnAt fs (idDvd * c.fstr + 1))
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hmN : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as0 ⋆ array64 tmp0 t01 ⋆
      array64 tmp1 t11 ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ R) mN)
    (hFail : ∀ (fs' as' t0' t1' rm' o' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as0.length → t0'.length = c.tstr →
      t1'.length = c.tstr → rm'.length = c.tstr → o'.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP rm' ⋆
        array64 oneP o' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms4 fsE asC t0' t1' rm' o' : List (BitVec 64)) (mF : Mem 64), ms4.length = 16 →
      fsE.length = fs.length → asC.length = as0.length → t0'.length = c.tstr → t1'.length = c.tstr →
      rm'.length = c.tstr → o'.length = c.tstr →
      (array64 mPtr ms4 ⋆ array64 facts fsE ⋆ array64 acc asC ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP rm' ⋆
        array64 oneP o' ⋆ R) mF → BnMetaSameCfg ms0 ms4 →
      ms4.getD 3 0#64 = ms0.getD 3 0#64 → (ms4.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms4.getD 10 0#64 = ms3.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (∀ i, i < c.nFacts → (decodeBnFact fs c.nVars c.ss c.fstr i).holds ctx) →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X (eVLoop mPtr facts acc tmp0 tmp1 oneP tP gP remP
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv) mN := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hcap; have := c.hastr
  have := c.hssLe; have := c.hcapLe; have := c.hmlTstr; have := c.htstrLe; have := c.hnv
  have := c.hmf; have := c.hmfFstr; have := c.hfstr
  have hbdBnd : idDvd * c.fstr + c.fstr ≤ fs.length := by
    have := mul_step_le (k := c.fstr) (show idDvd < c.maxFacts by omega); omega
  have hblBnd : idLe * c.fstr + c.fstr ≤ fs.length := by
    have := mul_step_le (k := c.fstr) (show idLe < c.maxFacts by omega); omega
  have has2Cap : 2 * (c.cap + 1) ≤ as0.length := by
    have := Nat.mul_le_mul_right c.astr (show 1 ≤ c.nVars + 1 by omega); omega
  unfold eVLoop; sym => fsteps_nogrp; ftactic =>
  rename_i m5 o1 o1Eq ho1 hm5 m6 o2 o2Eq ho2 hm6 m7 oneXs oneEq honeL hm7
  have honeEq' : oneXs = ((t5.set 0 0#64).set 1 1#64).set 2 1#64 := by rw [oneEq, o2Eq, o1Eq]
  have ⟨honeWf, honeV⟩ := sbnSlotWf_u64_pos t5 1#64 c.maxLimbs c.hml1 (by omega) (by decide)
  rw [← honeEq'] at honeWf honeV; clear hm5 hm6 hmN
  let InvV : Tup Val [i64] → Mem 64 → Prop := fun ⟨v, ()⟩ mV =>
    ∃ asV t0V t1V remV : List (BitVec 64), v.toNat ≤ c.nVars ∧ asV.length = as0.length ∧
      t0V.length = c.tstr ∧ t1V.length = c.tstr ∧ remV.length = c.tstr ∧
      (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asV ⋆ array64 tmp0 t0V ⋆
        array64 tmp1 t1V ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP remV ⋆
        array64 oneP oneXs ⋆ R) mV ∧
      (∀ u, u < v.toNat → decodeSbnAt gXs 0 ∣
        (decodeSbnAt fs (idLe * c.fstr + 1 + (2 + u) * c.ss) -
          tVal * decodeSbnAt fs (idDvd * c.fstr + 1 + (2 + u) * c.ss)))
  refine wp_loop_tup _ _ InvV (fun ⟨v, ()⟩ => c.nVars - v.toNat) ?_ ?_
  · rintro ⟨v, ⟨⟩⟩ mV ⟨asV, t0V, t1V, remV, hvLe, hasVL, ht0VL, ht1VL, hremVL, hmV, hDvdV⟩
    intro Jv hJv; refine wp_ult_jnz (fun hvLt' => ?_) (fun hvGe => ?_)
    · have hvLt : v.toNat < c.nVars := by rwa [hnvBv] at hvLt'
      sym => fsteps_nogrp; ftactic => {
  rename_i m8 a1 a1Eq ha1 hm8 m9 a2 a2Eq ha2 hm9
  have ha2Eq : a2 = (asV.set 0 0#64).set (c.cap + 1) 0#64 := by rw [a2Eq, a1Eq, hcapBv]
  have ⟨ha2L', haccWf, hacc0⟩ := accBn_zero_write asV c.cap (by omega)
  rw [← ha2Eq] at ha2L' haccWf hacc0
  let off2 := idLe * c.fstr + 1 + (2 + v.toNat) * c.ss
  let off1 := idDvd * c.fstr + 1 + (2 + v.toNat) * c.ss
  have h2vLe := mul_step_le (k := c.ss) (show 2 + v.toNat < c.nVars + 2 by omega)
  have hdisj : off2 + c.ss ≤ off1 ∨ off1 + c.ss ≤ off2 := by
    simpa only [off1, off2, Nat.add_assoc] using
      bn_disj_fact_slots idDvd idLe c.fstr (1 + (2 + v.toNat) * c.ss) c.ss hidNe (by omega)
  let a2P := facts + bleBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
  let a1P := facts + bdvdBv * 8#64 + 1#64 * 8#64 + (2#64 + v) * ssBv * 8#64
  obtain ⟨Gf, hOut⟩ := bn_slice2_ne_ex facts a2P a1P fs off2 off1 c.ss hdisj (by omega) (by omega)
    (addr_slot_v facts bleBv ssBv v _ c.ss hblBv hssBv (by omega) c.hssLe (by omega))
    (addr_slot_v facts bdvdBv ssBv v _ c.ss hbdBv hssBv (by omega) c.hssLe (by omega))
  have ⟨hs2L, hs2Wf, hs2Dec⟩ := bn_slot_slice_wf_dec fs off2 c.maxLimbs c.ss c.hss (by omega)
    (hfWfAll idLe hidLeLt (2 + v.toNat) (by omega))
  have ⟨hs1L, hs1Wf, hs1Dec⟩ := bn_slot_slice_wf_dec fs off1 c.maxLimbs c.ss c.hss (by omega)
    (hfWfAll idDvd hidDvdLt (2 + v.toNat) (by omega))
  clear hm8 hmV
  refine lia_dvdtight_bn_acc_mod_pair hMulAcc hFinMod c (R := array64 mPtr ms3 ⋆ Gf ⋆ R) hcapBv
    (by omega) haccWf hacc0 (by omega) htNegL hgL hremVL ht0VL ht1VL hs2L hs1L
    honeWf honeV htNegWf htNegV hgWf hs2Wf hs1Wf (by rw [hOut] at hm9; exact dt_sep_vl_am_in hm9)
    (fun as' rm' t0' t1' m' hal hrm h0 h1 hm' => hFail fs as' t0' t1' rm' oneXs m' rfl (by omega)
      h0 h1 hrm (by omega) (by rw [hOut]; exact dt_sep_vl_am_out hm')) ?_
  intro as' rem' t0' t1' m10 has'L hrem'L ht0'L ht1'L hrem'Wf hrem'V hm10
  have hm10Re : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as' ⋆ array64 tmp0 t0' ⋆
      array64 tmp1 t1' ⋆ array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP rem' ⋆
      array64 oneP oneXs ⋆ R) m10 := by rw [hOut]; exact dt_sep_vl_am_out hm10
  have ⟨_, _, hrm1⟩ := slot_idx01 rem' (by omega); clear hm9 hm10; sym =>
    fsteps
    · ftactic =>
        exact hFail fs as' t0' t1' rem' oneXs m10 rfl (by omega) ht0'L ht1'L hrem'L (by omega)
          hm10Re
    · ftactic =>
        have hr0 : (rem'.getD 1 0#64).toNat = 0 := by rw [hrm1] at hc; rw [hc]; rfl
        have hmod0 : (decodeSbnAt fs off2 - tVal * decodeSbnAt fs off1).emod
            (decodeSbnAt gXs 0) = 0 := by
          rw [← hs2Dec, ← hs1Dec, ← hrem'V]; exact sbnSlot_zero_dec rem' c.maxLimbs hrem'Wf hr0
        have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
        refine hJv (v + 1#64, ()) m10 ⟨as', t0', t1', rem', by omega, by omega, ht0'L, ht1'L,
          hrem'L, hm10Re, fun u hu => ?_⟩ (by dsimp only; omega)
        by_cases heq : u = v.toNat
        · subst heq; exact dvd_of_emod_zero hmod0
        · exact hDvdV u (by omega) }
    · clear hm7; have hvGe' : c.nVars ≤ v.toNat := by dsimp only at hvGe; omega
      refine lia_dvdtight_bn_post_v hCopy hSub hAddS hMulAcc hFinMod c
        (asV := asV) (t0V := t0V) (t1V := t1V) (remV := remV) (R := R)
        hnvBv hnfBv hnfEq hmlBv hssBv hfstrBv hcapBv hbdBv hblBv hgnBv hidDvdLt hidLeLt hidNe hnfLt
        hms0L hms3L hms3Pres hfsL (by omega) ht0VL ht1VL (by omega) htNegL hgL hremVL honeWf honeV
        htNegWf htNegV hgWf hg0 hgIntPos hkDvd hkLe hgdDvd hfWfAll
        (fun u hu => hDvdV u (by omega)) (dt_sep_vl_post_in hmV)
        (fun fs' as' t0' t1' rm' m' hfl hal h0 h1 hrm hm' =>
          hFail fs' as' t0' t1' rm' oneXs m' hfl (by omega) h0 h1 hrm (by omega)
            (dt_sep_vl_post_out hm'))
        (fun ms4 fsE asC t0' t1' rm' mF hms4L hfsEL hasCL ht0' ht1' hrm' hmF hSame hSp hNf hOff4
            hPresDec hPresWf hSnd =>
          hOk ms4 fsE asC t0' t1' rm' oneXs mF hms4L hfsEL (by omega) ht0' ht1' hrm' (by omega)
            (dt_sep_vl_post_out hmF) hSame hSp hNf hOff4 hPresDec hPresWf hSnd)
  · intro Jv hJv; sym => fsteps; ftactic =>
    exact hJv (0#64, ()) m7 ⟨as0, t01, t11, t4, Nat.zero_le _, rfl, ht01L, ht11L, ht4L,
      dt_sep_vl_init hm7, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩

private theorem lia_dvdtight_bn_after_kind {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {mPtr facts acc tmp0 tmp1 oneP tP gP remP nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv
      bdvdBv bleBv gnBv : BitVec 64}
    {ms0 ms3 fs as0 t0 t1 tXs gXs t4 t5 : List (BitVec 64)}
    {R : Mem 64 → Prop} {m3 : Mem 64} {idDvd idLe : Nat}
    (hnvBv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms0.getD 1 0#64)
    (hnfEq : (ms0.getD 1 0#64).toNat = c.nFacts)
    (hmlBv : maxLimbsBv.toNat = c.maxLimbs) (hssBv : ssBv.toNat = c.ss)
    (hfstrBv : fstrBv.toNat = c.fstr) (hcapBv : capBv.toNat = c.cap)
    (hbdBv : bdvdBv.toNat = idDvd * c.fstr) (hblBv : bleBv.toNat = idLe * c.fstr)
    (hgnBv : gnBv = gXs.getD 1 0#64) (hidDvdLt : idDvd < c.nFacts) (hidLeLt : idLe < c.nFacts)
    (hidNe : idDvd ≠ idLe) (hnfLt : c.nFacts < c.maxFacts) (hms0L : ms0.length = 16)
    (hms3L : ms3.length = 16) (hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms0.getD k 0#64)
    (hfsL : fs.length = c.maxFacts * c.fstr) (has0L : as0.length = (c.nVars + 1) * c.astr)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr) (htXsL : tXs.length = c.tstr)
    (hgL : gXs.length = c.tstr) (ht4L : t4.length = c.tstr) (ht5L : t5.length = c.tstr)
    (htWf : sbnSlotWf tXs 0 c.maxLimbs) (hgWf : sbnSlotWf gXs 0 c.maxLimbs)
    (hg0 : gXs.getD 0 0#64 = 0#64) (hgnPos : 0 < gnBv.toNat)
    (hkDvd : fs.getD (idDvd * c.fstr) 0#64 = 2#64) (hkLe : fs.getD (idLe * c.fstr) 0#64 = 0#64)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hm3 : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as0 ⋆ array64 tmp0 t0 ⋆
      array64 tmp1 t1 ⋆ array64 tP tXs ⋆ array64 gP gXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ R) m3)
    (hFail : ∀ (fs' as' t0' t1' t' rm' o' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as0.length → t0'.length = c.tstr →
      t1'.length = c.tstr → t'.length = c.tstr → rm'.length = c.tstr → o'.length = c.tstr →
      (array64 mPtr ms3 ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tP t' ⋆ array64 gP gXs ⋆ array64 remP rm' ⋆
        array64 oneP o' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms4 fsE asC t0' t1' t' rm' o' : List (BitVec 64)) (mF : Mem 64), ms4.length = 16 →
      fsE.length = fs.length → asC.length = as0.length → t0'.length = c.tstr → t1'.length = c.tstr →
      t'.length = c.tstr → rm'.length = c.tstr → o'.length = c.tstr →
      (array64 mPtr ms4 ⋆ array64 facts fsE ⋆ array64 acc asC ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 tP t' ⋆ array64 gP gXs ⋆ array64 remP rm' ⋆
        array64 oneP o' ⋆ R) mF → BnMetaSameCfg ms0 ms4 →
      ms4.getD 3 0#64 = ms0.getD 3 0#64 → (ms4.getD 1 0#64).toNat = (ms0.getD 1 0#64).toNat + 1 →
      ms4.getD 10 0#64 = ms3.getD 10 0#64 →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (∀ i, i < c.nFacts → (decodeBnFact fs c.nVars c.ss c.fstr i).holds ctx) →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X (eAfterKind mPtr facts acc tmp0 tmp1 oneP tP gP remP
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvdBv bleBv gnBv) m3 := by
  have := c.hml1; have := c.hml64; have := c.hss; have := c.hmlTstr; have := c.htstrLe
  have := c.h2ssLe; have := c.hmf; have := c.hmfFstr; have := c.htstr
  have hbdBnd : idDvd * c.fstr + c.fstr ≤ fs.length := by
    have := mul_step_le (k := c.fstr) (show idDvd < c.maxFacts by omega); omega
  have ⟨_, hgnLe, _, _, _, hgDec0⟩ := decodeSbnAt_eq_of_wf gXs c.maxLimbs hgWf
  have hgnLe' : gnBv.toNat ≤ c.maxLimbs := by rw [hgnBv]; exact hgnLe
  have ⟨hgMsb, hgMagPos, _⟩ := sbnSlot_msb_nz gXs c.maxLimbs hgWf (by rw [← hgnBv]; exact hgnPos)
  let gMag := limbsVal ((gXs.drop 2).take gnBv.toNat)
  have hgVal : decodeSbnAt gXs 0 = Int.ofNat gMag := by
    rw [hgDec0]; have h0n : (gXs.getD 0 0#64).toNat = 0 := by rw [hg0]; rfl
    simp only [h0n, ↓reduceIte, gMag, hgnBv]
  have hgIntPos : (0 : Int) < decodeSbnAt gXs 0 := by
    rw [hgVal]; exact Int.ofNat_lt.mpr (by dsimp only [gMag]; rw [hgnBv]; exact hgMagPos)
  have fail3 : Q (0#64, ()) m3 := hFail fs as0 t0 t1 tXs t4 t5 m3 rfl rfl ht0L ht1L htXsL ht4L ht5L
    hm3
  let dOff := idDvd * c.fstr + 1; let dSlotP := facts + bdvdBv * 8#64 + 1#64 * 8#64
  let dSl := (fs.drop dOff).take c.ss
  have ⟨hdSlL, hdSlWf, hdSlDec⟩ := bn_slot_slice_wf_dec fs dOff c.maxLimbs c.ss c.hss (by omega)
    (by simpa only [dOff, Nat.zero_mul, Nat.add_zero] using hfWfAll idDvd hidDvdLt 0 (by omega))
  have hdSlL' : dSl.length = c.ss := hdSlL
  obtain ⟨Gd, hDOut, _⟩ := bn_slice1_ex facts dSlotP fs dOff c.ss (by omega)
    (addr_slot_d facts bdvdBv _ hbdBv (by omega))
  let RD : Mem 64 → Prop := array64 gP gXs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      (array64 mPtr ms3 ⋆ array64 acc as0 ⋆ array64 tP tXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ Gd ⋆ R)
  have hmD : (array64 dSlotP dSl ⋆ array64 gP gXs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      (array64 mPtr ms3 ⋆ array64 acc as0 ⋆ array64 tP tXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ Gd ⋆ R)) m3 := by rw [hDOut] at hm3; exact dt_sep_ak_d_in hm3
  clear hm3; dsimp only [dSlotP] at hmD hDOut
  unfold eAfterKind; apply wp_eSlotD
  generalize facts + bdvdBv * 8#64 + 1#64 * 8#64 = dP at hmD hDOut ⊢
  refine wp_load_idx (xs := dSl) (R := RD) (idx := 0) rfl (by omega) (by decide)
    (dt_sep_ak_d_ld hmD) ?_
  refine wp_ne_imm_jnz (fun _ => fail3) (fun hdNeg0 => ?_)
  refine wp_load_idx (xs := dSl) (R := RD) (idx := 1) rfl (by omega) (by decide)
    (dt_sep_ak_d_ld hmD) ?_
  refine wp_eq_imm_jnz (fun _ => fail3) (fun hdnNe => ?_)
  apply wp_eIdx_tup
  refine wp_load_idx (xs := dSl) (R := RD) (idx := 1) rfl (by omega) (by decide)
    (dt_sep_ak_d_ld hmD) ?_
  have hdnPos : 0 < (dSl.getD 1 0#64).toNat := bv64_toNat_pos_of_ne hdnNe
  have ⟨_, hdnLe, _, _, _, hdDec0⟩ := decodeSbnAt_eq_of_wf dSl c.maxLimbs hdSlWf
  let dMag := limbsVal ((dSl.drop 2).take (dSl.getD 1 0#64).toNat)
  refine bn_divmod_slots_wp hDivMod hdnPos hgnPos (by omega) (by omega) (by omega) (by omega)
    (by rw [hgnBv]; exact hgMsb) hmD fun t01 t11 m4 ht01 ht11 _ hrV hm4 => ?_
  have hm4Re : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as0 ⋆ array64 tmp0 t01 ⋆
      array64 tmp1 t11 ⋆ array64 tP tXs ⋆ array64 gP gXs ⋆ array64 remP t4 ⋆
      array64 oneP t5 ⋆ R) m4 := by
    simp only [arg_val_var] at hm4; rw [hDOut]; exact dt_sep_ak_d_out hm4
  clear hmD hm4
  apply bn_trim_wp hTrim (xs := t11) (R := array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as0 ⋆
      array64 tmp0 t01 ⋆ array64 tP tXs ⋆ array64 gP gXs ⋆ array64 remP t4 ⋆ array64 oneP t5 ⋆ R)
    (by omega) (dt_sep_ak_trim hm4Re)
  refine wp_ne_imm_jnz (fun _ => hFail fs as0 t01 t11 tXs t4 t5 m4 rfl rfl (by omega) (by omega)
    htXsL ht4L ht5L hm4Re) (fun hTrim0 => ?_)
  have hdRem0 := mod_eq0_of_trim0 t11 gnBv.toNat dMag gMag (by omega) (by omega) hrV hTrim0
  have hgdDvd : decodeSbnAt gXs 0 ∣ decodeSbnAt fs dOff := by
    have h0d : (dSl.getD 0 0#64).toNat = 0 := by rw [hdNeg0]; rfl
    rw [hgVal, ← hdSlDec, hdDec0]; simp only [h0d, ↓reduceIte]
    refine ⟨Int.ofNat (dMag / gMag), ?_⟩
    have hdm : gMag * (dMag / gMag) = dMag := by have := Nat.div_add_mod dMag gMag; omega
    change (dMag : Int) = (gMag : Int) * ((dMag / gMag : Nat) : Int); rw [← Int.natCast_mul, hdm]
  let tVal := decodeSbnAt tXs 0
  refine wp_join_unit _ _ (fun mN => ∃ tNeg : List (BitVec 64), tNeg.length = c.tstr ∧
    sbnSlotWf tNeg 0 c.maxLimbs ∧ decodeSbnAt tNeg 0 = -tVal ∧
    (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as0 ⋆ array64 tmp0 t01 ⋆ array64 tmp1 t11 ⋆
      array64 tP tNeg ⋆ array64 gP gXs ⋆ array64 remP t4 ⋆ array64 oneP t5 ⋆ R) mN) ?_ ?_
  · rintro mN ⟨tNeg, htNegL, htNegWf, htNegV, hmN⟩
    exact lia_dvdtight_bn_v_loop hCopy hSub hAddS hMulAcc hFinMod c hnvBv hnfBv hnfEq hmlBv hssBv
      hfstrBv hcapBv hbdBv hblBv hgnBv hidDvdLt hidLeLt hidNe hnfLt hms0L hms3L hms3Pres hfsL has0L
      (by omega) (by omega) ht5L htNegL hgL ht4L htNegWf htNegV hgWf hg0 hgIntPos hkDvd hkLe
      hgdDvd hfWfAll hmN
      (fun fs' as' t0' t1' rm' o' m' hfl hal h0 h1 hrm ho hm' =>
        hFail fs' as' t0' t1' tNeg rm' o' m' hfl hal h0 h1 htNegL hrm ho hm')
      (fun ms4 fsE asC t0' t1' rm' o' mF hms4L hfsEL hasCL ht0' ht1' hrm' ho' hmF hSame hSp hNf
          hOff4 hPresDec hPresWf hSnd =>
        hOk ms4 fsE asC t0' t1' tNeg rm' o' mF hms4L hfsEL hasCL ht0' ht1' htNegL hrm' ho' hmF hSame
          hSp hNf hOff4 hPresDec hPresWf hSnd)
  · intro Jneg hJneg; have ⟨ht0, ht0', ht1⟩ := slot_idx01 tXs (by omega); sym =>
      fsteps
      · ftactic =>
          rename_i m5 tNeg tNegEq htNegL hm5
          have htPos : 0 < (tXs.getD 1 0#64).toNat := by rw [ht1] at hc; exact hc
          have htEq : tNeg = tXs.set 0 (tXs.getD 0 0#64 ^^^ 1#64) := by rw [tNegEq, ht0]
          have ⟨hl, hwf, hdec⟩ := sbn_slot_neg_xor1 tXs c.maxLimbs htWf htPos
          rw [← htEq] at hl hwf hdec
          exact hJneg m5 ⟨tNeg, by wnf_omega, hwf, hdec, by clear hm4Re; exact dt_sep_vl_init hm5⟩
      · ftactic =>
          have htZ : (tXs.getD 1 0#64).toNat = 0 := by
            rw [ht1] at hc; change ¬ 0 < _ at hc; wnf_omega
          have htv0 : tVal = 0 := sbnSlot_zero_dec tXs c.maxLimbs htWf htZ
          exact hJneg m4 ⟨tXs, htXsL, htWf, by change tVal = -tVal; rw [htv0]; rfl, hm4Re⟩

private theorem lia_dvdtight_bn_main {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) (c : DivCfg)
    {cert cwords mPtr facts acc tmp tmp1P tSlot gSlot remSlot oneSlot
      nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv idDvdBv idLeBv : BitVec 64}
    {cs ms ms1 fs as t0 t1 t2 t3 t4 t5 : List (BitVec 64)} {R : Mem 64 → Prop} {m1 : Mem 64}
    {off0 : Nat}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hcnv : nVarsBv.toNat = c.nVars) (hnfBv : nfBv = ms.getD 1 0#64)
    (hcnf : (ms.getD 1 0#64).toNat = c.nFacts) (hcml : maxLimbsBv.toNat = c.maxLimbs)
    (hcss : ssBv.toNat = c.ss) (hcfstr : fstrBv.toNat = c.fstr) (hccap : capBv.toNat = c.cap)
    (hmsL : ms.length = 16) (hms1L : ms1.length = 16)
    (hms1Pres : ∀ k, k < 16 → k ≠ 10 → ms1.getD k 0#64 = ms.getD k 0#64)
    (hms1Off : (ms1.getD 10 0#64).toNat = off0 + 2)
    (hoff0 : off0 = (ms.getD 10 0#64).toNat) (hoff2Le : off0 + 2 ≤ cs.length)
    (hnfLt : c.nFacts < c.maxFacts) (hidDvdLt : idDvdBv.toNat < c.nFacts)
    (hidLeLt : idLeBv.toNat < c.nFacts)
    (hfsLC : fs.length = c.maxFacts * c.fstr) (hasLC : as.length = (c.nVars + 1) * c.astr)
    (ht0L : t0.length = c.tstr) (ht1L : t1.length = c.tstr) (ht2L : t2.length = c.tstr)
    (ht3L : t3.length = c.tstr) (ht4L : t4.length = c.tstr) (ht5L : t5.length = c.tstr)
    (hfWfAll : ∀ i, i < c.nFacts → bnFactSlotsWf fs c.nVars c.maxLimbs c.ss c.fstr i)
    (hm1 : (array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 tSlot t2 ⋆ array64 gSlot t3 ⋆ array64 remSlot t4 ⋆
      array64 oneSlot t5 ⋆ (array64 cert cs ⋆ R)) m1)
    (hFailT : ∀ (ms' fs' as' a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → a0.length = c.tstr →
      a1.length = c.tstr → a2.length = c.tstr → a3.length = c.tstr → a4.length = c.tstr →
      a5.length = c.tstr →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ array64 tmp a0 ⋆ array64 tmp1P a1 ⋆
        array64 tSlot a2 ⋆ array64 gSlot a3 ⋆ array64 remSlot a4 ⋆ array64 oneSlot a5 ⋆
        (array64 cert cs ⋆ R)) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms4 fsE asC a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (mF : Mem 64),
      ms4.length = 16 → fsE.length = fs.length → asC.length = as.length → a0.length = c.tstr →
      a1.length = c.tstr → a2.length = c.tstr → a3.length = c.tstr → a4.length = c.tstr →
      a5.length = c.tstr →
      (array64 mPtr ms4 ⋆ array64 facts fsE ⋆ array64 acc asC ⋆ array64 tmp a0 ⋆ array64 tmp1P a1 ⋆
        array64 tSlot a2 ⋆ array64 gSlot a3 ⋆ array64 remSlot a4 ⋆ array64 oneSlot a5 ⋆
        (array64 cert cs ⋆ R)) mF →
      BnMetaSameCfg ms ms4 → ms4.getD 3 0#64 = ms.getD 3 0#64 →
      (ms4.getD 1 0#64).toNat = (ms.getD 1 0#64).toNat + 1 →
      (ms.getD 10 0#64).toNat ≤ (ms4.getD 10 0#64).toNat →
      (ms4.getD 10 0#64).toNat ≤ cs.length →
      (∀ i, i < c.nFacts → decodeBnFact fsE c.nVars c.ss c.fstr i =
        decodeBnFact fs c.nVars c.ss c.fstr i) →
      (∀ i, i < c.nFacts + 1 → bnFactSlotsWf fsE c.nVars c.maxLimbs c.ss c.fstr i) →
      (∀ ctx, (∀ i, i < c.nFacts → (decodeBnFact fs c.nVars c.ss c.fstr i).holds ctx) →
        (decodeBnFact fsE c.nVars c.ss c.fstr c.nFacts).holds ctx) → Q (1#64, ()) mF) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
        (.var cert, .var cwords, .var mPtr, .var tSlot, .var maxLimbsBv, ()) fun r1 =>
      eJnz0 r1.fst <|
      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
        (.var cert, .var cwords, .var mPtr, .var gSlot, .var maxLimbsBv, ()) fun r2 =>
      eJnz0 r2.fst <|
      eIdx gSlot 1#64 fun g1A => Expr.load i64 (.var g1A) fun gn =>
      eIdx gSlot 0#64 fun g0A => Expr.load i64 (.var g0A) fun g0 =>
      eJnzNe0 g0 <| eJnz0 gn <|
      Expr.let_ (opMul (.var idDvdBv) (.var fstrBv)) fun bdvd =>
      Expr.let_ (opMul (.var idLeBv) (.var fstrBv)) fun ble =>
      Expr.let_ (opMul (.var bdvd.fst) (.imm 8)) fun kdA1 =>
      Expr.let_ (opAdd (.var facts) (.var kdA1.fst)) fun kdA2 =>
      Expr.load i64 (.var kdA2.fst) fun kd =>
      Expr.let_ (opCmp .ne (.var kd) (.imm 2)) fun pKd => Expr.jnz (.var pKd.fst) eDivRet0 <|
      Expr.let_ (opMul (.var ble.fst) (.imm 8)) fun klA1 =>
      Expr.let_ (opAdd (.var facts) (.var klA1.fst)) fun klA2 =>
      Expr.load i64 (.var klA2.fst) fun kl =>
      eJnzNe0 kl <|
      eAfterKind mPtr facts acc tmp tmp1P oneSlot tSlot gSlot remSlot
        nVarsBv nfBv maxLimbsBv ssBv fstrBv capBv bdvd.fst ble.fst gn) m1 := by
  have hml1 := c.hml1; have hml64 := c.hml64; have hmlTstr := c.hmlTstr; have htstrLe := c.htstrLe
  have htstr58 : c.tstr < 2 ^ 58 := by omega
  have ht2Ml : maxLimbsBv.toNat + 2 ≤ t2.length := by omega
  have ht3Ml : maxLimbsBv.toNat + 2 ≤ t3.length := by omega
  apply wp_call_of_spec; apply hRead
  dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨cs, ms1, t2, array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 gSlot t3 ⋆ array64 remSlot t4 ⋆ array64 oneSlot t5 ⋆ R,
    hcw, hcsLt, hms1L, hms1Off.symm ▸ hoff2Le, hcml.symm ▸ hml1, hcml.symm ▸ hml64,
    ht2Ml, ht2L.symm ▸ htstr58, dt_sep_mn_rd1 hm1, ?_⟩
  clear hm1; intro r1 ms2 tXs m2 hr1 hms2L htXsL hm2 hRd1
  have htXsLC : tXs.length = c.tstr := htXsL.trans ht2L
  refine wp_eq_imm_jnz (fun _ => hFailT ms2 fs as t0 t1 tXs t3 t4 t5 m2 hms2L rfl rfl ht0L ht1L
    htXsLC ht3L ht4L ht5L (dt_sep_mn_f1 hm2)) (fun hr1Ne => ?_)
  have ⟨hms2P1, hoff2Gt, hoff2Le', htWf⟩ := hRd1 (bv64_eq1 hr1 hr1Ne)
  rw [hcml] at htWf
  apply wp_call_of_spec; apply hRead
  dsimp only [sbnReadSpec, vals, Tup.map]; simp only [arg_val_var]
  refine ⟨cs, ms2, t3, array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆ array64 tmp1P t1 ⋆
      array64 tSlot tXs ⋆ array64 remSlot t4 ⋆ array64 oneSlot t5 ⋆ R,
    hcw, hcsLt, hms2L, hoff2Le', hcml.symm ▸ hml1, hcml.symm ▸ hml64,
    ht3Ml, ht3L.symm ▸ htstr58, dt_sep_mn_rd2 hm2, ?_⟩
  clear hm2; intro r2 ms3 gXs m3 hr2 hms3L hgXsL hm3 hRd2
  have hgXsLC : gXs.length = c.tstr := hgXsL.trans ht3L
  have hm3Re : (array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 tSlot tXs ⋆ array64 gSlot gXs ⋆ array64 remSlot t4 ⋆
      array64 oneSlot t5 ⋆ (array64 cert cs ⋆ R)) m3 := dt_sep_mn_f2 hm3
  have fail3 : Q (0#64, ()) m3 := hFailT ms3 fs as t0 t1 tXs gXs t4 t5 m3 hms3L rfl rfl ht0L ht1L
    htXsLC hgXsLC ht4L ht5L hm3Re
  clear hm3
  refine wp_eq_imm_jnz (fun _ => fail3) (fun hr2Ne => ?_)
  have ⟨hms3P2, hoff3Gt, hoff3Le, hgWf⟩ := hRd2 (bv64_eq1 hr2 hr2Ne)
  rw [hcml] at hgWf
  have hms3Pres : ∀ k, k < 16 → k ≠ 10 → ms3.getD k 0#64 = ms.getD k 0#64 :=
    fun k hk h10 => ((hms3P2 k hk h10).trans (hms2P1 k hk h10)).trans (hms1Pres k hk h10)
  let RG : Mem 64 → Prop := array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 tSlot tXs ⋆ array64 remSlot t4 ⋆ array64 oneSlot t5 ⋆
      (array64 cert cs ⋆ R)
  refine wp_load_idx (xs := gXs) (R := RG) (idx := 1) rfl (by omega) (by decide)
    (dt_sep_mn_g hm3Re) ?_
  refine wp_load_idx (xs := gXs) (R := RG) (idx := 0) rfl (by omega) (by decide)
    (dt_sep_mn_g hm3Re) ?_
  refine wp_ne_imm_jnz (fun _ => fail3) (fun hgNeg0 => ?_)
  refine wp_eq_imm_jnz (fun _ => fail3) (fun hgnNe => ?_)
  have hgnPos : 0 < (gXs.getD 1 0#64).toNat := bv64_toNat_pos_of_ne hgnNe
  have ⟨hbdBv, hbdLt, hbdBnd⟩ := bn_fact_base_bounds idDvdBv fstrBv c fs.length
    hcfstr (Nat.lt_trans hidDvdLt hnfLt) hfsLC
  have ⟨hblBv, hblLt, hblBnd⟩ := bn_fact_base_bounds idLeBv fstrBv c fs.length
    hcfstr (Nat.lt_trans hidLeLt hnfLt) hfsLC
  apply wp_eMul_tup; apply wp_eMul_tup
  generalize idDvdBv * fstrBv = bdvdBv at hbdBv ⊢
  generalize idLeBv * fstrBv = bleBv at hblBv ⊢
  have hfstrPos : 0 < c.fstr := by have := c.hfstr; omega
  let RF : Mem 64 → Prop := array64 mPtr ms3 ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
      array64 tmp1P t1 ⋆ array64 tSlot tXs ⋆ array64 gSlot gXs ⋆ array64 remSlot t4 ⋆
      array64 oneSlot t5 ⋆ (array64 cert cs ⋆ R)
  refine wp_load_var_idx (p := facts) (idxBv := bdvdBv) (xs := fs) (idx := idDvdBv.toNat * c.fstr)
    (R := RF) hbdBv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hfstrPos) hbdBnd) hbdLt
    (dt_sep_mn_f hm3Re) ?_
  refine wp_ne_imm_jnz (fun _ => fail3) (fun hkDvd => ?_)
  refine wp_load_var_idx (p := facts) (idxBv := bleBv) (xs := fs) (idx := idLeBv.toNat * c.fstr)
    (R := RF) hblBv (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hfstrPos) hblBnd) hblLt
    (dt_sep_mn_f hm3Re) ?_
  refine wp_ne_imm_jnz (fun _ => fail3) (fun hkLe => ?_)
  have hidNe : idDvdBv.toNat ≠ idLeBv.toNat := fun heq => by
    rw [heq, hkLe] at hkDvd; exact absurd hkDvd (by decide)
  exact lia_dvdtight_bn_after_kind hTrim hCopy hSub hDivMod hAddS hMulAcc hFinMod c
    (R := array64 cert cs ⋆ R) hcnv hnfBv hcnf hcml hcss hcfstr hccap
    hbdBv hblBv rfl hidDvdLt hidLeLt hidNe hnfLt hmsL hms3L hms3Pres hfsLC hasLC ht0L ht1L htXsLC
    hgXsLC ht4L ht5L htWf hgWf hgNeg0 hgnPos hkDvd hkLe hfWfAll hm3Re
    (fun fs' as' t0' t1' t' rm' o' m' hfl hal h0 h1 ht' hrm ho hm' =>
      hFailT ms3 fs' as' t0' t1' t' gXs rm' o' m' hms3L hfl hal h0 h1 ht' hgXsLC hrm ho hm')
    (fun ms4 fsE asC t0' t1' t' rm' o' mF hms4L hfsEL hasCL ht0' ht1' ht' hrm' ho' hmF hSame hSp hNf
        hOff4 hPresDec hPresWf hSnd =>
      hOk ms4 fsE asC t0' t1' t' gXs rm' o' mF hms4L hfsEL hasCL ht0' ht1' ht' hgXsLC hrm' ho' hmF
        hSame hSp hNf (by rw [hOff4]; omega) (by rw [hOff4]; exact hoff3Le)
        hPresDec hPresWf hSnd)

/-- WP soundness of `lia_dvdtight_bn(cert, cwords, meta, facts, acc, tmp)`. -/
public theorem lia_dvdtight_bn_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec) (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec) (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) (hAddS : Γ.Has "sbn_add_signed" sbnAddSignedSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) :
    ∀ xs m Q X, liaStepBnAccSpec xs m Q X → Func.wp Γ lia_dvdtight_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, ts, R, hcw, hcsLt, hCfg, hnfLe, hoffLe, hfsL, hasL, htsL, hfWfAll, hm, hQ⟩
  have hmsL : ms.length = 16 := hCfg.1
  obtain ⟨c, hcnv, hcnf, hcmf, hcml, hcss, hcfstr, hccap, hcastr⟩ := exists_divCfg ms hCfg
  let off0 := (ms.getD 10 0#64).toNat
  have ⟨hms0, hms0', hms1, hms2, hms5, hms6, hms7, hms8, hms10⟩ := bn_meta_idx ms hmsL
  have hoffLt58 : (ms[80 / 8]'(by omega)).toNat < 2 ^ 58 := by rw [hms10]; omega
  have hFail0 : ∀ (ms' fs' as' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
        array64 tmp ts' ⋆ R) m' → Q (0#64, ()) m' := fun ms' fs' as' ts' m' hml hfl hal htl hm' =>
    hQ 0#64 ms' fs' as' ts' m' (Or.inl rfl) hml hfl hal htl hm' (fun h => absurd h (by decide))
  change BitVec 64 at cert cwords mPtr facts acc tmp
  unfold Func.wp lia_dvdtight_bn_body; sym =>
    fsteps_nogrp
    · ftactic => exact hFail0 ms fs as ts m hmsL rfl rfl rfl hm
    · ftactic => exact hFail0 ms fs as ts m hmsL rfl rfl rfl hm
    · ftactic =>
        rename_i m1 ms1 ms1Eq hms1L hm1
        exact hFail0 ms1 fs as ts m1 (hms1L.trans hmsL) rfl rfl rfl
          (by clear hm; exact dt_sep_wp_f1 hm1)
    · ftactic =>
        rename_i m1 ms1 ms1Eq hms1L hm1 _
        exact hFail0 ms1 fs as ts m1 (hms1L.trans hmsL) rfl rfl rfl
          (by clear hm; exact dt_sep_wp_f1 hm1)
    · ftactic =>
        rename_i hnfH hoffH m1 ms1 ms1Eq hms1L hm1 hdvdH
        have hnfLt : c.nFacts < c.maxFacts := by rw [hms1, hms2] at hnfH; wnf_omega
        have hoff2Le : off0 + 2 ≤ cs.length := by
          rw [hms10, hcw] at hoffH; dsimp only [off0] at hoffLt58 ⊢
          have h2b : (2 : BitVec 64).toNat = 2 := rfl
          rw [h2b, Nat.mod_eq_of_lt (by wnf_omega)] at hoffH; exact Nat.le_of_not_lt hoffH
        have hms10Nat : (ms[10]'(by wnf_omega)).toNat = off0 := congrArg BitVec.toNat hms10
        let idDvdBv := cs[off0]'(by wnf_omega); let idLeBv := cs[off0 + 1]'(by wnf_omega)
        have hdvdM : cs[(ms[10]'(by wnf_omega)).toNat]'(by rw [hms10Nat]; wnf_omega) =
            idDvdBv := by
          simp only [hms10Nat]; rfl
        have hleM : cs[(ms[10]'(by wnf_omega)).toNat + 1]'(by rw [hms10Nat]; wnf_omega) =
            idLeBv := by simp only [hms10Nat]; rfl
        have hidDvdLt : idDvdBv.toNat < c.nFacts := by
          simp only [hms10Nat, hms1] at hdvdH; dsimp only [idDvdBv]; wnf_omega
        have hidLeLt : idLeBv.toNat < c.nFacts := by
          simp only [hms10Nat, hms1] at hc; dsimp only [idLeBv]; wnf_omega
        have hms1Eq' : ms1 = ms.set 10 (ms.getD 10 0#64 + 2#64) := by rw [ms1Eq, hms10]
        have ⟨hms1Pres, hms1Off⟩ := meta_set10_props ms 2 (by decide) hmsL (by wnf_omega)
        rw [← hms1Eq'] at hms1Pres hms1Off
        rw [hms0, hms1, hms5, hms6, hms7, hms8, hdvdM, hleM]; let capBv := ms.getD 8 0#64
        obtain ⟨t0, t1, t2, t3, t4, t5, ht0L, ht1L, ht2L, ht3L, ht4L, ht5L, hTmpSp⟩ :=
          bn_tmp_split6_ptrs tmp capBv ts c.cap hccap.symm c.hcapLe (by rw [htsL, ← hccap])
        have hRejoin : ∀ (ms' fs' as' a0 a1 a2 a3 a4 a5 : List (BitVec 64)) (m' : Mem 64),
            a0.length = c.tstr → a1.length = c.tstr → a2.length = c.tstr → a3.length = c.tstr →
            a4.length = c.tstr → a5.length = c.tstr →
            (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ array64 tmp a0 ⋆
              array64 (tmp + (capBv + 2#64) * 8#64) a1 ⋆
              array64 (tmp + (2#64 * (capBv + 2#64)) * 8#64) a2 ⋆
              array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) a3 ⋆
              array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) a4 ⋆
              array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) a5 ⋆
              (array64 cert cs ⋆ R)) m' →
            ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
              (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
                array64 tmp ts' ⋆ R) m' :=
          fun ms' fs' as' a0 a1 a2 a3 a4 a5 m' h0 h1 h2 h3 h4 h5 hm' => by
            obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin6_ptrs tmp capBv a0 a1 a2 a3 a4 a5
              c.cap ts.length (m := m') hccap.symm c.hcapLe (by rw [htsL, ← hccap])
              (h0.trans c.htstr) (h1.trans c.htstr)
              (h2.trans c.htstr) (h3.trans c.htstr) (h4.trans c.htstr) (h5.trans c.htstr)
              (F := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R)
              (dt_sep_wp_rejoin hm')
            exact ⟨ts', hts', by clear hm'; exact dt_sep_wp_rejoin_out hm''⟩
        have hm1Sp : (array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
            array64 (tmp + (capBv + 2#64) * 8#64) t1 ⋆
            array64 (tmp + (2#64 * (capBv + 2#64)) * 8#64) t2 ⋆
            array64 (tmp + (3#64 * (capBv + 2#64)) * 8#64) t3 ⋆
            array64 (tmp + (4#64 * (capBv + 2#64)) * 8#64) t4 ⋆
            array64 (tmp + (5#64 * (capBv + 2#64)) * 8#64) t5 ⋆
            (array64 cert cs ⋆ R)) m1 := by rw [hTmpSp] at hm1; clear hm; exact dt_sep_wp_split hm1
        exact lia_dvdtight_bn_main hTrim hCopy hSub hDivMod hRead hAddS hMulAcc hFinMod c
          hcw hcsLt hcnv.symm rfl hcnf.symm hcml.symm hcss.symm hcfstr.symm hccap.symm
          hmsL (hms1L.trans hmsL) hms1Pres hms1Off rfl hoff2Le hnfLt hidDvdLt hidLeLt
          (by rw [hfsL, ← hcmf, ← hcfstr]) (by rw [hasL, ← hcnv, ← hcastr])
          (ht0L.trans c.htstr.symm) (ht1L.trans c.htstr.symm) (ht2L.trans c.htstr.symm)
          (ht3L.trans c.htstr.symm) (ht4L.trans c.htstr.symm) (ht5L.trans c.htstr.symm)
          (by rw [hcnv, hcnf, hcml, hcss, hcfstr]; exact hfWfAll) hm1Sp
          (fun ms' fs' as' a0 a1 a2 a3 a4 a5 m' hml hfl hal h0 h1 h2 h3 h4 h5 hm' =>
            let ⟨ts', hts', hm''⟩ := hRejoin ms' fs' as' a0 a1 a2 a3 a4 a5 m' h0 h1 h2 h3 h4 h5 hm'
            hFail0 ms' fs' as' ts' m' hml hfl hal hts' hm'')
          (fun ms4 fsE asC a0 a1 a2 a3 a4 a5 mF hms4L hfsEL hasCL h0 h1 h2 h3 h4 h5 hmF
              hSame hSp hNf hOffLo hOffHi hPresDec hPresWf hSnd =>
            let ⟨ts', hts', hmF'⟩ := hRejoin ms4 fsE asC a0 a1 a2 a3 a4 a5 mF h0 h1 h2 h3 h4 h5 hmF
            hQ 1#64 ms4 fsE asC ts' mF (Or.inr rfl) hms4L hfsEL hasCL hts' hmF' fun _ =>
              ⟨hSame, hSp, hNf, by rw [← hcnf, ← hcmf]; exact hnfLt, hOffLo, hOffHi,
                by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact hPresDec,
                by rw [← hcnv, ← hcnf, ← hcml, ← hcss, ← hcfstr]; exact hPresWf,
                by rw [← hcnv, ← hcnf, ← hcss, ← hcfstr]; exact hSnd⟩)

end LeanQbe.T.Examples.GrindCheckers.Cutsat
