/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeExprEq
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Proof-Gate Core Total Safety — `< 2^31` `lk_syntax_eq`/`lk_data_value_eq`/`lk_mdata_eq`
(`SingleFile/UnivProofGateCoreSafeMData`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) `< 2^31` total-safety WPs
and `sfCanonΓL1 lkSfRtLiveMod ro` lifters (`0` mocks, `0` `Env.override`) for `lk_syntax_eq`,
`lk_data_value_eq`, and `lk_mdata_eq` over arbitrary `UpSyntaxAt` / `UpDataValueAt` / `UpMDataAt`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeMData

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsMpzBridge Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Abstract Core.Spec Core.ProofsTwoZone
open Core.ProofsData Core.ProofsNameLevel Core.ProofsNameLevelCtors
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgLevel Core.ProofsCoreAlgLevel2
open Core.ProofsCoreAlgExprEq Core.ProofsCoreAlgExprEq2Base
open Env.Spec Env.ProofsUpstreamBase
open Kernel FullWpCanon FullWpEmbed FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivArenaDriverWpBase UnivArenaDriverWpModeV
open UnivLeafQuotSafeBase UnivLeafQuotSafeEqv
open UnivProofGateCoreSafeBase UnivProofGateCoreSafeExprEq
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivProofGateCoreSafeMData leaked arch imports: {arch.toList}"

/-! ## 1. Internal Helpers & Sublist / Frame Lifts -/

private theorem list_sub_filt {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs := h ▸ List.filter_sublist

private theorem lkCore_sub_of_parts8_md {m o mp nm lv ex hm eq : List Fn}
    (hM : List.Sublist m c0MultiHeapMod.fns) (hO : List.Sublist o lkObj_fns)
    (hMp : List.Sublist mp lkMpz_fns) (hN : List.Sublist nm lkName_fns)
    (hL : List.Sublist lv lkLevel_fns) (hE : List.Sublist ex lkExpr_fns)
    (hH : List.Sublist hm lkHashMap_fns) (hQ : List.Sublist eq lkExprEq_fns) :
    List.Sublist (m ++ o ++ mp ++ nm ++ lv ++ ex ++ hm ++ eq) lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  have h1 := ((hM.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hO).append hMp
  exact ((((((h1.append hN).append hL).append hE).append hH).append hQ).trans
    (List.sublist_append_left _ _)).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))

private theorem sep_h2 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ R) m) :
    (A ⋆ (B ⋆ R)) m := by fperm h

private theorem bv64_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using ht

private theorem bv64_ult_ofNat_eq {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 c).ult (BitVec.ofNat 64 n) = decide (c < n) := by
  unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc]

private theorem bv64_ult_t {a b : BitVec 64} (h : a.toNat < b.toNat) : a.ult b = true := by
  unfold BitVec.ult; exact decide_eq_true h

private theorem bv64_ult_f {a b : BitVec 64} (h : ¬ a.toNat < b.toNat) : a.ult b = false := by
  unfold BitVec.ult; exact decide_eq_false h

private abbrev op2 (c : OpCode [i64, i64] [i64]) (a b : Arg Val i64)
    (k : Tup Val [i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ ⟨c, (a, b, PUnit.unit)⟩ k
private abbrev cmp64 (o : CmpOp) (a b : Arg Val i64)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ ⟨OpCode.cmp o i64 Ty.bool rfl, (a, b, PUnit.unit)⟩ k
private abbrev cmp32 (o : CmpOp) (a b : Arg Val i32)
    (k : Tup Val [Ty.bool] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.let_ ⟨OpCode.cmp o i32 Ty.bool rfl, (a, b, PUnit.unit)⟩ k
private abbrev cFree (rt stk : BitVec 64) (r : BitVec 32) : Expr Val Cont [i32] :=
  .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
    (Arg.var rt, Arg.var stk, PUnit.unit) fun _ => .ret (Arg.imm r, PUnit.unit)
private abbrev cGet (p : BitVec 64) (i : BitVec 32)
    (k : Tup Val [i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (Arg.var p, Arg.imm i, PUnit.unit) k
private abbrev cCall2 (fn : String) (a b : BitVec 64)
    (k : Tup Val [i32] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .call (as := [i64, i64]) (bs := [i32]) fn (Arg.var a, Arg.var b, PUnit.unit) k
private abbrev cCall3 (fn : String) (a b c : BitVec 64)
    (k : Tup Val [i32] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  .call (as := [i64, i64, i64]) (bs := [i32]) fn (Arg.var a, Arg.var b, Arg.var c, PUnit.unit) k

private theorem cmp_t {P Q : Prop} {b : Bool} (hb : b = true) (h : P) :
    (b = true → P) ∧ (b = false → Q) :=
  ⟨fun _ => h, fun hf => absurd (hb.symm.trans hf) (by decide)⟩
private theorem cmp_f {P Q : Prop} {b : Bool} (hb : b = false) (h : Q) :
    (b = true → P) ∧ (b = false → Q) :=
  ⟨fun ht => absurd (ht.symm.trans hb) (by decide), fun _ => h⟩

private theorem wpGet1 {Γ : Env} {Q : Post [i32]} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {A R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (A ⋆ cell64 (p + off) v ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') : wp Γ Q X (cGet p i k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨v, (A ⋆ R) ⋆ F, ?_, hk⟩
  rw [hoff]; exact sep_eq_lift (by fperm hc : (cell64 (p + off) v ⋆ (A ⋆ R)) mR) hF

private theorem wpGet2 {Γ : Env} {Q : Post [i32]} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {A B R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (A ⋆ cell64 (p + off) v ⋆ B ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') : wp Γ Q X (cGet p i k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨v, (A ⋆ B ⋆ R) ⋆ F, ?_, hk⟩
  rw [hoff]; exact sep_eq_lift (by fperm hc : (cell64 (p + off) v ⋆ (A ⋆ B ⋆ R)) mR) hF

private theorem wpGet3 {Γ : Env} {Q : Post [i32]} {X : XPost} {p v off : BitVec 64}
    {i : BitVec 32} {A B C R F : Mem 64 → Prop} {mR m' : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont [i32]} (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hoff : p + 8#64 + (i.setWidth 64 <<< 3) = p + off)
    (hc : (A ⋆ cell64 (p + off) v ⋆ B ⋆ C ⋆ R) mR) (hF : (F ⋆ Eq mR) m')
    (hk : wp Γ Q X (k (v, ())) m') : wp Γ Q X (cGet p i k) m' := by
  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
  refine ⟨v, (A ⋆ B ⋆ C ⋆ R) ⋆ F, ?_, hk⟩
  rw [hoff]; exact sep_eq_lift (by fperm hc : (cell64 (p + off) v ⋆ (A ⋆ B ⋆ C ⋆ R)) mR) hF

private theorem wpStrEqRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pa pb : BitVec 64} {sa sb : List UInt8}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hF : (F ⋆ Eq mR) m') (ha : lkStringMemAt pa sa mR) (hb : lkStringMemAt pb sb mR)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (cCall2 "lk_string_eq" pa pb k) m' := by
  apply wp_call_of_spec; apply hStrEq; dsimp only [vals, Arg.val, lkStringEqSpec]
  by_cases hp : pa = pb
  · rw [ite_eq_left hp]; exact hk 1#32
  · rw [ite_eq_right hp]
    exact ⟨sa, sb, lkStringMemAt_lift_m_pg hF ha, lkStringMemAt_lift_m_pg hF hb, hk _⟩

private theorem wpSubEqRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pa pb : BitVec 64} {sa sb : LkSubstringRaw}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqRoSafeSpec) (hF : (F ⋆ Eq mR) m')
    (ha : UpSubstringRawAt mR pa sa) (hb : UpSubstringRawAt mR pb sb)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (cCall2 "lk_substring_raw_eq" pa pb k) m' := by
  apply wp_call_of_spec; apply hSubEq; dsimp only [vals, Arg.val, lkSubstringRawEqRoSafeSpec]
  exact ⟨sa, sb, upSubstringRawAt_lift_m_pg hF ha, upSubstringRawAt_lift_m_pg hF hb, hk⟩

private theorem wpNEqRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pool pa pb : BitVec 64} {na nb : LkName}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec) (hF : (F ⋆ Eq mR) m')
    (ha : UpNameAt mR pa na) (hb : UpNameAt mR pb nb)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (cCall3 "lk_name_eq" pool pa pb k) m' := by
  apply wp_call_of_spec; apply hNEq; dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNameEqSpec]
  exact ⟨na, nb, upNameAt_lift_m_pg hF ha, upNameAt_lift_m_pg hF hb, hk _⟩

private theorem wpPrEqRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pool pa pb : BitVec 64} {la lb : List LkSyntaxPreresolved}
    {k : Tup Val [i32] → Expr Val Cont [i32]}
    (hPrEq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqRoSafeSpec) (hF : (F ⋆ Eq mR) m')
    (ha : lkListMemAt (fun q pr => UpPreresolvedAt mR q pr) mR la pa)
    (hb : lkListMemAt (fun q pr => UpPreresolvedAt mR q pr) mR lb pb)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (cCall3 "lk_preresolved_list_eq" pool pa pb k) m' := by
  apply wp_call_of_spec; apply hPrEq; dsimp only [vals, Arg.val, lkPreresolvedListEqRoSafeSpec]
  exact ⟨la, lb, lkListMemAt_lift_m_pg hF (fun _ _ => upPreresolvedAt_lift_m_pg hF) ha,
    lkListMemAt_lift_m_pg hF (fun _ _ => upPreresolvedAt_lift_m_pg hF) hb, hk⟩

private theorem wpNatBeqRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pool pa pb : BitVec 64} {na nb : Nat}
    {k : Tup Val [i64] → Expr Val Cont [i32]}
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec) (hF : (F ⋆ Eq mR) m')
    (ha : UpNatAt mR pa na) (hb : UpNatAt mR pb nb)
    (hk : ∀ r : BitVec 64, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_nat_beq"
      (Arg.var pool, Arg.var pa, Arg.var pb, PUnit.unit) k) m' := by
  apply wp_call_of_spec; apply hNatBeq
  dsimp only [vals, Arg.val, Env.ProofsUpstreamBase.lkNatBeqRoSpec]
  by_cases hp : pa = pb
  · rw [ite_eq_left hp]; exact hk 1#64
  · rw [ite_eq_right hp]
    exact ⟨na, nb, upNatAt_lift_m_pg hF ha, upNatAt_lift_m_pg hF hb, hk _⟩

private theorem wpIntEqRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {pa pb : BitVec 64} {za zb : Int}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hIntEq : Γ.Has "lk_int_eq" lkIntEqSpec)
    (hF : (F ⋆ Eq mR) m') (ha : UpIntAt mR pa za) (hb : UpIntAt mR pb zb)
    (hk : ∀ r : BitVec 32, wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (cCall2 "lk_int_eq" pa pb k) m' := by
  apply wp_call_of_spec; apply hIntEq; dsimp only [vals, Arg.val, lkIntEqSpec]
  by_cases hp : pa = pb
  · rw [ite_eq_left hp]; exact hk 1#32
  · rw [ite_eq_right hp]
    by_cases hsc : isTaggedScalar pa = true ∨ isTaggedScalar pb = true
    · rw [ite_eq_left hsc]; exact hk 0#32
    · rw [ite_eq_right hsc]
      have ha' := upIntAt_lift_m_pg hF ha; have hb' := upIntAt_lift_m_pg hF hb
      rcases ha' with hsa | ⟨sa, la, hma⟩
      · exact absurd (Or.inl hsa) hsc
      · rcases hb' with hsb | ⟨sb, lb, hmb⟩
        · exact absurd (Or.inr hsb) hsc
        · exact ⟨sa, sb, la, lb, hma, hmb, hk _⟩

@[simp] private abbrev synTag32 : LkSyntax → BitVec 32
  | .missing => 0#32
  | .node _ _ _ => 1#32
  | .atom _ _ => 2#32
  | .ident _ _ _ _ => 3#32

@[simp] private abbrev dvTag32 : LkDataValue → BitVec 32
  | .ofString _ => 0#32
  | .ofBool _ => 1#32
  | .ofName _ => 2#32
  | .ofNat _ => 3#32
  | .ofInt _ => 4#32
  | .ofSyntax _ => 5#32

private theorem wpTagSynRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {s : LkSyntax} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hF : (F ⋆ Eq mR) m') (hs : UpSyntaxAt mR p s)
    (hk : wp Γ Q X (k (synTag32 s, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, PUnit.unit) k) m' := by
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  cases s with
  | missing => subst hs; rw [ite_eq_left (by decide)]; exact hk
  | node _ _ _ =>
    rcases hs with ⟨hdr, _, _, _, _, R, _, hns, ht, hm, _, _, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | atom _ _ =>
    rcases hs with ⟨hdr, _, _, R, hns, ht, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | ident _ _ _ _ =>
    rcases hs with ⟨hdr, _, _, _, _, R, hns, ht, hm, _, _, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk

private theorem wpTagDvRo {Γ : Env} {Q : Post [i32]} {X : XPost} {F : Mem 64 → Prop}
    {mR m' : Mem 64} {dv : LkDataValue} {p : BitVec 64}
    {k : Tup Val [i32] → Expr Val Cont [i32]} (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hF : (F ⋆ Eq mR) m') (hdv : UpDataValueAt mR p dv)
    (hk : wp Γ Q X (k (dvTag32 dv, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var p, PUnit.unit) k) m' := by
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
  cases dv with
  | ofString _ =>
    rcases hdv with ⟨hdr, _, R, hns, ht, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | ofBool _ =>
    rcases hdv with ⟨hdr, R, hns, ht, hm⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | ofName _ =>
    rcases hdv with ⟨hdr, _, R, hns, ht, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | ofNat _ =>
    rcases hdv with ⟨hdr, _, R, hns, ht, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | ofInt _ =>
    rcases hdv with ⟨hdr, _, R, hns, ht, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk
  | ofSyntax _ =>
    rcases hdv with ⟨hdr, _, R, hns, ht, hm, _⟩
    rw [ite_eq_right (by simp [hns])]
    refine ⟨hdr, _ ⋆ F, sep_eq_lift (by fperm hm) hF, ?_⟩; rw [ht]; exact hk

private theorem upSyntaxList_len {m : Mem 64} :
    ∀ {ps : List (BitVec 64)} {ss : List LkSyntax}, UpSyntaxListAt m ps ss → ss.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (upSyntaxList_len h)

private theorem upSyntaxList_get {m : Mem 64} :
    ∀ {ps : List (BitVec 64)} {ss : List LkSyntax}, UpSyntaxListAt m ps ss →
      ∀ (i : Nat) (h1 : i < ps.length) (h2 : i < ss.length), UpSyntaxAt m ps[i] ss[i]
  | _ :: _, _ :: _, ⟨h, _⟩, 0, _, _ => h
  | _ :: _, _ :: _, ⟨_, hs⟩, i + 1, h1, h2 =>
    upSyntaxList_get hs i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem lkListEqPrefix_ro_wp {α : Type} {Γ : Env} {Q : Post [i32]} {X : XPost}
    {Elem : BitVec 64 → α → Prop} {mR m1 : Mem 64} {a b : BitVec 64} {la lb : List α}
    {kCons : Expr Val Cont [i32]} (hne : a ≠ b)
    (ha : lkListMemAt Elem mR la a) (hb : lkListMemAt Elem mR lb b)
    (hNilCons : ∀ y ys, la = [] → lb = y :: ys → Q (0#32, ()) m1)
    (hConsNil : ∀ x xs, la = x :: xs → lb = [] → Q (0#32, ()) m1)
    (hCons : ∀ x xs y ys, la = x :: xs → lb = y :: ys → wp Γ Q X kCons m1) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun psa =>
        Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun psb =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            cmp32 .ne (Arg.var psa.fst) (Arg.var psb.fst) fun c3 =>
            Expr.jnz (Arg.var c3.fst) (Expr.ret (Arg.imm 0, PUnit.unit)) kCons) Blocks.nil)
          fun J3 => cmp32 .ne (Arg.var psa.fst) (Arg.imm 0) fun c1 =>
            Expr.jnz (Arg.var c1.fst) (cmp32 .ne (Arg.var psb.fst) (Arg.imm 0) fun c2 =>
              Expr.jnz (Arg.var c2.fst) (Expr.ret (Arg.imm 1, PUnit.unit))
                (Expr.jump J3.fst PUnit.unit)) (Expr.jump J3.fst PUnit.unit)) Blocks.nil)
        fun J2 => op2 (.and i64) (Arg.var b) (Arg.imm 1) fun pb =>
          cmp64 .ne (Arg.var pb.fst) (Arg.imm 0) fun cb => Expr.jnz (Arg.var cb.fst)
            (Expr.jump J2.fst (Arg.imm 1, PUnit.unit)) (Expr.jump J2.fst (Arg.imm 0, PUnit.unit)))
        Blocks.nil)
      fun J1 => op2 (.and i64) (Arg.var a) (Arg.imm 1) fun pa =>
        cmp64 .ne (Arg.var pa.fst) (Arg.imm 0) fun ca => Expr.jnz (Arg.var ca.fst)
          (Expr.jump J1.fst (Arg.imm 1, PUnit.unit)) (Expr.jump J1.fst (Arg.imm 0, PUnit.unit)))
      m1 := by
  refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
    (fun v m' => m1 = m' ∧ v = if la.isEmpty then 1#32 else 0#32) ?_ ?_
  · rintro _J1 sa _ ⟨rfl, rfl⟩
    refine wp_join_state1 (α := BitVec 32) (t := i32) (fun v => v)
      (fun v m' => m1 = m' ∧ v = if lb.isEmpty then 1#32 else 0#32) ?_ ?_
    · rintro _J2 sb _ ⟨rfl, rfl⟩
      cases la with
      | nil => cases lb with
        | nil => exact absurd (ha.trans hb.symm) hne
        | cons y ys => have hQ := hNilCons y ys rfl rfl; simp only [List.isEmpty_nil,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hQ
      | cons x xs => cases lb with
        | nil => have hQ := hConsNil x xs rfl rfl; simp only [List.isEmpty_nil, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hQ
        | cons y ys => have hC := hCons x xs y ys rfl rfl; simp only [List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte]; sym => fsteps; tactic => exact hC
    · intro J2 hJ2; cases lb with
      | nil => subst hb; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
               have hJ := hJ2 1#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ
      | cons _ _ => have hand := (isTaggedScalar_false_iff_and1_eq b).mp hb.1
                    have hJ := hJ2 0#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ
  · intro J1 hJ1; cases la with
    | nil => subst ha; have h1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
             have hJ := hJ1 1#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ
    | cons _ _ => have hand := (isTaggedScalar_false_iff_and1_eq a).mp ha.1
                  have hJ := hJ1 0#32 m1 ⟨rfl, rfl⟩; sym => fsteps; tactic => exact hJ

/-! ## 2. `< 2^31` Total-Safety `lk_syntax_eq` -/

public section

/-- Full `< 2^31` total-safety spec for `lk_syntax_eq` over `UpSyntaxAt`. -/
@[expose] def lkSyntaxEqRoSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (sa sb : LkSyntax) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ UpSyntaxAt mR a sa ∧ UpSyntaxAt mR b sb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (res, ()) m'

end

private noncomputable def synSz (s : LkSyntax) : Nat :=
  LkSyntax.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    1 (fun _ _ _ args_sz => args_sz + 1) (fun _ _ => 1) (fun _ _ _ _ => 1)
    0 (fun _ _ s_sz ss_sz => s_sz + ss_sz) s

private noncomputable def synListSz (xs : List LkSyntax) : Nat :=
  LkSyntax.rec_1 (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    1 (fun _ _ _ args_sz => args_sz + 1) (fun _ _ => 1) (fun _ _ _ _ => 1)
    0 (fun _ _ s_sz ss_sz => s_sz + ss_sz) xs

@[simp] private theorem synSz_node (info : LkSourceInfo) (k : LkName) (args : List LkSyntax) :
    synSz (.node info k args) = synListSz args + 1 := rfl
@[simp] private theorem synListSz_nil : synListSz [] = 0 := rfl
@[simp] private theorem synListSz_cons (s : LkSyntax) (ss : List LkSyntax) :
    synListSz (s :: ss) = synSz s + synListSz ss := rfl
private theorem synSz_pos (s : LkSyntax) : 0 < synSz s := by cases s <;> simp [synSz]
private theorem synListSz_append (xs ys : List LkSyntax) :
    synListSz (xs ++ ys) = synListSz xs + synListSz ys := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.add_assoc]

private abbrev SynPairRo := BitVec 64 × BitVec 64 × LkSyntax × LkSyntax
private abbrev SynStMemRo (mR : Mem 64) (st : List SynPairRo) : Prop :=
  ∀ e ∈ st, UpSyntaxAt mR e.1 e.2.2.1 ∧ UpSyntaxAt mR e.2.1 e.2.2.2
private abbrev SynMemRo (rt stk : BitVec 64) (regs : List RegionEntry) (live0 : AllocMap)
    (rawCap : Nat) (st : List SynPairRo) (tail : List UInt8) (mR : Mem 64) : Mem 64 → Prop :=
  MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
    bytes stk (bytes64 (lkPairWords st) ++ tail) ⋆ Eq mR
private def SynPostRo (rt : BitVec 64) (regs0 : List RegionEntry) (live0 : AllocMap)
    (mR : Mem 64) (Q : Post [i32]) : Prop :=
  ∀ (r : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
    SameRegionsGeom regs0 regs' → (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (r, ()) m'
private def SynStkPropsRo (cap stk top : BitVec 64) (regs0 regs : List RegionEntry)
    (live0 : AllocMap) (rawCap : Nat) (st : List SynPairRo) (tail : List UInt8) : Prop :=
  SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ live0 stk = none ∧ st.length = top.toNat ∧
  top.toNat ≤ cap.toNat ∧ 0 < cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧ 16 * cap.toNat ≤ rawCap ∧
  16 * st.length + tail.length = rawCap ∧ stk.toNat + rawCap < 2 ^ 64
private abbrev SynStkRo (rt cap stk top : BitVec 64) (regs0 regs : List RegionEntry)
    (live0 : AllocMap) (rawCap : Nat) (st : List SynPairRo) (tail : List UInt8)
    (mR m : Mem 64) : Prop :=
  SynStkPropsRo cap stk top regs0 regs live0 rawCap st tail ∧
  SynMemRo rt stk regs live0 rawCap st tail mR m

private theorem synMemRo_len {st : List SynPairRo} {tail : List UInt8} {rawCap : Nat}
    (h : 16 * st.length + tail.length = rawCap) :
    (bytes64 (lkPairWords st) ++ tail).length = rawCap := by
  rw [List.length_append, bytes64_length, lkPairWords_length]; omega

private theorem synMemRo_R {rt stk : BitVec 64} {regs : List RegionEntry} {live0 : AllocMap}
    {rawCap : Nat} {st : List SynPairRo} {tail : List UInt8} {mR m : Mem 64}
    (hm : SynMemRo rt stk regs live0 rawCap st tail mR m) :
    ((MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆
      bytes stk (bytes64 (lkPairWords st) ++ tail)) ⋆ Eq mR) m := by
  unfold SynMemRo at hm; fperm hm

private noncomputable def synPairSzSum : List SynPairRo → Nat
  | [] => 0
  | (_, _, a, b) :: rest => synSz a + synSz b + synPairSzSum rest

private theorem synPairSzSum_append (s1 s2 : List SynPairRo) :
    synPairSzSum (s1 ++ s2) = synPairSzSum s1 + synPairSzSum s2 := by
  induction s1 with
  | nil => simp [synPairSzSum]
  | cons x _ ih => rcases x with ⟨_, _, _, _⟩; simp [synPairSzSum, ih]; omega

private theorem synPushStep_sz {argsA argsB : List LkSyntax} {k : Nat}
    {ea eb : BitVec 64} {st : List SynPairRo} {targetS : Nat}
    (hkGt : 1 < k) (hkLe : k ≤ argsA.length) (hlen : argsA.length = argsB.length)
    (hS : synListSz (argsA.take k) + synListSz (argsB.take k) + synPairSzSum st = targetS) :
    let st' := st ++ [(ea, eb, argsA[k - 1]'(by omega), argsB[k - 1]'(by omega))]
    synListSz (argsA.take (k - 1)) + synListSz (argsB.take (k - 1)) +
      synPairSzSum st' = targetS := by
  have hkEq : k - 1 + 1 = k := by omega
  have htkA : argsA.take k = argsA.take (k - 1) ++ [argsA[k - 1]'(by omega)] := by
    conv => lhs; rw [← hkEq]; rw [List.take_succ_eq_append_getElem (by omega)]
  have htkB : argsB.take k = argsB.take (k - 1) ++ [argsB[k - 1]'(by omega)] := by
    conv => lhs; rw [← hkEq]; rw [List.take_succ_eq_append_getElem (by omega)]
  rw [htkA, htkB, synListSz_append, synListSz_append] at hS
  dsimp only; rw [synPairSzSum_append]
  simp only [synListSz_cons, synListSz_nil, synPairSzSum] at hS ⊢; omega

private theorem synPushExit_sz {argsA argsB : List LkSyntax}
    {st : List SynPairRo} {targetS : Nat} (hposA : 0 < argsA.length) (hposB : 0 < argsB.length)
    (hS : synListSz (argsA.take 1) + synListSz (argsB.take 1) + synPairSzSum st = targetS) :
    synSz (argsA[0]'hposA) + synSz (argsB[0]'hposB) + synPairSzSum st = targetS := by
  have htkA : argsA.take 1 = [argsA[0]'hposA] := by rw [List.take_succ_eq_append_getElem hposA]; rfl
  have htkB : argsB.take 1 = [argsB[0]'hposB] := by rw [List.take_succ_eq_append_getElem hposB]; rfl
  rw [htkA, htkB] at hS
  simp only [synListSz_cons, synListSz_nil, Nat.add_zero] at hS; exact hS

private theorem synArr_load_size {ap : BitVec 64} {elems : List (BitVec 64)}
    {Ra F : Mem 64 → Prop} {mR m' : Mem 64}
    (harr : (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆
      array64 (ap + 24#64) elems ⋆ Ra) mR) (hF : (F ⋆ Eq mR) m') :
    loadVal m' i64 (ap + 8#64) = some (BitVec.ofNat 64 elems.length) :=
  loadVal_cell64 (sep_eq_lift (sep_h2 harr) hF)

private theorem synArr_load_elem {ap k : BitVec 64} {elems : List (BitVec 64)}
    {Ra F : Mem 64 → Prop} {mR m' : Mem 64} (hk : k.toNat < elems.length)
    (hfit : elems.length < 2 ^ 61)
    (harr : (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆
      array64 (ap + 24#64) elems ⋆ Ra) mR) (hF : (F ⋆ Eq mR) m') :
    loadVal m' i64 (ap + 24#64 + k * (8 : BitVec 64)) = some (elems[k.toNat]'hk) := by
  rw [bv64_mul8_eq k (by omega)]
  exact loadVal_array64 hk (sep_eq_lift (by fperm harr :
    (array64 (ap + 24#64) elems ⋆
      (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆ Ra)) mR) hF)

private theorem synReallocFinish {rt stk np ncap : BitVec 64} {regs' : List RegionEntry}
    {live0 : AllocMap} {rawCap newCap : Nat} {st : List SynPairRo} {tail bs' : List UInt8}
    {mR m3 : Mem 64} (hlive : live0 stk = none) (hxle : 16 * st.length ≤ rawCap)
    (hnewSz : (ncap * (16 : BitVec 64)).toNat = 16 * ncap.toNat) (hxle2 : st.length ≤ ncap.toNat)
    (hnewLe : (ncap * (OfNat.ofNat 16 : BitVec 64)).toNat ≤ newCap) (hbsLen' : bs'.length = newCap)
    (hlive' : (AllocMap.insert live0 stk rawCap).erase stk np = none)
    (hpre' : bs'.take (min rawCap (ncap * (OfNat.ofNat 16 : BitVec 64)).toNat) =
      (bytes64 (lkPairWords st) ++ tail).take
        (min rawCap (ncap * (OfNat.ofNat 16 : BitVec 64)).toNat))
    (hm3 : (MultiHeapInv rt regs'
      (((AllocMap.insert live0 stk rawCap).erase stk).insert np newCap) ⋆
      bytes np bs' ⋆ Eq mR) m3) :
    live0 np = none ∧ 16 * ncap.toNat ≤ newCap ∧
    16 * st.length + (bs'.drop (16 * st.length)).length = newCap ∧
    SynMemRo rt np regs' live0 newCap st (bs'.drop (16 * st.length)) mR m3 := by
  have herase : (AllocMap.insert live0 stk rawCap).erase stk = live0 := by
    funext p; unfold AllocMap.erase AllocMap.insert
    by_cases hp : p = stk
    · subst hp; simp [hlive]
    · simp [hp]
  rw [herase] at hlive' hm3
  have hnewLe' : 16 * ncap.toNat ≤ newCap := by
    change (ncap * (16 : BitVec 64)).toNat ≤ newCap at hnewLe; rwa [hnewSz] at hnewLe
  have hpwLen : 8 * (lkPairWords st).length = 16 * st.length := by rw [lkPairWords_length]; omega
  have hbsEq : bs' = bytes64 (lkPairWords st) ++ bs'.drop (16 * st.length) := by
    rw [← hpwLen]
    exact bytes_u64_realloc_eq hpre' (by omega)
      (by change _ ≤ (ncap * (16 : BitVec 64)).toNat; rw [hnewSz]; omega)
  exact ⟨hlive', hnewLe', by rw [List.length_drop, hbsLen']; omega,
    by unfold SynMemRo; rw [← hbsEq]; exact hm3⟩

private theorem synReassoc1 {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ (E ⋆ F))) m) :
    (B ⋆ (A ⋆ C ⋆ D ⋆ (E ⋆ F))) m ∧ ((A ⋆ B ⋆ C ⋆ D ⋆ E) ⋆ F) m :=
  ⟨by fperm h, by fperm h⟩

private theorem synPopReassoc2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m ∧ (B ⋆ (A ⋆ C)) m :=
  ⟨by fperm h, by fperm h⟩

private theorem synFwdJoin5 {Γ : Env} {Q : Post [i32]} {X : XPost} {m3 : Mem 64}
    {v1 v2 v3 v4 v5 : BitVec 64}
    {body : Tup Cont [[i64, i64, i64, i64, i64]] → Tup Val [i64, i64, i64, i64, i64] →
      Expr Val Cont [i32]}
    {k : Tup Cont [[i64, i64, i64, i64, i64]] → Expr Val Cont [i32]}
    (hb : ∀ Js, wp Γ Q X (body Js (v1, v2, v3, v4, v5, ())) m3)
    (hk : ∀ J, J (v1, v2, v3, v4, v5, ()) m3 → wp Γ Q X (k (J, ())) m3) :
    wp Γ Q X (Expr.group (sig := [[i64, i64, i64, i64, i64]])
      (fun Js => Blocks.cons (body Js) Blocks.nil) k) m3 :=
  wp_join_state (ts := [i64, i64, i64, i64, i64]) (α := Unit)
    (fun _ => (v1, v2, v3, v4, v5, ())) (fun _ m' => m3 = m')
    (fun J _ _ h1 => h1 ▸ hb (J, ())) (fun J hJ => hk J (hJ () m3 rfl))

private abbrev ldArrRo (ap k : Arg Val i64) (cont : Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  op2 (.add i64) ap (Arg.imm 24) fun pb => op2 (.mul i64) k (Arg.imm 8) fun po =>
  op2 (.add i64) (Arg.var pb.fst) (Arg.var po.fst) fun pe => Expr.load i64 (Arg.var pe.fst) cont

private abbrev synPushLoopExpr (stk apA apB : BitVec 64) (top0Arg szArg : Arg Val i64)
    (kCont : Tup Val [i64, i64] → Val i64 → Val i64 → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p =>
    cmp64 .ugt (Arg.var p.snd.fst) (Arg.imm 1) fun p1 => Expr.jnz (Arg.var p1.fst)
      (op2 (.sub i64) (Arg.var p.snd.fst) (Arg.imm 1) fun pk =>
      op2 (.shl i64) (Arg.var p.fst) (Arg.imm 1) fun psh =>
      op2 (.mul i64) (Arg.var psh.fst) (Arg.imm 8) fun pm =>
      op2 (.add i64) (Arg.var stk) (Arg.var pm.fst) fun pa0 =>
      ldArrRo (Arg.var apA) (Arg.var pk.fst) fun ldA => Expr.store (Arg.var ldA) (Arg.var pa0.fst)
      (op2 (.shl i64) (Arg.var p.fst) (Arg.imm 1) fun psh1 =>
      op2 (.add i64) (Arg.var psh1.fst) (Arg.imm 1) fun psh2 =>
      op2 (.mul i64) (Arg.var psh2.fst) (Arg.imm 8) fun pm1 =>
      op2 (.add i64) (Arg.var stk) (Arg.var pm1.fst) fun pa1 =>
      ldArrRo (Arg.var apB) (Arg.var pk.fst) fun ldB => Expr.store (Arg.var ldB) (Arg.var pa1.fst)
      (op2 (.add i64) (Arg.var p.fst) (Arg.imm 1) fun pt1 =>
      Expr.jump Js.fst (Arg.var pt1.fst, Arg.var pk.fst, PUnit.unit))))
      (ldArrRo (Arg.var apA) (Arg.imm 0) fun ldA0 =>
      ldArrRo (Arg.var apB) (Arg.imm 0) fun ldB0 => kCont p ldA0 ldB0)) Blocks.nil)
  (fun Js => Expr.jump Js.fst (top0Arg, szArg, PUnit.unit))

private abbrev synOomGrowExpr (rt cap stk top need : BitVec 64)
    (kAfter : Tup Val [i64, i64] → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cFree rt stk 2) Blocks.nil) fun Jo =>
  cmp64 .ugt (Arg.var need) (Arg.imm 16777216) fun c1 => Expr.jnz (Arg.var c1.fst)
    (Expr.jump Jo.fst PUnit.unit) (op2 (.sub i64) (Arg.imm 16777216) (Arg.var need) fun r1 =>
  cmp64 .ugt (Arg.var top) (Arg.var r1.fst) fun c2 => Expr.jnz (Arg.var c2.fst)
    (Expr.jump Jo.fst PUnit.unit) (Expr.group (sig := [[i64, i64]])
    (fun _ => Blocks.cons kAfter Blocks.nil) fun Js =>
    op2 (.add i64) (Arg.var top) (Arg.var need) fun psum =>
    cmp64 .ugt (Arg.var psum.fst) (Arg.var cap) fun pcmp => Expr.jnz (Arg.var pcmp.fst)
      (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pn =>
        op2 (.mul i64) (Arg.var pn.fst) (Arg.imm 16) fun psz =>
        .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
          (Arg.var rt, Arg.var stk, Arg.var psz.fst, PUnit.unit) fun pnp =>
        cmp64 .eq (Arg.var pnp.fst) (Arg.imm 0) fun pz => Expr.jnz (Arg.var pz.fst)
          (cFree rt stk 2) (Expr.jump Js.fst (Arg.var pn.fst, Arg.var pnp.fst, PUnit.unit)))
        Blocks.nil) fun Js1 =>
        Expr.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun pn =>
          op2 (.add i64) (Arg.var top) (Arg.var need) fun pt =>
          cmp64 .ult (Arg.var pn.fst) (Arg.var pt.fst) fun pl => Expr.jnz (Arg.var pl.fst)
            (op2 (.shl i64) (Arg.var pn.fst) (Arg.imm 1) fun pnxt =>
            Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
              op2 (.add i64) (Arg.var top) (Arg.var need) fun pt2 =>
              Expr.jump Js1.fst (Arg.var pt2.fst, PUnit.unit)) Blocks.nil) fun Js3 =>
            cmp64 .ule (Arg.var pnxt.fst) (Arg.var pn.fst) fun p0 => Expr.jnz (Arg.var p0.fst)
              (Expr.jump Js3.fst PUnit.unit) (cmp64 .ugt (Arg.var pnxt.fst) (Arg.imm 16777216)
              fun p1 => Expr.jnz (Arg.var p1.fst) (Expr.jump Js3.fst PUnit.unit)
                (Expr.jump Js2.fst (Arg.var pnxt.fst, PUnit.unit))))
            (Expr.jump Js1.fst (Arg.var pn.fst, PUnit.unit))) Blocks.nil)
        fun Js2 => Expr.jump Js2.fst (Arg.var cap, PUnit.unit))
      (Expr.jump Js.fst (Arg.var cap, Arg.var stk, PUnit.unit))))

private theorem synRo_free_ret_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt stk : BitVec 64} {res : BitVec 32} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List SynPairRo} {tail : List UInt8}
    {mR m2 : Mem 64} (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hgeom : SameRegionsGeom regs0 regs) (hstk0 : stk ≠ 0#64) (hlive : live0 stk = none)
    (htot : 16 * st.length + tail.length = rawCap)
    (hm2 : SynMemRo rt stk regs live0 rawCap st tail mR m2)
    (hQ0 : SynPostRo rt regs0 live0 mR Q) : wp Γ Q X (cFree rt stk res) m2 := by
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
  exact lkStackFreeSpec hstk0 hlive (synMemRo_len htot) hm2 fun regs' m3 hgeom' hm3 =>
    hQ0 res regs' m3 (SameRegionsGeom.trans hgeom hgeom') hm3

private theorem synRo_pushLoop_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt stk apA apB : BitVec 64} {top0Arg : Arg Val i64} {regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {argsA argsB : List LkSyntax}
    {elemsA elemsB : List (BitVec 64)} {RaA RaB : Mem 64 → Prop} {mR m0 : Mem 64}
    {st0 : List SynPairRo} {tail0 : List UInt8} {targetS : Nat}
    {kCont : Tup Val [i64, i64] → Val i64 → Val i64 → Expr Val Cont [i32]}
    (hszPos : 0 < elemsA.length) (hszLe : elemsA.length ≤ 0x01000001)
    (hlenEq : elemsA.length = elemsB.length)
    (hlenA : argsA.length = elemsA.length) (hlenB : argsB.length = elemsB.length)
    (harrA : (cell64 (apA + 8#64) (BitVec.ofNat 64 elemsA.length) ⋆
      array64 (apA + 24#64) elemsA ⋆ RaA) mR)
    (harrB : (cell64 (apB + 8#64) (BitVec.ofNat 64 elemsB.length) ⋆
      array64 (apB + 24#64) elemsB ⋆ RaB) mR)
    (hlistA : UpSyntaxListAt mR elemsA argsA) (hlistB : UpSyntaxListAt mR elemsB argsB)
    (hstLen0 : st0.length = top0Arg.val.toNat)
    (htopBound : top0Arg.val.toNat + (elemsA.length - 1) ≤ 0x01000000)
    (hrawBound : 16 * (top0Arg.val.toNat + (elemsA.length - 1)) ≤ rawCap)
    (htotLen0 : 16 * st0.length + tail0.length = rawCap) (hfit : stk.toNat + rawCap < 2 ^ 64)
    (hstMem0 : SynStMemRo mR st0)
    (hS0 : synListSz argsA + synListSz argsB + synPairSzSum st0 = targetS)
    (hm0 : SynMemRo rt stk regs live0 rawCap st0 tail0 mR m0)
    (hCont : ∀ (topF : BitVec 64) (stF : List SynPairRo) (tailF : List UInt8) (mF : Mem 64),
      stF.length = topF.toNat → topF.toNat = top0Arg.val.toNat + (elemsA.length - 1) →
      16 * stF.length + tailF.length = rawCap → SynStMemRo mR stF →
      synSz (argsA[0]'(by omega)) + synSz (argsB[0]'(by omega)) + synPairSzSum stF = targetS →
      SynMemRo rt stk regs live0 rawCap stF tailF mR mF →
      wp Γ Q X (kCont (topF, 1#64, PUnit.unit) (elemsA[0]'hszPos) (elemsB[0]'(by omega))) mF) :
    wp Γ Q X (synPushLoopExpr stk apA apB top0Arg (Arg.var (BitVec.ofNat 64 elemsA.length)) kCont)
      m0 := by
  have hszTn : (BitVec.ofNat 64 elemsA.length).toNat = elemsA.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have htkA0 : argsA.take (BitVec.ofNat 64 elemsA.length).toNat = argsA := by
    rw [hszTn, ← hlenA, List.take_length]
  have htkB0 : argsB.take (BitVec.ofNat 64 elemsA.length).toNat = argsB := by
    rw [hszTn, hlenEq, ← hlenB, List.take_length]
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List SynPairRo × List UInt8)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.1.toNat)
    (fun s => let (top, k, st, tail) := s
      1 ≤ k.toNat ∧ k.toNat ≤ elemsA.length ∧ st.length = top.toNat ∧
      top.toNat + (k.toNat - 1) = top0Arg.val.toNat + (elemsA.length - 1) ∧
      16 * st.length + tail.length = rawCap ∧ SynStMemRo mR st ∧
      synListSz (argsA.take k.toNat) + synListSz (argsB.take k.toNat) + synPairSzSum st = targetS)
    (fun s => SynMemRo rt stk regs live0 rawCap s.2.2.1 s.2.2.2 mR) emp
    (fun _L hL => hL (top0Arg.val, BitVec.ofNat 64 elemsA.length, st0, tail0) m0
      ⟨by omega, by omega, hstLen0, by omega, htotLen0, hstMem0,
        by rw [htkA0, htkB0]; exact hS0⟩ (by rw [sep_emp]; exact hm0))
    fun _L ⟨top, k, st, tail⟩ m1 ⟨hkGe, hkLe, hstLen, hsum, htotLen, hstMem, hS⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hkGe hkLe hstLen hsum htotLen hstMem hS hm1 ⊢
  have hm1_R := synMemRo_R hm1
  by_cases hkGt : 1 < k.toNat
  · have hugt : (1#64 : BitVec 64).ult k = true := by unfold BitVec.ult; simp [hkGt]
    have hk1 : (k - 1#64).toNat = k.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
        show (1#64 : BitVec 64).toNat = 1 from rfl]
    have htail16 : 16 ≤ tail.length := by omega
    obtain ⟨v0, v1, haddr0, haddr1, hm1_sp⟩ :=
      lkPairStackPushPrep hstLen (by omega) htail16 htotLen hfit hm1
    have hm1_sp0 : (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
        (cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
         bytes stk (bytes64 (lkPairWords st)) ⋆
         bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tail.drop 16) ⋆
         (MultiHeapInv rt regs (AllocMap.insert live0 stk rawCap) ⋆ Eq mR))) m1 := by
      fperm hm1_sp
    have hldA := synArr_load_elem (k := k - 1#64) (by rw [hk1]; omega) (by omega) harrA hm1_R
    refine FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t hugt (FC.Head.head_wp_sub rfl rfl
      (FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
      (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl ⟨_, hldA, ?_⟩))))))))
    let eaK := elemsA[(k - 1#64).toNat]'(by rw [hk1]; omega)
    let ebK := elemsB[(k - 1#64).toNat]'(by rw [hk1]; omega)
    refine store_cell64_step _ eaK hm1_sp0 haddr0 fun m2 hm2 => ?_
    obtain ⟨hm2_1, hm2_R⟩ := synReassoc1 hm2
    have hldB := synArr_load_elem (k := k - 1#64) (by rw [hk1]; omega) (by omega) harrB hm2_R
    refine FC.Head.head_wp_shl rfl rfl (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl
      (FC.Head.head_wp_add rfl rfl ⟨_, hldB, ?_⟩))))))
    refine store_cell64_step _ ebK hm2_1 haddr1 fun m3 hm3 => ?_
    have htop1 : (top + 1#64).toNat = top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    let saK := argsA[k.toNat - 1]'(by omega); let sbK := argsB[k.toNat - 1]'(by omega)
    have hm3' : SynMemRo rt stk regs live0 rawCap (st ++ [(eaK, ebK, saK, sbK)]) (tail.drop 16) mR
        m3 := lkPairStackPushFinish (x := (saK, sbK)) htail16 htotLen hfit (by fperm hm3)
    have hS' := synPushStep_sz (ea := eaK) (eb := ebK) hkGt (by omega) (by omega) hS
    have hstMem' : SynStMemRo mR (st ++ [(eaK, ebK, saK, sbK)]) := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hstMem e h1
      · simp at h2; subst h2
        have hA := upSyntaxList_get hlistA (k.toNat - 1) (by omega) (by omega)
        have hB := upSyntaxList_get hlistB (k.toNat - 1) (by omega) (by omega)
        exact ⟨by simpa [eaK, saK, hk1] using hA, by simpa [ebK, sbK, hk1] using hB⟩
    exact FC.Head.head_wp_add rfl rfl (ih (top + 1#64, k - 1#64, st ++ [(eaK, ebK, saK, sbK)],
      tail.drop 16) m3 (by dsimp only; rw [hk1]; omega)
      ⟨by rw [hk1]; omega, by rw [hk1]; omega, by simp [htop1, hstLen], by rw [hk1, htop1]; omega,
        by simp [List.length_drop]; omega, hstMem', by rw [hk1]; exact hS'⟩
      (by rw [sep_emp]; exact hm3'))
  · have hugt : (1#64 : BitVec 64).ult k = false := by unfold BitVec.ult; simp [hkGt]
    have hkEq1 : k.toNat = 1 := by omega
    have hkBv1 : k = 1#64 := BitVec.eq_of_toNat_eq (by rw [hkEq1]; rfl)
    have hldA0 := synArr_load_elem (k := 0#64) hszPos (by omega) harrA hm1_R
    have hldB0 := synArr_load_elem (k := 0#64) (by change 0 < _; omega) (by omega) harrB hm1_R
    have hSF := synPushExit_sz (argsA := argsA) (argsB := argsB) (by omega) (by omega)
      (hkEq1 ▸ hS)
    exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_f hugt (FC.Head.head_wp_add rfl rfl
      (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨_, hldA0,
      FC.Head.head_wp_add rfl rfl (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
      ⟨_, hldB0, by
        rw [hkBv1]; exact hCont top st tail m1 hstLen (by omega) htotLen hstMem hSF hm1⟩))⟩))))

private theorem synRo_oomGrow_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt cap stk top need : BitVec 64} {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {rawCap : Nat} {st : List SynPairRo} {tail : List UInt8} {mR m3 : Mem 64}
    {kAfter : Tup Val [i64, i64] → Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hStk : SynStkRo rt cap stk top regs0 regs live0 rawCap st tail mR m3)
    (hQ0 : SynPostRo rt regs0 live0 mR Q)
    (hAfter : ∀ (cap' stk' : BitVec 64) (regs' : List RegionEntry) (rawCap' : Nat)
      (tail' : List UInt8) (m4 : Mem 64),
      SynStkRo rt cap' stk' top regs0 regs' live0 rawCap' st tail' mR m4 →
      top.toNat + need.toNat ≤ 0x01000000 → top.toNat + need.toNat ≤ cap'.toNat →
      wp Γ Q X (kAfter (cap', stk', PUnit.unit)) m4) :
    wp Γ Q X (synOomGrowExpr rt cap stk top need kAfter) m3 := by
  rcases hStk with ⟨⟨hgeom, hstk0, hlive, hstLen, htopLe, hcapPos, hcapLe, hrawCap,
    htotLen, hfit⟩, hm3⟩
  refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m')
    (fun _ _ m' hm' => by
      subst hm'; exact synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 hQ0)
    (fun Jo hJo => ?_)
  by_cases hneedBig : 0x01000000 < need.toNat
  · exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t (bv64_ult_t hneedBig) (hJo () m3 rfl))
  · have hremTn : ((16777216 : BitVec 64) - need).toNat = 0x01000000 - need.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change _ ≤ 0x01000000; omega)]; rfl
    refine FC.Head.head_wp_cmp_ugt rfl rfl
      (cmp_f (bv64_ult_f hneedBig) (FC.Head.head_wp_sub rfl rfl ?_))
    by_cases htopBig : 0x01000000 - need.toNat < top.toNat
    · exact FC.Head.head_wp_cmp_ugt rfl rfl
        (cmp_t (bv64_ult_t (by dsimp only [Arg.val]; rw [hremTn]; exact htopBig)) (hJo () m3 rfl))
    · have hsumLe : top.toNat + need.toNat ≤ 0x01000000 := by omega
      have htnTn : (top + need).toNat = top.toNat + need.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      refine FC.Head.head_wp_cmp_ugt rfl rfl
        (cmp_f (bv64_ult_f (by dsimp only [Arg.val]; rw [hremTn]; exact htopBig)) ?_)
      refine wp_join_state (ts := [i64, i64])
        (α := BitVec 64 × BitVec 64 × List RegionEntry × Nat × List UInt8)
        (fun s => (s.1, s.2.1, ()))
        (fun s m4 => let (cap', stk', regs', rawCap', tail') := s
          SynStkRo rt cap' stk' top regs0 regs' live0 rawCap' st tail' mR m4 ∧
          top.toNat + need.toNat ≤ cap'.toNat)
        (fun _ ⟨cap', stk', regs', rawCap', tail'⟩ m4 ⟨hS', hge'⟩ =>
          hAfter cap' stk' regs' rawCap' tail' m4 hS' hsumLe hge')
        (fun Jg hJg => ?_)
      refine FC.Head.head_wp_add rfl rfl ?_
      by_cases hgrow : cap.toNat < top.toNat + need.toNat
      · refine FC.Head.head_wp_cmp_ugt rfl rfl
          (cmp_t (bv64_ult_t (by dsimp only [Arg.val]; rw [htnTn]; exact hgrow)) ?_)
        refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
          (fun ncap m' => m3 = m' ∧ top.toNat + need.toNat ≤ ncap.toNat ∧
            ncap.toNat ≤ 0x01000000) ?_ ?_
        · rintro _Jnc ncap _ ⟨rfl, hncGe, hncLe⟩
          have hncPos : 0 < ncap.toNat := by omega
          have hnsz : (ncap * (16 : BitVec 64)).toNat = 16 * ncap.toNat := by
            rw [BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
              Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
          have hnszNe : ncap * (16 : BitVec 64) ≠ 0#64 := fun h => by
            have ht := congrArg BitVec.toNat h; rw [hnsz] at ht
            change 16 * ncap.toNat = 0 at ht; omega
          refine FC.Head.head_wp_mul rfl rfl ?_
          apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val, c0MheapReallocSpec]
          rw [ite_eq_right hstk0]
          refine ⟨regs, AllocMap.insert live0 stk rawCap, Eq mR, rawCap,
            bytes64 (lkPairWords st) ++ tail, by simp [AllocMap.insert], synMemRo_len htotLen, hm3,
            ?_⟩
          split
          · rename_i hz; exact absurd hz hnszNe
          rintro np m4 (⟨rfl, _, hm4⟩ |
            ⟨regs', newCap, bs', hgeom', hnp0, _, hnewLe, _, _, _, hfit', hlive',
              hbsLen', hpre', hm4⟩)
          · exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl
              (synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen hm4 hQ0))
          · obtain ⟨hlive0', hnewLe', htotLen', hm4'⟩ :=
              synReallocFinish hlive (by omega) hnsz (by omega) hnewLe hbsLen' hlive' hpre' hm4
            exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne hnp0)
              (hJg (ncap, np, regs', newCap, bs'.drop (16 * st.length)) m4
                ⟨⟨⟨SameRegionsGeom.trans hgeom hgeom', hnp0, hlive0', hstLen, by omega, hncPos,
                  hncLe, hnewLe', htotLen', hfit'⟩, hm4'⟩, hncGe⟩))
        · intro Jnc hJnc
          refine wp_while_record (ts := [i64]) (α := BitVec 64) (fun v => (v, ()))
            (fun v => 0x01000000 - v.toNat) (fun v => 0 < v.toNat ∧ v.toNat ≤ 0x01000000)
            (fun _ => Eq m3) emp (fun _Lnc hLnc => hLnc cap m3 ⟨hcapPos, hcapLe⟩ (by rw [sep_emp]))
            fun _Lnc ncap m4 ⟨hncPos, hncLe⟩ hm4 ihN => ?_
          rw [sep_emp] at hm4; subst hm4; dsimp only [Blocks.get] at hncPos hncLe ⊢
          refine FC.Head.head_wp_add rfl rfl ?_
          by_cases hltN : ncap.toNat < top.toNat + need.toNat
          · have hnxtTn : (ncap <<< (1 : BitVec 64)).toNat = 2 * ncap.toNat := by
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                show (1 : BitVec 64).toNat = 1 from rfl,
                Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
            have huleF : (ncap <<< (1 : BitVec 64)).ule ncap = false := by
              apply Bool.eq_false_iff.mpr; unfold BitVec.ule; rw [hnxtTn]; simp; omega
            refine FC.Head.head_wp_cmp_ult rfl rfl
              (cmp_t (bv64_ult_t (by dsimp only [Arg.val]; rw [htnTn]; exact hltN))
                (FC.Head.head_wp_shl rfl rfl ?_))
            refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m')
              (fun _ _ m' hm' => by
                subst hm'; exact FC.Head.head_wp_add rfl rfl (hJnc (top + need) m3
                  ⟨rfl, by rw [htnTn]; exact Nat.le_refl _, by rw [htnTn]; omega⟩))
              (fun Jb hJb => ?_)
            refine FC.Head.head_wp_cmp_ule rfl rfl (cmp_f huleF ?_)
            by_cases hnxtBig : 0x01000000 < 2 * ncap.toNat
            · exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t (bv64_ult_t (by
                change 0x01000000 < (ncap <<< (1 : BitVec 64)).toNat; rw [hnxtTn]; exact hnxtBig))
                (hJb () m3 rfl))
            · exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_f (bv64_ult_f (by
                change ¬ 0x01000000 < (ncap <<< (1 : BitVec 64)).toNat
                rw [hnxtTn]; exact hnxtBig))
                (ihN (ncap <<< (1 : BitVec 64)) m3 (by rw [hnxtTn]; omega)
                  ⟨by rw [hnxtTn]; omega, by rw [hnxtTn]; omega⟩ (by rw [sep_emp])))
          · exact FC.Head.head_wp_cmp_ult rfl rfl
              (cmp_f (bv64_ult_f (by dsimp only [Arg.val]; rw [htnTn]; exact hltN))
                (hJnc ncap m3 ⟨rfl, by omega, hncLe⟩))
      · exact FC.Head.head_wp_cmp_ugt rfl rfl
          (cmp_f (bv64_ult_f (by dsimp only [Arg.val]; rw [htnTn]; exact hgrow))
            (hJg (cap, stk, regs, rawCap, tail) m3
              ⟨⟨⟨hgeom, hstk0, hlive, hstLen, htopLe, hcapPos, hcapLe, hrawCap,
                htotLen, hfit⟩, hm3⟩, by omega⟩))

private theorem synRo_dfsIdent_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool cap stk top ca cb : BitVec 64} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List SynPairRo} {tail : List UInt8}
    {mR m3 : Mem 64} {infoA infoB : LkSourceInfo} {ra rb : LkSubstringRaw}
    {va vb : LkName} {pa pb : List LkSyntaxPreresolved} {kOk : Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqRoSafeSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hPrEq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqRoSafeSpec)
    (hStk : SynStkRo rt cap stk top regs0 regs live0 rawCap st tail mR m3)
    (hsa : UpSyntaxAt mR ca (.ident infoA ra va pa))
    (hsb : UpSyntaxAt mR cb (.ident infoB rb vb pb))
    (hQ0 : SynPostRo rt regs0 live0 mR Q) (hOk : wp Γ Q X kOk m3) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => cFree rt stk 0) Blocks.nil)
      fun Js =>
        cGet ca 1 fun p1 => cGet cb 1 fun p2 => cCall2 "lk_substring_raw_eq" p1.fst p2.fst fun r1 =>
        cmp32 .eq (Arg.var r1.fst) (Arg.imm 0) fun c1 =>
        Expr.jnz (Arg.var c1.fst) (Expr.jump Js.fst PUnit.unit)
          (cGet ca 2 fun p3 => cGet cb 2 fun p4 =>
          cCall3 "lk_name_eq" pool p3.fst p4.fst fun r2 =>
          cmp32 .eq (Arg.var r2.fst) (Arg.imm 0) fun c2 =>
          Expr.jnz (Arg.var c2.fst) (Expr.jump Js.fst PUnit.unit)
            (cGet ca 3 fun p5 => cGet cb 3 fun p6 =>
            cCall3 "lk_preresolved_list_eq" pool p5.fst p6.fst fun r3 =>
            cmp32 .eq (Arg.var r3.fst) (Arg.imm 0) fun c3 =>
            Expr.jnz (Arg.var c3.fst) (Expr.jump Js.fst PUnit.unit) kOk))) m3 := by
  rcases hStk with ⟨⟨hgeom, hstk0, hlive, _, _, _, _, _, htotLen, _⟩, hm3⟩
  rcases hsa with ⟨_, _, _, _, _, _, _, _, hmA, hrA, hvA, hpA⟩
  rcases hsb with ⟨_, _, _, _, _, _, _, _, hmB, hrB, hvB, hpB⟩
  have hm3_R := synMemRo_R hm3
  refine wp_join_state0 (α := Unit) (fun _ m' => m3 = m')
    (fun _ _ m' hm' => by
      subst hm'; exact synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 hQ0)
    (fun Jf hJf => ?_)
  refine wpGet3 hGet (bv64_add_off1_l ca) hmA hm3_R (wpGet3 hGet (bv64_add_off1_l cb) hmB hm3_R
    (wpSubEqRo hSubEq hm3_R hrA hrB fun r1 => ?_))
  by_cases h1 : r1 = 0#32
  · subst h1; exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl (hJf () m3 rfl))
  · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne h1)
      (wpGet2 hGet (bv64_add_off2_c ca) hmA hm3_R (wpGet2 hGet (bv64_add_off2_c cb) hmB hm3_R
        (wpNEqRo hNEq hm3_R hvA hvB fun r2 => ?_))))
    by_cases h2 : r2 = 0#32
    · subst h2; exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl (hJf () m3 rfl))
    · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne h2)
        (wpGet1 hGet (bv64_add_off3_c ca) hmA hm3_R (wpGet1 hGet (bv64_add_off3_c cb) hmB hm3_R
          (wpPrEqRo hPrEq hm3_R hpA hpB fun r3 => ?_))))
      by_cases h3 : r3 = 0#32
      · subst h3; exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl (hJf () m3 rfl))
      · exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne h3) hOk)

private theorem synRo_dfsNode_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    {rt pool cap stk top ca cb : BitVec 64} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {rawCap : Nat} {st : List SynPairRo} {tail : List UInt8}
    {mR m3 : Mem 64} {infoA infoB : LkSourceInfo} {ka kb : LkName}
    {argsA argsB : List LkSyntax} {L : Cont [i64, i64, i64, i64, i64]}
    {kEmpty : Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hStk : SynStkRo rt cap stk top regs0 regs live0 rawCap st tail mR m3)
    (hsa : UpSyntaxAt mR ca (.node infoA ka argsA))
    (hsb : UpSyntaxAt mR cb (.node infoB kb argsB))
    (hstMem : SynStMemRo mR st) (hQ0 : SynPostRo rt regs0 live0 mR Q)
    (hEmpty : wp Γ Q X kEmpty m3)
    (hStep : ∀ (cap' stk' topF ca' cb' : BitVec 64) (sa' sb' : LkSyntax) (stF : List SynPairRo)
      (regs' : List RegionEntry) (rawCap' : Nat) (tailF : List UInt8) (m5 : Mem 64),
      synSz sa' + synSz sb' + synPairSzSum stF <
        synSz (.node infoA ka argsA) + synSz (.node infoB kb argsB) + synPairSzSum st →
      SynStkRo rt cap' stk' topF regs0 regs' live0 rawCap' stF tailF mR m5 →
      UpSyntaxAt mR ca' sa' → UpSyntaxAt mR cb' sb' → SynStMemRo mR stF →
      L (cap', stk', topF, ca', cb', PUnit.unit) m5) :
    wp Γ Q X
      (cGet ca 1 fun p1 => cGet cb 1 fun p2 => cCall3 "lk_name_eq" pool p1.fst p2.fst fun rn =>
      cmp32 .eq (Arg.var rn.fst) (Arg.imm 0) fun cn => Expr.jnz (Arg.var cn.fst) (cFree rt stk 0)
        (cGet ca 2 fun pa => cGet cb 2 fun pb =>
        op2 (.add i64) (Arg.var pa.fst) (Arg.imm 8) fun sza => Expr.load i64 (Arg.var sza.fst)
        fun sz => op2 (.add i64) (Arg.var pb.fst) (Arg.imm 8) fun szb =>
        Expr.load i64 (Arg.var szb.fst) fun sz2 =>
        cmp64 .ne (Arg.var sz) (Arg.var sz2) fun csz => Expr.jnz (Arg.var csz.fst) (cFree rt stk 0)
          (cmp64 .ugt (Arg.var sz) (Arg.imm 0) fun cpos => Expr.jnz (Arg.var cpos.fst)
            (op2 (.sub i64) (Arg.var sz) (Arg.imm 1) fun pneed =>
            synOomGrowExpr rt cap stk top pneed.fst fun pg =>
              synPushLoopExpr pg.snd.fst pa.fst pb.fst (Arg.var top) (Arg.var sz) fun pl ldA ldB =>
                Expr.jump L (Arg.var pg.fst, Arg.var pg.snd.fst, Arg.var pl.fst,
                  Arg.var ldA, Arg.var ldB, PUnit.unit)) kEmpty))) m3 := by
  have hStk0 := hStk
  rcases hStk with ⟨⟨hgeom, hstk0, hlive, hstLen, _, _, _, _, htotLen, _⟩, hm3⟩
  rcases hsa with ⟨_, _, _, _, elemsA, _, _, _, _, hmA, hkA, hlenA, harrA, hlistA⟩
  rcases hsb with ⟨_, _, _, _, elemsB, _, _, _, _, hmB, hkB, hlenB, harrB, hlistB⟩
  have hlenAE := upSyntaxList_len hlistA; have hlenBE := upSyntaxList_len hlistB
  have hm3_R := synMemRo_R hm3
  refine wpGet2 hGet (bv64_add_off1_l ca) hmA hm3_R (wpGet2 hGet (bv64_add_off1_l cb) hmB hm3_R
    (wpNEqRo hNEq hm3_R hkA hkB fun rn => ?_))
  by_cases hrn : rn = 0#32
  · subst hrn
    exact FC.Head.head_wp_cmp_eq rfl rfl
      (cmp_t rfl (synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 hQ0))
  · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne hrn)
      (wpGet1 hGet (bv64_add_off2_c ca) hmA hm3_R (wpGet1 hGet (bv64_add_off2_c cb) hmB hm3_R
        (FC.Head.head_wp_add rfl rfl ⟨_, synArr_load_size harrA hm3_R,
          FC.Head.head_wp_add rfl rfl ⟨_, synArr_load_size harrB hm3_R, ?_⟩⟩))))
    by_cases hlenEq : elemsA.length = elemsB.length
    · have hszEq : BitVec.ofNat 64 elemsA.length = BitVec.ofNat 64 elemsB.length := by rw [hlenEq]
      rw [hszEq]; refine FC.Head.head_wp_cmp_ne rfl rfl (cmp_f (by simp) ?_)
      by_cases hszZ : elemsB.length = 0
      · rw [hszZ]; exact FC.Head.head_wp_cmp_ugt rfl rfl (cmp_f rfl hEmpty)
      · have hugtZ : (0#64 : BitVec 64).ult (BitVec.ofNat 64 elemsB.length) = true := by
          rw [bv64_ult_ofNat_eq (by omega) (by decide)]; exact decide_eq_true (by omega)
        have hneedTn : (BitVec.ofNat 64 elemsB.length - (1 : BitVec 64)).toNat =
            elemsB.length - 1 := by
          rw [BitVec.toNat_sub_of_le (by
                rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                change 1 ≤ elemsB.length; omega),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
        refine FC.Head.head_wp_cmp_ugt rfl rfl (cmp_t hugtZ (FC.Head.head_wp_sub rfl rfl ?_))
        refine synRo_oomGrow_wp hFree hRealloc hStk0 hQ0 ?_
        rintro cap' stk' regs' rawCap' tail' m4 ⟨⟨hgeom', hstk0', hlive', _, _, hcapPos', hcapLe',
          hrawCap', htotLen', hfit'⟩, hm4⟩ hsumLe' hcapGe'
        dsimp only [Arg.val] at hsumLe' hcapGe' ⊢
        rw [hneedTn] at hsumLe' hcapGe'; rw [← hszEq]
        refine synRo_pushLoop_wp (top0Arg := Arg.var top) (st0 := st) (tail0 := tail')
          (targetS := synListSz argsA + synListSz argsB + synPairSzSum st)
          (by omega) (by omega) hlenEq hlenAE hlenBE harrA harrB hlistA hlistB hstLen
          (by dsimp only [Arg.val]; omega) (by dsimp only [Arg.val]; omega) htotLen' hfit' hstMem
          rfl hm4 ?_
        intro topF stF tailF m5 hstLenF htopEqF htotLenF hstMemF hSF hm5
        exact hStep cap' stk' topF (elemsA[0]'(by omega)) (elemsB[0]'(by omega))
          (argsA[0]'(by omega)) (argsB[0]'(by omega)) stF regs' rawCap' tailF m5
          (by rw [hSF]; simp only [synSz_node]; omega)
          ⟨⟨hgeom', hstk0', hlive', hstLenF, by dsimp only [Arg.val] at htopEqF; omega,
            hcapPos', hcapLe', hrawCap', htotLenF, hfit'⟩, hm5⟩
          (upSyntaxList_get hlistA 0 (by omega) (by omega))
          (upSyntaxList_get hlistB 0 (by omega) (by omega)) hstMemF
    · have hszNe : BitVec.ofNat 64 elemsA.length ≠ BitVec.ofNat 64 elemsB.length :=
        fun h => hlenEq (bv64_ofNat_inj (by omega) (by omega) h)
      exact FC.Head.head_wp_cmp_ne rfl rfl (cmp_t (by simp [hszNe])
        (synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 hQ0))

public section

attribute [local irreducible] sfCanonΓL1

/-- Total-safety WP for compiled `lk_syntax_eq` over `< 2^31` `UpSyntaxAt`. -/
theorem lk_syntax_eq_roSafe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hSubEq : Γ.Has "lk_substring_raw_eq" lkSubstringRawEqRoSafeSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hPrEq : Γ.Has "lk_preresolved_list_eq" lkPreresolvedListEqRoSafeSpec) :
    ∀ xs m Q X, lkSyntaxEqRoSafeSpec xs m Q X → Func.wp Γ lk_syntax_eq.body xs m Q X := by
  dsimp [lk_syntax_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨sa0, sb0, regs0, live0, mR, hm0, ha0, hb0, hQ0⟩
  unfold Func.wp lk_syntax_eq_body
  have hQ0_same : ∀ res, Q (res, ()) m0 := fun res =>
    hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0
  by_cases hab0 : a0 = b0
  · subst hab0; have hQ := hQ0_same 1#32; sym => fsteps; tactic => exact hQ
  · sym => fsteps_nogrp; ftactic =>
      refine wpTagSynRo hTag hm0 ha0 (wpTagSynRo hTag hm0 hb0 ?_)
      by_cases ht0 : synTag32 sa0 = synTag32 sb0
      · cases sa0 <;> cases sb0 <;> try (simp at ht0)
        · exact absurd (ha0.trans hb0.symm) hab0
        · rename_i infoA0 ka0 argsA0 infoB0 kb0 argsB0
          rcases ha0 with ⟨_, _, _, _, elemsA0, _, _, _, _, hmA0, hkA0, hlenA0, harrA0, hlistA0⟩
          rcases hb0 with ⟨_, _, _, _, elemsB0, _, _, _, _, hmB0, hkB0, hlenB0, harrB0, hlistB0⟩
          have hlenA0E := upSyntaxList_len hlistA0; have hlenB0E := upSyntaxList_len hlistB0
          sym => fsteps_nogrp; ftactic =>
            refine wpGet2 hGet (bv64_add_off1_l a0) hmA0 hm0 ?_
            refine wpGet2 hGet (bv64_add_off1_l b0) hmB0 hm0 ?_
            refine wpNEqRo hNEq hm0 hkA0 hkB0 fun rn0 => ?_
            by_cases hrn0 : rn0 = 0#32
            · subst hrn0; have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ
            · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne hrn0)
                (wpGet1 hGet (bv64_add_off2_c a0) hmA0 hm0
                  (wpGet1 hGet (bv64_add_off2_c b0) hmB0 hm0
                    (FC.Head.head_wp_add rfl rfl ⟨_, synArr_load_size harrA0 hm0,
                      FC.Head.head_wp_add rfl rfl ⟨_, synArr_load_size harrB0 hm0, ?_⟩⟩))))
              by_cases hlenEq0 : elemsA0.length = elemsB0.length
              · have hszEq0 : BitVec.ofNat 64 elemsA0.length = BitVec.ofNat 64 elemsB0.length := by
                  rw [hlenEq0]
                rw [hszEq0]
                by_cases hszZ0 : elemsB0.length = 0
                · rw [hszZ0]; have hQ := hQ0_same 1#32; sym => fsteps; tactic => exact hQ
                · have hszNeZ0 : BitVec.ofNat 64 elemsB0.length ≠ 0#64 :=
                    fun h => hszZ0 (bv64_ofNat_inj (by omega) (by decide) h)
                  by_cases hbig0 : 0x01000000 < elemsB0.length
                  · have hugt0 : (0x01000000#64 : BitVec 64).ult
                        (BitVec.ofNat 64 elemsB0.length) = true := by
                      rw [bv64_ult_ofNat_eq (by omega) (by decide)]; exact decide_eq_true hbig0
                    have hQ := hQ0_same 2#32; sym => fsteps; tactic => exact hQ
                  · have hugt0 : (0x01000000#64 : BitVec 64).ult
                        (BitVec.ofNat 64 elemsB0.length) = false := by
                      rw [bv64_ult_ofNat_eq (by omega) (by decide)]; exact decide_eq_false hbig0
                    sym => fsteps_nogrp; ftactic =>
                      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
                        (fun v m' => m0 = m' ∧ elemsA0.length ≤ v.toNat ∧ 32 ≤ v.toNat ∧
                          v.toNat ≤ 0x01000000) ?_ ?_
                      · rintro _Jc cap0 _ ⟨rfl, hcapGeSz, hcapGe32, hcapLe0⟩
                        have hsz16 : (cap0 * (16 : BitVec 64)).toNat = 16 * cap0.toNat := by
                          rw [BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
                            Nat.mul_comm _ 16, Nat.mod_eq_of_lt (by omega)]
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hMalloc
                          dsimp only [vals, Arg.val, c0MheapMallocSpec]
                          refine ⟨regs0, live0, Eq mR, hm0, ?_⟩
                          rintro raw m1 (⟨rfl, _, hm1⟩ | ⟨regs1, ac1, hgeom1, hraw0, _, hac1,
                            _, _, _, hfit1, hlive1, hm1⟩)
                          · have hQ := hQ0 2#32 regs0 m1 (SameRegionsGeom.refl regs0) hm1
                            sym => fsteps; tactic => exact hQ
                          · obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack
                              (by fperm hm1 : (region raw ac1 ⋆
                                (MultiHeapInv rt regs1
                                  (AllocMap.insert live0 raw ac1) ⋆ Eq mR)) m1)
                            have hac1' : 16 * cap0.toNat ≤ ac1 := by
                              change (cap0 * (16 : BitVec 64)).toNat ≤ ac1 at hac1
                              rwa [hsz16] at hac1
                            have hm1' : SynMemRo rt raw regs1 live0 ac1 [] bs1 mR m1 := by
                              unfold SynMemRo; fperm hm1r
                            sym => fsteps_nogrp; ftactic =>
                              rw [← hszEq0]
                              refine synRo_pushLoop_wp (top0Arg := Arg.imm 0) (st0 := [])
                                (tail0 := bs1)
                                (targetS := synListSz argsA0 + synListSz argsB0)
                                (by omega) (by omega) hlenEq0 hlenA0E hlenB0E harrA0 harrB0
                                hlistA0 hlistB0 rfl (by simp; omega) (by simp; omega)
                                (by simp [hbs1Len]) hfit1 (fun _ h => by simp at h)
                                (by simp [synPairSzSum]) hm1' ?_
                              intro top1 st1 tail1 m2 hstLen1 htopEq1 htotLen1 hstMem1 _ hm2
                              refine wp_while_record (ts := [i64, i64, i64, i64, i64])
                                (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
                                  LkSyntax × LkSyntax × List SynPairRo ×
                                  List RegionEntry × Nat × List UInt8)
                                (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, ()))
                                (fun s => synSz s.2.2.2.2.2.1 + synSz s.2.2.2.2.2.2.1 +
                                  synPairSzSum s.2.2.2.2.2.2.2.1)
                                (fun s =>
                                  let (cap, stk, top, ca, cb, sa, sb, st, regs, rawCap, tail) := s
                                  SynStkPropsRo cap stk top regs0 regs live0 rawCap st tail ∧
                                  UpSyntaxAt mR ca sa ∧ UpSyntaxAt mR cb sb ∧ SynStMemRo mR st)
                                (fun s => let (_, stk, _, _, _, _, _, st, regs, rawCap, tail) := s
                                  SynMemRo rt stk regs live0 rawCap st tail mR) emp
                                (fun _L hL => hL (cap0, raw, top1, elemsA0[0]'(by omega),
                                    elemsB0[0]'(by omega), argsA0[0]'(by omega),
                                    argsB0[0]'(by omega), st1, regs1, ac1, tail1) m2
                                  ⟨⟨hgeom1, hraw0, hlive1, hstLen1, by simp at htopEq1; omega,
                                    by omega, hcapLe0, hac1', htotLen1, hfit1⟩,
                                    upSyntaxList_get hlistA0 0 (by omega) (by omega),
                                    upSyntaxList_get hlistB0 0 (by omega) (by omega),
                                    hstMem1⟩ (by rw [sep_emp]; exact hm2))
                                fun _L ⟨cap, stk, top, ca, cb, sa, sb, st, regs, rawCap, tail⟩ m3
                                  ⟨hsp, hsa, hsb, hstMem⟩ hm3 ih => ?_
                              rw [sep_emp] at hm3; simp only [Blocks.get]
                              have hStk : SynStkRo rt cap stk top regs0 regs live0 rawCap st tail
                                  mR m3 := ⟨hsp, hm3⟩
                              rcases hsp with ⟨hgeom, hstk0, hlive, hstLen, htopLe, hcapPos,
                                hcapLe, hrawCap, htotLen, hfit⟩
                              have hm3_R := synMemRo_R hm3
                              simp only [wp_let_cmp_eq, wp_jnz, Arg.val]
                              refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
                              refine synFwdJoin5 (v1 := cap) (v2 := stk) (v3 := top) (v4 := ca)
                                (v5 := cb) (fun _ => ?_) (fun Jp hJp => ?_)
                              · by_cases htopZ : top = 0#64
                                · subst htopZ; clear ih; sym => fsteps_nogrp; ftactic =>
                                    exact synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen hm3 hQ0
                                · obtain ⟨stInit, pa, pb, ⟨sa', sb'⟩, hstEq, htopSub, haddr0,
                                      haddr1, htailLen', hm3_pop, hpopMem'⟩ :=
                                    lkPairStackPopPrep htopZ hstLen (by omega) htotLen hfit hm3
                                  subst hstEq
                                  have hmeas : synSz sa' + synSz sb' + synPairSzSum stInit <
                                      synSz sa + synSz sb +
                                        synPairSzSum (stInit ++ [(pa, pb, sa', sb')]) := by
                                    rw [synPairSzSum_append]; simp only [synPairSzSum]
                                    have := synSz_pos sa; have := synSz_pos sb; omega
                                  obtain ⟨hm3_pop0, hm3_pop1⟩ := synPopReassoc2 hm3_pop
                                  have hih := ih (cap, stk, top - 1#64, pa, pb, sa', sb', stInit,
                                      regs, rawCap,
                                      Int.toBytes 8 pa.toInt ++ Int.toBytes 8 pb.toInt ++ tail)
                                    m3 hmeas
                                    ⟨⟨hgeom, hstk0, hlive, htopSub.symm,
                                      by rw [htopSub]; simp only [List.length_append,
                                           List.length_singleton] at hstLen; omega,
                                      hcapPos, hcapLe, hrawCap, htailLen', hfit⟩,
                                      (hstMem (pa, pb, sa', sb') (by simp)).1,
                                      (hstMem (pa, pb, sa', sb') (by simp)).2,
                                      fun e he => hstMem e (List.mem_append_left _ he)⟩
                                    (by rw [sep_emp]; exact hpopMem')
                                  clear ih hm3 hm3_R hpopMem' hm3_pop
                                  simp only [wp_let_cmp_eq, wp_jnz, wp_let_sub_eq, lift2, liftCmp,
                                    cast_eq, evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne,
                                    Arg.val]
                                  refine ⟨fun h => absurd h htopZ, fun _ => ?_⟩
                                  exact load_cell64_step _ hm3_pop0 haddr0
                                    (load_cell64_step _ hm3_pop1 haddr1 hih)
                              · by_cases hptr : ca = cb
                                · subst hptr; clear ih; sym => fsteps
                                · sym => fsteps_nogrp; ftactic =>
                                    refine wpTagSynRo hTag hm3_R hsa (wpTagSynRo hTag hm3_R hsb ?_)
                                    by_cases hteq : synTag32 sa = synTag32 sb
                                    · sym => fsteps_nogrp; ftactic =>
                                        refine synFwdJoin5 (fun _ => hJp) fun Jp2 hJp2 => ?_
                                        cases sa with
                                        | missing =>
                                          cases sb <;> try (simp at hteq)
                                          exact absurd (hsa.trans hsb.symm) hptr
                                        | atom _ va =>
                                          clear ih; cases sb with
                                          | missing | node _ _ _ | ident _ _ _ _ =>
                                            simp at hteq
                                          | atom _ vb =>
                                            rcases hsa with ⟨_, _, _, _, _, _, hmA, hsA⟩
                                            rcases hsb with ⟨_, _, _, _, _, _, hmB, hsB⟩
                                            sym => fsteps_nogrp; ftactic =>
                                              refine wpGet1 hGet (bv64_add_off1_l ca) hmA hm3_R
                                                (wpGet1 hGet (bv64_add_off1_l cb) hmB hm3_R
                                                  (wpStrEqRo hStrEq hm3_R hsA hsB fun r => ?_))
                                              by_cases hr : r = 0#32
                                              · subst hr
                                                exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl
                                                  (synRo_free_ret_wp hFree hgeom hstk0 hlive
                                                    htotLen hm3 hQ0))
                                              · exact FC.Head.head_wp_cmp_eq rfl rfl
                                                  (cmp_f (beq_false_of_ne hr) hJp2)
                                        | ident infoA ra va pa =>
                                          clear ih; cases sb with
                                          | missing | node _ _ _ | atom _ _ =>
                                            simp at hteq
                                          | ident infoB rb vb pb =>
                                            refine FC.Head.head_wp_cmp_eq rfl rfl
                                              (cmp_f (by simp) ?_)
                                            refine synFwdJoin5 (fun _ => hJp2) fun Jp3 hJp3 => ?_
                                            refine FC.Head.head_wp_cmp_eq rfl rfl
                                              (cmp_t (by simp) ?_)
                                            exact synRo_dfsIdent_wp hFree hGet hSubEq hNEq hPrEq
                                              hStk hsa hsb hQ0 hJp3
                                        | node infoA ka argsA =>
                                          cases sb with
                                          | missing | atom _ _ | ident _ _ _ _ =>
                                            simp at hteq
                                          | node infoB kb argsB =>
                                            refine FC.Head.head_wp_cmp_eq rfl rfl
                                              (cmp_f (by simp) ?_)
                                            refine synFwdJoin5 (fun _ => hJp2) fun Jp3 hJp3 => ?_
                                            refine FC.Head.head_wp_cmp_eq rfl rfl
                                              (cmp_f (by simp) ?_)
                                            refine synFwdJoin5 (fun _ => hJp3) fun Jp4 hJp4 => ?_
                                            refine FC.Head.head_wp_cmp_eq rfl rfl
                                              (cmp_t (by simp) ?_)
                                            exact synRo_dfsNode_wp hFree hRealloc hGet hNEq hStk
                                              hsa hsb hstMem hQ0 hJp4
                                              (fun cap' stk' topF ca' cb' sa' sb' stF regs'
                                                rawCap' tailF m5 hmeas ⟨hsp', hm5⟩ hsa' hsb'
                                                hsm' =>
                                                ih (cap', stk', topF, ca', cb', sa', sb', stF,
                                                  regs', rawCap', tailF) m5 hmeas
                                                  ⟨hsp', hsa', hsb', hsm'⟩
                                                  (by rw [sep_emp]; exact hm5))
                                    · clear ih; sym => fsteps_nogrp; ftactic =>
                                        exact synRo_free_ret_wp hFree hgeom hstk0 hlive htotLen
                                          hm3 hQ0
                      · intro Jc hJc
                        have htn : (BitVec.ofNat 64 elemsB0.length).toNat = elemsB0.length := by
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        by_cases hgt32 : 32 < elemsB0.length
                        · have hugt32 : (32#64 : BitVec 64).ult
                              (BitVec.ofNat 64 elemsB0.length) = true := by
                            rw [bv64_ult_ofNat_eq (by omega) (by decide)]
                            exact decide_eq_true hgt32
                          have hJc' := hJc (BitVec.ofNat 64 elemsB0.length) m0
                            ⟨rfl, by omega, by omega, by omega⟩
                          sym => fsteps; tactic => exact hJc'
                        · have hugt32 : (32#64 : BitVec 64).ult
                              (BitVec.ofNat 64 elemsB0.length) = false := by
                            rw [bv64_ult_ofNat_eq (by omega) (by decide)]
                            exact decide_eq_false hgt32
                          have hJc' := hJc 32#64 m0
                            ⟨rfl, by change elemsA0.length ≤ 32; omega, by decide, by decide⟩
                          sym => fsteps; tactic => exact hJc'
              · have hszNe0 : BitVec.ofNat 64 elemsA0.length ≠ BitVec.ofNat 64 elemsB0.length :=
                  fun h => hlenEq0 (bv64_ofNat_inj (by omega) (by omega) h)
                have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ
        · rcases ha0 with ⟨_, _, _, _, _, _, hmA0, hsA0⟩
          rcases hb0 with ⟨_, _, _, _, _, _, hmB0, hsB0⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet1 hGet (bv64_add_off1_l a0) hmA0 hm0 ?_
            refine wpGet1 hGet (bv64_add_off1_l b0) hmB0 hm0 ?_
            exact wpStrEqRo hStrEq hm0 hsA0 hsB0 fun r => hQ0_same r
        · rename_i _ ra0 va0 pa0 _ rb0 vb0 pb0
          rcases ha0 with ⟨_, _, _, _, _, _, _, _, hmA0, hrA0, hvA0, hpA0⟩
          rcases hb0 with ⟨_, _, _, _, _, _, _, _, hmB0, hrB0, hvB0, hpB0⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet3 hGet (bv64_add_off1_l a0) hmA0 hm0 ?_
            refine wpGet3 hGet (bv64_add_off1_l b0) hmB0 hm0 ?_
            refine wpSubEqRo hSubEq hm0 hrA0 hrB0 fun r1 => ?_
            by_cases h1 : r1 = 0#32
            · subst h1; have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ
            · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne h1) ?_)
              refine wpGet2 hGet (bv64_add_off2_c a0) hmA0 hm0 ?_
              refine wpGet2 hGet (bv64_add_off2_c b0) hmB0 hm0 ?_
              refine wpNEqRo hNEq hm0 hvA0 hvB0 fun r2 => ?_
              by_cases h2 : r2 = 0#32
              · subst h2; have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ
              · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne h2) ?_)
                refine wpGet1 hGet (bv64_add_off3_c a0) hmA0 hm0 ?_
                refine wpGet1 hGet (bv64_add_off3_c b0) hmB0 hm0 ?_
                exact wpPrEqRo hPrEq hm0 hpA0 hpB0 fun r3 => hQ0_same r3
      · have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkSyntaxEqRoSafeSpec` for compiled `lk_syntax_eq`. -/
theorem sfCanonΓL1_has_syntax_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_syntax_eq" lkSyntaxEqRoSafeSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sub_filt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sub_filt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_string_eq, lk_name_eq] lkName_fns :=
    list_sub_filt (fun f => f.name == "lk_string_eq" || f.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_substring_raw_eq, lk_preresolved_list_eq, lk_syntax_eq]
      lkExprEq_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_substring_raw_eq" || f.name == "lk_preresolved_list_eq" ||
      f.name == "lk_syntax_eq") rfl
  have hCore : List.Sublist ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag,
      lk_ctor_get, lk_string_eq, lk_name_eq, lk_substring_raw_eq, lk_preresolved_list_eq] ++
      [lk_syntax_eq]) lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hM hO hN (List.nil_sublist _) (List.nil_sublist _)
      (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_string_eq, lk_name_eq, lk_substring_raw_eq, lk_preresolved_list_eq])
    (f := lk_syntax_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_syntax_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_syntax_eq_roSafe_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
      (sfCanonΓL1_has_mheap_free ro hnd) (sfCanonΓL1_has_mheap_realloc ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_string_eq ro hnd) (sfCanonΓL1_has_substring_raw_eq_roSafe ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) (sfCanonΓL1_has_preresolved_list_eq_roSafe ro hnd)
      xs m Q _ hs)

/-! ## 3. `< 2^31` Total-Safety `lk_data_value_eq` & `lk_mdata_eq` -/

/-- Full `< 2^31` total-safety spec for `lk_data_value_eq` over `UpDataValueAt`. -/
@[expose] def lkDataValueEqRoSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (dva dvb : LkDataValue) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ UpDataValueAt mR a dva ∧ UpDataValueAt mR b dvb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (res, ()) m'

/-- Total-safety WP for compiled `lk_data_value_eq` over `< 2^31` `UpDataValueAt`. -/
theorem lk_data_value_eq_roSafe_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec)
    (hIntEq : Γ.Has "lk_int_eq" lkIntEqSpec)
    (hSynEq : Γ.Has "lk_syntax_eq" lkSyntaxEqRoSafeSpec) :
    ∀ xs m Q X, lkDataValueEqRoSafeSpec xs m Q X → Func.wp Γ lk_data_value_eq.body xs m Q X := by
  dsimp [lk_data_value_eq]
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m0 Q X ⟨dva, dvb, regs0, live0, mR, hm0, ha, hb, hQ0⟩
  unfold Func.wp lk_data_value_eq_body
  have hQ0_same : ∀ res, Q (res, ()) m0 := fun res =>
    hQ0 res regs0 m0 (SameRegionsGeom.refl regs0) hm0
  by_cases hab : a = b
  · subst hab; have hQ := hQ0_same 1#32; sym => fsteps; tactic => exact hQ
  · sym => fsteps_nogrp; ftactic =>
      refine wpTagDvRo hTag hm0 ha (wpTagDvRo hTag hm0 hb ?_)
      by_cases hteq : dvTag32 dva = dvTag32 dvb
      · cases dva <;> cases dvb <;> try (simp at hteq)
        · rcases ha with ⟨_, _, _, _, _, hmA, hsa⟩; rcases hb with ⟨_, _, _, _, _, hmB, hsb⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0 ?_
            refine wpGet1 hGet (bv64_add_off0_l b) hmB hm0 ?_
            exact wpStrEqRo hStrEq hm0 hsa hsb fun r => hQ0_same r
        · rename_i ba bb
          rcases ha with ⟨hdrA, Ra, _, _, hmA⟩; rcases hb with ⟨hdrB, Rb, _, _, hmB⟩
          have hz0 (p : BitVec 64) : p + 8#64 + (0 : BitVec 32).setWidth 64 = p + 8#64 := by
            change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]
          have hmA' : (cell (t := i8) (a + 8#64) (if ba then 1#8 else 0#8) ⋆
              (LeanObjHdr.bytesRep.atPtr a hdrA ⋆ Ra)) mR := by fperm hmA
          have hmB' : (cell (t := i8) (b + 8#64) (if bb then 1#8 else 0#8) ⋆
              (LeanObjHdr.bytesRep.atPtr b hdrB ⋆ Rb)) mR := by fperm hmB
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
            refine ⟨if ba then 1#8 else 0#8, _, by rw [hz0 a]; exact sep_eq_lift hmA' hm0, ?_⟩
            apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
            refine ⟨if bb then 1#8 else 0#8, _, by rw [hz0 b]; exact sep_eq_lift hmB' hm0, ?_⟩
            have hQ0' := hQ0_same 0#32; have hQ1' := hQ0_same 1#32
            cases ba <;> cases bb <;> (sym => fsteps; tactic => assumption)
        · rcases ha with ⟨_, _, _, _, _, hmA, hna⟩; rcases hb with ⟨_, _, _, _, _, hmB, hnb⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0 ?_
            refine wpGet1 hGet (bv64_add_off0_l b) hmB hm0 ?_
            exact wpNEqRo hNEq hm0 hna hnb fun r => hQ0_same r
        · rcases ha with ⟨_, _, _, _, _, hmA, hna⟩; rcases hb with ⟨_, _, _, _, _, hmB, hnb⟩
          sym => fsteps; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0 ?_
            refine wpGet1 hGet (bv64_add_off0_l b) hmB hm0 ?_
            refine wpNatBeqRo hNatBeq hm0 hna hnb fun r => ?_
            by_cases hr : r = 0#64
            · subst hr; have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ
            · have hQ := hQ0_same 1#32; sym => fsteps; tactic => exact hQ
        · rcases ha with ⟨_, _, _, _, _, hmA, hia⟩; rcases hb with ⟨_, _, _, _, _, hmB, hib⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0 ?_
            refine wpGet1 hGet (bv64_add_off0_l b) hmB hm0 ?_
            exact wpIntEqRo hIntEq hm0 hia hib fun r => hQ0_same r
        · rcases ha with ⟨_, _, _, _, _, hmA, hsa⟩; rcases hb with ⟨_, _, _, _, _, hmB, hsb⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet1 hGet (bv64_add_off0_l a) hmA hm0 ?_
            refine wpGet1 hGet (bv64_add_off0_l b) hmB hm0 ?_
            apply wp_call_of_spec; apply hSynEq; dsimp only [vals, Arg.val, lkSyntaxEqRoSafeSpec]
            exact ⟨_, _, regs0, live0, mR, hm0, hsa, hsb, hQ0⟩
      · have hQ := hQ0_same 0#32; sym => fsteps; tactic => exact hQ

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkDataValueEqRoSafeSpec` for compiled
`lk_data_value_eq`. -/
theorem sfCanonΓL1_has_data_value_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_data_value_eq" lkDataValueEqRoSafeSpec := by
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8] lkObj_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_ctor_get_uint8") rfl
  have hMp : List.Sublist [lk_nat_beq] lkMpz_fns := list_sub_filt (·.name == "lk_nat_beq") rfl
  have hN : List.Sublist [lk_string_eq, lk_name_eq] lkName_fns :=
    list_sub_filt (fun f => f.name == "lk_string_eq" || f.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_int_eq, lk_syntax_eq, lk_data_value_eq] lkExprEq_fns :=
    list_sub_filt (fun f =>
      f.name == "lk_int_eq" || f.name == "lk_syntax_eq" || f.name == "lk_data_value_eq") rfl
  have hCore : List.Sublist ([lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_nat_beq,
      lk_string_eq, lk_name_eq, lk_int_eq, lk_syntax_eq] ++ [lk_data_value_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts8_md (List.nil_sublist _) hO hMp hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_ctor_get_uint8, lk_nat_beq, lk_string_eq,
      lk_name_eq, lk_int_eq, lk_syntax_eq])
    (f := lk_data_value_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_data_value_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_data_value_eq_roSafe_wp _ (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get_u8 ro hnd)
      (sfCanonΓL1_has_string_eq ro hnd) (sfCanonΓL1_has_name_eq_ro ro hnd)
      (sfCanonΓL1_has_nat_beq_ro ro hnd) (sfCanonΓL1_has_int_eq ro hnd)
      (sfCanonΓL1_has_syntax_eq_roSafe ro hnd) xs m Q _ hs)

/-- Full `< 2^31` total-safety spec for `lk_mdata_eq` over `UpMDataAt`. -/
@[expose] def lkMDataEqRoSafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (mda mdb : LkMData) (regs : List RegionEntry) (live : AllocMap) (mR : Mem 64),
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧ UpMDataAt mR a mda ∧ UpMDataAt mR b mdb ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' → Q (res, ()) m'

/-- Total-safety WP for compiled `lk_mdata_eq` over `< 2^31` `UpMDataAt`. -/
theorem lk_mdata_eq_roSafe_wp (Γ : Env)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec)
    (hDvEq : Γ.Has "lk_data_value_eq" lkDataValueEqRoSafeSpec) :
    ∀ xs m Q X, lkMDataEqRoSafeSpec xs m Q X → Func.wp Γ lk_mdata_eq.body xs m Q X := by
  dsimp [lk_mdata_eq]
  rintro ⟨rt, pool, a0, b0, ⟨⟩⟩ m0 Q X ⟨mda0, mdb0, regs0, live0, mR, hm0, ha0, hb0, hQ0⟩
  unfold Func.wp lk_mdata_eq_body
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkMData × LkMData × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.length)
    (fun s => let (a, b, mda, mdb, regs) := s
      SameRegionsGeom regs0 regs ∧ UpMDataAt mR a mda ∧ UpMDataAt mR b mdb)
    (fun s => MultiHeapInv rt s.2.2.2.2 live0 ⋆ Eq mR) emp
    (fun _L hL => hL (a0, b0, mda0, mdb0, regs0) m0
      ⟨SameRegionsGeom.refl regs0, ha0, hb0⟩ (by rw [sep_emp]; exact hm0))
    fun _L ⟨a, b, mda, mdb, regs⟩ m1 ⟨hgeom, ha, hb⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hgeom ha hb ⊢
  simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_ret, liftCmp, cast_eq,
    evalBits_eq_beq, beq_iff_eq, beq_eq_false_iff_ne, vals, Arg.val]
  refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  by_cases hptr : a = b
  · subst hptr; clear ih
    exact ⟨fun _ => hQ0 1#32 regs m1 hgeom hm1, fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h hptr, fun _ => lkListEqPrefix_ro_wp hptr ha hb ?_ ?_ ?_⟩
    · intro y ys h1 h2; subst h1 h2; exact hQ0 0#32 regs m1 hgeom hm1
    · intro x xs h1 h2; subst h1 h2; exact hQ0 0#32 regs m1 hgeom hm1
    · intro x xs y ys h1 h2; subst h1 h2
      rcases x with ⟨ka, va⟩; rcases y with ⟨kb, vb⟩
      rcases ha with ⟨_, _, hpa, tpa, _, _, hmA, hx, hxs⟩
      rcases hb with ⟨_, _, hpb, tpb, _, _, hmB, hy, hys⟩
      refine wpGet2 hGet (bv64_add_off0_l a) hmA hm1 (wpGet2 hGet (bv64_add_off0_l b) hmB hm1
        (wp_join_state0 (α := List RegionEntry) (fun regs' m' => SameRegionsGeom regs0 regs' ∧
          (MultiHeapInv rt regs' live0 ⋆ Eq mR) m') ?_ ?_))
      · rintro _Jm regs' m2 ⟨hgeom', hm2⟩
        exact wpGet1 hGet (bv64_add_off1_l a) hmA hm2 (wpGet1 hGet (bv64_add_off1_l b) hmB hm2
          (ih (tpa, tpb, xs, ys, regs') m2 (by simp) ⟨hgeom', hxs, hys⟩
            (by rw [sep_emp]; exact hm2)))
      · intro Jm hJm; clear ih
        by_cases hhptr : hpa = hpb
        · subst hhptr; have hJm' := hJm regs m1 ⟨hgeom, hm1⟩; sym => fsteps; tactic => exact hJm'
        · rcases hx with ⟨_, _, _, _, _, hmX, hka, hva⟩
          rcases hy with ⟨_, _, _, _, _, hmY, hkb, hvb⟩
          sym => fsteps_nogrp; ftactic =>
            refine wpGet2 hGet (bv64_add_off0_l hpa) hmX hm1
              (wpGet2 hGet (bv64_add_off0_l hpb) hmY hm1 (wpNEqRo hNEq hm1 hka hkb fun rn => ?_))
            by_cases hrn : rn = 0#32
            · subst hrn
              exact FC.Head.head_wp_cmp_eq rfl rfl (cmp_t rfl (hQ0 0#32 regs m1 hgeom hm1))
            · refine FC.Head.head_wp_cmp_eq rfl rfl (cmp_f (beq_false_of_ne hrn)
                (wpGet1 hGet (bv64_add_off1_l hpa) hmX hm1
                  (wpGet1 hGet (bv64_add_off1_l hpb) hmY hm1 ?_)))
              apply wp_call_of_spec; apply hDvEq
              dsimp only [vals, Arg.val, lkDataValueEqRoSafeSpec]
              refine ⟨va, vb, regs, live0, mR, hm1, hva, hvb, fun res regs' m2 hgeom' hm2 => ?_⟩
              by_cases hr1 : res = 1#32
              · subst hr1
                exact FC.Head.head_wp_cmp_ne rfl rfl (cmp_f rfl
                  (hJm regs' m2 ⟨SameRegionsGeom.trans hgeom hgeom', hm2⟩))
              · exact FC.Head.head_wp_cmp_ne rfl rfl (cmp_t (by simp [hr1])
                  (hQ0 res regs' m2 (SameRegionsGeom.trans hgeom hgeom') hm2))

/-- `sfCanonΓL1 lkSfRtLiveMod ro` satisfies `lkMDataEqRoSafeSpec` for compiled `lk_mdata_eq`. -/
theorem sfCanonΓL1_has_mdata_eq_roSafe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_mdata_eq" lkMDataEqRoSafeSpec := by
  have hO : List.Sublist [lk_ctor_get] lkObj_fns := list_sub_filt (·.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns := list_sub_filt (·.name == "lk_name_eq") rfl
  have hQ : List.Sublist [lk_data_value_eq, lk_mdata_eq] lkExprEq_fns :=
    list_sub_filt (fun f => f.name == "lk_data_value_eq" || f.name == "lk_mdata_eq") rfl
  have hCore : List.Sublist ([lk_ctor_get, lk_name_eq, lk_data_value_eq] ++ [lk_mdata_eq])
      lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts (List.nil_sublist _) hO hN (List.nil_sublist _)
      (List.nil_sublist _) (List.nil_sublist _) hQ
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_ctor_get, lk_name_eq, lk_data_value_eq])
    (f := lk_mdata_eq) (lkCore_sub_rtCoreEnv_d2 hCore) (by t_kernel_rfl) lk_mdata_eq_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_mdata_eq_roSafe_wp _ (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_name_eq_ro ro hnd) (sfCanonΓL1_has_data_value_eq_roSafe ro hnd) xs m Q _ hs)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSyntaxEqRoSafeSpec
#assert_std3 lk_syntax_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_syntax_eq_roSafe
#assert_std3 lkDataValueEqRoSafeSpec
#assert_std3 lk_data_value_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_data_value_eq_roSafe
#assert_std3 lkMDataEqRoSafeSpec
#assert_std3 lk_mdata_eq_roSafe_wp
#assert_std3 sfCanonΓL1_has_mdata_eq_roSafe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeMData
