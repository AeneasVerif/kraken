/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructLeaf
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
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
# Complete Real-C0 Total-Safety WP for `lk_expr_check_structural`
(Leaf 1 of `SfAddDeclLeafTotalSafe`, `SingleFile/UnivAddDeclLeafTotalSafeStruct`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard
discharging Leaf 1 (`lk_expr_check_structural`) of `SfAddDeclLeafTotalSafe` directly from real
compiled C0 (`0` mocks, `0` `Env.override`) inside `sfCanonΓL1 lkSfRtLiveMod ro`:

1. **Modular `c0_subexpr` Compound & Post-Order Helpers (`<= 160` LOC each):**
   - `lkStruct_comp_push_wp` (`app`, `lam`/`forallE`, `letE`, `mdata`, `proj` stack pushes),
   - `lkStruct_comp_ins_wp` (GRAY `lk_hmap_insert` + `if (top + 4 > cap)` realloc),
   - `lkStruct_comp_proj_wp` (`proj` name & `mpz` index validation),
   - `lkStruct_comp_body_wp` (`want_o`, `min_sz`, binder-name check),
   - `lkStruct_post_data_wp` & `lkStruct_post_true_wp` (`post = 1` validation & BLACK insert).
2. **Master `lk_expr_check_structural_safe_wp` & `sfCanonΓL1_has_expr_check_structural_safe`:**
   Proves `lkExprCheckStructuralSafeSpec` over arbitrary `lkDecodeModel.inv rt st rest ⋆ F` and
   `LiveExprIn st.1 e eV`, lifting directly into `sfCanonΓL1 lkSfRtLiveMod ro`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.HashMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Env.Environment Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivTcCicEnvWpLvlChk
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl
open UnivAddDeclLeafTotalSafeStructBase UnivAddDeclLeafTotalSafeStructLeaf
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclLeafTotalSafeStruct leaked arch imports: {arch.toList}"

private c0_subexpr stCompGuard from stCompBody at [to_group, body 0]
private c0_subexpr stCompProj from stCompGuard at [to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]
private c0_subexpr stCompIns from stCompProj at [to_group, body 0]
private c0_subexpr stCompPush from stCompIns at
  [after_call "lk_hmap_insert", to_jnz, jnzF, to_group, body 0]
private c0_subexpr stPostData from stPostTrue at [after_call "lk_obj_tag", to_group, body 0]

/-! ## 1. Compound `post = 0` Sub-Helpers (`push`, `ins`, `proj`, `body`) -/

private theorem lkStruct_push_pair_step {H : LkHeapMap} {stkP topK curP : BitVec 64}
    {elems : List (BitVec 64)} {g : List (LkExpr × Bool)} {e : LkExpr} {isPost : Bool}
    {postV : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (htop : topK.toNat = g.length) (hcap : (g.length + 1) * 2 ≤ elems.length)
    (hfit : (g.length * 2 + 1) * 8 < 2 ^ 64)
    (hm : (array64 stkP elems ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (stkP + (topK <<< (1 : BitVec 64)) * 8#64) (elems[g.length * 2]'(by omega)) ⋆
       cell64 (stkP + ((topK <<< (1 : BitVec 64)) + 1#64) * 8#64)
         (elems[g.length * 2 + 1]'(by omega)) ⋆ R') m ∧
      ∀ m', (cell64 (stkP + (topK <<< (1 : BitVec 64)) * 8#64) curP ⋆
          cell64 (stkP + ((topK <<< (1 : BitVec 64)) + 1#64) * 8#64) postV ⋆ R') m' →
        (array64 stkP ((elems.set (g.length * 2) curP).set (g.length * 2 + 1) postV) ⋆ R) m' ∧
        (ExprStkMatches H elems g → LiveExprIn H curP e →
         (if isPost then postV = 1#64 ∧ isCompoundExpr e = true else postV = 0#64) →
         ExprStkMatches H ((elems.set (g.length * 2) curP).set (g.length * 2 + 1) postV)
           (g ++ [(e, isPost)])) := by
  obtain ⟨R', hp, hcl⟩ := array64_focus_pair_lt (idx := g.length) (by omega) hfit hm
  have ha0 : stkP + BitVec.ofNat 64 (g.length * 2 * 8) =
      stkP + (topK <<< (1 : BitVec 64)) * 8#64 := by
    rw [bv64_shl1_mul8_eq _ (by omega), htop]
  have ha1 : stkP + BitVec.ofNat 64 ((g.length * 2 + 1) * 8) =
      stkP + ((topK <<< (1 : BitVec 64)) + 1#64) * 8#64 := by
    rw [bv64_shl1_add1_mul8_eq _ (by omega), htop]
  rw [ha0, ha1] at hp
  refine ⟨R', hp, fun m' hm' => ⟨hcl curP postV m' (by rw [ha0, ha1]; exact hm'),
    fun hmM he hpo => exprStkMatches_push hmM hcap he hpo⟩⟩

/-- Helper C1: pushes `(cur, 1)` + 1, 2, or 3 children `(c_i, 0)` onto `stkP`. -/
private theorem lkStruct_comp_push_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw top1 cur capP stkP : BitVec 64} {tag : BitVec 32} {curE : LkExpr}
    {mcap scapP : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regsP : List RegionEntry} {elemsP : List (BitVec 64)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {o : LkHeapObj} {objs : List (BitVec 64)} {tail : List UInt8}
    {gInit : List (LkExpr × Bool)} {mP : Mem 64} {Jtag : Cont [i64, i64, i64, i32]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hstkNe : stkP ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stkP = none)
    (hcapLo : 32 ≤ capP.toNat) (hcapHi : capP.toNat ≤ 0x01000000)
    (hcapSc : capP.toNat * 16 ≤ scapP) (hscapFit : scapP ≤ 2 ^ 64)
    (helLen : elemsP.length = capP.toNat * 2) (htop1 : top1.toNat = gInit.length)
    (hRoom : gInit.length + 4 ≤ capP.toNat) (hmatchInit : ExprStkMatches H elemsP gInit)
    (hcurLive : LiveExprIn H cur curE) (ho : H cur = some o)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail))
    (htagEq : tag = o.hdr.tag.setWidth 32)
    (hComp :
      (∃ f a fp ap, curE = .app f a ∧ o.hdr.tag.toNat = 5 ∧ objs = [fp, ap] ∧
        LiveExprIn H fp f ∧ LiveExprIn H ap a) ∨
      (∃ nm ty b bi np tp bp,
        (curE = .lam nm ty b bi ∧ o.hdr.tag.toNat = 6 ∨
         curE = .forallE nm ty b bi ∧ o.hdr.tag.toNat = 7) ∧
        objs = [np, tp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b) ∨
      (∃ nm ty v b nd np tp vp bp, curE = .letE nm ty v b nd ∧ o.hdr.tag.toNat = 8 ∧
        objs = [np, tp, vp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b) ∨
      (∃ md b mp bp, curE = .mdata md b ∧ o.hdr.tag.toNat = 10 ∧ objs = [mp, bp] ∧
        LiveExprIn H bp b) ∨
      (∃ nm idx b sp ip bp, curE = .proj nm idx b ∧ o.hdr.tag.toNat = 11 ∧ objs = [sp, ip, bp] ∧
        LiveExprIn H bp b))
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stkP elemsP ⋆ region (stkP + BitVec.ofNat 64 (elemsP.length * 8))
        (scapP - elemsP.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mP)
    (hContPush : ∀ (topP : BitVec 64) (gNew : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gNew < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      StructSafeInv rt mraw mcap H addrs live0 R0 (capP, stkP, topP, 0#32, gNew) mN →
      Jtag (capP, stkP, topP, 0#32, ()) mN) :
    wp Γ Q (fun _ _ _ _ => False)
      (stCompPush top1 cur tag (Jtag, ()) capP stkP 0#32) mP := by
  have hIsComp : isCompoundExpr curE = true := by
    rcases hComp with ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ |
      ⟨_, _, _, _, _, _, rfl, _⟩ <;> rfl
  obtain ⟨R1, hp1, hcl1⟩ := lkStruct_push_pair_step (H := H) (e := curE) (isPost := true)
    (curP := cur) (postV := 1#64) htop1 (by omega) (by omega)
    (by framecalc using hmP : (array64 stkP elemsP ⋆ _) mP)
  clear hmP
  sym => fsteps_nogrp; ftactic =>
    rename_i m1 hm1
    obtain ⟨hm1', hmMatch1Fn⟩ := hcl1 m1 (by framecalc using hm1)
    have hmMatch1 := hmMatch1Fn hmatchInit hcurLive ⟨rfl, hIsComp⟩
    clear hp1 hcl1 hm1 hmMatch1Fn
    let elems1 := (elemsP.set (gInit.length * 2) cur).set (gInit.length * 2 + 1) 1#64
    have hel1 : elems1.length = elemsP.length := by simp [elems1]
    have htop2 : (top1 + 1#64).toNat = gInit.length + 1 := by
      rw [BitVec.toNat_add, htop1, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩
    have hFin : ∀ (topF : BitVec 64) (elemsF : List (BitVec 64)) (gF : List (LkExpr × Bool))
        (mF : Mem 64),
        elemsF.length = elemsP.length → topF.toNat = gF.length → gF.length ≤ capP.toNat →
        ExprStkMatches H elemsF gF →
        exprStkWeight gF < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
        (array64 stkP elemsF ⋆
          (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
           region (mraw + 32#64) (mcap - 32) ⋆
           region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
           lkHeapObjsMem H addrs ⋆ R0)) mF →
        _Jend (topF, ()) mF := fun topF elemsF gF mF heL htF hgF hmF hlt hmMem =>
      hJend (topF, ()) mF (hContPush topF gF mF hlt
        ⟨regsP, scapP, elemsF, sVisP, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
         by omega, htF, hgF, hmF, by rw [heL]; framecalc using hmMem⟩)
    obtain ⟨Fo1, hFo1⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
      (by framecalc using hm1' : (lkHeapObjsMem H addrs ⋆ _) m1)
    rcases hComp with ⟨f, a, fp, ap, rfl, ht5, rfl, hfL, haL⟩ |
      ⟨nm, ty, b, bi, np, tp, bp, hLF, rfl, htyL, hbL⟩ |
      ⟨nm, ty, v, b, nd, np, tp, vp, bp, rfl, ht8, rfl, htyL, hvL, hbL⟩ |
      ⟨md, b, mp, bp, rfl, ht10, rfl, hbL⟩ |
      ⟨nm, idx, b, sp, ip, bp, rfl, ht11, rfl, hbL⟩
    · -- `app`: push `(ap, 0)`, then `(fp, 0)`
      have htEq : tag = 5#32 := by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega
      subst htEq
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo1 ?_
        have hg1 : ([fp, ap] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = ap := rfl
        rw [hg1]
        obtain ⟨R2, hp2, hcl2⟩ := lkStruct_push_pair_step (H := H)
          (g := gInit ++ [(.app f a, true)])
          (e := a) (isPost := false) (curP := ap) (postV := 0#64)
          (by rw [htop2]; simp) (by simp; omega) (by simp; omega) hm1'
        clear hm1'
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2
          obtain ⟨hm2', hmMatch2Fn⟩ := hcl2 m2 (by framecalc using hm2)
          have hmMatch2 := hmMatch2Fn hmMatch1 haL rfl
          clear hp2 hcl2 hm2 hmMatch2Fn
          have htop3 : (top1 + 1#64 + 1#64).toNat = gInit.length + 2 := by
            rw [BitVec.toNat_add, htop2, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨Fo2, hFo2⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
            (by framecalc using hm2' : (lkHeapObjsMem H addrs ⋆ _) m2)
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo2 ?_
          have hg0 : ([fp, ap] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = fp := rfl
          rw [hg0]
          obtain ⟨R3, hp3, hcl3⟩ := lkStruct_push_pair_step (H := H)
            (g := gInit ++ [(.app f a, true)] ++ [(a, false)]) (e := f) (isPost := false)
            (curP := fp) (postV := 0#64)
            (by rw [htop3]; simp) (by simp; omega) (by simp; omega) hm2'
          clear hm2'
          sym => fsteps_nogrp; ftactic =>
            rename_i m3 hm3
            obtain ⟨hm3', hmMatch3Fn⟩ := hcl3 m3 (by framecalc using hm3)
            have hmMatch3 := hmMatch3Fn hmMatch2 hfL rfl
            clear hp3 hcl3 hm3 hmMatch3Fn
            have htop4 : (top1 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
              rw [BitVec.toNat_add, htop3, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hFin (top1 + 1#64 + 1#64 + 1#64) _ _ m3 (by simp)
              (by rw [htop4]; simp) (by simp; omega) hmMatch3
              (by simp [exprStkWeight_append, exprStkWeight, lkDfsFrameWeight, lkExprWeight]; omega)
              (by framecalc using hm3')
    · -- `lam` / `forallE`: push `(bp, 0)`, then `(tp, 0)`
      have ht67 : tag = 6#32 ∨ tag = 7#32 := by
        rcases hLF with ⟨_, h6⟩ | ⟨_, h7⟩
        · exact Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)
        · exact Or.inr (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)
      have hWtLF : lkExprWeight curE = 1 + lkExprWeight ty + lkExprWeight b := by
        rcases hLF with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have hne5 : tag ≠ 5#32 := by rcases ht67 with h | h <;> (rw [h]; decide)
      sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
      refine wp_join_group (fun _ mJ2 => mJ2 = m1) ?_ ?_
      · rintro _ ⟨⟩ mJ2 hmJ2; subst mJ2
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 2#32) (by simp) hpay hFo1 ?_
        have hg2 : ([np, tp, bp] : List (BitVec 64))[(2#32 : BitVec 32).toNat] = bp := rfl
        rw [hg2]
        obtain ⟨R2, hp2, hcl2⟩ := lkStruct_push_pair_step (H := H) (g := gInit ++ [(curE, true)])
          (e := b) (isPost := false) (curP := bp) (postV := 0#64)
          (by rw [htop2]; simp) (by simp; omega) (by simp; omega) hm1'
        clear hm1'
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2
          obtain ⟨hm2', hmMatch2Fn⟩ := hcl2 m2 (by framecalc using hm2)
          have hmMatch2 := hmMatch2Fn hmMatch1 hbL rfl
          clear hp2 hcl2 hm2 hmMatch2Fn
          have htop3 : (top1 + 1#64 + 1#64).toNat = gInit.length + 2 := by
            rw [BitVec.toNat_add, htop2, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨Fo2, hFo2⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
            (by framecalc using hm2' : (lkHeapObjsMem H addrs ⋆ _) m2)
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo2 ?_
          have hg1 : ([np, tp, bp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = tp := rfl
          rw [hg1]
          obtain ⟨R3, hp3, hcl3⟩ := lkStruct_push_pair_step (H := H)
            (g := gInit ++ [(curE, true)] ++ [(b, false)]) (e := ty) (isPost := false)
            (curP := tp) (postV := 0#64)
            (by rw [htop3]; simp) (by simp; omega) (by simp; omega) hm2'
          clear hm2'
          sym => fsteps_nogrp; ftactic =>
            rename_i m3 hm3
            obtain ⟨hm3', hmMatch3Fn⟩ := hcl3 m3 (by framecalc using hm3)
            have hmMatch3 := hmMatch3Fn hmMatch2 htyL rfl
            clear hp3 hcl3 hm3 hmMatch3Fn
            have htop4 : (top1 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
              rw [BitVec.toNat_add, htop3, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hJ1 _ m3 (hFin (top1 + 1#64 + 1#64 + 1#64) _ _ m3 (by simp)
              (by rw [htop4]; simp) (by simp; omega) hmMatch3
              (by simp [exprStkWeight_append, exprStkWeight, lkDfsFrameWeight, hWtLF]; omega)
              (by framecalc using hm3'))
      · intro _ _
        rcases ht67 with rfl | rfl <;> (sym => fsteps_nogrp; ftactic => exact rfl)
    · -- `letE`: push `(bp, 0)`, `(vp, 0)`, `(tp, 0)`
      have htEq : tag = 8#32 := by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega
      subst htEq
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 3#32) (by simp) hpay hFo1 ?_
        have hg3 : ([np, tp, vp, bp] : List (BitVec 64))[(3#32 : BitVec 32).toNat] = bp := rfl
        rw [hg3]
        obtain ⟨R2, hp2, hcl2⟩ := lkStruct_push_pair_step (H := H)
          (g := gInit ++ [(.letE nm ty v b nd, true)])
          (e := b) (isPost := false) (curP := bp) (postV := 0#64)
          (by rw [htop2]; simp) (by simp; omega) (by simp; omega) hm1'
        clear hm1'
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2
          obtain ⟨hm2', hmMatch2Fn⟩ := hcl2 m2 (by framecalc using hm2)
          have hmMatch2 := hmMatch2Fn hmMatch1 hbL rfl
          clear hp2 hcl2 hm2 hmMatch2Fn
          have htop3 : (top1 + 1#64 + 1#64).toNat = gInit.length + 2 := by
            rw [BitVec.toNat_add, htop2, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          obtain ⟨Fo2, hFo2⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
            (by framecalc using hm2' : (lkHeapObjsMem H addrs ⋆ _) m2)
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine lkCtorGet_step_of_obj (i := 2#32) (by simp) hpay hFo2 ?_
          have hg2 : ([np, tp, vp, bp] : List (BitVec 64))[(2#32 : BitVec 32).toNat] = vp := rfl
          rw [hg2]
          obtain ⟨R3, hp3, hcl3⟩ := lkStruct_push_pair_step (H := H)
            (g := gInit ++ [(.letE nm ty v b nd, true)] ++ [(b, false)]) (e := v) (isPost := false)
            (curP := vp) (postV := 0#64)
            (by rw [htop3]; simp) (by simp; omega) (by simp; omega) hm2'
          clear hm2'
          sym => fsteps_nogrp; ftactic =>
            rename_i m3 hm3
            obtain ⟨hm3', hmMatch3Fn⟩ := hcl3 m3 (by framecalc using hm3)
            have hmMatch3 := hmMatch3Fn hmMatch2 hvL rfl
            clear hp3 hcl3 hm3 hmMatch3Fn
            have htop4 : (top1 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
              rw [BitVec.toNat_add, htop3, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            obtain ⟨Fo3, hFo3⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
              (by framecalc using hm3' : (lkHeapObjsMem H addrs ⋆ _) m3)
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo3 ?_
            have hg1 : ([np, tp, vp, bp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = tp := rfl
            rw [hg1]
            obtain ⟨R4, hp4, hcl4⟩ := lkStruct_push_pair_step (H := H)
              (g := gInit ++ [(.letE nm ty v b nd, true)] ++ [(b, false)] ++ [(v, false)])
              (e := ty) (isPost := false) (curP := tp) (postV := 0#64)
              (by rw [htop4]; simp) (by simp; omega) (by simp; omega) hm3'
            clear hm3'
            sym => fsteps_nogrp; ftactic =>
              rename_i m4 hm4
              obtain ⟨hm4', hmMatch4Fn⟩ := hcl4 m4 (by framecalc using hm4)
              have hmMatch4 := hmMatch4Fn hmMatch3 htyL rfl
              clear hp4 hcl4 hm4 hmMatch4Fn
              have htop5 : (top1 + 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 4 := by
                rw [BitVec.toNat_add, htop4, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              exact hJ3 _ m4 (hJ1 _ m4 (hFin (top1 + 1#64 + 1#64 + 1#64 + 1#64) _ _ m4 (by simp)
                (by rw [htop5]; simp) (by simp; omega) hmMatch4
                (by simp [exprStkWeight_append, exprStkWeight, lkDfsFrameWeight, lkExprWeight]
                    omega)
                (by framecalc using hm4')))
    · -- `mdata`: push `(bp, 0)`
      have htEq : tag = 10#32 := by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega
      subst htEq
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J4, ⟨⟩⟩ ⟨hJ4, _⟩; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo1 ?_
        have hg1 : ([mp, bp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = bp := rfl
        rw [hg1]
        obtain ⟨R2, hp2, hcl2⟩ := lkStruct_push_pair_step (H := H)
          (g := gInit ++ [(.mdata md b, true)])
          (e := b) (isPost := false) (curP := bp) (postV := 0#64)
          (by rw [htop2]; simp) (by simp; omega) (by simp; omega) hm1'
        clear hm1'
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2
          obtain ⟨hm2', hmMatch2Fn⟩ := hcl2 m2 (by framecalc using hm2)
          have hmMatch2 := hmMatch2Fn hmMatch1 hbL rfl
          clear hp2 hcl2 hm2 hmMatch2Fn
          have htop3 : (top1 + 1#64 + 1#64).toNat = gInit.length + 2 := by
            rw [BitVec.toNat_add, htop2, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact hJ4 _ m2 (hJ3 _ m2 (hJ1 _ m2 (hFin (top1 + 1#64 + 1#64) _ _ m2 (by simp)
            (by rw [htop3]; simp) (by simp; omega) hmMatch2
            (by simp [exprStkWeight_append, exprStkWeight, lkDfsFrameWeight, lkExprWeight]; omega)
            (by framecalc using hm2'))))
    · -- `proj`: push `(bp, 0)`
      have htEq : tag = 11#32 := by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega
      subst htEq
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; sym => fsteps_nogrp; ftactic =>
        rintro ⟨_J4, ⟨⟩⟩ ⟨hJ4, _⟩; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 2#32) (by simp) hpay hFo1 ?_
        have hg2 : ([sp, ip, bp] : List (BitVec 64))[(2#32 : BitVec 32).toNat] = bp := rfl
        rw [hg2]
        obtain ⟨R2, hp2, hcl2⟩ := lkStruct_push_pair_step (H := H)
          (g := gInit ++ [(.proj nm idx b, true)])
          (e := b) (isPost := false) (curP := bp) (postV := 0#64)
          (by rw [htop2]; simp) (by simp; omega) (by simp; omega) hm1'
        clear hm1'
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2
          obtain ⟨hm2', hmMatch2Fn⟩ := hcl2 m2 (by framecalc using hm2)
          have hmMatch2 := hmMatch2Fn hmMatch1 hbL rfl
          clear hp2 hcl2 hm2 hmMatch2Fn
          have htop3 : (top1 + 1#64 + 1#64).toNat = gInit.length + 2 := by
            rw [BitVec.toNat_add, htop2, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          exact hJ4 _ m2 (hJ3 _ m2 (hJ1 _ m2 (hFin (top1 + 1#64 + 1#64) _ _ m2 (by simp)
            (by rw [htop3]; simp) (by simp; omega) hmMatch2
            (by simp [exprStkWeight_append, exprStkWeight, lkDfsFrameWeight, lkExprWeight]; omega)
            (by framecalc using hm2'))))

/-- Helper C2: GRAY `lk_hmap_insert` + `if (top + 4 > cap)` realloc, then `stCompPush`. -/
private theorem lkStruct_comp_ins_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur : BitVec 64} {tag : BitVec 32} {curE : LkExpr}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {objs : List (BitVec 64)} {tail : List UInt8}
    {gInit : List (LkExpr × Bool)} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 32 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (htop1 : top1.toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : ExprStkMatches H elems gInit)
    (hcurLive : LiveExprIn H cur curE) (ho : H cur = some o)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail))
    (htagEq : tag = o.hdr.tag.setWidth 32)
    (hComp :
      (∃ f a fp ap, curE = .app f a ∧ o.hdr.tag.toNat = 5 ∧ objs = [fp, ap] ∧
        LiveExprIn H fp f ∧ LiveExprIn H ap a) ∨
      (∃ nm ty b bi np tp bp,
        (curE = .lam nm ty b bi ∧ o.hdr.tag.toNat = 6 ∨
         curE = .forallE nm ty b bi ∧ o.hdr.tag.toNat = 7) ∧
        objs = [np, tp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b) ∨
      (∃ nm ty v b nd np tp vp bp, curE = .letE nm ty v b nd ∧ o.hdr.tag.toNat = 8 ∧
        objs = [np, tp, vp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b) ∨
      (∃ md b mp bp, curE = .mdata md b ∧ o.hdr.tag.toNat = 10 ∧ objs = [mp, bp] ∧
        LiveExprIn H bp b) ∨
      (∃ nm idx b sp ip bp, curE = .proj nm idx b ∧ o.hdr.tag.toNat = 11 ∧ objs = [sp, ip, bp] ∧
        LiveExprIn H bp b))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry) (scapE : Nat)
      (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkE scapE))
      (mE : Mem 64),
      stkE ≠ 0#64 → AllocMap.insert live0 mraw mcap stkE = none →
      capE.toNat ≤ 0x01000000 → capE.toNat * 16 ≤ scapE → scapE ≤ 2 ^ 64 →
      elemsE.length = capE.toNat * 2 →
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
         (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (capE, stkE, top1, errR, ()) mE)
    (hContPush : ∀ (capP stkP topP : BitVec 64) (gNew : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gNew < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      StructSafeInv rt mraw mcap H addrs live0 R0 (capP, stkP, topP, 0#32, gNew) mN →
      Jtag (capP, stkP, topP, 0#32, ()) mN) :
    wp Γ Q (fun _ _ _ _ => False)
      (stCompIns rt mraw (Jbrk, ()) cap stk top1 cur tag (Jtag, ()) 0#32) mL := by
  let Jpush (p : BitVec 64 × BitVec 64) (mP : Mem 64) : Prop :=
    let (capP, stkP) := p
    ∃ (regsP : List RegionEntry) (scapP : Nat) (elemsP : List (BitVec 64))
      (sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)),
      stkP ≠ 0#64 ∧ AllocMap.insert live0 mraw mcap stkP = none ∧
      32 ≤ capP.toNat ∧ capP.toNat ≤ 0x01000000 ∧
      capP.toNat * 16 ≤ scapP ∧ scapP ≤ 2 ^ 64 ∧
      elemsP.length = capP.toNat * 2 ∧ gInit.length + 4 ≤ capP.toNat ∧
      ExprStkMatches H elemsP gInit ∧
      (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stkP elemsP ⋆ region (stkP + BitVec.ofNat 64 (elemsP.length * 8))
         (scapP - elemsP.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mP
  apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
  refine lkLeafHmap_insert_step
    (R := region (mraw + 32#64) (mcap - 32) ⋆
          array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
            (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
    (by framecalc using hmL) fun ok regs1 sVis1 m1 hm1 => ?_
  by_cases hok : ok = 0#64
  · subst hok; sym => fsteps_nogrp; ftactic =>
      exact hFail 15#32 regs1 scap cap stk elems sVis1 m1
        hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hm1)
  · sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun xs mP => xs.2.2.1 = 0#32 ∧ Jpush (xs.1, xs.2.1) mP) ?_ ?_
    · rintro _ ⟨capP, stkP, errP, ⟨⟩⟩ mP ⟨rfl, regsP, scapP, elemsP, sVisP, h1, h2, h3, h4,
        h5, h6, h7, h8, h9, hmP⟩
      dsimp only at h1 h2 h3 h4 h5 h7 h8 hmP
      fsplit_wp (lkStruct_comp_push_wp hGet hdom h1 h2 h3 h4 h5 h6 h7 htop1 h8 h9 hcurLive
        ho hpay htagEq hComp hmP (hContPush capP stkP))
    · intro Jp hJp
      clear hIns hGet hdom hcurLive ho hpay htagEq hComp hmL hContPush
      have htopAdd4 : (top1 + 4#64).toNat = gInit.length + 4 := by
        rw [BitVec.toNat_add, htop1, show (4#64 : BitVec 64).toNat = 4 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      by_cases hgrow : cap.toNat < gInit.length + 4
      · have hultG : cap.ult (top1 + 4#64) = true := by simp [BitVec.ult, htopAdd4, hgrow]
        have hncapToNat : (cap <<< (1 : Nat)).toNat = cap.toNat * 2 := by wnf; omega
        have hncapGt : (cap <<< (1 : Nat)).ule cap = false := by
          simp only [BitVec.ule, hncapToNat]; exact decide_eq_false (by omega)
        by_cases hbig : 0x01000000 < (cap <<< (1 : Nat)).toNat
        · have hultB : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = true := by
            simp only [BitVec.ult]; exact decide_eq_true (by change 0x01000000 < _; omega)
          sym => fsteps_nogrp; ftactic =>
            exact hFail 15#32 regs1 scap cap stk elems sVis1 m1
              hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hm1)
        · have hultB : (0x01000000#64 : BitVec 64).ult (cap <<< (1 : Nat)) = false := by
            simp only [BitVec.ult]; exact decide_eq_false (by change ¬ 0x01000000 < _; omega)
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            have hshlEq : ((cap <<< (1 : Nat)) <<< (4 : Nat)) =
                ((cap <<< (1 : Nat)) <<< (4 : BitVec 64)) := rfl
            rw [hshlEq]
            refine lkLeafStk_realloc_2word_step (keepPairs := gInit.length)
              hstkNe hstkNone (by omega) (by omega) hcapSc hscapFit helLen (by omega)
              (R := sVis1.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                    lkHeapObjsMem H addrs ⋆ R0) (by framecalc using hm1)
              (fun mF hmF => by
                sym => fsteps_nogrp; ftactic =>
                  exact hFail 15#32 regs1 scap cap stk elems sVis1 mF
                    hstkNe hstkNone hcapHi hcapSc hscapFit helLen (by framecalc using hmF))
              (fun np regs2 scap2 elems2 sVis2 m2 hnpNe hnpNone hsc2 hfit2
                  hel2 hpref2 hmem2 hm2 => by
                sym => fsteps_nogrp; ftactic =>
                  exact ⟨rfl, regs2, scap2, elems2, sVis2, hnpNe, hnpNone,
                    by omega, by omega, hsc2, hfit2, hel2, by omega,
                    exprStkMatches_take_prefix hmatchInit (by omega) hpref2,
                    by rw [hmem2 mraw]; framecalc using hm2⟩)
      · have hultG : cap.ult (top1 + 4#64) = false := by simp [BitVec.ult, htopAdd4, hgrow]
        sym => fsteps_nogrp; ftactic =>
          exact ⟨rfl, regs1, scap, elems, sVis1, hstkNe, hstkNone, hcapLo, hcapHi,
            hcapSc, hscapFit, helLen, by omega, hmatchInit, by framecalc using hm1⟩

/-- Helper C3: `proj` (`tag = 11`) name & `mpz` index validation, then `stCompIns`. -/
private theorem lkStruct_comp_proj_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur : BitVec 64} {tag : BitVec 32} {curE : LkExpr}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {objs : List (BitVec 64)} {tail : List UInt8}
    {gInit : List (LkExpr × Bool)} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hmpzWf : ∀ p o mpA mpS mpD limbs lcap, H p = some o →
      o.pay = .mpz mpA mpS mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
      (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length))
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 32 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (htop1 : top1.toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : ExprStkMatches H elems gInit)
    (hcurLive : LiveExprIn H cur curE) (ho : H cur = some o)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail))
    (htagEq : tag = o.hdr.tag.setWidth 32)
    (hProjNat : ∀ nm idx b sp ip bp, curE = .proj nm idx b → objs = [sp, ip, bp] →
      LiveNatIn H ip idx)
    (hComp :
      (∃ f a fp ap, curE = .app f a ∧ o.hdr.tag.toNat = 5 ∧ objs = [fp, ap] ∧
        LiveExprIn H fp f ∧ LiveExprIn H ap a) ∨
      (∃ nm ty b bi np tp bp,
        (curE = .lam nm ty b bi ∧ o.hdr.tag.toNat = 6 ∨
         curE = .forallE nm ty b bi ∧ o.hdr.tag.toNat = 7) ∧
        objs = [np, tp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b) ∨
      (∃ nm ty v b nd np tp vp bp, curE = .letE nm ty v b nd ∧ o.hdr.tag.toNat = 8 ∧
        objs = [np, tp, vp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b) ∨
      (∃ md b mp bp, curE = .mdata md b ∧ o.hdr.tag.toNat = 10 ∧ objs = [mp, bp] ∧
        LiveExprIn H bp b) ∨
      (∃ nm idx b sp ip bp, curE = .proj nm idx b ∧ o.hdr.tag.toNat = 11 ∧ objs = [sp, ip, bp] ∧
        LiveExprIn H bp b))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry) (scapE : Nat)
      (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkE scapE))
      (mE : Mem 64),
      stkE ≠ 0#64 → AllocMap.insert live0 mraw mcap stkE = none →
      capE.toNat ≤ 0x01000000 → capE.toNat * 16 ≤ scapE → scapE ≤ 2 ^ 64 →
      elemsE.length = capE.toNat * 2 →
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
         (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (capE, stkE, top1, errR, ()) mE)
    (hContPush : ∀ (capP stkP topP : BitVec 64) (gNew : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gNew < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      StructSafeInv rt mraw mcap H addrs live0 R0 (capP, stkP, topP, 0#32, gNew) mN →
      Jtag (capP, stkP, topP, 0#32, ()) mN) :
    wp Γ Q (fun _ _ _ _ => False)
      (stCompProj rt mraw (Jbrk, ()) cap stk 0#32 top1 cur tag (Jtag, ())) mL := by
  refine wp_join_group (fun p mJ => p.1 = 0#32 ∧ mJ = mL) ?_ ?_
  · rintro _ ⟨_, ⟨⟩⟩ mJ ⟨rfl, hmJ⟩; subst mJ
    fsplit_wp (lkStruct_comp_ins_wp hRealloc hIns hGet hdom hstkNe hstkNone hcapLo hcapHi
      hcapSc hscapFit helLen htop1 hgLeCap hmatchInit hcurLive ho hpay htagEq hComp hmL
      hFail hContPush)
  · intro Jp hJp
    by_cases h11 : tag = 11#32
    · subst h11
      have hProj : ∃ nm idx b sp ip bp, curE = .proj nm idx b ∧ objs = [sp, ip, bp] ∧
          LiveNatIn H ip idx := by
        rcases hComp with ⟨_, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, _, _, ⟨_, ht⟩ | ⟨_, ht⟩, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, ht, _⟩ |
          ⟨nm, idx, b, sp, ip, bp, heq, _, hob, _⟩
        · exfalso; have := congrArg BitVec.toNat htagEq; wnf at this; omega
        · exfalso; have := congrArg BitVec.toNat htagEq; wnf at this; omega
        · exfalso; have := congrArg BitVec.toNat htagEq; wnf at this; omega
        · exfalso; have := congrArg BitVec.toNat htagEq; wnf at this; omega
        · exfalso; have := congrArg BitVec.toNat htagEq; wnf at this; omega
        · exact ⟨nm, idx, b, sp, ip, bp, heq, hob, hProjNat nm idx b sp ip bp heq hob⟩
      obtain ⟨nm, idx, b, sp, ip, bp, rfl, rfl, hnat⟩ := hProj
      obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
        (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo ?_
        have hg0 : ([sp, ip, bp] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = sp := rfl
        rw [hg0]
        by_cases hsp0 : sp = 0#64
        · subst hsp0; sym => fsteps_nogrp; ftactic =>
            exact hFail 13#32 regs scap cap stk elems sVis mL
              hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo ?_
            have hg1 : ([sp, ip, bp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = ip := rfl
            rw [hg1]; dsimp only
            refine wp_join_group (fun p mN => p.1 = 0#32 ∧ mN = mL) ?_ ?_
            · rintro _ ⟨_, ⟨⟩⟩ mN ⟨rfl, hmN⟩; subst mN
              sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · intro _Jn _hJn
              by_cases hsc : isTaggedScalar ip = true
              · have hand : (ip &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne ip).mp hsc
                clear hRealloc hIns hGet hdom hmpzWf hcurLive ho hpay hComp hProjNat hmL hFo
                  hContPush
                sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
              · have hns : isTaggedScalar ip = false := Bool.eq_false_iff.mpr hsc
                have hand0 : (ip &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq ip).mp hns
                obtain ⟨om, mpA, mpS, mpD, limbs, lcap, hom, htm, hpaym⟩ :=
                  liveMpz_extract_lt hnat hns
                have hmpzInfo := hmpzWf ip om mpA mpS mpD limbs lcap hom hpaym
                by_cases hip0 : ip = 0#64
                · subst hip0; sym => fsteps_nogrp; ftactic =>
                    exact hFail 13#32 regs scap cap stk elems sVis mL
                      hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                · obtain ⟨Fm, hFm, hLimbs⟩ := lkMpz_limbs_focus hom hdom hpaym hmpzInfo.2.2
                    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
                  obtain ⟨hmTag, _, _⟩ := hdr_toWord_fields_nat om.hdr
                  have htm250 : om.hdr.tag.setWidth 32 = 250#32 := by
                    apply BitVec.eq_of_toNat_eq; unfold lkTagMpz at htm; wnf; omega
                  rw [htm250] at hmTag
                  have hmOth64 : ((om.hdr.toWord >>> (48 : Nat)) &&& 255#64) =
                      om.hdr.other.setWidth 64 := by
                    unfold LeanObjHdr.toWord; apply BitVec.eq_of_toNat_eq; wnf; omega
                  have hSaveM : True → _ := fun _ => hmL
                  clear hmL hFo hRealloc hIns hGet hdom hmpzWf hcurLive ho hpay hComp hProjNat
                    hContPush hmatchInit hnat hsc hns hom htm hpaym hsp0 htagEq
                  by_cases hmo0 : om.hdr.other ≠ 0#8
                  · have hmoNe : ((om.hdr.toWord >>> (48 : Nat)) &&& 255#64) ≠ 0#64 := by
                      rw [hmOth64]; intro h; apply hmo0; apply BitVec.eq_of_toNat_eq
                      have h1 := congrArg BitVec.toNat h
                      rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (by have := om.hdr.other.isLt; omega)] at h1
                      exact h1
                    sym => fsteps_nogrp; ftactic =>
                      have hmL := hSaveM trivial; clear hSaveM hFm
                      exact hFail 13#32 regs scap cap stk elems sVis mL
                        hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                  · have hmoEq : ((om.hdr.toWord >>> (48 : Nat)) &&& 255#64) = 0#64 := by
                      rw [hmOth64, Classical.not_not.mp hmo0]; rfl
                    by_cases h1 : mpS.sle 0#32 = true
                    · sym => fsteps_nogrp; ftactic =>
                        have hmL := hSaveM trivial; clear hSaveM hFm
                        exact hFail 13#32 regs scap cap stk elems sVis mL
                          hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                    · have h1f : mpS.sle 0#32 = false := Bool.eq_false_iff.mpr h1
                      by_cases h2 : (0x0FFFFFFF#32 : BitVec 32).slt mpS = true
                      · sym => fsteps_nogrp; ftactic =>
                          have hmL := hSaveM trivial; clear hSaveM hFm
                          exact hFail 13#32 regs scap cap stk elems sVis mL
                            hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                      · have h2f : (0x0FFFFFFF#32 : BitVec 32).slt mpS = false :=
                          Bool.eq_false_iff.mpr h2
                        by_cases h3 : mpA.slt mpS = true
                        · sym => fsteps_nogrp; ftactic =>
                            have hmL := hSaveM trivial; clear hSaveM hFm
                            exact hFail 13#32 regs scap cap stk elems sVis mL
                              hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                        · have h3f : mpA.slt mpS = false := Bool.eq_false_iff.mpr h3
                          by_cases hmpD0 : mpD = 0#64
                          · subst hmpD0; sym => fsteps_nogrp; ftactic =>
                              have hmL := hSaveM trivial; clear hSaveM hFm
                              exact hFail 13#32 regs scap cap stk elems sVis mL
                                hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                          · obtain ⟨vLast, v0, Fl, F0', hLast, hFirst⟩ := hLimbs hmpD0
                            have hposS : 0 < mpS.toNat := by have := hmpzInfo.2.2 hmpD0; omega
                            have hltS : mpS.toNat < 2 ^ 31 := by have := hmpzInfo.2.2 hmpD0; omega
                            have hlastAddr : (mpS.setWidth 64 - 1#64) * 8#64 =
                                BitVec.ofNat 64 ((mpS.toNat - 1) * 8) := by
                              apply BitVec.eq_of_toNat_eq; wnf; omega
                            rw [← hlastAddr] at hLast
                            by_cases hvLast0 : vLast = 0#64
                            · subst hvLast0; sym => fsteps_nogrp; ftactic =>
                                have hmL := hSaveM trivial; clear hSaveM hFm hLast hFirst
                                exact hFail 13#32 regs scap cap stk elems sVis mL
                                  hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                            · by_cases hs1 : mpS = 1#32
                              · subst hs1
                                have hLastM : (cell64 mpD vLast ⋆ Fl) mL := by
                                  simpa [show (1#32 : BitVec 32).setWidth 64 = 1#64 from rfl] using
                                    hLast
                                have hvEq : vLast = v0 := by
                                  have l1 := loadVal_cell64 hLastM
                                  have l2 := loadVal_cell64 hFirst
                                  rw [l1] at l2; exact Option.some.inj l2
                                subst hvEq
                                have hFirstZ : (cell64 (mpD + (1#64 - 1) * 8) vLast ⋆ F0') mL := by
                                  simpa using hFirst
                                have hFirst0 : (cell64 (mpD + 0 * 8) vLast ⋆ F0') mL := by
                                  simpa using hFirst
                                clear hLast hLastM
                                by_cases hv0Le : vLast.ule 0x7FFFFFFFFFFFFFFF#64 = true
                                · sym => fsteps_nogrp; ftactic =>
                                    refine ⟨vLast, loadVal_cell64 hFirstZ, ?_⟩
                                    sym => fsteps_nogrp; ftactic =>
                                      refine ⟨vLast, loadVal_cell64 hFirst0, ?_⟩
                                      sym => fsteps_nogrp; ftactic =>
                                        have hmL := hSaveM trivial
                                        clear hSaveM hFm hFirst hFirstZ hFirst0
                                        exact hFail 13#32 regs scap cap stk elems sVis mL
                                          hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
                                · have hv0Gt : vLast.ule 0x7FFFFFFFFFFFFFFF#64 = false :=
                                    Bool.eq_false_iff.mpr hv0Le
                                  sym => fsteps_nogrp; ftactic =>
                                    refine ⟨vLast, loadVal_cell64 hFirstZ, ?_⟩
                                    sym => fsteps_nogrp; ftactic =>
                                      refine ⟨vLast, loadVal_cell64 hFirst0, ?_⟩
                                      sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
                              · sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
    · clear hRealloc hIns hGet hdom hmpzWf hcurLive ho hpay hComp hProjNat hmL hFail hContPush
      sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩

/-- Helper C4: `stCompBody` (`want_o`/`min_sz`, `lam`/`forallE`/`letE` name check, `stCompProj`). -/
private theorem lkStruct_comp_body_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur csSz : BitVec 64} {nobjs tag : BitVec 32} {curE : LkExpr}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {objs : List (BitVec 64)} {tail : List UInt8}
    {gInit : List (LkExpr × Bool)} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hmpzWf : ∀ p o mpA mpS mpD limbs lcap, H p = some o →
      o.pay = .mpz mpA mpS mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
      (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length))
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 32 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (htop1 : top1.toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : ExprStkMatches H elems gInit)
    (hcurLive : LiveExprIn H cur curE) (ho : H cur = some o)
    (hno : o.hdr.other.toNat = objs.length)
    (hnoEq : nobjs = o.hdr.other.setWidth 32) (hcsEq : csSz = o.hdr.csSz.setWidth 64)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail))
    (htagEq : tag = o.hdr.tag.setWidth 32)
    (hTailOk : (o.hdr.tag.toNat = 6 ∨ o.hdr.tag.toNat = 7 ∨ o.hdr.tag.toNat = 8) → tail.length = 1)
    (hProjNat : ∀ nm idx b sp ip bp, curE = .proj nm idx b → objs = [sp, ip, bp] →
      LiveNatIn H ip idx)
    (hComp :
      (∃ f a fp ap, curE = .app f a ∧ o.hdr.tag.toNat = 5 ∧ objs = [fp, ap] ∧
        LiveExprIn H fp f ∧ LiveExprIn H ap a) ∨
      (∃ nm ty b bi np tp bp,
        (curE = .lam nm ty b bi ∧ o.hdr.tag.toNat = 6 ∨
         curE = .forallE nm ty b bi ∧ o.hdr.tag.toNat = 7) ∧
        objs = [np, tp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b) ∨
      (∃ nm ty v b nd np tp vp bp, curE = .letE nm ty v b nd ∧ o.hdr.tag.toNat = 8 ∧
        objs = [np, tp, vp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b) ∨
      (∃ md b mp bp, curE = .mdata md b ∧ o.hdr.tag.toNat = 10 ∧ objs = [mp, bp] ∧
        LiveExprIn H bp b) ∨
      (∃ nm idx b sp ip bp, curE = .proj nm idx b ∧ o.hdr.tag.toNat = 11 ∧ objs = [sp, ip, bp] ∧
        LiveExprIn H bp b))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry) (scapE : Nat)
      (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkE scapE))
      (mE : Mem 64),
      stkE ≠ 0#64 → AllocMap.insert live0 mraw mcap stkE = none →
      capE.toNat ≤ 0x01000000 → capE.toNat * 16 ≤ scapE → scapE ≤ 2 ^ 64 →
      elemsE.length = capE.toNat * 2 →
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
         (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (capE, stkE, top1, errR, ()) mE)
    (hContPush : ∀ (capP stkP topP : BitVec 64) (gNew : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gNew < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      StructSafeInv rt mraw mcap H addrs live0 R0 (capP, stkP, topP, 0#32, gNew) mN →
      Jtag (capP, stkP, topP, 0#32, ()) mN) :
    wp Γ Q (fun _ _ _ _ => False)
      (stCompBody rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs tag (Jtag, ())) mL := by
  have hcsW := (hcs cur o ho _ _ hpay).1
  have hscLen : (scalarToBytes i64 curE.data).length = 8 := scalarToBytes_length i64 _
  have hWantOk : ∀ (wO : BitVec 32) (mSz : BitVec 64),
      ((tag = 6#32 ∨ tag = 7#32) ∧ wO = 3#32 ∧ mSz = 41#64 ∨
       tag = 11#32 ∧ wO = 3#32 ∧ mSz = 40#64 ∨
       tag = 8#32 ∧ wO = 4#32 ∧ mSz = 49#64 ∨
       (tag = 5#32 ∨ tag = 10#32) ∧ wO = 2#32 ∧ mSz = 32#64) →
      nobjs = wO ∧ csSz.ult mSz = false := by
    intro wO mSz hWM
    have hcsToNat : csSz.toNat = o.hdr.csSz.toNat := by
      rw [hcsEq]; have := o.hdr.csSz.isLt; wnf; omega
    have hnoToNat : nobjs.toNat = objs.length := by
      rw [hnoEq, ← hno]; have := o.hdr.other.isLt; wnf; omega
    have htagToNat : tag.toNat = o.hdr.tag.toNat := by
      rw [htagEq]; have := o.hdr.tag.isLt; wnf; omega
    have hobjsLen : (o.hdr.tag.toNat = 5 → objs.length = 2) ∧
        (o.hdr.tag.toNat = 6 → objs.length = 3) ∧
        (o.hdr.tag.toNat = 7 → objs.length = 3) ∧
        (o.hdr.tag.toNat = 8 → objs.length = 4) ∧
        (o.hdr.tag.toNat = 10 → objs.length = 2) ∧
        (o.hdr.tag.toNat = 11 → objs.length = 3) := by
      rcases hComp with ⟨_, _, _, _, _, ht, rfl, _⟩ |
        ⟨_, _, _, _, _, _, _, ⟨_, ht⟩ | ⟨_, ht⟩, rfl, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, ht, rfl, _⟩ | ⟨_, _, _, _, _, ht, rfl, _⟩ |
        ⟨_, _, _, _, _, _, _, ht, rfl, _⟩ <;>
        exact ⟨fun h => by simp <;> omega, fun h => by simp <;> omega, fun h => by simp <;> omega,
          fun h => by simp <;> omega, fun h => by simp <;> omega, fun h => by simp <;> omega⟩
    rcases hWM with ⟨ht6 | ht7, rfl, rfl⟩ | ⟨ht11, rfl, rfl⟩ | ⟨ht8, rfl, rfl⟩ |
        ⟨ht5 | ht10, rfl, rfl⟩
    · have ht6' : o.hdr.tag.toNat = 6 := by rw [← htagToNat, ht6]; rfl
      have hl := hobjsLen.2.1 ht6'; have htl := hTailOk (Or.inl ht6')
      refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hnoToNat, hl]; rfl, ?_⟩
      simp [BitVec.ult, hcsToNat]; simp [hl, hscLen, htl] at hcsW; omega
    · have ht7' : o.hdr.tag.toNat = 7 := by rw [← htagToNat, ht7]; rfl
      have hl := hobjsLen.2.2.1 ht7'; have htl := hTailOk (Or.inr (Or.inl ht7'))
      refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hnoToNat, hl]; rfl, ?_⟩
      simp [BitVec.ult, hcsToNat]; simp [hl, hscLen, htl] at hcsW; omega
    · have ht11' : o.hdr.tag.toNat = 11 := by rw [← htagToNat, ht11]; rfl
      have hl := hobjsLen.2.2.2.2.2 ht11'
      refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hnoToNat, hl]; rfl, ?_⟩
      simp [BitVec.ult, hcsToNat]; simp [hl, hscLen] at hcsW; omega
    · have ht8' : o.hdr.tag.toNat = 8 := by rw [← htagToNat, ht8]; rfl
      have hl := hobjsLen.2.2.2.1 ht8'; have htl := hTailOk (Or.inr (Or.inr ht8'))
      refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hnoToNat, hl]; rfl, ?_⟩
      simp [BitVec.ult, hcsToNat]; simp [hl, hscLen, htl] at hcsW; omega
    · have ht5' : o.hdr.tag.toNat = 5 := by rw [← htagToNat, ht5]; rfl
      have hl := hobjsLen.1 ht5'
      refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hnoToNat, hl]; rfl, ?_⟩
      simp [BitVec.ult, hcsToNat]; simp [hl, hscLen] at hcsW; omega
    · have ht10' : o.hdr.tag.toNat = 10 := by rw [← htagToNat, ht10]; rfl
      have hl := hobjsLen.2.2.2.2.1 ht10'
      refine ⟨by apply BitVec.eq_of_toNat_eq; rw [hnoToNat, hl]; rfl, ?_⟩
      simp [BitVec.ult, hcsToNat]; simp [hl, hscLen] at hcsW; omega
  refine wp_join_group (fun p mG => mG = mL ∧
      ((tag = 6#32 ∨ tag = 7#32) ∧ p.1 = 3#32 ∧ p.2.1 = 41#64 ∨
       tag = 11#32 ∧ p.1 = 3#32 ∧ p.2.1 = 40#64 ∨
       tag = 8#32 ∧ p.1 = 4#32 ∧ p.2.1 = 49#64 ∨
       (tag = 5#32 ∨ tag = 10#32) ∧ p.1 = 2#32 ∧ p.2.1 = 32#64)) ?_ ?_
  · rintro _ ⟨wO, mSz, ⟨⟩⟩ mG ⟨hmG, hWM⟩; subst mG
    obtain ⟨hnoW, hcsW'⟩ := hWantOk wO mSz hWM
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun _ mP => mP = mL) ?_ ?_
    · rintro _ ⟨⟩ mP hmP; subst mP
      fsplit_wp (lkStruct_comp_proj_wp hRealloc hIns hGet hdom hmpzWf hstkNe hstkNone hcapLo hcapHi
        hcapSc hscapFit helLen htop1 hgLeCap hmatchInit hcurLive ho hpay htagEq hProjNat hComp hmL
        hFail hContPush)
    · intro Jnm hJnm
      by_cases h678 : tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32
      · have h0Pos : 0 < objs.length := by
          rcases hComp with ⟨_, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ |
            ⟨_, _, _, _, _, _, _, _, rfl, _⟩ <;> simp
        obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
          (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
        refine wp_join_group (fun _ mN => mN = mL) ?_ ?_
        · rintro _ ⟨⟩ mN hmN; subst mN
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine lkCtorGet_step_of_obj (i := 0#32) h0Pos hpay hFo ?_
          by_cases hnm0 : objs[(0#32 : BitVec 32).toNat]'h0Pos = 0#64
          · rw [hnm0]; sym => fsteps_nogrp; ftactic =>
              exact hFail 13#32 regs scap cap stk elems sVis mL
                hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmL
          · sym => fsteps_nogrp; ftactic => exact rfl
        · intro _ _
          clear hRealloc hIns hGet hdom hcs hmpzWf hcurLive ho hpay hComp hProjNat hmL hFail
            hContPush hWantOk hWM hnoW hcsW' h0Pos hFo
          rcases h678 with rfl | rfl | rfl <;> (sym => fsteps_nogrp; ftactic => exact rfl)
      · have ht51011 : tag = 5#32 ∨ tag = 10#32 ∨ tag = 11#32 := by
          rcases hWM with ⟨h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h, _⟩
          · exact absurd (Or.inl h) h678
          · exact absurd (Or.inr (Or.inl h)) h678
          · exact Or.inr (Or.inr h)
          · exact absurd (Or.inr (Or.inr h)) h678
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        clear hRealloc hIns hGet hdom hcs hmpzWf hcurLive ho hpay hComp hProjNat hmL hFail
          hContPush hWantOk hWM hnoW hcsW'
        rintro ⟨_J678, ⟨⟩⟩ ⟨hJ678, _⟩
        rcases ht51011 with rfl | rfl | rfl <;> (sym => fsteps_nogrp; ftactic => exact rfl)
  · intro Jg hJg
    have hTagCases : tag = 5#32 ∨ tag = 6#32 ∨ tag = 7#32 ∨
        tag = 8#32 ∨ tag = 10#32 ∨ tag = 11#32 := by
      rcases hComp with ⟨_, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, _, _, ⟨_, ht⟩ | ⟨_, ht⟩, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, ht, _⟩ |
        ⟨_, _, _, _, _, _, _, ht, _⟩
      · exact Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)
      · exact Or.inr (Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega))
      · exact Or.inr (Or.inr (Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)))))
    clear hRealloc hIns hGet hdom hcs hmpzWf hcurLive ho hpay hComp hProjNat hmL hFail hContPush
      hWantOk hcsW hscLen hTailOk htagEq
    rcases hTagCases with rfl | rfl | rfl | rfl | rfl | rfl
    · sym => fsteps; ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl, rfl⟩))⟩
    · sym => fsteps; ftactic => exact ⟨rfl, Or.inl ⟨Or.inl rfl, rfl, rfl⟩⟩
    · sym => fsteps; ftactic => exact ⟨rfl, Or.inl ⟨Or.inr rfl, rfl, rfl⟩⟩
    · sym => fsteps; ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
    · sym => fsteps; ftactic => exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl, rfl⟩))⟩
    · sym => fsteps; ftactic => exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-! ## 2. `post = 1` Branch Helpers (`stPostData`, `stPostTrue`) -/

private theorem lkStruct_post_data_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur expFl expBvr : BitVec 64} {curE : LkExpr}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {objs : List (BitVec 64)} {tail : List UInt8}
    {mL : Mem 64} {Jbrk Jcont : Cont [i64, i64, i64, i32]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (ho : H cur = some o) (hno : o.hdr.other.toNat = objs.length)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail)) (htailLe : tail.length ≤ 1)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry)
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mE : Mem 64),
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (cap, stk, top1, errR, ()) mE)
    (hDone : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mC →
      Jcont (cap, stk, top1, 0#32, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (stPostData rt mraw (Jbrk, ()) cap stk top1 cur (Jcont, ()) 0#32 expFl expBvr) mL := by
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
  refine lkExprData_step_of_obj hpay hno (by omega) hFo ?_
  by_cases hfl : ((curE.data >>> (40 : Nat)) &&& 15#64) ≠ expFl
  · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
  · have hflEq := Classical.not_not.mp hfl
    by_cases hbvr : (curE.data >>> (44 : Nat)) ≠ expBvr
    · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
    · have hbvrEq := Classical.not_not.mp hbvr
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
        refine lkLeafHmap_insert_step
          (R := region (mraw + 32#64) (mcap - 32) ⋆
                array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                  (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
          (by framecalc using hmL) fun ok regs' sVis' m' hm' => ?_
        by_cases hok : ok = 0#64
        · subst hok; sym => fsteps_nogrp; ftactic =>
            exact hFail 15#32 regs' sVis' m' (by framecalc using hm')
        · sym => fsteps_nogrp; ftactic =>
            exact hDone regs' sVis' m' (by framecalc using hm')

c0_subexpr stPostTrueElse5 from stPostTrue at
  [after_call "lk_obj_tag", to_group, entry, to_jnz, jnzF, entry]
c0_subexpr stPostTrueElse67 from stPostTrueElse5 at
  [entry, to_jnz, jnzF, to_jnz, jnzF, entry]

/-- Helper B1b: `post = 1` branch for `letE` (`8`), `mdata` (`10`), `proj` (`11`). -/
private theorem lkStruct_post_true_else67_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur : BitVec 64} {curE : LkExpr} {o : LkHeapObj}
    {objs : List (BitVec 64)} {tail : List UInt8}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {Jbrk : Cont [i64, i64, i64, i32]} {J1 : Cont [i32, i64, i64]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (ho : H cur = some o)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail))
    (hCase : (o.hdr.tag.setWidth 32 = 8#32 ∧ objs.length = 4) ∨
             (o.hdr.tag.setWidth 32 = 10#32 ∧ objs.length = 2) ∨
             (o.hdr.tag.setWidth 32 = 11#32 ∧ objs.length = 3))
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry)
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mE : Mem 64),
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (cap, stk, top1, errR, ()) mE)
    (hJ1 : ∀ (xs : Tup Val [i32, i64, i64]) (m : Mem 64), xs.1 = 0#32 ∧ m = mL → J1 xs m) :
    wp Γ Q (fun _ _ _ _ => False)
      (stPostTrueElse67 mraw (Jbrk, ()) cap stk 0#32 top1 cur (o.hdr.tag.setWidth 32) (J1, ()))
      mL := by
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  have hGetOrVis : ∀ (k : BitVec 64) {K : Post [i64]},
      (∀ v, K (v, ()) mL) → lkHmapGetOrSpec (mraw, k, 0#64, ()) mL K (fun _ _ _ _ => False) :=
    fun k K hK => lkLeafHmap_get_or_step (s := sVis)
      (R := MultiHeapInv rt regs sVis.live ⋆ region (mraw + 32#64) (mcap - 32) ⋆
            array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
              (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
      (by framecalc using hmL) hK
  rcases hCase with ⟨ht8, hl4⟩ | hmp
  · rw [ht8]; sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine lkCtorGet_step_of_obj (i := 1#32) (by simp [hl4]) hpay hFo ?_
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine hGetOrVis _ fun vt => ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine lkCtorGet_step_of_obj (i := 2#32) (by simp [hl4]) hpay hFo ?_
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine hGetOrVis _ fun vv => ?_
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine lkCtorGet_step_of_obj (i := 3#32) (by simp [hl4]) hpay hFo ?_
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine hGetOrVis _ fun vb => ?_
      by_cases h1 : vt = 0#64
      · subst h1; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
      · by_cases h2 : vv = 0#64
        · subst h2; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
        · by_cases h3 : vb = 0#64
          · subst h3; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
          · by_cases h4 : (vt >>> (62 : Nat)) ≠ 0#64
            · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
            · have h40 := Classical.not_not.mp h4
              by_cases h5 : (vv >>> (62 : Nat)) ≠ 0#64
              · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
              · have h50 := Classical.not_not.mp h5
                by_cases h6 : (vb >>> (62 : Nat)) ≠ 0#64
                · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
                · have h60 := Classical.not_not.mp h6
                  sym => fsteps_nogrp; ftactic =>
                  refine wp_join_group (fun _ mB => mB = mL) ?_ ?_
                  · rintro _ ⟨bb, ⟨⟩⟩ mB hmB; subst mB
                    refine wp_join_group (fun _ mM => mM = mL) ?_ ?_
                    · rintro _ ⟨m1v, ⟨⟩⟩ mM hmM; subst mM
                      by_cases hgt : bb.ult m1v = true
                      · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                      · have hle := Bool.eq_false_iff.mpr hgt
                        sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                    · intro _ _
                      by_cases hgt : (vv >>> (5 : Nat)).ult (vt >>> (5 : Nat)) = true
                      · sym => fsteps_nogrp; ftactic => exact rfl
                      · have hle := Bool.eq_false_iff.mpr hgt
                        sym => fsteps_nogrp; ftactic => exact rfl
                  · intro _ _
                    by_cases hpos : (0#64 : BitVec 64).ult (vb >>> (5 : Nat)) = true
                    · sym => fsteps_nogrp; ftactic => exact rfl
                    · have hz := Bool.eq_false_iff.mpr hpos
                      sym => fsteps_nogrp; ftactic => exact rfl
  · have hne8 : o.hdr.tag.setWidth 32 ≠ 8#32 := by
      rcases hmp with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
    sym => fsteps_nogrp; ftactic =>
    refine wp_join_group (fun idx mI => mI = mL ∧ idx.1.toNat < objs.length) ?_ ?_
    · rintro _ ⟨idx, ⟨⟩⟩ mI ⟨hmI, hltI⟩; subst hmI
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine lkCtorGet_step_of_obj (i := idx) hltI hpay hFo ?_
      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
      refine hGetOrVis _ fun vi => ?_
      by_cases h1 : vi = 0#64
      · subst h1; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mI hmL
      · by_cases h2 : (vi >>> (62 : Nat)) ≠ 0#64
        · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mI hmL
        · have h20 := Classical.not_not.mp h2
          sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
    · intro _ _
      rcases hmp with ⟨ht10, hl2⟩ | ⟨ht11, hl3⟩
      · rw [ht10]; sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [hl2]⟩
      · rw [ht11]; sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [hl3]⟩

private theorem lkStruct_post_true_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur : BitVec 64} {curE : LkExpr}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {Jbrk Jcont : Cont [i64, i64, i64, i32]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hcurLive : LiveExprIn H cur curE) (hcomp : isCompoundExpr curE = true)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry)
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mE : Mem 64),
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (cap, stk, top1, errR, ()) mE)
    (hDone : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mC →
      Jcont (cap, stk, top1, 0#32, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (stPostTrue rt mraw (Jbrk, ()) cap stk 0#32 top1 cur (Jcont, ())) mL := by
  obtain ⟨_, hcurns, o, objs, tail, ho, hno, hpay, htailLe, hmatchE⟩ := liveExpr_extract_lt hcurLive
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkObjTag_step_of_obj hcurns hFo ?_
  refine wp_join_group (fun p mJ => p.1 = 0#32 ∧ mJ = mL) ?_ ?_
  · rintro _ ⟨_, expFl, expBvr, ⟨⟩⟩ mJ ⟨rfl, hmJ⟩; subst mJ
    fsplit_wp (lkStruct_post_data_wp hIns hData hdom ho hno hpay htailLe hmL hFail hDone)
  · intro Jd hJd
    have hGetOrVis : ∀ (k : BitVec 64) {K : Post [i64]},
        (∀ v, K (v, ()) mL) → lkHmapGetOrSpec (mraw, k, 0#64, ()) mL K (fun _ _ _ _ => False) :=
      fun k K hK => lkLeafHmap_get_or_step (s := sVis)
        (R := MultiHeapInv rt regs sVis.live ⋆ region (mraw + 32#64) (mcap - 32) ⋆
              array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
        (by framecalc using hmL) hK
    have hCaseSplit :
        (o.hdr.tag.setWidth 32 = 5#32 ∧ objs.length = 2) ∨
        ((o.hdr.tag.setWidth 32 = 6#32 ∨ o.hdr.tag.setWidth 32 = 7#32) ∧ objs.length = 3) ∨
        ((o.hdr.tag.setWidth 32 = 8#32 ∧ objs.length = 4) ∨
         (o.hdr.tag.setWidth 32 = 10#32 ∧ objs.length = 2) ∨
         (o.hdr.tag.setWidth 32 = 11#32 ∧ objs.length = 3)) := by
      cases curE with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => simp [isCompoundExpr] at hcomp
      | app _ _ =>
        obtain ⟨ht, _, _, _, rfl, _⟩ := hmatchE
        exact Or.inl ⟨by apply BitVec.eq_of_toNat_eq; wnf; omega, rfl⟩
      | lam _ _ _ _ =>
        obtain ⟨ht, _, _, _, _, rfl, _⟩ := hmatchE
        exact Or.inr (Or.inl ⟨Or.inl (by apply BitVec.eq_of_toNat_eq; wnf; omega), rfl⟩)
      | forallE _ _ _ _ =>
        obtain ⟨ht, _, _, _, _, rfl, _⟩ := hmatchE
        exact Or.inr (Or.inl ⟨Or.inr (by apply BitVec.eq_of_toNat_eq; wnf; omega), rfl⟩)
      | letE _ _ _ _ _ =>
        obtain ⟨ht, _, _, _, _, _, rfl, _⟩ := hmatchE
        exact Or.inr (Or.inr (Or.inl ⟨by apply BitVec.eq_of_toNat_eq; wnf; omega, rfl⟩))
      | mdata _ _ =>
        obtain ⟨ht, _, _, _, rfl, _⟩ := hmatchE
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by apply BitVec.eq_of_toNat_eq; wnf; omega, rfl⟩)))
      | proj _ _ _ =>
        obtain ⟨ht, _, _, _, _, rfl, _⟩ := hmatchE
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by apply BitVec.eq_of_toNat_eq; wnf; omega, rfl⟩)))
    rcases hCaseSplit with ⟨ht5, hl2⟩ | ⟨ht67, hl3⟩ | hElse67
    · rw [ht5]; sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 0#32) (by simp [hl2]) hpay hFo ?_
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine hGetOrVis _ fun v0 => ?_
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 1#32) (by simp [hl2]) hpay hFo ?_
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine hGetOrVis _ fun v1 => ?_
        by_cases h1 : v0 = 0#64
        · subst h1; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
        · by_cases h2 : v1 = 0#64
          · subst h2; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
          · by_cases h3 : (v0 >>> (62 : Nat)) ≠ 0#64
            · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
            · have h30 := Classical.not_not.mp h3
              by_cases h4 : (v1 >>> (62 : Nat)) ≠ 0#64
              · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
              · have h40 := Classical.not_not.mp h4
                by_cases hgt : (v1 >>> (5 : Nat)).ult (v0 >>> (5 : Nat)) = true
                · sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
                · have hle := Bool.eq_false_iff.mpr hgt
                  sym => fsteps; ftactic => exact ⟨rfl, rfl⟩
    · have hne5 : o.hdr.tag.setWidth 32 ≠ 5#32 := by rcases ht67 with h | h <;> (rw [h]; decide)
      sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩
      refine wp_join_group (fun _ mG2 => mG2 = mL) ?_ ?_
      · rintro _ ⟨⟩ mG2 hmG2; subst mG2
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 1#32) (by simp [hl3]) hpay hFo ?_
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine hGetOrVis _ fun vt => ?_
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 2#32) (by simp [hl3]) hpay hFo ?_
        apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
        refine hGetOrVis _ fun vb => ?_
        by_cases h1 : vt = 0#64
        · subst h1; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
        · by_cases h2 : vb = 0#64
          · subst h2; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
          · by_cases h3 : (vt >>> (62 : Nat)) ≠ 0#64
            · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
            · have h30 := Classical.not_not.mp h3
              by_cases h4 : (vb >>> (62 : Nat)) ≠ 0#64
              · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
              · have h40 := Classical.not_not.mp h4
                sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun _ mB => mB = mL) ?_ ?_
                · rintro _ ⟨bb, ⟨⟩⟩ mB hmB; subst mB
                  by_cases hgt : bb.ult (vt >>> (5 : Nat)) = true
                  · sym => fsteps; ftactic => exact hJ1 _ mL (hJd _ mL ⟨rfl, rfl⟩)
                  · have hle := Bool.eq_false_iff.mpr hgt
                    sym => fsteps; ftactic => exact hJ1 _ mL (hJd _ mL ⟨rfl, rfl⟩)
                · intro _ _
                  by_cases hpos : (0#64 : BitVec 64).ult (vb >>> (5 : Nat)) = true
                  · sym => fsteps_nogrp; ftactic => exact rfl
                  · have hz := Bool.eq_false_iff.mpr hpos
                    sym => fsteps_nogrp; ftactic => exact rfl
      · intro _ _; rcases ht67 with ht | ht <;> (rw [ht]; sym => fsteps_nogrp; ftactic => exact rfl)
    · have hne5 : o.hdr.tag.setWidth 32 ≠ 5#32 := by
        rcases hElse67 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
      have hne6 : o.hdr.tag.setWidth 32 ≠ 6#32 := by
        rcases hElse67 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
      have hne7 : o.hdr.tag.setWidth 32 ≠ 7#32 := by
        rcases hElse67 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h]; decide)
      sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩
      fsplit_wp (lkStruct_post_true_else67_wp hGetOr hGet hdom ho hpay hElse67 hmL hFail
        (fun xs m hxs => hJ3 xs m (hJ1 xs m (hJd xs m hxs))))

/-- Helper C: dispatches `stTagSplit` across `bvar` (`0`), `lit` (`9`), `sort` (`3`),
`const` (`4`), and compound tags (`5,6,7,8,10,11`) — calling `lkStruct_comp_body_wp` ONCE! -/
private theorem lkStruct_tag_split_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur csSz : BitVec 64} {nobjs tag : BitVec 32}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {gInit : List (LkExpr × Bool)} {curE : LkExpr} {o : LkHeapObj}
    {objs : List (BitVec 64)} {tail : List UInt8} {mL : Mem 64}
    {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hLvl : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec)
    (hrt0 : rt ≠ 0#64) (hmNe : mraw ≠ 0#64)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hmpzWf : ∀ p o mpA mpS mpD limbs lcap, H p = some o →
      o.pay = .mpz mpA mpS mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
      (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length))
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 32 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (htop1 : top1.toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : ExprStkMatches H elems gInit)
    (hcurLive : LiveExprIn H cur curE) (ho : H cur = some o)
    (hno : o.hdr.other.toNat = objs.length)
    (hnoEq : nobjs = o.hdr.other.setWidth 32) (hcsEq : csSz = o.hdr.csSz.setWidth 64)
    (hpay : o.pay = .ctor objs (scalarToBytes i64 curE.data ++ tail))
    (htagEq : tag = o.hdr.tag.setWidth 32)
    (hNotFvar : o.hdr.tag.toNat ≠ 1) (hNotMvar : o.hdr.tag.toNat ≠ 2)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mL)
    (hFail : ∀ (errR : BitVec 32) (regsE : List RegionEntry) (scapE : Nat)
      (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
      (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkE scapE))
      (mE : Mem 64),
      stkE ≠ 0#64 → AllocMap.insert live0 mraw mcap stkE = none →
      capE.toNat ≤ 0x01000000 → capE.toNat * 16 ≤ scapE → scapE ≤ 2 ^ 64 →
      elemsE.length = capE.toNat * 2 →
      (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
         (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE →
      Jbrk (capE, stkE, top1, errR, ()) mE)
    (hDonePop : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆
       region (mraw + 32#64) (mcap - 32) ⋆
       array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
         (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mC →
      Jtag (cap, stk, top1, 0#32, ()) mC)
    (hContPush : ∀ (capP stkP topP : BitVec 64) (gNew : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gNew < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      StructSafeInv rt mraw mcap H addrs live0 R0 (capP, stkP, topP, 0#32, gNew) mN →
      Jtag (capP, stkP, topP, 0#32, ()) mN) :
    wp Γ Q (fun _ _ _ _ => False)
      (stTagSplit rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs tag (Jtag, ())) mL := by
  obtain ⟨_, _, o', objs', tail', ho', _, hpay', _, hmatchE⟩ := liveExpr_extract_lt hcurLive
  have hoEq : o' = o := by rw [ho] at ho'; injection ho' with h; exact h.symm
  rw [hoEq] at hpay' hmatchE
  have hscPair : objs' = objs ∧ tail' = tail := by
    rw [hpay] at hpay'; injection hpay' with h1 h2
    exact ⟨h1.symm, (List.append_cancel_left h2).symm⟩
  rw [hscPair.1, hscPair.2] at hmatchE
  have hFailSame := fun er rE sE mE hmE =>
    hFail er rE scap cap stk elems sE mE hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmE
  have hCompCase :
      tag ≠ 0#32 → tag ≠ 9#32 → tag ≠ 3#32 → tag ≠ 4#32 →
      ((o.hdr.tag.toNat = 6 ∨ o.hdr.tag.toNat = 7 ∨ o.hdr.tag.toNat = 8) → tail.length = 1) →
      (∀ nm idx b sp ip bp, curE = .proj nm idx b → objs = [sp, ip, bp] → LiveNatIn H ip idx) →
      ((∃ f a fp ap, curE = .app f a ∧ o.hdr.tag.toNat = 5 ∧ objs = [fp, ap] ∧
          LiveExprIn H fp f ∧ LiveExprIn H ap a) ∨
        (∃ nm ty b bi np tp bp,
          (curE = .lam nm ty b bi ∧ o.hdr.tag.toNat = 6 ∨
           curE = .forallE nm ty b bi ∧ o.hdr.tag.toNat = 7) ∧
          objs = [np, tp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H bp b) ∨
        (∃ nm ty v b nd np tp vp bp, curE = .letE nm ty v b nd ∧ o.hdr.tag.toNat = 8 ∧
          objs = [np, tp, vp, bp] ∧ LiveExprIn H tp ty ∧ LiveExprIn H vp v ∧ LiveExprIn H bp b) ∨
        (∃ md b mp bp, curE = .mdata md b ∧ o.hdr.tag.toNat = 10 ∧ objs = [mp, bp] ∧
          LiveExprIn H bp b) ∨
        (∃ nm idx b sp ip bp, curE = .proj nm idx b ∧ o.hdr.tag.toNat = 11 ∧ objs = [sp, ip, bp] ∧
          LiveExprIn H bp b)) →
      wp Γ Q (fun _ _ _ _ => False)
        (stTagSplit rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs tag (Jtag, ())) mL := by
    intro hne0 hne9 hne3 hne4 hTailOk hProjNat hComp
    have hTag6 : tag = 5#32 ∨ tag = 6#32 ∨ tag = 7#32 ∨ tag = 8#32 ∨
        tag = 10#32 ∨ tag = 11#32 := by
      rcases hComp with ⟨_, _, _, _, _, ht, _⟩ |
        ⟨_, _, _, _, _, _, _, ⟨_, ht⟩ | ⟨_, ht⟩, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, ht, _⟩ |
        ⟨_, _, _, _, _, ht, _⟩ | ⟨_, _, _, _, _, _, _, ht, _⟩
      · exact Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)
      · exact Or.inr (Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega))
      · exact Or.inr (Or.inr (Or.inl (by rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by
          rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          rw [htagEq]; apply BitVec.eq_of_toNat_eq; wnf; omega)))))
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ mG => mG = mL) ?_ ?_
      · rintro _ ⟨⟩ mG rfl
        fsplit_wp (lkStruct_comp_body_wp hRealloc hIns hGet hdom hcs hmpzWf
          hstkNe hstkNone hcapLo hcapHi hcapSc hscapFit helLen htop1 hgLeCap hmatchInit
          hcurLive ho hno hnoEq hcsEq hpay htagEq hTailOk hProjNat hComp hmL hFail
          (fun capP stkP topP gNew mN hlt hInvN =>
            hJ3 _ mN (hJ2 _ mN (hJ1 _ mN (hContPush capP stkP topP gNew mN hlt hInvN)))))
      · intro _ _
        rcases hTag6 with h | h | h | h | h | h <;>
          (rw [h]; sym => fsteps_nogrp; ftactic => exact rfl)
  have hcsSzGe : ∀ n : Nat, objs.length = n → tail = [] → 16 + n * 8 ≤ csSz.toNat := by
    intro n hlen htl
    have hW := (hcs cur o ho _ _ hpay).1
    have h8 : (scalarToBytes i64 curE.data).length = 8 := scalarToBytes_length i64 _
    have := o.hdr.csSz.isLt; subst hcsEq; simp [hlen, htl, h8] at hW; wnf; omega
  have hnoVal : ∀ n : Nat, objs.length = n → nobjs = BitVec.ofNat 32 n := by
    intro n hlen; subst hnoEq; apply BitVec.eq_of_toNat_eq; wnf; omega
  cases curE with
  | fvar _ => exact absurd hmatchE.1 hNotFvar
  | mvar _ => exact absurd hmatchE.1 hNotMvar
  | bvar idxN =>
    obtain ⟨ht, rfl, ip, rfl, _⟩ := hmatchE
    have htv : tag = 0#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    subst htv; dsimp only [stTagSplit]; fsteps_straight
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    exact lkStruct_bvar_wp hIns hGet hData hdom ho hno (hnoVal 1 rfl)
      (hcsSzGe 1 rfl rfl) (by simpa using hpay) hmL hFailSame hDonePop
  | lit litV =>
    obtain ⟨ht, rfl, lp, rfl, hlitL⟩ := hmatchE
    have htv : tag = 9#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    subst htv; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; dsimp only; fsteps_straight
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact lkStruct_lit_wp hIns hGet hData hdom hcs hmpzWf ho hno (hnoVal 1 rfl)
        (hcsSzGe 1 rfl rfl) (by simpa using hpay) hlitL hmL hFailSame
        (fun rC sC mC hmC => hJ1 _ mC (hDonePop rC sC mC hmC))
  | sort uV =>
    obtain ⟨ht, rfl, up, rfl, huL⟩ := hmatchE
    have htv : tag = 3#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    subst htv; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; dsimp only; fsteps_straight
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact lkStruct_sort_wp hGetOr hIns hGet hData hLvl hrt0 hmNe hdom hcs ho hno
        (hnoVal 1 rfl) (hcsSzGe 1 rfl rfl) (by simpa using hpay) huL hmL hFailSame
        (fun rC sC mC hmC => hJ2 _ mC (hJ1 _ mC (hDonePop rC sC mC hmC)))
  | const nm usV =>
    obtain ⟨ht, rfl, np, usp, rfl, _, husL⟩ := hmatchE
    have htv : tag = 4#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    subst htv; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J1, ⟨⟩⟩ ⟨hJ1, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J2, ⟨⟩⟩ ⟨hJ2, _⟩; sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J3, ⟨⟩⟩ ⟨hJ3, _⟩; dsimp only; fsteps_straight
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact lkStruct_const_wp hGetOr hIns hGet hData hLvl hrt0 hmNe hdom hcs ho hno
        (hnoVal 2 rfl) (hcsSzGe 2 rfl rfl) (by simpa using hpay) husL hmL hFailSame
        (fun rC sC mC hmC => hJ3 _ mC (hJ2 _ mC (hJ1 _ mC (hDonePop rC sC mC hmC))))
  | app f a =>
    obtain ⟨ht, _, fp, ap, rfl, hfL, haL⟩ := hmatchE
    have htv : tag = 5#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    exact hCompCase (by rw [htv]; decide) (by rw [htv]; decide) (by rw [htv]; decide)
      (by rw [htv]; decide) (by omega) (fun _ _ _ _ _ _ h => by cases h)
      (Or.inl ⟨f, a, fp, ap, rfl, ht, rfl, hfL, haL⟩)
  | lam nm ty b bi =>
    obtain ⟨ht, htl, np, tp, bp, rfl, _, htyL, hbL⟩ := hmatchE
    have htv : tag = 6#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    exact hCompCase (by rw [htv]; decide) (by rw [htv]; decide) (by rw [htv]; decide)
      (by rw [htv]; decide) (fun _ => htl) (fun _ _ _ _ _ _ h => by cases h)
      (Or.inr (Or.inl ⟨nm, ty, b, bi, np, tp, bp, Or.inl ⟨rfl, ht⟩, rfl, htyL, hbL⟩))
  | forallE nm ty b bi =>
    obtain ⟨ht, htl, np, tp, bp, rfl, _, htyL, hbL⟩ := hmatchE
    have htv : tag = 7#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    exact hCompCase (by rw [htv]; decide) (by rw [htv]; decide) (by rw [htv]; decide)
      (by rw [htv]; decide) (fun _ => htl) (fun _ _ _ _ _ _ h => by cases h)
      (Or.inr (Or.inl ⟨nm, ty, b, bi, np, tp, bp, Or.inr ⟨rfl, ht⟩, rfl, htyL, hbL⟩))
  | letE nm ty v b nd =>
    obtain ⟨ht, htl, np, tp, vp, bp, rfl, _, htyL, hvL, hbL⟩ := hmatchE
    have htv : tag = 8#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    exact hCompCase (by rw [htv]; decide) (by rw [htv]; decide) (by rw [htv]; decide)
      (by rw [htv]; decide) (fun _ => htl) (fun _ _ _ _ _ _ h => by cases h)
      (Or.inr (Or.inr (Or.inl ⟨nm, ty, v, b, nd, np, tp, vp, bp, rfl, ht, rfl, htyL, hvL, hbL⟩)))
  | mdata md b =>
    obtain ⟨ht, _, mp, bp, rfl, hbL⟩ := hmatchE
    have htv : tag = 10#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    exact hCompCase (by rw [htv]; decide) (by rw [htv]; decide) (by rw [htv]; decide)
      (by rw [htv]; decide) (by omega) (fun _ _ _ _ _ _ h => by cases h)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨md, b, mp, bp, rfl, ht, rfl, hbL⟩))))
  | proj nm idx b =>
    obtain ⟨ht, _, sp, ip, bp, rfl, _, hidxL, hbL⟩ := hmatchE
    have htv : tag = 11#32 := by subst htagEq; apply BitVec.eq_of_toNat_eq; wnf; omega
    exact hCompCase (by rw [htv]; decide) (by rw [htv]; decide) (by rw [htv]; decide)
      (by rw [htv]; decide) (by omega)
      (fun _ _ _ _ _ _ heq hob => by
        injection heq; subst_vars; injection hob with _ h2; injection h2 with hip _; subst hip
        exact hidxL)
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨nm, idx, b, sp, ip, bp, rfl, ht, rfl, hbL⟩))))

public section

/-! ## 3. Master `lk_expr_check_structural` Total-Safety WP & `sfCanonΓL1` Lifter -/

theorem lk_expr_check_structural_safe_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInit : Γ.Has "lk_hmap_init" lkHmapInitSpec)
    (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hHasM : Γ.Has "lk_expr_has_mvar" lkExprHasMVarSpec)
    (hHasF : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hLvl : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec) :
    ∀ xs m Q, lkExprCheckStructuralSafeSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_expr_check_structural.body xs m Q (fun _ _ _ _ => False) := by
  rintro ⟨rt, e, ⟨⟩⟩ m Q ⟨⟨H, raw⟩, rest, eV, F, heLive, hm0, hQ⟩
  dsimp only at heLive
  dsimp [lk_expr_check_structural]; unfold Func.wp lk_expr_check_structural_body
  by_cases hrt0 : rt = 0#64
  · subst hrt0; have hq := hQ 15#32 m hm0; clear hQ; sym => fsteps
  obtain ⟨he0, hens, o0, objs0, tail0, ho0, hno0, hpay0, htail0, hmatch0⟩ :=
    liveExpr_extract_lt heLive
  have handE : (e &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq e).mp hens
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hF⟩ := sep_iff.mp hm0
  let R0 : Mem 64 → Prop := lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty [] ⋆ F
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆ lkHeapObjsMem H w.addrs ⋆ R0) m := by
    have t : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
    dsimp only [LkDecodeZoneData.mem, R0] at t ⊢; framecalc using t
  have hRepack : ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' w.live ⋆ lkHeapObjsMem H w.addrs ⋆ R0) m' → Q (rc, ()) m' :=
    fun rc regs' m' hm' => hQ rc m'
      (sep_mono (fun _ hx => ⟨{ w with regs := regs' }, hrl, hnd, hrc, hx⟩)
        (by dsimp only [LkDecodeZoneData.mem, R0] at hm' ⊢; framecalc using hm'))
  have hdom : ∀ p o, H p = some o → p ∈ w.addrs := fun p o ho => (w.domH p).mp ⟨o, ho⟩
  have hcs : ∀ p o, H p = some o → LkObjCsSzWf o :=
    fun p o ho => (w.objWf p o (Or.inl ho)).2.2.2.2.2.2.1
  have hmpzWf : ∀ p o mpA mpS mpD limbs lcap, H p = some o →
      o.pay = .mpz mpA mpS mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
      (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length) :=
    fun p o mpA mpS mpD limbs lcap ho hp => w.mpzWf p o mpA mpS mpD limbs lcap (Or.inl ho) hp
  obtain ⟨Fo0, hFo0⟩ := lkHeapObjsMem_focus_lt (hdom e o0 ho0) ho0
    (by framecalc using hmUnp : (lkHeapObjsMem H w.addrs ⋆ _) m)
  obtain ⟨Fh0, hFh0⟩ := lkHeapObj_hdr_sep hFo0
  have hCell0 := leanObjHdr_to_cell64 hFh0
  obtain ⟨ht0, hoth0, hcs0⟩ := hdr_toWord_fields_nat o0.hdr
  have htag0Le11 : o0.hdr.tag.toNat ≤ 11 := by
    cases eV <;> (rcases hmatch0 with ⟨ht, _⟩; omega)
  have htag0NotGt :
      (11#32 : BitVec 32).ult ((o0.hdr.toWord >>> (56 : Nat)).setWidth 32) = false := by
    rw [ht0]; simp only [BitVec.ult]; exact decide_eq_false (by wnf; omega)
  by_cases hmv0 : (o0.hdr.toWord >>> (56 : Nat)).setWidth 32 = 2#32
  · have hq := hQ 4#32 m hm0; clear hQ hRepack hm0 hFo0 hFh0 hmUnp; sym => fsteps_nogrp
  have hcs0Nat : ((16#64 : BitVec 64).toNat +
      ((((o0.hdr.toWord >>> (48 : Nat)) &&& 255#64).setWidth 32).setWidth 64 <<< (3 : Nat)).toNat) %
      2 ^ 64 ≤ ((o0.hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64).toNat := by
    rw [hoth0, hcs0]; have hW := (hcs e o0 ho0 _ _ hpay0).1
    have hsc8 : (scalarToBytes i64 eV.data).length = 8 := scalarToBytes_length i64 _
    have hlt1 := o0.hdr.other.isLt; have hlt2 := o0.hdr.csSz.isLt
    simp [hsc8] at hW; wnf; omega
  have hSave0 : True → _ := fun _ => And.intro hmUnp hFo0
  clear hmUnp hFo0 hFh0 hm0
  sym => fsteps_nogrp; ftactic =>
    have ⟨hmUnp, hFo0⟩ := hSave0 trivial; clear hSave0 hCell0
    apply wp_call_of_spec; apply hHasM; dsimp only [vals, Arg.val, lkExprHasMVarSpec]
    refine lkExprData_step_of_obj hpay0 hno0 (by omega) hFo0 ?_
    by_cases hhasM : (if lkDataHasExprMVar eV.data || lkDataHasLevelMVar eV.data then
        (1#32 : BitVec 32) else 0#32) ≠ 0#32
    · sym => fsteps_nogrp; ftactic => exact hRepack 4#32 w.regs m hmUnp
    · have hhasM0 := Classical.not_not.mp hhasM; rw [hhasM0]
      by_cases hfvTag : (o0.hdr.toWord >>> (56 : Nat)).setWidth 32 = 1#32
      · sym => fsteps_nogrp; ftactic => exact hRepack 5#32 w.regs m hmUnp
      · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHasF; dsimp only [vals, Arg.val, lkExprHasFVarSpec]
          refine lkExprData_step_of_obj hpay0 hno0 (by omega) hFo0 ?_
          by_cases hhasF : (if lkDataHasFVar eV.data then (1#32 : BitVec 32) else 0#32) ≠ 0#32
          · sym => fsteps_nogrp; ftactic => exact hRepack 5#32 w.regs m hmUnp
          · have hhasF0 := Classical.not_not.mp hhasF; rw [hhasF0]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
              refine ⟨w.regs, w.live, lkHeapObjsMem H w.addrs ⋆ R0, by framecalc using hmUnp,
                fun mraw m1 hresM => ?_⟩
              rcases hresM with ⟨rfl, _, hm1⟩ |
                  ⟨regs1, mcap, _, hmNe, _, hmLe, _, _, _, hmLt64, hmNone, hm1⟩
              · sym => fsteps_nogrp; ftactic =>
                  exact hRepack 15#32 w.regs m1 (by framecalc using hm1)
              change 32 ≤ mcap at hmLe; have hmFit : mcap ≤ 2 ^ 64 := by omega
              obtain ⟨v0, v1, v2, v3, hmHdr⟩ := region_split_hmapHdr (p := mraw) (m := m1)
                hmLe hmFit (R := MultiHeapInv rt regs1 (AllocMap.insert w.live mraw mcap) ⋆
                  lkHeapObjsMem H w.addrs ⋆ R0) (by framecalc using hm1)
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hInit; dsimp only [vals, Arg.val, lkHmapInitSpec]
                refine ⟨v0, v1, v2, v3,
                  region (mraw + 32#64) (mcap - 32) ⋆
                  MultiHeapInv rt regs1 (AllocMap.insert w.live mraw mcap) ⋆
                  lkHeapObjsMem H w.addrs ⋆ R0, by framecalc using hmHdr, fun m2 hm2 => ?_⟩
                apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
                refine ⟨regs1, AllocMap.insert w.live mraw mcap,
                  lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                  lkHeapObjsMem H w.addrs ⋆ R0, by framecalc using hm2, fun sraw m3 hresS => ?_⟩
                rcases hresS with ⟨rfl, _, hm3⟩ |
                    ⟨regs2, scap, _, hsNe, _, hsLe, _, _, _, hsLt64, hsNone, hm3⟩
                · sym => fsteps_nogrp; ftactic =>
                    have hmReg : (MultiHeapInv rt regs1 (AllocMap.insert w.live mraw mcap) ⋆
                        region mraw mcap ⋆ (lkHeapObjsMem H w.addrs ⋆ R0)) m3 := by
                      have h0 := hmapHdr_slack_to_region hmLe hmFit (by framecalc using hm3 :
                        (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                          (MultiHeapInv rt regs1 (AllocMap.insert w.live mraw mcap) ⋆
                            lkHeapObjsMem H w.addrs ⋆ R0)) m3)
                      framecalc using h0
                    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
                    refine ⟨regs1, AllocMap.insert w.live mraw mcap,
                      lkHeapObjsMem H w.addrs ⋆ R0, ?_⟩
                    rw [ite_eq_right hmNe]
                    refine ⟨mcap, AllocMap.insert_self w.live mraw mcap, hmReg,
                      fun regsF mF _ hmF => ?_⟩
                    rw [allocMap_erase_insert_self_of_none hmNone] at hmF
                    sym => fsteps_nogrp; ftactic =>
                      exact hRepack 15#32 regsF mF (by framecalc using hmF)
                change 512 ≤ scap at hsLe; have hsFit : scap ≤ 2 ^ 64 := by omega
                obtain ⟨elems0, helLen0, hmArr0⟩ := region_split_array64_lt (p := sraw) (m := m3)
                  (n := 64) (by omega) hsFit
                  (R := MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert w.live mraw mcap)
                          sraw scap) ⋆ lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                        region (mraw + 32#64) (mcap - 32) ⋆ lkHeapObjsMem H w.addrs ⋆ R0)
                  (by framecalc using hm3)
                obtain ⟨Rp0, hpair0, hclose0⟩ := array64_focus_pair_lt (base := sraw) (vs := elems0)
                  (idx := 0) (m := m3) (by omega) (by decide)
                  (R := region (sraw + BitVec.ofNat 64 (64 * 8)) (scap - 64 * 8) ⋆
                        MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert w.live mraw mcap)
                          sraw scap) ⋆ lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
                        region (mraw + 32#64) (mcap - 32) ⋆ lkHeapObjsMem H w.addrs ⋆ R0)
                  (by framecalc using hmArr0)
                simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero] at hpair0
                clear hmArr0 hm3 hm2 hm1 hmHdr hmUnp hFo0
                sym => fsteps_nogrp; ftactic =>
                  rename_i m4 hm4
                  have hmStk0 := hclose0 e 0#64 m4 (by
                    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero]
                    framecalc using hm4)
                  clear hpair0 hclose0 hm4
                  let elemsInit := (elems0.set 0 e).set 1 0#64
                  have hmMatch0 : ExprStkMatches H elemsInit [(eV, false)] := by
                    have h0 : ExprStkMatches H elems0 [] := ⟨by simp, fun _ hk => by cases hk⟩
                    simpa [elemsInit] using
                      exprStkMatches_push (isPost := false) h0 (by simp [helLen0]) heLive rfl
                  let sVisInit : LkLeafHmap (AllocMap.insert (AllocMap.insert w.live mraw mcap)
                      sraw scap) := LkLeafHmap.empty _
                  rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩
                  dsimp only [Blocks.get] at hJbrk
                  refine wp_while_record_mem (ts := [i64, i64, i64, i32])
                    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × List (LkExpr × Bool))
                    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
                    (fun st => if st.2.2.2.1 ≠ 0#32 then 0 else 1 + exprStkWeight st.2.2.2.2)
                    (StructSafeInv rt mraw mcap H w.addrs w.live R0)
                    (fun _L hL => hL (32#64, sraw, 1#64, 0#32, [(eV, false)]) m4
                      ⟨regs2, scap, elemsInit, sVisInit, hsNe, hsNone, by decide, by decide,
                       by change 32 * 16 ≤ scap; omega, hsFit, by simp [elemsInit, helLen0],
                       by simp, by simp, hmMatch0, by
                         have hlenE : elemsInit.length * 8 = 512 := by simp [elemsInit, helLen0]
                         have h64 : 64 * 8 = 512 := rfl; rw [hlenE]; rw [h64] at hmStk0
                         have hsm : sVisInit.mem mraw = lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 := by
                           funext mx
                           simp [sVisInit, LkLeafHmap.mem, LkLeafHmap.empty, lkSlot24BufFoot,
                             sep_emp]
                         have hsl : sVisInit.live =
                             AllocMap.insert (AllocMap.insert w.live mraw mcap)
                             sraw scap := rfl
                         rw [hsm, hsl]; dsimp only [elemsInit]; framecalc using hmStk0⟩)
                    fun _L ⟨cap, stk, top, err, g⟩ mL
                      ⟨regs, scapL, elems, sVis, hstkNe, hstkNone, hcapLo, hcapHi,
                       hcapSc, hscapFit, helLen, htopEq, hgleCap, hmatch, hmL⟩ ih => ?_
                  dsimp only [Blocks.get]
                  by_cases hExit : top = 0#64 ∨ err ≠ 0#32
                  · have hExitWp := lkStruct_cleanup_wp (err := err) (Q := Q) hDestroy hFree
                      hmNe hmNone hmLe hmFit hstkNe hstkNone hcapSc hscapFit helLen hmL
                      (hRepack err)
                    rcases hExit with rfl | hne
                    · sym => fsteps_nogrp; ftactic => exact hExitWp
                    · by_cases ht0 : top = 0#64
                      · subst ht0; sym => fsteps_nogrp; ftactic => exact hExitWp
                      · have htp : 0 < top.toNat :=
                          Nat.pos_of_ne_zero fun h => ht0 (BitVec.eq_of_toNat_eq h)
                        have hult : BitVec.ult 0#64 top = true := by simp [BitVec.ult, htp]
                        sym => fsteps_nogrp; ftactic => exact hExitWp
                  · have htopNe : top ≠ 0#64 := fun h => hExit (Or.inl h)
                    have herr0 : err = 0#32 := Classical.not_not.mp fun h => hExit (Or.inr h)
                    subst herr0
                    have hgNe : g ≠ [] := fun h =>
                      htopNe (BitVec.eq_of_toNat_eq (by rw [h] at htopEq; simpa using htopEq))
                    obtain ⟨gInit, curE, isPost, hgEq, hgInitLen, hmatchInit, hcurLive, hpostOk,
                      hwtEq⟩ := exprStkMatches_pop hgNe hmatch
                    have htopPos : 0 < top.toNat := by
                      have : 0 < g.length := by rw [hgEq]; simp
                      omega
                    have hult : BitVec.ult 0#64 top = true := by simp [BitVec.ult, htopPos]
                    have htop1 : (top - 1#64).toNat = gInit.length := by
                      rw [BitVec.toNat_sub_of_le
                        (by rw [BitVec.le_def]; change 1 ≤ top.toNat; omega)]
                      change top.toNat - 1 = gInit.length; omega
                    have hltPair : gInit.length * 2 + 1 < elems.length := by omega
                    obtain ⟨Rpop, hpopPair, _⟩ :=
                      array64_focus_pair_lt (idx := gInit.length) hltPair
                      (by omega) (by framecalc using hmL : (array64 stk elems ⋆ _) mL)
                    have hcurAt : elems[gInit.length * 2]'(by omega) =
                        elems.getD (gInit.length * 2) 0#64 := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                    have hpostAt : elems[gInit.length * 2 + 1]'hltPair =
                        elems.getD (gInit.length * 2 + 1) 0#64 := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltPair]; rfl
                    rw [hcurAt, hpostAt] at hpopPair
                    generalize hcurEqG :
                      elems.getD (gInit.length * 2) 0#64 = cur at hpopPair hcurLive
                    generalize hpostEqG :
                      elems.getD (gInit.length * 2 + 1) 0#64 = post at hpopPair hpostOk
                    rw [← htop1, ← bv64_shl1_mul8_eq (top - 1#64) (by omega),
                        ← bv64_shl1_add1_mul8_eq (top - 1#64) (by omega)] at hpopPair
                    have hFailJ := fun (errR : BitVec 32) (regsE : List RegionEntry) (scapE : Nat)
                        (capE stkE : BitVec 64) (elemsE : List (BitVec 64))
                        (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert w.live mraw mcap)
                          stkE scapE)) (mE : Mem 64)
                        (h1 : stkE ≠ 0#64) (h2 : AllocMap.insert w.live mraw mcap stkE = none)
                        (_h3 : capE.toNat ≤ 0x01000000) (h4 : capE.toNat * 16 ≤ scapE)
                        (h5 : scapE ≤ 2 ^ 64) (h6 : elemsE.length = capE.toNat * 2)
                        (hmE : (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
                          region (mraw + 32#64) (mcap - 32) ⋆
                          array64 stkE elemsE ⋆ region (stkE + BitVec.ofNat 64 (elemsE.length * 8))
                            (scapE - elemsE.length * 8) ⋆ lkHeapObjsMem H w.addrs ⋆ R0) mE) =>
                      hJbrk (capE, stkE, top - 1#64, errR, ()) mE
                        (lkStruct_cleanup_wp (err := errR) (Q := Q) hDestroy hFree hmNe hmNone
                          hmLe hmFit h1 h2 h4 h5 h6 hmE (hRepack errR))
                    have hSaveL : True → _ := fun _ => hmL; clear hmL
                    sym => fsteps_nogrp; ftactic =>
                      have hmL := hSaveL trivial; clear hSaveL hpopPair
                      rintro ⟨_Jcont, ⟨⟩⟩ ⟨hJcont, _⟩
                      have hContPop := fun (regsC : List RegionEntry)
                          (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert w.live mraw mcap)
                            stk scapL)) (mC : Mem 64)
                          (hmC : (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆
                            region (mraw + 32#64) (mcap - 32) ⋆
                            array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                              (scapL - elems.length * 8) ⋆ lkHeapObjsMem H w.addrs ⋆ R0) mC) =>
                        ih (cap, stk, top - 1#64, 0#32, gInit) mC
                          (by simp only [not_true_eq_false, ↓reduceIte, hwtEq]
                              cases isPost <;> simp [lkDfsFrameWeight] <;>
                                have := lkExprWeight_pos curE <;> omega)
                          ⟨regsC, scapL, elems, sVisC, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc,
                           hscapFit, helLen, htop1, by omega, hmatchInit, hmC⟩
                      cases isPost with
                      | false =>
                        subst hpostOk
                        obtain ⟨hcur0, hcurns, o, objs, tail, ho, hno, hpay, htailLe, hmatchE⟩ :=
                          liveExpr_extract_lt hcurLive
                        have hcurAnd : (cur &&& 1#64) = 0#64 :=
                          (isTaggedScalar_false_iff_and1_eq cur).mp hcurns
                        sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                          refine lkLeafHmap_get_or_step
                            (R := MultiHeapInv rt regs sVis.live ⋆
                                  region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
                                  region (stk + BitVec.ofNat 64 (elems.length * 8))
                                    (scapL - elems.length * 8) ⋆ lkHeapObjsMem H w.addrs ⋆ R0)
                            (by framecalc using hmL) fun cv => ?_
                          by_cases hcv : cv ≠ 0#64
                          · by_cases hcvG : (cv >>> (62 : Nat)) ≠ 0#64
                            · sym => fsteps_nogrp; ftactic =>
                                exact lkStruct_cleanup_wp (err := 13#32) (Q := Q) hDestroy hFree
                                  hmNe hmNone hmLe hmFit hstkNe hstkNone hcapSc hscapFit helLen hmL
                                  (hRepack 13#32)
                            · have hcvG0 := Classical.not_not.mp hcvG
                              sym => fsteps_nogrp; ftactic => exact hContPop regs sVis mL hmL
                          · have hcv0 : cv = 0#64 := Classical.not_not.mp hcv; subst hcv0
                            obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
                              (by framecalc using hmL : (lkHeapObjsMem H w.addrs ⋆ _) mL)
                            obtain ⟨Fhdr, hFhdr⟩ := lkHeapObj_hdr_sep hFo
                            have hCellHdr := leanObjHdr_to_cell64 hFhdr
                            obtain ⟨hfTag, hfOth, hfCs⟩ := hdr_toWord_fields_nat o.hdr
                            have hSaveObj : True → _ := fun _ => And.intro hmL hFo
                            clear hmL hFo hFhdr
                            by_cases hmvC : o.hdr.tag.toNat = 2
                            · have ht2' : o.hdr.tag.setWidth 32 = 2#32 := by
                                apply BitVec.eq_of_toNat_eq; wnf; omega
                              rw [ht2'] at hfTag
                              sym => fsteps_nogrp; ftactic =>
                                have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                                exact lkStruct_cleanup_wp (err := 4#32) (Q := Q) hDestroy hFree
                                  hmNe hmNone hmLe hmFit hstkNe hstkNone hcapSc hscapFit helLen hmL
                                  (hRepack 4#32)
                            · by_cases hfvC : o.hdr.tag.toNat = 1
                              · have ht1' : o.hdr.tag.setWidth 32 = 1#32 := by
                                  apply BitVec.eq_of_toNat_eq; wnf; omega
                                rw [ht1'] at hfTag
                                sym => fsteps_nogrp; ftactic =>
                                  have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                                  exact lkStruct_cleanup_wp (err := 5#32) (Q := Q) hDestroy hFree
                                    hmNe hmNone hmLe hmFit hstkNe hstkNone hcapSc hscapFit
                                    helLen hmL (hRepack 5#32)
                              · have hNe2 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 2#32 := by
                                  rw [hfTag]; intro heq
                                  have := congrArg BitVec.toNat heq; wnf at this; omega
                                have hNe1 : (o.hdr.toWord >>> (56 : Nat)).setWidth 32 ≠ 1#32 := by
                                  rw [hfTag]; intro heq
                                  have := congrArg BitVec.toNat heq; wnf at this; omega
                                sym => fsteps_nogrp; ftactic =>
                                  have ⟨hmL, _⟩ := hSaveObj trivial; clear hSaveObj hCellHdr
                                  rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩; dsimp only
                                  exact lkStruct_tag_split_wp hRealloc hGetOr hIns hGet hData
                                    hLvl hrt0 hmNe hdom hcs hmpzWf hstkNe hstkNone hcapLo hcapHi
                                    hcapSc hscapFit helLen htop1 (by omega) hmatchInit hcurLive ho
                                    hno hfOth hfCs hpay hfTag hfvC hmvC hmL hFailJ
                                    (fun rC sC mC hmC => hJtag _ mC (hJcont _ mC
                                      (hContPop rC sC mC hmC)))
                                    (fun capP stkP topP gNew mN hlt hInvN =>
                                      hJtag _ mN (hJcont _ mN
                                        (ih (capP, stkP, topP, 0#32, gNew) mN
                                          (by simp only [not_true_eq_false, ↓reduceIte, hwtEq]
                                              omega)
                                          hInvN)))
                      | true =>
                        obtain ⟨hpost1, hcomp⟩ := hpostOk; subst hpost1
                        sym => fsteps_nogrp; ftactic =>
                          fsplit_wp (lkStruct_post_true_wp hGetOr hIns hTag hGet hData hdom
                            hcurLive hcomp hmL
                            (fun er rE sE mE hmE => hFailJ er rE scapL cap stk elems sE mE
                              hstkNe hstkNone hcapHi hcapSc hscapFit helLen hmE)
                            (fun rC sC mC hmC => hJcont _ mC (hContPop rC sC mC hmC)))

private theorem sf_expr_check_struct_sub_lt : List.Sublist
    ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
      lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
      lk_level_check_with_vis] ++ [lk_expr_check_structural]) lkSfRtCoreEnv_fns := by
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free" || f.name == "c0_mheap_realloc") rfl
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get, lk_expr_data] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_obj_tag" || f.name == "lk_ctor_get" || f.name == "lk_expr_data") rfl
  have hLv : List.Sublist [lk_list_head, lk_list_tail] lkLevel_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_list_head" || f.name == "lk_list_tail") rfl
  have hEx : List.Sublist [lk_expr_has_fvar, lk_expr_has_mvar] lkExpr_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_expr_has_fvar" || f.name == "lk_expr_has_mvar") rfl
  have hHm : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_hmap_init" || f.name == "lk_hmap_destroy" ||
      f.name == "lk_hmap_get_or" || f.name == "lk_hmap_insert") rfl
  have hCore : List.Sublist
      [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get, lk_expr_data,
       lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
       lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert] lkCoreFullMod.fns := by
    have h := lkCore_sub_of_parts hMh hObj (List.nil_sublist _) hLv hEx hHm (List.nil_sublist _)
    simpa only [List.nil_append, List.append_nil, List.cons_append] using h
  have hRt : List.Sublist [lk_level_check_with_vis, lk_expr_check_structural]
      lkSfEnvLocalRt_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_level_check_with_vis" || f.name == "lk_expr_check_structural") rfl
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    lkCoreEnvRt_sub_rtCoreEnv_lt hCore hRt

private theorem sf_expr_check_struct_live_lt :
    (([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
      lk_level_check_with_vis] ++ [lk_expr_check_structural]).map Fn.name).all
      FullWpEmbed.sfIsLiveName =
    true := by t_kernel_rfl

private theorem sf_expr_check_struct_calls_lt :
    Module.checkFnsCallsOk []
      ([c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
        lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
        lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert,
        lk_level_check_with_vis].map Fn.sig) [] [lk_expr_check_structural] = true := by
  t_kernel_rfl

private theorem sf_expr_check_struct_noind_lt :
    fnNoCallInd lk_expr_check_structural = true := by t_kernel_rfl

/-- Lifts real compiled `lk_expr_check_structural` (`lkExprCheckStructuralSafeSpec`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`)! -/
theorem sfCanonΓL1_has_expr_check_structural_safe (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_check_structural" lkExprCheckStructuralSafeSpec := by
  refine sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
      lk_expr_data, lk_list_head, lk_list_tail, lk_expr_has_fvar, lk_expr_has_mvar,
      lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert, lk_level_check_with_vis])
    (f := lk_expr_check_structural) sf_expr_check_struct_sub_lt
    sf_expr_check_struct_live_lt lk_expr_check_structural_wf
    sf_expr_check_struct_calls_lt sf_expr_check_struct_noind_lt
    lkExprCheckStructuralSafeSpec_xfree ?_
  intro xs m Q hs
  exact lk_expr_check_structural_safe_wp _ (sfCanonΓL1_has_mheap_malloc ro hnd)
    (sfCanonΓL1_has_mheap_realloc ro hnd) (sfCanonΓL1_has_mheap_free ro hnd)
    (sfCanonΓL1_has_hmap_init ro hnd) (sfCanonΓL1_has_hmap_destroy ro hnd)
    (sfCanonΓL1_has_hmap_get_or ro hnd) (sfCanonΓL1_has_hmap_insert_sem ro hnd)
    (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
    (sfCanonΓL1_has_expr_data ro hnd) (sfCanonΓL1_has_expr_has_mvar ro hnd)
    (sfCanonΓL1_has_expr_has_fvar ro hnd) (sfCanonΓL1_has_level_check_with_vis_safe ro hnd)
    xs m Q hs

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lk_expr_check_structural_safe_wp
#assert_std3 sfCanonΓL1_has_expr_check_structural_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStruct
