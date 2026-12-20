/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructBase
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
# Leaf-Branch WPs (`bvar`, `lit`, `sort`, `const`) for `lk_expr_check_structural`
(`SingleFile/UnivAddDeclLeafTotalSafeStructLeaf`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E6 shard:

1. **Sub-AST Extractors for `lk_expr_check_structural_body`:**
   - `stIterExpr`, `stPostTrueExpr`, `stTagSplitExpr`, `stBvarExpr`, `stLitExpr`, `stSortExpr`,
     `stConstExpr`, `stCompExpr`.
2. **All 4 Non-Compound `post = 0` Branch WPs (each `<= 160` LOC, zero heartbeat pressure!):**
   - `lkStruct_bvar_wp` (`tag = 0`, checks scalar index, `lk_expr_data`, `lk_hmap_insert`),
   - `lkStruct_lit_wp` (`tag = 9`, checks `natVal` scalar/`mpz` via `w.mpzWf` and `strVal` via
     `lkString_fields_sep`, `lk_expr_data`, `lk_hmap_insert`),
   - `lkStruct_sort_wp` (`tag = 3`, calls `lkLevelCheckWithVisSafeSpec`, `lk_hmap_get_or`,
     `lk_expr_data`, `lk_hmap_insert`),
   - `lkStruct_const_wp` (`tag = 4`, Floyd cycle-check loop over `LiveLevelListIn` with
     `usV.length ≤ slowV.length` calling `lkLevelCheckWithVisSafeSpec`, `lk_expr_data`,
     `lk_hmap_insert`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructLeaf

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
open UnivAddDeclLeafTotalSafeStructBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclLeafTotalSafeStructLeaf leaked arch imports: {arch.toList}"

public section

/-! ## 1. Sub-AST Projectors for `lk_expr_check_structural_body` (`c0_subexpr`) -/

c0_subexpr stLoop from lk_expr_check_structural_body at
  [after_call "lk_hmap_init", after_call "c0_mheap_malloc", to_jnz, jnzF, to_group, entry, body 0]
c0_subexpr stIter from stLoop at [to_jnz, jnzT, to_jnz, jnzT, to_group, entry]
c0_subexpr stPostTrue from stIter at [to_jnz, jnzF]
c0_subexpr stTagSplit from stIter at
  [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, after_call "lk_hmap_get_or", to_jnz, jnzF,
   to_load, loadSkip, to_jnz, jnzF, to_jnz, jnzF, to_group, entry]
c0_subexpr stBvar from stTagSplit at [to_jnz, jnzT]
c0_subexpr stLit from stTagSplit at [to_jnz, jnzF, entry, to_jnz, jnzT]
c0_subexpr stSort from stTagSplit at [to_jnz, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzT]
c0_subexpr stConst from stTagSplit at
  [to_jnz, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzT]
c0_subexpr stCompBody from stTagSplit at
  [to_jnz, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzF, entry, to_jnz, jnzF, body 0]

/-! ## 2. `bvar` (`tag = 0`) & `lit` (`tag = 9`) Branch WPs -/

/-- Shared MPZ validity-check helper (`lit` natVal & `proj` index): checks `*(u64*)p`,
`mp_size`, `mp_alloc`, `mp_d`, `mp_d[mp_size - 1]`, and `mp_d[0]` safely using `w.mpzWf`! -/
theorem lkMpz_limbs_focus {H : LkHeapMap} {addrs : List (BitVec 64)} {p mpD : BitVec 64}
    {o : LkHeapObj} {mpAlloc mpSize : BitVec 32} {limbs : List (BitVec 64)} {lcap : Nat}
    {F0 : Mem 64 → Prop} {m : Mem 64}
    (ho : H p = some o) (hdom : ∀ q obj, H q = some obj → q ∈ addrs)
    (hpay : o.pay = .mpz mpAlloc mpSize mpD limbs lcap)
    (hmpz : mpD ≠ 0#64 → mpSize.toNat = limbs.length ∧ 0 < limbs.length)
    (hm : (lkHeapObjsMem H addrs ⋆ F0) m) :
    ∃ F' : Mem 64 → Prop,
      (cell64 p o.hdr.toWord ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
       cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD ⋆ F') m ∧
      (mpD ≠ 0#64 →
        ∃ (vLast v0 : BitVec 64) (Fl F0' : Mem 64 → Prop),
          (cell64 (mpD + BitVec.ofNat 64 ((mpSize.toNat - 1) * 8)) vLast ⋆ Fl) m ∧
          (cell64 mpD v0 ⋆ F0') m) := by
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom p o ho) ho hm
  obtain ⟨F1, hF1⟩ := lkMpz_fields_sep hpay hFo
  refine ⟨(if mpD = 0#64 then emp else array64 mpD limbs) ⋆ F1, by framecalc using hF1,
    fun hne => ?_⟩
  rw [ite_eq_right hne] at hF1
  obtain ⟨hszEq, hpos⟩ := hmpz hne
  have hmArr : (array64 mpD limbs ⋆
      (cell64 p o.hdr.toWord ⋆ cell (t := i32) (p + 8#64) mpAlloc ⋆
       cell (t := i32) (p + 12#64) mpSize ⋆ cell64 (p + 16#64) mpD ⋆ F1)) m := by
    framecalc using hF1
  obtain ⟨Fl, hLast, _⟩ := array64_focus_lt (k := limbs.length - 1) (by omega) hmArr
  obtain ⟨F0', hFirst, _⟩ := array64_focus_lt (k := 0) hpos hmArr
  simp only [Nat.zero_mul, BitVec.add_zero] at hFirst
  have haddr : mpD + BitVec.ofNat 64 ((limbs.length - 1) * 8) =
      mpD + BitVec.ofNat 64 ((mpSize.toNat - 1) * 8) := by rw [hszEq]
  rw [haddr] at hLast
  exact ⟨limbs[limbs.length - 1]'(by omega), limbs[0]'hpos, Fl, F0', hLast, hFirst⟩

/-- Helper A1 (`tag = 0` `Expr.bvar`). -/
theorem lkStruct_bvar_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur csSz ip : BitVec 64} {nobjs : BitVec 32} {idxN : Nat}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs)
    (ho : H cur = some o) (hno : o.hdr.other.toNat = ([ip] : List (BitVec 64)).length)
    (hnoEq : nobjs = 1#32) (hcsGe : 24 ≤ csSz.toNat)
    (hpay : o.pay = .ctor [ip] (scalarToBytes i64 (LkExpr.bvar idxN).data))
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
      Jtag (cap, stk, top1, 0#32, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (stBvar rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs (Jtag, ())) mL := by
  subst hnoEq
  have hcsOk : csSz.ult 24#64 = false := by simp [BitVec.ult]; omega
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo ?_
    have hget0 : ([ip] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = ip := rfl
    rw [hget0]
    by_cases hsc : (ip &&& 1#64) = 0#64
    · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
    · by_cases hbig : (0xFFFFF#64 : BitVec 64).ule (ip >>> (1 : Nat)) = true
      · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
      · have hlt : (0xFFFFF#64 : BitVec 64).ule (ip >>> (1 : Nat)) = false :=
          Bool.eq_false_iff.mpr hbig
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
          refine lkExprData_step_of_obj (tail := []) (by simpa using hpay) hno (by decide) hFo ?_
          by_cases hfl : (((LkExpr.bvar idxN).data >>> (40 : Nat)) &&& 15#64) ≠ 0#64
          · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
          · have hfl0 := Classical.not_not.mp hfl
            by_cases hbvr : ((LkExpr.bvar idxN).data >>> (44 : Nat)) ≠ (ip >>> (1 : Nat)) + 1#64
            · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
            · have hbvr0 := Classical.not_not.mp hbvr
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

/-- Helper A2 (`tag = 9` `Expr.lit`: `natVal` scalar/`mpz` AND `strVal` string!). -/
theorem lkStruct_lit_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur csSz lp : BitVec 64} {nobjs : BitVec 32} {litV : LkLiteral}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hdom : ∀ p o, H p = some o → p ∈ addrs) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hmpzWf : ∀ p o mpA mpS mpD limbs lcap, H p = some o →
      o.pay = .mpz mpA mpS mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
      (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length))
    (ho : H cur = some o) (hno : o.hdr.other.toNat = ([lp] : List (BitVec 64)).length)
    (hnoEq : nobjs = 1#32) (hcsGe : 24 ≤ csSz.toNat)
    (hpay : o.pay = .ctor [lp] (scalarToBytes i64 (LkExpr.lit litV).data))
    (hlitLive : LiveLitIn H lp litV)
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
      Jtag (cap, stk, top1, 0#32, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (stLit rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs (Jtag, ())) mL := by
  subst hnoEq
  have hcsOk : csSz.ult 24#64 = false := by simp [BitVec.ult]; omega
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  obtain ⟨hlp0, hlpns, ol, vp, hol, hnol, hpayl, hmatchL⟩ := liveLit_extract_lt hlitLive
  have hlpAnd : (lp &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq lp).mp hlpns
  obtain ⟨Fol, hFol⟩ := lkHeapObjsMem_focus_lt (hdom lp ol hol) hol
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  obtain ⟨Fhdrl, hFhdrl⟩ := lkHeapObj_hdr_sep hFol
  have hCellHdrL := leanObjHdr_to_cell64 hFhdrl
  obtain ⟨hlTag, hlOth, hlCs⟩ := hdr_toWord_fields_nat ol.hdr
  have hlo1 : ol.hdr.other.setWidth 32 = 1#32 := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  have hlcsW := (hcs lp ol hol _ _ hpayl).1
  have hlcsOk : (((ol.hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64).ult 16#64) = false := by
    rw [hlCs]; have := ol.hdr.csSz.isLt; simp [BitVec.ult]; simp at hlcsW; omega
  rw [hlo1] at hlOth
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo ?_
    have hget0 : ([lp] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = lp := rfl
    rw [hget0]
    have hSave : True → _ := fun _ => And.intro hmL (And.intro hFo hFol)
    clear hmL hFo hFol hFhdrl
    have hltag01 : ol.hdr.tag.setWidth 32 = 0#32 ∨ ol.hdr.tag.setWidth 32 = 1#32 := by
      cases litV with
      | natVal _ => exact Or.inl (by apply BitVec.eq_of_toNat_eq; have := hmatchL.1; wnf; omega)
      | strVal _ => exact Or.inr (by apply BitVec.eq_of_toNat_eq; have := hmatchL.1; wnf; omega)
    have hltagLe1 :
        (1#32 : BitVec 32).ult ((ol.hdr.toWord >>> (56 : Nat)).setWidth 32) = false := by
      rw [hlTag]; rcases hltag01 with h | h <;> (rw [h]; decide)
    sym => fsteps_nogrp; ftactic =>
      have ⟨hmL, hFo, hFol⟩ := hSave trivial; clear hSave hCellHdrL
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpayl hFol ?_
      have hgetL0 : ([vp] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = vp := rfl
      rw [hgetL0]
      -- Join after checking `ltag == 0` (natVal) vs `ltag == 1` (strVal)!
      refine wp_join_group (fun p mJ => p.1 = 0#32 ∧ mJ = mL) ?_ ?_
      · rintro _ ⟨errL, ⟨⟩⟩ mJ ⟨rfl, hmJ⟩; subst mJ
        apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
        refine lkExprData_step_of_obj (tail := []) (by simpa using hpay) hno (by decide) hFo ?_
        by_cases hfl : (((LkExpr.lit litV).data >>> (40 : Nat)) &&& 15#64) ≠ 0#64
        · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
        · have hfl0 := Classical.not_not.mp hfl
          by_cases hbvr : ((LkExpr.lit litV).data >>> (44 : Nat)) ≠ 0#64
          · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
          · have hbvr0 := Classical.not_not.mp hbvr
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
      · intro Jlit hJlit
        dsimp only
        cases litV with
        | natVal n =>
          obtain ⟨hlt0, hnat⟩ := hmatchL
          have ht0 : ol.hdr.tag.setWidth 32 = 0#32 := by apply BitVec.eq_of_toNat_eq; wnf; omega
          rw [ht0] at hlTag
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p mN => p.1 = 0#32 ∧ mN = mL) ?_ ?_
          · rintro _ ⟨_, ⟨⟩⟩ mN ⟨rfl, hmN⟩; subst mN
            sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
          · intro _Jn _hJn
            dsimp only
            by_cases hsc : isTaggedScalar vp = true
            · have hand : (vp &&& 1#64) ≠ 0#64 := (isTaggedScalar_iff_and1_ne vp).mp hsc
              clear hIns hGet hData hdom hcs hmpzWf ho hno hpay hlitLive hDone hmL hFo hFol
              sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
            · have hns : isTaggedScalar vp = false := Bool.eq_false_iff.mpr hsc
              have hand0 : (vp &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq vp).mp hns
              obtain ⟨om, mpA, mpS, mpD, limbs, lcap, hom, htm, hpaym⟩ :=
                liveMpz_extract_lt hnat hns
              have hmpzInfo := hmpzWf vp om mpA mpS mpD limbs lcap hom hpaym
              by_cases hvp0 : vp = 0#64
              · subst hvp0; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
              · obtain ⟨Fm, hFm, hLimbs⟩ := lkMpz_limbs_focus hom hdom hpaym hmpzInfo.2.2
                  (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
                obtain ⟨hmTag, hmOth, _⟩ := hdr_toWord_fields_nat om.hdr
                have htm250 : om.hdr.tag.setWidth 32 = 250#32 := by
                  apply BitVec.eq_of_toNat_eq; unfold lkTagMpz at htm; wnf; omega
                rw [htm250] at hmTag
                have hSaveM : True → _ := fun _ => hmL
                clear hmL hFo hFol hIns hGet hData hdom hcs hmpzWf ho hno hpay hlitLive hDone
                  hlp0 hlpns hol hnol hpayl hlpAnd hlTag hlOth hlCs hlo1 hlcsW hlcsOk hltag01
                  hltagLe1 hnat hlt0 hcsGe hcsOk ht0 hsc hns hom htm hpaym
                have hmOth64 : ((om.hdr.toWord >>> (48 : Nat)) &&& 255#64) =
                    om.hdr.other.setWidth 64 := by
                  unfold LeanObjHdr.toWord; apply BitVec.eq_of_toNat_eq; wnf; omega
                by_cases hmo0 : om.hdr.other ≠ 0#8
                · have hmoNe : ((om.hdr.toWord >>> (48 : Nat)) &&& 255#64) ≠ 0#64 := by
                    rw [hmOth64]; intro h; apply hmo0; apply BitVec.eq_of_toNat_eq
                    have h1 := congrArg BitVec.toNat h
                    rw [BitVec.toNat_setWidth,
                      Nat.mod_eq_of_lt (by have := om.hdr.other.isLt; omega)] at h1
                    exact h1
                  sym => fsteps_nogrp; ftactic =>
                    have hmL := hSaveM trivial; clear hSaveM hFm
                    exact hFail 13#32 regs sVis mL hmL
                · have hmoEq : ((om.hdr.toWord >>> (48 : Nat)) &&& 255#64) = 0#64 := by
                    rw [hmOth64, Classical.not_not.mp hmo0]; rfl
                  by_cases h1 : mpS.sle 0#32 = true
                  · sym => fsteps_nogrp; ftactic =>
                      have hmL := hSaveM trivial; clear hSaveM hFm
                      exact hFail 13#32 regs sVis mL hmL
                  · have h1f : mpS.sle 0#32 = false := Bool.eq_false_iff.mpr h1
                    by_cases h2 : (0x0FFFFFFF#32 : BitVec 32).slt mpS = true
                    · sym => fsteps_nogrp; ftactic =>
                        have hmL := hSaveM trivial; clear hSaveM hFm
                        exact hFail 13#32 regs sVis mL hmL
                    · have h2f : (0x0FFFFFFF#32 : BitVec 32).slt mpS = false :=
                        Bool.eq_false_iff.mpr h2
                      by_cases h3 : mpA.slt mpS = true
                      · sym => fsteps_nogrp; ftactic =>
                          have hmL := hSaveM trivial; clear hSaveM hFm
                          exact hFail 13#32 regs sVis mL hmL
                      · have h3f : mpA.slt mpS = false := Bool.eq_false_iff.mpr h3
                        by_cases hmpD0 : mpD = 0#64
                        · subst hmpD0; sym => fsteps_nogrp; ftactic =>
                            have hmL := hSaveM trivial; clear hSaveM hFm
                            exact hFail 13#32 regs sVis mL hmL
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
                              exact hFail 13#32 regs sVis mL hmL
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
                                      exact hFail 13#32 regs sVis mL hmL
                              · have hv0Gt : vLast.ule 0x7FFFFFFFFFFFFFFF#64 = false :=
                                  Bool.eq_false_iff.mpr hv0Le
                                sym => fsteps_nogrp; ftactic =>
                                  refine ⟨vLast, loadVal_cell64 hFirstZ, ?_⟩
                                  sym => fsteps_nogrp; ftactic =>
                                    refine ⟨vLast, loadVal_cell64 hFirst0, ?_⟩
                                    sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
                            · sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
        | strVal bs =>
          obtain ⟨hlt1, hstr⟩ := hmatchL
          have ht1 : ol.hdr.tag.setWidth 32 = 1#32 := by apply BitVec.eq_of_toNat_eq; wnf; omega
          rw [ht1] at hlTag
          obtain ⟨hvp0, hvpns, hbsFit, os, sz, arrCap, ulen, hos, hts, hpays, hszEq⟩ :=
            liveString_extract_lt hstr
          have hvpAnd : (vp &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq vp).mp hvpns
          obtain ⟨Fos, hFos⟩ := lkHeapObjsMem_focus_lt (hdom vp os hos) hos
            (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
          obtain ⟨Fs, hFs⟩ := lkString_fields_sep hpays hszEq (by omega) hFos
          obtain ⟨hsTag, hsOth, _⟩ := hdr_toWord_fields_nat os.hdr
          have hts249 : os.hdr.tag.setWidth 32 = 249#32 := by
            apply BitVec.eq_of_toNat_eq; unfold lkTagString at hts; wnf; omega
          rw [hts249] at hsTag
          have hSaveS : True → _ := fun _ => hmL
          clear hmL hFo hFol hFos hIns hGet hData hdom hcs hmpzWf ho hno hpay hlitLive hDone
            hlp0 hlpns hol hnol hpayl hlpAnd hlOth hlCs hlo1 hlcsW hlcsOk hltag01 hltagLe1
            hstr hlt1 hcsGe hcsOk ht1 hvpns hos hts hpays
          have hsOth64 : ((os.hdr.toWord >>> (48 : Nat)) &&& 255#64) =
              os.hdr.other.setWidth 64 := by
            unfold LeanObjHdr.toWord; apply BitVec.eq_of_toNat_eq; wnf; omega
          by_cases hso0 : os.hdr.other ≠ 0#8
          · have hsoNe : ((os.hdr.toWord >>> (48 : Nat)) &&& 255#64) ≠ 0#64 := by
              rw [hsOth64]; intro h; apply hso0; apply BitVec.eq_of_toNat_eq
              have h1 := congrArg BitVec.toNat h
              rw [BitVec.toNat_setWidth,
                Nat.mod_eq_of_lt (by have := os.hdr.other.isLt; omega)] at h1
              exact h1
            sym => fsteps_nogrp; ftactic =>
              have hmL := hSaveS trivial; clear hSaveS hFs
              exact hFail 13#32 regs sVis mL hmL
          · have hsoEq : ((os.hdr.toWord >>> (48 : Nat)) &&& 255#64) = 0#64 := by
              rw [hsOth64, Classical.not_not.mp hso0]; rfl
            let szBv := BitVec.ofNat 64 sz
            let capBv := BitVec.ofNat 64 arrCap
            let ulenBv := BitVec.ofNat 64 ulen
            by_cases h1 : szBv = 0#64
            · sym => fsteps_nogrp; ftactic =>
                have hmL := hSaveS trivial; clear hSaveS hFs
                exact hFail 13#32 regs sVis mL hmL
            · by_cases h2 : capBv.ult szBv = true
              · sym => fsteps_nogrp; ftactic =>
                  have hmL := hSaveS trivial; clear hSaveS hFs
                  exact hFail 13#32 regs sVis mL hmL
              · have h2f : capBv.ult szBv = false := Bool.eq_false_iff.mpr h2
                by_cases h3 : (0x10000000#64 : BitVec 64).ult capBv = true
                · sym => fsteps_nogrp; ftactic =>
                    have hmL := hSaveS trivial; clear hSaveS hFs
                    exact hFail 13#32 regs sVis mL hmL
                · have h3f : (0x10000000#64 : BitVec 64).ult capBv = false :=
                    Bool.eq_false_iff.mpr h3
                  by_cases h4 : szBv.ule ulenBv = true
                  · sym => fsteps_nogrp; ftactic =>
                      have hmL := hSaveS trivial; clear hSaveS hFs
                      exact hFail 13#32 regs sVis mL hmL
                  · have h4f : szBv.ule ulenBv = false := Bool.eq_false_iff.mpr h4
                    have hnulAddr : vp + 32#64 + szBv - 1#64 =
                        vp + 32#64 + BitVec.ofNat 64 bs.length := by
                      have hsub : szBv - 1#64 = BitVec.ofNat 64 bs.length := by
                        apply BitVec.eq_of_toNat_eq; dsimp only [szBv]; wnf; omega
                      rw [← hsub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
                    rw [← hnulAddr] at hFs
                    sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩

/-! ## 3. `sort` (`tag = 3`) & `const` (`tag = 4`) Branch WPs -/

/-- Helper B1 (`tag = 3` `Expr.sort`: calls `lk_level_check_with_vis`!). -/
theorem lkStruct_sort_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur csSz up : BitVec 64} {nobjs : BitVec 32} {uV : LkLevel}
    {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)} {live0 : AllocMap}
    {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hLvl : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec)
    (hrt0 : rt ≠ 0#64) (hmNe : mraw ≠ 0#64)
    (hdom : ∀ p o, H p = some o → p ∈ addrs) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (ho : H cur = some o) (hno : o.hdr.other.toNat = ([up] : List (BitVec 64)).length)
    (hnoEq : nobjs = 1#32) (hcsGe : 24 ≤ csSz.toNat)
    (hpay : o.pay = .ctor [up] (scalarToBytes i64 (LkExpr.sort uV).data))
    (huLive : LiveLevelIn H up uV)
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
      Jtag (cap, stk, top1, 0#32, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (stSort rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs (Jtag, ())) mL := by
  subst hnoEq
  have hcsOk : csSz.ult 24#64 = false := by simp [BitVec.ult]; omega
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo ?_
    have hget0 : ([up] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = up := rfl
    rw [hget0]
    apply wp_call_of_spec; apply hLvl; dsimp only [vals, Arg.val, lkLevelCheckWithVisSafeSpec]
    refine ⟨hrt0, hmNe, rfl, H, addrs, uV, regs,
      AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap, sVis,
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R0,
      hdom, hcs, huLive, by framecalc using hmL, fun lr regs1 sVis1 m1 hm1 => ?_⟩
    by_cases hlr : lr ≠ 0#64
    · by_cases hlr2 : lr = 2#64
      · subst hlr2; sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; sym => fsteps_nogrp; ftactic =>
          apply hJe; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
          exact hFail 15#32 regs1 sVis1 m1 (by framecalc using hm1)
      · by_cases hlr4 : lr = 4#64
        · subst hlr4; sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Je2, ⟨⟩⟩ ⟨hJe2, _⟩; sym => fsteps_nogrp; ftactic =>
            apply hJe2; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
            apply hJe; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
            exact hFail 4#32 regs1 sVis1 m1 (by framecalc using hm1)
        · sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Je2, ⟨⟩⟩ ⟨hJe2, _⟩; sym => fsteps_nogrp; ftactic =>
            apply hJe2; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
            apply hJe; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
            exact hFail 13#32 regs1 sVis1 m1 (by framecalc using hm1)
    · have hlr0 : lr = 0#64 := Classical.not_not.mp hlr; subst hlr0
      sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ mJ => mJ = m1) ?_ ?_
      · rintro _ ⟨expFl, ⟨⟩⟩ mJ hmJ; subst mJ
        obtain ⟨Fo1, hFo1⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
          (by framecalc using hm1 : (lkHeapObjsMem H addrs ⋆ _) m1)
        apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
        refine lkExprData_step_of_obj (tail := []) (by simpa using hpay) hno (by decide) hFo1 ?_
        by_cases hfl : (((LkExpr.sort uV).data >>> (40 : Nat)) &&& 15#64) ≠ expFl
        · sym => fsteps_nogrp; ftactic =>
            exact hFail 13#32 regs1 sVis1 m1 (by framecalc using hm1)
        · have hflEq := Classical.not_not.mp hfl
          by_cases hbvr : ((LkExpr.sort uV).data >>> (44 : Nat)) ≠ 0#64
          · sym => fsteps_nogrp; ftactic =>
              exact hFail 13#32 regs1 sVis1 m1 (by framecalc using hm1)
          · have hbvr0 := Classical.not_not.mp hbvr
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
              refine lkLeafHmap_insert_step
                (R := region (mraw + 32#64) (mcap - 32) ⋆
                      array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                        (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
                (by framecalc using hm1) fun ok regs2 sVis2 m2 hm2 => ?_
              by_cases hok : ok = 0#64
              · subst hok; sym => fsteps_nogrp; ftactic =>
                  exact hFail 15#32 regs2 sVis2 m2 (by framecalc using hm2)
              · sym => fsteps_nogrp; ftactic =>
                  exact hDone regs2 sVis2 m2 (by framecalc using hm2)
      · intro Jfl hJfl
        by_cases hup1 : up = 1#64
        · subst hup1; sym => fsteps_nogrp; ftactic => exact rfl
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
            refine lkLeafHmap_get_or_step
              (R := MultiHeapInv rt regs1 sVis1.live ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                    array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                      (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
              (by framecalc using hm1) fun lv => ?_
            by_cases hlv2 : (lv &&& 3#64) = 2#64
            · sym => fsteps; ftactic => exact rfl
            · sym => fsteps; ftactic => exact rfl

/-- Helper B2 (`tag = 4` `Expr.const`: Floyd cycle-check loop over `LiveLevelListIn`!). -/
theorem lkStruct_const_wp {Γ : Env} {Q : Post [i32]}
    {rt mraw cap stk top1 cur csSz np usp : BitVec 64} {nobjs : BitVec 32} {nm : LkName}
    {usV : List LkLevel} {mcap scap : Nat} {H : LkHeapMap} {addrs : List (BitVec 64)}
    {live0 : AllocMap} {R0 : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {o : LkHeapObj} {mL : Mem 64} {Jbrk Jtag : Cont [i64, i64, i64, i32]}
    (hGetOr : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hIns : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hData : Γ.Has "lk_expr_data" lkExprDataSpec)
    (hLvl : Γ.Has "lk_level_check_with_vis" lkLevelCheckWithVisSafeSpec)
    (hrt0 : rt ≠ 0#64) (hmNe : mraw ≠ 0#64)
    (hdom : ∀ p o, H p = some o → p ∈ addrs) (hcs : ∀ p o, H p = some o → LkObjCsSzWf o)
    (ho : H cur = some o) (hno : o.hdr.other.toNat = ([np, usp] : List (BitVec 64)).length)
    (hnoEq : nobjs = 2#32) (hcsGe : 32 ≤ csSz.toNat)
    (hpay : o.pay = .ctor [np, usp] (scalarToBytes i64 (LkExpr.const nm usV).data))
    (husLive : LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) usV usp)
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
      Jtag (cap, stk, top1, 0#32, ()) mC) :
    wp Γ Q (fun _ _ _ _ => False)
      (stConst rt mraw (Jbrk, ()) cap stk 0#32 top1 cur csSz nobjs (Jtag, ())) mL := by
  subst hnoEq
  have hcsOk : csSz.ult 32#64 = false := by simp [BitVec.ult]; omega
  obtain ⟨Fo, hFo⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
    (by framecalc using hmL : (lkHeapObjsMem H addrs ⋆ _) mL)
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpay hFo ?_
    have hget0 : ([np, usp] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = np := rfl
    rw [hget0]
    by_cases hnp0 : np = 0#64
    · subst hnp0; sym => fsteps_nogrp; ftactic => exact hFail 13#32 regs sVis mL hmL
    · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpay hFo ?_
        have hget1 : ([np, usp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = usp := rfl
        rw [hget1]
        -- Join after `while ((us & 1) == 0)` loop!
        let LoopPost (xs : Tup Val [i32, i64, i64, i64, i64]) (mE : Mem 64) : Prop :=
          ∃ (regsE : List RegionEntry)
            (sVisE : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)),
            (MultiHeapInv rt regsE sVisE.live ⋆ sVisE.mem mraw ⋆
             region (mraw + 32#64) (mcap - 32) ⋆
             array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
               (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mE
        refine wp_join_group LoopPost ?_ ?_
        · rintro _ ⟨errF, usF, _slowF, _stepF, expFlF, ⟨⟩⟩ mE ⟨regsE, sVisE, hmE⟩
          by_cases herr : errF ≠ 0#32
          · sym => fsteps_nogrp; ftactic => exact hFail errF regsE sVisE mE hmE
          · have herr0 : errF = 0#32 := Classical.not_not.mp herr; subst herr0
            by_cases hus1 : usF ≠ 1#64
            · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regsE sVisE mE hmE
            · have husEq : usF = 1#64 := Classical.not_not.mp hus1; subst husEq
              sym => fsteps_nogrp; ftactic =>
                obtain ⟨FoE, hFoE⟩ := lkHeapObjsMem_focus_lt (hdom cur o ho) ho
                  (by framecalc using hmE : (lkHeapObjsMem H addrs ⋆ _) mE)
                apply wp_call_of_spec; apply hData; dsimp only [vals, Arg.val]
                refine lkExprData_step_of_obj (tail := [])
                  (by simpa using hpay) hno (by decide) hFoE ?_
                by_cases hfl : (((LkExpr.const nm usV).data >>> (40 : Nat)) &&& 15#64) ≠ expFlF
                · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regsE sVisE mE hmE
                · have hflEq := Classical.not_not.mp hfl
                  by_cases hbvr : ((LkExpr.const nm usV).data >>> (44 : Nat)) ≠ 0#64
                  · sym => fsteps_nogrp; ftactic => exact hFail 13#32 regsE sVisE mE hmE
                  · have hbvr0 := Classical.not_not.mp hbvr
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hIns; dsimp only [vals, Arg.val]
                      refine lkLeafHmap_insert_step
                        (R := region (mraw + 32#64) (mcap - 32) ⋆
                              array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                                (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
                        (by framecalc using hmE) fun ok regs2 sVis2 m2 hm2 => ?_
                      by_cases hok : ok = 0#64
                      · subst hok; sym => fsteps_nogrp; ftactic =>
                          exact hFail 15#32 regs2 sVis2 m2 (by framecalc using hm2)
                      · sym => fsteps_nogrp; ftactic =>
                          exact hDone regs2 sVis2 m2 (by framecalc using hm2)
        · intro Jc hJc
          let CInv (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 ×
              List LkLevel × List LkLevel) (mC : Mem 64) : Prop :=
            let (usP, slowP, _stepP, _expFlP, usL, slowL) := st
            ∃ (regsC : List RegionEntry)
              (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)),
              LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) usL usP ∧
              LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty)
                slowL slowP ∧
              usL.length ≤ slowL.length ∧
              (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆
               region (mraw + 32#64) (mcap - 32) ⋆
               array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                 (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0) mC
          refine wp_while_record_mem (ts := [i64, i64, i64, i64])
            (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × List LkLevel × List LkLevel)
            (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, ()))
            (fun st => st.2.2.2.2.1.length) CInv
            (fun _Lc hLc => hLc (usp, usp, 0#64, 0#64, usV, usV) mL
              ⟨regs, sVis, husLive, husLive, Nat.le_refl _, hmL⟩)
            fun _Lc ⟨usP, slowP, stepP, expFlP, usL, slowL⟩ mC
              ⟨regsC, sVisC, husC, hslowC, hlenLe, hmC⟩ ihC => ?_
          dsimp only [Blocks.get]
          cases usL with
          | nil =>
            have hus1 : usP = 1#64 := liveLevelList_extract_lt husC; subst hus1
            sym => fsteps_nogrp; ftactic => exact ⟨regsC, sVisC, hmC⟩
          | cons uHd uTl =>
            obtain ⟨hus0, husns, ou, uhp, utp, hou, htou, hnou, hpayu, huHd, huTl⟩ :=
              liveLevelList_extract_lt husC
            have husAnd : (usP &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq usP).mp husns
            obtain ⟨Fou, hFou⟩ := lkHeapObjsMem_focus_lt (hdom usP ou hou) hou
              (by framecalc using hmC : (lkHeapObjsMem H addrs ⋆ _) mC)
            obtain ⟨Fhdru, hFhdru⟩ := lkHeapObj_hdr_sep hFou
            have hCellU := leanObjHdr_to_cell64 hFhdru
            obtain ⟨huTag, huOth, huCs⟩ := hdr_toWord_fields_nat ou.hdr
            have hut1 : ou.hdr.tag.setWidth 32 = 1#32 := by apply BitVec.eq_of_toNat_eq; wnf; omega
            have huo2 : ou.hdr.other.setWidth 32 = 2#32 := by
              apply BitVec.eq_of_toNat_eq; wnf; omega
            have hucsW := (hcs usP ou hou _ _ hpayu).1
            have hucsOk : (((ou.hdr.toWord >>> (32 : Nat)) &&& 0xFFFF#64).ult 24#64) = false := by
              rw [huCs]; have := ou.hdr.csSz.isLt; simp [BitVec.ult]; simp at hucsW; omega
            rw [hut1] at huTag; rw [huo2] at huOth
            have hSaveU : True → _ := fun _ => And.intro hmC hFou; clear hmC hFou hFhdru
            sym => fsteps_nogrp; ftactic =>
              have ⟨hmC, hFou⟩ := hSaveU trivial; clear hSaveU hCellU
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine lkCtorGet_step_of_obj (i := 0#32) (by simp) hpayu hFou ?_
              have hgu0 : ([uhp, utp] : List (BitVec 64))[(0#32 : BitVec 32).toNat] = uhp := rfl
              rw [hgu0]
              apply wp_call_of_spec; apply hLvl
              dsimp only [vals, Arg.val, lkLevelCheckWithVisSafeSpec]
              refine ⟨hrt0, hmNe, rfl, H, addrs, uHd, regsC,
                AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap, sVisC,
                region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
                  region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R0,
                hdom, hcs, huHd, by framecalc using hmC, fun lr regs1 sVis1 m1 hm1 => ?_⟩
              by_cases hlr : lr ≠ 0#64
              · by_cases hlr2 : lr = 2#64
                · subst hlr2; sym => fsteps_nogrp; ftactic =>
                    rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; sym => fsteps_nogrp; ftactic =>
                    apply hJe; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                    exact ⟨regs1, sVis1, by framecalc using hm1⟩
                · by_cases hlr4 : lr = 4#64
                  · subst hlr4; sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Je2, ⟨⟩⟩ ⟨hJe2, _⟩; sym => fsteps_nogrp; ftactic =>
                      apply hJe2; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                      apply hJe; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                      exact ⟨regs1, sVis1, by framecalc using hm1⟩
                  · sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; sym => fsteps_nogrp; ftactic =>
                      rintro ⟨_Je2, ⟨⟩⟩ ⟨hJe2, _⟩; sym => fsteps_nogrp; ftactic =>
                      apply hJe2; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                      apply hJe; dsimp only [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                      exact ⟨regs1, sVis1, by framecalc using hm1⟩
              · have hlr0 : lr = 0#64 := Classical.not_not.mp hlr; subst hlr0
                sym => fsteps_nogrp; ftactic =>
                refine wp_join_group (fun _ mJ => mJ = m1) ?_ ?_
                · rintro _ ⟨expFl1, ⟨⟩⟩ mJ hmJ; subst mJ
                  obtain ⟨Fou1, hFou1⟩ := lkHeapObjsMem_focus_lt (hdom usP ou hou) hou
                    (by framecalc using hm1 : (lkHeapObjsMem H addrs ⋆ _) m1)
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                  refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpayu hFou1 ?_
                  have hgu1 : ([uhp, utp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] = utp := rfl
                  rw [hgu1]
                  -- Advance `slow` when `((step + 1) & 1) == 0`:
                  cases slowL with
                  | nil => simp at hlenLe
                  | cons sHd sTl =>
                    obtain ⟨_, _, os, shp, stp, hos, _, _, hpays, _, hsTl⟩ :=
                      liveLevelList_extract_lt hslowC
                    obtain ⟨Fos1, hFos1⟩ := lkHeapObjsMem_focus_lt (hdom slowP os hos) hos
                      (by framecalc using hm1 : (lkHeapObjsMem H addrs ⋆ _) m1)
                    refine wp_join_group (fun p mS => mS = m1 ∧
                        ∃ sl', LkListRealizes H LkPersistMap.empty
                          (LkLevel.Realizes H LkPersistMap.empty) sl' p.1 ∧ uTl.length ≤ sl'.length)
                      ?_ ?_
                    · rintro _ ⟨slowN, ⟨⟩⟩ mS ⟨hmS, sl', hsl', hlenN⟩; subst mS
                      by_cases hcyc : utp = slowN
                      · subst hcyc; sym => fsteps_nogrp; ftactic =>
                          exact ⟨regs1, sVis1, by framecalc using hm1⟩
                      · sym => fsteps_nogrp; ftactic =>
                          exact ihC (utp, slowN, stepP + 1#64, expFl1, uTl, sl') m1
                            (by simp) ⟨regs1, sVis1, huTl, hsl', hlenN, by framecalc using hm1⟩
                    · intro Js hJs
                      dsimp only [lift2, Arg.val]
                      by_cases heven : ((stepP + 1#64) &&& 1#64) = 0#64
                      · sym => fsteps_nogrp; ftactic =>
                          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                          refine lkCtorGet_step_of_obj (i := 1#32) (by simp) hpays hFos1 ?_
                          have hgs1 : ([shp, stp] : List (BitVec 64))[(1#32 : BitVec 32).toNat] =
                              stp := rfl
                          rw [hgs1]; sym => fsteps_nogrp; ftactic =>
                          exact ⟨rfl, sTl, hsTl, by simp at hlenLe; omega⟩
                      · sym => fsteps_nogrp; ftactic =>
                          exact ⟨rfl, sHd :: sTl, hslowC, by simp at hlenLe ⊢; omega⟩
                · intro Jfl hJfl
                  by_cases huh1 : uhp = 1#64
                  · subst huh1; sym => fsteps_nogrp; ftactic => exact rfl
                  · sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGetOr; dsimp only [vals, Arg.val]
                      refine lkLeafHmap_get_or_step
                        (R := MultiHeapInv rt regs1 sVis1.live ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                              array64 stk elems ⋆ region (stk + BitVec.ofNat 64 (elems.length * 8))
                                (scap - elems.length * 8) ⋆ lkHeapObjsMem H addrs ⋆ R0)
                        (by framecalc using hm1) fun lv => ?_
                      by_cases hlv2 : (lv &&& 3#64) = 2#64
                      · sym => fsteps; ftactic => exact rfl
                      · sym => fsteps; ftactic => exact rfl

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 stLoop
#assert_std3 stIter
#assert_std3 stPostTrue
#assert_std3 stTagSplit
#assert_std3 stBvar
#assert_std3 stLit
#assert_std3 stSort
#assert_std3 stConst
#assert_std3 stCompBody
#assert_std3 lkMpz_limbs_focus
#assert_std3 lkStruct_bvar_wp
#assert_std3 lkStruct_lit_wp
#assert_std3 lkStruct_sort_wp
#assert_std3 lkStruct_const_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclLeafTotalSafeStructLeaf
