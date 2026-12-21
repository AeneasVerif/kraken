/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstUpd
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ 4-Word LParams DFS Core (`SingleFile/UnivMpzBoundLeLInstCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) 4-word DFS state and AST
extractors for `lk_expr_instantiate_lparams` over `LkAlgHeapInvLe` + `LkExprOk`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes_u64_realloc_eq
   bytes_u64_push_split bytes_u64_push_merge)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rc_le_add1 heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
   liveFootprint_reach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (cacheBaseExtD allocMap_er_ins_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstList
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstUpd
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLInstCore leaked arch imports: {arch.toList}"

private theorem cell_to_reg8_3 {p v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ F) m) : (region p 8 ⋆ F) m :=
  sep_mono (fun _ hc => bytes_to_region hc) h

private theorem cell_to_reg4_3 {p : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ F) m) : (region p 4 ⋆ F) m :=
  sep_mono (fun _ hc => bytes_to_region hc) h

private theorem craw_reg408_3 {craw a b c : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (region craw 384 ⋆ cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ P) m) : (region craw 408 ⋆ P) m := by
  have h1 := cell_to_reg8_3 (by fperm h : (cell64 (craw + 384#64) a ⋆ _) m)
  have h2 := cell_to_reg8_3 (by fperm h1 : (cell64 (craw + 392#64) b ⋆ _) m)
  have h3 := cell_to_reg8_3 (by fperm h2 : (cell64 (craw + 400#64) c ⋆ _) m)
  have m1 : (region craw 392 ⋆ region (craw + 392#64) 8 ⋆ region (craw + 400#64) 8 ⋆ P) m := by
    have t : ((region craw 384 ⋆ region (craw + 384#64) 8) ⋆
        (region (craw + 392#64) 8 ⋆ region (craw + 400#64) 8 ⋆ P)) m := by fperm h3
    rw [region_merge_eq (by decide : 384 + 8 = 392) (by decide)] at t; fperm t
  have m2 : (region craw 400 ⋆ region (craw + 400#64) 8 ⋆ P) m := by
    have t : ((region craw 392 ⋆ region (craw + 392#64) 8) ⋆
        (region (craw + 400#64) 8 ⋆ P)) m := by fperm m1
    rw [region_merge_eq (by decide : 392 + 8 = 400) (by decide)] at t; fperm t
  have m3 : ((region craw 400 ⋆ region (craw + 400#64) 8) ⋆ P) m := by fperm m2
  rw [region_merge_eq (by decide : 400 + 8 = 408) (by decide)] at m3; exact m3

private theorem lkRepEntry_to_reg24_3 {p : BitVec 64} {e : LkRepEntryVal} {F : Mem 64 → Prop}
    {m : Mem 64} (h : (e.atPtr p ⋆ F) m) : (region p 24 ⋆ F) m := by
  unfold LkRepEntryVal.atPtr at h
  have h1 := cell_to_reg8_3 (by fperm h : (cell64 p e.key ⋆ _) m)
  have h2 := cell_to_reg4_3 (by fperm h1 : (cell (t := i32) (p + 8#64) e.offset ⋆ _) m)
  have h3 := cell_to_reg4_3 (by fperm h2 : (cell (t := i32) (p + 12#64) e.pad ⋆ _) m)
  have h4 := cell_to_reg8_3 (by fperm h3 : (cell64 (p + 16#64) e.val ⋆ _) m)
  have m1 : (region p 12 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F) m := by
    have t : ((region p 8 ⋆ region (p + 8#64) 4) ⋆
        (region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ F)) m := by fperm h4
    rw [region_merge_eq (by decide : 8 + 4 = 12) (by decide)] at t; fperm t
  have m2 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ F) m := by
    have t : ((region p 12 ⋆ region (p + 12#64) 4) ⋆ (region (p + 16#64) 8 ⋆ F)) m := by fperm m1
    rw [region_merge_eq (by decide : 12 + 4 = 16) (by decide)] at t; fperm t
  have m3 : ((region p 16 ⋆ region (p + 16#64) 8) ⋆ F) m := by fperm m2
  rw [region_merge_eq (by decide : 16 + 8 = 24) (by decide)] at m3; exact m3

private theorem lkRepEntriesMem_to_reg_3 : ∀ {p : BitVec 64} {xs : List LkRepEntryVal}
    {F : Mem 64 → Prop} {m : Mem 64}, xs.length * 24 ≤ 2 ^ 64 →
    (lkRepEntriesMem p xs ⋆ F) m → (region p (xs.length * 24) ⋆ F) m
  | p, [], F, m, _, hm => by
    unfold lkRepEntriesMem at hm; rw [emp_sep] at hm; simp only [List.length_nil, Nat.zero_mul]
    rw [region_zero, emp_sep]; exact hm
  | p, x :: xs, F, m, hle, hm => by
    unfold lkRepEntriesMem at hm
    have h1 := lkRepEntry_to_reg24_3 (by fperm hm : (x.atPtr p ⋆ _) m)
    have h2 := lkRepEntriesMem_to_reg_3 (p := p + 24#64) (xs := xs) (by simp at hle; omega)
      (by fperm h1 : (lkRepEntriesMem (p + 24#64) xs ⋆ (region p 24 ⋆ F)) m)
    have h3 : ((region p 24 ⋆ region (p + 24#64) (xs.length * 24)) ⋆ F) m := by fperm h2
    rw [region_merge_eq (n := (x :: xs).length * 24) (by simp; omega) hle] at h3; exact h3


/-! ## 2. Exact-RC 4-Word DFS State & Helpers for `lk_expr_instantiate_lparams` -/

public structure MsLpFrame where
  orig  : LkExpr
  origp : BitVec 64
  st    : Nat
  s2    : BitVec 64
  s2E   : LkExpr
  s3    : BitVec 64
  s3E   : LkExpr

@[expose] public def MsLpFrame.words (fr : MsLpFrame) : List (BitVec 64) :=
  [fr.origp, BitVec.ofNat 64 fr.st, fr.s2, fr.s3]

@[expose] public def MsLpFrame.owned (fr : MsLpFrame) : List (BitVec 64) :=
  (if 1 ≤ fr.st then [fr.s2] else []) ++ (if 2 ≤ fr.st then [fr.s3] else [])

@[expose] public def msLpFramesWords (frs : List MsLpFrame) : List (BitVec 64) :=
  frs.flatMap MsLpFrame.words

@[expose] public def msLpFramesOwned (frs : List MsLpFrame) : List (BitVec 64) :=
  frs.flatMap MsLpFrame.owned

public theorem msLpFramesWords_len (frs : List MsLpFrame) :
    (msLpFramesWords frs).length = 4 * frs.length := by
  induction frs with
  | nil => rfl
  | cons f fs ih =>
    change (f.words ++ msLpFramesWords fs).length = 4 * (fs.length + 1)
    rw [List.length_append, ih]; simp [MsLpFrame.words]; omega

public theorem msLpFramesWords_rev_cons (fr : MsLpFrame) (rest : List MsLpFrame) :
    msLpFramesWords (fr :: rest).reverse = msLpFramesWords rest.reverse ++ fr.words := by
  simp [msLpFramesWords, List.flatMap_append]

public theorem bytes64_msLp_pop (fr : MsLpFrame) (rest : List MsLpFrame) (tl : List UInt8) :
    bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl =
      bytes64 (msLpFramesWords rest.reverse) ++ (bytes64 fr.words ++ tl) := by
  rw [msLpFramesWords_rev_cons, bytes64_append, List.append_assoc]

@[expose] public def msLpDfsWork : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 2
  | .app f a => 5 + msLpDfsWork f + msLpDfsWork a
  | .lam _ t b _ | .forallE _ t b _ => 5 + msLpDfsWork t + msLpDfsWork b
  | .letE _ t v b _ => 7 + msLpDfsWork t + msLpDfsWork v + msLpDfsWork b
  | .mdata _ e | .proj _ _ e => 3 + msLpDfsWork e

@[expose] public def msLpFrameWork (e : LkExpr) (st : Nat) : Nat :=
  match e with
  | .app _ a => if st = 0 then 4 + msLpDfsWork a else 2
  | .lam _ _ b _ | .forallE _ _ b _ => if st = 0 then 4 + msLpDfsWork b else 2
  | .letE _ _ v b _ =>
    if st = 0 then 6 + msLpDfsWork v + msLpDfsWork b
    else if st = 1 then 4 + msLpDfsWork b else 2
  | .mdata _ _ | .proj _ _ _ => 2
  | _ => 0

@[expose] public def msLpStackWork : List MsLpFrame → Nat
  | [] => 0
  | fr :: rest => msLpFrameWork fr.orig fr.st + msLpStackWork rest

@[expose] public def msLpCurRc {craw : BitVec 64} (R0 : BitVec 64 → Nat) (cb : LkRepCacheBuf craw)
    (frs : List MsLpFrame) (oom hasRes : BitVec 32) (res : BitVec 64) : BitVec 64 → Nat :=
  let Rbase := fun q => rcAddList R0 (msLpFramesOwned frs) q + lkRepSlotRc cb.slots q
  if oom = 0#32 ∧ hasRes = 1#32 then rcAdd1 Rbase res else Rbase

@[expose] public def MsLpFrame.Wf (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat)
    (fr : MsLpFrame) : Prop :=
  LiveExprIn H0 fr.origp fr.orig ∧ HeapReach H0 (rcSupp R0) fr.origp ∧
  match fr.orig with
  | .app fn _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ LiveExprIn H fr.s2 fr.s2E ∧ LkExprOk fr.s2E fn)
  | .lam _ ty _ _ | .forallE _ ty _ _ =>
    fr.st = 0 ∨ (fr.st = 1 ∧ LiveExprIn H fr.s2 fr.s2E ∧ LkExprOk fr.s2E ty)
  | .letE _ ty val _ _ =>
    fr.st = 0 ∨
    (fr.st = 1 ∧ LiveExprIn H fr.s2 fr.s2E ∧ LkExprOk fr.s2E ty) ∨
    (fr.st = 2 ∧ LiveExprIn H fr.s2 fr.s2E ∧ LkExprOk fr.s2E ty ∧
      LiveExprIn H fr.s3 fr.s3E ∧ LkExprOk fr.s3E val)
  | .mdata _ _ | .proj _ _ _ => fr.st = 0
  | _ => False

@[expose] public def MsLpFrame.expectChild (fr : MsLpFrame) : LkExpr :=
  match fr.orig with
  | .app fn arg => if fr.st = 0 then fn else arg
  | .lam _ ty b _ | .forallE _ ty b _ => if fr.st = 0 then ty else b
  | .letE _ ty val b _ => if fr.st = 0 then ty else if fr.st = 1 then val else b
  | .mdata _ e | .proj _ _ e => e
  | e => e

@[expose] public def MsLpFramesOk (H0 H : LkHeapMap) (R0 : BitVec 64 → Nat) :
    List MsLpFrame → LkExpr → Prop
  | [], _ => True
  | fr :: rest, topE =>
    fr.Wf H0 H R0 ∧ fr.expectChild = topE ∧ MsLpFramesOk H0 H R0 rest fr.orig

public theorem msLpFramesOk_step {H0 H1 H2 : LkHeapMap}
    {R0 Rcur : BitVec 64 → Nat} {frs : List MsLpFrame} {topE : LkExpr}
    (hRle : ∀ p, rcAddList R0 (msLpFramesOwned frs) p ≤ Rcur p)
    (h12 : LkHeapLeOn (HeapReach H1 (rcSupp Rcur)) H1 H2)
    (hOk : MsLpFramesOk H0 H1 R0 frs topE) : MsLpFramesOk H0 H2 R0 frs topE := by
  induction frs generalizing topE with
  | nil => trivial
  | cons fr rest ih =>
    rcases hOk with ⟨⟨horig0, hRorig, hst⟩, hexp, hrest⟩
    have hrestLe : ∀ p, rcAddList R0 (msLpFramesOwned rest) p ≤ Rcur p := fun p => by
      have h1 : rcAddList R0 (msLpFramesOwned rest) p ≤
          rcAddList R0 (msLpFramesOwned (fr :: rest)) p := by
        simp only [msLpFramesOwned, List.flatMap_cons, rcAddList_eval, List.count_append]; omega
      exact Nat.le_trans h1 (hRle p)
    have hRs2 : 1 ≤ fr.st → HeapReach H1 (rcSupp Rcur) fr.s2 := fun h1 => TwoZoneReach.root (by
      have hle := hRle fr.s2
      simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h1, ↓reduceIte,
        rcAddList_eval, List.count_append, List.count_singleton, beq_self_eq_true] at hle
      unfold rcSupp; omega)
    have hRs3 : 2 ≤ fr.st → HeapReach H1 (rcSupp Rcur) fr.s3 := fun h2 => TwoZoneReach.root (by
      have hle := hRle fr.s3
      simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h2, ↓reduceIte,
        rcAddList_eval, List.count_append, List.count_singleton, beq_self_eq_true] at hle
      unfold rcSupp; omega)
    refine ⟨⟨horig0, hRorig, ?_⟩, hexp, ih hrestLe hrest⟩
    cases ho : fr.orig with
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
      rw [ho] at hst; rcases hst with h0 | ⟨h1, hs2, hmd2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs2 (by omega)) hs2, hmd2⟩
    | letE _ _ _ _ _ =>
      rw [ho] at hst; rcases hst with h0 | ⟨h1, hs2, hmd2⟩ | ⟨h2, hs2, hmd2, hs3, hmd3⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨h1,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs2 (by omega)) hs2, hmd2⟩)
      · exact Or.inr (Or.inr ⟨h2,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs2 (by omega)) hs2, hmd2,
          liveExprIn_mono_on h12 (heapClosed_reach H1 _) (hRs3 (by omega)) hs3, hmd3⟩)
    | mdata _ _ | proj _ _ _ => rw [ho] at hst; exact hst
    | _ => rw [ho] at hst; exact False.elim hst

public structure MsLpLoopSt (craw : BitVec 64) where
  cap    : BitVec 64
  stk    : BitVec 64
  top    : BitVec 64
  cur    : BitVec 64
  hasRes : BitVec 32
  res    : BitVec 64
  oom    : BitVec 32
  H      : LkHeapMap
  ext    : AllocMap
  cb     : LkRepCacheBuf craw
  stkCap : Nat
  frames : List MsLpFrame
  tail   : List UInt8
  topE   : LkExpr
  resE   : LkExpr

public abbrev MsLpLoopTs : List Ty := [i64, i64, i64, i64, i32, i64, i32]
public abbrev MsLpAscTs : List Ty := [i64, i64, i32, i64, i32]

@[expose] public def MsLpLoopSt.proj {craw : BitVec 64}
    (s : MsLpLoopSt craw) : Tup Val MsLpLoopTs :=
  (s.cap, s.stk, s.top, s.cur, s.hasRes, s.res, s.oom, ())

@[expose] public def MsLpLoopSt.meas {craw : BitVec 64} (s : MsLpLoopSt craw) : Nat :=
  if s.oom ≠ 0#32 then 0
  else 1 + msLpStackWork s.frames + (if s.hasRes = 0#32 then msLpDfsWork s.topE else 1)

@[expose] public def MsLpLoopInv {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap)
    (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (s : MsLpLoopSt craw) : Prop :=
  LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 s.H ∧
  LkAlgHeapInvLe M s.H (msLpCurRc R0 s.cb s.frames s.oom s.hasRes s.res) ∧
  s.stk ≠ 0#64 ∧ s.stk ≠ craw ∧ ext0 s.stk = none ∧
  cacheBaseExtD craw s.cb s.ext = (ext0.insert craw crawCap).insert s.stk s.stkCap ∧
  MsRepCacheWf s.cb s.ext H0 s.H R0 ∧
  s.frames.length = s.top.toNat ∧ s.top.toNat ≤ s.cap.toNat ∧
  0 < s.cap.toNat ∧ s.cap.toNat ≤ 0x01000000 ∧
  32 * s.cap.toNat ≤ s.stkCap ∧ s.stkCap < 2 ^ 64 ∧ s.stk.toNat + s.stkCap < 2 ^ 64 ∧
  32 * s.frames.length + s.tail.length = s.stkCap ∧
  (∀ f ∈ s.frames, f.st ≤ 2) ∧
  (s.oom = 0#32 ∨ s.oom = 1#32) ∧
  (s.oom = 0#32 →
    (s.hasRes = 0#32 ∨ s.hasRes = 1#32) ∧
    MsLpFramesOk H0 s.H R0 s.frames s.topE ∧
    (s.hasRes = 0#32 →
      LiveExprIn H0 s.cur s.topE ∧ HeapReach H0 (rcSupp R0) s.cur) ∧
    (s.hasRes = 1#32 → LiveExprIn s.H s.res s.resE ∧ LkExprOk s.resE s.topE))

@[expose] public def MsLpLoopMem {craw : BitVec 64} (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (s : MsLpLoopSt craw) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt s.H LkPersistMap.empty s.ext ⋆ s.cb.mem ⋆
    bytes s.stk (bytes64 (msLpFramesWords s.frames.reverse) ++ s.tail) ⋆ F1

public theorem cacheBaseExtD_ins_pres3 {craw : BitVec 64} {cb cb' : LkRepCacheBuf craw}
    {ext ext' : AllocMap}
    (h : (cb'.es = cb.es ∧ ext' = ext) ∨ (cb'.es ≠ craw ∧ ext cb'.es = none ∧
      ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) :
    cacheBaseExtD craw cb' ext' = cacheBaseExtD craw cb ext := by
  rcases h with ⟨h1, h2⟩ | ⟨hne, hnone, hext⟩
  · unfold cacheBaseExtD; rw [h1, h2]
  · unfold cacheBaseExtD; rw [ite_eq_right hne, hext]; refine allocMap_er_ins_d ?_
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc]; exact hnone
    · rw [ite_eq_right hc]; unfold AllocMap.erase; by_cases he : cb'.es = cb.es <;> simp [he, hnone]

public theorem cacheBaseExtD_stk_some3 {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    ext stk = some stkCap ∧ cb.es ≠ stk := by
  have hB : (cacheBaseExtD craw cb ext) stk = some stkCap := by rw [hbase]; simp [AllocMap.insert]
  unfold cacheBaseExtD at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; exact ⟨hB, by rw [hc]; exact hne.symm⟩
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    by_cases he : stk = cb.es <;> simp [he] at hB; exact ⟨hB, Ne.symm he⟩

public theorem cacheBaseExtD_craw_ne_none3 {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    ext craw ≠ none := by
  have hB : (cacheBaseExtD craw cb ext) craw = some crawCap := by
    rw [hbase, AllocMap.insert_ne _ hne.symm, AllocMap.insert_self]
  unfold cacheBaseExtD at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; rw [hB]; simp
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    rw [ite_eq_right (Ne.symm hc)] at hB; rw [hB]; simp

public theorem msLp_extFramed_full {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} {bs : List UInt8}
    {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat} {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hstkPos : 0 < bs.length)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hcb : MsRepCacheWf cb ext H0 H R0) :
    LkExtFramed ext (cb.mem ⋆ bytes stk bs ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) := by
  intro q c hq mA hmA
  have hmB : (cb.mem ⋆ (bytes stk bs ⋆ (region (craw + 408#64) (crawCap - 408) ⋆ F))) mA := by
    fperm hmA
  by_cases hqc : q = craw
  · rw [hqc]
    unfold LkRepCacheBuf.mem at hmA
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hmA
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := lkRepEntriesMem_to_reg_3 (p := craw) (xs := cb.slots) (by omega)
        (by fperm hmA : (lkRepEntriesMem craw cb.slots ⋆ _) mA)
      rw [h16] at hreg
      exact sep_mem_of_left (craw_reg408_3 (by fperm hreg))
        (fun _ => region_mem_base (by decide : 0 < 408))
    · rw [ite_eq_right hc] at hmA
      exact sep_mem_of_left (craw_reg408_3 (by fperm hmA))
        (fun _ => region_mem_base (by decide : 0 < 408))
  · by_cases hqs : q = stk
    · rw [hqs]
      exact sep_mem_of_left (by fperm hmA : (bytes stk bs ⋆ _) mA)
        (fun _ hm => region_mem_base hstkPos (bytes_to_region hm))
    · by_cases hqe : q = cb.es
      · rw [hqe]
        have hneC : cb.es ≠ craw := fun h => hqc (hqe.trans h)
        obtain ⟨hspLe, hspLt, _⟩ := hcb.2.2.2.2.2.2.1 hneC
        unfold LkRepCacheBuf.mem at hmA; rw [ite_eq_right hneC] at hmA
        have hr1 := lkRepEntriesMem_to_reg_3 (p := cb.es) (xs := cb.slots)
          (by have := hcb.2.2.2.1; omega) (by fperm hmA : (lkRepEntriesMem cb.es cb.slots ⋆ _) mA)
        exact sep_mem_of_left hr1 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · have hB : (cacheBaseExtD craw cb ext) q = some c := by
          unfold cacheBaseExtD; by_cases hc : cb.es = craw
          · rw [ite_eq_left hc]; exact hq
          · rw [ite_eq_right hc]; unfold AllocMap.erase; rw [ite_eq_right hqe]; exact hq
        rw [hbase, AllocMap.insert_ne _ hqs, AllocMap.insert_ne _ hqc] at hB
        exact sep_mem_of_left (by fperm hmA : (F ⋆ _) mA) (hFr0 q c hB)

public theorem msLp_extFramed_spill {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} {bs : List UInt8}
    {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hstkPos : 0 < bs.length)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hneC : cb.es ≠ craw) :
    LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
        cell64 (craw + 400#64) cb.len ⋆
        (bytes stk bs ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F)) := by
  intro q c hq mA hmA
  have hB : (cacheBaseExtD craw cb ext) q = some c := by
    unfold cacheBaseExtD; rw [ite_eq_right hneC]; exact hq
  rw [hbase] at hB
  by_cases hqs : q = stk
  · rw [hqs]
    exact sep_mem_of_left (by fperm hmA : (bytes stk bs ⋆ _) mA)
      (fun _ hm => region_mem_base hstkPos (bytes_to_region hm))
  · rw [AllocMap.insert_ne _ hqs] at hB
    by_cases hqc : q = craw
    · rw [hqc]
      have h408 := craw_reg408_3 (by fperm hmA)
      exact sep_mem_of_left h408 (fun _ => region_mem_base (by decide : 0 < 408))
    · rw [AllocMap.insert_ne _ hqc] at hB
      exact sep_mem_of_left (by fperm hmA : (F ⋆ _) mA) (hFr0 q c hB)

public theorem bv64_w4_off {stk top : BitVec 64} (j : Nat) (htop : top.toNat ≤ 0x01000000)
    (hj : j < 4) :
    stk + ((top <<< (2 : Nat)) + BitVec.ofNat 64 j) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (4 * top.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have hsh : (top <<< (2 : Nat)).toNat = 4 * top.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_mul, BitVec.toNat_add, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

public theorem bv64_w4_off0 {stk top : BitVec 64} (htop : top.toNat ≤ 0x01000000) :
    stk + (top <<< (2 : Nat)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (8 * (4 * top.toNat)) := by
  have h := bv64_w4_off (stk := stk) (top := top) 0 htop (by decide)
  simpa using h

public theorem msLp_stk4_load {stk : BitVec 64} {fr : MsLpFrame} {rest : List MsLpFrame}
    {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64} (j : Nat) (v : BitVec 64) (hj : j < 4)
    (hv : fr.words[j]'(by simp [MsLpFrame.words]; omega) = v)
    (hfit : 32 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ G) m)
    {p : BitVec 64} (hp : p = stk + BitVec.ofNat 64 (8 * (4 * rest.length + j)))
    {Q : BitVec 64 → Prop} (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hws := msLpFramesWords_len rest.reverse; rw [List.length_reverse] at hws
  have hlenAll : (msLpFramesWords (fr :: rest).reverse).length = 4 * rest.length + 4 := by
    rw [msLpFramesWords_len, List.length_reverse, List.length_cons]; omega
  have hidx : 4 * rest.length + j < (msLpFramesWords (fr :: rest).reverse).length := by omega
  have hget : (msLpFramesWords (fr :: rest).reverse)[4 * rest.length + j]'hidx = v := by
    simp only [msLpFramesWords_rev_cons]
    rw [List.getElem_append_right (by omega)]
    have : 4 * rest.length + j - (msLpFramesWords rest.reverse).length = j := by omega
    simpa [this] using hv
  have hsp := bytes64_split_word (tail := tl) (k := 4 * rest.length + j) hidx (by omega) hm
  rw [hget] at hsp
  exact ⟨v, hp ▸ loadVal_cell64 (by fperm hsp : (cell64 _ v ⋆ _) m), hk⟩

public theorem msLp_stk4_store_top {stk : BitVec 64} {fr fr' : MsLpFrame}
    {rest : List MsLpFrame} {tl : List UInt8} {G : Mem 64 → Prop} {m : Mem 64}
    (j : Nat) (v : BitVec 64) (hj : j < 4)
    (hset : fr.words.set j v = fr'.words)
    (hfit : 32 * (rest.length + 1) + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ G) m)
    {p : BitVec 64} (hp : p = stk + BitVec.ofNat 64 (8 * (4 * rest.length + j))) :
    storeOk m i64 p ∧
    (bytes stk (bytes64 (msLpFramesWords (fr' :: rest).reverse) ++ tl) ⋆ G)
      (storeMem m i64 p v) := by
  have hws := msLpFramesWords_len rest.reverse; rw [List.length_reverse] at hws
  have hlenAll : (msLpFramesWords (fr :: rest).reverse).length = 4 * rest.length + 4 := by
    rw [msLpFramesWords_len, List.length_reverse, List.length_cons]; omega
  have hidx : 4 * rest.length + j < (msLpFramesWords (fr :: rest).reverse).length := by omega
  have hsp := bytes64_split_word (tail := tl) (k := 4 * rest.length + j) hidx (by omega) hm
  rw [hp]
  obtain ⟨hok, hm1⟩ := store_cell64 v (by fperm hsp : (cell64 _ _ ⋆ _) m)
  refine ⟨hok, ?_⟩
  have hmg := bytes64_merge_word (base := stk) (ws := msLpFramesWords (fr :: rest).reverse)
    (tail := tl) (k := 4 * rest.length + j) (v := v) hidx (by omega) (by fperm hm1)
  have hsetAll : (msLpFramesWords (fr :: rest).reverse).set (4 * rest.length + j) v =
      msLpFramesWords (fr' :: rest).reverse := by
    rw [msLpFramesWords_rev_cons, msLpFramesWords_rev_cons, List.set_append,
      ite_eq_right (by omega),
      show 4 * rest.length + j - (msLpFramesWords rest.reverse).length = j by omega, hset]
  rwa [hsetAll] at hmg

public theorem msLp_push1 {stk p v : BitVec 64} {ws : List (BitVec 64)} {tl : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64} (htl : 8 ≤ tl.length)
    (hfit : 8 * ws.length + tl.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 ws ++ tl) ⋆ G) m)
    (hp : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
    (bytes stk (bytes64 (ws ++ [v]) ++ tl.drop 8) ⋆ G) (storeMem m i64 p v) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split (stk := stk) (xs := ws) (tail := tl) (F := G)
    htl (Nat.le_of_lt hfit) hm
  rw [hp]; obtain ⟨hok, hm1⟩ := store_cell64 v (by fperm hsp : (cell64 _ _ ⋆ _) m)
  refine ⟨hok, bytes_u64_push_merge (by rw [List.length_drop]; omega) (by fperm hm1)⟩

public theorem msLp_pop_arith {fr : MsLpFrame} {rest : List MsLpFrame} {top : BitVec 64}
    {tl : List UInt8} {stkCap : Nat}
    (hfl : rest.length + 1 = top.toNat) (htot : 32 * (rest.length + 1) + tl.length = stkCap) :
    (top - 1#64).toNat = rest.length ∧
    32 * rest.length + (bytes64 fr.words ++ tl).length = stkCap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          by rw [List.length_append, bytes64_length]; simp [MsLpFrame.words]; omega⟩

public theorem msLp_owned_st0 (R0 : BitVec 64 → Nat) (fr : MsLpFrame) (rest : List MsLpFrame)
    (h : fr.st = 0) :
    rcAddList R0 (msLpFramesOwned (fr :: rest)) = rcAddList R0 (msLpFramesOwned rest) := by
  simp [msLpFramesOwned, MsLpFrame.owned, h]

public theorem msLp_owned_st1 (R0 : BitVec 64 → Nat) (fr : MsLpFrame) (rest : List MsLpFrame)
    (h : fr.st = 1) :
    rcAddList R0 (msLpFramesOwned (fr :: rest)) =
      rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s2 := by
  funext q; simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h,
    show 1 ≤ 1 by decide, show ¬(2 ≤ 1) by decide, ↓reduceIte, List.append_nil,
    rcAddList_eval, rcAdd1, List.count_append]
  by_cases hq : q = fr.s2
  · subst hq; simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]; omega
  · have hc0 : List.count q [fr.s2] = 0 := List.count_eq_zero.mpr (by simp [hq])
    rw [hc0, ite_eq_right hq]; omega

public theorem msLp_owned_st2 (R0 : BitVec 64 → Nat) (fr : MsLpFrame) (rest : List MsLpFrame)
    (h : fr.st = 2) :
    rcAddList R0 (msLpFramesOwned (fr :: rest)) =
      rcAdd1 (rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s2) fr.s3 := by
  funext q; simp only [msLpFramesOwned, List.flatMap_cons, MsLpFrame.owned, h,
    show 1 ≤ 2 by decide, show 2 ≤ 2 by decide, ↓reduceIte,
    rcAddList_eval, rcAdd1, List.count_append]
  have hcnt : ∀ a : BitVec 64, List.count q [a] = if q = a then 1 else 0 := fun a => by
    by_cases hq : q = a
    · subst hq; simp
    · rw [List.count_eq_zero.mpr (by simp [hq]), ite_eq_right hq]
  rw [hcnt fr.s2, hcnt fr.s3]; omega

/-! ### AST Extractors for Modular `lk_expr_instantiate_lparams` Proofs -/

@[expose] public def kLet3 {ts : List Ty} (v : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := s) _ k => if h : s = ts then k (h ▸ v) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] public def kLoad3 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (t := .bits 64) _ k => k v | _ => .ret (.imm 0, ())
@[expose] public def kCall3 {bs : List Ty} (v : Tup Val bs) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := s) _ _ k => if h : s = bs then k (h ▸ v) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] public def kJnzT3 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
@[expose] public def kJnzE3 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e | _ => .ret (.imm 0, ())
@[expose] public def kGrpB03 {ts : List Ty} (J : Cont ts) (x : Tup Val ts) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) b _ =>
    if h : s = [ts] then Blocks.get (h ▸ b (h ▸ (J, ()))) .here x else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
@[expose] public def kGrpE3 {ts : List Ty} (J : Cont ts) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := s) _ e => if h : s = [ts] then e (h ▸ (J, ())) else .ret (.imm 0, ())
  | _ => .ret (.imm 0, ())
public abbrev kF3 (e : Expr Val Cont [i64]) := e |> kLet3 (ts := [Ty.bool]) (false, ()) |> kJnzE3
public abbrev kL03 (e : Expr Val Cont [i64]) := e |> kLet3 (ts := [i64]) (0#64, ())

@[expose] public def msLpLoopRoot (rt pool e0p psp vsp craw sraw : BitVec 64) :
    Expr Val Cont [i64] :=
  lk_expr_instantiate_lparams_body Val Cont (rt, pool, e0p, psp, vsp, ())
  |> kGrpE3 (ts := []) (fun _ _ => True)
  |> kL03 |> kF3 |> kL03 |> kF3 |> kCall3 (bs := [i32]) (1#32, ()) |> kF3
  |> kCall3 (bs := [i64]) (craw, ()) |> kF3
  |> kCall3 (bs := []) () |> kL03 |> kCall3 (bs := [i64]) (sraw, ()) |> kF3

@[expose] public def msLpAfterExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpLoopRoot rt pool e0p psp vsp craw sraw |> kGrpB03 B st

@[expose] public def msLpIterExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpLoopRoot rt pool e0p psp vsp craw sraw |> kGrpE3 B |> kGrpB03 L st

@[expose] public def msLpDescentExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpIterExpr rt pool e0p psp vsp craw sraw B L st
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzT3 |> kGrpE3 Jc
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzT3

@[expose] public def msLpDescentTagExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc Jd3 : Cont MsLpLoopTs) (tag : BitVec 32) (st : Tup Val MsLpLoopTs) :=
  msLpDescentExpr rt pool e0p psp vsp craw sraw B L Jc st
  |> kGrpE3 (ts := MsLpLoopTs) (fun _ _ => True) |> kCall3 (bs := [i32]) (1#32, ()) |> kF3
  |> kGrpB03 (ts := [i64]) (fun _ _ => True) (0#64, ())
  |> kGrpE3 (ts := MsLpLoopTs) (fun _ _ => True) |> kF3
  |> kCall3 (bs := [i32]) (tag, ()) |> kGrpE3 Jd3 |> kLet3 (ts := [Ty.bool]) (true, ())

@[expose] public def msLpAscentExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc : Cont MsLpLoopTs) (st : Tup Val MsLpLoopTs) :=
  msLpIterExpr rt pool e0p psp vsp craw sraw B L st
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzT3 |> kGrpE3 Jc
  |> kLet3 (ts := [Ty.bool]) (true, ()) |> kJnzE3

@[expose] public def msLpAscentTailExpr (rt pool e0p psp vsp craw sraw : BitVec 64)
    (B L Jc : Cont MsLpLoopTs) (Ja1 : Cont MsLpAscTs)
    (origp fst : BitVec 64) (tag : BitVec 32) (st : Tup Val MsLpLoopTs) :=
  let tm1 := st.2.2.1 - (1 : BitVec 64)
  msLpAscentExpr rt pool e0p psp vsp craw sraw B L Jc st |> kF3
  |> kLet3 (ts := [i64]) (tm1, ()) |> kLet3 (ts := [i64]) (tm1 <<< (2 : BitVec 64), ())
  |> kL03 |> kL03 |> kLoad3 origp |> kL03 |> kL03 |> kL03 |> kLoad3 fst
  |> kCall3 (bs := [i32]) (tag, ()) |> kGrpE3 (ts := MsLpAscTs) (fun _ _ => True)
  |> kF3 |> kGrpE3 Ja1 |> kGrpE3 (ts := []) (fun _ _ => True) |> kF3 |> kF3

public structure MsLpEnv (Γ : Env) : Prop where
  hRealloc  : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec
  hFree     : Γ.Has "c0_mheap_free" c0MheapFreeSpec
  hTag      : Γ.Has "lk_obj_tag" lkObjTagSpec
  hGet      : Γ.Has "lk_ctor_get" lkCtorGetSpec
  hInc      : Γ.Has "lk_inc" lkIncSpec
  hDec      : Γ.Has "lk_dec" lkDecExtCoreSpec
  hHasLP    : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec
  hUnsh     : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec
  hRepLk    : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec
  hRepIns   : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec
  hRepDes   : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec
  hLvlInst  : Γ.Has "lk_level_instantiate" lkLevelInstantiateLeSpec
  hLLInst   : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateLeSpec
  hMkSort   : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec
  hMkConst  : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec
  hUpdApp   : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec
  hUpdLam   : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32)
  hUpdFor   : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32)
  hUpdLet   : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec
  hUpdMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec
  hUpdProj  : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec

#assert_std3 step_trans3
#assert_std3 reach_step3
#assert_std3 reach_child_back3
#assert_std3 tz_expr_has_lp_ok
#assert_std3 liveNameIn_liveObjAt3
#assert_std3 MsRepCacheWf
#assert_std3 msRepCacheWf_step
#assert_std3 msRepCache_init
#assert_std3 msRepCache_lookup
#assert_std3 msRepCache_insert
#assert_std3 msRepCache_destroy
#assert_std3 msUpd_expr_app
#assert_std3 msUpd_expr_binder
#assert_std3 msUpd_expr_let
#assert_std3 msUpd_expr_mdata
#assert_std3 msUpd_expr_proj
#assert_std3 MsLpFrame
#assert_std3 MsLpFrame.words
#assert_std3 MsLpFrame.owned
#assert_std3 msLpFramesWords
#assert_std3 msLpFramesOwned
#assert_std3 msLpFramesWords_len
#assert_std3 msLpFramesWords_rev_cons
#assert_std3 bytes64_msLp_pop
#assert_std3 msLpDfsWork
#assert_std3 msLpFrameWork
#assert_std3 msLpStackWork
#assert_std3 msLpCurRc
#assert_std3 MsLpFrame.Wf
#assert_std3 MsLpFrame.expectChild
#assert_std3 MsLpFramesOk
#assert_std3 msLpFramesOk_step
#assert_std3 MsLpLoopSt
#assert_std3 MsLpLoopTs
#assert_std3 MsLpAscTs

#assert_std3 msLpFramesWords
#assert_std3 msLpFramesOwned
#assert_std3 msLpFramesWords_len
#assert_std3 msLpFramesWords_rev_cons
#assert_std3 bytes64_msLp_pop
#assert_std3 msLpDfsWork
#assert_std3 msLpFrameWork
#assert_std3 msLpStackWork
#assert_std3 msLpCurRc
#assert_std3 MsLpFramesOk
#assert_std3 msLpFramesOk_step
#assert_std3 MsLpLoopTs
#assert_std3 MsLpAscTs
#assert_std3 MsLpLoopInv
#assert_std3 MsLpLoopMem
#assert_std3 cacheBaseExtD_ins_pres3
#assert_std3 cacheBaseExtD_stk_some3
#assert_std3 cacheBaseExtD_craw_ne_none3
#assert_std3 msLp_extFramed_full
#assert_std3 msLp_extFramed_spill
#assert_std3 bv64_w4_off
#assert_std3 bv64_w4_off0
#assert_std3 msLp_stk4_load
#assert_std3 msLp_stk4_store_top
#assert_std3 msLp_push1
#assert_std3 msLp_pop_arith
#assert_std3 msLp_owned_st0
#assert_std3 msLp_owned_st1
#assert_std3 msLp_owned_st2
#assert_std3 kLet3
#assert_std3 kLoad3
#assert_std3 kCall3
#assert_std3 kJnzT3
#assert_std3 kJnzE3
#assert_std3 kGrpB03
#assert_std3 kGrpE3
#assert_std3 kF3
#assert_std3 kL03
#assert_std3 msLpLoopRoot
#assert_std3 msLpAfterExpr
#assert_std3 msLpIterExpr
#assert_std3 msLpDescentExpr
#assert_std3 msLpDescentTagExpr
#assert_std3 msLpAscentExpr
#assert_std3 msLpAscentTailExpr
#assert_std3 MsLpLoopSt.proj
#assert_std3 MsLpLoopSt.meas
#assert_std3 MsLpEnv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstCore
