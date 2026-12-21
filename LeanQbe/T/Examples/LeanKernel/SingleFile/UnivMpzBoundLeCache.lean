/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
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
# Wave-E6 Inclusive-MPZ Updaters, `LkReplaceCache`, & TC Helpers (`SingleFile/UnivMpzBoundLeCache`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ
(`LkAlgHeapInvLe`) mirrors of:
1. `lkLiveHeapInv_of_strictSub`: zero-cost strict-subheap projection of `LkLiveHeapInv`.
2. All `5` `Core/Replace` updater steps (`lkAlgLe_expr_update_{app,binder,let,mdata,proj}`).
3. `LkRepCacheBuf` exact-RC inclusive-MPZ wrappers (`lkRepCacheBuf_le_{destroy,insert}`).
4. TC vector/slice/dontCare steps (`lkAlgLe_tc_{mk_dont_care,obj_vec_free,mk_app_slice}`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
  (lkDontCareExpr lkTcMkDontCareExtSpec lkTcObjVecFreeExtSpec lkTcObjVecDecExtLoop
   lkTcMkAppSliceExtSpec lkTcMkAppSliceExtLoop)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprLC)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkCps)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeCache leaked arch imports: {arch.toList}"

private theorem lkHeapObjsMem_split_sub_u {H H_real : LkHeapMap}
    (hsub : ∀ p o, H p = some o → H_real p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (lkHeapObjsMem H_real addrs ⋆ F) m →
      (lkHeapObjsMem H (addrs.filter fun p => (H p).isSome) ⋆
        (lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F)) m
  | [], F, m, hm => by
    simp only [List.filter_nil, lkHeapObjsMem] at hm ⊢
    rw [emp_sep] at hm ⊢; rw [emp_sep]; exact hm
  | p :: ps, F, m, hm => by
    cases hRp : H_real p with
    | none =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h1
      exact False.elim hF
    | some oR =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      have hm1 : (lkHeapObjsMem H_real ps ⋆ (oR.atPtr p ⋆ F)) m := by fperm hm
      have ih := lkHeapObjsMem_split_sub_u hsub ps (oR.atPtr p ⋆ F) m hm1
      cases hHp : H p with
      | none =>
        simp only [List.filter_cons, hHp, Option.isSome_none, Option.isNone_none,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        rw [hRp]; fperm ih
      | some o =>
        have hEq : o = oR := by
          have h1 := hsub p o hHp; rw [hRp] at h1; exact (Option.some.inj h1).symm
        subst hEq
        simp only [List.filter_cons, hHp, Option.isSome_some, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        fperm ih

private theorem array64_to_region_c : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {F : Mem 64 → Prop}
    {m : Mem 64}, 8 * xs.length < 2 ^ 64 → (array64 p xs ⋆ F) m → (region p (8 * xs.length) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [array64, region_zero] using hm
  | p, x :: xs, F, m, hlt, hm => by
    rw [array64_cons] at hm; simp only [List.length_cons] at hlt ⊢
    have h1 : (region p 8 ⋆ (array64 (p + 8) xs ⋆ F)) m :=
      sep_mono (P := cell64 p x)
        (fun _ hc => ⟨Int.toBytes 8 x.toInt, Int.toBytes_length 8 x.toInt, hc.symm⟩) (by fperm hm)
    have h2 := array64_to_region_c (p := p + 8) (xs := xs) (F := region p 8 ⋆ F)
      (by omega) (by fperm h1)
    rw [region_split_at (p := p) (a := 8) (b := 8 * (xs.length + 1)) (by omega) (by omega),
      show 8 * (xs.length + 1) - 8 = 8 * xs.length by omega]
    change (region p 8 ⋆ region (p + 8) (8 * xs.length) ⋆ F) m; fperm h2

private theorem array64_extract_cell_c : ∀ {p : BitVec 64} {xs : List (BitVec 64)} {i : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}, (hi : i < xs.length) → 8 * xs.length < 2 ^ 64 →
    (array64 p xs ⋆ F) m → ∃ R, (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆ R) m
  | p, x :: xs, 0, F, _, _, _, hm => by
    rw [array64_cons] at hm; refine ⟨array64 (p + 8) xs ⋆ F, ?_⟩
    simp only [Nat.mul_zero, List.getElem_cons_zero]
    change (cell64 (p + 0#64) x ⋆ _) _; rw [BitVec.add_zero]; fperm hm
  | p, _ :: xs, i + 1, _, _, hi, hlt, hm => by
    rw [array64_cons] at hm; simp only [List.length_cons] at hlt ⊢
    obtain ⟨R, hR⟩ := array64_extract_cell_c (p := p + 8) (xs := xs) (i := i)
      (Nat.lt_of_succ_lt_succ hi) (by omega) (by fperm hm)
    have ha : p + 8 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        show (8 : BitVec 64).toNat = 8 from rfl]; omega
    rw [ha] at hR; exact ⟨R, hR⟩


private theorem liveNameIn_liveObjAt_i {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hnm : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm; subst hnm; exact Or.inr (Or.inl (by decide))
  | str _ _ | num _ _ =>
    rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp
private theorem lkExprBinderInfoSpec_mono_i {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkExprBinderInfoSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprBinderInfoSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases hbi : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left hbi] at hbr ⊢; rcases hbr with ⟨bi, hm, hQ⟩; exact ⟨bi, hm, himp _ _ hQ⟩
  · rw [ite_eq_right hbi] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩
private theorem lkExprLetNondepSpec_mono_i {e : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i32]}
    {X1 X2 : XPost} (h : lkExprLetNondepSpec (e, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprLetNondepSpec (e, ()) m Q2 X2 := by
  rcases h with ⟨hns, hdr, R, hbr⟩; refine ⟨hns, hdr, R, ?_⟩
  by_cases h8 : hdr.tag = 8#8
  · rw [ite_eq_left h8] at hbr ⊢; rcases hbr with ⟨nd, hm, hQ⟩; exact ⟨nd, hm, himp _ _ hQ⟩
  · rw [ite_eq_right h8] at hbr ⊢; exact ⟨hbr.1, himp _ _ hbr.2⟩


private theorem lkRepSlotRc_append (a b : List LkRepEntryVal) (q : BitVec 64) :
    lkRepSlotRc (a ++ b) q = lkRepSlotRc a q + lkRepSlotRc b q := by
  induction a with
  | nil => simp [lkRepSlotRc]
  | cons _ _ ih => simp only [List.cons_append, lkRepSlotRc, ih]; omega
private theorem lkRepSlotRc_replicate_zero (n : Nat) (q : BitVec 64) :
    lkRepSlotRc (List.replicate n ⟨0#64, 0#32, 0#32, 1#64⟩) q = 0 := by
  induction n with | zero => rfl | succ _ ih => simp [List.replicate_succ, lkRepSlotRc, ih]
private theorem lkRepSlotRc_set_zero :
    ∀ {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
      (hlt : idx < xs.length) (_ : xs[idx].key = 0#64) (q : BitVec 64),
      lkRepSlotRc (xs.set idx ent) q =
        lkRepSlotRc xs q + if ent.key = 0#64 then 0 else rcUnit ent.val q
  | [], _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, h0, _ => by
    simp only [List.getElem_cons_zero] at h0
    simp only [List.set_cons_zero, lkRepSlotRc, h0, ↓reduceIte, Nat.zero_add]; omega
  | _ :: _, idx + 1, _, hlt, h0, q => by
    simp only [List.getElem_cons_succ] at h0
    simp only [List.set_cons_succ, lkRepSlotRc,
      lkRepSlotRc_set_zero (Nat.lt_of_succ_lt_succ hlt) h0 q]; omega
private theorem cell_to_reg8_i {p v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ F) m) : (region p 8 ⋆ F) m :=
  sep_mono (P := cell64 p v)
    (fun _ hc => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 v.toInt, hc.symm⟩) h
private theorem cell_to_reg4_i {p : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ F) m) : (region p 4 ⋆ F) m :=
  sep_mono (P := cell (t := i32) p v)
    (fun _ hc => ⟨Int.toBytes 4 v.toInt, Int.toBytes_length 4 v.toInt, hc.symm⟩) h

private theorem craw_reg408_i {craw a b c : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h1 : (region craw 384 ⋆ cell64 (craw + 384#64) a ⋆ cell64 (craw + 392#64) b ⋆
      cell64 (craw + 400#64) c ⋆ P) m) : (region craw 408 ⋆ P) m := by
  have a1 := cell_to_reg8_i (by fperm h1 : (cell64 (craw + 384#64) a ⋆ _) m)
  have a2 := cell_to_reg8_i (by fperm a1 : (cell64 (craw + 392#64) b ⋆ _) m)
  have a3 := cell_to_reg8_i (by fperm a2 : (cell64 (craw + 400#64) c ⋆ _) m)
  rw [region_split_at (p := craw) (a := 384) (b := 408) (by decide) (by decide),
    show (408 - 384 : Nat) = 24 from rfl,
    region_split_at (p := craw + 384#64) (a := 8) (b := 24) (by decide) (by decide),
    show craw + 384#64 + BitVec.ofNat 64 8 = craw + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := craw + 392#64) (a := 8) (b := 16) (by decide) (by decide),
    show craw + 392#64 + BitVec.ofNat 64 8 = craw + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 8 : Nat) = 8 from rfl]
  fperm a3

private theorem reg24_split_i (p : BitVec 64) :
    region p 24 =
      (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8) := by
  rw [region_split_at (p := p) (a := 8) (b := 24) (by decide) (by decide),
    show (24 - 8 : Nat) = 16 from rfl,
    region_split_at (p := p + 8#64) (a := 4) (b := 16) (by decide) (by decide),
    show p + 8#64 + BitVec.ofNat 64 4 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
    show (16 - 4 : Nat) = 12 from rfl,
    region_split_at (p := p + 12#64) (a := 4) (b := 12) (by decide) (by decide),
    show p + 12#64 + BitVec.ofNat 64 4 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (12 - 4 : Nat) = 8 from rfl]; ac_rfl

private theorem lkRepEntry_to_reg24_i {p : BitVec 64} {e : LkRepEntryVal} {F : Mem 64 → Prop}
    {m : Mem 64} (hm : (e.atPtr p ⋆ F) m) : (region p 24 ⋆ F) m := by
  unfold LkRepEntryVal.atPtr at hm
  have a1 := cell_to_reg8_i (by fperm hm : (cell64 p e.key ⋆ _) m)
  have a2 := cell_to_reg4_i (by fperm a1 : (cell (t := i32) (p + 8#64) e.offset ⋆ _) m)
  have a3 := cell_to_reg4_i (by fperm a2 : (cell (t := i32) (p + 12#64) e.pad ⋆ _) m)
  have a4 := cell_to_reg8_i (by fperm a3 : (cell64 (p + 16#64) e.val ⋆ _) m)
  rw [reg24_split_i]; fperm a4

private theorem lkRepEntriesMem_to_reg_i :
    ∀ {p : BitVec 64} {xs : List LkRepEntryVal} {F : Mem 64 → Prop} {m : Mem 64},
      xs.length * 24 < 2 ^ 64 → (lkRepEntriesMem p xs ⋆ F) m → (region p (xs.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by simpa [lkRepEntriesMem, region_zero] using hm
  | p, _ :: xs, F, m, hlt, hm => by
    simp only [lkRepEntriesMem, List.length_cons] at hm hlt ⊢
    have h1 := lkRepEntry_to_reg24_i (by fperm hm :
      (_ ⋆ (lkRepEntriesMem (p + 24#64) xs ⋆ F)) m)
    have h2 := lkRepEntriesMem_to_reg_i (p := p + 24#64) (xs := xs) (F := region p 24 ⋆ F)
      (by omega) (by fperm h1)
    rw [region_split_at (p := p) (a := 24) (b := (xs.length + 1) * 24) (by omega) (by omega),
      show (xs.length + 1) * 24 - 24 = xs.length * 24 by omega]
    fperm h2

private theorem reg24_to_entry_i {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ F) m) : ∃ e : LkRepEntryVal, (e.atPtr p ⋆ F) m := by
  rw [reg24_split_i] at hm
  obtain ⟨k, hm1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by fperm hm : (region p 8 ⋆ _) m))
  change (cell64 p k ⋆ _) m at hm1
  obtain ⟨o, hm2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (by fperm hm1 : (region (p + 8#64) 4 ⋆ _) m))
  obtain ⟨pd, hm3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (by fperm hm2 : (region (p + 12#64) 4 ⋆ _) m))
  obtain ⟨v, hm4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (by fperm hm3 : (region (p + 16#64) 8 ⋆ _) m))
  change (cell64 (p + 16#64) v ⋆ _) m at hm4
  exact ⟨⟨k, o, pd, v⟩, by unfold LkRepEntryVal.atPtr; fperm hm4⟩

private theorem lkRepEntriesMem_append_i (p : BitVec 64) (xs ys : List LkRepEntryVal) :
    lkRepEntriesMem p (xs ++ ys) =
      (lkRepEntriesMem p xs ⋆ lkRepEntriesMem (p + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, lkRepEntriesMem, List.length_nil, Nat.zero_mul]
    rw [BitVec.add_zero, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, lkRepEntriesMem, List.length_cons]
    rw [ih (p + 24#64), BitVec.add_assoc,
      show (24#64 : BitVec 64) + BitVec.ofNat 64 (xs.length * 24) =
        BitVec.ofNat 64 ((xs.length + 1) * 24) by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    ac_rfl

private theorem list_set_take_drop_i {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
      xs.set i v = xs.take i ++ v :: xs.drop (i + 1)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, i + 1, v, h => by
    simpa using congrArg (x :: ·) (list_set_take_drop_i xs i v (Nat.lt_of_succ_lt_succ h))
private theorem list_mem_set_i {α : Type} {xs : List α} {idx : Nat} {v x : α}
    (hx : x ∈ xs.set idx v) : x ∈ xs ∨ x = v := by
  induction xs generalizing idx with
  | nil => simp at hx
  | cons a as ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hx
      exact hx.elim Or.inr (fun h => Or.inl (List.mem_cons_of_mem a h))
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at hx
      exact hx.elim (fun h => Or.inl (h ▸ List.mem_cons_self))
        fun h => (ih h).elim (fun h1 => Or.inl (List.mem_cons_of_mem a h1)) Or.inr
private instance : Inhabited LkRepEntryVal := ⟨⟨0#64, 0#32, 0#32, 1#64⟩⟩
private theorem count_used_lt_ex0_i :
    ∀ (xs : List LkRepEntryVal), (xs.filter (fun e => e.key != 0#64)).length < xs.length →
      ∃ k < xs.length, xs[k]!.key = 0#64
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : x.key = 0#64
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using hx⟩
    · simp only [List.filter_cons, show (x.key != 0#64) = true by simp [hx], ↓reduceIte,
        List.length_cons] at h
      obtain ⟨k, hlt, hk⟩ := count_used_lt_ex0_i xs (by omega)
      exact ⟨k + 1, Nat.succ_lt_succ hlt, by simpa [hlt] using hk⟩
private theorem count_used_set0_i {xs : List LkRepEntryVal} {idx : Nat} {ent : LkRepEntryVal}
    (hlt : idx < xs.length) (h0 : xs[idx].key = 0#64) :
    ((xs.set idx ent).filter (fun e => e.key != 0#64)).length ≤
      (xs.filter (fun e => e.key != 0#64)).length + 1 := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem_cons_zero] at h0
      simp only [List.set_cons_zero, List.filter_cons, show (x.key != 0#64) = false by simp [h0],
        Bool.false_eq_true, ↓reduceIte]; by_cases he : (ent.key != 0#64) = true <;> simp [he]
    | succ k =>
      simp only [List.getElem_cons_succ] at h0
      simp only [List.set_cons_succ, List.filter_cons]
      have hrec := ih (Nat.lt_of_succ_lt_succ hlt) h0
      by_cases hx : (x.key != 0#64) = true <;> simp [hx] <;> omega

private theorem entry_step24_i (i : BitVec 64) :
    BitVec.ofNat 64 (i.toNat * 24) + 24#64 = BitVec.ofNat 64 ((i.toNat + 1) * 24) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem lkLiveHeapInv_ctor_arr_i {rt p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)}
    {sc : List UInt8} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ array64 (p + 8#64) objs ⋆ F) m := by
  rcases hc with ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
    exact ⟨o.hdr, _, ht, hns, by fperm hm⟩
  · cases hp

private theorem lkLiveHeapInv_ctor_cells2 {rt p c0 c1 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_i hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_ctor_cells3 {rt p c0 c1 c2 : BitVec 64} {tag : Nat} {sc : List UInt8}
    {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆
       cell64 (p + 24#64) c2 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_i hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_ctor_cells4 {rt p c0 c1 c2 c3 : BitVec 64} {tag : Nat}
    {sc : List UInt8} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag [c0, c1, c2, c3] sc) :
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) c1 ⋆
       cell64 (p + 24#64) c2 ⋆ cell64 (p + 32#64) c3 ⋆ F) m := by
  obtain ⟨hdr, F, ht, hns, hm⟩ := lkLiveHeapInv_ctor_arr_i hinv hc
  simp only [array64, sep_emp, BitVec.add_assoc, show (8#64 : BitVec 64) + 8 = 16#64 by decide,
    show (16#64 : BitVec 64) + 8 = 24#64 by decide,
    show (24#64 : BitVec 64) + 8 = 32#64 by decide] at hm
  exact ⟨hdr, F, ht, hns, by fperm hm⟩

private theorem lkLiveHeapInv_sc8_i {p : BitVec 64} {dw : BitVec 64} {b : BitVec 8}
    {o : LkHeapObj} {objs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (h1 : p + BitVec.ofNat 64 (8 + 8 * objs.length) + BitVec.ofNat 64 i64.bytes =
      p + BitVec.ofNat 64 (16 + 8 * objs.length))
    (hm : (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      (array64 (p + 8#64) objs ⋆
       bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
         (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) ⋆
       region (p + BitVec.ofNat 64 (17 + 8 * objs.length))
         (o.cap - (17 + 8 * objs.length))) ⋆ F) m) :
    ∃ R : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b ⋆ R) m := by
  have hl := scalarToBytes_length i64 dw
  have happ := eq_append_At (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw)
    [b.toNat.toUInt8] (by rw [hl, List.length_singleton]; decide)
  have hsc8 : bytes (p + BitVec.ofNat 64 (16 + 8 * objs.length)) [b.toNat.toUInt8] =
      cell (t := i8) (p + BitVec.ofNat 64 (16 + 8 * objs.length)) b := by
    funext m1; have hb := b.isLt
    have hx : Int.toBytes 1 b.toInt = [b.toNat.toUInt8] := by
      change [UInt8.ofNat (b.toInt % 256).toNat] = [UInt8.ofNat b.toNat]
      congr 2; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
    change bytes _ _ m1 = Eq ((Int.toBytes 1 b.toInt).At _) m1; rw [hx]; rfl
  rw [show bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length))
      (scalarToBytes i64 dw ++ [b.toNat.toUInt8]) =
    (bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length)) (scalarToBytes i64 dw) ⋆
     bytes (p + BitVec.ofNat 64 (8 + 8 * objs.length) +
       BitVec.ofNat 64 (scalarToBytes i64 dw).length) [b.toNat.toUInt8]) from happ,
    hl, h1, hsc8] at hm
  exact ⟨_, by fperm hm⟩

private theorem lkLiveHeapInv_binder_info {rt p : BitVec 64} {nm : LkName} {ty bd : LkExpr}
    {bi : LkBinderInfo} {isFor : Bool} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m)
    (he : LiveExprIn H p (if isFor then .forallE nm ty bd bi else .lam nm ty bd bi)) :
    lkExprBinderInfoSpec (p, ()) m (fun (r, ()) m' => r = bi.toU8.setWidth 32 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  have h1 : ∃ np tp bp, LkTwoZoneCtor H LkPersistMap.empty p (if isFor then 7 else 6) [np, tp, bp]
      (scalarToBytes i64 (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data
        ++ [bi.toU8.toNat.toUInt8]) := by
    cases isFor <;> (rcases he with ⟨np, tp, bp, hc, _⟩; exact ⟨np, tp, bp, hc⟩)
  obtain ⟨np, tp, bp, _, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩ := h1
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    have htag67 : o.hdr.tag = 6#8 ∨ o.hdr.tag = 7#8 := by
      cases isFor
      · exact Or.inl (BitVec.eq_of_toNat_eq (by simpa using ht))
      · exact Or.inr (BitVec.eq_of_toNat_eq (by simpa using ht))
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hm
    obtain ⟨R, hm'⟩ := lkLiveHeapInv_sc8_i (p := p)
      (dw := (if isFor then LkExpr.forallE nm ty bd bi else LkExpr.lam nm ty bd bi).data)
      (b := bi.toU8) (objs := [np, tp, bp])
      (by rw [BitVec.add_assoc]; rfl)
      (by simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hm)
    dsimp only [lkExprBinderInfoSpec]; refine ⟨hns, o.hdr, R, ?_⟩
    rw [ite_eq_left htag67]; exact ⟨bi.toU8, hm', rfl, rfl⟩
  · cases hp

private theorem lkLiveHeapInv_let_nondep {rt p : BitVec 64} {nm : LkName} {ty val bd : LkExpr}
    {nd : Bool} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m)
    (he : LiveExprIn H p (.letE nm ty val bd nd)) :
    lkExprLetNondepSpec (p, ()) m (fun (r, ()) m' => r = (if nd then 1#32 else 0#32) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  rcases he with ⟨np, tp, vp, bp, ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm
    have htag8 : o.hdr.tag = 8#8 := BitVec.eq_of_toNat_eq (by simpa using ht)
    let ndB : BitVec 8 := if nd then 1#8 else 0#8
    have hnb : ndB.toNat.toUInt8 = (if nd then (1 : UInt8) else 0) := by cases nd <;> rfl
    simp only [LkObjPayload.atPtr, List.length_cons, List.length_nil, List.length_append] at hm
    obtain ⟨R, hm'⟩ := lkLiveHeapInv_sc8_i (p := p) (dw := (LkExpr.letE nm ty val bd nd).data)
      (b := ndB) (objs := [np, tp, vp, bp])
      (by rw [BitVec.add_assoc]; rfl)
      (by rw [hnb]; simpa [scalarToBytes_length, show i64.bytes = 8 from rfl] using hm)
    dsimp only [lkExprLetNondepSpec]; refine ⟨hns, o.hdr, R, ?_⟩
    rw [ite_eq_left htag8]
    exact ⟨ndB, hm', by dsimp only [ndB]; cases nd <;> decide, rfl⟩
  · cases hp

private theorem lkRepProbeInsert_some_none_i {slots : List LkRepEntryVal} {mask : Nat}
    {key : BitVec 64} {off : BitVec 32} {idx fuel rIdx : Nat}
    (h : lkRepProbeInsert slots mask key off idx fuel = some (rIdx, none)) :
    ∃ (hlt : rIdx < slots.length), slots[rIdx].key = 0#64 := by
  induction fuel generalizing idx with
  | zero => simp [lkRepProbeInsert] at h
  | succ f ih =>
    unfold lkRepProbeInsert at h
    cases hg : slots[idx]? with
    | none => rw [hg] at h; cases h
    | some ent =>
      rw [hg] at h; dsimp only at h
      have hlt : idx < slots.length :=
        match Nat.lt_or_ge idx slots.length with
        | Or.inl h => h | Or.inr h => by rw [List.getElem?_eq_none h] at hg; cases hg
      have hget : slots[idx] = ent := by rw [List.getElem?_eq_getElem hlt] at hg; injection hg
      by_cases h0 : ent.key = 0#64
      · rw [ite_eq_left h0] at h; injection h with h1; injection h1 with h2 _
        subst h2; exact ⟨hlt, hget ▸ h0⟩
      · rw [ite_eq_right h0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h; cases h
        · rw [ite_eq_right hm] at h; exact ih h

public section

/-- Zero-cost strict-subheap projection of `LkLiveHeapInv` (`H ⊆ H_real`): allows EVERY
read-only `LkLiveHeapInv` spec in `sfTcMemSafeCompiledEnv` to execute directly on `H`! -/
theorem lkLiveHeapInv_of_sub {rt : BitVec 64} {H H_real : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H_real m) (hsub : ∀ p o, H p = some o → H_real p = some o) :
    LkLiveHeapInv rt H m := by
  rcases hinv with ⟨F0, hsep⟩
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm1⟩, hF0⟩ := sep_iff.mp hsep
  have hmAll : (lkHeapObjsMem H_real addrs ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F0)) m := by
    have hcomb : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H_real addrs) ⋆
        F0) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hF0⟩
    fperm hcomb
  have hmSub := lkHeapObjsMem_split_sub_u hsub addrs _ m hmAll
  have hndF : (addrs.filter fun p => (H p).isSome).Nodup := hnd.filter _
  have hdomF : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs.filter (fun p => (H p).isSome) := by
    intro p; rw [List.mem_filter]; constructor
    · rintro ⟨o, ho⟩; exact ⟨(hdom p).mp ⟨o, hsub p o ho⟩, by simp [ho]⟩
    · rintro ⟨_, his⟩; exact Option.isSome_iff_exists.mp his
  have hwfF : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap) :=
    fun p o ho => hwf p o (hsub p o ho)
  refine ⟨lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F0, ?_⟩
  obtain ⟨mCore, mRest, huC, hdC, hmCore, hmRest⟩ := sep_iff.mp (by fperm hmSub :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkHeapObjsMem H (addrs.filter fun p => (H p).isSome)) ⋆
     (lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F0)) m)
  exact sep_iff.mpr ⟨mCore, mRest, huC, hdC, ⟨regs, live, rm, _, hndF, hdomF, hwfF, hmCore⟩, hmRest⟩

end

private theorem lkAlgLe_upd_share_inc {M : Nat} {rt orig : BitVec 64} {origE : LkExpr}
    {H0 H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} (hPin : LkHeapPin H0 H) (hSt : LkAlgHeapInvLe M H R)
    (horig0 : LiveExprIn H0 orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkIncSpec (orig, ()) m (fun _ m1 => Q (orig, ()) m1) (fun _ _ _ _ => False) :=
  let horig := liveExprIn_mono hPin.1 horig0
  lkAlgLe_inc hSt (liveExprIn_liveObjAt horig) hm fun m1 hle hSt1 hm1 =>
    hQ orig _ m1 (lkHeapPin_incAtN orig hPin) hle.to_on
      (by rw [ite_eq_right (UnivTcCicRuntimeWpBase.liveExprIn_heap_some horig).1]; exact hSt1)
      hm1 fun _ => liveExprIn_mono hle horig

private theorem lkAlgLe_upd_trans_inc {M : Nat} {H H1 H2 : LkHeapMap} {R R1 : BitVec 64 → Nat}
    (hSt : LkAlgHeapInvLe M H R1) (hge : ∀ q, R q ≤ R1 q) (hle1 : H ⊆_heap H1)
    (hle2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2) :
    LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (Nat.lt_of_lt_of_le hq (hge q))
  exact hle1.to_on.trans (hle2.anti fun q hq =>
    heapReach_of_heapLeOn hfpR hle1.to_on (fun _ h => TwoZoneReach.root h) q hq)

private theorem lkAlgLe_upd_dec1_share {M : Nat} {rt orig x : BitVec 64} {origE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R x)) (horig0 : LiveExprIn H0 orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m (fun _ m1 =>
      lkIncSpec (orig, ()) m1 (fun _ m2 => Q (orig, ()) m2) (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  refine lkAlgLe_dec_pin hFr hPinBase hPin hRge hSt hm fun _ H1 m1 hPin1 hle1 _ hSt1 hm1 => ?_
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
  refine lkAlgLe_upd_share_inc hPin1 hSt1 horig0 hm1 fun r H2 m2 hPin2 hle2 hSt2 hm2 hr =>
    hQ r H2 m2 hPin2 (hle1.trans (hle2.anti fun q hq =>
      heapReach_of_heapLeOn hfpR hle1 (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr

private theorem lkAlgLe_upd_dec2_share {M : Nat} {rt orig x y : BitVec 64} {origE : LkExpr}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R x) y)) (horig0 : LiveExprIn H0 orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r origE) → Q (r, ()) m') :
    lkDecExtCoreSpec (rt, x, ()) m (fun _ m1 =>
      lkDecExtCoreSpec (rt, y, ()) m1 (fun _ m2 =>
        lkIncSpec (orig, ()) m2 (fun _ m3 => Q (orig, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False)) (fun _ _ _ _ => False) := by
  have hSwap : rcAdd1 (rcAdd1 R x) y = rcAdd1 (rcAdd1 R y) x := by
    funext q; simp only [rcAdd1]; omega
  refine lkAlgLe_dec_pin hFr hPinBase hPin (fun q => Nat.le_trans (hRge q) (rc_le_add1 R y q))
    (hSwap ▸ hSt) hm fun _ H1 m1 hPin1 hle1 _ hSt1 hm1 => ?_
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
  have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
  refine lkAlgLe_upd_dec1_share hFr hPinBase hPin1 hRge hSt1 horig0 hm1
    fun r H2 m2 hPin2 hle2 hSt2 hm2 hr => hQ r H2 m2 hPin2 (h1.trans (hle2.anti fun q hq =>
      heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr

public section

theorem lkAlgLe_expr_update_app {M : Nat} {rt orig nfn narg : BitVec 64}
    {ofnE oargE nfnE nargE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R nfn) narg))
    (horig0 : LiveExprIn H0 orig (.app ofnE oargE))
    (hnfn : LiveExprIn H nfn nfnE) (hnarg : LiveExprIn H narg nargE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app nfnE nargE)) → Q (r, ()) m') :
    lkExprUpdateAppExtSpec (rt, orig, nfn, narg, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨ofn, oarg, hc, hofn, hoarg⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨ofn, oarg, _, by fperm hcells, ?_⟩
  by_cases hsame : nfn = ofn ∧ narg = oarg
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have heqF := liveExprIn_func hSt.1 hnfn hofn; subst heqF
    have heqA := liveExprIn_func hSt.1 hnarg hoarg; subst heqA
    exact lkAlgLe_upd_dec2_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    exact lkAlgLe_expr_mk_app hFr hPinBase hPin hRge hSt hnfn hnarg hm
      fun r H' m' hPin' hle _ hSt' hm' hr => hQ r H' m' hPin' hle hSt' hm' fun hr0 => (hr hr0).2

theorem lkAlgLe_expr_update_binder (isFor : Bool) {M : Nat} {rt orig nty nbody : BitVec 64}
    {nmN : LkName} {otyE obdE ntyE nbdE : LkExpr} {bi : LkBinderInfo}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 R nty) nbody))
    (horig0 : LiveExprIn H0 orig
      (if isFor then .forallE nmN otyE obdE bi else .lam nmN otyE obdE bi))
    (hnty : LiveExprIn H nty ntyE) (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r
        (if isFor then .forallE nmN ntyE nbdE bi else .lam nmN ntyE nbdE bi)) → Q (r, ()) m') :
    lkExprUpdateBinderExtSpec (if isFor then 7 else 6) (if isFor then 31#32 else 29#32)
      (rt, orig, nty, nbody, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  have h1 : ∃ nm oty obd sc, LkTwoZoneCtor H LkPersistMap.empty orig (if isFor then 7 else 6)
      [nm, oty, obd] sc ∧ LiveNameIn H nm nmN ∧ LiveExprIn H oty otyE ∧ LiveExprIn H obd obdE := by
    cases isFor <;> (rcases horig with ⟨nm, oty, obd, hc, hnm, hoty, hobd⟩
                     exact ⟨nm, oty, obd, _, hc, hnm, hoty, hobd⟩)
  obtain ⟨nm, oty, obd, sc, hc, hnm, hoty, hobd⟩ := h1
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨nm, oty, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl⟩
    have heqT := liveExprIn_func hSt.1 hnty hoty; subst heqT
    have heqB := liveExprIn_func hSt.1 hnbd hobd; subst heqB
    exact lkAlgLe_upd_dec2_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    refine lkAlgLe_inc hSt (liveNameIn_liveObjAt_i hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkExprBinderInfoSpec_mono_i
      (lkLiveHeapInv_binder_info (lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1)
        (liveExprIn_mono hle1 horig)) fun (biW, ()) m2 ⟨hbiEq, hmEq⟩ => ?_
    subst hbiEq; subst hmEq
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nbody) nm =
        rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nbody := by funext q; simp only [rcAdd1]; omega
    exact lkAlgLe_expr_mk_binder isFor hFr hPinBase (lkHeapPin_incAtN nm hPin) hRge
      (hSwap ▸ hSt1) (liveNameIn_mono hle1 hnm)
      (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnbd) hm1
      fun r H2 m3 hPin2 hle2 _ hSt2 hm2 hr =>
        hQ r H2 m3 hPin2
          (lkAlgLe_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgLe_expr_update_let {M : Nat} {rt orig nty nval nbody : BitVec 64}
    {nmN : LkName} {otyE ovalE obdE ntyE nvalE nbdE : LkExpr} {nd : Bool}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody))
    (horig0 : LiveExprIn H0 orig (.letE nmN otyE ovalE obdE nd))
    (hnty : LiveExprIn H nty ntyE) (hnval : LiveExprIn H nval nvalE)
    (hnbd : LiveExprIn H nbody nbdE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.letE nmN ntyE nvalE nbdE nd)) → Q (r, ()) m') :
    lkExprUpdateLetExtSpec (rt, orig, nty, nval, nbody, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  have horig' : LiveExprIn H orig (.letE nmN otyE ovalE obdE nd) :=
    ⟨nm, oty, oval, obd, hc, hnm, hoty, hoval, hobd⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells4 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨nm, oty, oval, obd, _, by fperm hcells, ?_⟩
  by_cases hsame : nty = oty ∧ nval = oval ∧ nbody = obd
  · rw [ite_eq_left hsame]; rcases hsame with ⟨rfl, rfl, rfl⟩
    have heqT := liveExprIn_func hSt.1 hnty hoty; subst heqT
    have heqV := liveExprIn_func hSt.1 hnval hoval; subst heqV
    have heqB := liveExprIn_func hSt.1 hnbd hobd; subst heqB
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody =
        rcAdd1 (rcAdd1 (rcAdd1 R nval) nbody) nty := by funext q; simp only [rcAdd1]; omega
    refine lkAlgLe_dec_pin hFr hPinBase hPin
      (fun q => by have := hRge q; simp only [rcAdd1]; omega)
      (hSwap ▸ hSt) hm fun _ H1 m1 hPin1 hle1 _ hSt1 hm1 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
    have h1 : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by unfold rcSupp rcAdd1 at *; omega)
    exact lkAlgLe_upd_dec2_share hFr hPinBase hPin1 hRge hSt1 horig0 hm1
      fun r H2 m2 hPin2 hle2 hSt2 hm2 hr => hQ r H2 m2 hPin2 (h1.trans (hle2.anti fun q hq =>
        heapReach_of_heapLeOn hfpR h1 (fun _ h => TwoZoneReach.root h) q hq)) hSt2 hm2 hr
  · rw [ite_eq_right hsame]
    refine lkAlgLe_inc hSt (liveNameIn_liveObjAt_i hnm) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkExprLetNondepSpec_mono_i
      (lkLiveHeapInv_let_nondep (lkTwoZoneExt_to_liveHeapInv hm1 hSt1.2.2.2.2.2.1)
        (liveExprIn_mono hle1 horig')) fun (ndW, ()) m2 ⟨hndEq, hmEq⟩ => ?_
    subst hndEq; subst hmEq
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nty) nval) nbody) nm =
        rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R nm) nty) nval) nbody := by
      funext q; simp only [rcAdd1]; omega
    exact lkAlgLe_expr_mk_let hFr hPinBase (lkHeapPin_incAtN nm hPin) hRge
      (hSwap ▸ hSt1) (liveNameIn_mono hle1 hnm)
      (liveExprIn_mono hle1 hnty) (liveExprIn_mono hle1 hnval) (liveExprIn_mono hle1 hnbd) hm1
      fun r H2 m3 hPin2 hle2 _ hSt2 hm2 hr =>
        hQ r H2 m3 hPin2
          (lkAlgLe_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgLe_expr_update_mdata {M : Nat} {rt orig ne : BitVec 64}
    {mdV : LkMData} {oeE neE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R ne))
    (horig0 : LiveExprIn H0 orig (.mdata mdV oeE))
    (hne : LiveExprIn H ne neE) (hDepth : lkMDataDepth neE + 1 ≤ M)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.mdata mdV neE)) → Q (r, ()) m') :
    lkExprUpdateMDataExtSpec (rt, orig, ne, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  have hmdEmpty : mdV = [] := (hSt.2.2.1 orig (.mdata mdV oeE) horig).2.1
  rcases horig with ⟨md, oe, hc, hmd, hoe⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells2 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨md, oe, _, by fperm hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have heqE := liveExprIn_func hSt.1 hne hoe; subst heqE
    exact lkAlgLe_upd_dec1_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    have hmd1 : md = 1#64 := by subst hmdEmpty; exact hmd
    have hmdLive : LkLiveObjAtH H md := by rw [hmd1]; exact Or.inr (Or.inl (by decide))
    refine lkAlgLe_inc hSt hmdLive hm fun m1 hle1 hSt1 hm1 => ?_
    have hSwap : rcAdd1 (rcAdd1 R ne) md = rcAdd1 (rcAdd1 R md) ne := by
      funext q; simp only [rcAdd1]; omega
    have hmdMono : LkListRealizes (H.incAtN md 1) LkPersistMap.empty
        (LkMDataEntryRealizes (H.incAtN md 1) LkPersistMap.empty) mdV md := by
      subst hmdEmpty; exact hmd1
    exact lkAlgLe_expr_mk_mdata hFr hPinBase (lkHeapPin_incAtN md hPin) hRge
      (hSwap ▸ hSt1) hmdMono (liveExprIn_mono hle1 hne) hmdEmpty
      hDepth hm1 fun r H2 m2 hPin2 hle2 _ hSt2 hm2 hr =>
        hQ r H2 m2 hPin2
          (lkAlgLe_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) hle1 hle2)
          hSt2 hm2 fun hr0 => (hr hr0).2

theorem lkAlgLe_expr_update_proj {M : Nat} {rt orig ne : BitVec 64}
    {snN : LkName} {idxN : Nat} {oeE neE : LkExpr} {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R ne))
    (horig0 : LiveExprIn H0 orig (.proj snN idxN oeE))
    (hne : LiveExprIn H ne neE) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idxN neE)) → Q (r, ()) m') :
    lkExprUpdateProjExtSpec (rt, orig, ne, ()) m Q X := by
  have horig := liveExprIn_mono hPin.1 horig0
  rcases horig with ⟨sn, ix, oe, hc, hsn, hix, hoe⟩
  obtain ⟨_, _, _, _, hcells⟩ :=
    lkLiveHeapInv_ctor_cells3 (lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1) hc
  refine ⟨sn, ix, oe, _, by fperm hcells, ?_⟩
  by_cases hsame : ne = oe
  · rw [ite_eq_left hsame]; subst hsame
    have heqE := liveExprIn_func hSt.1 hne hoe; subst heqE
    exact lkAlgLe_upd_dec1_share hFr hPinBase hPin hRge hSt horig0 hm hQ
  · rw [ite_eq_right hsame]
    have hixLive : LkLiveObjAtH H ix := by
      rcases hix with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
      · exact Or.inr (Or.inl (by
          unfold isTaggedScalar lkBox
          have h0 : ((BitVec.ofNat 64 idxN <<< (1 : Nat)) &&& 1#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (0#64 : BitVec 64).toNat = 0 from rfl,
              Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.pow_one]; omega
          rw [BitVec.and_or_distrib_right, h0]; decide))
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp
    refine lkAlgLe_inc hSt (liveNameIn_liveObjAt_i hsn) hm fun m1 hle1 hSt1 hm1 => ?_
    refine lkAlgLe_inc hSt1 (by
      rcases hixLive with rfl | h1 | ⟨o, ho⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h1)
      · obtain ⟨o', ho', _⟩ := hle1 ix o trivial ho; exact Or.inr (Or.inr ⟨o', ho'⟩)) hm1
      fun m2 hle2 hSt2 hm2 => ?_
    have h12 := hle1.trans hle2
    have hSwap : rcAdd1 (rcAdd1 (rcAdd1 R ne) sn) ix = rcAdd1 (rcAdd1 (rcAdd1 R sn) ix) ne := by
      funext q; simp only [rcAdd1]; omega
    exact lkAlgLe_expr_mk_proj hFr hPinBase (lkHeapPin_incAtN ix (lkHeapPin_incAtN sn hPin)) hRge
      (hSwap ▸ hSt2) (liveNameIn_mono h12 hsn)
      (liveNatIn_mono h12 hix) (liveExprIn_mono h12 hne) hm2
      fun r H3 m3 hPin3 hle3 _ hSt3 hm3 hr =>
        hQ r H3 m3 hPin3
          (lkAlgLe_upd_trans_inc hSt (fun q => by simp only [rcAdd1]; omega) h12 hle3)
          hSt3 hm3 fun hr0 => (hr hr0).2


theorem lkRepCacheBuf_le_destroy {M : Nat} {rt craw : BitVec 64}
    {H0 H : LkHeapMap} {R_pin0 R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed (if cb.es = craw then ext else ext.erase cb.es)
      (region craw 408 ⋆ F))
    (hPinBase : LkPinBase H0 R_pin0) (hPin : LkHeapPin H0 H) (hRge : ∀ q, R_pin0 q ≤ R q)
    (hSt : LkAlgHeapInvLe M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : lkRepCacheWfOn cb ext H f)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ H' m', LkHeapPin H0 H' → LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (if cb.es = craw then ext else ext.erase cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') :
    lkRepCacheDestroyExtSpec (rt, craw, ()) m Q X := by
  let Fc := cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
    cell64 (craw + 400#64) cb.len
  let Rrest : Mem 64 → Prop :=
    if cb.es = craw then F
    else region craw 384 ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24) ⋆ F
  have hcbSp : ∀ {H1 : LkHeapMap} {m1}, (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆
      cb.mem ⋆ F) m1 → (lkRepEntriesMem cb.es cb.slots ⋆ Fc ⋆
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest)) m1 := fun {H1 m1} hm1 => by
    unfold LkRepCacheBuf.mem at hm1; dsimp only [Fc, Rrest]
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1 ⊢
      have h1 : lkRepEntriesMem craw cb.slots = lkRepEntriesMem cb.es cb.slots :=
        congrArg (fun x => lkRepEntriesMem x cb.slots) hc.symm
      rw [h1] at hm1; fperm hm1
    · rw [ite_eq_right hc] at hm1 ⊢; fperm hm1
  have hFrLoop : ∀ (xs : List LkRepEntryVal), xs.length = cb.slots.length →
      LkExtFramed ext (lkRepEntriesMem cb.es xs ⋆ Fc ⋆ Rrest) := fun xs hlen => by
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hFr; dsimp only [Rrest]; rw [ite_eq_left hc]
      intro p c hp m1 hm1
      have h16 := hcb.2.2.2.2.2.1 hc
      have hreg := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := xs) (by omega)
        (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ (Fc ⋆ F)) m1)
      rw [hc, hlen, h16] at hreg
      exact hFr p c hp m1 (craw_reg408_i (by dsimp only [Fc] at hreg; fperm hreg))
    · rw [ite_eq_right hc] at hFr; dsimp only [Rrest]; rw [ite_eq_right hc]
      obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
      have hExtEq : ext = (ext.erase cb.es).insert cb.es cb.spilledCap := by
        funext q; by_cases hq : q = cb.es
        · subst hq; simp [AllocMap.insert, hspExt]
        · simp [AllocMap.insert, AllocMap.erase, hq]
      rw [hExtEq]; intro p c hp m1 hm1
      by_cases hpe : p = cb.es
      · subst hpe
        have hr1 := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := xs)
          (by have := hcb.2.2.2.1; omega) (by fperm hm1 : (lkRepEntriesMem cb.es xs ⋆ _) m1)
        rw [hlen] at hr1
        have hr2 : (region cb.es cb.spilledCap ⋆ (region craw 384 ⋆ Fc ⋆ F)) m1 := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hr1
        exact sep_mem_of_left hr2 (fun _ => region_mem_base (by have := hcb.2.2.1; omega))
      · rw [AllocMap.insert_ne _ hpe] at hp
        have hr408 := craw_reg408_i (P := F ⋆ lkRepEntriesMem cb.es xs ⋆
          region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
            (cb.spilledCap - cb.slots.length * 24)) (by dsimp only [Fc] at hm1; fperm hm1)
        exact sep_mem_of_left (by fperm hr408 : ((region craw 408 ⋆ F) ⋆ _) m1) (hFr p c hp)
  dsimp only [lkRepCacheDestroyExtSpec]
  refine ⟨cb.es, cb.mask, cb.len, LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Rrest, ?_⟩
  rw [ite_eq_right hcb.2.2.2.2.1]
  refine ⟨cb.slots, hcb.1, by have := hcb.2.2.2.1; omega, hcbSp hm, ?_⟩
  have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1 fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have hloop : ∀ (pref rest : List LkRepEntryVal) (Hk : LkHeapMap) (mk : Mem 64),
      pref.length + rest.length = cb.slots.length →
      LkHeapPin H0 Hk → LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
      LkAlgHeapInvLe M Hk (fun q => R q + lkRepSlotRc rest q) →
      (lkRepEntriesMem cb.es (pref ++ rest) ⋆ Fc ⋆
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ Rrest)) mk →
      lkRepDestroySlotsExtSpec rt cb.es Fc pref rest mk fun m1 =>
        if cb.es = craw then ∃ R1 : Mem 64 → Prop, (Fc ⋆ R1) m1 ∧ ∀ m',
          (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
           cell64 (craw + 400#64) 0#64 ⋆ R1) m' → Q () m'
        else c0MheapFreeSpec (rt, cb.es, ()) m1 (fun _ m2 => ∃ R2 : Mem 64 → Prop, (Fc ⋆ R2) m2 ∧
          ∀ m', (cell64 (craw + 384#64) craw ⋆ cell64 (craw + 392#64) 15#64 ⋆
            cell64 (craw + 400#64) 0#64 ⋆ R2) m' → Q () m') (fun _ _ _ _ => False) := by
    intro pref rest; induction rest generalizing pref with
    | nil =>
      intro Hk mk hlen hPink hlek hStk hmk
      have hR0 : (fun q => R q + lkRepSlotRc [] q) = R := by funext q; simp [lkRepSlotRc]
      rw [hR0] at hStk; rw [List.append_nil] at hmk
      unfold lkRepDestroySlotsExtSpec; dsimp only; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]
        have h16 := hcb.2.2.2.2.2.1 hc; dsimp only [Rrest] at hmk; rw [ite_eq_left hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := pref) (by omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [hc, show pref.length = 16 by simp at hlen; omega] at hreg
        refine ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region craw 384 ⋆ F,
          by fperm hreg, fun m' hm' => ?_⟩
        exact hQ Hk m' hPink hlek hStk
          (by rw [ite_eq_left hc]; have := craw_reg408_i (by fperm hm'); fperm this)
      · rw [ite_eq_right hc]; obtain ⟨hspLe, hspLt, hspExt⟩ := hcb.2.2.2.2.2.2.1 hc
        dsimp only [Rrest] at hmk; rw [ite_eq_right hc] at hmk
        have hreg := lkRepEntriesMem_to_reg_i (p := cb.es) (xs := pref)
          (by have := hcb.2.2.2.1; simp at hlen; omega)
          (by fperm hmk : (lkRepEntriesMem cb.es pref ⋆ _) mk)
        rw [show pref.length = cb.slots.length by simp at hlen; omega] at hreg
        have hregSp : (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ region cb.es cb.spilledCap ⋆
            (Fc ⋆ region craw 384 ⋆ F)) mk := by
          rw [region_split_at (p := cb.es) (a := cb.slots.length * 24) (b := cb.spilledCap)
            hspLe (by omega)]; fperm hreg
        have hFrF : LkExtFramed (ext.erase cb.es) (Fc ⋆ region craw 384 ⋆ F) := by
          rw [ite_eq_right hc] at hFr; intro p c hp m1 hm1
          exact hFr p c hp m1 (craw_reg408_i (by dsimp only [Fc] at hm1; fperm hm1))
        refine lkTwoZoneExt_free_buf hcb.2.2.2.2.1 (by have := hcb.2.2.1; omega) hspExt hFrF
          hregSp fun m2 hm2 => ⟨LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.erase cb.es) ⋆
            region craw 384 ⋆ F, by fperm hm2, fun m' hm' =>
            hQ Hk m' hPink hlek hStk
              (by rw [ite_eq_right hc]; have := craw_reg408_i (by fperm hm'); fperm this)⟩
    | cons ent rest ih =>
      intro Hk mk hlen hPink hlek hStk hmk; unfold lkRepDestroySlotsExtSpec
      by_cases hk0 : ent.key = 0#64
      · rw [ite_eq_left hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            (fun q => R q + lkRepSlotRc rest q) := by
          funext q; simp [lkRepSlotRc, hk0]
        rw [hEqRc] at hStk
        exact ih (pref ++ [ent]) Hk mk (by simp at hlen ⊢; omega) hPink hlek hStk
          (by simpa [List.append_assoc] using hmk)
      · rw [ite_eq_right hk0]
        have hEqRc : (fun q => R q + lkRepSlotRc (ent :: rest) q) =
            rcAdd1 (fun q => R q + lkRepSlotRc rest q) ent.val := by
          funext q; simp only [lkRepSlotRc, ite_eq_right hk0, rcAdd1, rcUnit]; omega
        refine lkAlgLe_dec_pin (hFrLoop (pref ++ ent :: rest) (by simp at hlen ⊢; omega))
          hPinBase hPink (fun q => Nat.le_trans (hRge q) (Nat.le_add_right _ _))
          (hEqRc ▸ hStk) (by fperm hmk) fun _ H1 m1 hPin1 hle1 _ hSt1 hm1 => ?_
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => by unfold rcSupp at h ⊢; dsimp only at h ⊢; omega) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ⟨LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ Rrest, by fperm hm1, fun m2 hm2 =>
          ih (pref ++ [⟨0#64, ent.offset, ent.pad, 1#64⟩]) H1 m2 (by simp at hlen ⊢; omega)
            hPin1 (hlek.trans hle1') hSt1 (by simpa [List.append_assoc] using hm2)⟩
  exact hloop [] cb.slots H m (by simp) hPin (LkHeapLeOn.refl _ H) hSt (by simpa using hcbSp hm)

theorem lkRepCacheBuf_le_insert {M : Nat} {rt craw key val : BitVec 64} {off : BitVec 32}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {cb : LkRepCacheBuf craw}
    {e : LkExpr} {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcExt : ext craw ≠ none)
    (hFrSpill : cb.es ≠ craw → LkExtFramed (ext.erase cb.es)
      (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
       cell64 (craw + 400#64) cb.len ⋆ F))
    (hSt : LkAlgHeapInvLe M H (fun q => R q + lkRepSlotRc cb.slots q))
    (hcb : lkRepCacheWfOn cb ext H f)
    (he : LiveExprIn H key e) (hv : LiveExprIn H val (f off.toNat e))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r H' ext' (cb' : LkRepCacheBuf craw) m',
      LkHeapPin H H' →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
        (cb'.es ≠ craw ∧ ext cb'.es = none ∧
         ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) →
      lkRepCacheWfOn cb' ext' H' f →
      (∀ ent ∈ cb'.slots, ent.key ≠ 0#64 →
        (∃ e' ∈ cb.slots, e'.key = ent.key) ∨ ent.key = key) →
      LkAlgHeapInvLe M H' (fun q => R q + lkRepSlotRc cb'.slots q) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext' ⋆ cb'.mem ⋆ F) m' → Q (r, ()) m') :
    lkRepCacheInsertRcSpec (rt, craw, key, off, val, ()) m Q X := by
  have hk0 : key ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he).1
  dsimp only [lkRepCacheInsertRcSpec]; rw [ite_eq_right hk0]
  have hAfter : ∀ (ext1 : AllocMap) (cb1 : LkRepCacheBuf craw) (m1 : Mem 64),
      ((cb1.es = cb.es ∧ ext1 = ext) ∨
        (cb1.es ≠ craw ∧ ext cb1.es = none ∧
         ext1 = (if cb.es = craw then ext else ext.erase cb.es).insert cb1.es cb1.spilledCap)) →
      lkRepCacheWfOn cb1 ext1 H f →
      (∀ ent ∈ cb1.slots, ent.key ≠ 0#64 → ∃ e' ∈ cb.slots, e'.key = ent.key) →
      (∀ q, lkRepSlotRc cb1.slots q = lkRepSlotRc cb.slots q) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ cb1.mem ⋆ F) m1 →
      lkRepInsertAfterGrowRcSpec rt craw key off val m1 Q :=
    fun ext1 cb1 m1 hExt1 hcb1 hKsub hRc1 hm1 => by
    let R1 : Mem 64 → Prop :=
      if cb1.es = craw then F
      else region craw 384 ⋆
        region (cb1.es + BitVec.ofNat 64 (cb1.slots.length * 24))
          (cb1.spilledCap - cb1.slots.length * 24) ⋆ F
    have hsp1 : ∀ {H' : LkHeapMap} {slots' : List LkRepEntryVal} {len' : BitVec 64} {m'},
        slots'.length = cb1.slots.length →
        ((LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆
          ({ cb1 with slots := slots', len := len' } : LkRepCacheBuf craw).mem ⋆ F) m' ↔
         (cell64 (craw + 384#64) cb1.es ⋆ cell64 (craw + 392#64) cb1.mask ⋆
          cell64 (craw + 400#64) len' ⋆ lkRepEntriesMem cb1.es slots' ⋆
          (LkTwoZoneExtInv rt H' LkPersistMap.empty ext1 ⋆ R1)) m') :=
      fun {H' slots' len' m'} hsl => by
      unfold LkRepCacheBuf.mem; dsimp only [R1]; by_cases hc : cb1.es = craw
      · rw [ite_eq_left hc, ite_eq_left hc, hc]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
      · rw [ite_eq_right hc, ite_eq_right hc, hsl]; exact ⟨fun h => by fperm h, fun h => by fperm h⟩
    have hSt1 : LkAlgHeapInvLe M H (fun q => R q + lkRepSlotRc cb1.slots q) := by
      have hEq : (fun q => R q + lkRepSlotRc cb1.slots q) =
          (fun q => R q + lkRepSlotRc cb.slots q) := by funext q; rw [hRc1 q]
      exact hEq ▸ hSt
    refine ⟨cb1.es, cb1.mask, cb1.len, cb1.slots,
      LkTwoZoneExtInv rt H LkPersistMap.empty ext1 ⋆ R1,
      hcb1.1, by have := hcb1.2.2.2.1; omega, (hsp1 rfl).mp hm1, ?_⟩
    cases hp : lkRepProbeInsert cb1.slots cb1.mask.toNat key off
        ((lkRepHash key off &&& cb1.mask).toNat) cb1.slots.length with
    | none =>
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) hExt1 hcb1
        (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
    | some p =>
      rcases p with ⟨idx, mv⟩; cases mv with
      | some _ =>
        exact hQ 1#64 H ext1 cb1 m1 (lkHeapPin_refl H) hExt1 hcb1
          (fun ent hE hk => Or.inl (hKsub ent hE hk)) hSt1 hm1
      | none =>
        obtain ⟨hidxLt, hkey0⟩ := lkRepProbeInsert_some_none_i hp
        refine lkAlgLe_inc hSt1 (liveExprIn_liveObjAt hv) (by fperm hm1) fun m2 hle2 hSt2 hm2 => ?_
        refine ⟨LkTwoZoneExtInv rt _ LkPersistMap.empty ext1 ⋆ R1,
          (hsp1 rfl).mp (by fperm hm2), fun m3 hm3 => ?_⟩
        let cb2 : LkRepCacheBuf craw :=
          { cb1 with len := cb1.len + 1#64, slots := cb1.slots.set idx ⟨key, off, 0#32, val⟩ }
        have hRc2 : rcAdd1 (fun q => R q + lkRepSlotRc cb1.slots q) val =
            (fun q => R q + lkRepSlotRc cb2.slots q) := by
          funext q; dsimp only [cb2]; rw [lkRepSlotRc_set_zero hidxLt hkey0 q, ite_eq_right hk0]
          simp only [rcAdd1, rcUnit]; omega
        have hcb2 : lkRepCacheWfOn cb2 ext1 (H.incAtN val 1) f := by
          rcases hcb1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
          refine ⟨by simpa [cb2] using a1, by simpa [cb2] using a2, by simpa [cb2] using a3,
            by simpa [cb2] using a4, a5, by simpa [cb2] using a6, by simpa [cb2] using a7,
            fun ent hE hk => (list_mem_set_i hE).elim (fun h0 =>
              let ⟨e', heK, heV⟩ := a8 ent h0 hk
              ⟨e', liveExprIn_mono hle2 heK, liveExprIn_mono hle2 heV⟩)
              fun he' => he' ▸ ⟨e, liveExprIn_mono hle2 he, liveExprIn_mono hle2 hv⟩⟩
        exact hQ 1#64 _ ext1 cb2 m3 (lkHeapPin_incAtN val (lkHeapPin_refl H)) hExt1 hcb2
          (fun ent hE hk => (list_mem_set_i hE).elim
            (fun h0 => Or.inl (hKsub ent h0 hk)) (fun he => Or.inr (he ▸ rfl)))
          (hRc2 ▸ hSt2) ((hsp1 (by simp)).mpr hm3)
  have hHdr0 : ∃ R0, (cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆ R0) m := by
    unfold LkRepCacheBuf.mem at hm; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm; exact ⟨_, by fperm hm⟩
    · rw [ite_eq_right hc] at hm; exact ⟨_, by fperm hm⟩
  obtain ⟨R0, hR0⟩ := hHdr0; refine ⟨cb.mask, cb.len, R0, hR0, ?_⟩
  by_cases hneed : (cb.mask + 1#64).ult ((cb.len + 1#64) * 2#64) = true
  · rw [ite_eq_left hneed]
    refine ⟨H, ext, cb, F, hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcExt,
      hcb.2.2.2.2.2.1, fun hne => let ⟨a, b, c⟩ := hcb.2.2.2.2.2.2.1 hne; ⟨a, b, c, hFrSpill hne⟩,
      hm, fun gr ext1 cb1 m1 hgr0 hgr1 hm1 => ?_⟩
    dsimp only; by_cases hg0 : gr = 0#64
    · rw [ite_eq_left hg0]; obtain ⟨rfl, rfl⟩ := hgr0 hg0
      exact hQ 0#64 H ext1 cb1 m1 (lkHeapPin_refl H) (Or.inl ⟨rfl, rfl⟩) hcb
        (fun ent hE _ => Or.inl ⟨ent, hE, rfl⟩) hSt hm1
    · rw [ite_eq_right hg0]
      obtain ⟨_, hes1, hneC1, hExtNone1, hm1', hpow1, hlen1, hmax1, _, hspLe1, hspLt1, hExtEq1,
        hsub1, hrc1⟩ := hgr1 hg0
      have hcb1 : lkRepCacheWfOn cb1 ext1 H f :=
        ⟨hm1', hpow1, by have := hcb.2.2.1; omega, hmax1, hes1, fun h => absurd h hneC1,
          fun _ => ⟨hspLe1, hspLt1, by rw [hExtEq1, AllocMap.insert_self]⟩,
          fun ent hE hk => let ⟨e', he'M, hkE, hoE, hvE⟩ := hsub1 ent hE hk
            let ⟨e0, h1, h2⟩ := hcb.2.2.2.2.2.2.2 e' he'M (by rw [hkE]; exact hk)
            ⟨e0, hkE ▸ h1, hoE ▸ hvE ▸ h2⟩⟩
      exact hAfter ext1 cb1 m1 (Or.inr ⟨hneC1, hExtNone1, hExtEq1⟩) hcb1
        (fun ent hE hk => let ⟨e', hm', hk', _, _⟩ := hsub1 ent hE hk; ⟨e', hm', hk'⟩) hrc1 hm1
  · rw [ite_eq_right hneed]
    exact hAfter ext cb m (Or.inl ⟨rfl, rfl⟩) hcb (fun ent hE _ => ⟨ent, hE, rfl⟩) (fun _ => rfl) hm


/-- Inclusive-MPZ `lk_tc_mk_dont_care` on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`! -/
theorem lkAlgLe_tc_mk_dont_care {M : Nat} {rt : BitVec 64}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext F) (hSt : LkAlgHeapInvLe M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', H ⊆_heap H' → LkFreshRcOk H H' (if r = 0#64 then [] else [r]) →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr ∧ lkExprLC lkDontCareExpr) → Q (r, ()) m') :
    lkTcMkDontCareExtSpec (rt, ()) m Q X := by
  dsimp only [lkTcMkDontCareExtSpec]
  have hFr0 : LkFreshRcOk H H [1#64] :=
    lkFreshRcOk_add_scalar (Or.inr (by decide)) (lkFreshRcOk_init hm)
  refine lkFresh_mkConstStr1_step (by decide) hFr hSt.2.2.2.2.2.1 hFr0 (us := []) rfl
    (fun _ h => by cases h) hm fun p H' m' hres => ?_
  rcases hres with ⟨rfl, hFr', hm'⟩ | ⟨hp0, hle, hFr', hExpr, hm'⟩
  · have hle' := lkFreshRcOk_to_heapLe hFr'
    have hR0 : (fun q => R q + ([] : List (BitVec 64)).count q) = R := by funext q; simp
    have hSt' := hR0 ▸ lkAlgLe_freshRcOk_to_algLe hSt hFr'
    exact hQ 0#64 H' m' hle' (by rw [ite_eq_left rfl]; exact hFr')
      (by rw [ite_eq_left rfl]; exact hSt') hm' fun h => absurd rfl h
  · have hR1 : (fun q => R q + ([p] : List (BitVec 64)).count q) = rcAdd1 R p := by
      funext q; simp only [rcAdd1, List.count_singleton, beq_iff_eq]
      by_cases hqp : q = p
      · subst hqp; simp
      · have hne : p ≠ q := Ne.symm hqp; simp [hqp, hne]
    have hSt' := hR1 ▸ lkAlgLe_freshRcOk_to_algLe hSt hFr'
    exact hQ p H' m' hle (by rw [ite_eq_right hp0]; exact hFr')
      (by rw [ite_eq_right hp0]; exact hSt') hm' fun _ => ⟨hExpr, rfl⟩

/-- Inclusive-MPZ `lk_tc_obj_vec_free`: drops every pointer in `xs` and frees `data`! -/
theorem lkAlgLe_tc_obj_vec_free {M : Nat} {rt data size : BitVec 64} {capB : Nat}
    {xs : List (BitVec 64)} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (rcAddList R xs))
    (hsz : size.toNat = xs.length)
    (hBuf : (data = 0#64 ∧ xs = [] ∧ (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) ∨
      (data ≠ 0#64 ∧ ext data = none ∧ 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧ 0 < capB ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert data capB) ⋆
         array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
         F) m))
    (hQ : ∀ H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' → LkAlgHeapInvLe M H' R →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q () m') :
    lkTcObjVecFreeExtSpec (rt, data, size, ()) m Q X := by
  dsimp only [lkTcObjVecFreeExtSpec]
  rcases hBuf with ⟨rfl, rfl, hm0⟩ | ⟨hd0, hExtNone, hcapGe, hcapLt, hcapPos, hm0⟩
  · rw [ite_eq_left rfl]; exact hQ H m (LkHeapLeOn.refl _ H) hSt hm0
  · rw [ite_eq_right hd0]; refine ⟨by omega, ?_⟩
    have hFrBuf : LkExtFramed (ext.insert data capB)
        (array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
         F) :=
      lkExtFramed_insert (fun m1 hm1 => by
        have hreg : (region data capB ⋆ emp) m1 := by
          have h1 := array64_to_region_c (p := data) (xs := xs) (by omega)
            (by fperm hm1 : (array64 data xs ⋆ _) m1)
          have hsp := region_split_at (p := data) (a := 8 * xs.length) (b := capB) hcapGe (by omega)
          rw [hsp]; fperm h1
        exact sep_mem_of_left hreg (fun _ => region_mem_base hcapPos)) hFr
    have hloop : ∀ (k : Nat) (Hk : LkHeapMap) (mk : Mem 64),
        k ≤ xs.length → LkAlgHeapInvLe M Hk (rcAddList R (xs.drop k)) →
        LkHeapLeOn (HeapReach H (rcSupp R)) H Hk →
        (LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.insert data capB) ⋆
         array64 data xs ⋆ region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
         F) mk →
        lkTcObjVecDecExtLoop rt data k (xs.length - k)
          (lkCps c0MheapFreeSpec (rt, data, ()) Q) mk := by
      intro k; induction hn : xs.length - k generalizing k with
      | zero =>
        intro Hk mk hkle hStk hlek hmk
        have hkEq : k = xs.length := by omega
        rw [hkEq, List.drop_length, rcAddList_nil] at hStk
        unfold lkTcObjVecDecExtLoop lkCps
        have hmReg : (LkTwoZoneExtInv rt Hk LkPersistMap.empty (ext.insert data capB) ⋆
            region data capB ⋆ F) mk := by
          have h1 := array64_to_region_c (p := data) (xs := xs) (by omega)
            (by fperm hmk : (array64 data xs ⋆ _) mk)
          have hsp := region_split_at (p := data) (a := 8 * xs.length) (b := capB) hcapGe (by omega)
          rw [hsp]; fperm h1
        have hFrE : LkExtFramed ((ext.insert data capB).erase data) F := by
          rw [AllocMap.erase_insert_of_none hExtNone]; exact hFr
        refine lkTwoZoneExt_free_buf hd0 hcapPos (AllocMap.insert_self ext data capB) hFrE hmReg
          fun m' hm' => ?_
        rw [AllocMap.erase_insert_of_none hExtNone] at hm'
        exact hQ Hk m' hlek hStk hm'
      | succ rem ih =>
        intro Hk mk hkle hStk hlek hmk
        have hklt : k < xs.length := by omega
        unfold lkTcObjVecDecExtLoop
        obtain ⟨Rarr, hcell⟩ := array64_extract_cell_c (p := data) (xs := xs) hklt (by omega)
          (by fperm hmk : (array64 data xs ⋆ _) mk)
        have hdrop : xs.drop k = xs[k]'hklt :: xs.drop (k + 1) := List.drop_eq_getElem_cons hklt
        rw [hdrop, rcAddList_cons] at hStk
        refine ⟨xs[k]'hklt, Rarr, by rw [Nat.mul_comm] at hcell; exact hcell, ?_⟩
        refine lkAlgLe_dec hFrBuf hStk (by fperm hmk) fun _ H1 m1 hle1 _ hSt1 hm1 => ?_
        have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1
          fun q hq => hSt.2.2.2.2.2.2.2 q (Nat.lt_of_lt_of_le hq (rcAddList_ge_base R xs q))
        have hle1' : LkHeapLeOn (HeapReach H (rcSupp R)) Hk H1 :=
          hle1.anti fun q hq => heapReach_mono_root
            (fun _ h => Nat.lt_of_lt_of_le h (rcAddList_ge_base R _ _)) q
            (heapReach_of_heapLeOn hfpR hlek (fun _ h => TwoZoneReach.root h) q hq)
        exact ih (k + 1) (by omega) H1 m1 (by omega) hSt1 (hlek.trans hle1') (by fperm hm1)
    rw [hsz]; exact hloop 0 H m (Nat.zero_le _) (by simpa using hSt) (LkHeapLeOn.refl _ H) hm0


/-- Target #7 (`lk_tc_mk_app_slice`) on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`:
steals `rcAdd1 R fnOwned` and folds `args[start .. start+count)` into `lkMkAppSpine fnE slice`,
preserving `LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r)` unconditionally! -/
theorem lkAlgLe_tc_mk_app_slice {M : Nat} {rt fnOwned args start count : BitVec 64}
    {fnE : LkExpr} {ptrs : List (BitVec 64)} {argEs : List LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hFr : LkExtFramed ext (array64 args ptrs ⋆ F))
    (hSt : LkAlgHeapInvLe M H (rcAdd1 R fnOwned))
    (hfn : LiveExprIn H fnOwned fnE) (hlen : ptrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi)))
    (hbound : start.toNat + count.toNat ≤ ptrs.length) (hfit : 8 * ptrs.length < 2 ^ 64)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 args ptrs ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 args ptrs ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take count.toNat))) →
      Q (r, ()) m') :
    lkTcMkAppSliceExtSpec (rt, fnOwned, args, start, count, ()) m Q X := by
  refine ⟨by omega, ?_⟩
  have hloop : ∀ (k : Nat) (cur : BitVec 64) (Hk : LkHeapMap) (mk : Mem 64),
      k ≤ count.toNat → H ⊆_heap Hk → LkAlgHeapInvLe M Hk (rcAdd1 R cur) →
      LiveExprIn Hk cur (lkMkAppSpine fnE ((argEs.drop start.toNat).take k)) →
      (LkTwoZoneExtInv rt Hk LkPersistMap.empty ext ⋆ array64 args ptrs ⋆ F) mk →
      lkTcMkAppSliceExtLoop rt args start k (count.toNat - k) cur Q mk := by
    intro k; induction hn : count.toNat - k generalizing k with
    | zero =>
      intro cur Hk mk hkle hsub hStk hcur hmk
      have hkEq : k = count.toNat := by omega
      subst hkEq; unfold lkTcMkAppSliceExtLoop
      have hcurNe : cur ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hcur).1
      exact hQ cur Hk mk hsub.to_on (by rw [ite_eq_right hcurNe]; exact hStk) hmk
        fun _ => ⟨hsub, hcur⟩
    | succ rem ih =>
      intro cur Hk mk hkle hsub hStk hcur hmk
      have hklt : k < count.toNat := by omega
      have hidxLt : start.toNat + k < ptrs.length := by omega
      have hidxEq : (start + BitVec.ofNat 64 k) * 8#64 =
          BitVec.ofNat 64 (8 * (start.toNat + k)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨Rarr, hcell⟩ := array64_extract_cell_c (p := args) (xs := ptrs) hidxLt (by omega)
        (by fperm hmk : (array64 args ptrs ⋆ _) mk)
      unfold lkTcMkAppSliceExtLoop
      refine ⟨ptrs[start.toNat + k]'hidxLt, Rarr, by rw [hidxEq]; exact hcell, ?_⟩
      have haLive := liveExprIn_mono hsub (hargs (start.toNat + k) hidxLt)
      refine lkAlgLe_inc hStk (liveExprIn_liveObjAt haLive) (by fperm hmk)
        fun m1 hle1 hSt1 hm1 => ?_
      refine lkAlgLe_expr_mk_app hFr lkPinBase_empty (lkHeapPin_empty _) (fun _ => Nat.zero_le _)
        hSt1 (liveExprIn_mono hle1 hcur) (liveExprIn_mono hle1 haLive) hm1
        fun nxt H2 m2 _ hle2 _ hSt2 hm2 hres => ?_
      dsimp only; by_cases h0 : nxt = 0#64
      · rw [ite_eq_left h0]; subst h0
        have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hSt.2.1
          fun q hq => hSt.2.2.2.2.2.2.2 q (by unfold rcSupp rcAdd1 at *; omega)
        have h01 := hsub.trans hle1
        have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
          h01.to_on.trans (hle2.anti fun q hq =>
            heapReach_of_heapLeOn hfpR h01.to_on (fun _ h => TwoZoneReach.root h) q hq)
        exact hQ 0#64 H2 m2 hle02 hSt2 (by fperm hm2) fun h => absurd rfl h
      · rw [ite_eq_right h0]
        obtain ⟨hle12, hApp⟩ := hres h0
        have htake : (argEs.drop start.toNat).take (k + 1) =
            (argEs.drop start.toNat).take k ++ [argEs[start.toNat + k]'(hlen ▸ hidxLt)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_drop]; omega),
            List.getElem_drop, Option.toList_some]
        have hsp : lkMkAppSpine fnE ((argEs.drop start.toNat).take (k + 1)) =
            .app (lkMkAppSpine fnE ((argEs.drop start.toNat).take k))
              (argEs[start.toNat + k]'(hlen ▸ hidxLt)) := by
          rw [htake]; unfold lkMkAppSpine; simp
        rw [ite_eq_right h0] at hSt2
        exact ih (k + 1) (by omega) nxt H2 m2 (by omega) ((hsub.trans hle1).trans hle12) hSt2
          (hsp ▸ hApp) (by fperm hm2)
  exact hloop 0 fnOwned H m (Nat.zero_le _) (LkHeapLe.refl H) hSt
    (by simpa [lkMkAppSpine] using hfn) hm


end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkLiveHeapInv_of_sub
#assert_std3 lkAlgLe_expr_update_app
#assert_std3 lkAlgLe_expr_update_binder
#assert_std3 lkAlgLe_expr_update_let
#assert_std3 lkAlgLe_expr_update_mdata
#assert_std3 lkAlgLe_expr_update_proj
#assert_std3 lkRepCacheBuf_le_destroy
#assert_std3 lkRepCacheBuf_le_insert
#assert_std3 lkAlgLe_tc_mk_dont_care
#assert_std3 lkAlgLe_tc_obj_vec_free
#assert_std3 lkAlgLe_tc_mk_app_slice

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
