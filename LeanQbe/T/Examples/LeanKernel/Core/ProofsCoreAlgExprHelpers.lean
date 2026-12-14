/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs: Remaining `Core/Expr.lean` Helpers & `lk_expr_cheap_beta_reduce`

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry` FrameCalc WP soundness proofs for:
1. `lk_lit_type` (`lkLitTypeSpec`, `lk_lit_type_wp`)
2. `lk_expr_mk_arrow` (`lkExprMkArrowSpec`, `lk_expr_mk_arrow_wp`)
3. `lk_expr_consume_type_annotations` (`lkExprConsumeTypeAnnotationsSpec`,
   `lk_expr_consume_type_annotations_wp`)
4. `lk_expr_cheap_beta_reduce` (`lkExprCheapBetaReduceSpec`, `lk_expr_cheap_beta_reduce_wp`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open scoped LeanQbe.T.FC

/-! ## 0. Private Monotonicity & Byte/Region Helpers -/

private theorem lkObjTagSpec_mono {o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i32] → Mem 64 → Prop} {X1 X2}
    (h : lkObjTagSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkObjTagSpec (o, ()) m Q2 X2 := by
  dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨hdr, R, hm, hQ⟩; exact ⟨hdr, R, hm, himp _ _ hQ⟩

private theorem lkNameMkStrSpec_mono {rt pre s : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2}
    (h : lkNameMkStrSpec (rt, pre, s, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkNameMkStrSpec (rt, pre, s, ()) m Q2 X2 := by
  dsimp only [lkNameMkStrSpec] at h ⊢
  rcases h with ⟨preH, bs, regs, live, rm, R, hN, hS, hm, hOom, hQ⟩
  refine ⟨preH, bs, regs, live, rm, R, hN, hS, hm, ?_, fun p m' hp => himp _ _ (hQ p m' hp)⟩
  intro m1 hoom hm1
  refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
  exact lkDecCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3

private theorem lkExprMkConstSpec_mono {rt nm us : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2}
    (h : lkExprMkConstSpec (rt, nm, us, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkConstSpec (rt, nm, us, ()) m Q2 X2 := by
  dsimp only [lkExprMkConstSpec] at h ⊢
  rcases h with ⟨nh, ds, regs, live, rm, R, hN, hU, hm, hOom, hQ⟩
  refine ⟨nh, ds, regs, live, rm, R, hN, hU, hm, ?_, fun p m' hp => himp _ _ (hQ p m' hp)⟩
  intro m1 hoom hm1
  refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
  exact lkDecCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3

private theorem lkExprMkBinderSpec_mono {tag : Nat} {seed : BitVec 32}
    {rt nm ty body : BitVec 64} {bi : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Tup Val [i64] → Mem 64 → Prop} {X1 X2}
    (h : lkExprMkBinderSpec tag seed (rt, nm, ty, body, bi, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkBinderSpec tag seed (rt, nm, ty, body, bi, ()) m Q2 X2 := by
  dsimp only [lkExprMkBinderSpec] at h ⊢
  rcases h with ⟨tHdr, bHdr, td, bd, regs, live, rm, R, hT, hB, hm, hOom, hQ⟩
  refine ⟨tHdr, bHdr, td, bd, regs, live, rm, R, hT, hB, hm, ?_,
    fun p m' hp => himp _ _ (hQ p m' hp)⟩
  intro m1 hoom hm1
  refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
  refine lkDecCoreSpec_mono h2 fun _ m3 h3 => ?_
  exact lkDecCoreSpec_mono h3 fun _ m4 h4 => himp _ _ h4

private theorem cell8_eq_bytes (p : BitVec 64) (b : UInt8) :
    cell (t := i8) p b.toBitVec = bytes p [b] := by
  funext m'; unfold bytes cell; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
  have hto : Int.toBytes 1 (BitVec.setWidth 8 b.toBitVec).toInt = [b] := by
    have : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [UInt8.ofBitVec x] := by
      decide
    simpa using this b.toBitVec
  rw [hto]

private theorem bytes_cons_cell8 (p : BitVec 64) (b : UInt8) (rest : List UInt8)
    (hfit : rest.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: rest) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) rest) := by
  have heq : b :: rest = [b] ++ rest := rfl
  rw [heq, bytes_append_split p [b] rest 1 rfl (by simpa using hfit), ← cell8_eq_bytes]

private theorem region1_to_cell8 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 1 ⋆ F) m) : ∃ v : BitVec 8, (cell (t := i8) p v ⋆ F) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 1) hx) hm)
  exact ⟨v, hv⟩

private theorem region3_to_cells8 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 3 ⋆ F) m) :
    ∃ v0 v1 v2 : BitVec 8,
      (cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆
       cell (t := i8) (p + 2#64) v2 ⋆ F) m := by
  have h1 := region_split_at (p := p) (a := 1) (b := 3) (by decide) (by decide)
  have h2 := region_split_at (p := p + 1#64) (a := 1) (b := 2) (by decide) (by decide)
  have ha2 : p + 1#64 + 1#64 = p + 2#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, show (3 - 1 : Nat) = 2 from rfl, h2, show (2 - 1 : Nat) = 1 from rfl, ha2] at hm
  obtain ⟨v0, hm0⟩ := region1_to_cell8 (p := p)
    (F := region (p + 1#64) 1 ⋆ region (p + 2#64) 1 ⋆ F) (by fperm hm)
  obtain ⟨v1, hm1⟩ := region1_to_cell8 (p := p + 1#64)
    (F := cell (t := i8) p v0 ⋆ region (p + 2#64) 1 ⋆ F) (by fperm hm0)
  obtain ⟨v2, hm2⟩ := region1_to_cell8 (p := p + 2#64)
    (F := cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆ F) (by fperm hm1)
  exact ⟨v0, v1, v2, by fperm hm2⟩

private theorem region6_to_cells8 {p : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 6 ⋆ F) m) :
    ∃ v0 v1 v2 v3 v4 v5 : BitVec 8,
      (cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆
       cell (t := i8) (p + 2#64) v2 ⋆ cell (t := i8) (p + 3#64) v3 ⋆
       cell (t := i8) (p + 4#64) v4 ⋆ cell (t := i8) (p + 5#64) v5 ⋆ F) m := by
  have hsplit := region_split_at (p := p) (a := 3) (b := 6) (by decide) (by decide)
  rw [hsplit, show (6 - 3 : Nat) = 3 from rfl] at hm
  obtain ⟨v0, v1, v2, hm1⟩ := region3_to_cells8 (p := p)
    (F := region (p + 3#64) 3 ⋆ F) (by fperm hm)
  obtain ⟨v3, v4, v5, hm2⟩ := region3_to_cells8 (p := p + 3#64)
    (F := cell (t := i8) p v0 ⋆ cell (t := i8) (p + 1#64) v1 ⋆
      cell (t := i8) (p + 2#64) v2 ⋆ F) (by fperm hm1)
  have ha4 : p + 3#64 + 1#64 = p + 4#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : p + 3#64 + 2#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha4, ha5] at hm2
  exact ⟨v0, v1, v2, v3, v4, v5, by fperm hm2⟩

private theorem bytes2_of_cells (p : BitVec 64) (b0 b1 : UInt8) :
    bytes p [b0, b1] =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec) := by
  rw [bytes_cons_cell8 _ _ _ (by simp), ← cell8_eq_bytes]

private theorem bytes4_of_cells (p : BitVec 64) (b0 b1 b2 b3 : UInt8) :
    bytes p [b0, b1, b2, b3] =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec) := by
  rw [bytes_cons_cell8 _ _ _ (by simp), bytes_cons_cell8 _ _ _ (by simp),
    bytes_cons_cell8 _ _ _ (by simp), ← cell8_eq_bytes]
  have h2 : p + 1#64 + 1#64 = p + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 2#64 + 1#64 = p + 3#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h3]; ac_rfl

private theorem bytes7_of_cells (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : UInt8) :
    bytes p [b0, b1, b2, b3, b4, b5, b6] =
      (cell (t := i8) p b0.toBitVec ⋆ cell (t := i8) (p + 1#64) b1.toBitVec ⋆
       cell (t := i8) (p + 2#64) b2.toBitVec ⋆ cell (t := i8) (p + 3#64) b3.toBitVec ⋆
       cell (t := i8) (p + 4#64) b4.toBitVec ⋆ cell (t := i8) (p + 5#64) b5.toBitVec ⋆
       cell (t := i8) (p + 6#64) b6.toBitVec) := by
  rw [bytes_cons_cell8 _ _ _ (by simp), bytes_cons_cell8 _ _ _ (by simp),
    bytes_cons_cell8 _ _ _ (by simp), bytes_cons_cell8 _ _ _ (by simp),
    bytes_cons_cell8 _ _ _ (by simp), bytes_cons_cell8 _ _ _ (by simp), ← cell8_eq_bytes]
  have h2 : p + 1#64 + 1#64 = p + 2#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 2#64 + 1#64 = p + 3#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + 3#64 + 1#64 = p + 4#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : p + 4#64 + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : p + 5#64 + 1#64 = p + 6#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h3, h4, h5, h6]; ac_rfl

public section

/-! ## 1. `lk_lit_type` (`Core/Expr.lean:563-592`) -/

/-- Exact ASCII bytes (`"Nat"` for tag `0`, `"String"` otherwise) written by `lk_lit_type`. -/
@[expose] def lkLitTypeBytes (tag : BitVec 32) : List UInt8 :=
  if tag = 0#32 then [78, 97, 116] else [83, 116, 114, 105, 110, 103]

/-- Pure `LkExpr` denoting the type of an `LkLiteral` (`Expr.const `Nat []` / `` `String []``). -/
@[expose] def lkLitTypePure : LkLiteral → LkExpr
  | .natVal _ => .const (.str .anonymous [78, 97, 116]) []
  | .strVal _ => .const (.str .anonymous [83, 116, 114, 105, 110, 103]) []

/-- Freshly allocated ASCII `LkHeapObj` for `bs` (`sz = arrCap = bs.length + 1`,
`utf8Len = bs.length`, NUL-terminated `bs ++ [0]`). -/
@[expose] def lkFreshAsciiStrObj (bs : List UInt8) (cap : Nat) : LkHeapObj :=
  { hdr := lkMkStringHdr
    cap := cap
    pay := .string (bs.length + 1) (bs.length + 1) bs.length (bs ++ [0]) }

/-- Full WP specification of `lk_lit_type(rt, lit)`: inspects `lk_obj_tag(lit)`, allocates exact
`"Nat"` or `"String"` `LkHeapObj`, builds `Name.str .anonymous _`, and builds `Expr.const _ []`,
propagating OOM (`0`) cleanly at every allocation point. -/
@[expose] def lkLitTypeSpec : Spec [i64, i64] [i64] :=
  fun (rt, lit, ()) m Q _ =>
    lkObjTagSpec (lit, ()) m
      (fun (tag, ()) m0 =>
        let bs := lkLitTypeBytes tag
        let total := 32 + (bs.length + 1)
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m0 ∧
          (∀ m1, MultiMayOom regs total →
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
            Q (0#64, ()) m1) ∧
          (∀ (s : BitVec 64) (regs1 : List RegionEntry) (capS : Nat) (m2 : Mem 64),
            SameRegionsGeom regs regs1 →
            s ≠ 0#64 → s.toNat % 16 = 0 → isTaggedScalar s = false →
            total ≤ capS → capS = allocCap total →
            16 ≤ capS → capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live s = none →
            (MultiHeapInv rt regs1 (live.insert s capS) ⋆
             lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
             LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R) m2 →
            lkNameMkStrSpec (rt, 1#64, s, ()) m2
              (fun (nm, ()) m3 =>
                if nm = 0#64 then
                  Q (0#64, ()) m3
                else
                  lkExprMkConstSpec (rt, nm, 1#64, ()) m3 Q (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)))
      (fun _ _ _ _ => False)

theorem lk_lit_type_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec) :
    ∀ xs m Q X, lkLitTypeSpec xs m Q X → Func.wp Γ lk_lit_type.body xs m Q X := by
  dsimp [lk_lit_type]; rintro ⟨rt, lit, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_lit_type_body; dsimp only [lkLitTypeSpec] at hspec
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun s => s)
    (fun s m2 =>
      lkNameMkStrSpec (rt, 1#64, s, ()) m2
        (fun (nm, ()) m3 =>
          if nm = 0#64 then Q (0#64, ()) m3
          else lkExprMkConstSpec (rt, nm, 1#64, ()) m3 Q (fun _ _ _ _ => False))
        (fun _ _ _ _ => False))
    ?_ ?_
  · rintro _J s m2 hnm
    dsimp only [Blocks.get]
    apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
    refine lkNameMkStrSpec_mono hnm (fun (nm, ()) m3 h3 => ?_)
    dsimp only at h3
    by_cases h0 : nm = 0#64
    · rw [ite_eq_left h0] at h3; subst h0; sym => fsteps
    · rw [ite_eq_right h0] at h3
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hMkConst; dsimp only [vals, Arg.val]
          refine lkExprMkConstSpec_mono h3 (fun (res, ()) m4 hQ4 => ?_)
          exact hQ4
  · intro J hJ
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine lkObjTagSpec_mono hspec (fun (tag, ()) m0 h0 => ?_)
    dsimp only at h0
    rcases h0 with ⟨regs, live, rm, R, hm0, hOom, hCont⟩
    by_cases hnat : tag = 0#32
    · subst hnat
      have hbs : lkLitTypeBytes 0#32 = [78, 97, 116] := rfl
      rw [hbs] at hOom hCont
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
          rw [ite_eq_right (by decide)]
          refine ⟨regs, live, rm, R, hm0, fun s m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs1, capS, hgeom, hs_ne, hs_al, hs_ns, hle, hac, h16, hcal, hfit, hnone, hm1⟩
          · have hQ0 := hOom m1 hoom hm1
            sym => fsteps; tactic => exact hQ0
          · let rm1 : LkRtMeta :=
              { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            have hm1s : (region (s + 32#64) 3 ⋆
                (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
                 LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
                 cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
                 cell (t := i8) (s + 32#64 + 3#64) 0#8 ⋆
                 region (s + 36#64) (capS - 36) ⋆ R)) m1 := by
              change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
                LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
                cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆ cell64 (s + 24#64) 3#64 ⋆
                region (s + 32#64) 3 ⋆ cell (t := i8) (s + 32#64 + 3#64) 0#8 ⋆
                region (s + 36#64) (capS - 36) ⋆ R) m1 at hm1
              fperm hm1
            obtain ⟨v0, v1, v2, hm1'⟩ := region3_to_cells8 hm1s
            have hadd0 : s + 32#64 + 0#64 = s + 32#64 := BitVec.add_zero _
            clear hm1 hm1s
            sym =>
              fsteps
              tactic =>
                rename_i m2 hm2
                have hm2' :
                    (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
                     lkRtMetaMem rt rm1 ⋆
                     LkHeapObj.atPtr s (lkFreshAsciiStrObj [78, 97, 116] capS) ⋆ R) m2 := by
                  unfold LkHeapObj.atPtr lkFreshAsciiStrObj LkObjPayload.atPtr
                  simp only [List.cons_append, List.nil_append, List.length]
                  rw [bytes4_of_cells]
                  change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
                    lkRtMetaMem rt rm1 ⋆
                    (LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
                     (cell64 (s + 8#64) 4#64 ⋆ cell64 (s + 16#64) 4#64 ⋆
                      cell64 (s + 24#64) 3#64 ⋆
                      (cell (t := i8) (s + 32#64) 78#8 ⋆
                       cell (t := i8) (s + 32#64 + 1#64) 97#8 ⋆
                       cell (t := i8) (s + 32#64 + 2#64) 116#8 ⋆
                       cell (t := i8) (s + 32#64 + 3#64) 0#8) ⋆
                      region (s + 36#64) (capS - 36))) ⋆ R) m2
                  framecalc using hm2
                exact hCont s regs1 capS m2 hgeom hs_ne hs_al hs_ns hle hac h16 hcal
                  hfit hnone hm2'
    · have hbs : lkLitTypeBytes tag = [83, 116, 114, 105, 110, 103] := by
        unfold lkLitTypeBytes; rw [ite_eq_right hnat]
      rw [hbs] at hOom hCont
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
          rw [ite_eq_right (by decide)]
          refine ⟨regs, live, rm, R, hm0, fun s m1 hres => ?_⟩
          rcases hres with ⟨rfl, hoom, hm1⟩ |
              ⟨regs1, capS, hgeom, hs_ne, hs_al, hs_ns, hle, hac, h16, hcal, hfit, hnone, hm1⟩
          · have hQ0 := hOom m1 hoom hm1
            sym => fsteps; tactic => exact hQ0
          · let rm1 : LkRtMeta :=
              { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
            have hm1s : (region (s + 32#64) 6 ⋆
                (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
                 LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
                 cell64 (s + 8#64) 7#64 ⋆ cell64 (s + 16#64) 7#64 ⋆ cell64 (s + 24#64) 6#64 ⋆
                 cell (t := i8) (s + 32#64 + 6#64) 0#8 ⋆
                 region (s + 39#64) (capS - 39) ⋆ R)) m1 := by
              change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
                LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
                cell64 (s + 8#64) 7#64 ⋆ cell64 (s + 16#64) 7#64 ⋆ cell64 (s + 24#64) 6#64 ⋆
                region (s + 32#64) 6 ⋆ cell (t := i8) (s + 32#64 + 6#64) 0#8 ⋆
                region (s + 39#64) (capS - 39) ⋆ R) m1 at hm1
              fperm hm1
            obtain ⟨v0, v1, v2, v3, v4, v5, hm1'⟩ := region6_to_cells8 hm1s
            have hadd0 : s + 32#64 + 0#64 = s + 32#64 := BitVec.add_zero _
            clear hm1 hm1s
            sym =>
              fsteps
              tactic =>
                rename_i m2 hm2
                have hm2' :
                    (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
                     lkRtMetaMem rt rm1 ⋆
                     LkHeapObj.atPtr s (lkFreshAsciiStrObj [83, 116, 114, 105, 110, 103] capS) ⋆
                     R) m2 := by
                  unfold LkHeapObj.atPtr lkFreshAsciiStrObj LkObjPayload.atPtr
                  simp only [List.cons_append, List.nil_append, List.length]
                  rw [bytes7_of_cells]
                  change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
                    lkRtMetaMem rt rm1 ⋆
                    (LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
                     (cell64 (s + 8#64) 7#64 ⋆ cell64 (s + 16#64) 7#64 ⋆
                      cell64 (s + 24#64) 6#64 ⋆
                      (cell (t := i8) (s + 32#64) 83#8 ⋆
                       cell (t := i8) (s + 32#64 + 1#64) 116#8 ⋆
                       cell (t := i8) (s + 32#64 + 2#64) 114#8 ⋆
                       cell (t := i8) (s + 32#64 + 3#64) 105#8 ⋆
                       cell (t := i8) (s + 32#64 + 4#64) 110#8 ⋆
                       cell (t := i8) (s + 32#64 + 5#64) 103#8 ⋆
                       cell (t := i8) (s + 32#64 + 6#64) 0#8) ⋆
                      region (s + 39#64) (capS - 39))) ⋆ R) m2
                  framecalc using hm2
                exact hCont s regs1 capS m2 hgeom hs_ne hs_al hs_ns hle hac h16 hcal
                  hfit hnone hm2'

/-! ## 2. `lk_expr_mk_arrow` (`Core/Expr.lean:596-611`) -/

/-- Pure `LkExpr` for `mk_arrow dom body` (`forallE `a dom body .default`). -/
@[expose] def lkExprMkArrowPure (dom body : LkExpr) : LkExpr :=
  .forallE (.str .anonymous [97]) dom body .default

/-- Full WP specification of `lk_expr_mk_arrow(rt, dom, body)`: allocates exact `"a"` `LkHeapObj`,
builds `Name.str .anonymous "a"`, and calls `lk_expr_mk_forall(..., LK_BI_DEFAULT)`, performing
exact `lk_dec(rt, dom); lk_dec(rt, body)` OOM rollback on either allocation failure. -/
@[expose] def lkExprMkArrowSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, dom, body, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 34 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, dom, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, body, ()) m2
              (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ (s : BitVec 64) (regs1 : List RegionEntry) (capS : Nat) (m2 : Mem 64),
        SameRegionsGeom regs regs1 →
        s ≠ 0#64 → s.toNat % 16 = 0 → isTaggedScalar s = false →
        34 ≤ capS → capS = allocCap 34 →
        16 ≤ capS → capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live s = none →
        (MultiHeapInv rt regs1 (live.insert s capS) ⋆
         lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
         LkHeapObj.atPtr s (lkFreshAsciiStrObj [97] capS) ⋆ R) m2 →
        lkNameMkStrSpec (rt, 1#64, s, ()) m2
          (fun (nm, ()) m3 =>
            if nm = 0#64 then
              lkDecCoreSpec (rt, dom, ()) m3
                (fun _ m4 =>
                  lkDecCoreSpec (rt, body, ()) m4
                    (fun _ m5 => Q (0#64, ()) m5) (fun _ _ _ _ => False))
                (fun _ _ _ _ => False)
            else
              lkExprMkBinderSpec 7 31#32 (rt, nm, dom, body, 0#32, ()) m3 Q
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))

theorem lk_expr_mk_arrow_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAllocStr : Γ.Has "lk_alloc_string" lkAllocStringSpec)
    (hMkStr : Γ.Has "lk_name_mk_str" lkNameMkStrSpec)
    (hMkForall : Γ.Has "lk_expr_mk_forall" (lkExprMkBinderSpec 7 31#32)) :
    ∀ xs m Q X, lkExprMkArrowSpec xs m Q X → Func.wp Γ lk_expr_mk_arrow.body xs m Q X := by
  dsimp [lk_expr_mk_arrow]; rintro ⟨rt, dom, body, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hOom, hCont⟩
  unfold Func.wp lk_expr_mk_arrow_body
  apply wp_call_of_spec; apply hAllocStr; dsimp only [vals, Arg.val, lkAllocStringSpec]
  rw [ite_eq_right (by decide)]
  refine ⟨regs, live, rm, R, hm, fun s m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1⟩ |
      ⟨regs1, capS, hgeom, hs_ne, hs_al, hs_ns, hle, hac, h16, hcal, hfit, hnone, hm1⟩
  · sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono (hOom m1 hoom hm1) fun _ m2 h2 => ?_
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono h2 fun _ m3 h3 => ?_
        exact h3
  · let rm1 : LkRtMeta := { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat }
    have hm1s : (region (s + 32#64) 1 ⋆
        (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
         LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
         cell64 (s + 8#64) 2#64 ⋆ cell64 (s + 16#64) 2#64 ⋆ cell64 (s + 24#64) 1#64 ⋆
         cell (t := i8) (s + 32#64 + 1#64) 0#8 ⋆
         region (s + 34#64) (capS - 34) ⋆ R)) m1 := by
      change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆ lkRtMetaMem rt rm1 ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) 2#64 ⋆ cell64 (s + 16#64) 2#64 ⋆ cell64 (s + 24#64) 1#64 ⋆
        region (s + 32#64) 1 ⋆ cell (t := i8) (s + 32#64 + 1#64) 0#8 ⋆
        region (s + 34#64) (capS - 34) ⋆ R) m1 at hm1
      fperm hm1
    obtain ⟨v0, hm1'⟩ := region1_to_cell8 hm1s
    clear hm1 hm1s
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i m2 hm2
        have hm2' :
            (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
             lkRtMetaMem rt rm1 ⋆
             LkHeapObj.atPtr s (lkFreshAsciiStrObj [97] capS) ⋆ R) m2 := by
          unfold LkHeapObj.atPtr lkFreshAsciiStrObj LkObjPayload.atPtr
          simp only [List.cons_append, List.nil_append, List.length]
          rw [bytes2_of_cells]
          change (MultiHeapInv rt regs1 (AllocMap.insert live s capS) ⋆
            lkRtMetaMem rt rm1 ⋆
            (LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
             (cell64 (s + 8#64) 2#64 ⋆ cell64 (s + 16#64) 2#64 ⋆ cell64 (s + 24#64) 1#64 ⋆
              (cell (t := i8) (s + 32#64) 97#8 ⋆ cell (t := i8) (s + 32#64 + 1#64) 0#8) ⋆
              region (s + 34#64) (capS - 34))) ⋆ R) m2
          framecalc using hm2
        apply wp_call_of_spec; apply hMkStr; dsimp only [vals, Arg.val]
        refine lkNameMkStrSpec_mono
          (hCont s regs1 capS m2 hgeom hs_ne hs_al hs_ns hle hac h16 hcal hfit hnone hm2')
          fun (nm, ()) m3 h3 => ?_
        dsimp only at h3
        by_cases h0 : nm = 0#64
        · rw [ite_eq_left h0] at h3; subst h0
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono h3 fun _ m4 h4 => ?_
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono h4 fun _ m5 h5 => ?_
              exact h5
        · rw [ite_eq_right h0] at h3
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hMkForall; dsimp only [vals, Arg.val]
              refine lkExprMkBinderSpec_mono h3 fun (res, ()) m4 h4 => ?_
              exact h4

end

/-! ## 3. `lk_expr_consume_type_annotations` (`Core/Expr.lean:640-703`) -/

private theorem bv64_add_off0_h (p : BitVec 64) :
    p + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = p + 8#64 := by
  change p + 8#64 + 0#64 = p + 8#64; rw [BitVec.add_zero]

private theorem bv64_add_off1_h (p : BitVec 64) :
    p + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = p + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem u8_setWidth32_eq_iff_h (a b : BitVec 8) :
    a.setWidth 32 = b.setWidth 32 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h
    have ha := a.isLt; have hb := b.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at ht
    exact ht
  · intro h; subst h; rfl

private def mkStrByteCheck (s : BitVec 64) (fE : Expr Val Cont [i64]) (k : Nat) (c : UInt8)
    (tE : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.call (as := [i64, i64]) (bs := [i32]) "lk_string_byte_at"
    (Arg.var s, Arg.imm (BitVec.ofNat 64 k), ()) fun r =>
  .let_ (Op.mk (OpCode.cmp CmpOp.eq i32 .bool (by decide))
    (Arg.var r.1, Arg.imm (c.toBitVec.setWidth 32), ())) fun cond =>
  .jnz (Arg.var cond.1) tE fE

private def mkStrBytesChain (s : BitVec 64) (tE fE : Expr Val Cont [i64]) (k : Nat) :
    List UInt8 → Expr Val Cont [i64]
  | [] => tE
  | c :: cs => mkStrByteCheck s fE k c (mkStrBytesChain s tE fE (k + 1) cs)

private theorem wp_str_byte_eq_step {Γ : Env}
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    {s : BitVec 64} {bs : List UInt8} {m : Mem 64} {k : Nat} {c : UInt8}
    {Q : Post [i64]} {X : XPost} {tE fE : Expr Val Cont [i64]}
    (hs : lkStringMemAt s bs m) (hk : k < bs.length)
    (ht : bs[k] = c → wp Γ Q X tE m)
    (hf : bs[k] ≠ c → wp Γ Q X fE m) :
    wp Γ Q X (mkStrByteCheck s fE k c tE) m := by
  dsimp only [mkStrByteCheck]
  rcases hs with ⟨hl, F, hm⟩
  obtain ⟨R, hc⟩ := bytes_get_cell hk (by omega)
    (F := cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F) (by fperm hm)
  apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
  refine ⟨bs[k].toBitVec, R, hc, ?_⟩
  apply FC.Head.head_wp_cmp_eq rfl rfl
  by_cases heq : bs[k] = c
  · have h32 : bs[k].toBitVec.setWidth 32 = c.toBitVec.setWidth 32 := by rw [heq]
    have hbt : (bs[k].toBitVec.setWidth 32 == c.toBitVec.setWidth 32) = true := beq_iff_eq.mpr h32
    exact ⟨fun _ => ht heq, fun hbf => absurd (hbt.symm.trans hbf) (by decide)⟩
  · have h32 : bs[k].toBitVec.setWidth 32 ≠ c.toBitVec.setWidth 32 := fun h =>
      heq (UInt8.eq_of_toBitVec_eq ((u8_setWidth32_eq_iff_h bs[k].toBitVec c.toBitVec).mp h))
    have hbf : (bs[k].toBitVec.setWidth 32 == c.toBitVec.setWidth 32) = false := beq_false_of_ne h32
    exact ⟨fun hbt => absurd (hbt.symm.trans hbf) (by decide), fun _ => hf heq⟩

private theorem str_sz_eq_iff {bs : List UInt8} (hl : bs.length + 1 < 2 ^ 64) (n : Nat)
    (hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (bs.length + 1) = BitVec.ofNat 64 (n + 1) ↔ bs.length = n := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hn] at ht
    omega
  · intro h; rw [h]

private theorem wp_str_bytes_chain {Γ : Env}
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    {s : BitVec 64} {bs : List UInt8} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {tE fE : Expr Val Cont [i64]}
    (hs : lkStringMemAt s bs m) :
    ∀ (k : Nat) (cs : List UInt8),
      k + cs.length = bs.length →
      (bs.drop k = cs → wp Γ Q X tE m) →
      (bs.drop k ≠ cs → wp Γ Q X fE m) →
      wp Γ Q X (mkStrBytesChain s tE fE k cs) m
  | k, [], hlen, ht, _ => ht (List.drop_eq_nil_of_le (by simp at hlen; omega))
  | k, c :: cs, hlen, ht, hf => by
    dsimp only [mkStrBytesChain]
    have hk : k < bs.length := by simp at hlen; omega
    refine wp_str_byte_eq_step hAt hs hk (fun hck => ?_) (fun hne => ?_)
    · refine wp_str_bytes_chain hAt hs (k + 1) cs (by simp at hlen; omega) (fun hrest => ?_)
        (fun hne => hf fun heq => ?_)
      · apply ht; rw [List.drop_eq_getElem_cons hk, hck, hrest]
      · rw [List.drop_eq_getElem_cons hk] at heq; injection heq with _ htl; exact hne htl
    · apply hf; intro heq; rw [List.drop_eq_getElem_cons hk] at heq
      injection heq with hhd _; exact hne hhd

private theorem wp_str_match_bytes_sz {Γ : Env}
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec)
    {s : BitVec 64} {bs target : List UInt8} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {tE fE : Expr Val Cont [i64]}
    (hs : lkStringMemAt s bs m) (htlen : target.length + 1 < 2 ^ 64)
    (ht : bs = target → wp Γ Q X tE m)
    (hf : bs ≠ target → wp Γ Q X fE m) :
    wp Γ Q X
      (.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 .bool (by decide))
        (Arg.var (BitVec.ofNat 64 (bs.length + 1)),
         Arg.imm (BitVec.ofNat 64 (target.length + 1)), ())) fun csz =>
        .jnz (Arg.var csz.1) (mkStrBytesChain s tE fE 0 target) fE) m := by
  apply FC.Head.head_wp_cmp_eq rfl rfl
  by_cases hlen : bs.length = target.length
  · have hsz : BitVec.ofNat 64 (bs.length + 1) = BitVec.ofNat 64 (target.length + 1) :=
      (str_sz_eq_iff hs.1 target.length htlen).mpr hlen
    have hbt : (BitVec.ofNat 64 (bs.length + 1) == BitVec.ofNat 64 (target.length + 1)) = true :=
      beq_iff_eq.mpr hsz
    refine ⟨fun _ => ?_, fun hbf => absurd (hbt.symm.trans hbf) (by decide)⟩
    exact wp_str_bytes_chain hAt hs 0 target (by omega)
      (fun h => ht (by simpa using h)) (fun h => hf (by simpa using h))
  · have hsz : BitVec.ofNat 64 (bs.length + 1) ≠ BitVec.ofNat 64 (target.length + 1) := fun h =>
      hlen ((str_sz_eq_iff hs.1 target.length htlen).mp h)
    have hbf : (BitVec.ofNat 64 (bs.length + 1) == BitVec.ofNat 64 (target.length + 1)) = false :=
      beq_false_of_ne hsz
    exact ⟨fun hbt => absurd (hbt.symm.trans hbf) (by decide),
      fun _ => hf (fun h => hlen (congrArg List.length h))⟩

private theorem lkExprMemAt_tag {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64} {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt m e p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (lkExprTag e, ()) m) :
    lkObjTagSpec (p, ()) m Q X :=
  lkExprMemAt_tag_lift (F := emp) (by rw [emp_sep]) he hQ

public section

/-- ASCII byte list for `"outParam"`. -/
@[expose] def lkOutParamBytes : List UInt8 := [111, 117, 116, 80, 97, 114, 97, 109]
/-- ASCII byte list for `"semiOutParam"`. -/
@[expose] def lkSemiOutParamBytes : List UInt8 :=
  [115, 101, 109, 105, 79, 117, 116, 80, 97, 114, 97, 109]
/-- ASCII byte list for `"optParam"`. -/
@[expose] def lkOptParamBytes : List UInt8 := [111, 112, 116, 80, 97, 114, 97, 109]
/-- ASCII byte list for `"autoParam"`. -/
@[expose] def lkAutoParamBytes : List UInt8 := [97, 117, 116, 111, 80, 97, 114, 97, 109]

/-- Pure model of `lk_expr_consume_type_annotations` (`Lean/Expr.lean:1773-1780`, `expr.cpp:320`):
strips leading `outParam`/`semiOutParam` (1-arg) and `optParam`/`autoParam` (2-arg) wrappers. -/
@[expose] def lkExprConsumeTypeAnnotations : LkExpr → LkExpr
  | e@(.app (.const (.str .anonymous bs) _) a) =>
    if bs == lkOutParamBytes || bs == lkSemiOutParamBytes then
      lkExprConsumeTypeAnnotations a
    else e
  | e@(.app (.app (.const (.str .anonymous bs) _) a) _) =>
    if bs == lkOptParamBytes || bs == lkAutoParamBytes then
      lkExprConsumeTypeAnnotations a
    else e
  | e => e

/-- Zero-alloc functional WP specification of `lk_expr_consume_type_annotations(e)`. -/
@[expose] def lkExprConsumeTypeAnnotationsSpec : Spec [i64] [i64] :=
  fun (e, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop) (le : LkExpr),
      lkExprMemAt NatAt IntAt m le e ∧
      ∀ res, lkExprMemAt NatAt IntAt m (lkExprConsumeTypeAnnotations le) res → Q (res, ()) m

theorem lk_expr_consume_type_annotations_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hStrAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkExprConsumeTypeAnnotationsSpec xs m Q X →
      Func.wp Γ lk_expr_consume_type_annotations.body xs m Q X := by
  dsimp [lk_expr_consume_type_annotations]
  rintro ⟨e0, ⟨⟩⟩ m Q X ⟨NatAt, IntAt, le0, hmem0, hQ⟩
  unfold Func.wp lk_expr_consume_type_annotations_body
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkExpr)
    (fun st => (st.1, ())) (fun st => lkExprSize st.2)
    (fun st => lkExprMemAt NatAt IntAt m st.2 st.1 ∧
      lkExprConsumeTypeAnnotations st.2 = lkExprConsumeTypeAnnotations le0)
    (fun _ => Eq m) emp
    (fun _L hL => hL (e0, le0) m ⟨hmem0, rfl⟩ (by rw [sep_emp]))
    fun _L st m1 ⟨hmem, heq⟩ hm1 ih => ?_
  rcases st with ⟨cur, le⟩
  rw [sep_emp] at hm1; subst hm1
  dsimp only [Blocks.get] at hmem heq ⊢
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine lkExprMemAt_tag hmem ?_
  cases le with
  | app fn arg =>
    rcases hmem with ⟨hnsE, hdrE, fp, ap, RE, htE, hoE, hmE, hfnMem, hargMem⟩
    have htag5 : lkExprTag (.app fn arg) = 5#32 := rfl
    rw [htag5]
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨fp, LeanObjHdr.bytesRep.atPtr cur hdrE ⋆ cell64 (cur + 16#64) ap ⋆
          cell64 (cur + 24#64) (LkExpr.app fn arg).data ⋆ RE,
          by rw [bv64_add_off0_h]; fperm hmE, ?_⟩
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine lkExprMemAt_tag hfnMem ?_
        cases fn with
        | const nm us =>
          have htag4 : lkExprTag (.const nm us) = 4#32 := rfl
          rw [htag4]
          rcases hfnMem with ⟨hnsF, hdrF, np, usp, RF, htF, hoF, hmF, hnmMem, _⟩
          have hcurFull : lkExprMemAt NatAt IntAt m (.app (.const nm us) arg) cur :=
            ⟨hnsE, hdrE, fp, ap, RE, htE, hoE, hmE,
              ⟨hnsF, hdrF, np, usp, RF, htF, hoF, hmF, hnmMem, ‹_›⟩, hargMem⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨np, LeanObjHdr.bytesRep.atPtr fp hdrF ⋆ cell64 (fp + 16#64) usp ⋆
                cell64 (fp + 24#64) (LkExpr.const nm us).data ⋆ RF,
                by rw [bv64_add_off0_h]; fperm hmF, ?_⟩
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun r => r)
                (fun r m' => cur = r ∧ m = m' ∧
                  lkExprConsumeTypeAnnotations (.app (.const nm us) arg) =
                    .app (.const nm us) arg) ?_ ?_
              · rintro _J _ _ ⟨rfl, rfl, hfix⟩
                exact hQ cur (by rw [← heq, hfix]; exact hcurFull)
              · intro J1 hJ1
                cases nm with
                | anonymous =>
                  subst hnmMem
                  have hJ : J1 (cur, ()) m := hJ1 cur m ⟨rfl, rfl, rfl⟩
                  clear ih; sym => fsteps; tactic => exact hJ
                | num pre k =>
                  rcases hnmMem with ⟨hnsN, hdrN, pp, kp, RN, htN, hmN, _, _⟩
                  have hand0 : (np &&& 1#64) = 0#64 :=
                    (isTaggedScalar_false_iff_and1_eq np).mp hnsN
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                      rw [ite_eq_right (by simp [hnsN])]
                      refine ⟨hdrN, cell64 (np + 8#64) pp ⋆ cell64 (np + 16#64) kp ⋆
                        cell64 (np + 24#64) (LkName.num pre k).hash ⋆ RN,
                        by fperm hmN, ?_⟩
                      have hne1 : hdrN.tag.setWidth 32 ≠ 1#32 := by rw [htN]; decide
                      have hJ : J1 (cur, ()) m := hJ1 cur m ⟨rfl, rfl, rfl⟩
                      clear ih; sym => fsteps; tactic => exact hJ
                | str pre bs =>
                  rcases hnmMem with ⟨hnsN, hdrN, pp, sp, RN, htN, hmN, hpreMem, hstrMem⟩
                  have hand0 : (np &&& 1#64) = 0#64 :=
                    (isTaggedScalar_false_iff_and1_eq np).mp hnsN
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                      rw [ite_eq_right (by simp [hnsN])]
                      refine ⟨hdrN, cell64 (np + 8#64) pp ⋆ cell64 (np + 16#64) sp ⋆
                        cell64 (np + 24#64) (LkName.str pre bs).hash ⋆ RN,
                        by fperm hmN, ?_⟩
                      have heq1 : hdrN.tag.setWidth 32 = 1#32 := by rw [htN]; rfl
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hGet
                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                          refine ⟨pp, LeanObjHdr.bytesRep.atPtr np hdrN ⋆
                            cell64 (np + 16#64) sp ⋆
                            cell64 (np + 24#64) (LkName.str pre bs).hash ⋆ RN,
                            by rw [bv64_add_off0_h]; fperm hmN, ?_⟩
                          cases pre with
                          | anonymous =>
                            subst hpreMem
                            have hsc1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                refine ⟨sp, LeanObjHdr.bytesRep.atPtr np hdrN ⋆
                                  cell64 (np + 8#64) 1#64 ⋆
                                  cell64 (np + 24#64) (LkName.str .anonymous bs).hash ⋆ RN,
                                  by rw [bv64_add_off1_h]; fperm hmN, ?_⟩
                                apply wp_call_of_spec; apply hStrSz
                                dsimp only [vals, Arg.val, lkStringSizeSpec]
                                rcases hstrMem with ⟨hsl, Fs, hms⟩
                                refine ⟨BitVec.ofNat 64 (bs.length + 1),
                                  bytes (sp + 32#64) bs ⋆ Fs, by fperm hms, ?_⟩
                                have hstrFull : lkStringMemAt sp bs m := ⟨hsl, Fs, hms⟩
                                refine wp_join_state0 (α := Unit)
                                  (fun _ m' => m = m' ∧ bs ≠ lkOutParamBytes) ?_ ?_
                                · rintro _J2 _ _ ⟨rfl, hneOut⟩
                                  refine wp_str_match_bytes_sz hStrAt hstrFull
                                    (target := lkSemiOutParamBytes) (by decide)
                                    (fun hSemi => ?_) (fun hneSemi => ?_)
                                  · apply wp_call_of_spec; apply hGet
                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                    refine ⟨ap, LeanObjHdr.bytesRep.atPtr cur hdrE ⋆
                                      cell64 (cur + 8#64) fp ⋆
                                      cell64 (cur + 24#64)
                                        (LkExpr.app (.const (.str .anonymous bs) us) arg).data ⋆
                                      RE, by rw [bv64_add_off1_h]; fperm hmE, ?_⟩
                                    have hstep : lkExprConsumeTypeAnnotations arg =
                                        lkExprConsumeTypeAnnotations le0 := by
                                      rw [← heq, hSemi]
                                      conv => rhs; unfold lkExprConsumeTypeAnnotations
                                      rfl
                                    exact ih (ap, arg) m
                                      (by simp [lkExprSize]; have := lkExprSize_pos (.const
                                        (.str .anonymous bs) us); omega)
                                      ⟨hargMem, hstep⟩ (by rw [sep_emp])
                                  · have hfix : lkExprConsumeTypeAnnotations
                                        (.app (.const (.str .anonymous bs) us) arg) =
                                        .app (.const (.str .anonymous bs) us) arg := by
                                      unfold lkExprConsumeTypeAnnotations
                                      have h1 : (bs == lkOutParamBytes) = false :=
                                        beq_false_of_ne hneOut
                                      have h2 : (bs == lkSemiOutParamBytes) = false :=
                                        beq_false_of_ne hneSemi
                                      simp [h1, h2]
                                    exact FC.Head.head_wp_jump rfl rfl (hJ1 cur m ⟨rfl, rfl, hfix⟩)
                                · intro J2 hJ2
                                  refine wp_str_match_bytes_sz hStrAt hstrFull
                                    (target := lkOutParamBytes) (by decide)
                                    (fun hOut => ?_) (fun hneOut =>
                                      FC.Head.head_wp_jump rfl rfl (hJ2 () m ⟨rfl, hneOut⟩))
                                  apply wp_call_of_spec; apply hGet
                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                  refine ⟨ap, LeanObjHdr.bytesRep.atPtr cur hdrE ⋆
                                    cell64 (cur + 8#64) fp ⋆
                                    cell64 (cur + 24#64)
                                      (LkExpr.app (.const (.str .anonymous bs) us) arg).data ⋆
                                    RE, by rw [bv64_add_off1_h]; fperm hmE, ?_⟩
                                  have hstep : lkExprConsumeTypeAnnotations arg =
                                      lkExprConsumeTypeAnnotations le0 := by
                                    rw [← heq, hOut]
                                    conv => rhs; unfold lkExprConsumeTypeAnnotations
                                    rfl
                                  exact ih (ap, arg) m
                                    (by simp [lkExprSize]; have := lkExprSize_pos (.const
                                      (.str .anonymous bs) us); omega)
                                    ⟨hargMem, hstep⟩ (by rw [sep_emp])
                          | str p0 s0 =>
                            have hnsP : isTaggedScalar pp = false := hpreMem.1
                            have handP : (pp &&& 1#64) = 0#64 :=
                              (isTaggedScalar_false_iff_and1_eq pp).mp hnsP
                            have hJ : J1 (cur, ()) m := hJ1 cur m ⟨rfl, rfl, rfl⟩
                            clear ih; sym => fsteps; tactic => exact hJ
                          | num p0 k0 =>
                            have hnsP : isTaggedScalar pp = false := hpreMem.1
                            have handP : (pp &&& 1#64) = 0#64 :=
                              (isTaggedScalar_false_iff_and1_eq pp).mp hnsP
                            have hJ : J1 (cur, ()) m := hJ1 cur m ⟨rfl, rfl, rfl⟩
                            clear ih; sym => fsteps; tactic => exact hJ
        | app ff fa =>
          have htag5f : lkExprTag (.app ff fa) = 5#32 := rfl
          rw [htag5f]
          rcases hfnMem with ⟨hnsF, hdrF, ffp, fap, RF, htF, hoF, hmF, hffMem, hfaMem⟩
          have hcurFull : lkExprMemAt NatAt IntAt m (.app (.app ff fa) arg) cur :=
            ⟨hnsE, hdrE, fp, ap, RE, htE, hoE, hmE,
              ⟨hnsF, hdrF, ffp, fap, RF, htF, hoF, hmF, hffMem, hfaMem⟩, hargMem⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨ffp, LeanObjHdr.bytesRep.atPtr fp hdrF ⋆ cell64 (fp + 16#64) fap ⋆
                cell64 (fp + 24#64) (LkExpr.app ff fa).data ⋆ RF,
                by rw [bv64_add_off0_h]; fperm hmF, ?_⟩
              refine wp_join_state1 (α := BitVec 64) (t := i64) (fun r => r)
                (fun r m' => cur = r ∧ m = m' ∧
                  lkExprConsumeTypeAnnotations (.app (.app ff fa) arg) =
                    .app (.app ff fa) arg) ?_ ?_
              · rintro _J _ _ ⟨rfl, rfl, hfix⟩
                exact hQ cur (by rw [← heq, hfix]; exact hcurFull)
              · intro J1 hJ1
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                refine lkExprMemAt_tag hffMem ?_
                cases ff with
                | const nm us =>
                  have htag4ff : lkExprTag (.const nm us) = 4#32 := rfl
                  rw [htag4ff]
                  rcases hffMem with ⟨hnsFF, hdrFF, np, usp, RFF, htFF, hoFF, hmFF, hnmMem, _⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨np, LeanObjHdr.bytesRep.atPtr ffp hdrFF ⋆
                        cell64 (ffp + 16#64) usp ⋆
                        cell64 (ffp + 24#64) (LkExpr.const nm us).data ⋆ RFF,
                        by rw [bv64_add_off0_h]; fperm hmFF, ?_⟩
                      refine wp_join_state1 (α := BitVec 64) (t := i64) (fun r => r)
                        (fun r m' => cur = r ∧ m = m' ∧
                          lkExprConsumeTypeAnnotations (.app (.app (.const nm us) fa) arg) =
                            .app (.app (.const nm us) fa) arg)
                        (fun _ _ _ ⟨rfl, rfl, hfix⟩ =>
                          FC.Head.head_wp_jump rfl rfl (hJ1 cur m ⟨rfl, rfl, hfix⟩)) ?_
                      intro J2 hJ2
                      cases nm with
                      | anonymous =>
                        subst hnmMem
                        have hJ : J2 (cur, ()) m := hJ2 cur m ⟨rfl, rfl, rfl⟩
                        clear ih; sym => fsteps; tactic => exact hJ
                      | num pre k =>
                        rcases hnmMem with ⟨hnsN, hdrN, pp, kp, RN, htN, hmN, _, _⟩
                        have hand0 : (np &&& 1#64) = 0#64 :=
                          (isTaggedScalar_false_iff_and1_eq np).mp hnsN
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTag
                            dsimp only [vals, Arg.val, lkObjTagSpec]
                            rw [ite_eq_right (by simp [hnsN])]
                            refine ⟨hdrN, cell64 (np + 8#64) pp ⋆ cell64 (np + 16#64) kp ⋆
                              cell64 (np + 24#64) (LkName.num pre k).hash ⋆ RN,
                              by fperm hmN, ?_⟩
                            have hne1 : hdrN.tag.setWidth 32 ≠ 1#32 := by rw [htN]; decide
                            have hJ : J2 (cur, ()) m := hJ2 cur m ⟨rfl, rfl, rfl⟩
                            clear ih; sym => fsteps; tactic => exact hJ
                      | str pre bs =>
                        rcases hnmMem with ⟨hnsN, hdrN, pp, sp, RN, htN, hmN, hpreMem, hstrMem⟩
                        have hand0 : (np &&& 1#64) = 0#64 :=
                          (isTaggedScalar_false_iff_and1_eq np).mp hnsN
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hTag
                            dsimp only [vals, Arg.val, lkObjTagSpec]
                            rw [ite_eq_right (by simp [hnsN])]
                            refine ⟨hdrN, cell64 (np + 8#64) pp ⋆ cell64 (np + 16#64) sp ⋆
                              cell64 (np + 24#64) (LkName.str pre bs).hash ⋆ RN,
                              by fperm hmN, ?_⟩
                            have heq1 : hdrN.tag.setWidth 32 = 1#32 := by rw [htN]; rfl
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                refine ⟨pp, LeanObjHdr.bytesRep.atPtr np hdrN ⋆
                                  cell64 (np + 16#64) sp ⋆
                                  cell64 (np + 24#64) (LkName.str pre bs).hash ⋆ RN,
                                  by rw [bv64_add_off0_h]; fperm hmN, ?_⟩
                                cases pre with
                                | anonymous =>
                                  subst hpreMem
                                  have hsc1 : (1#64 &&& 1#64 : BitVec 64) ≠ 0#64 := by decide
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨sp, LeanObjHdr.bytesRep.atPtr np hdrN ⋆
                                        cell64 (np + 8#64) 1#64 ⋆
                                        cell64 (np + 24#64) (LkName.str .anonymous bs).hash ⋆ RN,
                                        by rw [bv64_add_off1_h]; fperm hmN, ?_⟩
                                      apply wp_call_of_spec; apply hStrSz
                                      dsimp only [vals, Arg.val, lkStringSizeSpec]
                                      rcases hstrMem with ⟨hsl, Fs, hms⟩
                                      refine ⟨BitVec.ofNat 64 (bs.length + 1),
                                        bytes (sp + 32#64) bs ⋆ Fs, by fperm hms, ?_⟩
                                      have hstrFull : lkStringMemAt sp bs m := ⟨hsl, Fs, hms⟩
                                      refine wp_join_state0 (α := Unit)
                                        (fun _ m' => m = m' ∧ bs ≠ lkOptParamBytes) ?_ ?_
                                      · rintro _J3 _ _ ⟨rfl, hneOpt⟩
                                        refine wp_str_match_bytes_sz hStrAt hstrFull
                                          (target := lkAutoParamBytes) (by decide)
                                          (fun hAuto => ?_) (fun hneAuto => ?_)
                                        · apply wp_call_of_spec; apply hGet
                                          dsimp only [vals, Arg.val, lkCtorGetSpec]
                                          refine ⟨fap, LeanObjHdr.bytesRep.atPtr fp hdrF ⋆
                                            cell64 (fp + 8#64) ffp ⋆
                                            cell64 (fp + 24#64) (LkExpr.app
                                              (.const (.str .anonymous bs) us) fa).data ⋆
                                            RF, by rw [bv64_add_off1_h]; fperm hmF, ?_⟩
                                          have hstep : lkExprConsumeTypeAnnotations fa =
                                              lkExprConsumeTypeAnnotations le0 := by
                                            rw [← heq, hAuto]
                                            conv => rhs; unfold lkExprConsumeTypeAnnotations
                                            rfl
                                          exact ih (fap, fa) m
                                            (by simp [lkExprSize]; have := lkExprSize_pos (.const
                                              (.str .anonymous bs) us); omega)
                                            ⟨hfaMem, hstep⟩ (by rw [sep_emp])
                                        · have hfix : lkExprConsumeTypeAnnotations
                                              (.app (.app (.const (.str .anonymous bs) us) fa) arg)
                                              = .app (.app (.const (.str .anonymous bs) us) fa)
                                                arg := by
                                            unfold lkExprConsumeTypeAnnotations
                                            have h1 : (bs == lkOptParamBytes) = false :=
                                              beq_false_of_ne hneOpt
                                            have h2 : (bs == lkAutoParamBytes) = false :=
                                              beq_false_of_ne hneAuto
                                            simp [h1, h2]
                                          exact FC.Head.head_wp_jump rfl rfl
                                            (hJ2 cur m ⟨rfl, rfl, hfix⟩)
                                      · intro J3 hJ3
                                        refine wp_str_match_bytes_sz hStrAt hstrFull
                                          (target := lkOptParamBytes) (by decide)
                                          (fun hOpt => ?_) (fun hneOpt =>
                                            FC.Head.head_wp_jump rfl rfl (hJ3 () m ⟨rfl, hneOpt⟩))
                                        apply wp_call_of_spec; apply hGet
                                        dsimp only [vals, Arg.val, lkCtorGetSpec]
                                        refine ⟨fap, LeanObjHdr.bytesRep.atPtr fp hdrF ⋆
                                          cell64 (fp + 8#64) ffp ⋆
                                          cell64 (fp + 24#64)
                                            (LkExpr.app (.const (.str .anonymous bs) us) fa).data ⋆
                                          RF, by rw [bv64_add_off1_h]; fperm hmF, ?_⟩
                                        have hstep : lkExprConsumeTypeAnnotations fa =
                                            lkExprConsumeTypeAnnotations le0 := by
                                          rw [← heq, hOpt]
                                          conv => rhs; unfold lkExprConsumeTypeAnnotations
                                          rfl
                                        exact ih (fap, fa) m
                                          (by simp [lkExprSize]; have := lkExprSize_pos (.const
                                            (.str .anonymous bs) us); omega)
                                          ⟨hfaMem, hstep⟩ (by rw [sep_emp])
                                | str p0 s0 =>
                                  have hnsP : isTaggedScalar pp = false := hpreMem.1
                                  have handP : (pp &&& 1#64) = 0#64 :=
                                    (isTaggedScalar_false_iff_and1_eq pp).mp hnsP
                                  have hJ : J2 (cur, ()) m := hJ2 cur m ⟨rfl, rfl, rfl⟩
                                  clear ih; sym => fsteps; tactic => exact hJ
                                | num p0 k0 =>
                                  have hnsP : isTaggedScalar pp = false := hpreMem.1
                                  have handP : (pp &&& 1#64) = 0#64 :=
                                    (isTaggedScalar_false_iff_and1_eq pp).mp hnsP
                                  have hJ : J2 (cur, ()) m := hJ2 cur m ⟨rfl, rfl, rfl⟩
                                  clear ih; sym => fsteps; tactic => exact hJ
                | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
                | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
                  dsimp only [lkExprTag]
                  exact FC.Head.head_wp_cmp_eq rfl rfl
                    ⟨fun ht => absurd ht (by decide),
                     fun _ => FC.Head.head_wp_jump rfl rfl (hJ1 cur m ⟨rfl, rfl, rfl⟩)⟩
        | bvar _ | fvar _ | mvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          dsimp only [lkExprTag]
          have hcurFull : lkExprMemAt NatAt IntAt m (.app _ arg) cur :=
            ⟨hnsE, hdrE, fp, ap, RE, htE, hoE, hmE, hfnMem, hargMem⟩
          exact FC.Head.head_wp_cmp_eq rfl rfl
            ⟨fun ht => absurd ht (by decide), fun _ =>
              FC.Head.head_wp_cmp_eq rfl rfl
                ⟨fun ht => absurd ht (by decide),
                 fun _ => hQ cur (by rw [← heq]; exact hcurFull)⟩⟩
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprTag]
    exact FC.Head.head_wp_cmp_eq rfl rfl
      ⟨fun ht => absurd ht (by decide), fun _ => hQ cur (by rw [← heq]; exact hmem)⟩

end

/-! ## 4. `lk_expr_cheap_beta_reduce` (`Core/Instantiate.lean:1169-1246`) -/

public section

/-- Collect leading `App` arguments of `e` in left-to-right application order. -/
@[expose] def lkExprAppArgs : LkExpr → List LkExpr
  | .app f a => lkExprAppArgs f ++ [a]
  | _ => []

/-- Strip up to `n` leading `Lam` binders, returning `(body, countStripped)`. -/
@[expose] def lkExprStripLams : LkExpr → Nat → LkExpr × Nat
  | .lam _ _ b _, n + 1 =>
    let (body, k) := lkExprStripLams b n
    (body, k + 1)
  | e, _ => (e, 0)

/-- Pure model of `lk_expr_cheap_beta_reduce` (`instantiate.cpp:190-209`): beta-reduces
`(fun ... => body) a...` when `body` is closed (`lkDataLooseBVarRange body.data = 0`) or a
single `bvar` bound by the stripped leading lambdas. -/
@[expose] def lkExprCheapBetaReduce (e : LkExpr) : LkExpr :=
  match e with
  | .app _ _ =>
    let fn := lkExprAppHead e
    let args := lkExprAppArgs e
    match fn with
    | .lam _ _ _ _ =>
      let (body, i) := lkExprStripLams fn args.length
      if lkDataLooseBVarRange body.data = 0 then
        (args.drop i).foldl LkExpr.app body
      else match body with
      | .bvar bidx =>
        if bidx < i then
          match args[i - 1 - bidx]? with
          | some head => (args.drop i).foldl LkExpr.app head
          | none => e
        else e
      | _ => e
    | _ => e
  | _ => e

/-- `LkBaseWorld` + `LkExprWorldOps` WP specification of `lk_expr_cheap_beta_reduce(rt, e)`. -/
@[expose] def lkExprCheapBetaReduceSpec : Spec [i64, i64] [i64] :=
  fun (rt, e, ()) m Q _ =>
    ∃ (pool : BitVec 64) (σ : Type) (W : LkBaseWorld rt pool σ) (_E : LkExprWorldOps W)
      (s : σ) (ext : AllocMap) (le : LkExpr) (F : Mem 64 → Prop),
      W.RealE s le e ∧
      lkExprAppNumArgs le < 2 ^ 61 ∧
      (W.Inv s ext ⋆ F) m ∧
      ∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
        (r = 0#64 ∨ W.RealE s' (lkExprCheapBetaReduce le) r) →
        Q (r, ()) m'

end

private def lkExprAppStep : LkExpr → Nat → LkExpr
  | e, 0 => e
  | .app f _, s + 1 => lkExprAppStep f s
  | e, _ + 1 => e

private def lkListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => R x y ∧ lkListRel R xs ys
  | _, _ => False

private theorem lkListRel_length {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, lkListRel R xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (lkListRel_length h)
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem lkListRel_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {k : Nat} (_h : lkListRel R xs ys)
      (hx : k < xs.length) (hy : k < ys.length), R xs[k] ys[k]
  | _ :: _, _ :: _, 0, ⟨hxy, _⟩, _, _ => hxy
  | _ :: _, _ :: _, _ + 1, ⟨_, hrest⟩, hx, hy =>
    lkListRel_getElem hrest (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem lkExprAppArgs_length (e : LkExpr) :
    (lkExprAppArgs e).length = lkExprAppNumArgs e := by
  induction e with
  | app f a ihf _ => simp [lkExprAppArgs, lkExprAppNumArgs, ihf]
  | _ => rfl

private theorem lkExprAppStep_lt_is_app :
    ∀ (e : LkExpr) (s : Nat) (hs : s < (lkExprAppArgs e).length),
      ∃ f a, lkExprAppStep e s = .app f a ∧ lkExprAppStep e (s + 1) = f ∧
        a = (lkExprAppArgs e)[(lkExprAppArgs e).length - 1 - s]'(by omega)
  | .app f0 a0, 0, _ => by
    refine ⟨f0, a0, by simp [lkExprAppStep], by simp [lkExprAppStep], ?_⟩
    simp [lkExprAppArgs]
  | .app f0 a0, s + 1, hs => by
    have hs' : s < (lkExprAppArgs f0).length := by simp [lkExprAppArgs] at hs; omega
    obtain ⟨f, a, h1, h2, h3⟩ := lkExprAppStep_lt_is_app f0 s hs'
    refine ⟨f, a, h1, h2, ?_⟩
    have hidx : (lkExprAppArgs (.app f0 a0)).length - 1 - (s + 1) =
        (lkExprAppArgs f0).length - 1 - s := by simp [lkExprAppArgs]; omega
    simp only [lkExprAppArgs] at hidx ⊢
    rw [List.getElem_append_left (by omega)]
    simp only [hidx]; exact h3
  | .bvar _, _, hs | .fvar _, _, hs | .mvar _, _, hs | .sort _, _, hs | .const _ _, _, hs
  | .lam _ _ _ _, _, hs | .forallE _ _ _ _, _, hs | .letE _ _ _ _ _, _, hs | .lit _, _, hs
  | .mdata _ _, _, hs | .proj _ _ _, _, hs => by simp [lkExprAppArgs] at hs

private theorem lkExprStripLams_le : ∀ (n : Nat) (e : LkExpr), (lkExprStripLams e n).2 ≤ n
  | 0, _ => by simp [lkExprStripLams]
  | n + 1, .lam _ _ b _ => by
    simp only [lkExprStripLams]
    have := lkExprStripLams_le n b; omega
  | _ + 1, .bvar _ | _ + 1, .fvar _ | _ + 1, .mvar _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .forallE _ _ _ _ | _ + 1, .letE _ _ _ _ _ | _ + 1, .lit _
  | _ + 1, .mdata _ _ | _ + 1, .proj _ _ _ => by simp [lkExprStripLams]

private theorem lkExprStripLams_nonlam {e : LkExpr} (n : Nat)
    (h : ∀ nm ty b bi, e ≠ .lam nm ty b bi) :
    lkExprStripLams e n = (e, 0) := by
  cases e with
  | lam nm ty b bi => exact absurd rfl (h nm ty b bi)
  | _ => cases n <;> rfl

private def lkExprCheapBetaReduceBody (e body : LkExpr) (i : Nat) : LkExpr :=
  let args := lkExprAppArgs e
  if lkDataLooseBVarRange body.data = 0 then
    (args.drop i).foldl LkExpr.app body
  else match body with
  | .bvar bidx =>
    if bidx < i then
      match args[i - 1 - bidx]? with
      | some head => (args.drop i).foldl LkExpr.app head
      | none => e
    else e
  | _ => e

private theorem lkExprCheapBetaReduceBody_nonbvar {e body : LkExpr} {i : Nat}
    (hClosed : lkDataLooseBVarRange body.data ≠ 0) (hnb : ∀ bidx, body ≠ .bvar bidx) :
    lkExprCheapBetaReduceBody e body i = e := by
  unfold lkExprCheapBetaReduceBody; dsimp only
  rw [ite_eq_right hClosed]
  cases body with
  | bvar bidx => exact absurd rfl (hnb bidx)
  | _ => rfl

private theorem lkExprCheapBetaReduceBody_bvar_ge {e : LkExpr} {bidx i : Nat}
    (hClosed : lkDataLooseBVarRange (LkExpr.bvar bidx).data ≠ 0) (hge : i ≤ bidx) :
    lkExprCheapBetaReduceBody e (.bvar bidx) i = e := by
  unfold lkExprCheapBetaReduceBody
  rw [ite_eq_right hClosed]
  exact ite_eq_right (Nat.not_lt.mpr hge)

private theorem lkExprCheapBetaReduceBody_bvar_lt {e : LkExpr} {bidx i : Nat}
    (hClosed : lkDataLooseBVarRange (LkExpr.bvar bidx).data ≠ 0) (hlt : bidx < i)
    (hbound : i - 1 - bidx < (lkExprAppArgs e).length) :
    lkExprCheapBetaReduceBody e (.bvar bidx) i =
      ((lkExprAppArgs e).drop i).foldl LkExpr.app ((lkExprAppArgs e)[i - 1 - bidx]'hbound) := by
  unfold lkExprCheapBetaReduceBody
  rw [ite_eq_right hClosed]
  change (if bidx < i then match (lkExprAppArgs e)[i - 1 - bidx]? with
    | some head => ((lkExprAppArgs e).drop i).foldl LkExpr.app head | none => e else e) = _
  rw [ite_eq_left hlt, List.getElem?_eq_getElem hbound]

private theorem lkExprCheapBetaReduce_app_lam {e fn body : LkExpr} {i : Nat}
    (hApp : ∃ f a, e = .app f a) (hHd : lkExprAppHead e = fn)
    (hLam : ∃ nm ty b bi, fn = .lam nm ty b bi)
    (hStrip : lkExprStripLams fn (lkExprAppArgs e).length = (body, i)) :
    lkExprCheapBetaReduce e = lkExprCheapBetaReduceBody e body i := by
  rcases hApp with ⟨f, a, rfl⟩
  rcases hLam with ⟨nm, ty, b, bi, rfl⟩
  unfold lkExprCheapBetaReduce lkExprCheapBetaReduceBody; dsimp only
  rw [hHd]; dsimp only
  rw [hStrip]
  dsimp only
  rfl

private theorem region_zero_eq_emp (base : BitVec 64) : region base 0 = emp := by
  funext m'; unfold region
  have heq : emp = Eq ([].At base) := eq_nil_At base
  refine propext ⟨fun ⟨bs, hl, hb⟩ => ?_, fun he => ⟨[], rfl, ?_⟩⟩
  · cases bs with
    | nil => exact (congrFun heq m').mpr hb.symm
    | cons _ _ => simp at hl
  · exact ((congrFun heq m').mp he).symm

private theorem array64_to_region {base : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64},
      xs.length * 8 ≤ 2 ^ 64 → (array64 base xs ⋆ F) m →
      (region base (xs.length * 8) ⋆ F) m
  | [], F, m, _, hm => by
    simp only [array64, List.length_nil, Nat.zero_mul, emp_sep, region_zero_eq_emp] at hm ⊢
    exact hm
  | x :: xs, F, m, hfit, hm => by
    simp only [array64, List.length_cons] at hfit hm ⊢
    have hfit' : xs.length * 8 ≤ 2 ^ 64 := by omega
    have hm1 : (region base 8 ⋆ (array64 (base + 8#64) xs ⋆ F)) m :=
      sep_mono (P' := region base 8) (fun _ hx => cell_to_region hx)
        (by fperm hm : (cell64 base x ⋆ (array64 (base + 8#64) xs ⋆ F)) m)
    have hm1' : (array64 (base + 8#64) xs ⋆ (region base 8 ⋆ F)) m := by fperm hm1
    have hm2 := array64_to_region (base := base + 8#64) (xs := xs) hfit' hm1'
    have hsp := region_split_at (p := base) (a := 8) (b := (xs.length + 1) * 8)
      (by omega) (by omega)
    rw [hsp, show (xs.length + 1) * 8 - 8 = xs.length * 8 by omega]
    fperm hm2

private theorem loadVal_array64_at :
    ∀ {base : BitVec 64} {xs : List (BitVec 64)} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
      (hk : k < xs.length), (array64 base xs ⋆ F) m →
      loadVal m i64 (base + BitVec.ofNat 64 (k * 8)) = some xs[k]
  | base, x :: xs, 0, F, m, _, hm => by
    simp only [array64, Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero] at hm ⊢
    have hm' : (cell64 base x ⋆ (array64 (base + 8#64) xs ⋆ F)) m := by fperm hm
    exact loadVal_cell64 hm'
  | base, x :: xs, k + 1, F, m, hk, hm => by
    simp only [array64, List.getElem_cons_succ] at hm ⊢
    have hk' : k < xs.length := by simp at hk; omega
    have hadd : base + BitVec.ofNat 64 ((k + 1) * 8) =
        (base + 8#64) + BitVec.ofNat 64 (k * 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + k * 8 = (k + 1) * 8 by omega]
    rw [hadd]
    have hm' : (array64 (base + 8#64) xs ⋆ (cell64 base x ⋆ F)) m := by fperm hm
    exact loadVal_array64_at (base := base + 8#64) hk' hm'

private theorem region_split_last8 {base : BitVec 64} {k : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hfit : (k + 1) * 8 ≤ 2 ^ 64) (hm : (region base ((k + 1) * 8) ⋆ F) m) :
    ∃ old : BitVec 64,
      (cell64 (base + BitVec.ofNat 64 (k * 8)) old ⋆ region base (k * 8) ⋆ F) m := by
  have hsp := region_split_at (p := base) (a := k * 8) (b := (k + 1) * 8) (by omega) hfit
  rw [hsp, show (k + 1) * 8 - k * 8 = 8 by omega] at hm
  have hmr : (region (base + BitVec.ofNat 64 (k * 8)) 8 ⋆ (region base (k * 8) ⋆ F)) m := by
    fperm hm
  obtain ⟨old, hm'⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hmr)
  change (cell64 (base + BitVec.ofNat 64 (k * 8)) old ⋆ (region base (k * 8) ⋆ F)) m at hm'
  exact ⟨old, by fperm hm'⟩

private theorem region_merge_cap {base : BitVec 64} {a cap : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hle : a ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (region base a ⋆ region (base + BitVec.ofNat 64 a) (cap - a) ⋆ F) m) :
    (region base cap ⋆ F) m := by
  rw [region_split_at (p := base) (a := a) (b := cap) hle hfit]; fperm hm

private theorem bv64_mul8_eq (k : BitVec 64) : k * 8#64 = BitVec.ofNat 64 (k.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]; rfl

private theorem bv64_shl3_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    (x <<< (3 : Nat)).toNat = x.toNat * 8 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem lkExpr_tag_eq5_iff (e : LkExpr) : lkExprTag e = 5#32 ↔ ∃ f a, e = .app f a := by
  cases e <;> simp [lkExprTag]

private theorem lkExpr_tag_eq6_iff (e : LkExpr) :
    lkExprTag e = 6#32 ↔ ∃ nm ty b bi, e = .lam nm ty b bi := by
  cases e <;> simp [lkExprTag]

private theorem lkExpr_tag_eq0_iff (e : LkExpr) : lkExprTag e = 0#32 ↔ ∃ i, e = .bvar i := by
  cases e <;> simp [lkExprTag]

private theorem cheapBeta_fold_loop_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec)
    {rt pool raw headP remBv : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {E : LkExprWorldOps W}
    {s0 s1 : σ} {ext : AllocMap} {le0 headE : LkExpr} {tailEs : List LkExpr}
    {tailPs : List (BitVec 64)} {cap : Nat} {F : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hrawNe : raw ≠ 0#64) (hrawNone : ext raw = none)
    (hcapLe : remBv.toNat * 8 ≤ cap) (hcapLt : cap < 2 ^ 64)
    (hrem61 : remBv.toNat < 2 ^ 61)
    (hst1 : W.Step s0 s1) (hheadR : W.RealE s0 headE headP)
    (hfa : lkListRel (W.RealE s0) tailEs tailPs)
    (htailLen : tailEs.length = remBv.toNat)
    (hfoldEq : tailEs.foldl LkExpr.app headE = lkExprCheapBetaReduce le0)
    (hm3 : (W.Inv s1 (AllocMap.insert ext raw cap) ⋆ array64 raw tailPs ⋆
      region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F) m3)
    (hQ : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ W.RealE s' (lkExprCheapBetaReduce le0) r) → Q (r, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p19 =>
        .let_ (Op.mk (OpCode.cmp CmpOp.ult i64 .bool (by decide))
          (Arg.var p19.1, Arg.var remBv, ())) fun p20 =>
        .jnz (Arg.var p20.1)
          (.let_ (Op.mk (OpCode.mul i64) (Arg.var p19.1, Arg.imm 8#64, ())) fun p21 =>
           .let_ (Op.mk (OpCode.add i64) (Arg.var raw, Arg.var p21.1, ())) fun p22 =>
           .load i64 (Arg.var p22.1) fun ld1 =>
           Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var ld1, ()) fun _ =>
           .let_ (Op.mk (OpCode.mul i64) (Arg.var p19.1, Arg.imm 8#64, ())) fun p24 =>
           .let_ (Op.mk (OpCode.add i64) (Arg.var raw, Arg.var p24.1, ())) fun p25 =>
           .load i64 (Arg.var p25.1) fun ld2 =>
           Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lk_expr_mk_app"
             (Arg.var rt, Arg.var p19.2.1, Arg.var ld2, ()) fun p26 =>
           .let_ (Op.mk (OpCode.cmp CmpOp.eq i64 .bool (by decide))
             (Arg.var p26.1, Arg.imm 0#64, ())) fun p27 =>
           .jnz (Arg.var p27.1)
             (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
               (Arg.var rt, Arg.var raw, ()) fun _ => .ret (Arg.imm 0#64, ()))
             (.let_ (Op.mk (OpCode.add i64) (Arg.var p19.1, Arg.imm 1#64, ())) fun p28 =>
              .jump Js.1 (Arg.var p28.1, Arg.var p26.1, ())))
          (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
            (Arg.var rt, Arg.var raw, ()) fun _ => .ret (Arg.var p19.2.1, ()))) Blocks.nil)
        fun Js => .jump Js.1 (Arg.imm 0#64, Arg.var headP, ())) m3 := by
  have hpsLen : tailPs.length = remBv.toNat := (lkListRel_length hfa).symm.trans htailLen
  let ext1 := AllocMap.insert ext raw cap
  let Ftail : Mem 64 → Prop :=
    array64 raw tailPs ⋆ region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8)
      ⋆ F
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × σ × LkExpr)
    (fun st => (st.1, st.2.1, ())) (fun st => remBv.toNat - st.1.toNat)
    (fun st => W.Step s0 st.2.2.1 ∧ st.1.toNat ≤ remBv.toNat ∧ W.RealE st.2.2.1 st.2.2.2 st.2.1 ∧
      (tailEs.drop st.1.toNat).foldl LkExpr.app st.2.2.2 = lkExprCheapBetaReduce le0)
    (fun st => W.Inv st.2.2.1 ext1) Ftail
    (fun _L hL => hL (0#64, headP, s1, headE) m3
      ⟨hst1, Nat.zero_le _, W.realE_mono hst1 hheadR, by simpa using hfoldEq⟩
      (by dsimp only [Ftail, ext1]; fperm hm3))
    fun _L ⟨jBv, accP, sCur, accE⟩ m4 ⟨hstCur, hjLe, haccR, haccFold⟩ hm4 ih5 => ?_
  dsimp only [Blocks.get] at hstCur hjLe haccR haccFold hm4 ⊢
  by_cases hjLt : jBv.toNat < remBv.toNat
  · have hult : jBv.ult remBv = true := by unfold BitVec.ult; simp [hjLt]
    have hjMul := bv64_mul8_eq jBv
    have hld1 : loadVal m4 i64 (raw + jBv * 8#64) = some (tailPs[jBv.toNat]'(by omega)) := by
      rw [hjMul]
      have hm4a : (array64 raw tailPs ⋆ (W.Inv sCur ext1 ⋆
          region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F)) m4 := by
        dsimp only [Ftail] at hm4; fperm hm4
      exact loadVal_array64_at (by omega) hm4a
    have hargReal0 : W.RealE s0 (tailEs[jBv.toNat]'(by omega)) (tailPs[jBv.toNat]'(by omega)) :=
      lkListRel_getElem hfa (by omega) (by omega)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply FC.Head.head_wp_load rfl hld1
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine W.inc_ok (W.valid_of_realE (W.realE_mono hstCur hargReal0)) hm4
          fun s2 m5 hst2 hm5 => ?_
        have hld2 : loadVal m5 i64 (raw + jBv * 8#64) = some (tailPs[jBv.toNat]'(by omega)) := by
          rw [hjMul]
          have hm5a : (array64 raw tailPs ⋆ (W.Inv s2 ext1 ⋆
              region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F)) m5 :=
            by dsimp only [Ftail] at hm5; fperm hm5
          exact loadVal_array64_at (by omega) hm5a
        have hst02 := W.step_trans hstCur hst2
        sym =>
          fsteps_nogrp
          ftactic =>
            apply FC.Head.head_wp_load rfl hld2
            apply wp_call_of_spec; apply hMkApp; dsimp only [vals, Arg.val]
            refine E.mk_app_ok (W.realE_mono hst2 haccR) (W.realE_mono hst02 hargReal0) hm5
              fun acc' s3 m6 hst3 hm6 hres' => ?_
            have hst03 := W.step_trans hst02 hst3
            rcases hres' with rfl | ⟨haccNe, haccR'⟩
            · clear ih5
              have hm6a : (array64 raw tailPs ⋆ (W.Inv s3 ext1 ⋆
                  region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆
                  F)) m6 := by dsimp only [Ftail] at hm6; fperm hm6
              have hm6r1 := array64_to_region (base := raw) (xs := tailPs) (by omega) hm6a
              rw [hpsLen] at hm6r1
              have hm6r1' : (region raw (remBv.toNat * 8) ⋆
                  region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆
                  (W.Inv s3 ext1 ⋆ F)) m6 := by fperm hm6r1
              have hm6r2 := region_merge_cap (base := raw) (a := remBv.toNat * 8) (cap := cap)
                hcapLe (by omega) hm6r1'
              have hm6r : (W.Inv s3 ext1 ⋆ region raw cap ⋆ F) m6 := by fperm hm6r2
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
                  refine W.free_ok hrawNe (AllocMap.insert_self ext raw cap) hm6r fun m7 hm7 => ?_
                  rw [AllocMap.erase_insert_of_none hrawNone] at hm7
                  exact hQ 0#64 s3 m7 hst03 hm7 (Or.inl rfl)
            · have hj1 : (jBv + 1#64).toNat = jBv.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hfold' : (tailEs.drop (jBv + 1#64).toNat).foldl LkExpr.app
                  (.app accE (tailEs[jBv.toNat]'(by omega))) = lkExprCheapBetaReduce le0 := by
                rw [← haccFold, hj1]
                conv => rhs; rw [List.drop_eq_getElem_cons (by rw [htailLen]; exact hjLt)]
                rfl
              have hih := ih5 (jBv + 1#64, acc', s3, .app accE (tailEs[jBv.toNat]'(by omega))) m6
                (by change remBv.toNat - (jBv + 1#64).toNat < remBv.toNat - jBv.toNat
                    rw [hj1]; omega)
                ⟨hst03, by dsimp only; rw [hj1]; omega, haccR', hfold'⟩ hm6
              clear ih5; sym => fsteps
  · have hult : jBv.ult remBv = false := by unfold BitVec.ult; simp [hjLt]
    have hjEq : jBv.toNat = remBv.toNat := by omega
    have hdropNil : tailEs.drop jBv.toNat = [] := List.drop_eq_nil_of_le (by omega)
    have haccFinal : accE = lkExprCheapBetaReduce le0 := by rw [← haccFold, hdropNil]; rfl
    have hm4a : (array64 raw tailPs ⋆ (W.Inv sCur ext1 ⋆
        region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F)) m4 := by
      dsimp only [Ftail] at hm4; fperm hm4
    have hm4r1 := array64_to_region (base := raw) (xs := tailPs) (by omega) hm4a
    rw [hpsLen] at hm4r1
    have hm4r1' : (region raw (remBv.toNat * 8) ⋆
        region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆
        (W.Inv sCur ext1 ⋆ F)) m4 := by fperm hm4r1
    have hm4r2 := region_merge_cap (base := raw) (a := remBv.toNat * 8) (cap := cap)
      hcapLe (by omega) hm4r1'
    have hm4r : (W.Inv sCur ext1 ⋆ region raw cap ⋆ F) m4 := by fperm hm4r2
    clear ih5
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine W.free_ok hrawNe (AllocMap.insert_self ext raw cap) hm4r fun m5 hm5 => ?_
        rw [AllocMap.erase_insert_of_none hrawNone] at hm5
        exact hQ accP sCur m5 hstCur hm5 (Or.inr (haccFinal ▸ haccR))

private theorem cheapBeta_fill_loop_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec)
    {rt pool e0 raw headP remBv : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {E : LkExprWorldOps W}
    {s0 : σ} {ext : AllocMap} {le0 headE : LkExpr}
    {finalI cap : Nat} {F : Mem 64 → Prop} {m1 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hrawNe : raw ≠ 0#64) (hrawNone : ext raw = none)
    (hcapLe : remBv.toNat * 8 ≤ cap) (hcapLt : cap < 2 ^ 64)
    (hnargs61 : (lkExprAppArgs le0).length < 2 ^ 61)
    (hfiLe : finalI ≤ (lkExprAppArgs le0).length)
    (hremEq : remBv.toNat = (lkExprAppArgs le0).length - finalI)
    (hre0 : W.RealE s0 le0 e0) (hheadR : W.RealE s0 headE headP)
    (hfoldEq : ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app headE = lkExprCheapBetaReduce le0)
    (hm1 : (W.Inv s0 (AllocMap.insert ext raw cap) ⋆ region raw cap ⋆ F) m1)
    (hQ : ∀ r s' m', W.Step s0 s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ W.RealE s' (lkExprCheapBetaReduce le0) r) → Q (r, ()) m') :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js => Blocks.cons (fun p16 =>
        .let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 .bool (by decide))
          (Arg.var p16.2.1, Arg.imm 0#64, ())) fun p17 =>
        .jnz (Arg.var p17.1)
          (.let_ (Op.mk (OpCode.sub i64) (Arg.var p16.2.1, Arg.imm 1#64, ())) fun p =>
           .let_ (Op.mk (OpCode.mul i64) (Arg.var p.1, Arg.imm 8#64, ())) fun p18 =>
           .let_ (Op.mk (OpCode.add i64) (Arg.var raw, Arg.var p18.1, ())) fun p19 =>
           Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
             (Arg.var p16.1, Arg.imm 1#32, ()) fun p20 =>
           .store (Arg.var p20.1) (Arg.var p19.1)
             (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
               (Arg.var p16.1, Arg.imm 0#32, ()) fun p21 =>
              .jump Js.1 (Arg.var p21.1, Arg.var p.1, ())))
          (Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var headP, ()) fun _ =>
           .group (sig := [[i64, i64]]) (fun Js2 => Blocks.cons (fun p19 =>
             .let_ (Op.mk (OpCode.cmp CmpOp.ult i64 .bool (by decide))
               (Arg.var p19.1, Arg.var remBv, ())) fun p20 =>
             .jnz (Arg.var p20.1)
               (.let_ (Op.mk (OpCode.mul i64) (Arg.var p19.1, Arg.imm 8#64, ())) fun p21 =>
                .let_ (Op.mk (OpCode.add i64) (Arg.var raw, Arg.var p21.1, ())) fun p22 =>
                .load i64 (Arg.var p22.1) fun ld1 =>
                Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var ld1, ()) fun _ =>
                .let_ (Op.mk (OpCode.mul i64) (Arg.var p19.1, Arg.imm 8#64, ())) fun p24 =>
                .let_ (Op.mk (OpCode.add i64) (Arg.var raw, Arg.var p24.1, ())) fun p25 =>
                .load i64 (Arg.var p25.1) fun ld2 =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lk_expr_mk_app"
                  (Arg.var rt, Arg.var p19.2.1, Arg.var ld2, ()) fun p26 =>
                .let_ (Op.mk (OpCode.cmp CmpOp.eq i64 .bool (by decide))
                  (Arg.var p26.1, Arg.imm 0#64, ())) fun p27 =>
                .jnz (Arg.var p27.1)
                  (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                    (Arg.var rt, Arg.var raw, ()) fun _ => .ret (Arg.imm 0#64, ()))
                  (.let_ (Op.mk (OpCode.add i64) (Arg.var p19.1, Arg.imm 1#64, ())) fun p28 =>
                   .jump Js2.1 (Arg.var p28.1, Arg.var p26.1, ())))
               (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
                 (Arg.var rt, Arg.var raw, ()) fun _ => .ret (Arg.var p19.2.1, ()))) Blocks.nil)
             fun Js2 => .jump Js2.1 (Arg.imm 0#64, Arg.var headP, ()))) Blocks.nil)
        fun Js => .jump Js.1 (Arg.var e0, Arg.var remBv, ())) m1 := by
  let ext1 := AllocMap.insert ext raw cap
  let Frest : Mem 64 → Prop :=
    region (raw + BitVec.ofNat 64 (remBv.toNat * 8)) (cap - remBv.toNat * 8) ⋆ F
  have hm1s : (W.Inv s0 ext1 ⋆ region raw (remBv.toNat * 8) ⋆ Frest) m1 := by
    have hsp := region_split_at (p := raw) (a := remBv.toNat * 8) (b := cap) hcapLe (by omega)
    rw [hsp] at hm1; dsimp only [ext1, Frest]; fperm hm1
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List (BitVec 64))
    (fun st => (st.1, st.2.1, ())) (fun st => st.2.1.toNat)
    (fun st => st.2.1.toNat ≤ remBv.toNat ∧
      W.RealE s0 (lkExprAppStep le0 (remBv.toNat - st.2.1.toNat)) st.1 ∧
      lkListRel (W.RealE s0) ((lkExprAppArgs le0).drop (finalI + st.2.1.toNat)) st.2.2)
    (fun st => W.Inv s0 ext1 ⋆ region raw (st.2.1.toNat * 8) ⋆
      array64 (raw + BitVec.ofNat 64 (st.2.1.toNat * 8)) st.2.2) Frest
    (fun _L hL => hL (e0, remBv, []) m1
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; simp only [lkExprAppStep]; exact hre0,
       by rw [show finalI + remBv.toNat = (lkExprAppArgs le0).length by omega,
            List.drop_eq_nil_of_le (Nat.le_refl _)]; trivial⟩
      (by simp only [array64, sep_emp]; fperm hm1s))
    fun _L ⟨curP, kBv, tailPs⟩ m2 ⟨hkLe, hcurPR, hfa⟩ hm2 ih4 => ?_
  dsimp only [Blocks.get] at hkLe hcurPR hfa hm2 ⊢
  by_cases hkPos : 0 < kBv.toNat
  · have hugt : (0#64 : BitVec 64).ult kBv = true := by unfold BitVec.ult; simp [hkPos]
    have hkSub : (kBv - 1#64).toNat = kBv.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ kBv.toNat; omega)]; rfl
    have hstepLt : remBv.toNat - kBv.toNat < (lkExprAppArgs le0).length := by omega
    obtain ⟨fStep, aStep, hstepEq, hstepNext, haStepEq⟩ :=
      lkExprAppStep_lt_is_app le0 (remBv.toNat - kBv.toNat) hstepLt
    rw [hstepEq] at hcurPR
    have hm2r : (region raw (((kBv - 1#64).toNat + 1) * 8) ⋆
        (W.Inv s0 ext1 ⋆ array64 (raw + BitVec.ofNat 64 (kBv.toNat * 8)) tailPs ⋆ Frest)) m2 := by
      rw [show ((kBv - 1#64).toNat + 1) * 8 = kBv.toNat * 8 by omega]; fperm hm2
    obtain ⟨oldW, hm2'⟩ := region_split_last8 (by omega) hm2r
    have hmul8 : (kBv - 1#64) * 8#64 = BitVec.ofNat 64 ((kBv - 1#64).toNat * 8) :=
      bv64_mul8_eq (kBv - 1#64)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        have hm2w : (W.Inv s0 ext1 ⋆ (cell64 (raw + BitVec.ofNat 64 ((kBv - 1#64).toNat * 8))
            oldW ⋆ region raw ((kBv - 1#64).toNat * 8) ⋆
            array64 (raw + BitVec.ofNat 64 (kBv.toNat * 8)) tailPs ⋆ Frest)) m2 := by fperm hm2'
        clear hm2 hm2r hm2'
        refine E.expr_app_arg_ok hcurPR hm2w fun argP hargR => ?_
        rw [← hmul8] at hm2w
        sym =>
          fsteps_nogrp
          ftactic =>
            rename_i m3 hm3
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            have hm3w : (W.Inv s0 ext1 ⋆ (cell64 (raw + (kBv - 1#64) * 8#64) argP ⋆
                region raw ((kBv - 1#64).toNat * 8) ⋆
                array64 (raw + BitVec.ofNat 64 (kBv.toNat * 8)) tailPs ⋆ Frest)) m3 := by
              fperm hm3
            refine E.expr_app_fn_ok hcurPR hm3w fun fnP' hfnP' => ?_
            have hnextStep : lkExprAppStep le0 (remBv.toNat - (kBv - 1#64).toNat) = fStep := by
              rw [show remBv.toNat - (kBv - 1#64).toNat = (remBv.toNat - kBv.toNat) + 1 by omega]
              exact hstepNext
            have hdropEq : (lkExprAppArgs le0).drop (finalI + (kBv - 1#64).toNat) =
                aStep :: (lkExprAppArgs le0).drop (finalI + kBv.toNat) := by
              rw [List.drop_eq_getElem_cons (by omega),
                show finalI + (kBv - 1#64).toNat + 1 = finalI + kBv.toNat by omega]
              congr 1; rw [haStepEq]
              congr 1; omega
            have hadd8 : raw + BitVec.ofNat 64 ((kBv - 1#64).toNat * 8) + 8 =
                raw + BitVec.ofNat 64 (kBv.toNat * 8) := by
              rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
                ← BitVec.ofNat_add, hkSub]
              congr 2; omega
            refine ih4 (fnP', kBv - 1#64, argP :: tailPs) m3
              (by dsimp only; rw [hkSub]; omega)
              ⟨by dsimp only; rw [hkSub]; omega, hnextStep ▸ hfnP', hdropEq ▸ ⟨hargR, hfa⟩⟩ ?_
            dsimp only [array64]; rw [hadd8]; rw [hmul8] at hm3w; fperm hm3w
  · have hugt : (0#64 : BitVec 64).ult kBv = false := by unfold BitVec.ult; simp [hkPos]
    have hk0 : kBv.toNat = 0 := by omega
    rw [hk0, Nat.add_zero] at hfa
    rw [hk0, Nat.zero_mul, BitVec.add_zero, region_zero_eq_emp, sep_emp] at hm2
    clear ih4
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        have hm2w : (W.Inv s0 ext1 ⋆ (array64 raw tailPs ⋆ Frest)) m2 := by fperm hm2
        refine W.inc_ok (W.valid_of_realE hheadR) hm2w fun s1 m3 hst1 hm3 => ?_
        exact cheapBeta_fold_loop_wp (E := E) hFree hInc hMkApp hrawNe hrawNone hcapLe hcapLt
          (by omega) hst1 hheadR hfa (by rw [List.length_drop]; omega) hfoldEq
          (by dsimp only [Frest] at hm3; fperm hm3) hQ

private theorem cheapBeta_bvar_walk_wp {Γ : Env}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    {rt pool e0 stInit : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {E : LkExprWorldOps W}
    {s0 : σ} {ext : AllocMap} {le0 : LkExpr}
    {F : Mem 64 → Prop} {m0 : Mem 64}
    {Q : Post [i64]} {X : XPost} {J2 : Cont [i64]}
    (hstLt : stInit.toNat < (lkExprAppArgs le0).length)
    (hre0 : W.RealE s0 le0 e0) (hm0 : (W.Inv s0 ext ⋆ F) m0)
    (hJ : ∀ hP, W.RealE s0 ((lkExprAppArgs le0)[(lkExprAppArgs le0).length - 1 - stInit.toNat]'(by
        omega)) hP → J2 (hP, ()) m0) :
    wp Γ Q X
      (.group (sig := [[i64, i64]]) (fun Js1 => Blocks.cons (fun p =>
        .let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 .bool (by decide))
          (Arg.var p.1, Arg.imm 0#64, ())) fun p21 =>
        .jnz (Arg.var p21.1)
          (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
            (Arg.var p.2.1, Arg.imm 0#32, ()) fun p22 =>
           .let_ (Op.mk (OpCode.sub i64) (Arg.var p.1, Arg.imm 1#64, ())) fun p23 =>
           .jump Js1.1 (Arg.var p23.1, Arg.var p22.1, ()))
          (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
            (Arg.var p.2.1, Arg.imm 1#32, ()) fun p24 =>
           .jump J2 (Arg.var p24.1, ()))) Blocks.nil)
        fun Js1 => .jump Js1.1 (Arg.var stInit, Arg.var e0, ())) m0 := by
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => st.1.toNat)
    (fun st => st.1.toNat ≤ stInit.toNat ∧
      W.RealE s0 (lkExprAppStep le0 (stInit.toNat - st.1.toNat)) st.2)
    (fun _ => Eq m0) emp
    (fun _L hL => hL (stInit, e0) m0
      ⟨Nat.le_refl _, by rw [Nat.sub_self]; simp only [lkExprAppStep]; exact hre0⟩
      (by rw [sep_emp]))
    fun _L ⟨stBv, pCur⟩ m3 ⟨hstLe, hpR⟩ hm3 ih3 => ?_
  rw [sep_emp] at hm3; subst hm3
  dsimp only [Blocks.get] at hstLe hpR ⊢
  by_cases hstPos : 0 < stBv.toNat
  · have hugt : (0#64 : BitVec 64).ult stBv = true := by unfold BitVec.ult; simp [hstPos]
    obtain ⟨fS, aS, hEqS, hNextS, _⟩ :=
      lkExprAppStep_lt_is_app le0 (stInit.toNat - stBv.toNat) (by omega)
    rw [hEqS] at hpR
    apply FC.Head.head_wp_cmp_ugt rfl rfl
    refine ⟨fun _ => ?_, fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine E.expr_app_fn_ok hpR hm0 fun pNext hpNext => ?_
    have hsub1 : (stBv - 1#64).toNat = stBv.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ stBv.toNat; omega)]; rfl
    have hstNext : lkExprAppStep le0 (stInit.toNat - (stBv - 1#64).toNat) = fS := by
      rw [show stInit.toNat - (stBv - 1#64).toNat = (stInit.toNat - stBv.toNat) + 1 by omega]
      exact hNextS
    apply FC.Head.head_wp_sub rfl rfl
    exact FC.Head.head_wp_jump rfl rfl (ih3 (stBv - 1#64, pNext) m0 (by dsimp only; omega)
      ⟨by dsimp only; omega, hstNext ▸ hpNext⟩ (by rw [sep_emp]))
  · have hugt : (0#64 : BitVec 64).ult stBv = false := by unfold BitVec.ult; simp [hstPos]
    have hst0 : stBv.toNat = 0 := by omega
    rw [hst0, Nat.sub_zero] at hpR
    obtain ⟨fS, aS, hEqS, _, haS⟩ := lkExprAppStep_lt_is_app le0 stInit.toNat hstLt
    rw [hEqS] at hpR
    clear ih3
    apply FC.Head.head_wp_cmp_ugt rfl rfl
    refine ⟨fun ht => absurd (ht.symm.trans hugt) (by decide), fun _ => ?_⟩
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine E.expr_app_arg_ok hpR hm0 fun hP hhP => ?_
    exact FC.Head.head_wp_jump rfl rfl (hJ hP (haS ▸ hhP))

public section

theorem lk_expr_cheap_beta_reduce_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHLB : Γ.Has "lk_expr_has_loose_bvars" lkExprHasLooseBVarsSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X, lkExprCheapBetaReduceSpec xs m Q X →
      Func.wp Γ lk_expr_cheap_beta_reduce.body xs m Q X := by
  dsimp [lk_expr_cheap_beta_reduce]
  rintro ⟨rt, e0, ⟨⟩⟩ m0 Q X ⟨pool, σ, W, E, s0, ext, le0, F, hre0, hnargsLt, hm0, hQ⟩
  unfold Func.wp lk_expr_cheap_beta_reduce_body
  have hnargsEq : (lkExprAppArgs le0).length = lkExprAppNumArgs le0 := lkExprAppArgs_length le0
  have hnargs61 : (lkExprAppArgs le0).length < 2 ^ 61 := hnargsEq ▸ hnargsLt
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine E.expr_tag_ok hre0 hm0 ?_
  apply FC.Head.head_wp_cmp_ne rfl rfl
  by_cases hApp0 : ∃ f0 a0, le0 = .app f0 a0
  · rcases hApp0 with ⟨f0, a0, hle0Eq⟩
    have htag0 : lkExprTag le0 = 5#32 := by rw [hle0Eq]; rfl
    rw [htag0]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkExpr)
      (fun st => (st.1, st.2.1, ())) (fun st => lkExprAppNumArgs st.2.2)
      (fun st => W.RealE s0 st.2.2 st.1 ∧ lkExprAppHead st.2.2 = lkExprAppHead le0 ∧
        st.2.1.toNat + lkExprAppNumArgs st.2.2 = (lkExprAppArgs le0).length)
      (fun _ => Eq m0) emp
      (fun _L hL => hL (e0, 0#64, le0) m0 ⟨hre0, rfl, by simp [hnargsEq]⟩ (by rw [sep_emp]))
      fun _L ⟨fnP, nBv, fnE⟩ m1 ⟨hfnR, hhdEq, hsum⟩ hm1 ih1 => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hfnR hhdEq hsum ⊢
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine E.expr_tag_ok hfnR hm0 ?_
    apply FC.Head.head_wp_cmp_eq rfl rfl
    by_cases hFnApp : ∃ fa aa, fnE = .app fa aa
    · rcases hFnApp with ⟨fa, aa, rfl⟩
      have htagA : lkExprTag (.app fa aa) = 5#32 := rfl
      rw [htagA]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine E.expr_app_fn_ok hfnR hm0 fun fnp' hfnp' => ?_
      have hn1 : (nBv + 1#64).toNat = nBv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by simp [lkExprAppNumArgs] at hsum; omega)]
      apply FC.Head.head_wp_add rfl rfl
      exact FC.Head.head_wp_jump rfl rfl (ih1 (fnp', nBv + 1#64, fa) m0 (by simp [lkExprAppNumArgs])
        ⟨hfnp', hhdEq, by dsimp only; rw [hn1]; simp [lkExprAppNumArgs] at hsum; omega⟩
        (by rw [sep_emp]))
    · have htagNe5 : lkExprTag fnE ≠ 5#32 := fun h => hFnApp ((lkExpr_tag_eq5_iff fnE).mp h)
      have hbf5 : (lkExprTag fnE == 5#32) = false := beq_false_of_ne htagNe5
      refine ⟨fun ht => absurd (ht.symm.trans hbf5) (by decide), fun _ => ?_⟩
      have hnum0 : lkExprAppNumArgs fnE = 0 := by
        cases fnE with
        | app fa aa => exact absurd ⟨fa, aa, rfl⟩ hFnApp
        | _ => rfl
      have hhdSelf : lkExprAppHead le0 = fnE := by
        rw [← hhdEq]; cases fnE with
        | app fa aa => exact absurd ⟨fa, aa, rfl⟩ hFnApp
        | _ => rfl
      have hnEq : nBv.toNat = (lkExprAppArgs le0).length := by omega
      clear ih1
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
      refine E.expr_tag_ok hfnR hm0 ?_
      apply FC.Head.head_wp_cmp_ne rfl rfl
      by_cases hLam : ∃ nm ty b bi, fnE = .lam nm ty b bi
      · rcases hLam with ⟨nm0, ty0, b0, bi0, hfnLam⟩
        have htag6 : lkExprTag fnE = 6#32 := by rw [hfnLam]; rfl
        rw [htag6]
        refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
        generalize hstrip : lkExprStripLams fnE (lkExprAppArgs le0).length = stripPair
        rcases stripPair with ⟨bodyE, finalI⟩
        have hfiLe : finalI ≤ (lkExprAppArgs le0).length := by
          have hle := lkExprStripLams_le (lkExprAppArgs le0).length fnE
          rw [hstrip] at hle; exact hle
        have hredEq := lkExprCheapBetaReduce_app_lam ⟨f0, a0, hle0Eq⟩ hhdSelf
          ⟨nm0, ty0, b0, bi0, hfnLam⟩ hstrip
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkExpr)
          (fun st => (st.1, st.2.1, ()))
          (fun st => (lkExprAppArgs le0).length - st.2.1.toNat)
          (fun st => st.2.1.toNat ≤ (lkExprAppArgs le0).length ∧
            W.RealE s0 st.2.2 st.1 ∧
            (lkExprStripLams st.2.2 ((lkExprAppArgs le0).length - st.2.1.toNat)).1 = bodyE ∧
            st.2.1.toNat +
              (lkExprStripLams st.2.2 ((lkExprAppArgs le0).length - st.2.1.toNat)).2 = finalI)
          (fun _ => Eq m0) emp
          (fun _L hL => hL (fnP, 0#64, fnE) m0
            ⟨Nat.zero_le _, hfnR, by simp [hstrip], by simp [hstrip]⟩ (by rw [sep_emp]))
          fun _L ⟨curB, curI, curE⟩ m2 ⟨hiLe, hcurR, hbdEq, hcntEq⟩ hm2 ih2 => ?_
        rw [sep_emp] at hm2; subst hm2
        dsimp only [Blocks.get] at hiLe hcurR hbdEq hcntEq ⊢
        refine wp_join_state0 (α := Unit)
          (fun _ m' => m0 = m' ∧ bodyE = curE ∧ curI.toNat = finalI) ?_ ?_
        · rintro _J1 _ _ ⟨rfl, hcurBeq, hcurIeq⟩
          subst hcurBeq
          refine wp_join_state1 (α := BitVec 64 × LkExpr) (t := i64) (fun st => st.1)
            (fun st m' => m0 = m' ∧ W.RealE s0 st.2 st.1 ∧
              ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app st.2 =
                lkExprCheapBetaReduce le0) ?_ ?_
          · rintro _J2 ⟨headP, headE⟩ _ ⟨rfl, hheadR, hfoldEq⟩
            dsimp only [Blocks.get]
            have hremTn : (nBv - curI).toNat = (lkExprAppArgs le0).length - finalI := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hnEq, hcurIeq]
            apply FC.Head.head_wp_sub rfl rfl
            apply FC.Head.head_wp_cmp_eq rfl rfl
            by_cases hrem0 : (lkExprAppArgs le0).length - finalI = 0
            · have hremBv0 : nBv - curI = 0#64 :=
                BitVec.eq_of_toNat_eq (by change (nBv - curI).toNat = 0; omega)
              have hbt0 : ((nBv - curI) == 0#64) = true := beq_iff_eq.mpr hremBv0
              refine ⟨fun _ => ?_, fun hf => absurd (hbt0.symm.trans hf) (by decide)⟩
              have hdropNil : (lkExprAppArgs le0).drop finalI = [] :=
                List.drop_eq_nil_of_le (by omega)
              have hheadRes : headE = lkExprCheapBetaReduce le0 := by
                rw [← hfoldEq, hdropNil]; rfl
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine W.inc_ok (W.valid_of_realE hheadR) hm0 fun s1 m1 hst1 hm1 => ?_
              exact hQ headP s1 m1 hst1 hm1 (Or.inr (hheadRes ▸ W.realE_mono hst1 hheadR))
            · have hremNe0 : nBv - curI ≠ 0#64 := fun h => by
                have := congrArg BitVec.toNat h
                change (nBv - curI).toNat = 0 at this; omega
              have hbf0 : ((nBv - curI) == 0#64) = false := beq_false_of_ne hremNe0
              refine ⟨fun ht => absurd (ht.symm.trans hbf0) (by decide), fun _ => ?_⟩
              have hshlTn : ((nBv - curI) <<< (3 : Nat)).toNat = (nBv - curI).toNat * 8 :=
                bv64_shl3_toNat_lt (by omega)
              apply FC.Head.head_wp_shl_imm (c := 3) rfl rfl
              apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
              refine W.malloc_ok hm0 fun raw m1 hres => ?_
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases hres with ⟨rfl, hm1⟩ | ⟨cap, hrawNe, hcapLe, hcapLt, _, hrawNone, hm1⟩
              · refine ⟨fun _ => hQ 0#64 s0 m1 (W.step_refl s0) hm1 (Or.inl rfl),
                  fun hf => absurd hf (by decide)⟩
              · have hbfR : (raw == 0#64) = false := beq_false_of_ne hrawNe
                refine ⟨fun ht => absurd (ht.symm.trans hbfR) (by decide), fun _ => ?_⟩
                rw [hshlTn] at hcapLe
                exact cheapBeta_fill_loop_wp (E := E) hFree hGet hInc hMkApp hrawNe hrawNone
                  hcapLe hcapLt hnargs61 hfiLe hremTn hre0 hheadR hfoldEq hm1 hQ
          · intro J2 hJ2
            apply wp_call_of_spec; apply hHLB; dsimp only [vals, Arg.val]
            refine E.expr_has_loose_bvars_ok hcurR hm0 ?_
            apply FC.Head.head_wp_cmp_eq rfl rfl
            by_cases hClosed : lkDataLooseBVarRange bodyE.data = 0
            · rw [ite_eq_left hClosed]
              refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
              have hfold : ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app bodyE =
                  lkExprCheapBetaReduce le0 := by
                rw [hredEq]; unfold lkExprCheapBetaReduceBody; dsimp only
                rw [ite_eq_left hClosed]
              exact FC.Head.head_wp_jump rfl rfl (hJ2 (curB, bodyE) m0 ⟨rfl, hcurR, hfold⟩)
            · rw [ite_eq_right hClosed]
              refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine E.expr_tag_ok hcurR hm0 ?_
              apply FC.Head.head_wp_cmp_eq rfl rfl
              by_cases hBvar : ∃ bidx, bodyE = .bvar bidx
              · rcases hBvar with ⟨bidx, hbodyEq⟩
                subst hbodyEq
                have htag0b : lkExprTag (.bvar bidx) = 0#32 := rfl
                rw [htag0b]
                refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine E.expr_bvar_idx_ok hcurR hm0 fun ip hisc hunbox _ => ?_
                have handNe : (ip &&& 1#64) ≠ 0#64 := by
                  unfold isTaggedScalar at hisc; simpa using hisc
                have hshrTn : (ip >>> (1 : Nat)).toNat = bidx := hunbox
                apply FC.Head.head_wp_and rfl rfl
                apply FC.Head.head_wp_cmp_eq rfl rfl
                have hbf0 : ((ip &&& 1#64) == 0#64) = false := beq_false_of_ne handNe
                refine ⟨fun ht => absurd (ht.symm.trans hbf0) (by decide), fun _ => ?_⟩
                apply FC.Head.head_wp_lshr_imm (c := 1) rfl rfl
                apply FC.Head.head_wp_cmp_uge rfl rfl
                by_cases hge : finalI ≤ bidx
                · have huge : curI.ule (ip >>> (1 : Nat)) = true := by
                    unfold BitVec.ule; rw [hcurIeq, hshrTn]; simp [hge]
                  refine ⟨fun _ => ?_, fun hf => absurd (huge.symm.trans hf) (by decide)⟩
                  have hredId : lkExprCheapBetaReduce le0 = le0 :=
                    hredEq.trans (lkExprCheapBetaReduceBody_bvar_ge hClosed hge)
                  apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                  refine W.inc_ok (W.valid_of_realE hre0) hm0 fun s1 m1 hst1 hm1 => ?_
                  exact hQ e0 s1 m1 hst1 hm1 (Or.inr (hredId.symm ▸ W.realE_mono hst1 hre0))
                · have hbLt : bidx < finalI := Nat.lt_of_not_ge hge
                  have huge : curI.ule (ip >>> (1 : Nat)) = false := by
                    unfold BitVec.ule; rw [hcurIeq, hshrTn]; simp [hge]
                  refine ⟨fun ht => absurd (ht.symm.trans huge) (by decide), fun _ => ?_⟩
                  have hbound : finalI - 1 - bidx < (lkExprAppArgs le0).length :=
                    Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                      (Nat.lt_of_lt_of_le
                        (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hbLt) Nat.zero_lt_one)
                        hfiLe)
                  have hfoldB : ((lkExprAppArgs le0).drop finalI).foldl LkExpr.app
                      ((lkExprAppArgs le0)[finalI - 1 - bidx]'hbound) =
                      lkExprCheapBetaReduce le0 :=
                    (hredEq.trans (lkExprCheapBetaReduceBody_bvar_lt hClosed hbLt hbound)).symm
                  clear hClosed hredEq
                  have hstepsTn : (nBv - (curI - (ip >>> (1 : Nat)))).toNat =
                      (lkExprAppArgs le0).length - (finalI - bidx) := by
                    have h1 : (curI - (ip >>> (1 : Nat))).toNat = finalI - bidx := by
                      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcurIeq, hshrTn]; omega),
                        hcurIeq, hshrTn]
                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hnEq, h1]; omega), hnEq, h1]
                  apply FC.Head.head_wp_sub rfl rfl
                  apply FC.Head.head_wp_sub rfl rfl
                  refine cheapBeta_bvar_walk_wp (E := E) hGet (by dsimp only [Arg.val]; omega)
                    hre0 hm0 fun hP hhP => ?_
                  have hidxA : (lkExprAppArgs le0).length - 1 -
                      (nBv - (curI - (ip >>> (1 : Nat)))).toNat = finalI - 1 - bidx := by omega
                  have hhP' : W.RealE s0 ((lkExprAppArgs le0)[finalI - 1 - bidx]'hbound) hP := by
                    dsimp only [Arg.val] at hhP
                    have helem : (lkExprAppArgs le0)[(lkExprAppArgs le0).length - 1 -
                        (nBv - (curI - (ip >>> (1 : Nat)))).toNat]'(by omega) =
                        (lkExprAppArgs le0)[finalI - 1 - bidx]'hbound := by simp only [hidxA]
                    exact helem ▸ hhP
                  exact hJ2 (hP, (lkExprAppArgs le0)[finalI - 1 - bidx]'hbound) m0
                    ⟨rfl, hhP', hfoldB⟩
              · have htagNe0 : lkExprTag bodyE ≠ 0#32 := fun h =>
                  hBvar ((lkExpr_tag_eq0_iff bodyE).mp h)
                have hredId : lkExprCheapBetaReduce le0 = le0 := by
                  rw [hredEq]
                  exact lkExprCheapBetaReduceBody_nonbvar hClosed (fun bidx h => hBvar ⟨bidx, h⟩)
                have hbf : (lkExprTag bodyE == 0#32) = false := beq_false_of_ne htagNe0
                refine ⟨fun ht => absurd (ht.symm.trans hbf) (by decide), fun _ => ?_⟩
                apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                refine W.inc_ok (W.valid_of_realE hre0) hm0 fun s1 m1 hst1 hm1 => ?_
                exact hQ e0 s1 m1 hst1 hm1 (Or.inr (hredId.symm ▸ W.realE_mono hst1 hre0))
        · intro J1 hJ1
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
          refine E.expr_tag_ok hcurR hm0 ?_
          apply FC.Head.head_wp_cmp_eq rfl rfl
          by_cases hCurLam : ∃ nm ty b bi, curE = .lam nm ty b bi
          · rcases hCurLam with ⟨nm1, ty1, b1, bi1, rfl⟩
            have htag6c : lkExprTag (.lam nm1 ty1 b1 bi1) = 6#32 := rfl
            rw [htag6c]
            refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
            apply FC.Head.head_wp_cmp_ult rfl rfl
            by_cases hiLt : curI.toNat < (lkExprAppArgs le0).length
            · have hult : curI.ult nBv = true := by unfold BitVec.ult; rw [hnEq]; simp [hiLt]
              refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine E.expr_lam_body_ok hcurR hm0 fun bp hbp => ?_
              have hi1 : (curI + 1#64).toNat = curI.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hsub : (lkExprAppArgs le0).length - curI.toNat =
                  ((lkExprAppArgs le0).length - (curI.toNat + 1)) + 1 := by omega
              rw [hsub] at hbdEq hcntEq
              simp only [lkExprStripLams] at hbdEq hcntEq
              apply FC.Head.head_wp_add rfl rfl
              exact FC.Head.head_wp_jump rfl rfl
                (ih2 (bp, curI + 1#64, b1) m0 (by dsimp only; rw [hi1]; omega)
                  ⟨by dsimp only; rw [hi1]; omega, hbp,
                   by dsimp only; rw [hi1]; exact hbdEq,
                   by dsimp only; rw [hi1]; omega⟩ (by rw [sep_emp]))
            · have hult : curI.ult nBv = false := by unfold BitVec.ult; rw [hnEq]; simp [hiLt]
              refine ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => ?_⟩
              have hsub0 : (lkExprAppArgs le0).length - curI.toNat = 0 := by omega
              rw [hsub0] at hbdEq hcntEq
              simp only [lkExprStripLams] at hbdEq hcntEq
              exact FC.Head.head_wp_jump rfl rfl (hJ1 () m0 ⟨rfl, hbdEq.symm, by omega⟩)
          · have htagNe6c : lkExprTag curE ≠ 6#32 := fun h =>
              hCurLam ((lkExpr_tag_eq6_iff curE).mp h)
            have hbf6 : (lkExprTag curE == 6#32) = false := beq_false_of_ne htagNe6c
            refine ⟨fun ht => absurd (ht.symm.trans hbf6) (by decide), fun _ => ?_⟩
            have hst0 := lkExprStripLams_nonlam ((lkExprAppArgs le0).length - curI.toNat)
              (fun nm ty b bi h => hCurLam ⟨nm, ty, b, bi, h⟩)
            rw [hst0] at hbdEq hcntEq
            dsimp only at hbdEq hcntEq
            exact FC.Head.head_wp_jump rfl rfl (hJ1 () m0 ⟨rfl, hbdEq.symm, by omega⟩)
      · have htagNe6 : lkExprTag fnE ≠ 6#32 := fun h => hLam ((lkExpr_tag_eq6_iff fnE).mp h)
        have hbt6 : (lkExprTag fnE != 6#32) = true := bne_iff_ne.mpr htagNe6
        refine ⟨fun _ => ?_, fun hf => absurd (hbt6.symm.trans hf) (by decide)⟩
        have hredId : lkExprCheapBetaReduce le0 = le0 := by
          unfold lkExprCheapBetaReduce; rw [hle0Eq]; dsimp only
          rw [show lkExprAppHead (.app f0 a0) = fnE by rw [← hle0Eq]; exact hhdSelf]
          cases fnE with
          | lam nm ty b bi => exact absurd ⟨nm, ty, b, bi, rfl⟩ hLam
          | _ => rfl
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine W.inc_ok (W.valid_of_realE hre0) hm0 fun s1 m1 hst1 hm1 => ?_
        exact hQ e0 s1 m1 hst1 hm1 (Or.inr (hredId.symm ▸ W.realE_mono hst1 hre0))
  · have htagNe5 : lkExprTag le0 ≠ 5#32 := fun h => hApp0 ((lkExpr_tag_eq5_iff le0).mp h)
    have hbt5 : (lkExprTag le0 != 5#32) = true := bne_iff_ne.mpr htagNe5
    refine ⟨fun _ => ?_, fun hf => absurd (hbt5.symm.trans hf) (by decide)⟩
    have hredId : lkExprCheapBetaReduce le0 = le0 := by
      cases le0 with
      | app f0 a0 => exact absurd ⟨f0, a0, rfl⟩ hApp0
      | _ => rfl
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    refine W.inc_ok (W.valid_of_realE hre0) hm0 fun s1 m1 hst1 hm1 => ?_
    exact hQ e0 s1 m1 hst1 hm1 (Or.inr (hredId.symm ▸ W.realE_mono hst1 hre0))

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
