/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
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
# Shared Memory Views, Stack Helpers, & Allocating World for `Core/` Algorithms
(`ProofsCoreAlgCommon.lean`)

Reusable zero-`sorry`, `<= std3` verification infrastructure shared by all `Core/` loop algorithm
proofs (`ExprEq`, `ExprMap`, `Abstract`, `Instantiate`, `Implicit`, `Level3..5`):
1. Direct read-only memory realizations `lkLiteralMemAt`, `lkSyntaxPreresolvedMemAt`,
   `lkSyntaxMemAt`, `lkDataValueMemAt`, `lkMDataMemAt`, `lkExprMemAt`, plus `LkExprMemDet`,
   `LkIntPairCompat`, `lkExprSize`, `lkExprDfsWork`, and `sep_eq_lift` accessors.
2. Generalized `bytes64` word-buffer load/store/push/pop/realloc lemmas for 1-to-6-word stacks.
3. Parametric allocating runtime world `LkCoreAllocWorld` & `LkRepCacheBuf` supporting exact
   functional specifications for DAG-memoized post-order DFS `Expr`/`Level` transformers while
   composing seamlessly with `lkCoreCert` (`lkDecCoreSpec`, `lkExprUpdate*Spec`, `lkRepCache*Spec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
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
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open scoped LeanQbe.T.FC

public section

/-! ## 1. Direct Read-Only Memory Views (`Literal`, `Syntax`, `DataValue`, `MData`, `Expr`) -/

/-- Compatibility of an abstract `Int` memory predicate `IntAt` with `lk_int_eq`. -/
@[expose] def LkIntPairCompat (IntAt : BitVec 64 → Int → Prop) (m : Mem 64) : Prop :=
  ∀ a b za zb, IntAt a za → IntAt b zb →
    if a = b then za = zb
    else if isTaggedScalar a = true ∨ isTaggedScalar b = true then za ≠ zb
    else ∃ (sa sb : BitVec 32) (la lb : List (BitVec 64)),
      lkSignedMpzAt a sa la m ∧ lkSignedMpzAt b sb lb m ∧
      (sa == sb && la == lb) = (za == zb)

theorem lkIntPairCompat_lift_m {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop}
    {mR m' : Mem 64} (hF : (F ⋆ Eq mR) m') (hc : LkIntPairCompat IntAt mR) :
    LkIntPairCompat IntAt m' := by
  intro a b za zb ha hb
  have h := hc a b za zb ha hb
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢; exact h
  · rw [ite_eq_right hab] at h ⊢
    by_cases hsc : isTaggedScalar a = true ∨ isTaggedScalar b = true
    · rw [ite_eq_left hsc] at h ⊢; exact h
    · rw [ite_eq_right hsc] at h ⊢
      rcases h with ⟨sa, sb, la, lb, ⟨hsa1, hsa2, mda, Fa, hma⟩,
        ⟨hsb1, hsb2, mdb, Fb, hmb⟩, heq⟩
      refine ⟨sa, sb, la, lb,
        ⟨hsa1, hsa2, mda, Fa ⋆ F, sep_eq_lift hma hF⟩,
        ⟨hsb1, hsb2, mdb, Fb ⋆ F, sep_eq_lift hmb hF⟩, heq⟩

/-- Direct read-only memory view of `LkLiteral` (`natVal = tag 0`, `strVal = tag 1`). -/
@[expose] def lkLiteralMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    LkLiteral → BitVec 64 → Prop
  | .natVal n, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 0#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      NatAt np n
  | .strVal bs, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (sp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ R) m ∧
      lkStringMemAt sp bs m

/-- Direct read-only memory view of `LkSyntaxPreresolved`. -/
@[expose] def lkSyntaxPreresolvedMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    LkSyntaxPreresolved → BitVec 64 → Prop
  | .namespace ns, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 0#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      lkNameMemAt NatAt m ns np
  | .decl nm flds, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np fp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) fp ⋆ R) m ∧
      lkNameMemAt NatAt m nm np ∧
      lkListMemAt (fun q bs => lkStringMemAt q bs m) m flds fp

mutual
/-- Direct read-only memory view of `LkSyntax` (`missing = 1`, `node = tag 1`, `atom = tag 2`,
`ident = tag 3`). -/
@[expose] def lkSyntaxMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    LkSyntax → BitVec 64 → Prop
  | .missing, p => p = 1#64
  | .node _ kind args, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (ip kp ap : BitVec 64) (elems : List (BitVec 64))
      (R Ra : Mem 64 → Prop),
      hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) kp ⋆ cell64 (p + 24#64) ap ⋆ R) m ∧
      lkNameMemAt NatAt m kind kp ∧
      elems.length < 2 ^ 64 ∧
      (cell64 (ap + 8#64) (BitVec.ofNat 64 elems.length) ⋆
        array64 (ap + 24#64) elems ⋆ Ra) m ∧
      lkSyntaxListMemAt NatAt m args elems
  | .atom _ val, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (ip vp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) vp ⋆ R) m ∧
      lkStringMemAt vp val m
  | .ident _ rawVal val preres, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (ip rp vp pp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) rp ⋆ cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) pp ⋆ R) m ∧
      lkSubstringRawAt rp rawVal m ∧
      lkNameMemAt NatAt m val vp ∧
      lkListMemAt (fun q pr => lkSyntaxPreresolvedMemAt NatAt m pr q) m preres pp

@[expose] def lkSyntaxListMemAt (NatAt : BitVec 64 → Nat → Prop) (m : Mem 64) :
    List LkSyntax → List (BitVec 64) → Prop
  | [], [] => True
  | s :: ss, p :: ps => lkSyntaxMemAt NatAt m s p ∧ lkSyntaxListMemAt NatAt m ss ps
  | _, _ => False
end

/-- Direct read-only memory view of `LkDataValue`. -/
@[expose] def lkDataValueMemAt (NatAt : BitVec 64 → Nat → Prop)
    (IntAt : BitVec 64 → Int → Prop) (m : Mem 64) : LkDataValue → BitVec 64 → Prop
  | .ofString s, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (sp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 0#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ R) m ∧
      lkStringMemAt sp s m
  | .ofBool b, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell (t := i8) (p + 8#64) (if b then 1#8 else 0#8) ⋆ R) m
  | .ofName n, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      lkNameMemAt NatAt m n np
  | .ofNat n, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ R) m ∧
      NatAt np n
  | .ofInt z, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (ip : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 4#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ R) m ∧
      IntAt ip z
  | .ofSyntax s, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (sp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ R) m ∧
      lkSyntaxMemAt NatAt m s sp

/-- Direct read-only memory view of an `MData` entry pair `(Name, DataValue)`. -/
@[expose] def lkMDataEntryMemAt (NatAt : BitVec 64 → Nat → Prop)
    (IntAt : BitVec 64 → Int → Prop) (m : Mem 64) :
    (LkName × LkDataValue) → BitVec 64 → Prop
  | (k, v), p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (kp vp : BitVec 64) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) kp ⋆
        cell64 (p + 16#64) vp ⋆ R) m ∧
      lkNameMemAt NatAt m k kp ∧ lkDataValueMemAt NatAt IntAt m v vp

/-- Direct read-only memory view of `LkMData` (`List (LkName × LkDataValue)`). -/
@[expose] def lkMDataMemAt (NatAt : BitVec 64 → Nat → Prop)
    (IntAt : BitVec 64 → Int → Prop) (m : Mem 64) :
    List (LkName × LkDataValue) → BitVec 64 → Prop :=
  lkListMemAt (fun q kv => lkMDataEntryMemAt NatAt IntAt m kv q) m

/-- Direct read-only memory view of all 12 `LkExpr` constructors with exact `Expr.Data`,
`BinderInfo`, `nondep`, and recursive child views. -/
@[expose] def lkExprMemAt (NatAt : BitVec 64 → Nat → Prop)
    (IntAt : BitVec 64 → Int → Prop) (m : Mem 64) : LkExpr → BitVec 64 → Prop
  | .bvar i, p =>
    isTaggedScalar p = false ∧ i < lkExprMaxBvr ∧
    ∃ (hdr : LeanObjHdr) (ip : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 0#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆
        cell64 (p + 16#64) (LkExpr.bvar i).data ⋆ R) m ∧
      NatAt ip i ∧ isTaggedScalar ip = true ∧ (lkUnbox ip).toNat = i
  | .fvar id, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 1#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.fvar id).data ⋆ R) m ∧
      lkNameMemAt NatAt m id np
  | .mvar id, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 2#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) (LkExpr.mvar id).data ⋆ R) m ∧
      lkNameMemAt NatAt m id np
  | .sort u, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (up : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 3#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆
        cell64 (p + 16#64) (LkExpr.sort u).data ⋆ R) m ∧
      lkLevelMemAt NatAt m u up
  | .const nm us, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np usp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 4#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) usp ⋆ cell64 (p + 24#64) (LkExpr.const nm us).data ⋆ R) m ∧
      lkNameMemAt NatAt m nm np ∧
      lkListMemAt (fun q u => lkLevelMemAt NatAt m u q) m us usp
  | .app f a, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (fp ap : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 5#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆
        cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) (LkExpr.app f a).data ⋆ R) m ∧
      lkExprMemAt NatAt IntAt m f fp ∧ lkExprMemAt NatAt IntAt m a ap
  | .lam nm ty body bi, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 6#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.lam nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) m ∧
      lkNameMemAt NatAt m nm np ∧
      lkExprMemAt NatAt IntAt m ty tp ∧ lkExprMemAt NatAt IntAt m body bp
  | .forallE nm ty body bi, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np tp bp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 7#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
        cell64 (p + 32#64) (LkExpr.forallE nm ty body bi).data ⋆
        cell (t := i8) (p + 40#64) bi.toU8 ⋆ R) m ∧
      lkNameMemAt NatAt m nm np ∧
      lkExprMemAt NatAt IntAt m ty tp ∧ lkExprMemAt NatAt IntAt m body bp
  | .letE nm ty val body nondep, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (np tp vp bp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 8#8 ∧ hdr.other = 4#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
        cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆
        cell64 (p + 40#64) (LkExpr.letE nm ty val body nondep).data ⋆
        cell (t := i8) (p + 48#64) (if nondep then 1#8 else 0#8) ⋆ R) m ∧
      lkNameMemAt NatAt m nm np ∧
      lkExprMemAt NatAt IntAt m ty tp ∧ lkExprMemAt NatAt IntAt m val vp ∧
      lkExprMemAt NatAt IntAt m body bp
  | .lit l, p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (lp : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 9#8 ∧ hdr.other = 1#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) lp ⋆
        cell64 (p + 16#64) (LkExpr.lit l).data ⋆ R) m ∧
      lkLiteralMemAt NatAt m l lp
  | .mdata md e', p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (mp ep : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 10#8 ∧ hdr.other = 2#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆
        cell64 (p + 16#64) ep ⋆ cell64 (p + 24#64) (LkExpr.mdata md e').data ⋆ R) m ∧
      lkMDataMemAt NatAt IntAt m md mp ∧ lkExprMemAt NatAt IntAt m e' ep
  | .proj sn idx e', p =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (sp ip ep : BitVec 64) (R : Mem 64 → Prop),
      hdr.tag = 11#8 ∧ hdr.other = 3#8 ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆
        cell64 (p + 16#64) ip ⋆ cell64 (p + 24#64) ep ⋆
        cell64 (p + 32#64) (LkExpr.proj sn idx e').data ⋆ R) m ∧
      lkNameMemAt NatAt m sn sp ∧ NatAt ip idx ∧ lkExprMemAt NatAt IntAt m e' ep

/-- Functional determinism of `lkExprMemAt` (follows from canonical pointer sharing). -/
@[expose] def LkExprMemDet (NatAt : BitVec 64 → Nat → Prop)
    (IntAt : BitVec 64 → Int → Prop) (m : Mem 64) : Prop :=
  ∀ p e1 e2, lkExprMemAt NatAt IntAt m e1 p → lkExprMemAt NatAt IntAt m e2 p → e1 = e2

/-- Constructor tag (`0..11`) of `LkExpr`. -/
@[expose] def lkExprTag : LkExpr → BitVec 32
  | .bvar _ => 0#32
  | .fvar _ => 1#32
  | .mvar _ => 2#32
  | .sort _ => 3#32
  | .const _ _ => 4#32
  | .app _ _ => 5#32
  | .lam _ _ _ _ => 6#32
  | .forallE _ _ _ _ => 7#32
  | .letE _ _ _ _ _ => 8#32
  | .lit _ => 9#32
  | .mdata _ _ => 10#32
  | .proj _ _ _ => 11#32

/-- Structural node count of `LkExpr` (termination measure for worklist DFS loops). -/
@[expose] def lkExprSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => lkExprSize f + lkExprSize a + 1
  | .lam _ t b _ => lkExprSize t + lkExprSize b + 1
  | .forallE _ t b _ => lkExprSize t + lkExprSize b + 1
  | .letE _ t v b _ => lkExprSize t + lkExprSize v + lkExprSize b + 1
  | .mdata _ e => lkExprSize e + 1
  | .proj _ _ e => lkExprSize e + 1

theorem lkExprSize_pos (e : LkExpr) : 0 < lkExprSize e := by
  cases e <;> simp [lkExprSize]

/-- Post-order iterative DFS step measure (`>= 2` on every `LkExpr`, strictly decreasing by >= 1
on every descent, state advance, and frame pop). -/
@[expose] def lkExprDfsWork : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 2
  | .app f a => 3 + lkExprDfsWork f + lkExprDfsWork a
  | .lam _ t b _ => 3 + lkExprDfsWork t + lkExprDfsWork b
  | .forallE _ t b _ => 3 + lkExprDfsWork t + lkExprDfsWork b
  | .letE _ t v b _ => 4 + lkExprDfsWork t + lkExprDfsWork v + lkExprDfsWork b
  | .mdata _ e => 2 + lkExprDfsWork e
  | .proj _ _ e => 2 + lkExprDfsWork e

theorem lkExprDfsWork_ge2 (e : LkExpr) : 2 ≤ lkExprDfsWork e := by
  cases e <;> simp [lkExprDfsWork] <;> omega

/-- Remaining work measure for a post-order DFS frame `(origExpr, stage)` on the explicit stack. -/
@[expose] def lkExprFrameWork : LkExpr → Nat → Nat
  | .app _ a, 0 => 2 + lkExprDfsWork a
  | .app _ _, _ => 1
  | .lam _ _ b _, 0 => 2 + lkExprDfsWork b
  | .lam _ _ _ _, _ => 1
  | .forallE _ _ b _, 0 => 2 + lkExprDfsWork b
  | .forallE _ _ _ _, _ => 1
  | .letE _ _ v b _, 0 => 3 + lkExprDfsWork v + lkExprDfsWork b
  | .letE _ _ _ b _, 1 => 2 + lkExprDfsWork b
  | .letE _ _ _ _ _, _ => 1
  | .mdata _ _, _ => 1
  | .proj _ _ _, _ => 1
  | _, _ => 1

/-- Sum of remaining work across a list of post-order DFS frames. -/
@[expose] def lkExprStackWork : List (LkExpr × Nat) → Nat
  | [] => 0
  | (e, st) :: rest => lkExprFrameWork e st + lkExprStackWork rest

theorem lkExprStackWork_append (a b : List (LkExpr × Nat)) :
    lkExprStackWork (a ++ b) = lkExprStackWork a + lkExprStackWork b := by
  induction a with
  | nil => simp [lkExprStackWork]
  | cons x xs ih =>
    rcases x with ⟨e, st⟩
    simp only [List.cons_append, lkExprStackWork, ih, Nat.add_assoc]

/-! ## 2. Read-Only Accessor Lift Lemmas for `lkExprMemAt` -/

theorem bv64_add_oth3 (p : BitVec 64) :
    p + 8#64 + ((3#8 : BitVec 8).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_add_oth4 (p : BitVec 64) :
    p + 8#64 + ((4#8 : BitVec 8).setWidth 64 <<< 3) = p + 40#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_add_off2_c (p : BitVec 64) :
    p + 8#64 + ((2 : BitVec 32).setWidth 64 <<< 3) = p + 24#64 := by
  rw [BitVec.add_assoc]; rfl

theorem bv64_add_off3_c (p : BitVec 64) :
    p + 8#64 + ((3 : BitVec 32).setWidth 64 <<< 3) = p + 32#64 := by
  rw [BitVec.add_assoc]; rfl

theorem lkExprMemAt_hdr_data {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {m : Mem 64} {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt m e p) :
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      hdr.tag.setWidth 32 = lkExprTag e ∧
      (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R) m := by
  cases e with
  | bvar i =>
    rcases he with ⟨hns, _, hdr, ip, R, ht, ho, hm, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) ip ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth1]; fperm hm⟩
  | fvar id =>
    rcases he with ⟨hns, hdr, np, R, ht, ho, hm, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) np ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth1]; fperm hm⟩
  | mvar id =>
    rcases he with ⟨hns, hdr, np, R, ht, ho, hm, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) np ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth1]; fperm hm⟩
  | sort u =>
    rcases he with ⟨hns, hdr, up, R, ht, ho, hm, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) up ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth1]; fperm hm⟩
  | const nm us =>
    rcases he with ⟨hns, hdr, np, usp, R, ht, ho, hm, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) usp ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth2]; fperm hm⟩
  | app f a =>
    rcases he with ⟨hns, hdr, fp, ap, R, ht, ho, hm, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) fp ⋆ cell64 (p + 16#64) ap ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth2]; fperm hm⟩
  | lam nm ty body bi =>
    rcases he with ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, _, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
      cell (t := i8) (p + 40#64) bi.toU8 ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth3]; fperm hm⟩
  | forallE nm ty body bi =>
    rcases he with ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, _, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) bp ⋆
      cell (t := i8) (p + 40#64) bi.toU8 ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth3]; fperm hm⟩
  | letE nm ty val body nondep =>
    rcases he with ⟨hns, hdr, np, tp, vp, bp, R, ht, ho, hm, _, _, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆ cell64 (p + 24#64) vp ⋆
      cell64 (p + 32#64) bp ⋆ cell (t := i8) (p + 48#64) (if nondep then 1#8 else 0#8) ⋆ R,
      by rw [ht]; rfl, by rw [ho, bv64_add_oth4]; fperm hm⟩
  | lit l =>
    rcases he with ⟨hns, hdr, lp, R, ht, ho, hm, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) lp ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth1]; fperm hm⟩
  | mdata md e' =>
    rcases he with ⟨hns, hdr, mp, ep, R, ht, ho, hm, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) mp ⋆ cell64 (p + 16#64) ep ⋆ R, by rw [ht]; rfl,
      by rw [ho, bv64_add_oth2]; fperm hm⟩
  | proj sn idx e' =>
    rcases he with ⟨hns, hdr, sp, ip, ep, R, ht, ho, hm, _, _, _⟩
    exact ⟨hns, hdr, cell64 (p + 8#64) sp ⋆ cell64 (p + 16#64) ip ⋆ cell64 (p + 24#64) ep ⋆ R,
      by rw [ht]; rfl, by rw [ho, bv64_add_oth3]; fperm hm⟩

theorem lkExprMemAt_tag_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (lkExprTag e, ()) m') :
    lkObjTagSpec (p, ()) m' Q X := by
  obtain ⟨hns, hdr, R, ht, hm⟩ := lkExprMemAt_hdr_data he
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
  have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      (cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R)) mR := by fperm hm
  refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
  rw [ht]; exact hQ

theorem lkExprMemAt_data_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (e.data, ()) m') :
    lkExprDataSpec (p, ()) m' Q X := by
  obtain ⟨_, hdr, R, _, hm⟩ := lkExprMemAt_hdr_data he
  dsimp only [lkExprDataSpec]
  have hm1 : ((LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data) ⋆ R) mR := by fperm hm
  have hm2 := sep_eq_lift hm1 hF
  exact ⟨hdr, e.data, R ⋆ F, by fperm hm2, hQ⟩

theorem lkExprMemAt_hash_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (lkDataHash e.data, ()) m') :
    lkExprHashSpec (p, ()) m' Q X := by
  dsimp only [lkExprHashSpec]
  exact lkExprMemAt_data_lift hF he hQ

theorem lkExprMemAt_looseBVarRange_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (BitVec.ofNat 64 (lkDataLooseBVarRange e.data), ()) m') :
    lkExprLooseBVarRangeSpec (p, ()) m' Q X := by
  dsimp only [lkExprLooseBVarRangeSpec]
  exact lkExprMemAt_data_lift hF he hQ

theorem lkExprMemAt_hasLooseBVars_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : Q (if lkDataLooseBVarRange e.data ≠ 0 then 1#32 else 0#32, ()) m') :
    lkExprHasLooseBVarsSpec (p, ()) m' Q X := by
  dsimp only [lkExprHasLooseBVarsSpec]
  exact lkExprMemAt_data_lift hF he hQ

theorem lkExprMemAt_isExclusive_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m') :
    lkIsExclusiveSpec (p, ()) m' Q X := by
  obtain ⟨_, hdr, R, _, hm⟩ := lkExprMemAt_hdr_data he
  dsimp only [lkIsExclusiveSpec]
  by_cases hskip : p = 0#64 ∨ isTaggedScalar p = true
  · rw [ite_eq_left hskip]; exact hQ 0#32 (Or.inl rfl)
  · rw [ite_eq_right hskip]
    have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
        (cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R)) mR := by fperm hm
    refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
    by_cases h1 : lkRcIsExcl hdr.rc = true
    · rw [ite_eq_left h1]; exact hQ 1#32 (Or.inr rfl)
    · rw [ite_eq_right h1]; exact hQ 0#32 (Or.inl rfl)

theorem lkExprMemAt_isLikelyUnshared_lift {NatAt : BitVec 64 → Nat → Prop}
    {IntAt : BitVec 64 → Int → Prop} {F : Mem 64 → Prop} {mR m' : Mem 64}
    (hF : (F ⋆ Eq mR) m') {e : LkExpr} {p : BitVec 64}
    (he : lkExprMemAt NatAt IntAt mR e p)
    {Q : Tup Val [i32] → Mem 64 → Prop} {X : XPost}
    (hQ : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m') :
    lkIsLikelyUnsharedSpec (p, ()) m' Q X := by
  obtain ⟨hns, hdr, R, _, hm⟩ := lkExprMemAt_hdr_data he
  dsimp only [lkIsLikelyUnsharedSpec]
  rw [ite_eq_right (by simp [hns])]
  have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      (cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) e.data ⋆ R)) mR := by fperm hm
  refine ⟨hdr, _, sep_eq_lift hm1 hF, ?_⟩
  by_cases h1 : hdr.rc = 1#32 ∨ hdr.rc = 4294967295#32
  · rw [ite_eq_left h1]; exact hQ 1#32 (Or.inr rfl)
  · rw [ite_eq_right h1]; exact hQ 0#32 (Or.inl rfl)

/-! ## 3. Generalized `bytes64` N-Word Stack Helpers -/

theorem bytes64_length_eq (ws : List (BitVec 64)) : (bytes64 ws).length = 8 * ws.length :=
  bytes64_length ws

theorem bytes64_take_drop_split (ws : List (BitVec 64)) (k : Nat) (hk : k < ws.length) :
    ws = ws.take k ++ ws[k] :: ws.drop (k + 1) := by
  have h := (List.take_append_drop k ws).symm
  rw [List.drop_eq_getElem_cons hk] at h
  exact h

theorem bytes64_split_word {base : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Nat}
    (hk : k < ws.length) (hfit : 8 * ws.length + tail.length < 2 ^ 64)
    (hm : (bytes base (bytes64 ws ++ tail) ⋆ F) m) :
    (cell64 (base + BitVec.ofNat 64 (8 * k)) ws[k] ⋆
      bytes base (bytes64 (ws.take k)) ⋆
      bytes (base + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F) m := by
  have hsplit := bytes64_take_drop_split ws k hk
  have hm1 : (bytes base (bytes64 (ws.take k) ++ (bytes64 [ws[k]] ++
      (bytes64 (ws.drop (k + 1)) ++ tail))) ⋆ F) m := by
    have heq : bytes64 ws ++ tail = bytes64 (ws.take k) ++
        (bytes64 [ws[k]] ++ (bytes64 (ws.drop (k + 1)) ++ tail)) := by
      conv => lhs; rw [hsplit]
      rw [bytes64_append, show ws[k] :: ws.drop (k + 1) = [ws[k]] ++ ws.drop (k + 1) from rfl,
        bytes64_append]
      simp only [List.append_assoc]
    rwa [heq] at hm
  have hlt1 : (bytes64 (ws.take k)).length = 8 * k := by
    rw [bytes64_length_eq, List.length_take_of_le (by omega)]
  have hlt2 : (bytes64 [ws[k]]).length = 8 := by rw [bytes64_length_eq]; rfl
  have hlt3 : (bytes64 (ws.drop (k + 1)) ++ tail).length =
      8 * (ws.length - (k + 1)) + tail.length := by
    rw [List.length_append, bytes64_length_eq, List.length_drop]
  have htot1 : (bytes64 (ws.take k) ++
      (bytes64 [ws[k]] ++ (bytes64 (ws.drop (k + 1)) ++ tail))).length ≤ 2 ^ 64 := by
    simp only [List.length_append, hlt1, hlt2, hlt3]; omega
  have htot2 : (bytes64 [ws[k]] ++ (bytes64 (ws.drop (k + 1)) ++ tail)).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlt2, hlt3]; omega
  rw [bytes_append_split base _ _ (8 * k) hlt1 htot1] at hm1
  rw [bytes_append_split (base + BitVec.ofNat 64 (8 * k)) _ _ 8 hlt2 htot2,
    addr_off_add, show 8 * k + 8 = 8 * (k + 1) by omega] at hm1
  have hcell : bytes (base + BitVec.ofNat 64 (8 * k)) (bytes64 [ws[k]]) =
      cell64 (base + BitVec.ofNat 64 (8 * k)) ws[k] := by
    rw [bytes64_singleton, ← ProofsCoreAlgLevel.cell64_eq_bytes]
  rw [hcell] at hm1
  fperm hm1

private theorem list_set_take_drop {α : Type} :
    ∀ (ws : List α) (k : Nat) (v : α), k < ws.length →
      ws.set k v = ws.take k ++ v :: ws.drop (k + 1)
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | x :: xs, k + 1, v, hk => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_set_take_drop xs k v (Nat.lt_of_succ_lt_succ hk))

theorem bytes64_merge_word {base : BitVec 64} {ws : List (BitVec 64)} {tail : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {k : Nat} {v : BitVec 64}
    (hk : k < ws.length) (hfit : 8 * ws.length + tail.length < 2 ^ 64)
    (hm : (cell64 (base + BitVec.ofNat 64 (8 * k)) v ⋆
      bytes base (bytes64 (ws.take k)) ⋆
      bytes (base + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F) m) :
    (bytes base (bytes64 (ws.set k v) ++ tail) ⋆ F) m := by
  have hset := list_set_take_drop ws k v hk
  have hlt1 : (bytes64 (ws.take k)).length = 8 * k := by
    rw [bytes64_length_eq, List.length_take_of_le (by omega)]
  have hlt2 : (bytes64 [v]).length = 8 := by rw [bytes64_length_eq]; rfl
  have hlt3 : (bytes64 (ws.drop (k + 1)) ++ tail).length =
      8 * (ws.length - (k + 1)) + tail.length := by
    rw [List.length_append, bytes64_length_eq, List.length_drop]
  have htot1 : (bytes64 (ws.take k) ++
      (bytes64 [v] ++ (bytes64 (ws.drop (k + 1)) ++ tail))).length ≤ 2 ^ 64 := by
    simp only [List.length_append, hlt1, hlt2, hlt3]; omega
  have htot2 : (bytes64 [v] ++ (bytes64 (ws.drop (k + 1)) ++ tail)).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlt2, hlt3]; omega
  have heq : bytes64 (ws.set k v) ++ tail = bytes64 (ws.take k) ++
      (bytes64 [v] ++ (bytes64 (ws.drop (k + 1)) ++ tail)) := by
    rw [hset, bytes64_append, show v :: ws.drop (k + 1) = [v] ++ ws.drop (k + 1) from rfl,
      bytes64_append]
    simp only [List.append_assoc]
  rw [heq, bytes_append_split base _ _ (8 * k) hlt1 htot1,
    bytes_append_split (base + BitVec.ofNat 64 (8 * k)) _ _ 8 hlt2 htot2,
    addr_off_add, show 8 * k + 8 = 8 * (k + 1) by omega]
  have hcell : bytes (base + BitVec.ofNat 64 (8 * k)) (bytes64 [v]) =
      cell64 (base + BitVec.ofNat 64 (8 * k)) v := by
    rw [bytes64_singleton, ← ProofsCoreAlgLevel.cell64_eq_bytes]
  rw [hcell]
  fperm hm

/-! ## 4. Parametric Allocating Runtime World (`LkCoreAllocWorld`) & `LkRepCacheBuf` -/

/-- State of an `LkReplaceCache` allocated at `craw` (`408B`), either inline (`es = craw`) or
heap-spilled (`es ≠ craw`, tracked in `ext` with capacity `spilledCap`). -/
structure LkRepCacheBuf (craw : BitVec 64) where
  es : BitVec 64
  mask : BitVec 64
  len : BitVec 64
  slots : List LkRepEntryVal
  spilledCap : Nat

/-- Spatial footprint of an `LkRepCacheBuf` at `craw`. -/
@[expose] def LkRepCacheBuf.mem {craw : BitVec 64} (cb : LkRepCacheBuf craw) : Mem 64 → Prop :=
  if cb.es = craw then
    lkRepEntriesMem craw cb.slots ⋆
      cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
      cell64 (craw + 400#64) cb.len
  else
    region craw 384 ⋆
      cell64 (craw + 384#64) cb.es ⋆ cell64 (craw + 392#64) cb.mask ⋆
      cell64 (craw + 400#64) cb.len ⋆
      lkRepEntriesMem cb.es cb.slots ⋆
      region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
        (cb.spilledCap - cb.slots.length * 24)

/-- Structural validity of an `LkRepCacheBuf` relative to `ext : AllocMap` and pure function `f`. -/
@[expose] def LkRepCacheBuf.Wf {craw : BitVec 64} (cb : LkRepCacheBuf craw) (ext : AllocMap)
    (RealE : LkExpr → BitVec 64 → Prop) (f : Nat → LkExpr → LkExpr) : Prop :=
  cb.mask.toNat + 1 = cb.slots.length ∧
  (∃ k, cb.slots.length = 2 ^ k) ∧
  16 ≤ cb.slots.length ∧ cb.slots.length ≤ 0x04000000 ∧
  cb.es ≠ 0#64 ∧
  (cb.es = craw → cb.slots.length = 16) ∧
  (cb.es ≠ craw →
    cb.slots.length * 24 ≤ cb.spilledCap ∧ cb.spilledCap < 2 ^ 64 ∧
    ext cb.es = some cb.spilledCap) ∧
  (∀ ent ∈ cb.slots, ent.key ≠ 0#64 →
    ∃ e, RealE e ent.key ∧ RealE (f ent.offset.toNat e) ent.val)

/-- Base parametric allocating runtime world (`C0MultiHeap` scratch buffers in `ext : AllocMap`,
monotonic realizations `RealN`/`RealL`/`RealE`/`RealLList`/`RealNList`, `lk_inc`/`lk_dec`). -/
structure LkBaseWorld (rt pool : BitVec 64) (σ : Type) where
  Inv : σ → AllocMap → Mem 64 → Prop
  Step : σ → σ → Prop
  step_refl : ∀ s, Step s s
  step_trans : ∀ {s1 s2 s3}, Step s1 s2 → Step s2 s3 → Step s1 s3
  RealN : σ → LkName → BitVec 64 → Prop
  RealL : σ → LkLevel → BitVec 64 → Prop
  RealE : σ → LkExpr → BitVec 64 → Prop
  RealLList : σ → List LkLevel → BitVec 64 → Prop
  RealNList : σ → List LkName → BitVec 64 → Prop
  ValidObj : σ → BitVec 64 → Prop
  valid_zero : ∀ s, ValidObj s 0#64
  valid_scalar : ∀ {s p}, isTaggedScalar p = true → ValidObj s p
  valid_mono : ∀ {s1 s2 p}, Step s1 s2 → ValidObj s1 p → ValidObj s2 p
  valid_of_realN : ∀ {s n p}, RealN s n p → ValidObj s p
  valid_of_realL : ∀ {s u p}, RealL s u p → ValidObj s p
  valid_of_realE : ∀ {s e p}, RealE s e p → ValidObj s p
  valid_of_realLList : ∀ {s us p}, RealLList s us p → ValidObj s p
  valid_of_realNList : ∀ {s ns p}, RealNList s ns p → ValidObj s p
  realE_det : ∀ {s p e1 e2}, RealE s e1 p → RealE s e2 p → e1 = e2
  realN_mono : ∀ {s1 s2 n p}, Step s1 s2 → RealN s1 n p → RealN s2 n p
  realL_mono : ∀ {s1 s2 u p}, Step s1 s2 → RealL s1 u p → RealL s2 u p
  realE_mono : ∀ {s1 s2 e p}, Step s1 s2 → RealE s1 e p → RealE s2 e p
  realLList_mono : ∀ {s1 s2 us p}, Step s1 s2 → RealLList s1 us p → RealLList s2 us p
  realNList_mono : ∀ {s1 s2 ns p}, Step s1 s2 → RealNList s1 ns p → RealNList s2 ns p
  malloc_ok : ∀ {s ext sz F m Q X},
    (Inv s ext ⋆ F) m →
    (∀ p m',
      ((p = 0#64 ∧ (Inv s ext ⋆ F) m') ∨
       (∃ cap, p ≠ 0#64 ∧ sz.toNat ≤ cap ∧ cap < 2 ^ 64 ∧ p.toNat + cap < 2 ^ 64 ∧
         ext p = none ∧ (Inv s (AllocMap.insert ext p cap) ⋆ region p cap ⋆ F) m')) →
      Q (p, ()) m') →
    c0MheapMallocSpec (rt, sz, ()) m Q X
  realloc_ok : ∀ {s ext p oldCap bs nsz F m Q X},
    ext p = some oldCap → bs.length = oldCap → nsz ≠ 0#64 →
    (Inv s ext ⋆ bytes p bs ⋆ F) m →
    (∀ np m',
      ((np = 0#64 ∧ (Inv s ext ⋆ bytes p bs ⋆ F) m') ∨
       (∃ newCap bs', np ≠ 0#64 ∧ nsz.toNat ≤ newCap ∧ newCap < 2 ^ 64 ∧
         np.toNat + newCap < 2 ^ 64 ∧ (AllocMap.erase ext p) np = none ∧
         bs'.length = newCap ∧
         bs'.take (min oldCap nsz.toNat) = bs.take (min oldCap nsz.toNat) ∧
         (Inv s (AllocMap.insert (AllocMap.erase ext p) np newCap) ⋆
           bytes np bs' ⋆ F) m')) →
      Q (np, ()) m') →
    c0MheapReallocSpec (rt, p, nsz, ()) m Q X
  free_ok : ∀ {s ext p cap F m Q X},
    p ≠ 0#64 → ext p = some cap →
    (Inv s ext ⋆ region p cap ⋆ F) m →
    (∀ m', (Inv s (AllocMap.erase ext p) ⋆ F) m' → Q () m') →
    c0MheapFreeSpec (rt, p, ()) m Q X
  inc_ok : ∀ {s ext p F m Q X},
    ValidObj s p → (Inv s ext ⋆ F) m →
    (∀ s' m', Step s s' → (Inv s' ext ⋆ F) m' → Q () m') →
    lkIncSpec (p, ()) m Q X
  dec_ok : ∀ {s ext p F m Q X},
    ValidObj s p → (Inv s ext ⋆ F) m →
    (∀ r s' m', Step s s' → (Inv s' ext ⋆ F) m' → Q (r, ()) m') →
    lkDecCoreSpec (rt, p, ()) m Q X

/-- `Level` & `List` capability bundle over `LkBaseWorld` for `Level3..5` & `Instantiate3`. -/
structure LkLevelWorldOps {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ) where
  level_zero_ok : ∀ s, W.RealL s .zero 1#64
  level_zero_iff : ∀ {s u p}, W.RealL s u p →
    (p = 1#64 ↔ u = .zero) ∧ (isTaggedScalar p = true ↔ u = .zero)
  list_level_nil_ok : ∀ s, W.RealLList s [] 1#64
  list_level_nil_iff : ∀ {s us p}, W.RealLList s us p → (isTaggedScalar p = true ↔ us = [])
  list_name_nil_iff : ∀ {s ns p}, W.RealNList s ns p → (isTaggedScalar p = true ↔ ns = [])
  level_tag_ok : ∀ {s ext u p F m Q X},
    W.RealL s u p → (W.Inv s ext ⋆ F) m →
    Q (lkLevelTag u, ()) m → lkObjTagSpec (p, ()) m Q X
  level_has_param_ok : ∀ {s ext u p F m Q X},
    W.RealL s u p → (W.Inv s ext ⋆ F) m →
    Q (if u.structHasParam then 1#32 else 0#32, ()) m →
    lkLevelHasParamSpec (p, ()) m Q X
  level_is_one_ok : ∀ {s ext u p F m Q X},
    W.RealL s u p → (W.Inv s ext ⋆ F) m →
    Q (if u == .succ .zero then 1#32 else 0#32, ()) m →
    lkLevelIsOneSpec (p, ()) m Q X
  level_is_already_norm_cheap_ok : ∀ {s ext u p F m Q X},
    W.RealL s u p → (W.Inv s ext ⋆ F) m →
    Q (if lkLevelIsAlreadyNormCheap u then 1#32 else 0#32, ()) m →
    lkLevelIsAlreadyNormCheapSpec (p, ()) m Q X
  level_get_offset_ok : ∀ {s ext u p F m Q X},
    W.RealL s u p → (W.Inv s ext ⋆ F) m →
    u.getOffset < 2 ^ 64 →
    Q (BitVec.ofNat 64 u.getOffset, ()) m →
    lkLevelGetOffsetSpec (p, ()) m Q X
  level_get_level_offset_ok : ∀ {s ext u p F m Q X},
    W.RealL s u p → (W.Inv s ext ⋆ F) m →
    (∀ bp, W.RealL s u.getLevelOffset bp → Q (bp, ()) m) →
    lkLevelGetLevelOffsetSpec (p, ()) m Q X
  level_succ_arg_ok : ∀ {s ext u p F m Q X},
    W.RealL s (.succ u) p → (W.Inv s ext ⋆ F) m →
    (∀ up, W.RealL s u up → Q (up, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  level_max_lhs_ok : ∀ {s ext u v p F m Q X},
    W.RealL s (.max u v) p → (W.Inv s ext ⋆ F) m →
    (∀ up, W.RealL s u up → Q (up, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  level_max_rhs_ok : ∀ {s ext u v p F m Q X},
    W.RealL s (.max u v) p → (W.Inv s ext ⋆ F) m →
    (∀ vp, W.RealL s v vp → Q (vp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  level_imax_lhs_ok : ∀ {s ext u v p F m Q X},
    W.RealL s (.imax u v) p → (W.Inv s ext ⋆ F) m →
    (∀ up, W.RealL s u up → Q (up, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  level_imax_rhs_ok : ∀ {s ext u v p F m Q X},
    W.RealL s (.imax u v) p → (W.Inv s ext ⋆ F) m →
    (∀ vp, W.RealL s v vp → Q (vp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  level_param_name_ok : ∀ {s ext nm p F m Q X},
    W.RealL s (.param nm) p → (W.Inv s ext ⋆ F) m →
    (∀ np, W.RealN s nm np → Q (np, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  list_level_hd_ok : ∀ {s ext u us p F m Q X},
    W.RealLList s (u :: us) p → (W.Inv s ext ⋆ F) m →
    (∀ up, W.RealL s u up → Q (up, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  list_level_tl_ok : ∀ {s ext u us p F m Q X},
    W.RealLList s (u :: us) p → (W.Inv s ext ⋆ F) m →
    (∀ tp, W.RealLList s us tp → Q (tp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  list_name_hd_ok : ∀ {s ext nm ns p F m Q X},
    W.RealNList s (nm :: ns) p → (W.Inv s ext ⋆ F) m →
    (∀ np, W.RealN s nm np → Q (np, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  list_name_tl_ok : ∀ {s ext nm ns p F m Q X},
    W.RealNList s (nm :: ns) p → (W.Inv s ext ⋆ F) m →
    (∀ tp, W.RealNList s ns tp → Q (tp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  level_lookup_param_ok : ∀ {s ext ps vs nm psp vsp nmp F m Q X},
    W.RealNList s ps psp → W.RealLList s vs vsp → W.RealN s nm nmp → (W.Inv s ext ⋆ F) m →
    (∀ r, match lkLookupParam ps vs nm with
          | none => r = 0#64 → Q (r, ()) m
          | some v => r ≠ 0#64 → W.RealL s v r → Q (r, ()) m) →
    lkLevelLookupParamSpec (pool, psp, vsp, nmp, ()) m Q X
  level_eq_ok : ∀ {s ext u v up vp F m Q X},
    W.RealL s u up → W.RealL s v vp → (W.Inv s ext ⋆ F) m →
    (∀ res m', (W.Inv s ext ⋆ F) m' →
      (res = (if u == v then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') →
    lkLevelEqSpec (rt, pool, up, vp, ()) m Q X
  level_subsumes_ok : ∀ {s ext u v up vp F m Q X},
    W.RealL s u up → W.RealL s v vp → (W.Inv s ext ⋆ F) m →
    (∀ res m', (W.Inv s ext ⋆ F) m' →
      (res = (if u.subsumes v then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') →
    lkLevelSubsumesSpec (rt, pool, up, vp, ()) m Q X
  level_is_never_zero_ok : ∀ {s ext u up F m Q X},
    W.RealL s u up → (W.Inv s ext ⋆ F) m →
    (∀ res m', (W.Inv s ext ⋆ F) m' →
      (res = (if u.isNeverZero then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') →
    lkLevelIsNeverZeroSpec (rt, up, ()) m Q X
  level_mk_succ_ok : ∀ {s ext u up F m Q X},
    W.RealL s u up → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (.succ u) r)) → Q (r, ()) m') →
    lkLevelMkSuccSpec (rt, up, ()) m Q X
  level_mk_max_raw_ok : ∀ {s ext u v up vp F m Q X},
    W.RealL s u up → W.RealL s v vp → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (.max u v) r)) → Q (r, ()) m') →
    lkLevelMkMaxRawSpec (rt, up, vp, ()) m Q X
  level_mk_imax_raw_ok : ∀ {s ext u v up vp F m Q X},
    W.RealL s u up → W.RealL s v vp → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (.imax u v) r)) → Q (r, ()) m') →
    lkLevelMkIMaxRawSpec (rt, up, vp, ()) m Q X
  level_mk_param_ok : ∀ {s ext nm np F m Q X},
    W.RealN s nm np → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealL s' (.param nm) r)) → Q (r, ()) m') →
    lkLevelMkParamSpec (rt, np, ()) m Q X
  list_cons_level_ok : ∀ {s ext u us up usp F m Q X},
    W.RealL s u up → W.RealLList s us usp → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealLList s' (u :: us) r)) → Q (r, ()) m') →
    lkListConsSpec (rt, up, usp, ()) m Q X

/-- `Expr` & `LkReplaceCache` capability bundle over `LkBaseWorld` for `Abstract`/`Instantiate*`. -/
structure LkExprWorldOps {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ) where
  expr_tag_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    Q (lkExprTag e, ()) m → lkObjTagSpec (p, ()) m Q X
  expr_has_fvar_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    Q (if e.structHasFVar then 1#32 else 0#32, ()) m →
    lkExprHasFVarSpec (p, ()) m Q X
  expr_has_expr_mvar_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    Q (if e.structHasExprMVar then 1#32 else 0#32, ()) m →
    lkExprHasExprMVarSpec (p, ()) m Q X
  expr_has_level_param_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    Q (if e.structHasLevelParam then 1#32 else 0#32, ()) m →
    lkExprHasLevelParamSpec (p, ()) m Q X
  expr_loose_bvar_range_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    Q (BitVec.ofNat 64 (lkDataLooseBVarRange e.data), ()) m →
    lkExprLooseBVarRangeSpec (p, ()) m Q X
  expr_has_loose_bvars_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    Q (if lkDataLooseBVarRange e.data = 0 then 0#32 else 1#32, ()) m →
    lkExprHasLooseBVarsSpec (p, ()) m Q X
  expr_binder_info_ok : ∀ {s ext nm ty b bi p F m Q X},
    (W.RealE s (.lam nm ty b bi) p ∨ W.RealE s (.forallE nm ty b bi) p) →
    (W.Inv s ext ⋆ F) m →
    Q (bi.toU8.setWidth 32, ()) m → lkExprBinderInfoSpec (p, ()) m Q X
  expr_is_unshared_ok : ∀ {s ext e p F m Q X},
    W.RealE s e p → (W.Inv s ext ⋆ F) m →
    (∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m) →
    lkIsLikelyUnsharedSpec (p, ()) m Q X
  expr_bvar_idx_ok : ∀ {s ext i p F m Q X},
    W.RealE s (.bvar i) p → (W.Inv s ext ⋆ F) m →
    (∀ ip, isTaggedScalar ip = true → (lkUnbox ip).toNat = i → i < lkExprMaxBvr →
      Q (ip, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  expr_fvar_name_ok : ∀ {s ext nm p F m Q X},
    W.RealE s (.fvar nm) p → (W.Inv s ext ⋆ F) m →
    (∀ np, W.RealN s nm np → Q (np, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  expr_mvar_name_ok : ∀ {s ext nm p F m Q X},
    W.RealE s (.mvar nm) p → (W.Inv s ext ⋆ F) m →
    (∀ np, W.RealN s nm np → Q (np, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  expr_sort_level_ok : ∀ {s ext u p F m Q X},
    W.RealE s (.sort u) p → (W.Inv s ext ⋆ F) m →
    (∀ up, W.RealL s u up → Q (up, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  expr_const_name_ok : ∀ {s ext nm us p F m Q X},
    W.RealE s (.const nm us) p → (W.Inv s ext ⋆ F) m →
    (∀ np, W.RealN s nm np → Q (np, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  expr_const_levels_ok : ∀ {s ext nm us p F m Q X},
    W.RealE s (.const nm us) p → (W.Inv s ext ⋆ F) m →
    (∀ usp, W.RealLList s us usp → Q (usp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  expr_app_fn_ok : ∀ {s ext f a p F m Q X},
    W.RealE s (.app f a) p → (W.Inv s ext ⋆ F) m →
    (∀ fp, W.RealE s f fp → Q (fp, ()) m) →
    lkCtorGetSpec (p, 0#32, ()) m Q X
  expr_app_arg_ok : ∀ {s ext f a p F m Q X},
    W.RealE s (.app f a) p → (W.Inv s ext ⋆ F) m →
    (∀ ap, W.RealE s a ap → Q (ap, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  expr_lam_dom_ok : ∀ {s ext nm ty b bi p F m Q X},
    W.RealE s (.lam nm ty b bi) p → (W.Inv s ext ⋆ F) m →
    (∀ tp, W.RealE s ty tp → Q (tp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  expr_lam_body_ok : ∀ {s ext nm ty b bi p F m Q X},
    W.RealE s (.lam nm ty b bi) p → (W.Inv s ext ⋆ F) m →
    (∀ bp, W.RealE s b bp → Q (bp, ()) m) →
    lkCtorGetSpec (p, 2#32, ()) m Q X
  expr_forall_dom_ok : ∀ {s ext nm ty b bi p F m Q X},
    W.RealE s (.forallE nm ty b bi) p → (W.Inv s ext ⋆ F) m →
    (∀ tp, W.RealE s ty tp → Q (tp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  expr_forall_body_ok : ∀ {s ext nm ty b bi p F m Q X},
    W.RealE s (.forallE nm ty b bi) p → (W.Inv s ext ⋆ F) m →
    (∀ bp, W.RealE s b bp → Q (bp, ()) m) →
    lkCtorGetSpec (p, 2#32, ()) m Q X
  expr_let_ty_ok : ∀ {s ext nm ty val b nd p F m Q X},
    W.RealE s (.letE nm ty val b nd) p → (W.Inv s ext ⋆ F) m →
    (∀ tp, W.RealE s ty tp → Q (tp, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  expr_let_val_ok : ∀ {s ext nm ty val b nd p F m Q X},
    W.RealE s (.letE nm ty val b nd) p → (W.Inv s ext ⋆ F) m →
    (∀ vp, W.RealE s val vp → Q (vp, ()) m) →
    lkCtorGetSpec (p, 2#32, ()) m Q X
  expr_let_body_ok : ∀ {s ext nm ty val b nd p F m Q X},
    W.RealE s (.letE nm ty val b nd) p → (W.Inv s ext ⋆ F) m →
    (∀ bp, W.RealE s b bp → Q (bp, ()) m) →
    lkCtorGetSpec (p, 3#32, ()) m Q X
  expr_mdata_expr_ok : ∀ {s ext md e' p F m Q X},
    W.RealE s (.mdata md e') p → (W.Inv s ext ⋆ F) m →
    (∀ ep, W.RealE s e' ep → Q (ep, ()) m) →
    lkCtorGetSpec (p, 1#32, ()) m Q X
  expr_proj_expr_ok : ∀ {s ext sn idx e' p F m Q X},
    W.RealE s (.proj sn idx e') p → (W.Inv s ext ⋆ F) m →
    (∀ ep, W.RealE s e' ep → Q (ep, ()) m) →
    lkCtorGetSpec (p, 2#32, ()) m Q X
  name_eq_ok : ∀ {s ext na nb pa pb F m Q X},
    W.RealN s na pa → W.RealN s nb pb → (W.Inv s ext ⋆ F) m →
    Q (if na == nb then 1#32 else 0#32, ()) m →
    lkNameEqSpec (pool, pa, pb, ()) m Q X
  mk_bvar_ok : ∀ {s ext i F m Q X},
    i < lkExprMaxBvr → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.bvar i) r)) → Q (r, ()) m') →
    lkExprMkBVarSpec (rt, lkBox (BitVec.ofNat 64 i), ()) m Q X
  mk_app_ok : ∀ {s ext f a fp ap F m Q X},
    W.RealE s f fp → W.RealE s a ap → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.app f a) r)) → Q (r, ()) m') →
    lkExprMkAppSpec (rt, fp, ap, ()) m Q X
  mk_sort_ok : ∀ {s ext u up F m Q X},
    W.RealL s u up → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.sort u) r)) → Q (r, ()) m') →
    lkExprMkSortSpec (rt, up, ()) m Q X
  mk_const_ok : ∀ {s ext nm us np usp F m Q X},
    W.RealN s nm np → W.RealLList s us usp → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.const nm us) r)) → Q (r, ()) m') →
    lkExprMkConstSpec (rt, np, usp, ()) m Q X
  upd_app_ok : ∀ {s ext f a f' a' orig nfn narg F m Q X},
    W.RealE s (.app f a) orig → W.RealE s f' nfn → W.RealE s a' narg → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.app f' a') r)) → Q (r, ()) m') →
    lkExprUpdateAppSpec (rt, orig, nfn, narg, ()) m Q X
  upd_lam_ok : ∀ {s ext nm ty b bi ty' b' orig nty nb F m Q X},
    W.RealE s (.lam nm ty b bi) orig → W.RealE s ty' nty → W.RealE s b' nb → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.lam nm ty' b' bi) r)) → Q (r, ()) m') →
    lkExprUpdateBinderSpec 6 29#32 (rt, orig, nty, nb, ()) m Q X
  upd_forall_ok : ∀ {s ext nm ty b bi ty' b' orig nty nb F m Q X},
    W.RealE s (.forallE nm ty b bi) orig → W.RealE s ty' nty → W.RealE s b' nb →
    (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.forallE nm ty' b' bi) r)) → Q (r, ()) m') →
    lkExprUpdateBinderSpec 7 31#32 (rt, orig, nty, nb, ()) m Q X
  upd_let_ok : ∀ {s ext nm ty val b nd ty' val' b' orig nty nval nb F m Q X},
    W.RealE s (.letE nm ty val b nd) orig → W.RealE s ty' nty → W.RealE s val' nval →
    W.RealE s b' nb → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.letE nm ty' val' b' nd) r)) → Q (r, ()) m') →
    lkExprUpdateLetSpec (rt, orig, nty, nval, nb, ()) m Q X
  upd_mdata_ok : ∀ {s ext md e0 e' orig ne F m Q X},
    W.RealE s (.mdata md e0) orig → W.RealE s e' ne → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.mdata md e') r)) → Q (r, ()) m') →
    lkExprUpdateMDataSpec (rt, orig, ne, ()) m Q X
  upd_proj_ok : ∀ {s ext sn idx e0 e' orig ne F m Q X},
    W.RealE s (.proj sn idx e0) orig → W.RealE s e' ne → (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.proj sn idx e') r)) → Q (r, ()) m') →
    lkExprUpdateProjSpec (rt, orig, ne, ()) m Q X
  upd_binding_bi_ok : ∀ {s ext nm ty b bi ty' b' orig nty nb} {nbi : LkBinderInfo} {F m Q X},
    W.RealE s (.forallE nm ty b bi) orig → W.RealE s ty' nty → W.RealE s b' nb →
    (W.Inv s ext ⋆ F) m →
    (∀ r s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' →
      (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s' (.forallE nm ty' b' nbi) r)) → Q (r, ()) m') →
    lkExprUpdateBindingBiSpec (rt, orig, nty, nb, nbi.toU8.setWidth 32, ()) m Q X
  rep_cache_insert_ok : ∀ {s ext craw key val} {off : BitVec 32}
    {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw} {e : LkExpr} {F m Q X},
    cb.Wf ext (W.RealE s) f → W.RealE s e key → W.RealE s (f off.toNat e) val →
    (W.Inv s ext ⋆ cb.mem ⋆ F) m →
    (∀ r s' ext' (cb' : LkRepCacheBuf craw) m',
      W.Step s s' →
      ((cb'.es = cb.es ∧ ext' = ext) ∨
       (cb'.es ≠ craw ∧ ext cb'.es = none ∧
        ext' = AllocMap.insert
          (if cb.es = craw then ext else AllocMap.erase ext cb.es)
          cb'.es cb'.spilledCap)) →
      cb'.Wf ext' (W.RealE s') f →
      (W.Inv s' ext' ⋆ cb'.mem ⋆ F) m' → Q (r, ()) m') →
    lkRepCacheInsertSpec (rt, craw, key, off, val, ()) m Q X
  rep_cache_destroy_ok : ∀ {s ext craw} {f : Nat → LkExpr → LkExpr}
    {cb : LkRepCacheBuf craw} {F m Q X},
    cb.Wf ext (W.RealE s) f →
    (W.Inv s ext ⋆ cb.mem ⋆ F) m →
    (∀ s' m', W.Step s s' →
      (W.Inv s' (if cb.es = craw then ext else AllocMap.erase ext cb.es) ⋆
        region craw 408 ⋆ F) m' → Q () m') →
    lkRepCacheDestroySpec (rt, craw, ()) m Q X

/-- Monotonicity of `LkRepCacheBuf.Wf` across `W.Step s s'` (and `ext` updates preserving
`cb.es` when spilled). -/
theorem lkRepCacheBuf_wf_step {rt pool craw : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) {s s' : σ} {ext ext' : AllocMap}
    {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw}
    (hstep : W.Step s s')
    (hext : cb.es ≠ craw → ext' cb.es = ext cb.es)
    (hwf : cb.Wf ext (W.RealE s) f) :
    cb.Wf ext' (W.RealE s') f := by
  rcases hwf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, fun hne => ?_, fun ent hm hk => ?_⟩
  · have ⟨a, b, c⟩ := h7 hne; exact ⟨a, b, (hext hne).trans c⟩
  · obtain ⟨e, he1, he2⟩ := h8 ent hm hk
    exact ⟨e, W.realE_mono hstep he1, W.realE_mono hstep he2⟩

/-- Initializing an `LkReplaceCache` on `region craw 408` produces an inline `LkRepCacheBuf`. -/
theorem lkRepCacheBuf_init {rt pool craw : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) {s : σ} {ext : AllocMap}
    {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Tup Val [] → Mem 64 → Prop} {X : XPost}
    (hcraw : craw ≠ 0#64)
    (hm : (W.Inv s ext ⋆ region craw 408 ⋆ F) m)
    (hQ : ∀ (cb : LkRepCacheBuf craw) m',
      cb.es = craw → cb.Wf ext (W.RealE s) f →
      (W.Inv s ext ⋆ cb.mem ⋆ F) m' → Q () m') :
    lkRepCacheInitSpec (craw, ()) m Q X := by
  dsimp only [lkRepCacheInitSpec]
  refine ⟨W.Inv s ext ⋆ F, by fperm hm, fun m' hm' => ?_⟩
  let cb0 : LkRepCacheBuf craw :=
    ⟨craw, 15#64, 0#64, List.replicate 16 ⟨0#64, 0#32, 0#32, 1#64⟩, 0⟩
  have hwf : cb0.Wf ext (W.RealE s) f := by
    refine ⟨by simp [cb0], ⟨4, by simp [cb0]⟩, by simp [cb0], by simp [cb0], hcraw,
      fun _ => by simp [cb0], fun hne => absurd rfl hne, fun ent hent hne => ?_⟩
    have hmem := List.eq_of_mem_replicate hent
    subst hmem; exact absurd rfl hne
  have hmem0 : (W.Inv s ext ⋆ cb0.mem ⋆ F) m' := by
    obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm'
    unfold lkRepCacheInlineMem at hA
    have hA' := hA.2
    have hcomb := sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩
    unfold LkRepCacheBuf.mem
    dsimp only [cb0] at hcomb ⊢
    rw [ite_eq_left rfl]
    fperm hcomb
  exact hQ cb0 m' rfl hwf hmem0

private theorem lkRepProbeLookup_mem_hit :
    ∀ (slots : List LkRepEntryVal) (mask : Nat) (key : BitVec 64) (off : BitVec 32)
      (idx fuel : Nat) {r : BitVec 64},
      key ≠ 0#64 →
      lkRepProbeLookup slots mask key off idx fuel = r → r ≠ 0#64 →
      ∃ ent ∈ slots, ent.key = key ∧ ent.offset = off ∧ ent.val = r
  | _, _, _, _, _, 0, _, _, h, hr => by simp [lkRepProbeLookup] at h; exact absurd h.symm hr
  | slots, mask, key, off, idx, fuel + 1, r, hk, h, hr => by
    unfold lkRepProbeLookup at h
    cases hget : slots[idx]? with
    | none => rw [hget] at h; exact absurd h.symm hr
    | some ent =>
      rw [hget] at h; dsimp only at h
      by_cases h0 : ent.key = 0#64
      · rw [ite_eq_left h0] at h; exact absurd h.symm hr
      · rw [ite_eq_right h0] at h
        by_cases hm : ent.key = key ∧ ent.offset = off
        · rw [ite_eq_left hm] at h
          exact ⟨ent, List.mem_of_getElem? hget, hm.1, hm.2, h⟩
        · rw [ite_eq_right hm] at h
          exact lkRepProbeLookup_mem_hit slots mask key off ((idx + 1) &&& mask) fuel hk h hr

/-- Probing a valid `LkRepCacheBuf` for `RealE s e key` returns either `0#64` (miss) or
`r ≠ 0#64` realizing `f off.toNat e`! -/
theorem lkRepCacheBuf_lookup {rt pool craw key : BitVec 64} {off : BitVec 32} {σ : Type}
    (W : LkBaseWorld rt pool σ) {s : σ} {ext : AllocMap}
    {f : Nat → LkExpr → LkExpr} {cb : LkRepCacheBuf craw} {e : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Tup Val [i64] → Mem 64 → Prop} {X : XPost}
    (hwf : cb.Wf ext (W.RealE s) f) (he : W.RealE s e key)
    (hm : (W.Inv s ext ⋆ cb.mem ⋆ F) m)
    (hQ : ∀ r, (r = 0#64 ∨ (r ≠ 0#64 ∧ W.RealE s (f off.toNat e) r)) → Q (r, ()) m) :
    lkRepCacheLookupSpec (craw, key, off, ()) m Q X := by
  dsimp only [lkRepCacheLookupSpec]
  by_cases hk0 : key = 0#64
  · rw [ite_eq_left hk0]; exact hQ 0#64 (Or.inl rfl)
  · rw [ite_eq_right hk0]
    rcases hwf with ⟨hcap, _, _, hle, _, _, _, hinv⟩
    have hlt : cb.slots.length < 2 ^ 64 := by omega
    by_cases hinline : cb.es = craw
    · refine ⟨cb.es, cb.mask, cb.len, cb.slots, W.Inv s ext ⋆ F, hcap, hlt, ?_, ?_⟩
      · unfold LkRepCacheBuf.mem at hm; rw [ite_eq_left hinline] at hm
        rw [hinline] at hm ⊢; fperm hm
      · generalize hr : lkRepProbeLookup cb.slots cb.mask.toNat key off
          ((lkRepHash key off &&& cb.mask).toNat) cb.slots.length = r
        by_cases hr0 : r = 0#64
        · exact hQ r (Or.inl hr0)
        · obtain ⟨ent, hmem, hkeq, hoeq, hveq⟩ :=
            lkRepProbeLookup_mem_hit cb.slots cb.mask.toNat key off _ cb.slots.length hk0 hr hr0
          obtain ⟨e', he1, he2⟩ := hinv ent hmem (hkeq ▸ hk0)
          have heq : e' = e := W.realE_det (hkeq ▸ he1) he
          subst heq
          rw [hoeq, hveq] at he2
          exact hQ r (Or.inr ⟨hr0, he2⟩)
    · refine ⟨cb.es, cb.mask, cb.len, cb.slots,
        W.Inv s ext ⋆ region craw 384 ⋆
          region (cb.es + BitVec.ofNat 64 (cb.slots.length * 24))
            (cb.spilledCap - cb.slots.length * 24) ⋆ F, hcap, hlt, ?_, ?_⟩
      · unfold LkRepCacheBuf.mem at hm; rw [ite_eq_right hinline] at hm; fperm hm
      · generalize hr : lkRepProbeLookup cb.slots cb.mask.toNat key off
          ((lkRepHash key off &&& cb.mask).toNat) cb.slots.length = r
        by_cases hr0 : r = 0#64
        · exact hQ r (Or.inl hr0)
        · obtain ⟨ent, hmem, hkeq, hoeq, hveq⟩ :=
            lkRepProbeLookup_mem_hit cb.slots cb.mask.toNat key off _ cb.slots.length hk0 hr hr0
          obtain ⟨e', he1, he2⟩ := hinv ent hmem (hkeq ▸ hk0)
          have heq : e' = e := W.realE_det (hkeq ▸ he1) he
          subst heq
          rw [hoeq, hveq] at he2
          exact hQ r (Or.inr ⟨hr0, he2⟩)

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
