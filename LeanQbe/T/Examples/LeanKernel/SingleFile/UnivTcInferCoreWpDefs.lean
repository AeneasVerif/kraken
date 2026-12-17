/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Spec.VEnv
public import LeanQbe.T.Examples.LeanKernel.Spec.Typing
public import LeanQbe.T.Examples.LeanKernel.Spec.TrExpr
public import LeanQbe.T.Examples.LeanKernel.Spec.TrEnv
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TcLowerDeepInv` `Infer` Heap-Indexed Contracts & CPS Helpers (`UnivTcInferCoreWpDefs`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) heap-indexed contracts and framed CPS combinators backing
`SingleFile/UnivTcInferCoreWp{Binders,}.lean`:

1. `TcHeapDen` & `toLevelEquivHeapDen` / `toLevelEquivTcDen` (closed under two-sided well-scoped
   `LkLevelEquivIn` / `LkExprLevelEquiv`, preserving `checkLevel` bidirectionally).
2. `LiveAnyIn`, `withRoots` (`HeapClosed` root closure), `LiveLamBindersIn` / `LiveLetBindersIn`
   (concrete `LkLocalDecl` cons-chain coupling for `lk_lctx_mk_pi`), and `MultiHeapInv`-aligned
   `u64VecMem` with `allocCap (cap * 8)` slack bytes + `allocMapAdd`.
3. `TcInferPostClosed`, `denVOfClosed`, minimized `SF-0a`-aligned `TcInferCicMeta`,
   `TrProjFieldPrefix`, `TrProjPeelPrefix`, and `TcEnvProjMeta`.
4. Exact verbatim `TcLowerDeepInferPart` (`tcLowerDeepInferPart_of_deepInv`), heap-indexed
   framed `TcLowerDeepInferFramed`, pinned `TcInferLowerExt`, and reusable framed CPS helpers.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCoreWpDefs leaked arch imports: {arch.toList}"

public section

theorem ext_mem_by_anyI (ex : Extern)
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == ex.name && Ty.listBeq e.as ex.as && Ty.listBeq e.rs ex.rs) = true) :
    ex ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm, as, rs⟩; rcases ex with ⟨nm', as', rs'⟩
  rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

theorem cCall_extSub {Γext Γc : Env} (hext : ExtSub Γext Γc)
    {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {cont : Post bs}
    (h : Γext nm as bs xs m cont (fun _ _ _ _ => False))
    (hex : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    cCall Γc nm as bs xs cont m :=
  cCall_intro (hext (Extern.mk nm as bs) (ext_mem_by_anyI _ hex) xs m cont _ h)

end

local macro "ecallI" hsub:ident h:term : tactic =>
  `(tactic| (refine cCall_extSub $hsub ($h) (by decide)))

public section

/-! ## 1. `TcHeapDen`, `toLevelEquivHeapDen`, `Live*BindersIn`, & `allocCap` `u64VecMem` -/

/-- Heap-indexed pointer-to-kernel-AST realization bundle backed by `UnivHeapDen`'s tracked `H`. -/
structure TcHeapDen where
  expr  : LkHeapMap → BitVec 64 → LkExpr → Prop
  level : LkHeapMap → BitVec 64 → LkLevel → Prop
  lit   : LkHeapMap → BitVec 64 → LkLiteral → Prop
  lps   : LkHeapMap → BitVec 64 → List LkName → Prop
  name  : LkHeapMap → BitVec 64 → LkName → Prop
  nat   : LkHeapMap → BitVec 64 → Nat → Prop

/-- Project a `TcHeapDen` at a concrete heap `H` to `EngineWpFullCic.TcDen`. -/
@[expose] def TcHeapDen.atHeap (d : TcHeapDen) (H : LkHeapMap) : TcDen where
  expr := d.expr H; level := d.level H; lit := d.lit H
  lps := d.lps H; name := d.name H; nat := d.nat H

/-- Project a `TcHeapDen` across a reachable heap family `Reach` to `EngineWpFullCic.TcDen`. -/
@[expose] def TcHeapDen.toUnion (d : TcHeapDen) (Reach : LkHeapMap → Prop) : TcDen where
  expr  := fun p e  => ∃ H, Reach H ∧ d.expr H p e
  level := fun p u  => ∃ H, Reach H ∧ d.level H p u
  lit   := fun p l  => ∃ H, Reach H ∧ d.lit H p l
  lps   := fun p xs => ∃ H, Reach H ∧ d.lps H p xs
  name  := fun p nm => ∃ H, Reach H ∧ d.name H p nm
  nat   := fun p n  => ∃ H, Reach H ∧ d.nat H p n

/-- Concrete `TcHeapDen` backed by `LkConcreteHeapDen` closed under two-sided well-scoped
`LkExprLevelEquiv lpsDecl` and `LkLevelEquivIn lpsDecl`. -/
@[expose] def toLevelEquivHeapDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (lpsDecl : List LkName) : TcHeapDen where
  expr  := fun H p e  => ∃ e0, D.denExpr H p e0 ∧ LkExprLevelEquiv lpsDecl e0 e
  level := fun H p u  => ∃ u0, D.denLevel H p u0 ∧ LkLevelEquivIn lpsDecl u0 u
  lit   := D.denLit
  lps   := D.denLps
  name  := D.denName
  nat   := D.denNat

theorem toLevelEquivHeapDen_expr_closed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {H : LkHeapMap} {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : (toLevelEquivHeapDen D lpsDecl).expr H p e1) (heq : LkExprLevelEquiv lpsDecl e1 e2) :
    (toLevelEquivHeapDen D lpsDecl).expr H p e2 :=
  let ⟨e0, hE, h01⟩ := h1; ⟨e0, hE, lkExprLevelEquiv_trans h01 heq⟩

theorem toLevelEquivHeapDen_sort_closed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {H : LkHeapMap} {p : BitVec 64} {u1 u2 : LkLevel}
    {u1' u2' : VLevel} (h1 : (toLevelEquivHeapDen D lpsDecl).expr H p (.sort u1))
    (heval : ∀ ρ, u1.eval ρ = u2.eval ρ) (hlu1 : lkLevelToVLevel lpsDecl u1 = some u1')
    (hlu2 : lkLevelToVLevel lpsDecl u2 = some u2') :
    (toLevelEquivHeapDen D lpsDecl).expr H p (.sort u2) :=
  toLevelEquivHeapDen_expr_closed D h1 (.sort (Or.inr ⟨heval, ⟨u1', hlu1⟩, ⟨u2', hlu2⟩⟩))

theorem toLevelEquivHeapDen_checkLevel_iff {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {H : LkHeapMap} {p : BitVec 64} {u0 u : LkLevel}
    (_h0 : D.denLevel H p u0) (heq : LkLevelEquivIn lpsDecl u0 u) :
    (∃ u0', lkLevelToVLevel lpsDecl u0 = some u0') ↔
    (∃ u', lkLevelToVLevel lpsDecl u = some u') := by
  rcases heq with rfl | ⟨_, h1, h2⟩
  · exact Iff.rfl
  · exact ⟨fun _ => h2, fun _ => h1⟩

theorem toLevelEquivHeapDen_expr_mono_on {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (hle : D.heapLeOn S H H') (hcl : D.closedOn H S) (hS : S p)
    (h : (toLevelEquivHeapDen D lpsDecl).expr H p e) :
    (toLevelEquivHeapDen D lpsDecl).expr H' p e :=
  let ⟨e0, h0, heq⟩ := h; ⟨e0, D.denExpr_mono_on hle hcl hS h0, heq⟩

theorem toLevelEquivHeapDen_level_mono_on {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hle : D.heapLeOn S H H') (hcl : D.closedOn H S) (hS : S p)
    (h : (toLevelEquivHeapDen D lpsDecl).level H p u) :
    (toLevelEquivHeapDen D lpsDecl).level H' p u :=
  let ⟨u0, h0, heq⟩ := h; ⟨u0, D.denLevel_mono_on hle hcl hS h0, heq⟩

theorem toLevelEquivHeapDen_app_children {rt : BitVec 64} {lpsDecl : List LkName} {H : LkHeapMap}
    {p : BitVec 64} {f a : LkExpr}
    (h : (toLevelEquivHeapDen (lkConcreteHeapDen rt) lpsDecl).expr H p (.app f a)) :
    ∃ pf pa,
      (toLevelEquivHeapDen (lkConcreteHeapDen rt) lpsDecl).expr H pf f ∧
      (toLevelEquivHeapDen (lkConcreteHeapDen rt) lpsDecl).expr H pa a := by
  rcases h with ⟨e0, hE, heq⟩
  cases heq with | app hf ha =>
  rcases hE with ⟨pf, pa, _, hpf, hpa⟩
  exact ⟨pf, pa, ⟨_, hpf, hf⟩, ⟨_, hpa, ha⟩⟩

/-- Concrete `LkTcDen` backed by `LkConcreteHeapDen` closed under two-sided `LkExprLevelEquiv`. -/
@[expose] def toLevelEquivTcDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (lpsDecl : List LkName) (Reach : LkHeapMap → Prop) : LkTcDen :=
  (toLevelEquivHeapDen D lpsDecl).toUnion Reach

theorem toLevelEquivTcDen_of_union {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (lpsDecl : List LkName) (Reach : LkHeapMap → Prop) :
    TcDenLe (D.toTcDenUnion Reach) (toLevelEquivTcDen D lpsDecl Reach) where
  expr_le  := fun _ e ⟨H, hR, hE⟩ => ⟨H, hR, e, hE, lkExprLevelEquiv_refl lpsDecl e⟩
  level_le := fun _ u ⟨H, hR, hU⟩ => ⟨H, hR, u, hU, lkLevelEquivIn_refl lpsDecl u⟩
  lit_le   := fun _ _ h => h
  lps_le   := fun _ _ h => h
  name_le  := fun _ _ h => h
  nat_le   := fun _ _ h => h

theorem toLevelEquivTcDen_expr_closed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {Reach : LkHeapMap → Prop} {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : (toLevelEquivTcDen D lpsDecl Reach).expr p e1) (heq : LkExprLevelEquiv lpsDecl e1 e2) :
    (toLevelEquivTcDen D lpsDecl Reach).expr p e2 :=
  let ⟨H, hR, hE⟩ := h1; ⟨H, hR, toLevelEquivHeapDen_expr_closed D hE heq⟩

theorem toLevelEquivTcDen_sort_closed {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {Reach : LkHeapMap → Prop} {p : BitVec 64} {u1 u2 : LkLevel}
    {u1' u2' : VLevel} (h1 : (toLevelEquivTcDen D lpsDecl Reach).expr p (.sort u1))
    (heval : ∀ ρ, u1.eval ρ = u2.eval ρ) (hlu1 : lkLevelToVLevel lpsDecl u1 = some u1')
    (hlu2 : lkLevelToVLevel lpsDecl u2 = some u2') :
    (toLevelEquivTcDen D lpsDecl Reach).expr p (.sort u2) :=
  toLevelEquivTcDen_expr_closed D h1 (.sort (Or.inr ⟨heval, ⟨u1', hlu1⟩, ⟨u2', hlu2⟩⟩))

theorem toLevelEquivTcDen_mdata_le {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {lpsDecl : List LkName} {Reach : LkHeapMap → Prop} {M : Nat}
    (hM : ∀ H p e, Reach H → D.denExpr H p e → lkMDataDepth e ≤ M)
    {p : BitVec 64} {e : LkExpr} (h : (toLevelEquivTcDen D lpsDecl Reach).expr p e) :
    lkMDataDepth e ≤ M := by
  rcases h with ⟨H, hR, e0, hE, heq⟩; rw [← lkExprLevelEquiv_mdataDepth heq]; exact hM H p e0 hR hE

/-- Any valid Lean runtime object pointer in `H`: either a tagged scalar (`p &&& 1 ≠ 0`) or a live
heap allocation (`H p = some o`), matching `lk_inc` / `lk_dec` / `lk_tc_set_err` preconditions. -/
@[expose] def LiveAnyIn (H : LkHeapMap) (p : BitVec 64) : Prop :=
  isTaggedScalar p = true ∨ ∃ o, H p = some o

theorem liveAnyIn_one (H : LkHeapMap) : LiveAnyIn H 1#64 := Or.inl (by decide)

theorem liveAnyIn_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap} {p : BitVec 64}
    (hle : LkHeapLeOn S H H') (hS : S p) (h : LiveAnyIn H p) : LiveAnyIn H' p := by
  rcases h with hs | ⟨o, ho⟩
  · exact Or.inl hs
  · obtain ⟨o', ho', _, _, _, _⟩ := hle p o hS ho; exact Or.inr ⟨o', ho'⟩

/-- `S` extended with local live root pointers `R` in heap `H` — automatically `HeapClosed H`! -/
@[expose] def withRoots (H : LkHeapMap) (S : BitVec 64 → Prop) (R : List (BitVec 64)) :
    BitVec 64 → Prop :=
  HeapReach H (fun p => S p ∨ p ∈ R)

theorem withRoots_closed (H : LkHeapMap) (S : BitVec 64 → Prop) (R : List (BitVec 64)) :
    HeapClosed H (withRoots H S R) :=
  heapClosed_reach H _

theorem withRoots_left {H : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)} {p : BitVec 64}
    (h : S p) : withRoots H S R p :=
  .root (Or.inl h)

theorem withRoots_mem {H : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)} {p : BitVec 64}
    (h : p ∈ R) : withRoots H S R p :=
  .root (Or.inr h)

theorem leOn_of_withRoots {H H' : LkHeapMap} {S : BitVec 64 → Prop} {R : List (BitVec 64)}
    (h : LkHeapLeOn (withRoots H S R) H H') : LkHeapLeOn S H H' :=
  h.anti fun _ => withRoots_left

/-- Concrete `cdecl` prefix of `tc->lctx.head` in tracked `H` down to saved tail `sh`, pinning
every `(fid, un, d, bi)` in memory (required by `lk_lctx_mk_pi(..., remDead = 0)`). -/
@[expose] def LiveLamBindersIn (denE : LkHeapMap → BitVec 64 → LkExpr → Prop)
    (H : LkHeapMap) (sh : BitVec 64) :
    List (LkName × LkName × LkExpr × LkBinderInfo) → BitVec 64 → Prop
  | [], head => head = sh
  | (fid, un, d, bi) :: rest, head =>
    ∃ (dp np idxp fidp unp typ : BitVec 64) (idx : Nat),
      LkTwoZoneCtor H LkPersistMap.empty head 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      denE H typ d ∧ LiveLamBindersIn denE H sh rest np

/-- Concrete `ldecl` prefix of `tc->lctx.head` in tracked `H` down to saved tail `sh`, pinning
every `(fid, un, ty, val)` in memory (required by `lk_lctx_mk_pi(..., remDead = 1)`). -/
@[expose] def LiveLetBindersIn (denE : LkHeapMap → BitVec 64 → LkExpr → Prop)
    (H : LkHeapMap) (sh : BitVec 64) :
    List (LkName × LkName × LkExpr × LkExpr) → BitVec 64 → Prop
  | [], head => head = sh
  | (fid, un, ty, val) :: rest, head =>
    ∃ (dp np idxp fidp unp typ valp : BitVec 64) (idx : Nat),
      LkTwoZoneCtor H LkPersistMap.empty head 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
      LiveNatIn H idxp idx ∧ LiveNameIn H fidp fid ∧ LiveNameIn H unp un ∧
      denE H typ ty ∧ denE H valp val ∧ LiveLetBindersIn denE H sh rest np

private theorem closed_ctor_child {H : LkHeapMap} {S : BitVec 64 → Prop} {p q : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hcl : HeapClosed H S) (hS : S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : q ∈ objs) : S q :=
  hcl p q hS (Or.inl ⟨tag, objs, sc, hc, hm⟩)

theorem liveLamBindersIn_mono_on {denE : LkHeapMap → BitVec 64 → LkExpr → Prop}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} {sh : BitVec 64}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hmonoE : ∀ p e, S p → denE H p e → denE H' p e) :
    ∀ {bs head}, S head → LiveLamBindersIn denE H sh bs head →
      LiveLamBindersIn denE H' sh bs head
  | [], _, _, h => h
  | (_, _, _, _) :: _, _, hS, ⟨dp, np, idxp, fidp, unp, typ, idx, hc, hdc, hi, hf, hu, hd, hr⟩ => by
    have hdp : S dp := closed_ctor_child hcl hS hc (by simp)
    have hnp : S np := closed_ctor_child hcl hS hc (by simp)
    exact ⟨dp, np, idxp, fidp, unp, typ, idx,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hle (closed_ctor_child hcl hdp hdc (by simp)) hi,
      liveNameIn_mono_on hle hcl (closed_ctor_child hcl hdp hdc (by simp)) hf,
      liveNameIn_mono_on hle hcl (closed_ctor_child hcl hdp hdc (by simp)) hu,
      hmonoE typ _ (closed_ctor_child hcl hdp hdc (by simp)) hd,
      liveLamBindersIn_mono_on hle hcl hmonoE hnp hr⟩

theorem liveLamBindersIn_tail_in {denE : LkHeapMap → BitVec 64 → LkExpr → Prop}
    {S : BitVec 64 → Prop} {H : LkHeapMap} {sh : BitVec 64} (hcl : HeapClosed H S) :
    ∀ {bs head}, S head → LiveLamBindersIn denE H sh bs head → S sh
  | [], _, hS, h => h ▸ hS
  | (_, _, _, _) :: _, _, hS, ⟨_, np, _, _, _, _, _, hc, _, _, _, _, _, hr⟩ =>
    liveLamBindersIn_tail_in hcl (closed_ctor_child hcl hS hc (by simp)) hr

theorem liveLamBindersIn_head_liveAny {denE : LkHeapMap → BitVec 64 → LkExpr → Prop}
    {H : LkHeapMap} {sh : BitVec 64} (hsh : LiveAnyIn H sh) :
    ∀ {bs head}, LiveLamBindersIn denE H sh bs head → LiveAnyIn H head
  | [], _, h => h ▸ hsh
  | (_, _, _, _) :: _, _, ⟨_, _, _, _, _, _, _, ⟨_, _, hzone⟩, _, _, _, _, _, _⟩ => by
    rcases hzone with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr ⟨o, ho⟩
    · cases hp

theorem liveLetBindersIn_mono_on {denE : LkHeapMap → BitVec 64 → LkExpr → Prop}
    {S : BitVec 64 → Prop} {H H' : LkHeapMap} {sh : BitVec 64}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S)
    (hmonoE : ∀ p e, S p → denE H p e → denE H' p e) :
    ∀ {bs head}, S head → LiveLetBindersIn denE H sh bs head →
      LiveLetBindersIn denE H' sh bs head
  | [], _, _, h => h
  | (_, _, _, _) :: _, _, hS,
      ⟨dp, np, idxp, fidp, unp, typ, valp, idx, hc, hdc, hi, hf, hu, ht, hv, hr⟩ => by
    have hdp : S dp := closed_ctor_child hcl hS hc (by simp)
    have hnp : S np := closed_ctor_child hcl hS hc (by simp)
    exact ⟨dp, np, idxp, fidp, unp, typ, valp, idx,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc,
      lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdp hdc,
      liveNatIn_mono_on hle (closed_ctor_child hcl hdp hdc (by simp)) hi,
      liveNameIn_mono_on hle hcl (closed_ctor_child hcl hdp hdc (by simp)) hf,
      liveNameIn_mono_on hle hcl (closed_ctor_child hcl hdp hdc (by simp)) hu,
      hmonoE typ _ (closed_ctor_child hcl hdp hdc (by simp)) ht,
      hmonoE valp _ (closed_ctor_child hcl hdp hdc (by simp)) hv,
      liveLetBindersIn_mono_on hle hcl hmonoE hnp hr⟩

theorem liveLetBindersIn_tail_in {denE : LkHeapMap → BitVec 64 → LkExpr → Prop}
    {S : BitVec 64 → Prop} {H : LkHeapMap} {sh : BitVec 64} (hcl : HeapClosed H S) :
    ∀ {bs head}, S head → LiveLetBindersIn denE H sh bs head → S sh
  | [], _, hS, h => h ▸ hS
  | (_, _, _, _) :: _, _, hS, ⟨_, np, _, _, _, _, _, _, hc, _, _, _, _, _, _, hr⟩ =>
    liveLetBindersIn_tail_in hcl (closed_ctor_child hcl hS hc (by simp)) hr

theorem liveLetBindersIn_head_liveAny {denE : LkHeapMap → BitVec 64 → LkExpr → Prop}
    {H : LkHeapMap} {sh : BitVec 64} (hsh : LiveAnyIn H sh) :
    ∀ {bs head}, LiveLetBindersIn denE H sh bs head → LiveAnyIn H head
  | [], _, h => h ▸ hsh
  | (_, _, _, _) :: _, _, ⟨_, _, _, _, _, _, _, _, ⟨_, _, hzone⟩, _, _, _, _, _, _, _⟩ => by
    rcases hzone with ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩
    · exact Or.inr ⟨o, ho⟩
    · cases hp

/-- Scratch-vector `AllocMap` update matching `c0MheapMallocSpec` (`allocCap (cap * 8)`). -/
@[expose] def allocMapAdd (ext : AllocMap) (data cap : BitVec 64) : AllocMap :=
  if cap = 0#64 then ext else ext.insert data (allocCap (cap.toNat * 8))

theorem allocMapAdd_zero (ext : AllocMap) (data : BitVec 64) :
    allocMapAdd ext data 0#64 = ext := by simp [allocMapAdd]

theorem allocMapAdd_lookup_self {ext : AllocMap} {data cap : BitVec 64} (hc : cap ≠ 0#64) :
    allocMapAdd ext data cap data = some (allocCap (cap.toNat * 8)) := by
  simp [allocMapAdd, hc, AllocMap.insert]

theorem allocMapAdd_erase_self {ext : AllocMap} {data cap : BitVec 64}
    (hnone : cap ≠ 0#64 → ext data = none) :
    (if cap = 0#64 then allocMapAdd ext data cap else (allocMapAdd ext data cap).erase data) =
      ext := by
  by_cases hc : cap = 0#64
  · simp [allocMapAdd, hc]
  · simp only [allocMapAdd, hc, ↓reduceIte]
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hq : q = data
    · subst hq; simp [hnone hc]
    · simp [hq]

theorem allocMapAdd_swap {ext : AllocMap} {d1 c1 d2 c2 : BitVec 64}
    (hne : c1 ≠ 0#64 → c2 ≠ 0#64 → d1 ≠ d2) :
    allocMapAdd (allocMapAdd ext d1 c1) d2 c2 = allocMapAdd (allocMapAdd ext d2 c2) d1 c1 := by
  by_cases h1 : c1 = 0#64 <;> by_cases h2 : c2 = 0#64
  · simp [allocMapAdd, h1, h2]
  · simp [allocMapAdd, h1, h2]
  · simp [allocMapAdd, h1, h2]
  · simp only [allocMapAdd, h1, h2, ↓reduceIte]
    funext q; unfold AllocMap.insert
    have hd := hne h1 h2
    by_cases hq1 : q = d1 <;> by_cases hq2 : q = d2
    · subst hq1; exact absurd hq2 hd
    · simp [hq1, hd]
    · simp [hq2, hd.symm]
    · simp [hq1, hq2]

/-- Exact `MultiHeapInv`-aligned spatial footprint of a `ScopedObjVec` / `ScopedU64Vec` buffer
`(data, sz, cap)` holding `ptrs` in its initialized prefix and `allocCap (cap * 8) - sz * 8`
slack bytes (including 16-byte slab alignment padding matching `c0MheapMallocSpec`). -/
@[expose] def u64VecMem (data sz cap : BitVec 64) (ptrs : List (BitVec 64)) : Mem 64 → Prop :=
  if cap = 0#64 then
    fun m => data = 0#64 ∧ sz = 0#64 ∧ ptrs = [] ∧ emp m
  else
    fun m =>
      data ≠ 0#64 ∧ data.toNat % 16 = 0 ∧
      ptrs.length = sz.toNat ∧ sz.toNat ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
      cap.toNat * 8 ≤ allocCap (cap.toNat * 8) ∧
      data.toNat + allocCap (cap.toNat * 8) < 2 ^ 64 ∧
      (array64 data ptrs ⋆
       region (data + sz * 8#64) (allocCap (cap.toNat * 8) - sz.toNat * 8)) m

theorem u64VecMem_empty_intro {P : Mem 64 → Prop} {m : Mem 64} (h : P m) :
    (P ⋆ u64VecMem 0#64 0#64 0#64 []) m := by
  have he : (P ⋆ emp) m := by rwa [sep_emp]
  exact sep_mono_r (fun _ h0 => by simp [u64VecMem, h0]) he

theorem u64VecMem_getElem_cell {data sz cap : BitVec 64} {ptrs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} (h : (u64VecMem data sz cap ptrs ⋆ F) m)
    {i : BitVec 64} (hlt : i.toNat < ptrs.length) :
    ∃ R, (cell64 (data + i * 8#64) ptrs[i.toNat] ⋆ R) m := by
  have hne : cap ≠ 0#64 := by
    intro hc; rcases sep_iff.mp h with ⟨_, _, _, _, hv, _⟩
    simp only [u64VecMem, hc, ↓reduceIte] at hv; rw [hv.2.2.1] at hlt; cases hlt
  obtain ⟨m1, m2, hu, hd, hv, hF⟩ := sep_iff.mp h
  simp only [u64VecMem, hne, ↓reduceIte] at hv
  rcases hv with ⟨_, _, hlen, hle, hcapMax, hcapAc, hfit, harr⟩
  have h1 : (array64 data ptrs ⋆
      (region (data + sz * 8#64) (allocCap (cap.toNat * 8) - sz.toNat * 8) ⋆ F)) m :=
    by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, harr, hF⟩
  have haux : ∀ (xs : List (BitVec 64)) (base : BitVec 64) (R : Mem 64 → Prop) (mx : Mem 64),
      (array64 base xs ⋆ R) mx → ∀ (k : Nat) (hk : k < xs.length),
        ∃ R', (cell64 (base + BitVec.ofNat 64 (k * 8)) xs[k] ⋆ R') mx := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ hk; exact absurd hk (Nat.not_lt_zero _)
    | cons x rest ih =>
      intro base R mx hmx k hk
      rw [array64_cons, sep_assoc] at hmx
      cases k with
      | zero => exact ⟨_, by simpa using hmx⟩
      | succ j =>
        rw [sep_comm (cell64 base x), sep_assoc] at hmx
        obtain ⟨R', hR'⟩ :=
          ih (base + 8#64) (R ⋆ cell64 base x) mx hmx j (Nat.lt_of_succ_lt_succ hk)
        have ha : base + 8#64 + BitVec.ofNat 64 (j * 8) =
            base + BitVec.ofNat 64 ((j + 1) * 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        rw [ha] at hR'; exact ⟨R', hR'⟩
  obtain ⟨R', hR'⟩ := haux ptrs data _ m h1 i.toNat hlt
  have hmul : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [hmul]; exact ⟨R', hR'⟩

private theorem array64_snoc (base : BitVec 64) (xs : List (BitVec 64)) (x : BitVec 64)
    (hfit : xs.length * 8 < 2 ^ 64) :
    (array64 base xs ⋆ cell64 (base + BitVec.ofNat 64 (xs.length * 8)) x) =
      array64 base (xs ++ [x]) := by
  induction xs generalizing base with
  | nil => simp [array64_cons, array64_nil, emp_sep, sep_emp]
  | cons a rest ih =>
    simp only [List.cons_append, array64_cons, List.length_cons] at hfit ⊢
    rw [sep_assoc]
    have ha : base + BitVec.ofNat 64 ((rest.length + 1) * 8) =
        base + 8 + BitVec.ofNat 64 (rest.length * 8) := by
      rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [ha, ih (base + 8) (by omega)]

theorem u64VecMem_push_write {data sz cap o : BitVec 64} {ptrs : List (BitVec 64)}
    {P : Mem 64 → Prop} {m : Mem 64} (hne : sz ≠ cap) (h : (P ⋆ u64VecMem data sz cap ptrs) m) :
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (data + sz * 8#64) old ⋆ R) m ∧
      ∀ m', (cell64 (data + sz * 8#64) o ⋆ R) m' →
        (P ⋆ u64VecMem data (sz + 1#64) cap (ptrs ++ [o])) m' := by
  have hc0 : cap ≠ 0#64 := by
    intro hc; rcases sep_iff.mp h with ⟨_, _, _, _, _, hv⟩
    simp only [u64VecMem, hc, ↓reduceIte] at hv; exact hne (hv.2.1.trans hc.symm)
  obtain ⟨mP, mV, hu, hd, hP, hv⟩ := sep_iff.mp h
  simp only [u64VecMem, hc0, ↓reduceIte] at hv
  rcases hv with ⟨hd0, halign, hlen, hle, hcapMax, hcapAc, hfit, harr⟩
  have hlt : sz.toNat < cap.toNat := by
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact absurd (BitVec.eq_of_toNat_eq heq) hne
    · exact hlt
  have hsum : 8 + (allocCap (cap.toNat * 8) - (sz.toNat + 1) * 8) =
      allocCap (cap.toNat * 8) - sz.toNat * 8 := by omega
  have hsplit : region (data + sz * 8#64) (allocCap (cap.toNat * 8) - sz.toNat * 8) =
      (region (data + sz * 8#64) 8 ⋆
       region (data + sz * 8#64 + 8#64) (allocCap (cap.toNat * 8) - (sz.toNat + 1) * 8)) :=
    (region_merge_eq hsum (by omega)).symm
  rw [hsplit] at harr
  let A := array64 data ptrs
  let R1 := region (data + sz * 8#64) 8
  let R2 := region (data + sz * 8#64 + 8#64) (allocCap (cap.toNat * 8) - (sz.toNat + 1) * 8)
  have hcomb : (R1 ⋆ (Eq mP ⋆ (A ⋆ R2))) m := by
    have t : (Eq mP ⋆ (A ⋆ (R1 ⋆ R2))) m := sep_iff.mpr ⟨mP, mV, hu, hd, rfl, harr⟩
    rw [sep_comm R1 R2, ← sep_assoc A R2 R1, sep_comm (A ⋆ R2) R1,
      ← sep_assoc (Eq mP) R1, sep_comm (Eq mP) R1, sep_assoc R1 (Eq mP)] at t; exact t
  obtain ⟨old, hcell⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hcomb)
  refine ⟨old, _, hcell, fun m' hm' => ?_⟩
  have hsz1 : (sz + 1#64).toNat = sz.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmul : sz * 8#64 = BitVec.ofNat 64 (ptrs.length * 8) := by
    rw [hlen]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt (by omega)]
  have hmul1 : (sz + 1#64) * 8#64 = sz * 8#64 + 8#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hsz1, BitVec.toNat_add, BitVec.toNat_mul,
      show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hm2 : (Eq mP ⋆ ((A ⋆ cell64 (data + sz * 8#64) o) ⋆ R2)) m' := by
    rw [← sep_assoc (cell64 _ o), sep_comm (cell64 _ o) (Eq mP), sep_assoc (Eq mP),
      ← sep_assoc (cell64 _ o) A, sep_comm (cell64 _ o) A] at hm'; exact hm'
  dsimp only [A, R2] at hm2
  rw [BitVec.add_assoc data (sz * 8#64) 8#64, ← hmul1, hmul, array64_snoc data ptrs o (by omega),
    ← hsz1] at hm2
  obtain ⟨mA, mB, hu', hd', rfl, hV'⟩ := sep_iff.mp hm2
  refine sep_iff.mpr ⟨mP, mB, hu', hd', hP, ?_⟩
  simp only [u64VecMem, hc0, ↓reduceIte]
  exact ⟨hd0, halign, by simp [hlen, hsz1], by omega, hcapMax, hcapAc, hfit, hV'⟩

/-! ## 2. Closed Postcondition, `SF-0a`-Aligned `TcInferCicMeta`, & Projection Metatheory -/

/-- Closed-result `TcInferPost` guaranteeing `rE.structLooseBVarRange = 0` (matching
`Infer.lean:487` and required by `lkExprCheapBetaReduceSpec` on `.bvar 0`). -/
@[expose] def TcInferPostClosed (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (denE : BitVec 64 → LkExpr → Prop) (Δ : VLCtx) (e : LkExpr) (r : BitVec 64) : Prop :=
  ∃ rE e' ty' u, denE r rE ∧ rE.structLooseBVarRange = 0 ∧
    TcCheckRule env lkenv lps Δ e rE ∧
    TrExprS env lkenv lps Δ e e' ∧ TrExprS env lkenv lps Δ rE ty' ∧
    env.HasType lps.length Δ.toVCtx e' ty' ∧ env.HasType lps.length Δ.toVCtx ty' (.sort u)

theorem tcInferPostClosed_to_post {env lkenv lps denE Δ e r}
    (h : TcInferPostClosed env lkenv lps denE Δ e r) :
    TcInferPost env lkenv lps denE Δ e r :=
  let ⟨rE, e', ty', u, hd, _, hchk, htrE, htrR, hT, hU⟩ := h
  ⟨rE, e', ty', u, hd, hchk, htrE, htrR, hT, hU⟩

/-- Closed `denVOf` guaranteeing the underlying kernel expression has `structLooseBVarRange = 0`. -/
@[expose] def denVOfClosed (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (denE : BitVec 64 → LkExpr → Prop) (Δ : VLCtx) (p : BitVec 64) (v : VExpr) : Prop :=
  ∃ eE, denE p eE ∧ eE.structLooseBVarRange = 0 ∧ TrExprS env lkenv lps Δ eE v

/-- Minimized `SF-0a`-aligned CIC metatheory extending `EngineWpFullCic.TcEnvMeta`: every field is
scoped to live denoted pointers (`denVOf` / `denE`), drops redundant `pi_inj` + global `type_uniq`,
and matches `SF-0a`'s `TcEnvMetaCastB` (`pi_inv`, `pi_inv_cod`, `app_inv`, `defeq_cast`, `tr_defeq`)
plus the exact minimal `lam_inv`, `pi_app_type_isType`, and `pi_dom_eq` needed by `Infer`. -/
structure TcInferCicMeta (env : SpecVEnv) (lkenv : LkEnv)
    (denE : BitVec 64 → LkExpr → Prop) : Prop extends TcEnvMeta env lkenv denE where
  pi_inv_cod : ∀ {lps : List LkName} {Δ : VLCtx} {p nm domE bodyE bi A B T},
    env.CtxWF lps.length Δ.toVCtx →
    denE p (.forallE nm domE bodyE bi) →
    env.HasType lps.length Δ.toVCtx (.forallE A B) T →
    ∃ uA uB, env.HasType lps.length Δ.toVCtx A (.sort uA) ∧
      env.HasType lps.length (A :: Δ.toVCtx) B (.sort uB)
  lam_inv : ∀ {lps Δ p A b T}, env.CtxWF lps.length Δ.toVCtx →
    denVOf env lkenv lps denE Δ p (.lam A b) →
    env.HasType lps.length Δ.toVCtx (.lam A b) T →
    ∃ u B, env.HasType lps.length Δ.toVCtx A (.sort u) ∧
      env.HasType lps.length (A :: Δ.toVCtx) b B
  app_inv : ∀ {lps Δ p f a T}, env.CtxWF lps.length Δ.toVCtx →
    denVOf env lkenv lps denE Δ p (.app f a) →
    env.HasType lps.length Δ.toVCtx (.app f a) T →
    ∃ A B, env.HasType lps.length Δ.toVCtx f (.forallE A B) ∧
      env.HasType lps.length Δ.toVCtx a A
  pi_app_type_isType : ∀ {lps Δ fb arg bodyE f' a' A' B'}, env.CtxWF lps.length Δ.toVCtx →
    denE fb bodyE → TrExprS env lkenv lps (Δ.pushLam none A') bodyE B' →
    denVOf env lkenv lps denE Δ arg a' →
    env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
    env.HasType lps.length Δ.toVCtx a' A' →
    ∃ uR, env.HasType lps.length Δ.toVCtx (B'.inst a' 0) (.sort uR)
  pi_dom_eq : ∀ {lps : List LkName} {Δ : VLCtx} {p nm domE bodyE bi f A1 A2 B1 B2},
    env.CtxWF lps.length Δ.toVCtx →
    denE p (.forallE nm domE bodyE bi) →
    env.HasType lps.length Δ.toVCtx f (.forallE A1 B1) →
    env.HasType lps.length Δ.toVCtx f (.forallE A2 B2) →
    ∃ uA, env.IsDefEq lps.length Δ.toVCtx A1 A2 (.sort uA)

/-- Forward field-prefix witness tracking `curIdx` projection field steps from `rFields` to `r`. -/
inductive TrProjFieldPrefix (env : SpecVEnv) (U : Nat) (Γ : List VExpr)
    (I : VName) (ls : List VLevel) (params : List VExpr) (e' : VExpr)
    (isRec : Bool) (nfields : Nat) (isPropType : Prop) :
    VExpr → Nat → VExpr → Prop where
  | zero {r : VExpr} : TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r 0 r
  | stepNonDep {r0 r dom body : VExpr} {k : Nat} {u : VLevel} :
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 k r →
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) → body.hasBVar 0 = false →
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 (k + 1)
        (body.inst (.sort .zero) 0)
  | stepDep {r0 r dom body projCur : VExpr} {k : Nat} {u s : VLevel} :
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 k r →
      env.IsDefEq U Γ r (.forallE dom body) (.sort u) → body.hasBVar 0 = true →
      env.HasType U Γ dom (.sort s) → (isPropType → env.HasType U Γ dom (.sort .zero)) →
      IsRecProjApp env U Γ I ls params [] e' isRec nfields k s projCur dom →
      TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 (k + 1)
        (body.inst projCur 0)

theorem trProjFieldPrefix_to_fields {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {I : VName} {ls : List VLevel} {params : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields : Nat} {isPropType : Prop} {r0 r : VExpr} {k : Nat}
    {projE projTy : VExpr}
    (hp : TrProjFieldPrefix env U Γ I ls params e' isRec nfields isPropType r0 k r) :
    ∀ {rem : Nat},
      TrProjFields env U Γ I ls params [] e' isRec nfields isPropType r k rem projE projTy →
      TrProjFields env U Γ I ls params [] e' isRec nfields isPropType r0 0 (k + rem)
        projE projTy := by
  induction hp with
  | zero => intro _ hf; simpa using hf
  | stepNonDep _ hdeq hnb ih =>
    intro rem hf; simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (rem := rem + 1) (TrProjFields.stepNonDep hdeq hnb hf)
  | stepDep _ hdeq hb hdom hguard hrec ih =>
    intro rem hf; simpa [Nat.add_assoc, Nat.add_comm 1] using
      ih (rem := rem + 1) (TrProjFields.stepDep hdeq hb hdom hguard hrec hf)

/-- Forward parameter-peeling prefix matching `leanTcInferProjParamsLoop`. -/
inductive TrProjPeelPrefix (env : SpecVEnv) (U : Nat) (Γ : List VExpr) :
    VExpr → List VExpr → VExpr → Prop where
  | nil {r : VExpr} : TrProjPeelPrefix env U Γ r [] r
  | snoc {r0 r dom body p : VExpr} {ps : List VExpr} {u : VLevel} :
      TrProjPeelPrefix env U Γ r0 ps r → env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
      env.HasType U Γ p dom → TrProjPeelPrefix env U Γ r0 (ps ++ [p]) (body.inst p 0)

private theorem trProjPeelPrefix_to_peel_aux {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {r0 r : VExpr} {ps : List VExpr} (h : TrProjPeelPrefix env U Γ r0 ps r) :
    ∀ {ps2 rOut2}, TrProjPeelParams env U Γ r ps2 rOut2 →
      TrProjPeelParams env U Γ r0 (ps ++ ps2) rOut2 := by
  induction h with
  | nil => intro _ _ h2; exact h2
  | snoc _ hdeq hp ih =>
    intro _ _ h2; rw [List.append_assoc, List.singleton_append]; exact ih (.cons hdeq hp h2)

theorem trProjPeelPrefix_to_peelParams {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    {r0 r : VExpr} {ps : List VExpr} (h : TrProjPeelPrefix env U Γ r0 ps r) :
    TrProjPeelParams env U Γ r0 ps r := by
  simpa using trProjPeelPrefix_to_peel_aux h .nil

/-- Environment & `hasProjections` invariant matching `TrEnv' lkenv env` plus Lean `4.38.0`
`Env/Inductive.lean:1880-1889` `init_projs_eta` validation invariants. -/
structure TcEnvProjMeta (env : SpecVEnv) (lkenv : LkEnv) : Prop where
  trEnv : TrEnv' lkenv env
  const_proj_instL : ∀ {ps lps : List LkName} {us : List LkLevel} {us' : List VLevel},
    us.length = ps.length → lkLevelsToVLevels lps us = some us' →
    TrProjInstLSafe env lkenv ps.length lps.length us'
  hasProj_wf : ∀ {sn iv},
    lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    ∃ (cNm : LkName) (cv : LkConstructorVal) (cci : VConstant),
      iv.ctors = [cNm] ∧ iv.numIndices = 0 ∧ lkenv.find? cNm = some (.ctorInfo cv) ∧
      cv.induct = sn ∧ cv.numParams = iv.numParams ∧
      env.constants (lkNameToVName cNm) = some cci ∧ TrConstVal env lkenv cv.toConstantVal cci
  hasProj_param_wellTyped : ∀ {U Γ sn iv ls params uTy},
    env.CtxWF U Γ → lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    params.length = iv.numParams →
    env.HasType U Γ (VExpr.apps (.const (lkNameToVName sn) ls) params) (.sort uTy) →
    ∀ {cNm cv cci}, iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
      env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
      ∀ (i : Nat) (_hi : i < params.length) (r dom body : VExpr) (u : VLevel),
        TrProjPeelParams env U Γ (cci.type.instL ls) (params.take i) r →
        env.IsDefEq U Γ r (.forallE dom body) (.sort u) → env.HasType U Γ params[i] dom
  hasProj_field_rec : ∀ {U Γ sn iv cNm cv cci ls params e' eTy uTy rFields curIdx r dom body u},
    env.CtxWF U Γ → lkenv.find? sn = some (.inductInfo iv) → iv.hasProjections = true →
    iv.ctors = [cNm] → lkenv.find? cNm = some (.ctorInfo cv) →
    env.constants (lkNameToVName cNm) = some cci → ls.length = cci.uvars → (∀ l ∈ ls, l.WF U) →
    params.length = iv.numParams → env.HasType U Γ e' eTy →
    env.IsDefEq U Γ eTy (VExpr.apps (.const (lkNameToVName sn) ls) params) (.sort uTy) →
    TrProjPeelParams env U Γ (cci.type.instL ls) params rFields →
    TrProjFieldPrefix env U Γ (lkNameToVName sn) ls params e' iv.isRec cv.numFields
      uTy.IsZero rFields curIdx r →
    env.IsDefEq U Γ r (.forallE dom body) (.sort u) →
    curIdx < cv.numFields ∧
    ∃ s projE, env.HasType U Γ dom (.sort s) ∧ (uTy.IsZero → env.HasType U Γ dom (.sort .zero)) ∧
      IsRecProjApp env U Γ (lkNameToVName sn) ls params [] e' iv.isRec cv.numFields
        curIdx s projE dom

/-! ## 3. Exact Verbatim `TcLowerDeepInferPart` & Heap-Indexed `TcLowerDeepInferFramed` -/

abbrev TcInferCoreHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) (rt : BitVec 64) : Prop :=
  ∀ {Δ' e' io' eE' m' Q'}, inv Δ' lps k m' → den.expr e' eE' →
    TcInferPre env lkenv lps Δ' io' eE' →
    (∀ ok r err m'', inv Δ' lps k m'' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ' eE' r) → Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)

abbrev TcEnsureSortHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) : Prop :=
  ∀ {Δ' e' v' s w m' Q'}, inv Δ' lps k m' →
    denVOf env lkenv lps den.expr Δ' e' v' → env.HasType lps.length Δ'.toVCtx v' (.sort w) →
    (∀ r m'', inv Δ' lps k m'' →
      (r ≠ 0#64 → ∃ uE u', den.expr r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

abbrev TcEnsurePiHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {e' v' s w m' Q'}, inv Δ lps k m' →
    denVOf env lkenv lps den.expr Δ e' v' → env.HasType lps.length Δ.toVCtx v' (.sort w) →
    (∀ r m'', inv Δ lps k m'' →
      (r ≠ 0#64 → ∃ nm domE bodyE bi A B,
        den.expr r (.forallE nm domE bodyE bi) ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx v' (.forallE A B) (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

abbrev TcIsDefEqHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (lps : List LkName) : Prop :=
  ∀ {Δ' t s t' s' A m' Q'}, inv Δ' lps k m' →
    denVOf env lkenv lps den.expr Δ' t t' → denVOf env lkenv lps den.expr Δ' s s' →
    env.HasType lps.length Δ'.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ'.toVCtx s' Ts) →
    (∀ res m'', inv Δ' lps k m'' →
      (res = 1#32 → env.IsDefEq lps.length Δ'.toVCtx t' s' A) → Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

abbrev TcWhnfHyp (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop) (den : TcDen) (Γc : Env)
    (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {e' v' A m' Q'}, inv Δ lps k m' →
    denVOf env lkenv lps den.expr Δ e' v' → env.HasType lps.length Δ.toVCtx v' A →
    (∀ r m'', inv Δ lps k m'' →
      (r ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx v' r' A) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, e', ()) m' Q' (fun _ _ _ _ => False)

/-- Exact verbatim `Infer` + `instantiate1` (`8`-field) partition of
`EngineWpFullCic2.TcLowerDeepInv` (retained solely for definitional projection compatibility;
see `tcLowerDeepInv_unframed_vec_obstruction` for why Wave-C targets `TcLowerDeepInferFramed`). -/
structure TcLowerDeepInferPart (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (inv : VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcDen) (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e nm ls io m Q}, inv Δ lps k m → den.expr e (.const nm ls) →
    TcInferPre env lkenv lps Δ io (.const nm ls) →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.const nm ls) r) → Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm dom body bi m Q}, inv Δ lps k m →
    den.expr e0 (.lam nm dom body bi) → TcInferPre env lkenv lps Δ io (.lam nm dom body bi) →
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm dom body bi m Q}, inv Δ lps k m →
    den.expr e0 (.forallE nm dom body bi) →
    TcInferPre env lkenv lps Δ io (.forallE nm dom body bi) →
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e fE aE m Q}, inv Δ lps k m → den.expr e (.app fE aE) →
    TcInferPre env lkenv lps Δ true (.app fE aE) →
    (∀ {e' eE' m' Q'}, inv Δ lps k m' → den.expr e' eE' → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcEnsurePiHyp env lkenv tc inv den Γc k Δ lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.app fE aE) r) → Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e0 io nm ty val body nd m Q}, inv Δ lps k m →
    den.expr e0 (.letE nm ty val body nd) →
    TcInferPre env lkenv lps Δ io (.letE nm ty val body nd) →
    TcInferCoreHyp env lkenv tc inv den Γc k lps rt →
    TcEnsureSortHyp env lkenv tc inv den Γc k lps →
    TcIsDefEqHyp env lkenv tc inv den Γc k lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {k Δ lps rt e io sn idx pe m Q}, inv Δ lps k m →
    den.expr e (.proj sn idx pe) → TcInferPre env lkenv lps Δ io (.proj sn idx pe) →
    (∀ {e' io' eE' m' Q'}, inv Δ lps k m' → den.expr e' eE' →
      TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err m'', inv Δ lps k m'' →
        (ok = true → TcInferPost env lkenv lps den.expr Δ eE' r) → Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcWhnfHyp env lkenv tc inv den Γc k Δ lps →
    (∀ ok r err m', inv Δ lps k m' →
      (ok = true → TcInferPost env lkenv lps den.expr Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ Δ lps k rt fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m (Q : Post t1),
    inv Δ lps k m → den.expr fb bodyE → den.expr arg aE →
    TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
    env.HasType lps.length Δ.toVCtx a' A2' →
    env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u) →
    (∀ res m', inv Δ lps k m' →
      (res ≠ 0#64 → TcInferPost env lkenv lps den.expr Δ (.app fE aE) res) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ Δ lps k rt lb lv nm ty val body nd e' A m (Q : Post t1),
    inv Δ lps k m → den.expr lb body → den.expr lv val →
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ res m', inv Δ lps k m' →
      (res ≠ 0#64 → ∃ r', denVOf env lkenv lps den.expr Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)

theorem tcLowerDeepInferPart_of_deepInv {env lkenv tc inv den Γext}
    (h : TcLowerDeepInv env lkenv tc inv den Γext) :
    TcLowerDeepInferPart env lkenv tc inv den Γext where
  infer_const_realizes  := h.infer_const_realizes
  infer_lambda_realizes := h.infer_lambda_realizes
  infer_pi_realizes     := h.infer_pi_realizes
  infer_app_io_realizes := h.infer_app_io_realizes
  infer_let_realizes    := h.infer_let_realizes
  infer_proj_realizes   := h.infer_proj_realizes
  inst1_app_sound       := h.inst1_app_sound
  inst1_let_sound       := h.inst1_let_sound

/-- Heap-indexed separation-logic framed `lean__tc_infer_type_core` cyclic hypothesis. -/
abbrev TcInferCoreHypH (env : SpecVEnv) (lkenv : LkEnv) (tc rt : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γc : Env) (k : Nat) (lps : List LkName) : Prop :=
  ∀ {H ext head Δ' e' io' eE' m' Q'} {S : BitVec 64 → Prop} {F' : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ' lps k ⋆ F') m' → den.expr H e' eE' →
    eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ' io' eE' →
    (∀ ok r err H' m'', LkHeapLeOn S H H' → (invH H' ext head Δ' lps k ⋆ F') m'' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ' eE' r) →
      Q' (ok, r, err, ()) m'') →
    Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q' (fun _ _ _ _ => False)

/-- Heap-indexed separation-logic framed `lk_tc_ensure_sort_core` cyclic hypothesis. -/
abbrev TcEnsureSortHypH (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γc : Env) (k : Nat) (lps : List LkName) : Prop :=
  ∀ {H ext head Δ' e' v' s w m' Q'} {S : BitVec 64 → Prop} {F' : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ' lps k ⋆ F') m' →
    denVOfClosed env lkenv lps (den.expr H) Δ' e' v' →
    env.HasType lps.length Δ'.toVCtx v' (.sort w) →
    (∀ r H' m'', LkHeapLeOn S H H' → (invH H' ext head Δ' lps k ⋆ F') m'' →
      (r ≠ 0#64 → ∃ uE u', den.expr H' r (.sort uE) ∧ lkLevelToVLevel lps uE = some u' ∧
        env.IsDefEq lps.length Δ'.toVCtx v' (.sort u') (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_sort_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Heap-indexed separation-logic framed `lk_tc_ensure_pi_core` cyclic hypothesis. -/
abbrev TcEnsurePiHypH (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H ext head e' v' s w m' Q'} {S : BitVec 64 → Prop} {F' : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F') m' →
    denVOfClosed env lkenv lps (den.expr H) Δ e' v' →
    env.HasType lps.length Δ.toVCtx v' (.sort w) →
    (∀ r H' m'', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F') m'' →
      (r ≠ 0#64 → ∃ nm domE bodyE bi A B,
        den.expr H' r (.forallE nm domE bodyE bi) ∧
        (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 ∧
        TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) ∧
        env.IsDefEq lps.length Δ.toVCtx v' (.forallE A B) (.sort w)) → Q' (r, ()) m'') →
    Γc "lk_tc_ensure_pi_core" t3 t1 (tc, e', s, ()) m' Q' (fun _ _ _ _ => False)

/-- Heap-indexed separation-logic framed `lk_tc_is_def_eq` cyclic hypothesis. -/
abbrev TcIsDefEqHypH (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γc : Env) (k : Nat) (lps : List LkName) : Prop :=
  ∀ {H ext head Δ' t s t' s' A m' Q'} {S : BitVec 64 → Prop} {F' : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ' lps k ⋆ F') m' →
    denVOfClosed env lkenv lps (den.expr H) Δ' t t' →
    denVOfClosed env lkenv lps (den.expr H) Δ' s s' →
    env.HasType lps.length Δ'.toVCtx t' A → (∃ Ts, env.HasType lps.length Δ'.toVCtx s' Ts) →
    (∀ res H' m'', LkHeapLeOn S H H' → (invH H' ext head Δ' lps k ⋆ F') m'' →
      (res = 1#32 → env.IsDefEq lps.length Δ'.toVCtx t' s' A) → Q' (res, ()) m'') →
    Γc "lk_tc_is_def_eq" t3 [i32] (tc, t, s, ()) m' Q' (fun _ _ _ _ => False)

/-- Heap-indexed separation-logic framed `lk_tc_whnf` cyclic hypothesis. -/
abbrev TcWhnfHypH (env : SpecVEnv) (lkenv : LkEnv) (tc : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γc : Env) (k : Nat) (Δ : VLCtx) (lps : List LkName) : Prop :=
  ∀ {H ext head e' v' A m' Q'} {S : BitVec 64 → Prop} {F' : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F') m' →
    denVOfClosed env lkenv lps (den.expr H) Δ e' v' → env.HasType lps.length Δ.toVCtx v' A →
    (∀ r H' m'', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F') m'' →
      (r ≠ 0#64 → ∃ r', denVOfClosed env lkenv lps (den.expr H') Δ r r' ∧
        env.IsDefEq lps.length Δ.toVCtx v' r' A) → Q' (r, ()) m'') →
    Γc "lk_tc_whnf" t2 t1 (tc, e', ()) m' Q' (fun _ _ _ _ => False)

/-- **Wave-C Heap-Indexed Framed Target (`TcLowerDeepInferFramed`)**:
All `8` `Infer` + `instantiate1` fields backed by `UnivHeapDen`'s tracked `LkHeapMap` (`H`),
`MultiHeapInv` scratch map (`ext : AllocMap`), concrete `tc->lctx.head` pointer (`head`),
footprint-scoped monotonicity `LkHeapLeOn S H H'`, separation-logic frame `F : Mem 64 → Prop`,
and closed-expression invariant `structLooseBVarRange = 0`. -/
structure TcLowerDeepInferFramed (env : SpecVEnv) (lkenv : LkEnv) (tc rt : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γext : Env) : Prop where
  infer_const_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H ext head k Δ lps e nm ls io m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → den.expr H e (.const nm ls) →
    TcInferPre env lkenv lps Δ io (.const nm ls) →
    (∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.const nm ls) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferConstantSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  infer_lambda_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H ext head k Δ lps e0 io nm dom body bi m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → den.expr H e0 (.lam nm dom body bi) →
    (LkExpr.lam nm dom body bi).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.lam nm dom body bi) →
    TcInferCoreHypH env lkenv tc rt invH den Γc k lps →
    TcEnsureSortHypH env lkenv tc invH den Γc k lps →
    (∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.lam nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLambdaSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_pi_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H ext head k Δ lps e0 io nm dom body bi m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → den.expr H e0 (.forallE nm dom body bi) →
    (LkExpr.forallE nm dom body bi).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.forallE nm dom body bi) →
    TcInferCoreHypH env lkenv tc rt invH den Γc k lps →
    TcEnsureSortHypH env lkenv tc invH den Γc k lps →
    (∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.forallE nm dom body bi) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferPiSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_app_io_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H ext head k Δ lps e fE aE m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → den.expr H e (.app fE aE) →
    (LkExpr.app fE aE).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ true (.app fE aE) →
    (∀ {H0 ext0 head0 e' eE' m' Q'} {S0 : BitVec 64 → Prop} {F' : Mem 64 → Prop},
      HeapClosed H0 S0 → (invH H0 ext0 head0 Δ lps k ⋆ F') m' → den.expr H0 e' eE' →
      eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ true eE' →
      (∀ ok r err H' m'', LkHeapLeOn S0 H0 H' → (invH H' ext0 head0 Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ eE' r) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', true, ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcEnsurePiHypH env lkenv tc invH den Γc k Δ lps →
    (∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferAppSpec Γc (rt, tc, e, true, ()) m Q (fun _ _ _ _ => False)
  infer_let_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H ext head k Δ lps e0 io nm ty val body nd m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → den.expr H e0 (.letE nm ty val body nd) →
    (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.letE nm ty val body nd) →
    TcInferCoreHypH env lkenv tc rt invH den Γc k lps →
    TcEnsureSortHypH env lkenv tc invH den Γc k lps →
    TcIsDefEqHypH env lkenv tc invH den Γc k lps →
    (∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.letE nm ty val body nd) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferLetSpec Γc (rt, tc, e0, io, ()) m Q (fun _ _ _ _ => False)
  infer_proj_realizes : ∀ {Γc : Env}, ExtSub Γext Γc →
    ∀ {H ext head k Δ lps e io sn idx pe m Q} {S : BitVec 64 → Prop} {F : Mem 64 → Prop},
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → den.expr H e (.proj sn idx pe) →
    (LkExpr.proj sn idx pe).structLooseBVarRange = 0 →
    TcInferPre env lkenv lps Δ io (.proj sn idx pe) →
    (∀ {H0 ext0 head0 e' io' eE' m' Q'} {S0 : BitVec 64 → Prop} {F' : Mem 64 → Prop},
      HeapClosed H0 S0 → (invH H0 ext0 head0 Δ lps k ⋆ F') m' → den.expr H0 e' eE' →
      eE'.structLooseBVarRange = 0 → TcInferPre env lkenv lps Δ io' eE' →
      (∀ ok r err H' m'', LkHeapLeOn S0 H0 H' → (invH H' ext0 head0 Δ lps k ⋆ F') m'' →
        (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ eE' r) →
        Q' (ok, r, err, ()) m'') →
      Γc "lean__tc_infer_type_core" t3b tExpE (rt, tc, e', io', ()) m' Q'
        (fun _ _ _ _ => False)) →
    TcWhnfHypH env lkenv tc invH den Γc k Δ lps →
    (∀ ok r err H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ok = true → TcInferPostClosed env lkenv lps (den.expr H') Δ (.proj sn idx pe) r) →
      Q (ok, r, err, ()) m') →
    leanTcInferProjSpec Γc (rt, tc, e, io, ()) m Q (fun _ _ _ _ => False)
  inst1_app_sound : ∀ H ext head Δ lps k fb arg nm domE bodyE bi fE aE f' a' A' A2' B' u m
      (Q : Post t1) (F : Mem 64 → Prop),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H fb bodyE → den.expr H arg aE →
    (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 → aE.structLooseBVarRange = 0 →
    TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A' B') →
    TrExprS env lkenv lps Δ fE f' → TrExprS env lkenv lps Δ aE a' →
    env.HasType lps.length Δ.toVCtx f' (.forallE A' B') →
    env.HasType lps.length Δ.toVCtx a' A2' →
    env.IsDefEq lps.length Δ.toVCtx A2' A' (.sort u) →
    (∀ res H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → TcInferPostClosed env lkenv lps (den.expr H') Δ (.app fE aE) res) →
      Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, fb, arg, ()) m Q (fun _ _ _ _ => False)
  inst1_let_sound : ∀ H ext head Δ lps k lb lv nm ty val body nd e' A m (Q : Post t1)
      (F : Mem 64 → Prop),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H lb body → den.expr H lv val →
    (LkExpr.letE nm ty val body nd).structLooseBVarRange = 0 →
    TrExprS env lkenv lps Δ (.letE nm ty val body nd) e' →
    env.HasType lps.length Δ.toVCtx e' A →
    (∀ res H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (res ≠ 0#64 → ∃ r', denVOfClosed env lkenv lps (den.expr H') Δ res r' ∧
        env.IsDefEq lps.length Δ.toVCtx e' r' A) → Q (res, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, lb, lv, ()) m Q (fun _ _ _ _ => False)

/-! ## 4. Pure `lk_lctx_mk_pi` Models & Hardened Heap-Indexed `TcInferLowerExt` -/

/-- Pure `lk_lctx_mk_pi(..., remDead = 0)` model for `infer_lambda` over `cdecl` telescope `bs`. -/
@[expose] def lkMkPiLamPure (r1E : LkExpr) (fvs : List LkExpr) :
    List (LkName × LkExpr × LkBinderInfo) → LkExpr → LkExpr
  | [], acc => acc
  | (un, d, bi) :: rest, acc =>
    let restRes := lkMkPiLamPure r1E fvs rest acc
    let i := fvs.length - (rest.length + 1)
    .forallE un (d.abstractPure 0 (fvs.take i)) restRes bi

/-- Pure `lk_lctx_mk_pi(..., remDead = 1)` model for `infer_let` over `ldecl` telescope `bs`. -/
@[expose] def lkMkPiLetPure (r1E : LkExpr) (fvs : List LkExpr) :
    List (LkName × LkExpr × LkExpr) → LkExpr → LkExpr
  | [], acc => acc
  | (un, ty, val) :: rest, acc =>
    let restRes := lkMkPiLetPure r1E fvs rest acc
    let i := fvs.length - (rest.length + 1)
    if restRes.hasLooseBVar 0 then
      .letE un (ty.abstractPure 0 (fvs.take i)) (val.abstractPure 0 (fvs.take i)) restRes false
    else restRes.lowerLooseBVarsPure 1 1

/-- Hardened heap-indexed lower-layer acyclic extern contract covering ONLY non-recursive externs
in `lkTcFullRecMod.externs` used by `infer_{const,lambda,pi,app,let,proj}` and
`lk_expr_instantiate1`. Every runtime pointer `(tcSt, rt, pool, envP)` is pinned, every
dereferenced pointer carries a concrete `den.*`/`LiveAnyIn` precondition, `mkPi{Lam,Let}_ok`
require concrete `Live{Lam,Let}BindersIn` + `Nodup` + disjointness, `mk{Cdecl,Ldecl}Fresh_ok`
link `avoid` via a live pointer `den.expr H avoidP avoid`, `box_ok`/`toProjIdx_ok` enforce
`< 2 ^ 63`, `cheapBeta_ok` enforces `structLooseBVarRange = 0`, `instLParams_ok` enforces
`lkLevelsToVLevels` + `lkExprLevelsReduced` + `lkExprLevelsDepthLt`, and vector operations track
`ext : AllocMap` + `allocCap (cap * 8)`! -/
structure TcInferLowerExt (env : SpecVEnv) (lkenv : LkEnv) (tc rt : BitVec 64)
    (invH : LkHeapMap → AllocMap → BitVec 64 → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (den : TcHeapDen) (Γext : Env) where
  -- Pinned runtime pointers & declaration universe parameters
  tcSt : BitVec 64
  pool : BitVec 64
  envP : BitVec 64
  lpsDecl : List LkName
  -- Reachable heap family & auxiliary pointer denotations
  invHeap : LkHeapMap → Prop
  denLvls : LkHeapMap → BitVec 64 → List LkLevel → Prop
  denCInfo : LkHeapMap → BitVec 64 → LkConstInfo → Prop
  denIndVal : LkHeapMap → BitVec 64 → LkInductiveVal → Prop
  denDefnVal : LkHeapMap → BitVec 64 → LkDefinitionVal → Prop
  -- Heap / context invariants & denotation monotonicity / liveness
  invH_heap : ∀ H ext head Δ lps k m, invH H ext head Δ lps k m → invHeap H
  invH_lps : ∀ H ext head Δ lps k m, invH H ext head Δ lps k m → lps = lpsDecl
  invH_ctx_wf : ∀ H ext head Δ lps k m, invH H ext head Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  den_levelEquiv : ∀ H p e1 e2, invHeap H →
    den.expr H p e1 → LkExprLevelEquiv lpsDecl e1 e2 → den.expr H p e2
  denExpr_mono_on : ∀ {S H H' p e}, LkHeapLeOn S H H' → HeapClosed H S → S p →
    den.expr H p e → den.expr H' p e
  denLevel_mono_on : ∀ {S H H' p u}, LkHeapLeOn S H H' → HeapClosed H S → S p →
    den.level H p u → den.level H' p u
  denName_mono_on : ∀ {S H H' p nm}, LkHeapLeOn S H H' → HeapClosed H S → S p →
    den.name H p nm → den.name H' p nm
  denNat_mono_on : ∀ {S H H' p n}, LkHeapLeOn S H H' → S p → den.nat H p n → den.nat H' p n
  denLps_mono_on : ∀ {S H H' p xs}, LkHeapLeOn S H H' → HeapClosed H S → S p →
    den.lps H p xs → den.lps H' p xs
  denLvls_mono_on : ∀ {S H H' p us}, LkHeapLeOn S H H' → HeapClosed H S → S p →
    denLvls H p us → denLvls H' p us
  denCInfo_mono_on : ∀ {S H H' p ci}, LkHeapLeOn S H H' → HeapClosed H S → S p →
    denCInfo H p ci → denCInfo H' p ci
  denExpr_liveAny : ∀ {H p e}, den.expr H p e → LiveAnyIn H p
  denLevel_liveAny : ∀ {H p u}, den.level H p u → LiveAnyIn H p
  denName_liveAny : ∀ {H p nm}, den.name H p nm → LiveAnyIn H p
  denExpr_app_children : ∀ {H p f a}, den.expr H p (.app f a) →
    ∃ pf pa, den.expr H pf f ∧ den.expr H pa a
  denExpr_appNumArgs_lt : ∀ {H p e}, invHeap H → den.expr H p e → lkExprAppNumArgs e < 2 ^ 61
  denCInfo_levels_wf : ∀ {H ci cinfo}, invHeap H → denCInfo H ci cinfo →
    lkExprLevelsReduced cinfo.toConstantVal.type ∧
    lkExprLevelsDepthLt cinfo.toConstantVal.type (2 ^ 63)
  denLvls_offset_lt : ∀ {H lsP lvls}, invHeap H → denLvls H lsP lvls →
    ∀ v ∈ lvls, v.getOffset < 2 ^ 63
  -- Pinned structural cells & heap-monotonic `ScopedLctxCtx` save/restore
  inv_ptrs : ∀ H ext head Δ lps k m, invH H ext head Δ lps k m →
    (∃ R1, (cell64 tc tcSt ⋆ R1) m) ∧
    (∃ R2, (cell64 tcSt rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (tcSt + 8#64) pool ⋆ R3) m) ∧
    (∃ R4, (cell64 (tcSt + 16#64) envP ⋆ R4) m) ∧
    (∃ ds R5, (cell (t := i32) (tc + 32#64) ds ⋆ R5) m) ∧
    (∃ err R6, (cell (t := i32) (tc + 72#64) err ⋆ R6) m)
  inv_lctx_save : ∀ H ext head Δ lps k m (F : Mem 64 → Prop), (invH H ext head Δ lps k ⋆ F) m →
    LiveAnyIn H head ∧
    ∃ sn R, (cell64 (tc + 8#64) head ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ H' ext' head' Δ' k' m' (S : BitVec 64 → Prop) (F' : Mem 64 → Prop),
        HeapClosed H S → S head → LkHeapLeOn S H H' →
        (invH H' ext' head' Δ' lps k' ⋆ F') m' →
        LiveAnyIn H' head' ∧
        ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) head ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            (invH H' ext' head Δ lps k' ⋆ F') m''
  -- Framed RC & diagnostics externs (with `LiveAnyIn` preconditions!)
  inc_ok : ∀ H ext head Δ lps k o m (F : Mem 64 → Prop) (Q : Post []),
    (invH H ext head Δ lps k ⋆ F) m → LiveAnyIn H o →
    (∀ H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H ext head Δ lps k o m (S : BitVec 64 → Prop) (F : Mem 64 → Prop) (Q : Post [i32]),
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m → LiveAnyIn H o →
    (∀ r H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H ext head Δ lps k c e1 e2 nm m (S : BitVec 64 → Prop) (F : Mem 64 → Prop)
      (Q : Post []),
    HeapClosed H S → (invH H ext head Δ lps k ⋆ F) m →
    (e1 = 0#64 ∨ LiveAnyIn H e1) → (e2 = 0#64 ∨ LiveAnyIn H e2) → (nm = 0#64 ∨ LiveAnyIn H nm) →
    (∀ H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  -- Read-only AST/List/Env/ConstInfo/InductVal/Nat/Level externs (every pointer live in `H`!)
  tag_ok : ∀ H ext head Δ lps k e eE m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H e eE →
    (∀ t m', (invH H ext head Δ lps k ⋆ F) m' →
      (t = 6#32 → ∃ nm d b bi, eE = .lam nm d b bi) →
      (t = 7#32 → ∃ nm d b bi, eE = .forallE nm d b bi) →
      (t = 8#32 → ∃ nm ty v b nd, eE = .letE nm ty v b nd) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (∀ nm d b bi, eE = .lam nm d b bi → t = 6#32) →
      (∀ nm d b bi, eE = .forallE nm d b bi → t = 7#32) →
      (∀ nm ty v b nd, eE = .letE nm ty v b nd → t = 8#32) → Q (t, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H ext head Δ lps k o eE idx m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H o eE →
    (∀ v m', (invH H ext head Δ lps k ⋆ F) m' →
      (idx = 0#32 → ∀ uE, eE = .sort uE → den.level H v uE) →
      (idx = 0#32 → ∀ nm ls, eE = .const nm ls → den.name H v nm) →
      (idx = 1#32 → ∀ nm ls, eE = .const nm ls → denLvls H v ls) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → den.name H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → den.expr H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → den.expr H v b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → den.name H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → den.expr H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → den.expr H v b) →
      (idx = 0#32 → ∀ nm ty val b nd, eE = .letE nm ty val b nd → den.name H v nm) →
      (idx = 1#32 → ∀ nm ty val b nd, eE = .letE nm ty val b nd → den.expr H v ty) →
      (idx = 2#32 → ∀ nm ty val b nd, eE = .letE nm ty val b nd → den.expr H v val) →
      (idx = 3#32 → ∀ nm ty val b nd, eE = .letE nm ty val b nd → den.expr H v b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → den.name H v sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → den.nat H v i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → den.expr H v pe) → Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ H ext head Δ lps k e eE m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H e eE →
    ((∃ nm d b bi, eE = .lam nm d b bi) ∨ (∃ nm d b bi, eE = .forallE nm d b bi)) →
    (∀ bi m', (invH H ext head Δ lps k ⋆ F) m' →
      (∀ nm d b b0, eE = .lam nm d b b0 → bi = b0.toU8.setWidth 32) →
      (∀ nm d b b0, eE = .forallE nm d b b0 → bi = b0.toU8.setWidth 32) → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H ext head Δ lps k e eE m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H e eE →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → (r = 0#32 → eE.structLooseBVarRange = 0) →
      Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  listLen_ok : ∀ H ext head Δ lps k p m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m →
    ((∃ xs, den.lps H p xs) ∨ (∃ us, denLvls H p us)) →
    (∀ n m', (invH H ext head Δ lps k ⋆ F) m' →
      (∀ xs, den.lps H p xs → n.toNat = xs.length) →
      (∀ us, denLvls H p us → n.toNat = us.length) → Q (n, ()) m') →
    Γext "lk_list_length" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listHead_ok : ∀ H ext head Δ lps k p m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m →
    ((∃ u us, denLvls H p (u :: us)) ∨ (∃ nm nms, den.lps H p (nm :: nms))) →
    (∀ hd m', (invH H ext head Δ lps k ⋆ F) m' →
      (∀ u us, denLvls H p (u :: us) → den.level H hd u) →
      (∀ nm nms, den.lps H p (nm :: nms) → den.name H hd nm) → Q (hd, ()) m') →
    Γext "lk_list_head" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  listTail_ok : ∀ H ext head Δ lps k p u us m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → denLvls H p (u :: us) →
    (∀ tl m', (invH H ext head Δ lps k ⋆ F) m' → denLvls H tl us → Q (tl, ()) m') →
    Γext "lk_list_tail" t1 t1 (p, ()) m Q (fun _ _ _ _ => False)
  denLvls_cons_iff : ∀ H p us, denLvls H p us →
    ((p ≠ 0#64 ∧ (p &&& 1#64) = 0#64) ↔ ∃ u rest, us = u :: rest)
  denLps_cons_iff : ∀ H p xs, den.lps H p xs →
    ((¬ (p = 0#64 ∨ (p &&& 1#64) ≠ 0#64)) ↔ ∃ nm rest, xs = nm :: rest)
  checkLevel_ok : ∀ H ext head Δ lps k u uE m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → den.level H u uE →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    Γext "lk_tc_check_level" t2 [i32] (tc, u, ()) m Q (fun _ _ _ _ => False)
  nameEq_ok : ∀ H ext head Δ lps k a b na nb m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → den.name H a na → den.name H b nb →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → (r ≠ 0#32 → na = nb) → Q (r, ()) m') →
    Γext "lk_name_eq" t3 [i32] (pool, a, b, ()) m Q (fun _ _ _ _ => False)
  denName_eq_of_ptr : ∀ H a na nb, invHeap H → den.name H a na → den.name H a nb → na = nb
  envFind_ok : ∀ H ext head Δ lps k nmP nm m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → envP ≠ 0#64 → den.name H nmP nm →
    (∀ ci H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ cinfo, denCInfo H' ci cinfo ∧ lkenv.find? nm = some cinfo) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nmP, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H ext head Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → denCInfo H ci cinfo →
    (∀ ps m', (invH H ext head Δ lps k ⋆ F) m' → den.lps H ps cinfo.toConstantVal.levelParams →
      Q (ps, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ H ext head Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → denCInfo H ci cinfo →
    (∀ ty m', (invH H ext head Δ lps k ⋆ F) m' → den.expr H ty cinfo.toConstantVal.type →
      Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsUnsafe_ok : ∀ H ext head Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → denCInfo H ci cinfo →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_cinfo_is_unsafe" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsDefn_ok : ∀ H ext head Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → denCInfo H ci cinfo →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ dv, cinfo = .defnInfo dv) →
      Q (r, ()) m') →
    Γext "lk_cinfo_is_defn" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H ext head Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → denCInfo H ci cinfo →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → (r ≠ 0#32 → ∃ iv, cinfo = .inductInfo iv) →
      Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H ext head Δ lps k ci cinfo m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → denCInfo H ci cinfo →
    (∀ v m', (invH H ext head Δ lps k ⋆ F) m' →
      (∀ iv, cinfo = .inductInfo iv → denIndVal H v iv) →
      (∀ dv, cinfo = .defnInfo dv → denDefnVal H v dv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  defnValSafety_ok : ∀ H ext head Δ lps k dv dval m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → denDefnVal H dv dval →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_defn_val_safety" t1 [i32] (dv, ()) m Q (fun _ _ _ _ => False)
  indHasProjs_ok : ∀ H ext head Δ lps k ivP iv m (F : Mem 64 → Prop) (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ F) m → denIndVal H ivP iv →
    (∀ r m', (invH H ext head Δ lps k ⋆ F) m' → (r ≠ 0#32 → iv.hasProjections = true) →
      Q (r, ()) m') →
    Γext "lk_induct_val_has_projections" t1 [i32] (ivP, ()) m Q (fun _ _ _ _ => False)
  indNparams_ok : ∀ H ext head Δ lps k ivP iv m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → denIndVal H ivP iv →
    (∀ np m', (invH H ext head Δ lps k ⋆ F) m' →
      ((np &&& 1#64) ≠ 0#64 → (np >>> 1#64).toNat = iv.numParams) → Q (np, ()) m') →
    Γext "lk_induct_val_nparams" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  indCtors_ok : ∀ H ext head Δ lps k ivP iv m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → denIndVal H ivP iv →
    (∀ cs m', (invH H ext head Δ lps k ⋆ F) m' → den.lps H cs iv.ctors → Q (cs, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (ivP, ()) m Q (fun _ _ _ _ => False)
  toProjIdx_ok : ∀ H ext head Δ lps k idxNat n m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.nat H idxNat n →
    (∀ idx m', (invH H ext head Δ lps k ⋆ F) m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n ∧ idx.toNat < 2 ^ 63) → Q (idx, ()) m') →
    Γext "lk_tc_to_proj_idx" t1 t1 (idxNat, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H ext head Δ lps k i m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → i.toNat < 2 ^ 63 →
    (∀ b m', (invH H ext head Δ lps k ⋆ F) m' → den.nat H b i.toNat → Q (b, ()) m') →
    Γext "lk_box" t1 t1 (i, ()) m Q (fun _ _ _ _ => False)
  -- Allocating Expr/Level constructors (`H ⊆_heap H'`)
  mkProj_ok : ∀ H ext head Δ lps k snP bi peP sn idx peE m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.name H snP sn → den.nat H bi idx → den.expr H peP peE →
    (∀ r H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr H' r (.proj sn idx peE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, snP, bi, peP, ()) m Q (fun _ _ _ _ => False)
  mkSort_ok : ∀ H ext head Δ lps k u uE m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.level H u uE →
    (∀ r H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr H' r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  levelMkIMax_ok : ∀ H ext head Δ lps k uP vP uE vE u' v' m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.level H uP uE → den.level H vP vE →
    lkLevelToVLevel lps uE = some u' → lkLevelToVLevel lps vE = some v' →
    (∀ r H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → ∃ wE w', den.level H' r wE ∧ lkLevelToVLevel lps wE = some w' ∧
        ∀ ρ, wE.eval ρ = (LkLevel.imax uE vE).eval ρ) → Q (r, ()) m') →
    Γext "lk_level_mk_imax" t4 t1 (rt, pool, uP, vP, ()) m Q (fun _ _ _ _ => False)
  instLParams_ok : ∀ H ext head Δ lps k cty ps ls eE psN lvls us' m (F : Mem 64 → Prop)
      (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H cty eE → den.lps H ps psN → denLvls H ls lvls →
    lkLevelsToVLevels lps lvls = some us' → lkExprLevelsReduced eE →
    lkExprLevelsDepthLt eE (2 ^ 63) → (∀ v ∈ lvls, v.getOffset < 2 ^ 63) →
    (∀ r H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr H' r (eE.instantiateLParamsPure psN lvls)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cty, ps, ls, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H ext head Δ lps k bP aP bE aE m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H bP bE → den.expr H aP aE →
    (∀ r H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (r ≠ 0#64 → den.expr H' r (bE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, bP, aP, ()) m Q (fun _ _ _ _ => False)
  instRev_ok : ∀ H ext head Δ lps k eP eE data sz cap ptrs es (j len : BitVec 64)
      m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    den.expr H eP eE → ListRel (den.expr H) ptrs es → j.toNat + len.toNat ≤ ptrs.length →
    (∀ r H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m' →
      (r ≠ 0#64 → den.expr H' r (eE.instantiatePure 0 ((es.drop j.toNat).take len.toNat) true)) →
      Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, eP, len, data + j * 8#64, ()) m Q
      (fun _ _ _ _ => False)
  cheapBeta_ok : ∀ H ext head Δ lps k r0 r0E r0' uR m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H r0 r0E → r0E.structLooseBVarRange = 0 →
    lkExprAppNumArgs r0E < 2 ^ 61 → TrExprS env lkenv lps Δ r0E r0' →
    env.HasType lps.length Δ.toVCtx r0' (.sort uR) →
    (∀ r1 H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (r1 ≠ 0#64 → ∃ r1E r1', den.expr H' r1 r1E ∧ r1E.structLooseBVarRange = 0 ∧
        TrExprS env lkenv lps Δ r1E r1' ∧ env.IsDefEq lps.length Δ.toVCtx r0' r1' (.sort uR)) →
      Q (r1, ()) m') →
    Γext "lk_expr_cheap_beta_reduce" t2 t1 (rt, r0, ()) m Q (fun _ _ _ _ => False)
  -- LocalCtx fresh-decl (live `avoidP`!) & `lk_lctx_mk_pi` (concrete `Live*BindersIn`!)
  mkCdeclFresh_ok : ∀ H ext head Δ lps k bnP dP biW nm dE (bi : LkBinderInfo) A' uA avoidP avoid
      m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.name H bnP nm → den.expr H dP dE →
    biW = bi.toU8.setWidth 32 → TrExprS env lkenv lps Δ dE A' →
    env.HasType lps.length Δ.toVCtx A' (.sort uA) → den.expr H avoidP avoid →
    (∀ fv H' m', H ⊆_heap H' →
      (fv = 0#64 → (invH H' ext head Δ lps k ⋆ F) m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ idx,
        (invH H' ext head' (Δ.pushLam (some fid) A') lps k ⋆ F) m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 0 [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        den.expr H' typ dE ∧ den.expr H' fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) →
      Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" inferT5i t1 (rt, tc + 8#64, tcSt + 24#64, bnP, dP, biW, ()) m Q
      (fun _ _ _ _ => False)
  mkLdeclFresh_ok : ∀ H ext head Δ lps k lnP tyP valP nm tyE valE ty' val' uTy avoidP avoid
      m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.name H lnP nm → den.expr H tyP tyE →
    den.expr H valP valE → TrExprS env lkenv lps Δ tyE ty' → TrExprS env lkenv lps Δ valE val' →
    env.HasType lps.length Δ.toVCtx ty' (.sort uTy) → env.HasType lps.length Δ.toVCtx val' ty' →
    den.expr H avoidP avoid →
    (∀ fv H' m', H ⊆_heap H' →
      (fv = 0#64 → (invH H' ext head Δ lps k ⋆ F) m') →
      (fv ≠ 0#64 → ∃ fid head' dp idxp fidp unp typ valp idx,
        (invH H' ext head' (Δ.pushLet (some fid) ty' val') lps k ⋆ F) m' ∧
        LkTwoZoneCtor H' LkPersistMap.empty head' 0 [dp, head] (scalarToBytes i64 fid.hash) ∧
        LkTwoZoneCtor H' LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
        LiveNatIn H' idxp idx ∧ LiveNameIn H' fidp fid ∧ LiveNameIn H' unp nm ∧
        den.expr H' typ tyE ∧ den.expr H' valp valE ∧
        den.expr H' fv (.fvar fid) ∧ lkExprNoFVar fid avoid ∧
        (∀ entry ∈ Δ.entries, entry.1 ≠ some fid)) →
      Q (fv, ()) m') →
    Γext "lk_lctx_mk_ldecl_fresh" inferT6 t1 (rt, tc + 8#64, tcSt + 24#64, lnP, tyP, valP, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLam_ok : ∀ H ext head sh (Δ0 : VLCtx) lps k fd fs fc fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr))
      m (F : Mem 64 → Prop) (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    (invH H ext head ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m →
    LiveLamBindersIn den.expr H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    den.expr H r1 r1E → ListRel (den.expr H) fvPtrs fvs →
    (∀ res H' m', H ⊆_heap H' →
      (invH H' ext head ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆
        u64VecMem fd fs fc fvPtrs ⋆ F) m' →
      (res ≠ 0#64 → den.expr H' res (lkMkPiLamPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    Γext "lk_lctx_mk_pi" inferT5i t1 (rt, tc + 8#64, fs, fd, r1, 0#32, ()) m Q
      (fun _ _ _ _ => False)
  mkPiLet_ok : ∀ H ext head sh (Δ0 : VLCtx) lps k fd fs fc fvPtrs r1 r1E
      (bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr))
      m (F : Mem 64 → Prop) (Q : Post t1),
    let bsV := bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)
    let fvs := bs.map fun x => LkExpr.fvar x.1
    let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
    let bsRec := bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
    (invH H ext head ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m →
    LiveLetBindersIn den.expr H sh bsRec head →
    (bs.map Prod.fst).Nodup → (∀ p ∈ bs, ∀ entry ∈ Δ0.entries, entry.1 ≠ some p.1) →
    den.expr H r1 r1E → ListRel (den.expr H) fvPtrs fvs →
    (∀ res H' m', H ⊆_heap H' →
      (invH H' ext head ⟨vLCtxOfBinders bsV ++ Δ0.entries⟩ lps k ⋆
        u64VecMem fd fs fc fvPtrs ⋆ F) m' →
      (res ≠ 0#64 → den.expr H' res (lkMkPiLetPure r1E fvs decls (r1E.abstractPure 0 fvs))) →
      Q (res, ()) m') →
    Γext "lk_lctx_mk_pi" inferT5i t1 (rt, tc + 8#64, fs, fd, r1, 1#32, ()) m Q
      (fun _ _ _ _ => False)
  validateFvars_ok : ∀ H ext head Δ lps k fd fs fc fvPtrs fvs m (F : Mem 64 → Prop)
      (Q : Post [i32]),
    (invH H ext head Δ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m →
    ListRel (den.expr H) fvPtrs fvs →
    (∀ r m', (invH H ext head Δ lps k ⋆ u64VecMem fd fs fc fvPtrs ⋆ F) m' → Q (r, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, fs, fd, ()) m Q (fun _ _ _ _ => False)
  -- `MultiHeapInv`-tracked `ScopedObjVec` / `ScopedU64Vec` alloc, grow, spine fill, and free
  vecNextCap_ok : ∀ H ext head Δ lps k cap want m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m →
    (∀ nc m', (invH H ext head Δ lps k ⋆ F) m' →
      (nc ≠ 0#64 → want.toNat ≤ nc.toNat ∧ nc.toNat * 8 < 2 ^ 64) → Q (nc, ()) m') →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H extBase head Δ lps k data sz cap ptrs ncap m (F : Mem 64 → Prop)
      (Q : Post t1),
    (cap ≠ 0#64 → extBase data = none) →
    (invH H (allocMapAdd extBase data cap) head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    sz.toNat < ncap.toNat → ncap.toNat * 8 < 2 ^ 64 →
    (∀ raw m',
      (raw = 0#64 →
        (invH H (allocMapAdd extBase data cap) head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m') →
      (raw ≠ 0#64 → extBase raw = none ∧
        (invH H (allocMapAdd extBase raw ncap) head Δ lps k ⋆ u64VecMem raw sz ncap ptrs ⋆ F) m') →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ H ext head Δ lps k n m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → n ≠ 0#64 →
    (∀ raw m',
      (raw = 0#64 → (invH H ext head Δ lps k ⋆ F) m') →
      (raw ≠ 0#64 → n.toNat ≤ 0x01000000 ∧ raw.toNat % 16 = 0 ∧
        n.toNat * 8 ≤ allocCap (n.toNat * 8) ∧ raw.toNat + allocCap (n.toNat * 8) < 2 ^ 64 ∧
        ext raw = none ∧
        (invH H (allocMapAdd ext raw n) head Δ lps k ⋆ region raw (allocCap (n.toNat * 8)) ⋆ F)
          m') → Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ H extBase head Δ lps k data sz cap ptrs m (F : Mem 64 → Prop) (Q : Post []),
    (cap ≠ 0#64 → extBase data = none) →
    (invH H (allocMapAdd extBase data cap) head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    (∀ m', (invH H extBase head Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H extBase head Δ lps k data sz cap ptrs m (S : BitVec 64 → Prop)
      (F : Mem 64 → Prop) (Q : Post []),
    HeapClosed H S → (cap ≠ 0#64 → extBase data = none) →
    (∀ p ∈ ptrs, LiveAnyIn H p) →
    (invH H (allocMapAdd extBase data cap) head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m →
    (∀ H' m', LkHeapLeOn S H H' → (invH H' extBase head Δ lps k ⋆ F) m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H ext head Δ lps k e eE m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H ext head Δ lps k ⋆ F) m → den.expr H e eE →
    (∀ n m', (invH H ext head Δ lps k ⋆ F) m' →
      (∃ hdE args, eE = lkApps hdE args ∧ n.toNat = args.length ∧ (∀ f a, hdE ≠ .app f a)) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  fillFwd_ok : ∀ H extBase head Δ lps k e eE hdE args raw n m (F : Mem 64 → Prop) (Q : Post t1),
    (invH H (allocMapAdd extBase raw n) head Δ lps k ⋆ region raw (allocCap (n.toNat * 8)) ⋆ F) m →
    den.expr H e eE → eE = lkApps hdE args → n.toNat = args.length → n ≠ 0#64 →
    n.toNat ≤ 0x01000000 → raw ≠ 0#64 → raw.toNat % 16 = 0 →
    n.toNat * 8 ≤ allocCap (n.toNat * 8) → raw.toNat + allocCap (n.toNat * 8) < 2 ^ 64 →
    (∀ hd m', (∃ ptrs, (invH H (allocMapAdd extBase raw n) head Δ lps k ⋆
        u64VecMem raw n n ptrs ⋆ F) m' ∧
      den.expr H hd hdE ∧ ListRel (den.expr H) ptrs args) → Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q (fun _ _ _ _ => False)

/-! ## 5. Reusable Heap-Indexed Framed CPS Combinators -/

theorem sep_swap_mid {P A B Q : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B ⋆ Q) m) : (P ⋆ B ⋆ A ⋆ Q) m := by
  rw [sep_assoc P A, sep_comm A B, ← sep_assoc P B] at h; exact h

theorem sep_reassoc_r {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ A ⋆ B) m) : (P ⋆ (A ⋆ B)) m := by rwa [← sep_assoc]

theorem sep_reassoc_l {P A B : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (A ⋆ B)) m) : (P ⋆ A ⋆ B) m := by rwa [sep_assoc]

theorem frame_rd64 {P : Mem 64 → Prop} {a v m} {F : Mem 64 → Prop}
    {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (P ⋆ F) m) (hcell : ∀ m0, P m0 → ∃ R, (cell64 a v ⋆ R) m0)
    (hk : cont v m) : mRd64 a cont m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨R, hR⟩ := hcell m1 h1
  exact ⟨v, R ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hR, rfl⟩, hk⟩

theorem frame_ex_rd32 {P : Mem 64 → Prop} {a m} {F : Mem 64 → Prop}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hm : (P ⋆ F) m) (hcell : ∀ m0, P m0 → ∃ v R, (cell (t := i32) a v ⋆ R) m0)
    (hk : ∀ v, cont v m) : mRd32 a cont m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨v, R, hR⟩ := hcell m1 h1
  exact ⟨v, R ⋆ Eq m2, by rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hR, rfl⟩, hk v⟩

theorem framedTcStPool {env lkenv tc rt invH den Γext}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) {H ext head k Δ lps m}
    {F : Mem 64 → Prop} {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hk : cont hl.tcSt hl.pool m) : mTcStPool tc cont m :=
  frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).1) <|
    frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.2.1) hk

theorem framedFail {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps c e1 e2 nm m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (he1 : e1 = 0#64 ∨ LiveAnyIn H e1) (he2 : e2 = 0#64 ∨ LiveAnyIn H e2)
    (hnm : nm = 0#64 ∨ LiveAnyIn H nm)
    (hc : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → cont ec m') :
    mTcFail Γc tc c e1 e2 nm cont m := by
  dsimp only [mTcFail]
  ecallI hext hl.setErr_ok H ext head Δ lps k c e1 e2 nm m S F _ hcl hm he1 he2 hnm
    fun H' m1 hle hm1 =>
      frame_ex_rd32 hm1 (fun m0 h0 => (hl.inv_ptrs H' ext head Δ lps k m0 h0).2.2.2.2.2)
        fun _ => hc _ H' m1 hle hm1

theorem framedErrCode {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps fb m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {cont : BitVec 32 → Mem 64 → Prop}
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hc : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → cont ec m') :
    mTcErrCode Γc tc fb cont m := by
  refine frame_ex_rd32 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.2.2.2.2)
    fun err => ?_
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]; exact hc err H m (LkHeapLeOn.refl S H) hm
  · rw [ite_eq_right he]
    exact framedFail hl hext hcl hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hc

theorem framedAdoptExpr {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps raw m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (herr : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) : mAdoptExpr Γc tc raw onErr onOk m := by
  dsimp only [mAdoptExpr]
  by_cases hr : raw = 0#64
  · rw [ite_eq_left hr]
    exact framedFail hl hext hcl hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
  · rw [ite_eq_right hr]; exact hok hr

theorem framedAdoptTcRes {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps raw m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hlive : raw ≠ 0#64 → LiveAnyIn H raw)
    (herr : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → onErr ec m')
    (hok : raw ≠ 0#64 → onOk raw m) : mAdoptTcRes Γc rt tc raw onErr onOk m := by
  refine frame_ex_rd32 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.2.2.2.2)
    fun err => ?_
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he]
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr]
      ecallI hext hl.dec_ok H ext head Δ lps k raw m S F _ hcl hm (hlive hr) fun _ H' m2 hle hm2 =>
        frame_ex_rd32 hm2 (fun m0 h0 => (hl.inv_ptrs H' ext head Δ lps k m0 h0).2.2.2.2.2)
          fun e2 => herr e2 H' m2 hle hm2
    · rw [ite_eq_right hr]; exact herr err H m (LkHeapLeOn.refl S H) hm
  · rw [ite_eq_right he]
    by_cases hr0 : raw = 0#64
    · rw [ite_eq_left hr0]
      exact framedFail hl hext hcl hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) herr
    · rw [ite_eq_right hr0]; exact hok hr0

theorem framedTcFindCinfo {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps nmP nm m} {F : Mem 64 → Prop} {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (invH H ext head Δ lps k ⋆ F) m) (hnm : den.name H nmP nm)
    (hk : ∀ ci H' m', H ⊆_heap H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (ci ≠ 0#64 → ∃ cinfo, hl.denCInfo H' ci cinfo ∧ lkenv.find? nm = some cinfo) → cont ci m') :
    inferTcFindCinfo Γc tc nmP cont m := by
  dsimp only [inferTcFindCinfo]
  refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).1) <|
    frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.2.2.1) ?_
  by_cases henv : hl.envP ≠ 0#64
  · rw [ite_eq_left henv]
    refine frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.1) <|
      frame_rd64 hm (fun m0 h0 => (hl.inv_ptrs H ext head Δ lps k m0 h0).2.2.1) ?_
    ecallI hext hl.envFind_ok H ext head Δ lps k nmP nm m F _ hm henv hnm hk
  · rw [ite_eq_right henv]; exact hk 0#64 H m (LkHeapLe.refl H) hm fun h0 => (h0 rfl).elim

theorem framedNameEq {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps a b na nb m} {F : Mem 64 → Prop} {cont : Bool → Mem 64 → Prop}
    (hm : (invH H ext head Δ lps k ⋆ F) m) (ha : den.name H a na) (hb : den.name H b nb)
    (hk : ∀ eq m', (invH H ext head Δ lps k ⋆ F) m' → (eq = true → na = nb) → cont eq m') :
    inferNameEq Γc hl.pool a b cont m := by
  dsimp only [inferNameEq]
  by_cases hab : a = b
  · rw [ite_eq_left hab]; subst hab
    have hH : hl.invHeap H := by
      obtain ⟨m1, _, _, _, h1, _⟩ := sep_iff.mp hm; exact hl.invH_heap H ext head Δ lps k m1 h1
    exact hk true m hm fun _ => hl.denName_eq_of_ptr H a na nb hH ha hb
  · rw [ite_eq_right hab]
    ecallI hext hl.nameEq_ok H ext head Δ lps k a b na nb m F _ hm ha hb fun r m1 hm1 hr =>
      hk (decide (r ≠ 0#32)) m1 hm1 fun h => hr (of_decide_eq_true h)

theorem framedLctxSave {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps m} {F : Mem 64 → Prop} {cont : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hk : ∀ sn H1 m1, H ⊆_heap H1 → LiveAnyIn H1 head → (invH H1 ext head Δ lps k ⋆ F) m1 →
      (∀ H' ext' head' Δ' k' m' (S : BitVec 64 → Prop) (F' : Mem 64 → Prop),
        HeapClosed H1 S → S head → LkHeapLeOn S H1 H' →
        (invH H' ext' head' Δ' lps k' ⋆ F') m' →
        LiveAnyIn H' head' ∧
        ∃ oldN R', (cell64 (tc + 8#64) head' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) head ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            (invH H' ext' head Δ lps k' ⋆ F') m'') → cont head sn m1) :
    inferLctxSave Γc tc cont m := by
  obtain ⟨hlive, sn, R, hcells, hrest⟩ := hl.inv_lctx_save H ext head Δ lps k m F hm
  have h1 : (cell64 (tc + 8#64) head ⋆ (cell64 (tc + 16#64) sn ⋆ R)) m := by
    rw [sep_assoc] at hcells; exact hcells
  have h2 : (cell64 (tc + 16#64) sn ⋆ (cell64 (tc + 8#64) head ⋆ R)) m := by
    rw [sep_comm (cell64 (tc + 8#64) head), sep_assoc, sep_comm R] at h1; exact h1
  refine ⟨head, _, h1, sn, _, h2, ?_⟩
  ecallI hext hl.inc_ok H ext head Δ lps k head m F _ hm hlive fun H1 m1 hle1 hm1 =>
    hk sn H1 m1 hle1 (liveAnyIn_mono_on hle1 trivial hlive) hm1
      fun H' ext' head' Δ' k' m' S F' hcl1 hS hle' hm' =>
        hrest H' ext' head' Δ' k' m' (HeapReach H (fun p => p = head ∨ S p)) F'
          (heapClosed_reach H _) (.root (Or.inl rfl))
          (hle1.to_on.trans (hle'.anti fun p hp => by
            induction hp with
            | root hr =>
              rcases hr with rfl | hs
              · exact hS
              · exact hs
            | @step a b _ hab ih =>
              rcases hab with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, haP, hmem⟩
              · exact hcl1 a b ih (Or.inl ⟨tag, objs, sc,
                  lkTwoZoneCtor_monoOn hle1.to_lkHeapMonoOn trivial hc, hmem⟩)
              · exact hcl1 a b ih (Or.inr ⟨elems,
                  lkArrayPtrs_monoOn hle1.to_lkHeapMonoOn trivial haP, hmem⟩))) hm'

theorem framedLctxRestore {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H1 H' ext' sh head' k Δ Δ' lps sn m} {S0 Sdec : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {cont : Mem 64 → Prop}
    (hrest : ∀ H'' ext'' head'' Δ'' k'' m'' (S' : BitVec 64 → Prop) (F' : Mem 64 → Prop),
      HeapClosed H1 S' → S' sh → LkHeapLeOn S' H1 H'' →
      (invH H'' ext'' head'' Δ'' lps k'' ⋆ F') m'' →
      LiveAnyIn H'' head'' ∧
      ∃ oldN R', (cell64 (tc + 8#64) head'' ⋆ cell64 (tc + 16#64) oldN ⋆ R') m'' ∧
        ∀ m''', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m''' →
          (invH H'' ext'' sh Δ lps k'' ⋆ F') m''')
    (hcl1 : HeapClosed H1 S0) (hSh : S0 sh) (hle1 : LkHeapLeOn S0 H1 H')
    (hcl' : HeapClosed H' Sdec) (hm : (invH H' ext' head' Δ' lps k ⋆ F) m)
    (hc : ∀ H'' m'', LkHeapLeOn Sdec H' H'' → (invH H'' ext' sh Δ lps k ⋆ F) m'' → cont m'') :
    inferLctxRestore Γc rt tc sh sn cont m := by
  obtain ⟨hlive, oldN, R', hmem, hupd⟩ := hrest H' ext' head' Δ' k m S0 F hcl1 hSh hle1 hm
  refine ⟨head', oldN, R', hmem, fun m1 hm1 => ?_⟩
  ecallI hext hl.dec_ok H' ext' sh Δ lps k head' m1 Sdec F _ hcl' (hupd m1 hm1) hlive
    fun _ H'' m2 hle2 hm2 => hc H'' m2 hle2 hm2

theorem framedObjVecPush {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H extBase head k Δ lps data sz cap o m} {ptrs : List (BitVec 64)}
    {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onFail onOk : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hcl : HeapClosed H S) (hnone : cap ≠ 0#64 → extBase data = none) (hliveO : LiveAnyIn H o)
    (hm : (invH H (allocMapAdd extBase data cap) head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m)
    (hfail : ∀ H' m', LkHeapLeOn S H H' →
      (invH H' (allocMapAdd extBase data cap) head Δ lps k ⋆ u64VecMem data sz cap ptrs ⋆ F) m' →
      onFail data sz cap m')
    (hok : ∀ d' c' m', (c' ≠ 0#64 → extBase d' = none) →
      (invH H (allocMapAdd extBase d' c') head Δ lps k ⋆
        u64VecMem d' (sz + 1#64) c' (ptrs ++ [o]) ⋆ F) m' →
      onOk d' (sz + 1#64) c' m') :
    inferObjVecPush Γc rt data sz cap o onFail onOk m := by
  have hstore : ∀ d c m0, sz ≠ c → (c ≠ 0#64 → extBase d = none) →
      (invH H (allocMapAdd extBase d c) head Δ lps k ⋆ u64VecMem d sz c ptrs ⋆ F) m0 →
      mWr64 (d + sz * 8#64) o (onOk d (sz + 1#64) c) m0 := fun d c m0 hne hdn hm0 => by
    have hmP :
        ((invH H (allocMapAdd extBase d c) head Δ lps k ⋆ F) ⋆ u64VecMem d sz c ptrs) m0 := by
      rw [sep_assoc, sep_comm (u64VecMem d sz c ptrs), ← sep_assoc] at hm0; exact hm0
    obtain ⟨old, R, hcell, hupd⟩ := u64VecMem_push_write hne hmP
    refine ⟨old, R, hcell, fun m' hm' => hok d c m' hdn ?_⟩
    have t := hupd m' hm'; rw [sep_assoc, sep_comm F, ← sep_assoc] at t; exact t
  dsimp only [inferObjVecPush]
  by_cases hfull : sz = cap
  · rw [ite_eq_left hfull]
    by_cases hle : (sz + 1#64).ule cap = true
    · rw [ite_eq_left hle]; exfalso
      by_cases hc0 : cap = 0#64
      · subst hc0; rw [hfull] at hle; revert hle; decide
      · obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
        obtain ⟨_, _, _, _, _, hv⟩ := sep_iff.mp hIV
        simp only [u64VecMem, hc0, ↓reduceIte] at hv
        have hcapMax := hv.2.2.2.2.1; have hule := BitVec.ule_iff_toNat_le.mp hle
        rw [hfull, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)] at hule; omega
    · rw [ite_eq_right hle]
      have hszlt : sz.toNat + 1 < 2 ^ 64 := by
        by_cases hc0 : cap = 0#64
        · rw [hfull, hc0]; decide
        · obtain ⟨_, _, _, _, hIV, _⟩ := sep_iff.mp hm
          obtain ⟨_, _, _, _, _, hv⟩ := sep_iff.mp hIV
          simp only [u64VecMem, hc0, ↓reduceIte] at hv; rw [hfull]; omega
      have hwant : (sz + 1#64).toNat = sz.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hszlt]
      ecallI hext hl.vecNextCap_ok H (allocMapAdd extBase data cap) head Δ lps k cap (sz + 1#64) m
        (u64VecMem data sz cap ptrs ⋆ F) _ (sep_reassoc_r hm) fun nc m1 hm1 hnc => ?_
      have hm1L := sep_reassoc_l hm1; dsimp only
      by_cases hnc0 : nc = 0#64
      · rw [ite_eq_left hnc0]
        ecallI hext hl.dec_ok H (allocMapAdd extBase data cap) head Δ lps k o m1 S
          (u64VecMem data sz cap ptrs ⋆ F) _ hcl hm1 hliveO fun _ H' m2 hle' hm2 =>
            hfail H' m2 hle' (sep_reassoc_l hm2)
      · rw [ite_eq_right hnc0]
        obtain ⟨hleNc, hnc8⟩ := hnc hnc0
        have hltNc : sz.toNat < nc.toNat := by omega
        ecallI hext hl.u64VecAlloc_grow_ok H extBase head Δ lps k data sz cap ptrs nc m1 F _
          hnone hm1L hltNc hnc8 fun raw m2 hraw0 hrawNe => ?_
        dsimp only
        by_cases hr0 : raw = 0#64
        · rw [ite_eq_left hr0]
          ecallI hext hl.dec_ok H (allocMapAdd extBase data cap) head Δ lps k o m2 S
            (u64VecMem data sz cap ptrs ⋆ F) _ hcl (sep_reassoc_r (hraw0 hr0)) hliveO
            fun _ H' m3 hle' hm3 => hfail H' m3 hle' (sep_reassoc_l hm3)
        · rw [ite_eq_right hr0]
          obtain ⟨hrawNone, hm2'⟩ := hrawNe hr0
          exact hstore raw nc m2 (fun heq => by rw [heq] at hltNc; exact Nat.lt_irrefl _ hltNc)
            (fun _ => hrawNone) hm2'
  · rw [ite_eq_right hfull]; exact hstore data cap m hfull hnone hm

theorem framedCollectAppArgs {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e eE m} {F : Mem 64 → Prop}
    {cont : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hm : (invH H ext head Δ lps k ⋆ F) m) (hde : den.expr H e eE)
    (hoom : ∀ m', (invH H (allocMapAdd ext 0#64 0#64) head Δ lps k ⋆
      u64VecMem 0#64 0#64 0#64 [] ⋆ F) m' → cont 0#64 0#64 0#64 m')
    (hok : ∀ data nargs hd ptrs hdE args m', (nargs ≠ 0#64 → ext data = none) →
      (invH H (allocMapAdd ext data nargs) head Δ lps k ⋆ u64VecMem data nargs nargs ptrs ⋆ F) m' →
      eE = lkApps hdE args → nargs.toNat = args.length → (∀ f a, hdE ≠ .app f a) →
      den.expr H hd hdE → ListRel (den.expr H) ptrs args → cont data nargs hd m') :
    collectAppArgsSpec Γc rt e cont m := by
  dsimp only [collectAppArgsSpec]
  ecallI hext hl.getAppNumArgs_ok H ext head Δ lps k e eE m F _ hm hde
    fun n m1 hm1 ⟨hdE, args, hsp, hlen, hna⟩ => ?_
  dsimp only
  by_cases hn0 : n = 0#64
  · rw [ite_eq_left hn0]
    have hnil : args = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, hn0]; rfl)
    subst hnil; rw [lkApps_nil] at hsp; subst hsp
    have hm1' : (invH H (allocMapAdd ext 0#64 0#64) head Δ lps k ⋆
        u64VecMem 0#64 0#64 0#64 [] ⋆ F) m1 := by
      have t := u64VecMem_empty_intro hm1
      rw [sep_assoc, sep_comm F, ← sep_assoc] at t; simpa [allocMapAdd_zero] using t
    exact hok 0#64 0#64 e [] eE [] m1 (fun h => (h rfl).elim) hm1' rfl rfl hna hde .nil
  · rw [ite_eq_right hn0]
    ecallI hext hl.u64VecAlloc_fresh_ok H ext head Δ lps k n m1 F _ hm1 hn0
      fun raw m2 hr0 hrNe => ?_
    dsimp only
    by_cases hraw0 : raw = 0#64
    · rw [ite_eq_left hraw0]
      have hm2' : (invH H (allocMapAdd ext 0#64 0#64) head Δ lps k ⋆
          u64VecMem 0#64 0#64 0#64 [] ⋆ F) m2 := by
        have t := u64VecMem_empty_intro (hr0 hraw0)
        rw [sep_assoc, sep_comm F, ← sep_assoc] at t; simpa [allocMapAdd_zero] using t
      exact hoom m2 hm2'
    · rw [ite_eq_right hraw0]
      obtain ⟨hnMax, halign, hnAc, hfit, hrawNone, hm2⟩ := hrNe hraw0
      ecallI hext hl.fillFwd_ok H ext head Δ lps k e eE hdE args raw n m2 F _ hm2 hde hsp hlen
        hn0 hnMax hraw0 halign hnAc hfit fun hd m3 ⟨ptrs, hm3, hdHd, hrel⟩ =>
          hok raw n hd ptrs hdE args m3 (fun _ => hrawNone) hm3 hsp hlen hna hdHd hrel

theorem framedEnsureSort {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e v s w m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hES : TcEnsureSortHypH env lkenv tc invH den Γc k lps)
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hdv : denVOfClosed env lkenv lps (den.expr H) Δ e v)
    (hvT : env.HasType lps.length Δ.toVCtx v (.sort w))
    (herr : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r uE u' H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      den.expr H' r (.sort uE) → lkLevelToVLevel lps uE = some u' →
      env.IsDefEq lps.length Δ.toVCtx v (.sort u') (.sort w) → onOk r m') :
    inferEnsureSortCall Γc rt tc e s onErr onOk m := by
  dsimp only [inferEnsureSortCall, cCall1]
  exact cCall_intro <| hES (s := s) (S := S) (F' := F) hcl hm hdv hvT fun raw H1 m1 hle1 hm1 hraw =>
    framedAdoptTcRes hl hext (S := withRoots H1 S []) (withRoots_closed H1 S []) hm1
      (fun hr0 => let ⟨_, _, hd, _, _⟩ := hraw hr0; hl.denExpr_liveAny hd)
      (fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (hle1.trans (leOn_of_withRoots hle2)) hm2)
      (fun hr0 => let ⟨uE, u', hd, hlu, hdeq⟩ := hraw hr0; hok raw uE u' H1 m1 hle1 hm1 hd hlu hdeq)

theorem framedEnsurePi {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e v s w m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hEP : TcEnsurePiHypH env lkenv tc invH den Γc k Δ lps)
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hdv : denVOfClosed env lkenv lps (den.expr H) Δ e v)
    (hvT : env.HasType lps.length Δ.toVCtx v (.sort w))
    (herr : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r nm domE bodyE bi A B H' m', LkHeapLeOn S H H' →
      (invH H' ext head Δ lps k ⋆ F) m' → den.expr H' r (.forallE nm domE bodyE bi) →
      (LkExpr.forallE nm domE bodyE bi).structLooseBVarRange = 0 →
      TrExprS env lkenv lps Δ (.forallE nm domE bodyE bi) (.forallE A B) →
      env.IsDefEq lps.length Δ.toVCtx v (.forallE A B) (.sort w) → onOk r m') :
    inferEnsurePiCall Γc rt tc e s onErr onOk m := by
  dsimp only [inferEnsurePiCall, cCall1]
  exact cCall_intro <| hEP (s := s) (S := S) (F' := F) hcl hm hdv hvT fun raw H1 m1 hle1 hm1 hraw =>
    framedAdoptTcRes hl hext (S := withRoots H1 S []) (withRoots_closed H1 S []) hm1
      (fun hr0 => let ⟨_, _, _, _, _, _, hd, _, _, _⟩ := hraw hr0; hl.denExpr_liveAny hd)
      (fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (hle1.trans (leOn_of_withRoots hle2)) hm2)
      (fun hr0 =>
        let ⟨nm, domE, bodyE, bi, A, B, hd, hbvr, htr, hdeq⟩ := hraw hr0
        hok raw nm domE bodyE bi A B H1 m1 hle1 hm1 hd hbvr htr hdeq)

theorem framedWhnf {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps e v A m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hW : TcWhnfHypH env lkenv tc invH den Γc k Δ lps)
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hdv : denVOfClosed env lkenv lps (den.expr H) Δ e v)
    (hvT : env.HasType lps.length Δ.toVCtx v A)
    (herr : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ r r' H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      denVOfClosed env lkenv lps (den.expr H') Δ r r' →
      env.IsDefEq lps.length Δ.toVCtx v r' A → onOk r m') :
    inferWhnfCall Γc rt tc e onErr onOk m := by
  dsimp only [inferWhnfCall, cCall1]
  exact cCall_intro <| hW (S := S) (F' := F) hcl hm hdv hvT fun raw H1 m1 hle1 hm1 hraw =>
    framedAdoptTcRes hl hext (S := withRoots H1 S []) (withRoots_closed H1 S []) hm1
      (fun hr0 => let ⟨_, ⟨_, hd, _, _⟩, _⟩ := hraw hr0; hl.denExpr_liveAny hd)
      (fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (hle1.trans (leOn_of_withRoots hle2)) hm2)
      (fun hr0 => let ⟨r', hdr', hdeq⟩ := hraw hr0; hok raw r' H1 m1 hle1 hm1 hdr' hdeq)

theorem framedIsDefEq {env lkenv tc rt invH den Γext Γc}
    (hl : TcInferLowerExt env lkenv tc rt invH den Γext) (hext : ExtSub Γext Γc)
    {H ext head k Δ lps t s t' s' A m} {S : BitVec 64 → Prop} {F : Mem 64 → Prop}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Bool → Mem 64 → Prop}
    (hD : TcIsDefEqHypH env lkenv tc invH den Γc k lps)
    (hcl : HeapClosed H S) (hm : (invH H ext head Δ lps k ⋆ F) m)
    (hdt : denVOfClosed env lkenv lps (den.expr H) Δ t t')
    (hds : denVOfClosed env lkenv lps (den.expr H) Δ s s')
    (htT : env.HasType lps.length Δ.toVCtx t' A)
    (hsT : ∃ Ts, env.HasType lps.length Δ.toVCtx s' Ts)
    (herr : ∀ ec H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' → onErr ec m')
    (hok : ∀ eq H' m', LkHeapLeOn S H H' → (invH H' ext head Δ lps k ⋆ F) m' →
      (eq = true → env.IsDefEq lps.length Δ.toVCtx t' s' A) → onOk eq m') :
    inferIsDefEqCall Γc tc t s onErr onOk m := by
  dsimp only [inferIsDefEqCall, cCall1]
  refine cCall_intro <|
    hD (S := S) (F' := F) hcl hm hdt hds htT hsT fun res H1 m1 hle1 hm1 hres => ?_
  by_cases h2 : res = 2#32
  · rw [ite_eq_left h2]
    exact framedErrCode hl hext (S := withRoots H1 S []) (withRoots_closed H1 S []) hm1
      fun ec H2 m2 hle2 hm2 => herr ec H2 m2 (hle1.trans (leOn_of_withRoots hle2)) hm2
  · rw [ite_eq_right h2]
    exact hok (decide (res = 1#32)) H1 m1 hle1 hm1 fun h => hres (of_decide_eq_true h)

theorem u64VecMem_len {P Q : Mem 64 → Prop} {data sz cap ptrs m}
    (hm : (P ⋆ u64VecMem data sz cap ptrs ⋆ Q) m) : ptrs.length = sz.toNat := by
  obtain ⟨_, _, _, _, hPV, _⟩ := sep_iff.mp hm
  obtain ⟨_, _, _, _, _, hv⟩ := sep_iff.mp hPV
  by_cases hc0 : cap = 0#64
  · simp only [u64VecMem, hc0, ↓reduceIte] at hv; rw [hv.2.1, hv.2.2.1]; rfl
  · simp only [u64VecMem, hc0, ↓reduceIte] at hv; exact hv.2.2.1

theorem u64VecMem_rd64 {P Q : Mem 64 → Prop} {data sz cap ptrs i m}
    {cont : BitVec 64 → Mem 64 → Prop}
    (hm : (P ⋆ u64VecMem data sz cap ptrs ⋆ Q) m) (hlt : i.toNat < ptrs.length)
    (hk : cont ptrs[i.toNat] m) : mRd64 (data + i * 8#64) cont m := by
  have hm' : (u64VecMem data sz cap ptrs ⋆ (P ⋆ Q)) m := by
    rw [sep_comm P, sep_assoc] at hm; exact hm
  obtain ⟨R, hR⟩ := u64VecMem_getElem_cell hm' hlt
  exact ⟨ptrs[i.toNat], R, hR, hk⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 ext_mem_by_anyI
#assert_std3 cCall_extSub
#assert_std3 TcHeapDen
#assert_std3 TcHeapDen.atHeap
#assert_std3 TcHeapDen.toUnion
#assert_std3 toLevelEquivHeapDen
#assert_std3 toLevelEquivHeapDen_expr_closed
#assert_std3 toLevelEquivHeapDen_sort_closed
#assert_std3 toLevelEquivHeapDen_checkLevel_iff
#assert_std3 toLevelEquivHeapDen_expr_mono_on
#assert_std3 toLevelEquivHeapDen_level_mono_on
#assert_std3 toLevelEquivHeapDen_app_children
#assert_std3 toLevelEquivTcDen
#assert_std3 toLevelEquivTcDen_of_union
#assert_std3 toLevelEquivTcDen_expr_closed
#assert_std3 toLevelEquivTcDen_sort_closed
#assert_std3 toLevelEquivTcDen_mdata_le
#assert_std3 LiveAnyIn
#assert_std3 liveAnyIn_one
#assert_std3 liveAnyIn_mono_on
#assert_std3 withRoots
#assert_std3 withRoots_closed
#assert_std3 withRoots_left
#assert_std3 withRoots_mem
#assert_std3 leOn_of_withRoots
#assert_std3 LiveLamBindersIn
#assert_std3 LiveLetBindersIn
#assert_std3 liveLamBindersIn_mono_on
#assert_std3 liveLamBindersIn_tail_in
#assert_std3 liveLamBindersIn_head_liveAny
#assert_std3 liveLetBindersIn_mono_on
#assert_std3 liveLetBindersIn_tail_in
#assert_std3 liveLetBindersIn_head_liveAny
#assert_std3 allocMapAdd
#assert_std3 allocMapAdd_zero
#assert_std3 allocMapAdd_lookup_self
#assert_std3 allocMapAdd_erase_self
#assert_std3 allocMapAdd_swap
#assert_std3 u64VecMem
#assert_std3 u64VecMem_empty_intro
#assert_std3 u64VecMem_getElem_cell
#assert_std3 u64VecMem_push_write
#assert_std3 TcInferPostClosed
#assert_std3 tcInferPostClosed_to_post
#assert_std3 denVOfClosed
#assert_std3 TcInferCicMeta
#assert_std3 TrProjFieldPrefix
#assert_std3 trProjFieldPrefix_to_fields
#assert_std3 TrProjPeelPrefix
#assert_std3 trProjPeelPrefix_to_peelParams
#assert_std3 TcEnvProjMeta
#assert_std3 TcInferCoreHyp
#assert_std3 TcEnsureSortHyp
#assert_std3 TcEnsurePiHyp
#assert_std3 TcIsDefEqHyp
#assert_std3 TcWhnfHyp
#assert_std3 TcLowerDeepInferPart
#assert_std3 tcLowerDeepInferPart_of_deepInv
#assert_std3 TcInferCoreHypH
#assert_std3 TcEnsureSortHypH
#assert_std3 TcEnsurePiHypH
#assert_std3 TcIsDefEqHypH
#assert_std3 TcWhnfHypH
#assert_std3 TcLowerDeepInferFramed
#assert_std3 lkMkPiLamPure
#assert_std3 lkMkPiLetPure
#assert_std3 TcInferLowerExt
#assert_std3 sep_swap_mid
#assert_std3 sep_reassoc_r
#assert_std3 sep_reassoc_l
#assert_std3 frame_rd64
#assert_std3 frame_ex_rd32
#assert_std3 framedTcStPool
#assert_std3 framedFail
#assert_std3 framedErrCode
#assert_std3 framedAdoptExpr
#assert_std3 framedAdoptTcRes
#assert_std3 framedTcFindCinfo
#assert_std3 framedNameEq
#assert_std3 framedLctxSave
#assert_std3 framedLctxRestore
#assert_std3 framedObjVecPush
#assert_std3 framedCollectAppArgs
#assert_std3 framedEnsureSort
#assert_std3 framedEnsurePi
#assert_std3 framedWhnf
#assert_std3 framedIsDefEq
#assert_std3 u64VecMem_len
#assert_std3 u64VecMem_rd64

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
