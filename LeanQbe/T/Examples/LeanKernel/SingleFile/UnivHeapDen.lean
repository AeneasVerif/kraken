/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Monotonic Live-Object Concrete Heap Denotation (`SingleFile/UnivHeapDen`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3`,
`0` `sorry`) concrete live-object heap interface unifying `DeclCicBridgeCore.LkHeapDen` and
`EngineWpFullCic.TcDen` (`LkTcDen`) for universal `SingleFile` soundness:

- **No Leak-Freedom Required:** `LkRtMemBacked rt m` asserts only `MultiHeapInv rt regs live ⋆
  lkRtMetaMem rt rm ⋆ F` (unconstrained `liveObjs` / leaked objects in `F`).
- **Canonical Live-Object View (`memLiveView : Mem 64 → LkPersistMap`):** pure byte-level
  extraction of live (`m_rc ≠ 0`) heap objects (`LkCtor`, `LkString`, `LkMpz`, `LkArray`)
  reusing all `Core.Spec` / `Env.Spec` `Realizes` predicates and determinism theorems.
- **Monotonic Preservation (`LiveMemLeOn`, `m ⊆_live m'`):** preserves every live `den*(p, v)`
  across heap growth (`LiveMemLe.of_subMem`) and `lk_inc`/non-freeing `lk_dec` RC updates
  (`LiveMemLeOn.of_rc_update`).
- **Frozen Shared Interface (`LkConcreteHeapDen rt`) & Bridges:** canonical `lkConcreteHeapDen rt`
  plus bridges to `DeclCicBridgeCore.LkHeapDen` (`toLkHeapDen`, `toLkHeapDenWith`) and
  `EngineWpFullCic.TcDen` (`LkTcDen`: `toTcDenAt`, `toTcDenOfHeap`, `toTcDenUnion`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivHeapDen leaked arch imports: {arch.toList}"

public section

/-- Alias for `Env.InductiveCicBridge.LkHeapDen` (used by `DeclCicBridgeCore`). -/
abbrev LkHeapDen := Env.InductiveCicBridge.LkHeapDen
/-- Alias for `TypeChecker.EngineWpFullCic.TcDen` (`LkTcDen`). -/
abbrev LkTcDen := TypeChecker.EngineWpFullCic.TcDen

/-! ## 1. Canonical Byte-Level Live-Object View (`memLiveView`) & `LiveEnvAt` -/

/-- Decode `k` consecutive little-endian 64-bit limbs from `m` starting at `mpD`. -/
@[expose] def memLoadLimbs (m : Mem 64) (mpD : BitVec 64) : Nat → Option (List (BitVec 64))
  | 0 => some []
  | k + 1 =>
    (m.loadBytes mpD 8).bind fun wBytes =>
      (memLoadLimbs m (mpD + 8#64) k).map fun rest => scalarFromBytes i64 wBytes :: rest

/-- Read payload bytes (and optional `LkMpz` limb array) for a decoded header `hdr` at `p`. -/
@[expose] def memLivePayload (m : Mem 64) (p : BitVec 64) (hdr : LeanObjHdr) :
    Option LkPersistObj :=
  if hdr.tag.toNat ≤ lkMaxCtorTag then
    if 8 ≤ hdr.csSz.toNat then
      (m.loadBytes (p + 8#64) (hdr.csSz.toNat - 8)).map fun pay =>
        { hdr := hdr, payBytes := pay, mpzLimbs := none }
    else none
  else if hdr.tag.toNat == lkTagString then
    (m.loadBytes (p + 8#64) 8).bind fun szBytes =>
      (m.loadBytes (p + 8#64) (24 + (scalarFromBytes i64 szBytes).toNat)).map fun pay =>
        { hdr := hdr, payBytes := pay, mpzLimbs := none }
  else if hdr.tag.toNat == lkTagMpz then
    (m.loadBytes (p + 8#64) 16).bind fun pay =>
      let mpSize := scalarFromBytes i32 ((pay.drop 4).take 4)
      let mpD := scalarFromBytes i64 (pay.drop 8)
      if mpD == 0#64 then some { hdr := hdr, payBytes := pay, mpzLimbs := none }
      else (memLoadLimbs m mpD mpSize.toInt.natAbs).map fun limbs =>
        { hdr := hdr, payBytes := pay, mpzLimbs := some (mpD, limbs) }
  else if hdr.tag.toNat == lkTagArray then
    (m.loadBytes (p + 8#64) 8).bind fun lenBytes =>
      (m.loadBytes (p + 8#64) (16 + (scalarFromBytes i64 lenBytes).toNat * 8)).map fun pay =>
        { hdr := hdr, payBytes := pay, mpzLimbs := none }
  else none

/-- Canonical read-only view of all live (`m_rc ≠ 0`) `LkObj` nodes in `m : Mem 64`. -/
@[expose] def memLiveView (m : Mem 64) : LkPersistMap := fun p =>
  if p == 0#64 || isTaggedScalar p then none
  else
    (m.loadBytes p 8).bind fun hdrBytes =>
      let hdr := LeanObjHdr.fromBytes hdrBytes
      if hdr.rc == 0#32 then none else memLivePayload m p hdr

theorem memLiveView_twoZoneWf (m : Mem 64) : TwoZoneWf LkHeapMap.empty (memLiveView m) := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ h => by simp [LkHeapMap.empty] at h, fun p po hpo => ?_⟩
  unfold memLiveView at hpo
  by_cases hb : (p == 0#64 || isTaggedScalar p) = true
  · simp [hb] at hpo
  · have hbf := Bool.eq_false_iff.mpr hb
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbf; exact hbf

@[expose] def LiveNameAt (m : Mem 64) (p : BitVec 64) (nm : LkName) : Prop :=
  nm.Realizes LkHeapMap.empty (memLiveView m) p
@[expose] def LiveLpsAt (m : Mem 64) (p : BitVec 64) (lps : List LkName) : Prop :=
  LkListRealizes LkHeapMap.empty (memLiveView m)
    (LkName.Realizes LkHeapMap.empty (memLiveView m)) lps p
@[expose] def LiveLevelAt (m : Mem 64) (p : BitVec 64) (u : LkLevel) : Prop :=
  u.Realizes LkHeapMap.empty (memLiveView m) p
@[expose] def LiveLitAt (m : Mem 64) (p : BitVec 64) (l : LkLiteral) : Prop :=
  l.Realizes LkHeapMap.empty (memLiveView m) p
@[expose] def LiveExprAt (m : Mem 64) (p : BitVec 64) (e : LkExpr) : Prop :=
  e.Realizes LkHeapMap.empty (memLiveView m) p
@[expose] def LiveCInfoAt (m : Mem 64) (p : BitVec 64) (ci : LkConstInfo) : Prop :=
  ci.Realizes LkHeapMap.empty (memLiveView m) p
@[expose] def LiveDeclAt (m : Mem 64) (p : BitVec 64) (d : LkDecl) : Prop :=
  d.Realizes LkHeapMap.empty (memLiveView m) p
@[expose] def LiveNatAt (m : Mem 64) (p : BitVec 64) (n : Nat) : Prop :=
  LkNatTwoZone LkHeapMap.empty (memLiveView m) p n
@[expose] def LiveStrAt (m : Mem 64) (p : BitVec 64) (bs : List UInt8) : Prop :=
  LkStringRealizes LkHeapMap.empty (memLiveView m) p bs

/-- Concrete strictly-local `LkEnv` (`64` B, `upstream_env = 0#64`, clean-cache-compatible
bit-0 `quot_init` and low-2-bit slot state `state &&& 3#64 = 1#64`) in `Mem 64`. -/
@[expose] def LiveEnvAt (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  envPtr ≠ 0#64 ∧
  ∃ (entries cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32)
    (slots : List LkEnvEntryVal),
    UpCell64 m envPtr entries ∧ UpCell64 m (envPtr + 8#64) cap ∧
    UpCell64 m (envPtr + 16#64) len ∧ UpCell64 m (envPtr + 24#64) tomb ∧
    UpCell32 m (envPtr + 32#64) qi ∧ UpCell32 m (envPtr + 36#64) tl ∧
    UpCell64 m (envPtr + 40#64) ver ∧ UpCell64 m (envPtr + 48#64) 0#64 ∧
    UpCell64 m (envPtr + 56#64) upGen ∧
    ((qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ tl.toNat = lkenv.trustLevel ∧
    slots.length = cap.toNat ∧
    (cap ≠ 0#64 → entries ≠ 0#64 ∧
      ∀ (i : Nat) (hi : i < slots.length),
        let base := entries + BitVec.ofNat 64 (i * 32)
        UpCell64 m base slots[i].name ∧ UpCell64 m (base + 8#64) slots[i].hash ∧
        UpCell64 m (base + 16#64) slots[i].cinfo ∧ UpCell64 m (base + 24#64) slots[i].state) ∧
    (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameAt m ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoAt m ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
    (∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameAt m ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoAt m ent.cinfo ci)

/-- Concrete `LkLocalDecl` cons-chain mapped to `Spec.VLCtx` via `TrExprS`. -/
@[expose] def LiveVLCtxChainAt (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (m : Mem 64) : BitVec 64 → VLCtx → Prop
  | p, ⟨[]⟩ => p = 1#64
  | p, ⟨(fv?, .vlam ty') :: rest⟩ =>
    ∃ (dp np h idxp fidp unp typ : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE : LkExpr) (bi : LkBinderInfo),
      LkTwoZoneCtor LkHeapMap.empty (memLiveView m) p 0 [dp, np] (scalarToBytes i64 h) ∧
      LkTwoZoneCtor LkHeapMap.empty (memLiveView m) dp 0
        [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8] ∧
      LiveNatAt m idxp idx ∧ LiveNameAt m fidp fid ∧ LiveNameAt m unp un ∧
      LiveExprAt m typ tyE ∧ fv? = some fid ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧ LiveVLCtxChainAt env lkenv lps m np ⟨rest⟩
  | p, ⟨(fv?, .vlet ty' val') :: rest⟩ =>
    ∃ (dp np h idxp fidp unp typ valp : BitVec 64) (idx : Nat) (fid un : LkName)
      (tyE valE : LkExpr),
      LkTwoZoneCtor LkHeapMap.empty (memLiveView m) p 0 [dp, np] (scalarToBytes i64 h) ∧
      LkTwoZoneCtor LkHeapMap.empty (memLiveView m) dp 1 [idxp, fidp, unp, typ, valp] [] ∧
      LiveNatAt m idxp idx ∧ LiveNameAt m fidp fid ∧ LiveNameAt m unp un ∧
      LiveExprAt m typ tyE ∧ LiveExprAt m valp valE ∧ fv? = some fid ∧
      TrExprS env lkenv lps ⟨rest⟩ tyE ty' ∧ TrExprS env lkenv lps ⟨rest⟩ valE val' ∧
      LiveVLCtxChainAt env lkenv lps m np ⟨rest⟩

/-- Concrete `LkLocalCtx` (`24` B) denotation matching `TypeChecker/LocalCtx.lean`. -/
@[expose] def LiveVLCtxAt (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName)
    (m : Mem 64) (lctxPtr : BitVec 64) (Δ : VLCtx) : Prop :=
  lctxPtr ≠ 0#64 ∧
  ∃ head numIdx pool : BitVec 64,
    UpCell64 m lctxPtr head ∧ UpCell64 m (lctxPtr + 8#64) numIdx ∧
    UpCell64 m (lctxPtr + 16#64) pool ∧ LiveVLCtxChainAt env lkenv lps m head Δ

/-! ## 2. Functionality, `BVarRangeBounded`, & `Expr.Data` Faithfulness (`<= std3`) -/

theorem liveNameAt_func {m : Mem 64} {p : BitVec 64} {a b : LkName}
    (ha : LiveNameAt m p a) (hb : LiveNameAt m p b) : a = b :=
  lkName_realizes_det (memLiveView_twoZoneWf m) ha hb
theorem liveLpsAt_func {m : Mem 64} {p : BitVec 64} {a b : List LkName}
    (ha : LiveLpsAt m p a) (hb : LiveLpsAt m p b) : a = b :=
  lkListRealizes_det (R := LkName.Realizes LkHeapMap.empty (memLiveView m))
    (memLiveView_twoZoneWf m)
    (fun _ _ _ h1 h2 => lkName_realizes_det (memLiveView_twoZoneWf m) h1 h2) ha hb
theorem liveLevelAt_func {m : Mem 64} {p : BitVec 64} {a b : LkLevel}
    (ha : LiveLevelAt m p a) (hb : LiveLevelAt m p b) : a = b :=
  lkLevel_realizes_det (memLiveView_twoZoneWf m) ha hb
theorem liveLitAt_func {m : Mem 64} {p : BitVec 64} {a b : LkLiteral}
    (ha : LiveLitAt m p a) (hb : LiveLitAt m p b) : a = b :=
  lkLiteral_realizes_det (memLiveView_twoZoneWf m) ha hb
theorem liveExprAt_func {m : Mem 64} {p : BitVec 64} {a b : LkExpr}
    (ha : LiveExprAt m p a) (hb : LiveExprAt m p b) : a = b :=
  lkExpr_realizes_det (memLiveView_twoZoneWf m) ha hb
theorem liveCInfoAt_func {m : Mem 64} {p : BitVec 64} {a b : LkConstInfo}
    (ha : LiveCInfoAt m p a) (hb : LiveCInfoAt m p b) : a = b :=
  lkConstInfo_realizes_det (memLiveView_twoZoneWf m) ha hb
theorem liveDeclAt_func {m : Mem 64} {p : BitVec 64} {a b : LkDecl}
    (ha : LiveDeclAt m p a) (hb : LiveDeclAt m p b) : a = b :=
  lkDecl_realizes_det (memLiveView_twoZoneWf m) ha hb
theorem liveNatAt_func {m : Mem 64} {p : BitVec 64} {a b : Nat}
    (ha : LiveNatAt m p a) (hb : LiveNatAt m p b) : a = b :=
  lkNatTwoZone_det (memLiveView_twoZoneWf m) ha hb
theorem liveStrAt_func {m : Mem 64} {p : BitVec 64} {a b : List UInt8}
    (ha : LiveStrAt m p a) (hb : LiveStrAt m p b) : a = b :=
  lkStringRealizes_det (memLiveView_twoZoneWf m) ha hb

theorem liveEnvAt_func {m : Mem 64} {envPtr : BitVec 64} {e1 e2 : LkEnv}
    (h1 : LiveEnvAt m envPtr e1) (h2 : LiveEnvAt m envPtr e2) :
    e1.quotInit = e2.quotInit ∧ e1.trustLevel = e2.trustLevel ∧
    ∀ nm, e1.find? nm = e2.find? nm := by
  rcases h1 with ⟨_, ent1, cap1, _, _, _, _, qi1, tl1, s1,
    he1, hcap1, _, _, hqi1, htl1, _, _, _, hq1, ht1, hsl1, harr1, hsnd1, hcmp1⟩
  rcases h2 with ⟨_, ent2, cap2, _, _, _, _, qi2, tl2, s2,
    he2, hcap2, _, _, hqi2, htl2, _, _, _, hq2, ht2, hsl2, harr2, hsnd2, hcmp2⟩
  have := upCell32_det hqi1 hqi2; subst this
  have := upCell32_det htl1 htl2; subst this
  have := upCell64_det hcap1 hcap2; subst this
  have := upCell64_det he1 he2; subst this
  have hsEq : s1 = s2 := by
    by_cases hcz : cap1 = 0#64
    · have h0 : cap1.toNat = 0 := by rw [hcz]; rfl
      rw [List.eq_nil_of_length_eq_zero (hsl1.trans h0),
        List.eq_nil_of_length_eq_zero (hsl2.trans h0)]
    · obtain ⟨_, hg1⟩ := harr1 hcz; obtain ⟨_, hg2⟩ := harr2 hcz
      apply List.ext_getElem (hsl1.trans hsl2.symm)
      intro i hi1 hi2
      have g1 := hg1 i hi1; have g2 := hg2 i hi2
      cases hs1i : s1[i] with | mk n1 h1 c1 st1 =>
      cases hs2i : s2[i] with | mk n2 h2 c2 st2 =>
      rw [hs1i] at g1; rw [hs2i] at g2; dsimp only at g1 g2
      rw [upCell64_det g1.1 g2.1, upCell64_det g1.2.1 g2.2.1,
        upCell64_det g1.2.2.1 g2.2.2.1, upCell64_det g1.2.2.2 g2.2.2.2]
  subst hsEq
  refine ⟨hq1.symm.trans hq2, ht1.symm.trans ht2, fun nm => ?_⟩
  cases hf1 : e1.find? nm with
  | some ci1 =>
    obtain ⟨ent, hmem, hst, hnm, _, hci⟩ := hcmp1 nm ci1 hf1
    obtain ⟨nm2, ci2, hnm2, _, hci2, _, hf2⟩ := hsnd2 ent hmem hst
    rw [← liveNameAt_func hnm hnm2, ← liveCInfoAt_func hci hci2] at hf2; exact hf2.symm
  | none =>
    cases hf2 : e2.find? nm with
    | none => rfl
    | some ci2 =>
      obtain ⟨ent, hmem, hst, hnm, _, _⟩ := hcmp2 nm ci2 hf2
      obtain ⟨nm1, _, hnm1, _, _, _, hf1'⟩ := hsnd1 ent hmem hst
      rw [← liveNameAt_func hnm hnm1, hf1] at hf1'; cases hf1'

theorem liveExprAt_bvarBounded {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprAt m p e) : e.BVarRangeBounded := by
  induction e generalizing p with
  | bvar _ => exact h.choose_spec.2.2
  | fvar _ | mvar _ | lit _ => trivial
  | sort _ => exact h.choose_spec.2.2
  | const _ _ => rcases h with ⟨_, _, _, _, _, hb⟩; exact hb
  | app _ _ ihf iha => rcases h with ⟨_, _, _, hf, ha⟩; exact ⟨ihf hf, iha ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    rcases h with ⟨_, _, _, _, _, ht, hb⟩; exact ⟨iht ht, ihb hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    rcases h with ⟨_, _, _, _, _, _, ht, hv, hb⟩; exact ⟨iht ht, ihv hv, ihb hb⟩
  | mdata _ _ ihe => rcases h with ⟨_, _, _, _, he⟩; exact ihe he
  | proj _ _ _ ihe => rcases h with ⟨_, _, _, _, _, _, he⟩; exact ihe he

private theorem sb64_len (v : BitVec 64) : (scalarToBytes i64 v).length = 8 :=
  scalarToBytes_length i64 v
private theorem memLivePayload_hdr {m : Mem 64} {p : BitVec 64} {hdr : LeanObjHdr}
    {po : LkPersistObj} (h : memLivePayload m p hdr = some po) : po.hdr = hdr := by
  unfold memLivePayload at h
  split at h
  · split at h
    · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, rfl⟩; rfl
    · cases h
  · split at h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      rcases h with ⟨_, _, _, _, rfl⟩; rfl
    · split at h
      · simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨_, _, h1⟩
        split at h1
        · cases h1; rfl
        · simp only [Option.map_eq_some_iff] at h1; rcases h1 with ⟨_, _, rfl⟩; rfl
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          rcases h with ⟨_, _, _, _, rfl⟩; rfl
        · cases h
private theorem list_mapM_id_eq_some_iff {α : Type} :
    ∀ {xs : List (Option α)} {ys : List α},
      xs.mapM (m := Option) id = some ys ↔ xs = ys.map some
  | [], [] => by simp
  | [], _ :: _ => by simp
  | ox :: xs, [] =>
    ⟨fun h => by
      simp only [List.mapM_cons, id_eq, Option.bind_eq_bind] at h
      cases ox with
      | none => simp at h
      | some _ =>
        simp only [Option.bind_some] at h
        cases hm : xs.mapM (m := Option) id <;> simp [hm] at h,
     fun h => by cases h⟩
  | ox :: xs, y :: ys => by
    simp only [List.mapM_cons, id_eq, Option.bind_eq_bind, List.map_cons, List.cons.injEq]
    cases ox with
    | none => simp
    | some x =>
      simp only [Option.bind_some]
      cases hm : xs.mapM (m := Option) id with
      | none =>
        simp only [Option.bind_none, reduceCtorEq, false_iff, not_and]
        intro _ hxs; have := list_mapM_id_eq_some_iff.mpr hxs; rw [hm] at this; cases this
      | some zs =>
        have hih := list_mapM_id_eq_some_iff (xs := xs) (ys := ys)
        refine ⟨fun heq => ?_, fun ⟨hx, hxs⟩ => ?_⟩
        · simp only [Option.bind_some] at heq
          injection heq with h1; injection h1 with hx hzs
          exact ⟨congrArg some hx, hih.mp (hzs ▸ hm)⟩
        · injection hx with hx; subst hx; rw [hih.mpr hxs] at hm; cases hm; rfl
private theorem loadBytes_subslice {m : Mem 64} {a : BitVec 64} {n off k : Nat} {bs : List UInt8}
    (hload : m.loadBytes a n = some bs) (hbound : off + k ≤ n) :
    m.loadBytes (a + BitVec.ofNat 64 off) k = some ((bs.drop off).take k) := by
  rw [mem_loadBytes_def, list_mapM_id_eq_some_iff] at hload ⊢
  have hlen : bs.length = n := by have := congrArg List.length hload; simpa using this.symm
  apply List.ext_getElem (by simp; omega)
  intro i hi1 _; simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  have hget := congrArg (fun l => l[off + i]?) hload
  simp only [List.getElem?_map, List.getElem?_range (by omega : off + i < n), Option.map_some,
    List.getElem?_eq_getElem (by omega : off + i < bs.length), Option.some.injEq] at hget
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hget
private theorem flatMap_i64_length (xs : List (BitVec 64)) :
    (xs.flatMap (scalarToBytes i64)).length = xs.length * 8 := by
  induction xs with | nil => rfl | cons _ _ ih => simp [sb64_len, ih]; omega
private theorem liveExprAt_ctor_data {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprAt m p e) :
    ∃ (tag : Nat) (objs : List (BitVec 64)) (tail : List UInt8), tag ≤ lkMaxCtorTag ∧
      LkTwoZoneCtor LkHeapMap.empty (memLiveView m) p tag objs
        (scalarToBytes i64 e.data ++ tail) := by
  cases e with
  | bvar _ => rcases h with ⟨a, hc, _, _⟩; exact ⟨0, [a], [], by decide, by simpa using hc⟩
  | fvar _ => rcases h with ⟨a, hc, _⟩; exact ⟨1, [a], [], by decide, by simpa using hc⟩
  | mvar _ => rcases h with ⟨a, hc, _⟩; exact ⟨2, [a], [], by decide, by simpa using hc⟩
  | sort _ => rcases h with ⟨a, hc, _, _⟩; exact ⟨3, [a], [], by decide, by simpa using hc⟩
  | const _ _ =>
    rcases h with ⟨a, b, hc, _, _, _⟩; exact ⟨4, [a, b], [], by decide, by simpa using hc⟩
  | app _ _ => rcases h with ⟨a, b, hc, _, _⟩; exact ⟨5, [a, b], [], by decide, by simpa using hc⟩
  | lam _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _, _, _⟩
    exact ⟨6, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, hc⟩
  | forallE _ _ _ bi =>
    rcases h with ⟨a, b, c, hc, _, _, _⟩
    exact ⟨7, [a, b, c], [bi.toU8.toNat.toUInt8], by decide, hc⟩
  | letE _ _ _ _ nd =>
    rcases h with ⟨a, b, c, d, hc, _, _, _, _⟩
    exact ⟨8, [a, b, c, d], [if nd then 1 else 0], by decide, hc⟩
  | lit _ => rcases h with ⟨a, hc, _⟩; exact ⟨9, [a], [], by decide, by simpa using hc⟩
  | mdata _ _ =>
    rcases h with ⟨a, b, hc, _, _⟩; exact ⟨10, [a, b], [], by decide, by simpa using hc⟩
  | proj _ _ _ =>
    rcases h with ⟨a, b, c, hc, _, _, _⟩; exact ⟨11, [a, b, c], [], by decide, by simpa using hc⟩
/-- Exact `CValHeapFaithful.expr_data_faithful` discharge for `LiveExprAt`! -/
theorem liveExprAt_data_eq {m : Mem 64} {p : BitVec 64} {e : LkExpr}
    {hdr : LeanObjHdr} {d : BitVec 64} {R : Mem 64 → Prop}
    (he : LiveExprAt m p e)
    (hm : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m) : d = e.data := by
  obtain ⟨tag, objs, tail, htagLe, hp0, hns, hleft | ⟨po, hpo, hptag, hpoth, pad, hpay⟩⟩ :=
    liveExprAt_ctor_data he
  · rcases hleft with ⟨_, h0, _⟩; simp [LkHeapMap.empty] at h0
  have hlH : m.loadBytes p 8 = some (scalarToBytes i64 hdr.toWord) := by
    have h8 := sb64_len hdr.toWord
    have hmH : (Eq ((scalarToBytes i64 hdr.toWord).At p) ⋆
        (cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R)) m :=
      sep_cast hm (by rw [sep_assoc]; rfl)
    have hl := loadBytes_sep_At (by omega : (scalarToBytes i64 hdr.toWord).length ≤ 2 ^ 64) hmH
    rwa [h8] at hl
  have hbn : (p == 0#64 || isTaggedScalar p) = false := by
    simp [beq_eq_false_iff_ne.mpr hp0, hns]
  have hfrom : LeanObjHdr.fromBytes (scalarToBytes i64 hdr.toWord) = hdr := by
    unfold LeanObjHdr.fromBytes; rw [scalarFromBytes_toBytes i64 rfl, LeanObjHdr.fromWord_toWord]
  unfold memLiveView at hpo
  simp only [hbn, Bool.false_eq_true, ↓reduceIte, hlH, Option.bind_some, hfrom] at hpo
  split at hpo
  · cases hpo
  · have hhdr := memLivePayload_hdr hpo
    have htagLe' : hdr.tag.toNat ≤ lkMaxCtorTag := by rw [← hhdr, hptag]; exact htagLe
    unfold memLivePayload at hpo; simp only [htagLe', ↓reduceIte] at hpo
    split at hpo
    · simp only [Option.map_eq_some_iff] at hpo
      rcases hpo with ⟨pay, hlp, rfl⟩; dsimp only at hpoth hpay
      have hlenPay : pay.length = hdr.csSz.toNat - 8 := by
        rw [mem_loadBytes_def, list_mapM_id_eq_some_iff] at hlp
        have := congrArg List.length hlp; simpa using this.symm
      have hbound : objs.length * 8 + 8 ≤ hdr.csSz.toNat - 8 := by
        have hfm := flatMap_i64_length objs
        rw [← hlenPay, hpay]; simp only [List.length_append, sb64_len]; omega
      have hsub := loadBytes_subslice hlp hbound
      have hslice : (pay.drop (objs.length * 8)).take 8 = scalarToBytes i64 e.data := by
        rw [hpay, List.append_assoc, List.append_assoc,
          List.drop_left' (flatMap_i64_length objs), List.take_left' (sb64_len e.data)]
      rw [hslice] at hsub
      have hoff : p + 8#64 + (hdr.other.setWidth 64 <<< 3) =
          p + 8#64 + BitVec.ofNat 64 (objs.length * 8) := by
        congr 1; apply BitVec.eq_of_toNat_eq; have hlt := hdr.other.isLt
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 64), Nat.shiftLeft_eq,
          show 2 ^ 3 = 8 from rfl, hpoth, Nat.mod_eq_of_lt (by omega)]
      have hlD : m.loadBytes (p + 8#64 + BitVec.ofNat 64 (objs.length * 8)) 8 =
          some (scalarToBytes i64 d) := by
        have h8 := sb64_len d
        have hmD0 : (cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆
            (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R)) m := by
          rw [sep_comm (LeanObjHdr.bytesRep.atPtr p hdr), sep_assoc] at hm; exact hm
        rw [hoff] at hmD0
        have hl := loadBytes_sep_At (by omega : (scalarToBytes i64 d).length ≤ 2 ^ 64) hmD0
        rwa [h8] at hl
      have hinv := congrArg (scalarFromBytes i64) (Option.some.inj (hlD.symm.trans hsub))
      rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at hinv
    · cases hpo
/-! ## 3. Monotonic Live-Heap Preservation (`LiveMemLeOn`, `m ⊆_live m'`) -/
@[expose] def LiveMemLeOn (S : BitVec 64 → Prop) (m m' : Mem 64) : Prop :=
  ∀ p po, S p → memLiveView m p = some po →
    ∃ po', memLiveView m' p = some po' ∧
      po'.hdr.tag = po.hdr.tag ∧ po'.hdr.other = po.hdr.other ∧
      po'.payBytes = po.payBytes ∧ po'.mpzLimbs = po.mpzLimbs
abbrev LiveMemLe (m m' : Mem 64) : Prop := LiveMemLeOn (fun _ => True) m m'
scoped infix:50 " ⊆_live " => LiveMemLe
theorem LiveMemLeOn.refl (S : BitVec 64 → Prop) (m : Mem 64) : LiveMemLeOn S m m :=
  fun _ po _ h => ⟨po, h, rfl, rfl, rfl, rfl⟩
theorem LiveMemLeOn.trans {S : BitVec 64 → Prop} {m1 m2 m3 : Mem 64}
    (h12 : LiveMemLeOn S m1 m2) (h23 : LiveMemLeOn S m2 m3) : LiveMemLeOn S m1 m3 := by
  intro p po hS h1
  obtain ⟨po2, h2, ht2, ho2, hp2, hm2⟩ := h12 p po hS h1
  obtain ⟨po3, h3, ht3, ho3, hp3, hm3⟩ := h23 p po2 hS h2
  exact ⟨po3, h3, ht3.trans ht2, ho3.trans ho2, hp3.trans hp2, hm3.trans hm2⟩
theorem LiveMemLeOn.anti {S S' : BitVec 64 → Prop} {m m' : Mem 64}
    (hsub : ∀ p, S' p → S p) (h : LiveMemLeOn S m m') : LiveMemLeOn S' m m' :=
  fun p po hS' => h p po (hsub p hS')
theorem LiveMemLe.refl (m : Mem 64) : m ⊆_live m := LiveMemLeOn.refl _ m
theorem LiveMemLe.trans {m1 m2 m3 : Mem 64} (h12 : m1 ⊆_live m2) (h23 : m2 ⊆_live m3) :
    m1 ⊆_live m3 := LiveMemLeOn.trans h12 h23
private theorem loadBytes_of_subMem {m m' : Mem 64}
    (hsub : ∀ a b, m.get? a = some b → m'.get? a = some b)
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (h : m.loadBytes a n = some bs) : m'.loadBytes a n = some bs := by
  rw [mem_loadBytes_def, list_mapM_id_eq_some_iff] at h ⊢
  have hlen : bs.length = n := by have := congrArg List.length h; simpa using this.symm
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 _; simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range]
  have hget := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_range hi1, Option.map_some,
    List.getElem?_eq_getElem (by omega : i < bs.length), Option.some.injEq] at hget
  exact hsub _ _ hget
private theorem memLoadLimbs_of_subMem {m m' : Mem 64}
    (hsub : ∀ a b, m.get? a = some b → m'.get? a = some b)
    {mpD : BitVec 64} {k : Nat} {limbs : List (BitVec 64)}
    (h : memLoadLimbs m mpD k = some limbs) : memLoadLimbs m' mpD k = some limbs := by
  induction k generalizing mpD limbs with
  | zero => exact h
  | succ k ih =>
    unfold memLoadLimbs at h ⊢
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨wb, h1, rest, h2, rfl⟩; rw [loadBytes_of_subMem hsub h1]; simp [ih h2]
private theorem memLivePayload_mono {m m' : Mem 64}
    (hsub : ∀ a b, m.get? a = some b → m'.get? a = some b)
    {p : BitVec 64} {hdr hdr' : LeanObjHdr} {po : LkPersistObj}
    (hcs : hdr'.csSz = hdr.csSz) (htag : hdr'.tag = hdr.tag)
    (h : memLivePayload m p hdr = some po) :
    memLivePayload m' p hdr' = some { po with hdr := hdr' } := by
  unfold memLivePayload at h ⊢; rw [htag, hcs]
  by_cases h1 : hdr.tag.toNat ≤ lkMaxCtorTag
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases hcs8 : 8 ≤ hdr.csSz.toNat
    · simp only [hcs8, ↓reduceIte, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨pay, hl, rfl⟩; exact ⟨pay, loadBytes_of_subMem hsub hl, rfl⟩
    · simp [hcs8] at h
  simp only [h1, ↓reduceIte] at h ⊢
  by_cases h2 : hdr.tag.toNat == lkTagString
  · simp only [h2, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨szb, ha, pay, hb, rfl⟩
    exact ⟨szb, loadBytes_of_subMem hsub ha, pay, loadBytes_of_subMem hsub hb, rfl⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h3 : hdr.tag.toNat == lkTagMpz
  · simp only [h3, ↓reduceIte, Option.bind_eq_some_iff] at h ⊢
    rcases h with ⟨pay, ha, hb⟩; refine ⟨pay, loadBytes_of_subMem hsub ha, ?_⟩
    by_cases hm0 : scalarFromBytes i64 (pay.drop 8) == 0#64
    · simp only [hm0, ↓reduceIte, Option.some.injEq] at hb ⊢; subst hb; rfl
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hb ⊢
      rcases hb with ⟨ls, hl, rfl⟩; exact ⟨ls, memLoadLimbs_of_subMem hsub hl, rfl⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at h ⊢
  by_cases h4 : hdr.tag.toNat == lkTagArray
  · simp only [h4, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    rcases h with ⟨lb, ha, pay, hb, rfl⟩
    exact ⟨lb, loadBytes_of_subMem hsub ha, pay, loadBytes_of_subMem hsub hb, rfl⟩
  · simp [h4] at h
/-- Pure byte-map extension (`∀ a b, m.get? a = some b → m'.get? a = some b`, e.g., fresh heap
allocation) unconditionally implies `m ⊆_live m'`! -/
theorem LiveMemLe.of_subMem {m m' : Mem 64}
    (hsub : ∀ a b, m.get? a = some b → m'.get? a = some b) : m ⊆_live m' := by
  intro p po _ hpo; refine ⟨po, ?_, rfl, rfl, rfl, rfl⟩
  unfold memLiveView at hpo ⊢
  by_cases hb : (p == 0#64 || isTaggedScalar p) = true
  · simp [hb] at hpo
  rw [ite_eq_right hb] at hpo ⊢; simp only [Option.bind_eq_some_iff] at hpo ⊢
  rcases hpo with ⟨hdrBytes, h1, h2⟩; refine ⟨hdrBytes, loadBytes_of_subMem hsub h1, ?_⟩
  by_cases hrc : (LeanObjHdr.fromBytes hdrBytes).rc == 0#32
  · simp [hrc] at h2
  · rw [ite_eq_right hrc] at h2 ⊢
    have hm := memLivePayload_mono hsub rfl rfl h2; have hhdr := memLivePayload_hdr h2
    rcases po with ⟨ph, pb, pl⟩; dsimp only at hhdr hm; subst hhdr; exact hm
private theorem subMem_of_sep_eq_u {mSub m : Mem 64} {F : Mem 64 → Prop}
    (hm : (Eq mSub ⋆ F) m) : ∀ a b, mSub.get? a = some b → m.get? a = some b := by
  obtain ⟨_, m2, hu, hd, rfl, _⟩ := sep_iff.mp hm
  intro a b hab; rw [Std.ExtHashMap.get?_eq_getElem?] at hab ⊢
  have hmem : a ∈ mSub := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hab])
  have hnot : a ∉ m2 := fun h2 =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd a)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem, h2⟩)
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    Std.ExtHashMap.getElem?_eq_none hnot, Option.none_or, hab]
/-- In-place RC update (`lk_inc` / non-freeing `lk_dec` on live `q`, keeping `rc' ≠ 0`, `csSz`,
`other`, `tag`) preserves `LiveMemLeOn S m m'`! -/
theorem LiveMemLeOn.of_rc_update {q : BitVec 64} {hdr hdr' : LeanObjHdr} {mRest m m' : Mem 64}
    (hm' : (LeanObjHdr.bytesRep.atPtr q hdr' ⋆ Eq mRest) m')
    (hrc' : hdr'.rc ≠ 0#32) (hcs : hdr'.csSz = hdr.csSz)
    (hoth : hdr'.other = hdr.other) (htag : hdr'.tag = hdr.tag)
    {S : BitVec 64 → Prop}
    (hRestOther : ∀ p po, S p → p ≠ q → memLiveView m p = some po → memLiveView mRest p = some po)
    (hRestQPay : ∀ po, S q → memLiveView m q = some po → memLivePayload mRest q hdr = some po) :
    LiveMemLeOn S m m' := by
  have hm'R : (Eq mRest ⋆ LeanObjHdr.bytesRep.atPtr q hdr') m' := by rwa [sep_comm] at hm'
  have hsub := subMem_of_sep_eq_u hm'R; intro p po hS hpo
  by_cases hpq : p = q
  · subst hpq
    have hqH' : m'.loadBytes p 8 = some (scalarToBytes i64 hdr'.toWord) := by
      have h8 := sb64_len hdr'.toWord
      have hl := loadBytes_sep_At (by omega : (scalarToBytes i64 hdr'.toWord).length ≤ 2 ^ 64) hm'
      rwa [h8] at hl
    have hfrom' : LeanObjHdr.fromBytes (scalarToBytes i64 hdr'.toWord) = hdr' := by
      unfold LeanObjHdr.fromBytes; rw [scalarFromBytes_toBytes i64 rfl, LeanObjHdr.fromWord_toWord]
    have hqPay := hRestQPay po hS hpo; have hhdr : po.hdr = hdr := memLivePayload_hdr hqPay
    have hqPay' := memLivePayload_mono hsub hcs htag hqPay
    unfold memLiveView at hpo
    by_cases hb : (p == 0#64 || isTaggedScalar p) = true
    · simp [hb] at hpo
    refine ⟨{ po with hdr := hdr' }, ?_, by rw [hhdr, htag], by rw [hhdr, hoth], rfl, rfl⟩
    unfold memLiveView
    simp only [hb, ↓reduceIte, hqH', Option.bind_some, hfrom',
      beq_eq_false_iff_ne.mpr hrc', Bool.false_eq_true, hqPay']
  · exact (LiveMemLe.of_subMem hsub) p po trivial (hRestOther p po hS hpq hpo)

/-! ### Value Preservation under `m ⊆_live m'` for All Denotations -/

private theorem twoZoneCtor_pmono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor LkHeapMap.empty (memLiveView m) p tag objs sc) :
    LkTwoZoneCtor LkHeapMap.empty (memLiveView m') p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨_, h0, _⟩ | ⟨po, hpo, ht, ho, pad, hpay⟩⟩
  · simp [LkHeapMap.empty] at h0
  · obtain ⟨po', hpo', ht', ho', hp', _⟩ := hm p po trivial hpo
    exact ⟨hp0, hns, Or.inr ⟨po', hpo', by rw [ht', ht], by rw [ho', ho], pad, hp'.trans hpay⟩⟩
theorem liveStrAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrAt m p bs) : LiveStrAt m' p bs := by
  rcases h with ⟨hp0, hns, hlt, ⟨_, _, _, _, h0, _⟩ | ⟨po, c, u, pad, hpo, ht, hpay⟩⟩
  · simp [LkHeapMap.empty] at h0
  · obtain ⟨po', hpo', ht', _, hp', _⟩ := hm p po trivial hpo
    exact ⟨hp0, hns, hlt, Or.inr ⟨po', c, u, pad, hpo', by rw [ht', ht], hp'.trans hpay⟩⟩
theorem liveNatAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {n : Nat}
    (h : LiveNatAt m p n) : LiveNatAt m' p n := by
  rcases h with (hs | ⟨_, _, _, _, _, _, _, h0, _⟩) |
      ⟨hgt, hp0, hns, po, hpo, ht, ma, ms, md, ls, pad, hmd, hpos, hlt, hms, htop, hv, hml, hpay⟩
  · exact Or.inl (Or.inl hs)
  · simp [LkHeapMap.empty] at h0
  · obtain ⟨po', hpo', ht', _, hp', hml'⟩ := hm p po trivial hpo
    exact Or.inr ⟨hgt, hp0, hns, po', hpo', by rw [ht', ht], ma, ms, md, ls, pad,
      hmd, hpos, hlt, hms, htop, hv, hml'.trans hml, hp'.trans hpay⟩
private theorem intTwoZone_pmono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {z : Int}
    (h : LkIntTwoZone LkHeapMap.empty (memLiveView m) p z) :
    LkIntTwoZone LkHeapMap.empty (memLiveView m') p z := by
  rcases h with hs | ⟨hbig, hp0, hns, ⟨_, _, _, _, _, _, h0, _⟩ |
      ⟨po, ma, ms, md, ls, pad, hpo, ht, hmd, hpos, hlt, hms, htop, hv, hml, hpay⟩⟩
  · exact Or.inl hs
  · simp [LkHeapMap.empty] at h0
  · obtain ⟨po', hpo', ht', _, hp', hml'⟩ := hm p po trivial hpo
    exact Or.inr ⟨hbig, hp0, hns, Or.inr ⟨po', ma, ms, md, ls, pad, hpo', by rw [ht', ht],
      hmd, hpos, hlt, hms, htop, hv, hml'.trans hml, hp'.trans hpay⟩⟩
private theorem arrayPtrs_pmono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64}
    {elems : List (BitVec 64)} (h : LkArrayPtrs LkHeapMap.empty (memLiveView m) elems p) :
    LkArrayPtrs LkHeapMap.empty (memLiveView m') elems p := by
  rcases h with ⟨hp0, hns, ⟨_, _, h0, _⟩ | ⟨po, c, pad, hpo, ht, hlt, hpay⟩⟩
  · simp [LkHeapMap.empty] at h0
  · obtain ⟨po', hpo', ht', _, hp', _⟩ := hm p po trivial hpo
    exact ⟨hp0, hns, Or.inr ⟨po', c, pad, hpo', by rw [ht', ht], hlt, hp'.trans hpay⟩⟩
private theorem listRealizes_pmono {α : Type} {m m' : Mem 64} (hm : m ⊆_live m')
    {R R' : α → BitVec 64 → Prop} (hR : ∀ a p, R a p → R' a p) {xs : List α} {p : BitVec 64}
    (h : LkListRealizes LkHeapMap.empty (memLiveView m) R xs p) :
    LkListRealizes LkHeapMap.empty (memLiveView m') R' xs p := by
  induction xs generalizing p with
  | nil => exact h
  | cons a _ ih =>
    rcases h with ⟨hp, tp, hc, ha, hxs⟩; exact ⟨hp, tp, twoZoneCtor_pmono hm hc, hR a hp ha, ih hxs⟩
theorem liveNameAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {nm : LkName}
    (h : LiveNameAt m p nm) : LiveNameAt m' p nm := by
  induction nm generalizing p with
  | anonymous => exact h
  | str _ _ ih =>
    rcases h with ⟨a, b, hc, hp, hs⟩
    exact ⟨a, b, twoZoneCtor_pmono hm hc, ih hp, liveStrAt_mono hm hs⟩
  | num _ _ ih =>
    rcases h with ⟨a, b, hc, hp, hn⟩
    exact ⟨a, b, twoZoneCtor_pmono hm hc, ih hp, liveNatAt_mono hm hn⟩
theorem liveLpsAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsAt m p lps) : LiveLpsAt m' p lps :=
  listRealizes_pmono hm (fun _ _ => liveNameAt_mono hm) h
theorem liveLevelAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelAt m p u) : LiveLevelAt m' p u := by
  induction u generalizing p with
  | zero => exact h
  | succ _ ih => rcases h with ⟨up, hc, hu⟩; exact ⟨up, twoZoneCtor_pmono hm hc, ih hu⟩
  | max _ _ ihu ihv | imax _ _ ihu ihv =>
    rcases h with ⟨up, vp, hc, hu, hv⟩; exact ⟨up, vp, twoZoneCtor_pmono hm hc, ihu hu, ihv hv⟩
  | param _ | mvar _ =>
    rcases h with ⟨np, hc, hn⟩; exact ⟨np, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn⟩
theorem liveLitAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {l : LkLiteral}
    (h : LiveLitAt m p l) : LiveLitAt m' p l := by
  cases l with
  | natVal _ => rcases h with ⟨a, hc, hn⟩; exact ⟨a, twoZoneCtor_pmono hm hc, liveNatAt_mono hm hn⟩
  | strVal _ => rcases h with ⟨a, hc, hs⟩; exact ⟨a, twoZoneCtor_pmono hm hc, liveStrAt_mono hm hs⟩
private theorem substringRaw_pmono {m m' : Mem 64} (hm : m ⊆_live m')
    {s : LkSubstringRaw} {p : BitVec 64} (h : s.Realizes LkHeapMap.empty (memLiveView m) p) :
    s.Realizes LkHeapMap.empty (memLiveView m') p := by
  rcases s with ⟨_, _, _⟩; rcases h with ⟨sp, bp, ep, hc, hs, hb, he⟩
  exact ⟨sp, bp, ep, twoZoneCtor_pmono hm hc, liveStrAt_mono hm hs,
    liveNatAt_mono hm hb, liveNatAt_mono hm he⟩
private theorem sourceInfo_pmono {m m' : Mem 64} (hm : m ⊆_live m')
    {si : LkSourceInfo} {p : BitVec 64} (h : si.Realizes LkHeapMap.empty (memLiveView m) p) :
    si.Realizes LkHeapMap.empty (memLiveView m') p := by
  cases si with
  | original _ _ _ _ =>
    rcases h with ⟨lp, pp, tp, ep, hc, h1, h2, h3, h4⟩
    exact ⟨lp, pp, tp, ep, twoZoneCtor_pmono hm hc, substringRaw_pmono hm h1,
      liveNatAt_mono hm h2, substringRaw_pmono hm h3, liveNatAt_mono hm h4⟩
  | synthetic _ _ _ =>
    rcases h with ⟨pp, ep, hc, h1, h2⟩
    exact ⟨pp, ep, twoZoneCtor_pmono hm hc, liveNatAt_mono hm h1, liveNatAt_mono hm h2⟩
  | none => exact h
private theorem syntaxPreresolved_pmono {m m' : Mem 64} (hm : m ⊆_live m')
    {pr : LkSyntaxPreresolved} {p : BitVec 64}
    (h : pr.Realizes LkHeapMap.empty (memLiveView m) p) :
    pr.Realizes LkHeapMap.empty (memLiveView m') p := by
  cases pr with
  | «namespace» _ =>
    rcases h with ⟨np, hc, hn⟩; exact ⟨np, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn⟩
  | decl _ _ =>
    rcases h with ⟨np, fp, hc, hn, hf⟩
    exact ⟨np, fp, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn,
      listRealizes_pmono hm (fun _ _ => liveStrAt_mono hm) hf⟩
mutual
private theorem syntax_pmono {m m' : Mem 64} (hm : m ⊆_live m') :
    ∀ {s : LkSyntax} {p : BitVec 64},
      s.Realizes LkHeapMap.empty (memLiveView m) p → s.Realizes LkHeapMap.empty (memLiveView m') p
  | .missing, _, h => h
  | .node _ _ _, _, ⟨ip, kp, ap, es, hc, hi, hk, ha, hl⟩ =>
    ⟨ip, kp, ap, es, twoZoneCtor_pmono hm hc, sourceInfo_pmono hm hi,
      liveNameAt_mono hm hk, arrayPtrs_pmono hm ha, syntaxList_pmono hm hl⟩
  | .atom _ _, _, ⟨ip, vp, hc, hi, hv⟩ =>
    ⟨ip, vp, twoZoneCtor_pmono hm hc, sourceInfo_pmono hm hi, liveStrAt_mono hm hv⟩
  | .ident _ _ _ _, _, ⟨ip, rp, vp, pp, hc, hi, hr, hv, hp⟩ =>
    ⟨ip, rp, vp, pp, twoZoneCtor_pmono hm hc, sourceInfo_pmono hm hi, substringRaw_pmono hm hr,
      liveNameAt_mono hm hv, listRealizes_pmono hm (fun _ _ => syntaxPreresolved_pmono hm) hp⟩
private theorem syntaxList_pmono {m m' : Mem 64} (hm : m ⊆_live m') :
    ∀ {xs : List LkSyntax} {ps : List (BitVec 64)},
      LkSyntax.RealizesList LkHeapMap.empty (memLiveView m) xs ps →
      LkSyntax.RealizesList LkHeapMap.empty (memLiveView m') xs ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨syntax_pmono hm h1, syntaxList_pmono hm h2⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h
end
theorem liveExprAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {e : LkExpr}
    (h : LiveExprAt m p e) : LiveExprAt m' p e := by
  induction e generalizing p with
  | bvar _ =>
    rcases h with ⟨i, hc, hi, hb⟩; exact ⟨i, twoZoneCtor_pmono hm hc, liveNatAt_mono hm hi, hb⟩
  | fvar _ | mvar _ =>
    rcases h with ⟨n, hc, hn⟩; exact ⟨n, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn⟩
  | sort _ =>
    rcases h with ⟨u, hc, hu, hb⟩; exact ⟨u, twoZoneCtor_pmono hm hc, liveLevelAt_mono hm hu, hb⟩
  | const _ _ =>
    rcases h with ⟨n, u, hc, hn, hu, hb⟩
    exact ⟨n, u, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn,
      listRealizes_pmono hm (fun _ _ => liveLevelAt_mono hm) hu, hb⟩
  | app _ _ ihf iha =>
    rcases h with ⟨f, a, hc, hf, ha⟩; exact ⟨f, a, twoZoneCtor_pmono hm hc, ihf hf, iha ha⟩
  | lam _ _ _ _ iht ihb | forallE _ _ _ _ iht ihb =>
    rcases h with ⟨n, t, b, hc, hn, ht, hb⟩
    exact ⟨n, t, b, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn, iht ht, ihb hb⟩
  | letE _ _ _ _ _ iht ihv ihb =>
    rcases h with ⟨n, t, v, b, hc, hn, ht, hv, hb⟩
    exact ⟨n, t, v, b, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn, iht ht, ihv hv, ihb hb⟩
  | lit _ => rcases h with ⟨l, hc, hl⟩; exact ⟨l, twoZoneCtor_pmono hm hc, liveLitAt_mono hm hl⟩
  | mdata _ _ ihe =>
    rcases h with ⟨mp, ep, hc, hmd, he⟩
    refine ⟨mp, ep, twoZoneCtor_pmono hm hc, listRealizes_pmono hm (fun kv _ hkv => ?_) hmd, ihe he⟩
    rcases kv with ⟨_, v⟩; rcases hkv with ⟨kp, vp, hc0, hk, hv⟩
    refine ⟨kp, vp, twoZoneCtor_pmono hm hc0, liveNameAt_mono hm hk, ?_⟩
    cases v with
    | ofString _ =>
      rcases hv with ⟨s, h1, h2⟩; exact ⟨s, twoZoneCtor_pmono hm h1, liveStrAt_mono hm h2⟩
    | ofBool _ => exact twoZoneCtor_pmono hm hv
    | ofName _ =>
      rcases hv with ⟨n, h1, h2⟩; exact ⟨n, twoZoneCtor_pmono hm h1, liveNameAt_mono hm h2⟩
    | ofNat _ =>
      rcases hv with ⟨n, h1, h2⟩; exact ⟨n, twoZoneCtor_pmono hm h1, liveNatAt_mono hm h2⟩
    | ofInt _ =>
      rcases hv with ⟨i, h1, h2⟩; exact ⟨i, twoZoneCtor_pmono hm h1, intTwoZone_pmono hm h2⟩
    | ofSyntax _ =>
      rcases hv with ⟨s, h1, h2⟩; exact ⟨s, twoZoneCtor_pmono hm h1, syntax_pmono hm h2⟩
  | proj _ _ _ ihe =>
    rcases h with ⟨s, i, e, hc, hs, hi, he⟩
    exact ⟨s, i, e, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hs, liveNatAt_mono hm hi, ihe he⟩
private theorem rh_pmono {m m' : Mem 64} (hm : m ⊆_live m') {rh : LkReducibilityHints}
    {p : BitVec 64} (h : rh.Realizes LkHeapMap.empty (memLiveView m) p) :
    rh.Realizes LkHeapMap.empty (memLiveView m') p := by
  cases rh with | opaqueHint | abbrevHint => exact h | regularHint _ => exact twoZoneCtor_pmono hm h
private theorem cval_pmono {m m' : Mem 64} (hm : m ⊆_live m') {cv : LkConstantVal} {p : BitVec 64}
    (h : cv.Realizes LkHeapMap.empty (memLiveView m) p) :
    cv.Realizes LkHeapMap.empty (memLiveView m') p := by
  rcases cv with ⟨_, _, _⟩; rcases h with ⟨np, lp, tp, hc, hn, hl, ht⟩
  exact ⟨np, lp, tp, twoZoneCtor_pmono hm hc, liveNameAt_mono hm hn,
    liveLpsAt_mono hm hl, liveExprAt_mono hm ht⟩
private theorem defnVal_pmono {m m' : Mem 64} (hm : m ⊆_live m') {v : LkDefinitionVal}
    {p : BitVec 64} (h : v.Realizes LkHeapMap.empty (memLiveView m) p) :
    v.Realizes LkHeapMap.empty (memLiveView m') p := by
  rcases v with ⟨_, _, _, _, _⟩; rcases h with ⟨cp, vp, hp, ap, hc, r1, r2, r3, r4⟩
  exact ⟨cp, vp, hp, ap, twoZoneCtor_pmono hm hc, cval_pmono hm r1,
    liveExprAt_mono hm r2, rh_pmono hm r3, liveLpsAt_mono hm r4⟩
theorem liveCInfoAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoAt m p ci) : LiveCInfoAt m' p ci := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨_, _⟩; rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    exact ⟨vp, twoZoneCtor_pmono hm hc, cp, twoZoneCtor_pmono hm hvc, cval_pmono hm hcv⟩
  | defnInfo _ =>
    rcases h with ⟨vp, hc, hv⟩; exact ⟨vp, twoZoneCtor_pmono hm hc, defnVal_pmono hm hv⟩
  | thmInfo v | opaqueInfo v =>
    rcases v with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
    · rcases h with ⟨vp, hc, cp, valp, ap, hvc, r1, r2, r3⟩
      exact ⟨vp, twoZoneCtor_pmono hm hc, cp, valp, ap, twoZoneCtor_pmono hm hvc,
        cval_pmono hm r1, liveExprAt_mono hm r2, liveLpsAt_mono hm r3⟩
  | quotInfo v =>
    rcases v with ⟨_, _⟩; rcases h with ⟨vp, hc, cp, hvc, r1⟩
    exact ⟨vp, twoZoneCtor_pmono hm hc, cp, twoZoneCtor_pmono hm hvc, cval_pmono hm r1⟩
  | inductInfo v =>
    rcases v with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, rfl, cp, npp, nip, ap, ctp, nnp, hvc, r1, r2, r3, r4, r5, r6⟩
    exact ⟨vp, twoZoneCtor_pmono hm hc, rfl, cp, npp, nip, ap, ctp, nnp, twoZoneCtor_pmono hm hvc,
      cval_pmono hm r1, liveNatAt_mono hm r2, liveNatAt_mono hm r3,
      liveLpsAt_mono hm r4, liveLpsAt_mono hm r5, liveNatAt_mono hm r6⟩
  | ctorInfo v =>
    rcases v with ⟨_, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, cp, ip, cip, npp, nfp, hvc, r1, r2, r3, r4, r5⟩
    exact ⟨vp, twoZoneCtor_pmono hm hc, cp, ip, cip, npp, nfp, twoZoneCtor_pmono hm hvc,
      cval_pmono hm r1, liveNameAt_mono hm r2, liveNatAt_mono hm r3,
      liveNatAt_mono hm r4, liveNatAt_mono hm r5⟩
  | recInfo v =>
    rcases v with ⟨_, _, _, _, _, _, _, _, _⟩
    rcases h with ⟨vp, hc, cp, ap, npp, nip, nmp, nminp, rp, hvc, r1, r2, r3, r4, r5, r6, r7⟩
    refine ⟨vp, twoZoneCtor_pmono hm hc, cp, ap, npp, nip, nmp, nminp, rp, twoZoneCtor_pmono hm hvc,
      cval_pmono hm r1, liveLpsAt_mono hm r2, liveNatAt_mono hm r3, liveNatAt_mono hm r4,
      liveNatAt_mono hm r5, liveNatAt_mono hm r6, listRealizes_pmono hm (fun r _ hr => ?_) r7⟩
    rcases r with ⟨_, _, _⟩; rcases hr with ⟨rcp, rnfp, rrhsp, hrc, hr1, hr2, hr3⟩
    exact ⟨rcp, rnfp, rrhsp, twoZoneCtor_pmono hm hrc, liveNameAt_mono hm hr1,
      liveNatAt_mono hm hr2, liveExprAt_mono hm hr3⟩
theorem liveDeclAt_mono {m m' : Mem 64} (hm : m ⊆_live m') {p : BitVec 64} {d : LkDecl}
    (h : LiveDeclAt m p d) : LiveDeclAt m' p d := by
  cases d with
  | axDecl v =>
    rcases v with ⟨_, _⟩; rcases h with ⟨vp, hc, cp, hvc, hcv⟩
    exact ⟨vp, twoZoneCtor_pmono hm hc, cp, twoZoneCtor_pmono hm hvc, cval_pmono hm hcv⟩
  | defnDecl _ =>
    rcases h with ⟨vp, hc, hv⟩; exact ⟨vp, twoZoneCtor_pmono hm hc, defnVal_pmono hm hv⟩
  | thmDecl v | opaqueDecl v =>
    rcases v with ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
    · rcases h with ⟨vp, hc, cp, valp, ap, hvc, r1, r2, r3⟩
      exact ⟨vp, twoZoneCtor_pmono hm hc, cp, valp, ap, twoZoneCtor_pmono hm hvc,
        cval_pmono hm r1, liveExprAt_mono hm r2, liveLpsAt_mono hm r3⟩
  | quotDecl => exact h
  | mutualDefnDecl _ =>
    rcases h with ⟨vp, hc, hvs⟩
    exact ⟨vp, twoZoneCtor_pmono hm hc, listRealizes_pmono hm (fun _ _ => defnVal_pmono hm) hvs⟩
  | inductDecl _ _ _ _ =>
    rcases h with ⟨lp, npp, tp, hc, hl, hn, ht⟩
    refine ⟨lp, npp, tp, twoZoneCtor_pmono hm hc, liveLpsAt_mono hm hl, liveNatAt_mono hm hn,
      listRealizes_pmono hm (fun it _ hit => ?_) ht⟩
    rcases it with ⟨_, _, _, _, _, _, _, _⟩; rcases hit with ⟨nmp, typ, csp, hitc, hnm, hty, hcs⟩
    refine ⟨nmp, typ, csp, twoZoneCtor_pmono hm hitc, liveNameAt_mono hm hnm,
      liveExprAt_mono hm hty, listRealizes_pmono hm (fun cd _ hcd => ?_) hcs⟩
    rcases cd with ⟨_, _⟩; rcases hcd with ⟨cnmp, ctyp, hcdc, hcnm, hcty⟩
    exact ⟨cnmp, ctyp, twoZoneCtor_pmono hm hcdc, liveNameAt_mono hm hcnm, liveExprAt_mono hm hcty⟩

/-! ## 4. `LkRtMemBacked`, `LkLiveHeapInv`, `LkConcreteHeapDen`, & Bridges -/

/-- Runtime heap backing inside `MultiHeapInv rt` (NO leak-freedom constraint). -/
@[expose] def LkRtMemBacked (rt : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (F : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F) m
/-- Leak-tolerant `MultiHeapInv rt`-backed live-object heap invariant (`H : LkHeapMap`). -/
@[expose] def LkLiveHeapInv (rt : BitVec 64) (H : LkHeapMap) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (addrs : List (BitVec 64)) (F : Mem 64 → Prop),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F) m
theorem lkLiveHeapInv_to_rtMemBacked {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) : LkRtMemBacked rt m := by
  rcases h with ⟨regs, live, rm, addrs, F, _, _, _, hm⟩
  exact ⟨regs, live, rm, lkHeapObjsMem H addrs ⋆ F, by rwa [sep_assoc] at hm⟩
theorem lkHeapZoneInv_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkHeapZoneInv rt H [] LkHeapMap.empty m) : LkLiveHeapInv rt H m := by
  rcases h with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _, _, _, _, _, _,
    hwf, _, hm⟩
  let D : Mem 64 → Prop :=
    if rm.delCap = 0 then emp
    else array64 rm.delStack ([] ++ dsRest) ⋆
         region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8)) (dsCapBytes - rm.delCap * 8)
  have hm' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      (D ⋆ lkHeapObjsMem LkHeapMap.empty [])) m := by
    rw [sep_assoc (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) D,
      sep_comm D, ← sep_assoc (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm),
      sep_assoc] at hm
    exact hm
  exact ⟨regs, live, rm, addrs, D ⋆ lkHeapObjsMem LkHeapMap.empty [],
    hnd, hdom, fun p o ho => hwf p o (Or.inl ho), hm'⟩
theorem lkTwoZoneInv_to_liveHeapInv {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkTwoZoneInv rt H LkPersistMap.empty m) : LkLiveHeapInv rt H m := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp h.2
  rcases lkHeapZoneInv_to_liveHeapInv h1 with ⟨regs, live, rm, addrs, F, hnd, hdom, hwf, hm1⟩
  exact ⟨regs, live, rm, addrs, F ⋆ Eq m2, hnd, hdom, hwf, by
    rw [← sep_assoc]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩⟩
/-- **Frozen Shared Concrete Heap Denotation Interface (`LkConcreteHeapDen rt`)**
unlocking all Wave-B workers (`2a`, `2b`, `2c`, `2d`, `3a`, `3b`) simultaneously. -/
structure LkConcreteHeapDen (rt : BitVec 64) where
  rtBacked : Mem 64 → Prop
  liveLe   : Mem 64 → Mem 64 → Prop
  denName  : Mem 64 → BitVec 64 → LkName → Prop
  denLevel : Mem 64 → BitVec 64 → LkLevel → Prop
  denLit   : Mem 64 → BitVec 64 → LkLiteral → Prop
  denExpr  : Mem 64 → BitVec 64 → LkExpr → Prop
  denCInfo : Mem 64 → BitVec 64 → LkConstInfo → Prop
  denDecl  : Mem 64 → BitVec 64 → LkDecl → Prop
  denLps   : Mem 64 → BitVec 64 → List LkName → Prop
  denNat   : Mem 64 → BitVec 64 → Nat → Prop
  denStr   : Mem 64 → BitVec 64 → List UInt8 → Prop
  denEnv   : Mem 64 → BitVec 64 → LkEnv → Prop
  liveLe_refl   : ∀ m, liveLe m m
  liveLe_trans  : ∀ {m1 m2 m3}, liveLe m1 m2 → liveLe m2 m3 → liveLe m1 m3
  denName_func  : ∀ {m p v1 v2}, denName m p v1 → denName m p v2 → v1 = v2
  denLevel_func : ∀ {m p v1 v2}, denLevel m p v1 → denLevel m p v2 → v1 = v2
  denLit_func   : ∀ {m p v1 v2}, denLit m p v1 → denLit m p v2 → v1 = v2
  denExpr_func  : ∀ {m p v1 v2}, denExpr m p v1 → denExpr m p v2 → v1 = v2
  denCInfo_func : ∀ {m p v1 v2}, denCInfo m p v1 → denCInfo m p v2 → v1 = v2
  denDecl_func  : ∀ {m p v1 v2}, denDecl m p v1 → denDecl m p v2 → v1 = v2
  denLps_func   : ∀ {m p v1 v2}, denLps m p v1 → denLps m p v2 → v1 = v2
  denNat_func   : ∀ {m p v1 v2}, denNat m p v1 → denNat m p v2 → v1 = v2
  denStr_func   : ∀ {m p v1 v2}, denStr m p v1 → denStr m p v2 → v1 = v2
  denEnv_func   : ∀ {m ep e1 e2}, denEnv m ep e1 → denEnv m ep e2 →
    e1.quotInit = e2.quotInit ∧ e1.trustLevel = e2.trustLevel ∧ ∀ nm, e1.find? nm = e2.find? nm
  denName_mono  : ∀ {m m' p v}, liveLe m m' → denName m p v → denName m' p v
  denLevel_mono : ∀ {m m' p v}, liveLe m m' → denLevel m p v → denLevel m' p v
  denLit_mono   : ∀ {m m' p v}, liveLe m m' → denLit m p v → denLit m' p v
  denExpr_mono  : ∀ {m m' p v}, liveLe m m' → denExpr m p v → denExpr m' p v
  denCInfo_mono : ∀ {m m' p v}, liveLe m m' → denCInfo m p v → denCInfo m' p v
  denDecl_mono  : ∀ {m m' p v}, liveLe m m' → denDecl m p v → denDecl m' p v
  denLps_mono   : ∀ {m m' p v}, liveLe m m' → denLps m p v → denLps m' p v
  denNat_mono   : ∀ {m m' p v}, liveLe m m' → denNat m p v → denNat m' p v
  denStr_mono   : ∀ {m m' p v}, liveLe m m' → denStr m p v → denStr m' p v
  denExpr_bvarBounded : ∀ {m p e}, denExpr m p e → e.BVarRangeBounded
  denExpr_data_eq : ∀ {m p e hdr d R}, denExpr m p e →
    (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m → d = e.data
/-- Canonical concrete live-object `LkConcreteHeapDen rt`. -/
@[expose] def lkConcreteHeapDen (rt : BitVec 64) : LkConcreteHeapDen rt where
  rtBacked := LkRtMemBacked rt; liveLe := LiveMemLe
  denName := LiveNameAt; denLevel := LiveLevelAt; denLit := LiveLitAt
  denExpr := LiveExprAt; denCInfo := LiveCInfoAt; denDecl := LiveDeclAt
  denLps := LiveLpsAt; denNat := LiveNatAt; denStr := LiveStrAt; denEnv := LiveEnvAt
  liveLe_refl := LiveMemLe.refl; liveLe_trans := LiveMemLe.trans
  denName_func := liveNameAt_func; denLevel_func := liveLevelAt_func
  denLit_func := liveLitAt_func; denExpr_func := liveExprAt_func
  denCInfo_func := liveCInfoAt_func; denDecl_func := liveDeclAt_func
  denLps_func := liveLpsAt_func; denNat_func := liveNatAt_func
  denStr_func := liveStrAt_func; denEnv_func := liveEnvAt_func
  denName_mono := fun h => liveNameAt_mono h; denLevel_mono := fun h => liveLevelAt_mono h
  denLit_mono := fun h => liveLitAt_mono h; denExpr_mono := fun h => liveExprAt_mono h
  denCInfo_mono := fun h => liveCInfoAt_mono h; denDecl_mono := fun h => liveDeclAt_mono h
  denLps_mono := fun h => liveLpsAt_mono h; denNat_mono := fun h => liveNatAt_mono h
  denStr_mono := fun h => liveStrAt_mono h
  denExpr_bvarBounded := liveExprAt_bvarBounded; denExpr_data_eq := liveExprAt_data_eq
/-! ### Bridges to `DeclCicBridgeCore.LkHeapDen` & `EngineWpFullCic.TcDen` (`LkTcDen`) -/
@[expose] def LkConcreteHeapDen.toLkHeapDenWith {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (denVExpr : Mem 64 → BitVec 64 → VExpr → Prop)
    (denLctx : Mem 64 → BitVec 64 → VLCtx → Prop) : LkHeapDen where
  denName := D.denName; denLps := D.denLps; denExpr := D.denExpr
  denVExpr := denVExpr; denLctx := denLctx; denEnv := D.denEnv
@[expose] def LkConcreteHeapDen.toLkHeapDen {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : LkHeapDen :=
  D.toLkHeapDenWith
    (fun m p v => ∃ eE, D.denExpr m p eE ∧ TrExprS env lkenv lps .empty eE v)
    (LiveVLCtxAt env lkenv lps)
theorem LkConcreteHeapDen.toLkHeapDen_denVExpr_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} {m m' : Mem 64} {p : BitVec 64}
    {v : VExpr} (h : D.liveLe m m') (hv : (D.toLkHeapDen env lkenv lps).denVExpr m p v) :
    (D.toLkHeapDen env lkenv lps).denVExpr m' p v :=
  let ⟨eE, he, htr⟩ := hv; ⟨eE, D.denExpr_mono h he, htr⟩
structure TcDenLe (d1 d2 : LkTcDen) : Prop where
  expr_le  : ∀ p e, d1.expr p e → d2.expr p e
  level_le : ∀ p u, d1.level p u → d2.level p u
  lit_le   : ∀ p l, d1.lit p l → d2.lit p l
  lps_le   : ∀ p xs, d1.lps p xs → d2.lps p xs
  name_le  : ∀ p nm, d1.name p nm → d2.name p nm
  nat_le   : ∀ p n, d1.nat p n → d2.nat p n
@[expose] def LkConcreteHeapDen.toTcDenAt {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (m : Mem 64) : LkTcDen where
  expr := D.denExpr m; level := D.denLevel m; lit := D.denLit m
  lps := D.denLps m; name := D.denName m; nat := D.denNat m
theorem LkConcreteHeapDen.toTcDenAt_mono {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {m m' : Mem 64} (h : D.liveLe m m') : TcDenLe (D.toTcDenAt m) (D.toTcDenAt m') where
  expr_le := fun _ _ => D.denExpr_mono h; level_le := fun _ _ => D.denLevel_mono h
  lit_le := fun _ _ => D.denLit_mono h; lps_le := fun _ _ => D.denLps_mono h
  name_le := fun _ _ => D.denName_mono h; nat_le := fun _ _ => D.denNat_mono h
@[expose] def toTcDenOfHeap (H : LkHeapMap) : LkTcDen where
  expr := fun p e => e.Realizes H LkPersistMap.empty p
  level := fun p u => u.Realizes H LkPersistMap.empty p
  lit := fun p l => l.Realizes H LkPersistMap.empty p
  lps := fun p xs => LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) xs p
  name := fun p nm => nm.Realizes H LkPersistMap.empty p
  nat := fun p n => LkNatTwoZone H LkPersistMap.empty p n
theorem toTcDenOfHeap_mono {H H' : LkHeapMap} (hm : LkHeapMono H H') :
    TcDenLe (toTcDenOfHeap H) (toTcDenOfHeap H') where
  expr_le := fun _ _ => lkExpr_realizes_mono hm; level_le := fun _ _ => lkLevel_realizes_mono hm
  lit_le := fun _ l h => by
    cases l with
    | natVal _ =>
      rcases h with ⟨np, hc, hn⟩; exact ⟨np, lkTwoZoneCtor_mono hm hc, lkNatTwoZone_mono hm hn⟩
    | strVal _ =>
      rcases h with ⟨sp, hc, hs⟩; exact ⟨sp, lkTwoZoneCtor_mono hm hc, lkStringRealizes_mono hm hs⟩
  lps_le := fun _ _ =>
    lkListRealizes_mono hm (fun _ _ => Core.ProofsTwoZone.lkName_realizes_mono hm)
  name_le := fun _ _ => Core.ProofsTwoZone.lkName_realizes_mono hm
  nat_le := fun _ _ => lkNatTwoZone_mono hm
@[expose] def LkConcreteHeapDen.toTcDenUnion {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    (Reach : Mem 64 → Prop) : LkTcDen where
  expr := fun p e => ∃ m, Reach m ∧ D.denExpr m p e
  level := fun p u => ∃ m, Reach m ∧ D.denLevel m p u
  lit := fun p l => ∃ m, Reach m ∧ D.denLit m p l
  lps := fun p xs => ∃ m, Reach m ∧ D.denLps m p xs
  name := fun p nm => ∃ m, Reach m ∧ D.denName m p nm
  nat := fun p n => ∃ m, Reach m ∧ D.denNat m p n
theorem LkConcreteHeapDen.toTcDenUnion_expr_func {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {Reach : Mem 64 → Prop}
    (hdir : ∀ m1 m2, Reach m1 → Reach m2 → ∃ m3, D.liveLe m1 m3 ∧ D.liveLe m2 m3)
    {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : (D.toTcDenUnion Reach).expr p e1) (h2 : (D.toTcDenUnion Reach).expr p e2) : e1 = e2 := by
  rcases h1 with ⟨m1, hr1, he1⟩; rcases h2 with ⟨m2, hr2, he2⟩
  obtain ⟨m3, h13, h23⟩ := hdir m1 m2 hr1 hr2
  exact D.denExpr_func (D.denExpr_mono h13 he1) (D.denExpr_mono h23 he2)
theorem LkConcreteHeapDen.toTcDenAt_le_union {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {Reach : Mem 64 → Prop} {m : Mem 64} (hm : Reach m) :
    TcDenLe (D.toTcDenAt m) (D.toTcDenUnion Reach) where
  expr_le := fun _ _ h => ⟨m, hm, h⟩; level_le := fun _ _ h => ⟨m, hm, h⟩
  lit_le := fun _ _ h => ⟨m, hm, h⟩; lps_le := fun _ _ h => ⟨m, hm, h⟩
  name_le := fun _ _ h => ⟨m, hm, h⟩; nat_le := fun _ _ h => ⟨m, hm, h⟩
end
/-! ## 5. `#assert_std3` Axiom Hygiene Guards -/
#assert_std3 LkHeapDen
#assert_std3 LkTcDen
#assert_std3 memLoadLimbs
#assert_std3 memLivePayload
#assert_std3 memLiveView
#assert_std3 memLiveView_twoZoneWf
#assert_std3 LiveNameAt
#assert_std3 LiveLpsAt
#assert_std3 LiveLevelAt
#assert_std3 LiveLitAt
#assert_std3 LiveExprAt
#assert_std3 LiveCInfoAt
#assert_std3 LiveDeclAt
#assert_std3 LiveNatAt
#assert_std3 LiveStrAt
#assert_std3 LiveEnvAt
#assert_std3 LiveVLCtxChainAt
#assert_std3 LiveVLCtxAt
#assert_std3 liveNameAt_func
#assert_std3 liveLpsAt_func
#assert_std3 liveLevelAt_func
#assert_std3 liveLitAt_func
#assert_std3 liveExprAt_func
#assert_std3 liveCInfoAt_func
#assert_std3 liveDeclAt_func
#assert_std3 liveNatAt_func
#assert_std3 liveStrAt_func
#assert_std3 liveEnvAt_func
#assert_std3 liveExprAt_bvarBounded
#assert_std3 liveExprAt_data_eq
#assert_std3 LiveMemLeOn
#assert_std3 LiveMemLe
#assert_std3 LiveMemLeOn.refl
#assert_std3 LiveMemLeOn.trans
#assert_std3 LiveMemLeOn.anti
#assert_std3 LiveMemLe.refl
#assert_std3 LiveMemLe.trans
#assert_std3 LiveMemLe.of_subMem
#assert_std3 LiveMemLeOn.of_rc_update
#assert_std3 liveStrAt_mono
#assert_std3 liveNatAt_mono
#assert_std3 liveNameAt_mono
#assert_std3 liveLpsAt_mono
#assert_std3 liveLevelAt_mono
#assert_std3 liveLitAt_mono
#assert_std3 liveExprAt_mono
#assert_std3 liveCInfoAt_mono
#assert_std3 liveDeclAt_mono
#assert_std3 LkRtMemBacked
#assert_std3 LkLiveHeapInv
#assert_std3 lkLiveHeapInv_to_rtMemBacked
#assert_std3 lkHeapZoneInv_to_liveHeapInv
#assert_std3 lkTwoZoneInv_to_liveHeapInv
#assert_std3 LkConcreteHeapDen
#assert_std3 lkConcreteHeapDen
#assert_std3 LkConcreteHeapDen.toLkHeapDenWith
#assert_std3 LkConcreteHeapDen.toLkHeapDen
#assert_std3 LkConcreteHeapDen.toLkHeapDen_denVExpr_mono
#assert_std3 TcDenLe
#assert_std3 LkConcreteHeapDen.toTcDenAt
#assert_std3 LkConcreteHeapDen.toTcDenAt_mono
#assert_std3 toTcDenOfHeap
#assert_std3 toTcDenOfHeap_mono
#assert_std3 LkConcreteHeapDen.toTcDenUnion
#assert_std3 LkConcreteHeapDen.toTcDenUnion_expr_func
#assert_std3 LkConcreteHeapDen.toTcDenAt_le_union

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
