/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Structural `DefEq` Base: `UnivHeapDen` Framing, Locally-Nameless `TrExprS`, & Obstructions

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) foundation for Wave-B Worker `SF-2c`
(`SingleFile/UnivTcDefEqStructWp.lean`):

1. **`UnivHeapDen` Framed Heap & Live-Object Extraction**:
   - `TcFrame` & `LkLiveHeapInvCoreFramed rt H A m`: extends `UnivHeapDen.LkLiveHeapInvCore rt H m`
     with caller-owned scratch allocations `A : AllocMap` disjoint from `dom H` and `mpzBuf`s,
     enabling real `MultiHeap` `malloc`/`free` framing for `ScopedU64Vec`/`ScopedObjVec`.
   - `lkExprCtorTag`, `liveExprIn_tag_spec`, `liveExprIn_ctorGet_*`: exact `lk_obj_tag` and
     `lk_ctor_get` discharge directly from `LkLiveHeapInvCore` + `LiveExprIn`.
   - `denE_func_of_univHeapDen` & `denE_func_of_toTcDenUnion`: direct `TcLowerDefEqInv.denE_func`
     discharge from `UnivHeapDen`.
   - `u64VecMem`, `array64_mRd64`, `u64VecMem_mRd64`, `array64_mWr64`, `u64VecMem_push_mWr64`,
     `lkLiveHeapInvCoreFramed_malloc_vec`, `lkLiveHeapInvCoreFramed_free_vec`: separation-logic
     scratch-vector bridges against real `c0MheapMallocSpec` / `c0MheapFreeSpec`.
2. **Pure Locally-Nameless `TrExprS` & Declarative CIC Metatheory**:
   - `lkExprLC`, `denVOfLc`, `vLCtxFreshFVar`, `trExprS_pushLam_of_lc` (exact weakening incl.
     `TrProj`), `trExprS_open_fvar`, `lc_of_open_fvar`, `trExprS_of_eqv`, `lkExpr_instPure_of_lc`,
     `lkExpr_instRev_snoc_fvar`, `lkExpr_instRev_drop`.
   - `VEnv.IsUnitLike.of_forall_eq`, `UnitFieldTele`, `vExpr_apps_bvars_step`, `vExpr_eta_step`,
     `vExpr_eta_symm_step`, `vExpr_app_bvar0_hasType`, `TcDefEqMeta`, `trExprS_foldl_app_inv`,
     `apps_hasType_inv`.
3. **Three Formal Candid Obstruction Theorems** documenting why unmodified
   `EngineWpFullCic3.TcLowerDefEqInv` (lines 134-293) requires three minimal fixes in Wave C:
   - `obstruct_binding_lam_vs_pi_returns_true` (`lam` vs `forallE` accepted on `first = true`),
   - `obstruct_tryEtaExp_loose_bvar` (loose `.bvar 0` capture in `.lam _ A (.app s (.bvar 0))`),
   - `obstruct_unframed_scratch_vec` (unframed `inv → inv` cannot preserve freshly allocated
     `tData` across opaque `hDefEq`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructWpBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. `UnivHeapDen` Framed Heap, Live-Object Extraction, & Scratch-Vector Framing -/

/-- Caller-owned frame bundling a scratch `MultiHeap` allocation map `allocs` and separated memory
footprint `mem` (`ScopedU64Vec` / `ScopedObjVec` buffers live here across cyclic calls). -/
structure TcFrame where
  allocs : AllocMap
  mem    : Mem 64 → Prop

/-- Empty caller frame (`AllocMap.empty`, `emp`). -/
@[expose] def TcFrame.empty : TcFrame := ⟨AllocMap.empty, emp⟩

/-- Extend a caller frame with a fresh scratch allocation `(p, cap)` and separated buffer `P`. -/
@[expose] def TcFrame.pushAlloc (fr : TcFrame) (p : BitVec 64) (cap : Nat)
    (P : Mem 64 → Prop) : TcFrame :=
  ⟨fr.allocs.insert p cap, P ⋆ fr.mem⟩

/-- Exact-footprint `LkLiveHeapInvCore rt H` augmented with caller-owned scratch allocations `A`
disjoint from `dom H` and all `mpzBuf`s, enabling real `MultiHeap` `malloc`/`free` framing. -/
@[expose] def LkLiveHeapInvCoreFramed (rt : BitVec 64) (H : LkHeapMap) (A : AllocMap)
    (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64)),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    (∀ q cap, A q = some cap →
      live q = some cap ∧ H q = none ∧
      (∀ p o mpD lcap, H p = some o → o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ q)) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) m

theorem lkLiveHeapInvCoreFramed_to_core {rt : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {m : Mem 64} (h : LkLiveHeapInvCoreFramed rt H A m) : LkLiveHeapInvCore rt H m := by
  rcases h with ⟨regs, live, rm, addrs, hnd, hdom, hwf, _, hm⟩
  exact ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm⟩

theorem lkLiveHeapInvCoreFramed_empty_iff {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} :
    LkLiveHeapInvCoreFramed rt H AllocMap.empty m ↔ LkLiveHeapInvCore rt H m := by
  constructor
  · exact lkLiveHeapInvCoreFramed_to_core
  · rintro ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm⟩
    exact ⟨regs, live, rm, addrs, hnd, hdom, hwf, (fun _ _ hc => by cases hc), hm⟩

/-- Exact C0 constructor tag (`0..11`) of every `LkExpr` constructor (`Core/Spec.lean`). -/
@[expose] def lkExprCtorTag : LkExpr → BitVec 32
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

/-- Direct `TcLowerDefEqInv.denE_func` discharge for a single tracked heap `H`. -/
theorem denE_func_of_univHeapDen {H : LkHeapMap} (hwf : LkHeapWf H) :
    ∀ p e1 e2, (toTcDenOfHeap H).expr p e1 → (toTcDenOfHeap H).expr p e2 → e1 = e2 :=
  fun _ _ _ h1 h2 => liveExprIn_func hwf h1 h2

/-- Direct `TcLowerDefEqInv.denE_func` discharge for a directed `LkConcreteHeapDen.toTcDenUnion`. -/
theorem denE_func_of_toTcDenUnion {rt : BitVec 64} (D : LkConcreteHeapDen rt)
    {Reach : LkHeapMap → Prop}
    (hdir : ∀ H1 H2, Reach H1 → Reach H2 →
      ∃ H3, LkHeapWf H3 ∧ D.heapLe H1 H3 ∧ D.heapLe H2 H3) :
    ∀ p e1 e2, (D.toTcDenUnion Reach).expr p e1 → (D.toTcDenUnion Reach).expr p e2 → e1 = e2 :=
  fun _ _ _ h1 h2 => D.toTcDenUnion_expr_func hdir h1 h2

private theorem twoZoneCtor_heap_some {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ o, H p = some o ∧ o.hdr.tag.toNat = tag ∧ o.hdr.other.toNat = objs.length ∧
      o.pay = .ctor objs sc := by
  rcases hc with ⟨h0, hns, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨h0, hns, o, ho, ht, hoth, hpay⟩
  · cases hp

/-- Extract `LeanObjHdr` (`tag`) and every object child field cell from any live `LkTwoZoneCtor`
under `(LkLiveHeapInvCore rt H ⋆ F) m`. -/
theorem lkLiveHeapInvCore_ctor_hdr_field {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hinv : (LkLiveHeapInvCore rt H ⋆ F) m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    (∃ hdr R, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m ∧ hdr.tag.toNat = tag) ∧
    (∀ (i : Nat) (hi : i < objs.length),
      ∃ R, (cell64 (p + 8#64 + BitVec.ofNat 64 (8 * i)) objs[i] ⋆ R) m) := by
  obtain ⟨h0, hns, o, ho, htag, _, hpay⟩ := twoZoneCtor_heap_some hc
  obtain ⟨R0, hobj⟩ := lkLiveHeapInv_obj_sep ⟨F, hinv⟩ ho
  dsimp only [LkHeapObj.atPtr] at hobj
  rw [hpay] at hobj; dsimp only [LkObjPayload.atPtr] at hobj
  refine ⟨h0, hns, ⟨o.hdr, _, by fperm hobj, htag⟩, fun i hi => ?_⟩
  have ha : (array64 (p + 8#64) objs ⋆ (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length)) ⋆
      LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ R0)) m := by fperm hobj
  rw [array64_focus (p + 8#64) objs hi, sep_assoc] at ha
  exact ⟨_, ha⟩

private theorem bv32_setWidth_eq_of_toNat {b : BitVec 8} {n : Nat}
    (h : b.toNat = n) (hlt : n < 2 ^ 32) : b.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt hlt]

private theorem liveExprIn_tag_ctor {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    ∃ (objs : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p (lkExprCtorTag e).toNat objs sc := by
  cases e with
  | bvar _ => rcases he with ⟨a, hc, _, _⟩; exact ⟨[a], _, hc⟩
  | fvar _ => rcases he with ⟨a, hc, _⟩; exact ⟨[a], _, hc⟩
  | mvar _ => rcases he with ⟨a, hc, _⟩; exact ⟨[a], _, hc⟩
  | sort _ => rcases he with ⟨a, hc, _, _⟩; exact ⟨[a], _, hc⟩
  | const _ _ => rcases he with ⟨a, b, hc, _, _, _⟩; exact ⟨[a, b], _, hc⟩
  | app _ _ => rcases he with ⟨a, b, hc, _, _⟩; exact ⟨[a, b], _, hc⟩
  | lam _ _ _ _ => rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨[a, b, c], _, hc⟩
  | forallE _ _ _ _ => rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨[a, b, c], _, hc⟩
  | letE _ _ _ _ _ => rcases he with ⟨a, b, c, d, hc, _, _, _, _⟩; exact ⟨[a, b, c, d], _, hc⟩
  | lit _ => rcases he with ⟨a, hc, _⟩; exact ⟨[a], _, hc⟩
  | mdata _ _ => rcases he with ⟨a, b, hc, _, _⟩; exact ⟨[a, b], _, hc⟩
  | proj _ _ _ => rcases he with ⟨a, b, c, hc, _, _, _⟩; exact ⟨[a, b, c], _, hc⟩

/-- Exact `lkObjTagSpec` discharge from `(LkLiveHeapInvCore rt H ⋆ F) m` and `LiveExprIn H p e`:
returns `lkExprCtorTag e`! -/
theorem liveExprIn_tag_spec {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {e : LkExpr} {Q : Post [i32]} {X : XPost}
    (hinv : (LkLiveHeapInvCore rt H ⋆ F) m) (he : LiveExprIn H p e)
    (hQ : Q (lkExprCtorTag e, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨objs, sc, hc⟩ := liveExprIn_tag_ctor he
  obtain ⟨_, hns, ⟨hdr, R, hm, htag⟩, _⟩ := lkLiveHeapInvCore_ctor_hdr_field hinv hc
  dsimp only [lkObjTagSpec]
  rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨hdr, R, hm, ?_⟩
  have heq : hdr.tag.setWidth 32 = lkExprCtorTag e := by
    rw [bv32_setWidth_eq_of_toNat htag (lkExprCtorTag e).isLt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [heq]; exact hQ

private theorem off_shl3_eq (i : Nat) (hi : i < 4) :
    ((BitVec.ofNat 32 i).setWidth 64 <<< 3) = BitVec.ofNat 64 (8 * i) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Exact `lkCtorGetSpec` discharge for `.app f a` (`0 -> f`, `1 -> a`). -/
theorem liveExprIn_ctorGet_app {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {f a : LkExpr} {Q0 Q1 : Post t1} {X : XPost}
    (hinv : (LkLiveHeapInvCore rt H ⋆ F) m) (he : LiveExprIn H p (.app f a))
    (h0 : ∀ fp, LiveExprIn H fp f → Q0 (fp, ()) m)
    (h1 : ∀ ap, LiveExprIn H ap a → Q1 (ap, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q0 X ∧ lkCtorGetSpec (p, 1#32, ()) m Q1 X := by
  rcases he with ⟨fp, ap, hc, hf, ha⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInvCore_ctor_hdr_field hinv hc
  obtain ⟨R0, hm0⟩ := hfld 0 (by simp)
  obtain ⟨R1, hm1⟩ := hfld 1 (by simp)
  exact ⟨⟨fp, R0, by rw [off_shl3_eq 0 (by decide)]; exact hm0, h0 fp hf⟩,
         ⟨ap, R1, by rw [off_shl3_eq 1 (by decide)]; exact hm1, h1 ap ha⟩⟩

/-- Exact `lkCtorGetSpec` discharge for `.lam nm d b bi` (`0 -> nm`, `1 -> d`, `2 -> b`). -/
theorem liveExprIn_ctorGet_lam {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {nm : LkName} {d b : LkExpr} {bi : LkBinderInfo} {Q0 Q1 Q2 : Post t1}
    {X : XPost} (hinv : (LkLiveHeapInvCore rt H ⋆ F) m) (he : LiveExprIn H p (.lam nm d b bi))
    (h0 : ∀ np, LiveNameIn H np nm → Q0 (np, ()) m)
    (h1 : ∀ dp, LiveExprIn H dp d → Q1 (dp, ()) m)
    (h2 : ∀ bp, LiveExprIn H bp b → Q2 (bp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q0 X ∧ lkCtorGetSpec (p, 1#32, ()) m Q1 X ∧
    lkCtorGetSpec (p, 2#32, ()) m Q2 X := by
  rcases he with ⟨np, dp, bp, hc, hn, hd, hb⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInvCore_ctor_hdr_field hinv hc
  obtain ⟨R0, hm0⟩ := hfld 0 (by simp)
  obtain ⟨R1, hm1⟩ := hfld 1 (by simp)
  obtain ⟨R2, hm2⟩ := hfld 2 (by simp)
  exact ⟨⟨np, R0, by rw [off_shl3_eq 0 (by decide)]; exact hm0, h0 np hn⟩,
         ⟨dp, R1, by rw [off_shl3_eq 1 (by decide)]; exact hm1, h1 dp hd⟩,
         ⟨bp, R2, by rw [off_shl3_eq 2 (by decide)]; exact hm2, h2 bp hb⟩⟩

/-- Exact `lkCtorGetSpec` discharge for `.forallE nm d b bi` (`0 -> nm`, `1 -> d`, `2 -> b`). -/
theorem liveExprIn_ctorGet_forallE {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop}
    {m : Mem 64} {p : BitVec 64} {nm : LkName} {d b : LkExpr} {bi : LkBinderInfo}
    {Q0 Q1 Q2 : Post t1} {X : XPost}
    (hinv : (LkLiveHeapInvCore rt H ⋆ F) m) (he : LiveExprIn H p (.forallE nm d b bi))
    (h0 : ∀ np, LiveNameIn H np nm → Q0 (np, ()) m)
    (h1 : ∀ dp, LiveExprIn H dp d → Q1 (dp, ()) m)
    (h2 : ∀ bp, LiveExprIn H bp b → Q2 (bp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q0 X ∧ lkCtorGetSpec (p, 1#32, ()) m Q1 X ∧
    lkCtorGetSpec (p, 2#32, ()) m Q2 X := by
  rcases he with ⟨np, dp, bp, hc, hn, hd, hb⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInvCore_ctor_hdr_field hinv hc
  obtain ⟨R0, hm0⟩ := hfld 0 (by simp)
  obtain ⟨R1, hm1⟩ := hfld 1 (by simp)
  obtain ⟨R2, hm2⟩ := hfld 2 (by simp)
  exact ⟨⟨np, R0, by rw [off_shl3_eq 0 (by decide)]; exact hm0, h0 np hn⟩,
         ⟨dp, R1, by rw [off_shl3_eq 1 (by decide)]; exact hm1, h1 dp hd⟩,
         ⟨bp, R2, by rw [off_shl3_eq 2 (by decide)]; exact hm2, h2 bp hb⟩⟩

/-- Exact `lkCtorGetSpec` discharge for `.const nm us` (`0 -> nm`, `1 -> us`). -/
theorem liveExprIn_ctorGet_const {rt : BitVec 64} {H : LkHeapMap} {F : Mem 64 → Prop} {m : Mem 64}
    {p : BitVec 64} {nm : LkName} {us : List LkLevel} {Q0 Q1 : Post t1} {X : XPost}
    (hinv : (LkLiveHeapInvCore rt H ⋆ F) m) (he : LiveExprIn H p (.const nm us))
    (h0 : ∀ np, LiveNameIn H np nm → Q0 (np, ()) m)
    (h1 : ∀ usp,
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us usp →
      Q1 (usp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q0 X ∧ lkCtorGetSpec (p, 1#32, ()) m Q1 X := by
  rcases he with ⟨np, usp, hc, hn, hu, _⟩
  obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInvCore_ctor_hdr_field hinv hc
  obtain ⟨R0, hm0⟩ := hfld 0 (by simp)
  obtain ⟨R1, hm1⟩ := hfld 1 (by simp)
  exact ⟨⟨np, R0, by rw [off_shl3_eq 0 (by decide)]; exact hm0, h0 np hn⟩,
         ⟨usp, R1, by rw [off_shl3_eq 1 (by decide)]; exact hm1, h1 usp hu⟩⟩

/-- Separation-logic footprint of a `MultiHeap`-allocated `u64` scratch vector (`xs` of length `sz`
followed by unused slack `cap - 8 * sz` up to usable `MultiHeap` block capacity `cap`). -/
@[expose] def u64VecMem (p : BitVec 64) (cap : Nat) (xs : List (BitVec 64)) : Mem 64 → Prop :=
  array64 p xs ⋆ region (p + BitVec.ofNat 64 (8 * xs.length)) (cap - 8 * xs.length)

private theorem bv64_mul8_eq (i : BitVec 64) (hi : 8 * i.toNat < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm, Nat.mod_eq_of_lt hi]

/-- Direct `mRd64` discharge from `array64 p xs` in the caller's separated frame `F`! -/
theorem array64_mRd64 {p i : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 → Mem 64 → Prop}
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hm : (array64 p xs ⋆ R) m) (hk : k xs[i.toNat] m) :
    mRd64 (p + i * 8#64) k m := by
  rw [bv64_mul8_eq i (by omega)]
  rw [array64_focus p xs hi, sep_assoc] at hm
  exact ⟨xs[i.toNat], _, hm, hk⟩

/-- Direct `mRd64` discharge from `u64VecMem p cap xs` in the caller's separated frame `F`! -/
theorem u64VecMem_mRd64 {p i : BitVec 64} {cap : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64 → Mem 64 → Prop}
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hm : (u64VecMem p cap xs ⋆ R) m) (hk : k xs[i.toNat] m) :
    mRd64 (p + i * 8#64) k m := by
  unfold u64VecMem at hm; rw [sep_assoc] at hm
  exact array64_mRd64 hi hfit hm hk

/-- Direct `mWr64` discharge from `array64 p xs` updating element `i` to `v`! -/
theorem array64_mWr64 {p i v : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Mem 64 → Prop}
    (hi : i.toNat < xs.length) (hfit : 8 * xs.length < 2 ^ 64)
    (hm : (array64 p xs ⋆ R) m)
    (hk : ∀ m', (array64 p (xs.set i.toNat v) ⋆ R) m' → k m') :
    mWr64 (p + i * 8#64) v k m := by
  rw [bv64_mul8_eq i (by omega)]
  rw [array64_focus p xs hi, sep_assoc] at hm
  refine ⟨xs[i.toNat], _, hm, fun m' hm' => hk m' ?_⟩
  rw [array64_set p xs hi v, sep_assoc]; exact hm'

/-- Direct `mWr64` discharge appending `v` at `xs.length` into `u64VecMem p cap xs` slack! -/
theorem u64VecMem_push_mWr64 {p v : BitVec 64} {cap : Nat} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Mem 64 → Prop}
    (hcap : 8 * (xs.length + 1) ≤ cap) (hfit : cap < 2 ^ 64)
    (hm : (u64VecMem p cap xs ⋆ R) m)
    (hk : ∀ m', (u64VecMem p cap (xs ++ [v]) ⋆ R) m' → k m') :
    mWr64 (p + BitVec.ofNat 64 xs.length * 8#64) v k m := by
  have hlen : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmul : BitVec.ofNat 64 xs.length * 8#64 = BitVec.ofNat 64 (8 * xs.length) := by
    rw [bv64_mul8_eq _ (by rw [hlen]; omega), hlen]
  rw [hmul]; unfold u64VecMem at hm
  have hsplit : region (p + BitVec.ofNat 64 (8 * xs.length)) (cap - 8 * xs.length) =
      (region (p + BitVec.ofNat 64 (8 * xs.length)) 8 ⋆
       region (p + BitVec.ofNat 64 (8 * xs.length) + 8#64) (cap - 8 * (xs.length + 1))) :=
    (region_merge_eq (by omega) (by omega)).symm
  rw [hsplit] at hm
  have hm1 : (region (p + BitVec.ofNat 64 (8 * xs.length)) 8 ⋆
      (array64 p xs ⋆
       region (p + BitVec.ofNat 64 (8 * xs.length) + 8#64) (cap - 8 * (xs.length + 1)) ⋆ R)) m := by
    fperm hm
  obtain ⟨old, hold⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) hm1)
  refine ⟨old, _, hold, fun m' hm' => hk m' ?_⟩
  unfold u64VecMem
  have hlenA : (xs ++ [v]).length = xs.length + 1 := by simp
  have haddr : p + BitVec.ofNat 64 (8 * xs.length) + 8#64 =
      p + BitVec.ofNat 64 (8 * (xs.length + 1)) := by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, show 8 * xs.length + 8 = 8 * (xs.length + 1) by omega]
  rw [hlenA, array64_append, array64_cons, array64_nil, sep_emp, ← haddr]
  fperm hm'

/-- Real `MultiHeap` `malloc` framing on `LkLiveHeapInvCoreFramed rt H A`: allocates a fresh
`u64VecMem p cap old` into the caller's frame `(A.insert p cap, u64VecMem p cap old ⋆ F)`! -/
theorem lkLiveHeapInvCoreFramed_malloc_vec {rt n : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hn : 8 * n.toNat < 2 ^ 64)
    (hinv : (LkLiveHeapInvCoreFramed rt H A ⋆ F) m)
    (hOom : ∀ m', (LkLiveHeapInvCoreFramed rt H A ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ (p : BitVec 64) (cap : Nat) (old : List (BitVec 64)) (m' : Mem 64),
      p ≠ 0#64 → A p = none → 8 * n.toNat ≤ cap → cap < 2 ^ 64 → old.length = n.toNat →
      (LkLiveHeapInvCoreFramed rt H (A.insert p cap) ⋆ (u64VecMem p cap old ⋆ F)) m' →
      Q (p, ()) m') :
    c0MheapMallocSpec (rt, BitVec.ofNat 64 (8 * n.toNat), ()) m Q X := by
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hA, hm1⟩, hF⟩ := sep_iff.mp hinv
  have htop : (MultiHeapInv rt regs live ⋆
      ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq m2)) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq m2) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hm1, rfl⟩
    fperm t
  refine ⟨regs, live, (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq m2, htop,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', cap, _, hp0, _, hszLe, _, _, _, hfit, hnone, hm'⟩
  · apply hOom m'
    have hm2 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
        Eq m2) m' := by
      fperm hm'
    obtain ⟨mA, mB, hu', hd', hA', hB'⟩ := sep_iff.mp hm2
    subst hB'
    exact sep_iff.mpr ⟨mA, m2, hu', hd', ⟨regs, live, rm, addrs, hnd, hdom, hwf, hA, hA'⟩, hF⟩
  · have hApNone : A p = none := by
      cases hq : A p with
      | none => rfl
      | some c => have := (hA p c hq).1; rw [hnone] at this; cases this
    have hHpNone : H p = none := by
      cases hq : H p with
      | none => rfl
      | some o => have := (hwf p o hq).2.2.2.2.1; rw [hnone] at this; cases this
    have hMpdNe : ∀ q o mpD lcap, H q = some o → o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ p := by
      intro q o mpD lcap hqo hmp heq; subst heq
      have := ((hwf q o hqo).2.2.2.2.2.2.2 mpD lcap hmp).2.2
      rw [hnone] at this; cases this
    have hszNat : (BitVec.ofNat 64 (8 * n.toNat)).toNat = 8 * n.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    rw [hszNat] at hszLe
    have hcapLt : cap < 2 ^ 64 := by omega
    have hsplit : region p cap =
        (region p (8 * n.toNat) ⋆ region (p + BitVec.ofNat 64 (8 * n.toNat)) (cap - 8 * n.toNat)) :=
      (region_merge_eq (by omega) (by omega)).symm
    rw [hsplit] at hm'
    have hreg : (region p (8 * n.toNat) ⋆
        (MultiHeapInv rt regs' (live.insert p cap) ⋆
         region (p + BitVec.ofNat 64 (8 * n.toNat)) (cap - 8 * n.toNat) ⋆
         ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq m2))) m' := by fperm hm'
    obtain ⟨mR, mRest, huR, hdR, hReg, hRest⟩ := sep_iff.mp hreg
    obtain ⟨old, holdLen, hArr⟩ := region_to_array64 n.toNat (by omega) hReg
    have hcomb : (LkLiveHeapInvCoreFramed rt H (A.insert p cap) ⋆
        (u64VecMem p cap old ⋆ F)) m' := by
      have h1 : (array64 p old ⋆
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           region (p + BitVec.ofNat 64 (8 * n.toNat)) (cap - 8 * n.toNat) ⋆
           ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq m2))) m' :=
        sep_iff.mpr ⟨mR, mRest, huR, hdR, hArr, hRest⟩
      have hcore : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
          (u64VecMem p cap old ⋆ Eq m2)) m' := by
        unfold u64VecMem; rw [holdLen]; fperm h1
      obtain ⟨mC, mU, huC, hdC, hC, hU⟩ := sep_iff.mp hcore
      obtain ⟨mV, m2', huU, hdU, hV, h2'⟩ := sep_iff.mp hU
      subst h2'
      refine sep_iff.mpr ⟨mC, mU, huC, hdC, ?_, sep_iff.mpr ⟨mV, m2, huU, hdU, hV, hF⟩⟩
      refine ⟨regs', live.insert p cap, rm, addrs, hnd, hdom,
        fun q o hqo => ?_, fun q c hqc => ?_, hC⟩
      · have w := hwf q o hqo
        have hqp : q ≠ p := fun heq => by rw [heq, hHpNone] at hqo; cases hqo
        refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hqp, w.2.2.2.2.1],
          w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmp => ?_⟩
        have wm := w.2.2.2.2.2.2.2 mpD lcap hmp
        have hmpNe : mpD ≠ p := hMpdNe q o mpD lcap hqo hmp
        exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmpNe, wm.2.2]⟩
      · by_cases hqp : q = p
        · subst hqp; simp only [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
          exact ⟨AllocMap.insert_self live q cap, hHpNone, hMpdNe⟩
        · simp only [AllocMap.insert_ne _ hqp] at hqc
          have wa := hA q c hqc
          exact ⟨by simp [AllocMap.insert, hqp, wa.1], wa.2.1, wa.2.2⟩
    exact hOk p cap old m' hp0 hApNone hszLe hcapLt holdLen hcomb

/-- Real `MultiHeap` `free` framing on `LkLiveHeapInvCoreFramed rt H A`: frees `u64VecMem p cap xs`
back into `MultiHeapInv rt` and erases `p` from `A`! -/
theorem lkLiveHeapInvCoreFramed_free_vec {rt p : BitVec 64} {cap : Nat} {xs : List (BitVec 64)}
    {H : LkHeapMap} {A : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (hp0 : p ≠ 0#64) (hAp : A p = some cap) (hsz : 8 * xs.length ≤ cap) (hcap : cap < 2 ^ 64)
    (hinv : (LkLiveHeapInvCoreFramed rt H A ⋆ (u64VecMem p cap xs ⋆ F)) m)
    (hQ : ∀ m', (LkLiveHeapInvCoreFramed rt H (A.erase p) ⋆ F) m' → Q () m') :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  obtain ⟨m1, m23, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hA, hm1⟩, h23⟩ := sep_iff.mp hinv
  obtain ⟨mV, mF, hu2, hd2, hV, hF⟩ := sep_iff.mp h23
  have hRegV : region p cap mV := by
    unfold u64VecMem at hV
    have hr : (region p (8 * xs.length) ⋆
        region (p + BitVec.ofNat 64 (8 * xs.length)) (cap - 8 * xs.length)) mV :=
      sep_mono (fun _ hx => array64_to_region (by omega) hx) hV
    have hmerge : (region p (8 * xs.length) ⋆
        region (p + BitVec.ofNat 64 (8 * xs.length)) (cap - 8 * xs.length)) = region p cap :=
      region_merge_eq (by omega) (by omega)
    rw [hmerge] at hr; exact hr
  have hlp : live p = some cap := (hA p cap hAp).1
  have htop : (MultiHeapInv rt regs live ⋆ region p cap ⋆
      ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq mF)) m := by
    have t1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
        (region p cap ⋆ Eq mF)) m :=
      sep_iff.mpr ⟨m1, m23, hu, hd, hm1, sep_iff.mpr ⟨mV, mF, hu2, hd2, hRegV, rfl⟩⟩
    fperm t1
  refine ⟨regs, live, (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq mF, ?_⟩
  rw [ite_eq_right hp0]
  refine ⟨cap, hlp, htop, fun regs' m' _ hm' => hQ m' ?_⟩
  have hm2 : ((MultiHeapInv rt regs' (live.erase p) ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
      Eq mF) m' := by fperm hm'
  obtain ⟨mC, mF', hu', hd', hC, hF'⟩ := sep_iff.mp hm2
  subst hF'
  refine sep_iff.mpr ⟨mC, mF, hu', hd', ?_, hF⟩
  refine ⟨regs', live.erase p, rm, addrs, hnd, hdom, fun q o hqo => ?_, fun q c hqc => ?_, hC⟩
  · have w := hwf q o hqo
    have hqp : q ≠ p := fun heq => by rw [heq, (hA p cap hAp).2.1] at hqo; cases hqo
    refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, hqp, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmp => ?_⟩
    have wm := w.2.2.2.2.2.2.2 mpD lcap hmp
    have hmpNe : mpD ≠ p := (hA p cap hAp).2.2 q o mpD lcap hqo hmp
    exact ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hmpNe, wm.2.2]⟩
  · by_cases hqp : q = p
    · subst hqp; simp [AllocMap.erase_self] at hqc
    · simp only [AllocMap.erase_ne _ hqp] at hqc
      have wa := hA q c hqc
      exact ⟨by simp [AllocMap.erase, hqp, wa.1], wa.2.1, wa.2.2⟩

/-! ## 2. Pure Locally-Nameless `TrExprS` & Declarative CIC Metatheory Lemmas -/

/-- Locally-closed kernel expression (`structLooseBVarRange = 0`, matching Lean 4's TypeChecker
locally-nameless representation where local variables are `fvar`s, never loose `bvar`s). -/
@[expose] def lkExprLC (e : LkExpr) : Prop := e.structLooseBVarRange = 0

/-- Locally-closed `VExpr` denotation (`denVOf` + `lkExprLC eE`). -/
@[expose] def denVOfLc (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (denE : BitVec 64 → LkExpr → Prop) (Δ : VLCtx) (p : BitVec 64) (v : VExpr) : Prop :=
  ∃ eE, denE p eE ∧ lkExprLC eE ∧ TrExprS env lkenv lps Δ eE v

theorem denVOfLc_to_denVOf {env lkenv lps denE Δ p v}
    (h : denVOfLc env lkenv lps denE Δ p v) : denVOf env lkenv lps denE Δ p v :=
  let ⟨eE, hd, _, htr⟩ := h; ⟨eE, hd, htr⟩

/-- Freshness of an `fvar` name `fid` with respect to `Δ : VLCtx`. -/
@[expose] def vLCtxFreshFVar (Δ : VLCtx) (fid : LkName) : Prop :=
  ∀ entry ∈ Δ.entries, entry.1 ≠ some fid

/-- Context insertion of `(fv?, .vlam A)` below `b` binder entries (`k` `.vlam`s in `toVCtx`). -/
inductive VLCtxIns (fv? : Option LkName) (A : VExpr) :
    Nat → Nat → List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl) → Prop where
  | zero {es : List (Option LkName × VLocalDecl)} :
      (∀ fid, fv? = some fid → ∀ entry ∈ es, entry.1 ≠ some fid) →
      VLCtxIns fv? A 0 0 es ((fv?, .vlam A) :: es)
  | succLam {b k : Nat} {ty : VExpr} {es es' : List (Option LkName × VLocalDecl)} :
      VLCtxIns fv? A b k es es' →
      VLCtxIns fv? A (b + 1) (k + 1) ((none, .vlam ty) :: es) ((none, .vlam (ty.liftN 1 k)) :: es')
  | succLet {b k : Nat} {ty val : VExpr} {es es' : List (Option LkName × VLocalDecl)} :
      VLCtxIns fv? A b k es es' →
      VLCtxIns fv? A (b + 1) k ((none, .vlet ty val) :: es)
        ((none, .vlet (ty.liftN 1 k) (val.liftN 1 k)) :: es')

theorem VLCtxIns.toCtxLift {fv? A b k es es'} (h : VLCtxIns fv? A b k es es') :
    CtxLift k 1 (vLCtxToVCtx es) (vLCtxToVCtx es') := by
  induction h with
  | zero _ => exact CtxLift.zero (Δ := [A]) rfl
  | succLam _ ih => exact .succ ih
  | succLet _ ih => exact ih

private theorem vLCtxIns_lookupBVar {fv? A b k es es'} (h : VLCtxIns fv? A b k es es') :
    ∀ {i e'}, i < b → vLCtxLookupBVar es i = some e' →
      vLCtxLookupBVar es' i = some (e'.liftN 1 k) := by
  induction h with
  | zero _ => intro i _ hi; omega
  | @succLam b' k' ty es0 es0' _ ih =>
    intro i e' hi hlu
    cases i with
    | zero =>
      cases hlu
      have h0 : ¬ (k' + 1 ≤ 0) := Nat.not_succ_le_zero k'
      simp [vLCtxLookupBVar, VExpr.liftN, h0]
    | succ j =>
      simp only [vLCtxLookupBVar] at hlu ⊢
      cases hm : vLCtxLookupBVar es0 j with
      | none => rw [hm] at hlu; cases hlu
      | some r =>
        rw [hm] at hlu; cases hlu
        rw [ih (Nat.lt_of_succ_lt_succ hi) hm]
        simp only [Option.map_some, Option.some.injEq]
        exact (VExpr.liftN_liftN_comm r 1 1 0 k' (Nat.zero_le k')).symm
  | @succLet b' k' ty val _ _ _ ih =>
    intro i e' hi hlu
    cases i with
    | zero => cases hlu; rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hi) hlu

private theorem vLCtxLookupFVar_mem {es : List (Option LkName × VLocalDecl)} {id : LkName}
    {e' : VExpr} (h : vLCtxLookupFVar es id = some e') : ∃ d, (some id, d) ∈ es := by
  induction es generalizing e' with
  | nil => cases h
  | cons entry rest ih =>
    rcases entry with ⟨fv?, d⟩
    cases d with
    | vlam ty =>
      cases fv? with
      | none =>
        simp only [vLCtxLookupFVar] at h
        cases hm : vLCtxLookupFVar rest id with
        | none => rw [hm] at h; cases h
        | some r =>
          obtain ⟨d0, hd0⟩ := ih hm; exact ⟨d0, List.mem_cons_of_mem _ hd0⟩
      | some fv =>
        simp only [vLCtxLookupFVar] at h
        split at h
        · next heq => rw [eq_of_beq heq]; exact ⟨.vlam ty, List.mem_cons_self⟩
        · cases hm : vLCtxLookupFVar rest id with
          | none => rw [hm] at h; cases h
          | some r =>
            obtain ⟨d0, hd0⟩ := ih hm; exact ⟨d0, List.mem_cons_of_mem _ hd0⟩
    | vlet ty val =>
      cases fv? with
      | none => obtain ⟨d0, hd0⟩ := ih h; exact ⟨d0, List.mem_cons_of_mem _ hd0⟩
      | some fv =>
        simp only [vLCtxLookupFVar] at h
        split at h
        · next heq => rw [eq_of_beq heq]; exact ⟨.vlet ty val, List.mem_cons_self⟩
        · obtain ⟨d0, hd0⟩ := ih h; exact ⟨d0, List.mem_cons_of_mem _ hd0⟩

private theorem vLCtxIns_lookupFVar {fv? A b k es es'} (h : VLCtxIns fv? A b k es es') :
    ∀ {id e'}, vLCtxLookupFVar es id = some e' → vLCtxLookupFVar es' id = some (e'.liftN 1 k) := by
  induction h with
  | @zero es0 hfresh =>
    intro id e' hlu
    cases fv? with
    | none => simp [vLCtxLookupFVar, hlu]
    | some fid =>
      have hne : (fid == id) = false := by
        obtain ⟨d, hd⟩ := vLCtxLookupFVar_mem hlu
        have hne' : some id ≠ some fid := hfresh fid rfl (some id, d) hd
        exact beq_false_of_ne (fun heq => hne' (by rw [heq]))
      simp [vLCtxLookupFVar, hne, hlu]
  | @succLam b' k' ty es0 es0' _ ih =>
    intro id e' hlu
    simp only [vLCtxLookupFVar] at hlu ⊢
    cases hm : vLCtxLookupFVar es0 id with
    | none => rw [hm] at hlu; cases hlu
    | some r =>
      rw [hm] at hlu; cases hlu
      rw [ih hm]; simp only [Option.map_some, Option.some.injEq]
      exact (VExpr.liftN_liftN_comm r 1 1 0 k' (Nat.zero_le k')).symm
  | @succLet b' k' ty val _ _ _ ih =>
    intro id e' hlu
    exact ih hlu

private theorem vExpr_liftN_lams (n k : Nat) (tys : List VExpr) (body : VExpr) :
    (VExpr.lams tys body).liftN n k =
      VExpr.lams (tys.mapIdx fun i t => t.liftN n (k + i)) (body.liftN n (k + tys.length)) := by
  induction tys generalizing k with
  | nil => simp [VExpr.lams]
  | cons ty rest ih =>
    rw [List.mapIdx_cons]
    simp only [VExpr.lams, List.foldr_cons, VExpr.liftN, Nat.add_zero, List.length_cons]
    congr 1
    have hrec := ih (k + 1)
    simp only [VExpr.lams] at hrec
    rw [hrec]
    have hlen : k + 1 + rest.length = k + (rest.length + 1) := by omega
    rw [hlen]; congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_mapIdx]
    have hidx : k + 1 + i = k + (i + 1) := by omega
    rw [hidx]

private theorem vExpr_hasBVar_liftN_ge {e : VExpr} {n k j : Nat} (hjk : j < k) :
    (e.liftN n k).hasBVar j = e.hasBVar j := by
  induction e generalizing k j with
  | bvar i =>
    simp only [VExpr.liftN]
    split
    · next hki =>
      have h1 : (i + n == j) = false := beq_false_of_ne (by omega)
      have h2 : (i == j) = false := beq_false_of_ne (by omega)
      simp [VExpr.hasBVar, h1, h2]
    · rfl
  | sort _ | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, VExpr.hasBVar, ihf hjk, iha hjk]
  | lam ty b iht ihb | forallE ty b iht ihb =>
    simp [VExpr.liftN, VExpr.hasBVar, iht hjk, ihb (Nat.succ_lt_succ hjk)]

private theorem trProjPeelParams_liftN {env : SpecVEnv} {U k n : Nat} {Γ Γ' : List VExpr}
    {r rOut : VExpr} {ps : List VExpr} (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TrProjPeelParams env U Γ r ps rOut) :
    TrProjPeelParams env U Γ' (r.liftN n k) (ps.map (fun p => p.liftN n k)) (rOut.liftN n k) := by
  induction h with
  | nil => exact .nil
  | @cons r0 dom body p ps' rOut' u hdeq hp _ ih =>
    have hdL := hdeq.liftN hcl hl
    have hpL := hp.liftN hcl hl
    simp only [VExpr.liftN] at hdL
    rw [VExpr.liftN_inst_le body p n 0 k (Nat.zero_le k), Nat.sub_zero] at ih
    exact .cons hdL hpL ih

private theorem isRecProjApp_liftN {env : SpecVEnv} {U k n : Nat} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields curIdx : Nat} {s : VLevel} {projE projTy : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : IsRecProjApp env U Γ I ls params idxs e' isRec nfields curIdx s projE projTy) :
    IsRecProjApp env U Γ' I ls (params.map (fun x => x.liftN n k))
      (idxs.map (fun x => x.liftN n k)) (e'.liftN n k) isRec nfields curIdx s
      (projE.liftN n k) (projTy.liftN n k) := by
  rcases h with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
    hrc, hls, hlen, hwf, hmd, hmeq, hmdef, hlt, hft, hih, hmin, hpeq, hty⟩
  let mDom' := mDom.mapIdx fun i t => t.liftN n (k + i)
  let mBody' := mBody.liftN n (k + mDom.length)
  let fTys' := fTys.mapIdx fun i t => t.liftN n (k + i)
  let ihTys' := ihTys.mapIdx fun i t => t.liftN n (k + fTys.length + i)
  have hml : motive.liftN n k = VExpr.lams mDom' mBody' := by rw [hmeq, vExpr_liftN_lams]
  have hminL : minor.liftN n k =
      VExpr.lams (fTys' ++ ihTys') (.bvar (ihTys'.length + (nfields - 1 - curIdx))) := by
    rw [hmin, vExpr_liftN_lams]
    have hbv : ¬ (k + (fTys ++ ihTys).length ≤ ihTys.length + (nfields - 1 - curIdx)) := by
      simp only [List.length_append]; omega
    have hbvEq : (VExpr.bvar (ihTys.length + (nfields - 1 - curIdx))).liftN n
        (k + (fTys ++ ihTys).length) = .bvar (ihTys'.length + (nfields - 1 - curIdx)) := by
      simp only [VExpr.liftN, hbv, ↓reduceIte, ihTys', List.length_mapIdx]
    rw [hbvEq]; congr 1
    apply List.ext_getElem (by simp [fTys', ihTys'])
    intro i hi1 hi2
    simp only [List.getElem_mapIdx]
    have hfl : fTys'.length = fTys.length := List.length_mapIdx
    by_cases hif : i < fTys.length
    · rw [List.getElem_append_left hif, List.getElem_append_left (by omega)]
      dsimp only [fTys']; rw [List.getElem_mapIdx]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hif),
        List.getElem_append_right (by omega)]
      dsimp only [ihTys']; rw [List.getElem_mapIdx]
      congr 1
      · congr 1; omega
      · omega
  refine ⟨rci, recLs, motive.liftN n k, minor.liftN n k, mDom', mBody', fTys', ihTys',
    hrc, hls, hlen, hwf, by simp [mDom', hmd], hml, ?_, hlt, by simp [fTys', hft],
    fun hr => by simp [ihTys', hih hr], hminL, ?_, hty.liftN hcl hl⟩
  · have hm' := hmdef.liftN hcl hl
    simpa only [VExpr.liftN_apps, VExpr.liftN, List.map_append, List.map_singleton] using hm'
  · rw [hpeq, VExpr.liftN_apps]; simp [VExpr.liftN]

private theorem trProjFields_liftN {env : SpecVEnv} {U k n : Nat} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields curIdx rem : Nat} {isPropType : Prop} {r projE projTy : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType r curIdx rem
      projE projTy) :
    TrProjFields env U Γ' I ls (params.map (fun x => x.liftN n k))
      (idxs.map (fun x => x.liftN n k)) (e'.liftN n k) isRec nfields isPropType
      (r.liftN n k) curIdx rem (projE.liftN n k) (projTy.liftN n k) := by
  induction h with
  | done hdeq hdom hguard hrec =>
    have hdL := hdeq.liftN hcl hl; simp only [VExpr.liftN] at hdL
    exact .done hdL (hdom.liftN hcl hl) (fun hp => (hguard hp).liftN hcl hl)
      (isRecProjApp_liftN hcl hl hrec)
  | @stepNonDep r0 dom body curIdx rem projE projTy u hdeq hnb _ ih =>
    have hdL := hdeq.liftN hcl hl; simp only [VExpr.liftN] at hdL
    rw [VExpr.liftN_inst_le body (.sort .zero) n 0 k (Nat.zero_le k), Nat.sub_zero] at ih
    exact .stepNonDep hdL (by rw [vExpr_hasBVar_liftN_ge (Nat.zero_lt_succ k)]; exact hnb) ih
  | @stepDep r0 dom body projCur curIdx rem projE projTy u s hdeq hb hdom hguard hrec _ ih =>
    have hdL := hdeq.liftN hcl hl; simp only [VExpr.liftN] at hdL
    rw [VExpr.liftN_inst_le body projCur n 0 k (Nat.zero_le k), Nat.sub_zero] at ih
    exact .stepDep hdL (by rw [vExpr_hasBVar_liftN_ge (Nat.zero_lt_succ k)]; exact hb)
      (hdom.liftN hcl hl) (fun hp => (hguard hp).liftN hcl hl)
      (isRecProjApp_liftN hcl hl hrec) ih

private theorem trProj_liftN {env : SpecVEnv} {lkenv : LkEnv} {U k n : Nat} {Γ Γ' : List VExpr}
    {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hcl : env.Closed) (hl : CtxLift k n Γ Γ')
    (h : TrProj env lkenv U Γ sname idx e' eTy projE projTy) :
    TrProj env lkenv U Γ' sname idx (e'.liftN n k) (eTy.liftN n k)
      (projE.liftN n k) (projTy.liftN n k) := by
  rcases h with ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hdeq, hpeel, hfields⟩
  have hclC : (cci.type.instL ls).ClosedN k :=
    VExpr.closedN_mono (Nat.zero_le k) (VExpr.closedN_instL (hcl.1 _ _ h7).2)
  have hpeel' := trProjPeelParams_liftN hcl hl hpeel
  rw [VExpr.liftN_closed hclC] at hpeel'
  have hdeq' := hdeq.liftN hcl hl
  simp only [VExpr.liftN_apps, VExpr.liftN, List.map_append] at hdeq'
  exact ⟨iv, ctorNm, cv, cci, ls, params.map (fun x => x.liftN n k),
    idxs.map (fun x => x.liftN n k), uTy, rFields.liftN n k,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, by simp [h10], by simp [h11],
    hdeq', hpeel', trProjFields_liftN hcl hl hfields⟩

private theorem trExprS_ins_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fv? : Option LkName} {A : VExpr} (hcl : env.Closed)
    {Δ : VLCtx} {e : LkExpr} {e' : VExpr} (htr : TrExprS env lkenv lps Δ e e') :
    ∀ {b k} {es' : List (Option LkName × VLocalDecl)},
      e.structLooseBVarRange ≤ b → VLCtxIns fv? A b k Δ.entries es' →
      TrExprS env lkenv lps ⟨es'⟩ e (e'.liftN 1 k) := by
  induction htr with
  | @bvar Δ0 i e' hlu =>
    intro b k es' hbv hins
    exact .bvar (vLCtxIns_lookupBVar hins
      (by dsimp [LkExpr.structLooseBVarRange] at hbv; omega) hlu)
  | @fvar Δ0 id e' hlu =>
    intro b k es' _ hins
    exact .fvar (vLCtxIns_lookupFVar hins hlu)
  | sort hu => intro _ _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro b k es' hbv hins
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    exact .app (ihf (Nat.le_trans (Nat.le_max_left _ _) hbv) hins)
      (iha (Nat.le_trans (Nat.le_max_right _ _) hbv) hins)
  | lam _ _ iht ihb =>
    intro b k es' hbv hins
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    exact .lam (iht (Nat.le_trans (Nat.le_max_left _ _) hbv) hins)
      (ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega) (.succLam hins))
  | forallE _ _ iht ihb =>
    intro b k es' hbv hins
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    exact .forallE (iht (Nat.le_trans (Nat.le_max_left _ _) hbv) hins)
      (ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega) (.succLam hins))
  | @letE Δ0 nm ty val body nd ty' val' body' u _ _ htyT hvalT _ iht ihv ihb =>
    intro b k es' hbv hins
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    have hclift := hins.toCtxLift
    exact .letE
      (iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv) hins)
      (ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv) hins)
      (htyT.liftN hcl hclift) (hvalT.liftN hcl hclift)
      (ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega) (.succLet hins))
  | @lit Δ0 l =>
    intro b k es' _ _
    have hcl0 : (trLit l).ClosedN k := by
      cases l with
      | natVal n => exact (trNatLit_wf lps.length k n).2
      | strVal bs => exact (trStrLit_wf lps.length k bs).2
    rw [VExpr.liftN_closed hcl0]; exact .lit
  | mdata _ ihe =>
    intro b k es' hbv hins
    exact .mdata (ihe hbv hins)
  | @proj Δ0 sn idx e e' eTy projE projTy _ heT hpr ihe =>
    intro b k es' hbv hins
    have hclift := hins.toCtxLift
    exact .proj (ihe hbv hins) (heT.liftN hcl hclift) (trProj_liftN hcl hclift hpr)

/-- **Locally-closed `TrExprS` weakening (`trExprS_pushLam_of_lc`):** pushing `(fv?, .vlam A)`
(with `fv?` fresh in `Δ`) lifts any locally-closed `e` (`lkExprLC e`) by `VExpr.liftN 1 0`! -/
theorem trExprS_pushLam_of_lc {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {fv? : Option LkName} {A : VExpr} {e : LkExpr} {e' : VExpr}
    (hcl : env.Closed) (hlc : lkExprLC e) (hfresh : ∀ fid, fv? = some fid → vLCtxFreshFVar Δ fid)
    (htr : TrExprS env lkenv lps Δ e e') :
    TrExprS env lkenv lps (Δ.pushLam fv? A) e (e'.liftN 1 0) :=
  trExprS_ins_aux hcl htr (Nat.le_of_eq hlc) (.zero hfresh)

/-- Opening relation pairing `(none, .vlam A)` at binder depth `off` with `(some fid, .vlam A)`. -/
inductive VLCtxOpen (fid : LkName) :
    Nat → List (Option LkName × VLocalDecl) → List (Option LkName × VLocalDecl) → Prop where
  | zero {A : VExpr} {es : List (Option LkName × VLocalDecl)} :
      (∀ entry ∈ es, entry.1 ≠ some fid) →
      VLCtxOpen fid 0 ((none, .vlam A) :: es) ((some fid, .vlam A) :: es)
  | succLam {off : Nat} {ty : VExpr} {es1 es2 : List (Option LkName × VLocalDecl)} :
      VLCtxOpen fid off es1 es2 →
      VLCtxOpen fid (off + 1) ((none, .vlam ty) :: es1) ((none, .vlam ty) :: es2)
  | succLet {off : Nat} {ty val : VExpr} {es1 es2 : List (Option LkName × VLocalDecl)} :
      VLCtxOpen fid off es1 es2 →
      VLCtxOpen fid (off + 1) ((none, .vlet ty val) :: es1) ((none, .vlet ty val) :: es2)

private theorem vLCtxOpen_toVCtx {fid off es1 es2} (h : VLCtxOpen fid off es1 es2) :
    vLCtxToVCtx es1 = vLCtxToVCtx es2 := by
  induction h with
  | zero _ => rfl
  | succLam _ ih => simp [vLCtxToVCtx, ih]
  | succLet _ ih => simp [vLCtxToVCtx, ih]

private theorem vLCtxOpen_bvar_lt {fid off es1 es2} (h : VLCtxOpen fid off es1 es2) :
    ∀ {i}, i < off → vLCtxLookupBVar es1 i = vLCtxLookupBVar es2 i := by
  induction h with
  | zero _ => intro i hi; omega
  | succLam _ ih =>
    intro i hi; cases i with
    | zero => rfl
    | succ j => simp [vLCtxLookupBVar, ih (Nat.lt_of_succ_lt_succ hi)]
  | succLet _ ih =>
    intro i hi; cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem vLCtxOpen_bvar_eq {fid off es1 es2} (h : VLCtxOpen fid off es1 es2) :
    vLCtxLookupBVar es1 off = vLCtxLookupFVar es2 fid := by
  induction h with
  | zero _ => simp [vLCtxLookupBVar, vLCtxLookupFVar]
  | succLam _ ih => simp [vLCtxLookupBVar, vLCtxLookupFVar, ih]
  | succLet _ ih => simp [vLCtxLookupBVar, vLCtxLookupFVar, ih]

private theorem vLCtxOpen_fvar {fid off es1 es2} (h : VLCtxOpen fid off es1 es2) :
    ∀ {id e'}, vLCtxLookupFVar es1 id = some e' → vLCtxLookupFVar es2 id = some e' := by
  induction h with
  | zero hfresh =>
    intro id e' hlu
    simp only [vLCtxLookupFVar] at hlu ⊢
    cases hm : vLCtxLookupFVar _ id with
    | none => rw [hm] at hlu; cases hlu
    | some r =>
      obtain ⟨d, hd⟩ := vLCtxLookupFVar_mem hm
      have hne : (fid == id) = false :=
        beq_false_of_ne (fun heq => hfresh (some id, d) hd (by rw [heq]))
      rw [hm] at hlu; simp [hne, hlu]
  | @succLam off' ty es1' es2' _ ih =>
    intro id e' hlu
    simp only [vLCtxLookupFVar] at hlu ⊢
    cases hm : vLCtxLookupFVar es1' id with
    | none => rw [hm] at hlu; cases hlu
    | some r => rw [hm] at hlu; rw [ih hm]; exact hlu
  | succLet _ ih => intro id e' hlu; exact ih hlu

private theorem trExprS_open_aux {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {fid : LkName} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprS env lkenv lps Δ e e') :
    ∀ {off} {es2 : List (Option LkName × VLocalDecl)},
      e.structLooseBVarRange ≤ off + 1 → VLCtxOpen fid off Δ.entries es2 →
      TrExprS env lkenv lps ⟨es2⟩ (e.instantiatePure off [.fvar fid] false) e' := by
  induction htr with
  | @bvar Δ0 i e' hlu =>
    intro off es2 hbv hop
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : i < off
    · rw [ite_eq_left hlt]; exact .bvar ((vLCtxOpen_bvar_lt hop hlt).symm.trans hlu)
    · rw [ite_eq_right hlt]
      have heq : i = off := by omega
      subst heq
      have hsub : i - i = 0 := Nat.sub_self i
      simp only [hsub, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hlft : (if i = 0 then LkExpr.fvar fid else (LkExpr.fvar fid).liftLooseBVarsPure 0 i) =
          .fvar fid := by
        split
        · rfl
        · unfold LkExpr.liftLooseBVarsPure; split <;> rfl
      rw [hlft]
      exact .fvar ((vLCtxOpen_bvar_eq hop).symm.trans hlu)
  | @fvar Δ0 id e' hlu =>
    intro off es2 _ hop
    exact .fvar (vLCtxOpen_fvar hop hlu)
  | sort hu => intro _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro off es2 hbv hop
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    exact .app (ihf (Nat.le_trans (Nat.le_max_left _ _) hbv) hop)
      (iha (Nat.le_trans (Nat.le_max_right _ _) hbv) hop)
  | lam _ _ iht ihb =>
    intro off es2 hbv hop
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    exact .lam (iht (Nat.le_trans (Nat.le_max_left _ _) hbv) hop)
      (ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega) (.succLam hop))
  | forallE _ _ iht ihb =>
    intro off es2 hbv hop
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    exact .forallE (iht (Nat.le_trans (Nat.le_max_left _ _) hbv) hop)
      (ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega) (.succLam hop))
  | @letE Δ0 nm ty val body nd ty' val' body' u _ _ htyT hvalT _ iht ihv ihb =>
    intro off es2 hbv hop
    dsimp only [LkExpr.structLooseBVarRange] at hbv
    have hvc := vLCtxOpen_toVCtx hop
    exact .letE
      (iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv) hop)
      (ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv) hop)
      (by simpa [VLCtx.toVCtx, hvc] using htyT) (by simpa [VLCtx.toVCtx, hvc] using hvalT)
      (ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega) (.succLet hop))
  | lit => intro _ _ _ _; exact .lit
  | mdata _ ihe => intro off es2 hbv hop; exact .mdata (ihe hbv hop)
  | @proj Δ0 sn idx e e' eTy projE projTy _ heT hpr ihe =>
    intro off es2 hbv hop
    have hvc := vLCtxOpen_toVCtx hop
    exact .proj (ihe hbv hop) (by simpa [VLCtx.toVCtx, hvc] using heT)
      (by simpa [VLCtx.toVCtx, hvc] using hpr)

/-- **Binder opening with a fresh `fvar` (`trExprS_open_fvar`):** instantiating `.bvar 0` in a
binder body (`body.structLooseBVarRange ≤ 1`) with fresh `.fvar fid` preserves the EXACT `VExpr`
`body'` in `Δ.pushLam (some fid) A`! -/
theorem trExprS_open_fvar {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {fid : LkName} {A : VExpr} {body : LkExpr} {body' : VExpr}
    (hfresh : vLCtxFreshFVar Δ fid) (hbv : body.structLooseBVarRange ≤ 1)
    (htr : TrExprS env lkenv lps (Δ.pushLam none A) body body') :
    TrExprS env lkenv lps (Δ.pushLam (some fid) A)
      (body.instantiatePure 0 [.fvar fid] false) body' :=
  trExprS_open_aux htr hbv (.zero hfresh)

/-- Opening a binder body (`structLooseBVarRange ≤ off + 1`) with an `fvar` lowers loose bvars
to `≤ off`. -/
theorem lc_of_open_fvar {e : LkExpr} {fid : LkName} :
    ∀ {off}, e.structLooseBVarRange ≤ off + 1 →
      (e.instantiatePure off [.fvar fid] false).structLooseBVarRange ≤ off := by
  induction e with
  | bvar i =>
    intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
    unfold LkExpr.instantiatePure; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : i < off
    · rw [ite_eq_left hlt]; dsimp only [LkExpr.structLooseBVarRange]; omega
    · rw [ite_eq_right hlt]
      have heq : i = off := by omega
      subst heq
      have hsub : i - i = 0 := Nat.sub_self i
      simp only [hsub, List.length_singleton, Nat.zero_lt_one, ↓reduceIte,
        List.getD, List.getElem?_cons_zero, Option.getD_some]
      have hlft : (if i = 0 then LkExpr.fvar fid else (LkExpr.fvar fid).liftLooseBVarsPure 0 i) =
          .fvar fid := by
        split
        · rfl
        · unfold LkExpr.liftLooseBVarsPure; split <;> rfl
      rw [hlft]; exact Nat.zero_le _
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _ _; exact Nat.zero_le _
  | app f a ihf iha =>
    intro off hbv; dsimp only [LkExpr.structLooseBVarRange, LkExpr.instantiatePure] at hbv ⊢
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact Nat.max_le.mpr ⟨ihf (Nat.le_trans (Nat.le_max_left _ _) hbv),
      iha (Nat.le_trans (Nat.le_max_right _ _) hbv)⟩
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro off hbv; dsimp only [LkExpr.structLooseBVarRange, LkExpr.instantiatePure] at hbv ⊢
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine Nat.max_le.mpr ⟨iht (Nat.le_trans (Nat.le_max_left _ _) hbv), ?_⟩
    have := ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
    omega
  | letE _ t v b _ iht ihv ihb =>
    intro off hbv; dsimp only [LkExpr.structLooseBVarRange, LkExpr.instantiatePure] at hbv ⊢
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv),
       ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv)⟩, ?_⟩
    have := ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
    omega
  | mdata _ e ihe | proj _ _ e ihe =>
    intro off hbv; dsimp only [LkExpr.structLooseBVarRange, LkExpr.instantiatePure] at hbv ⊢
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; exact ihe hbv

/-- `LkExpr.eqv` preserves `TrExprS` identically (since `TrExprS` erases binder names, `BinderInfo`,
and `mdata`). -/
theorem trExprS_of_eqv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {a b : LkExpr} {v : VExpr} (heqv : a.eqv b = true)
    (h : TrExprS env lkenv lps Δ a v) : TrExprS env lkenv lps Δ b v := by
  induction h generalizing b with
  | bvar hlu =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .bvar hlu
  | fvar hlu =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .fvar hlu
  | sort hu =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .sort hu
  | const hus =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    rcases heqv with ⟨rfl, rfl⟩; exact .const hus
  | app _ _ ihf iha =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .app (ihf heqv.1) (iha heqv.2)
  | lam _ _ iht ihb =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .lam (iht heqv.1) (ihb heqv.2)
  | forallE _ _ iht ihb =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .forallE (iht heqv.1) (ihb heqv.2)
  | letE _ _ htyT hvalT _ iht ihv ihb =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .letE (iht heqv.1.1.2) (ihv heqv.1.2) htyT hvalT (ihb heqv.2)
  | lit =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    subst heqv; exact .lit
  | mdata _ ihe =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    exact .mdata (ihe heqv.2)
  | proj _ heT hpr ihe =>
    cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at heqv
    rcases heqv with ⟨⟨rfl, rfl⟩, he⟩
    exact .proj (ihe he) heT hpr

/-- `LkExpr.instantiatePure` on `e` with `structLooseBVarRange ≤ off` is the identity. -/
theorem lkExpr_instPure_of_lc {e : LkExpr} {subst : List LkExpr} {rev : Bool} :
    ∀ {off}, e.structLooseBVarRange ≤ off → e.instantiatePure off subst rev = e := by
  cases subst with
  | nil => intro _ _; unfold LkExpr.instantiatePure; rfl
  | cons s0 ss =>
    induction e with
    | bvar i =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_left (by omega)]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro _ _; unfold LkExpr.instantiatePure; rfl
    | app f a ihf iha =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact ihf (Nat.le_trans (Nat.le_max_left _ _) hbv)
      · exact iha (Nat.le_trans (Nat.le_max_right _ _) hbv)
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact iht (Nat.le_trans (Nat.le_max_left _ _) hbv)
      · exact ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
    | letE _ t v b _ iht ihv ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv)
      · exact ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv)
      · exact ihb (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
    | mdata _ e ihe | proj _ _ e ihe =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact ihe hbv

/-- `dont_care` prefix irrelevance: `e.instantiatePure off (pref ++ tail) true` depends only on
`tail` whenever `e.structLooseBVarRange ≤ off + tail.length`! -/
theorem lkExpr_instRev_drop {e : LkExpr} {pref tail : List LkExpr} :
    ∀ {off}, e.structLooseBVarRange ≤ off + tail.length →
      e.instantiatePure off (pref ++ tail) true = e.instantiatePure off tail true := by
  cases tail with
  | nil =>
    intro off hbv
    simp only [List.length_nil, Nat.add_zero] at hbv
    rw [lkExpr_instPure_of_lc hbv, lkExpr_instPure_of_lc hbv]
  | cons t0 ts =>
    have hne : (pref ++ t0 :: ts).isEmpty = false := by cases pref <;> rfl
    induction e with
    | bvar i =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < off
      · rw [ite_eq_left hlt, ite_eq_left hlt]
      · rw [ite_eq_right hlt, ite_eq_right hlt]
        have hr1 : i - off < (pref ++ t0 :: ts).length := by
          simp only [List.length_append, List.length_cons] at hbv ⊢; omega
        have hr2 : i - off < (t0 :: ts).length := by
          simp only [List.length_cons] at hbv ⊢; omega
        rw [ite_eq_left hr1, ite_eq_left hr2]
        have hidx : (pref ++ t0 :: ts).length - 1 - (i - off) =
            pref.length + ((t0 :: ts).length - 1 - (i - off)) := by
          simp only [List.length_append, List.length_cons] at hr2 ⊢; omega
        simp only [List.getD, hidx, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro _ _; unfold LkExpr.instantiatePure
      simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    | app f a ihf iha =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact ihf (Nat.le_trans (Nat.le_max_left _ _) hbv)
      · exact iha (Nat.le_trans (Nat.le_max_right _ _) hbv)
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact iht (Nat.le_trans (Nat.le_max_left _ _) hbv)
      · exact ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
    | letE _ t v b _ iht ihv ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1
      · exact iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv)
      · exact ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv)
      · exact ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
    | mdata _ e ihe | proj _ _ e ihe =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      unfold LkExpr.instantiatePure
      simp only [hne, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact ihe hbv

private theorem lkExpr_instPure_singleton_rev (e v : LkExpr) :
    ∀ off, e.instantiatePure off [v] true = e.instantiatePure off [v] false := by
  induction e with
  | bvar i =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    by_cases hlt : i < off
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      by_cases h1 : i - off < 1
      · have hz : i - off = 0 := by omega
        rw [ite_eq_left h1, ite_eq_left h1]; simp [hz]
      · rw [ite_eq_right h1, ite_eq_right h1]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app f a ihf iha =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [iht, ihb]
  | letE _ t v0 b _ iht ihv ihb =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [iht, ihv, ihb]
  | mdata _ e ihe | proj _ _ e ihe =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; rw [ihe]

/-- Key `instantiateRev` decomposition for `is_def_eq_binding`: replacing `.bvar 0` by `.fvar fid`
and then `rev`-instantiating by `subst` equals `rev`-instantiating by `subst ++ [.fvar fid]`! -/
theorem lkExpr_instRev_snoc_fvar {e : LkExpr} {subst : List LkExpr} {fid : LkName} :
    ∀ {off}, e.structLooseBVarRange ≤ off + (subst.length + 1) →
      e.instantiatePure off (subst ++ [LkExpr.fvar fid]) true =
      (e.instantiatePure off [LkExpr.fvar fid] false).instantiatePure off subst true := by
  have hliftFvar : ∀ k, (LkExpr.fvar fid).liftLooseBVarsPure 0 k = LkExpr.fvar fid := fun k => by
    unfold LkExpr.liftLooseBVarsPure; split <;> rfl
  cases subst with
  | nil =>
    intro off _
    rw [List.nil_append, lkExpr_instPure_singleton_rev]
    let x := e.instantiatePure off [LkExpr.fvar fid] false
    change x = x.instantiatePure off [] true
    unfold LkExpr.instantiatePure; rfl
  | cons s0 ss =>
    induction e with
    | bvar i =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      simp only [LkExpr.instantiatePure, List.cons_append, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < off
      · simp only [hlt, ↓reduceIte, LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i = off
        · subst heq
          have hsub : i - i = 0 := Nat.sub_self i
          have hlen : (s0 :: (ss ++ [LkExpr.fvar fid])).length = (s0 :: ss).length + 1 := by simp
          have hget : (s0 :: (ss ++ [LkExpr.fvar fid]))[(s0 :: ss).length]? =
              some (LkExpr.fvar fid) := by
            have : s0 :: (ss ++ [LkExpr.fvar fid]) = (s0 :: ss) ++ [LkExpr.fvar fid] := rfl
            rw [this, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          simp only [hsub, hlen, Nat.zero_lt_succ, List.length_singleton, ↓reduceIte,
            Nat.sub_zero, Nat.add_sub_cancel, List.getD,
            List.getElem?_cons_zero, Option.getD_some, hget]
          have hl1 : (if i = 0 then LkExpr.fvar fid else (LkExpr.fvar fid).liftLooseBVarsPure 0 i) =
              LkExpr.fvar fid := by
            split
            · rfl
            · exact hliftFvar i
          rw [hl1]
          simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        · have hrel1 : ¬ (i - off < 1) := by omega
          have hrelS : i - off < (s0 :: (ss ++ [LkExpr.fvar fid])).length := by
            simp only [List.length_cons, List.length_append] at hbv ⊢; omega
          simp only [hrelS, hrel1, List.length_singleton, ↓reduceIte, LkExpr.instantiatePure,
            List.isEmpty_cons, Bool.false_eq_true]
          have hni : ¬ (i - 1 < off) := by omega
          have hrel2 : i - 1 - off < (s0 :: ss).length := by
            simp only [List.length_cons] at hbv ⊢; omega
          simp only [hni, hrel2, ↓reduceIte]
          have hidx : (s0 :: (ss ++ [LkExpr.fvar fid])).length - 1 - (i - off) =
              (s0 :: ss).length - 1 - (i - 1 - off) := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hbv ⊢; omega
          have hltL : (s0 :: ss).length - 1 - (i - 1 - off) < (s0 :: ss).length := by
            simp only [List.length_cons]; omega
          have hget : (s0 :: (ss ++ [LkExpr.fvar fid]))[(s0 :: ss).length - 1 - (i - 1 - off)]? =
              (s0 :: ss)[(s0 :: ss).length - 1 - (i - 1 - off)]? := by
            have : s0 :: (ss ++ [LkExpr.fvar fid]) = (s0 :: ss) ++ [LkExpr.fvar fid] := rfl
            rw [this, List.getElem?_append_left hltL]
          simp only [List.getD, hidx, hget]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro _ _; simp only [LkExpr.instantiatePure, List.cons_append, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
    | app f a ihf iha =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := ihf (Nat.le_trans (Nat.le_max_left _ _) hbv)
      have h2 := iha (Nat.le_trans (Nat.le_max_right _ _) hbv)
      simp only [LkExpr.instantiatePure, List.cons_append, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, h2]
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := iht (Nat.le_trans (Nat.le_max_left _ _) hbv)
      have h2 := ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
      simp only [LkExpr.instantiatePure, List.cons_append, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, h2]
    | letE _ t v b _ iht ihv ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv)
      have h2 := ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv)
      have h3 := ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
      simp only [LkExpr.instantiatePure, List.cons_append, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    | mdata _ e ihe | proj _ _ e ihe =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := ihe hbv
      simp only [LkExpr.instantiatePure, List.cons_append, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [h1]

/-- Commutation of `instantiatePure 1 subst true` (under a binder) followed by
`instantiatePure 0 [.fvar fid] false` with `instantiatePure 0 (subst ++ [.fvar fid]) true`! -/
theorem lkExpr_instRev_snoc_fvar_under {e : LkExpr} {pref : List LkExpr} {fids : List LkName}
    {fid : LkName} :
    ∀ {off}, e.structLooseBVarRange ≤ off + (fids.length + 1) →
      e.instantiatePure off ((pref ++ fids.map LkExpr.fvar) ++ [LkExpr.fvar fid]) true =
      (e.instantiatePure (off + 1) (pref ++ fids.map LkExpr.fvar) true).instantiatePure off
        [LkExpr.fvar fid] false := by
  have hliftFvar : ∀ (id : LkName) (k : Nat),
      (LkExpr.fvar id).liftLooseBVarsPure 0 k = LkExpr.fvar id := fun _ _ => by
    unfold LkExpr.liftLooseBVarsPure; split <;> rfl
  let subst := pref ++ fids.map LkExpr.fvar
  have hgetFvar : ∀ (rel : Nat) (hrel : rel < fids.length),
      subst.getD (subst.length - 1 - rel) (.bvar 0) =
        LkExpr.fvar (fids[fids.length - 1 - rel]'(by omega)) := by
    intro rel hrel
    have hidx : subst.length - 1 - rel = pref.length + (fids.length - 1 - rel) := by
      simp only [subst, List.length_append, List.length_map]; omega
    simp only [List.getD, hidx, subst, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : fids.length - 1 - rel < fids.length),
      Option.map_some, Option.getD_some]
  cases hf : fids with
  | nil =>
    intro off hbv
    simp only [List.length_nil, Nat.zero_add] at hbv
    rw [lkExpr_instPure_of_lc (e := e) (off := off + 1) hbv]
    have h1 := lkExpr_instRev_drop (e := e) (pref := pref ++ []) (tail := [LkExpr.fvar fid])
      (off := off) (by simpa using hbv)
    simpa [List.append_nil, lkExpr_instPure_singleton_rev] using h1
  | cons f0 fs =>
    have hneS : (pref ++ (f0 :: fs).map LkExpr.fvar).isEmpty = false := by cases pref <;> rfl
    have hneP : ((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).isEmpty = false := by
      cases pref <;> rfl
    induction e with
    | bvar i =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      simp only [LkExpr.instantiatePure, hneP, hneS, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : i < off
      · have hlt1 : i < off + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte, LkExpr.instantiatePure, List.isEmpty_cons,
          Bool.false_eq_true]
      · simp only [hlt, ↓reduceIte]
        by_cases heq : i = off
        · subst heq
          have hlt1 : i < i + 1 := Nat.lt_succ_self i
          have hsub : i - i = 0 := Nat.sub_self i
          have hltL : 0 < ((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).length := by
            simp only [List.length_append, List.length_singleton]; omega
          have hlast : ((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).getD
              (((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).length - 1 - 0)
              (.bvar 0) = LkExpr.fvar fid := by
            simp only [List.length_append, List.length_singleton, Nat.sub_zero,
              Nat.add_sub_cancel, List.getD]
            rw [← List.length_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          simp only [hlt1, hlt, hsub, hltL, List.length_singleton, Nat.zero_lt_one,
            ↓reduceIte, LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true]
          rw [hlast]
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        · have hn1 : ¬ (i < off + 1) := by omega
          have hrel1 : i - (off + 1) < (f0 :: fs).length := by
            simp only [List.length_cons] at hbv ⊢; omega
          have hrelS : i - (off + 1) < (pref ++ (f0 :: fs).map LkExpr.fvar).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hbv ⊢; omega
          have hrelP :
              i - off < ((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hbv ⊢; omega
          simp only [hrelP, hn1, hrelS, ↓reduceIte]
          have hidx :
              ((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).length - 1 - (i - off) =
              (pref ++ (f0 :: fs).map LkExpr.fvar).length - 1 - (i - (off + 1)) := by
            simp only [List.length_append, List.length_map, List.length_cons,
              List.length_nil] at hbv ⊢; omega
          have hltSub : (pref ++ (f0 :: fs).map LkExpr.fvar).length - 1 - (i - (off + 1)) <
              (pref ++ (f0 :: fs).map LkExpr.fvar).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hbv ⊢; omega
          have hgetEq : ((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).getD
              (((pref ++ (f0 :: fs).map LkExpr.fvar) ++ [LkExpr.fvar fid]).length - 1 - (i - off))
              (.bvar 0) =
              (pref ++ (f0 :: fs).map LkExpr.fvar).getD
              ((pref ++ (f0 :: fs).map LkExpr.fvar).length - 1 - (i - (off + 1))) (.bvar 0) := by
            simp only [List.getD, hidx, List.getElem?_append_left hltSub]
          have hgf := hgetFvar (i - (off + 1)) (by rw [hf]; exact hrel1)
          simp only [subst, hf] at hgf
          rw [hgetEq, hgf, hliftFvar, ite_self, ite_eq_right (Nat.succ_ne_zero off), hliftFvar]
          simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro _ _; simp only [LkExpr.instantiatePure, hneP, hneS, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte]
    | app f a ihf iha =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := ihf (Nat.le_trans (Nat.le_max_left _ _) hbv)
      have h2 := iha (Nat.le_trans (Nat.le_max_right _ _) hbv)
      simp only [LkExpr.instantiatePure, hneP, hneS, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, h2]
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := iht (Nat.le_trans (Nat.le_max_left _ _) hbv)
      have h2 := ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
      simp only [LkExpr.instantiatePure, hneP, hneS, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, h2]
    | letE _ t v b _ iht ihv ihb =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := iht (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hbv)
      have h2 := ihv (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hbv)
      have h3 := ihb (off := off + 1) (by have := Nat.le_trans (Nat.le_max_right _ _) hbv; omega)
      simp only [LkExpr.instantiatePure, hneP, hneS, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    | mdata _ e ihe | proj _ _ e ihe =>
      intro off hbv; dsimp only [LkExpr.structLooseBVarRange] at hbv
      have h1 := ihe hbv
      simp only [LkExpr.instantiatePure, hneP, hneS, List.isEmpty_cons,
        Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      rw [h1]

/-- `LkExpr.eqv` is preserved by `LkExpr.instantiatePure` with the same substitution list. -/
theorem lkExpr_eqv_instPure {a b : LkExpr} {subst : List LkExpr} {rev : Bool} :
    ∀ {off}, a.eqv b = true →
      (a.instantiatePure off subst rev).eqv (b.instantiatePure off subst rev) = true := by
  have heqvRefl : ∀ x : LkExpr, x.eqv x = true := lkExpr_eqWith_refl false
  cases subst with
  | nil => intro off h; unfold LkExpr.instantiatePure; exact h
  | cons s0 ss =>
    induction a generalizing b with
    | bvar i =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact heqvRefl _
    | fvar id =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact heqvRefl _
    | mvar id =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact heqvRefl _
    | sort u =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact heqvRefl _
    | const n us =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      rcases h with ⟨rfl, rfl⟩; exact heqvRefl _
    | lit l =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h; subst h; exact heqvRefl _
    | app f1 a1 ihf iha =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true]
      exact ⟨ihf h.1, iha h.2⟩
    | lam _ t1 b1 _ iht ihb =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true]
      exact ⟨iht h.1, ihb h.2⟩
    | forallE _ t1 b1 _ iht ihb =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_eq_true]
      exact ⟨iht h.1, ihb h.2⟩
    | letE _ t1 v1 b1 nd1 iht ihv ihb =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        LkExpr.eqv, LkExpr.eqWith, Bool.not_false, Bool.true_or, Bool.and_eq_true]
      exact ⟨⟨⟨by simp [h.1.1.1], iht h.1.1.2⟩, ihv h.1.2⟩, ihb h.2⟩
    | mdata md1 e1 ihe =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true]
      exact ⟨h.1, ihe h.2⟩
    | proj sn1 idx1 e1 ihe =>
      intro off h; cases b <;> simp [LkExpr.eqv, LkExpr.eqWith] at h
      simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        LkExpr.eqv, LkExpr.eqWith, Bool.and_eq_true, beq_iff_eq]
      exact ⟨h.1, ihe h.2⟩

/-- Pure `VEnv.IsUnitLike` introduction from pairwise definitional equality of inhabitants
(handling BOTH inhabited structures like `PUnit` and uninhabited ones like `False`-wrappers via
`Classical.em`, strictly `<= std3`)! -/
theorem VEnv.IsUnitLike.of_forall_eq {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {T : VExpr}
    (h : ∀ a b, env.HasType U Γ a T → env.HasType U Γ b T → env.IsDefEq U Γ a b T) :
    env.IsUnitLike U Γ T := by
  by_cases hinh : ∃ c, env.HasType U Γ c T
  · rcases hinh with ⟨c, hc⟩
    exact .etaZero (fun a ha => h a c ha hc)
  · exact .etaZero (c := .sort .zero) (fun a ha => False.elim (hinh ⟨a, ha⟩))

/-- Strip `n` leading syntactic `forallE` binders (used by `leanTcUnitParamLoop`). -/
@[expose] def stripPiN : Nat → LkExpr → Option LkExpr
  | 0, e => some e
  | n + 1, .forallE _ _ b _ => stripPiN n b
  | _ + 1, _ => none

/-- Semantic `∀`-spine termination bound (holds in every normalizing, confluent CIC with
`d = piDepth (nf T)`), discharging `leanTcUnitPiLoop` WITHOUT strengthening `lk_tc_whnf`! -/
@[expose] def PiSpineBound (env : SpecVEnv) (U : Nat) : Nat → List VExpr → VExpr → Prop
  | 0, Γ, T => ∀ A B w, ¬ env.IsDefEq U Γ T (.forallE A B) (.sort w)
  | d + 1, Γ, T => ∀ A B w, env.IsDefEq U Γ T (.forallE A B) (.sort w) →
      ∀ nxt w', env.IsDefEq U (A :: Γ) B nxt (.sort w') →
      PiSpineBound env U d (A :: Γ) nxt

/-- WHNF-Pi exposure predicate: whenever `e'` is definitionally equal to a `∀`-type, `eE` exposes
a syntactic `.forallE` head (`lkExprCtorTag eE = 7#32`, never hidden behind `.mdata`/aliases). -/
@[expose] def WhnfPiExposed (env : SpecVEnv) (U : Nat) (Γ : List VExpr)
    (eE : LkExpr) (e' : VExpr) : Prop :=
  (∃ A B w, env.IsDefEq U Γ e' (.forallE A B) (.sort w)) → lkExprCtorTag eE = 7#32

/-- Exact fresh-`fvar` extension sequence `Δn = Δ.pushLam (some fid_0) dom_0 ...` matching
`lk_lctx_mk_lambda`'s required top-of-context fvar bindings! -/
inductive VLCtxPushFVars (Δ : VLCtx) : List LkName → List VExpr → VLCtx → Prop where
  | nil : VLCtxPushFVars Δ [] [] Δ
  | snoc {fids : List LkName} {doms : List VExpr} {Δ1 : VLCtx} {fid : LkName} {dom : VExpr} :
      VLCtxPushFVars Δ fids doms Δ1 →
      vLCtxFreshFVar Δ1 fid →
      VLCtxPushFVars Δ (fids ++ [fid]) (doms ++ [dom]) (Δ1.pushLam (some fid) dom)

/-- Companion heap-backed denotation for `Env` structures (`ConstantInfo`, `InductVal`, `CtorVal`,
`RecVal`, `Level` lists) and live RC-valid object pointers (incl. tagged scalars such as `1#64`). -/
structure TcStructDen where
  cinfo : BitVec 64 → LkConstInfo → Prop
  inductVal : BitVec 64 → LkInductiveVal → Prop
  ctorVal : BitVec 64 → LkConstructorVal → Prop
  recVal : BitVec 64 → LkRecursorVal → Prop
  levelList : BitVec 64 → List LkLevel → Prop
  liveObj : BitVec 64 → Prop

/-- Field-telescope witness built step-by-step by `leanTcUnitFieldLoop` (`is_unit_like` Loop 3):
each Pi field domain is `VEnv.IsUnitLike`, and its body reduces via `whnf` to the next telescope
step until reaching a type definitionally equal to the target inductive type `ind'`. -/
inductive UnitFieldTele (env : SpecVEnv) (U : Nat) :
    List VExpr → VExpr → VExpr → Prop where
  | nil {Γ : List VExpr} {cur ind' : VExpr} {w : VLevel} :
      env.IsDefEq U Γ cur ind' (.sort w) →
      UnitFieldTele env U Γ cur ind'
  | cons {Γ : List VExpr} {A B nxt ind' : VExpr} {u w : VLevel} :
      env.HasType U Γ A (.sort u) →
      env.IsUnitLike U Γ A →
      env.IsDefEq U (A :: Γ) B nxt (.sort w) →
      UnitFieldTele env U (A :: Γ) nxt (ind'.liftN 1 0) →
      UnitFieldTele env U Γ (.forallE A B) ind'

/-- Pure `VExpr.bvars` + `VExpr.apps` one-step lifting identity for iterated $\eta$-expansion. -/
theorem vExpr_apps_bvars_step (e : VExpr) (n : Nat) :
    VExpr.app ((VExpr.apps (e.liftN n 0) (VExpr.bvars n 0)).liftN 1 0) (.bvar 0) =
      VExpr.apps (e.liftN (n + 1) 0) (VExpr.bvars (n + 1) 0) := by
  have hbvars : ∀ k off,
      (VExpr.bvars k off).map (fun x => x.liftN 1 0) = VExpr.bvars k (off + 1) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro off
      simp only [VExpr.bvars, List.map_cons, VExpr.liftN, Nat.zero_le, ↓reduceIte, ih]
      congr 1; congr 1; omega
  have hbvars_snoc : ∀ k, VExpr.bvars (k + 1) 0 = VExpr.bvars k 1 ++ [.bvar 0] := by
    intro k; induction k with
    | zero => rfl
    | succ m ih =>
      change VExpr.bvar (0 + (m + 1)) :: VExpr.bvars (m + 1) 0 =
        VExpr.bvar (1 + m) :: (VExpr.bvars m 1 ++ [.bvar 0])
      rw [ih]; congr 1; congr 1; omega
  rw [VExpr.liftN_apps, VExpr.liftN_liftN_same, hbvars, hbvars_snoc, VExpr.apps_append]
  rfl

/-- One-step backward $\eta$-closure for `eta_expand_iota`:
from `e : ∀ A, B`, `A : Sort u`, and `(e↑1 0) ≡ r : B`, concludes `e ≡ λ A, r : ∀ A, B`! -/
theorem vExpr_eta_step {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {e A B r : VExpr} {u : VLevel}
    (he : env.HasType U Γ e (.forallE A B)) (hA : env.HasType U Γ A (.sort u))
    (hr : env.IsDefEq U (A :: Γ) (.app (e.liftN 1 0) (.bvar 0)) r B) :
    env.IsDefEq U Γ e (.lam A r) (.forallE A B) :=
  .trans (.symm (.eta he hA)) (.lamDF hA hr)

/-- One-step symmetric backward $\eta$-closure for `try_eta_struct`:
from `t : ∀ A, B`, `s : ∀ A, B`, `A : Sort u`, and `(t↑1 0) ≡ (s↑1 0) : B`, concludes
`t ≡ s : ∀ A, B`! -/
theorem vExpr_eta_symm_step {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {t s A B : VExpr}
    {u : VLevel} (ht : env.HasType U Γ t (.forallE A B))
    (hs : env.HasType U Γ s (.forallE A B)) (hA : env.HasType U Γ A (.sort u))
    (hb : env.IsDefEq U (A :: Γ) (.app (t.liftN 1 0) (.bvar 0)) (.app (s.liftN 1 0) (.bvar 0)) B) :
    env.IsDefEq U Γ t s (.forallE A B) :=
  .trans (.symm (.eta ht hA)) (.trans (.lamDF hA hb) (.eta hs hA))

private theorem inst_bvar0_liftN1' (e : VExpr) (k : Nat) :
    (e.liftN 1 (k + 1)).inst (.bvar 0) k = e := by
  induction e generalizing k with
  | bvar i =>
    by_cases h1 : i < k
    · have h2 : ¬ (k + 1 ≤ i) := by omega
      simp [VExpr.liftN, VExpr.inst, h1, h2]
    · by_cases h2 : i = k
      · subst h2; have h3 : ¬ (i + 1 ≤ i) := by omega
        simp [VExpr.liftN, VExpr.inst, h3]
      · have h3 : k + 1 ≤ i := by omega
        have h4 : ¬ (i + 1 < k) := by omega
        have h5 : i + 1 ≠ k := by omega
        simp [VExpr.liftN, VExpr.inst, h3, h4, h5]
  | sort _ | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.liftN, VExpr.inst, ihf, iha]
  | lam ty b iht ihb | forallE ty b iht ihb => simp [VExpr.liftN, VExpr.inst, iht, ihb]

/-- Applying a weakened function `e.liftN 1 0` of type `∀ A, B` to `.bvar 0` in `A :: Γ` has type
`B` (pure derivation from `VEnv.IsDefEq.weaken` + `.appDF` + `.bvar .zero`). -/
theorem vExpr_app_bvar0_hasType {env : SpecVEnv} {U : Nat} {Γ : List VExpr} {e A B : VExpr}
    (hcl : env.Closed) (he : env.HasType U Γ e (.forallE A B)) :
    env.HasType U (A :: Γ) (.app (e.liftN 1 0) (.bvar 0)) B := by
  have hw := VEnv.IsDefEq.weaken (B := A) hcl he
  have happ := VEnv.IsDefEq.appDF hw (.bvar .zero)
  rwa [inst_bvar0_liftN1'] at happ

/-- Reflexivity of `CtxConv` on any well-formed context `env.CtxWF U Γ`. -/
theorem ctxConv_refl {env : SpecVEnv} {U : Nat} {Γ : List VExpr}
    (hwf : env.CtxWF U Γ) : CtxConv env U Γ Γ := by
  induction hwf with
  | nil => exact .nil
  | cons _ hA ih => exact .cons ih hA

private theorem trProjPeelParams_ctxConv {env : SpecVEnv} {U : Nat} {Γ Γ' : List VExpr}
    {r rOut : VExpr} {ps : List VExpr} (hcl : env.Closed) (hc : CtxConv env U Γ Γ')
    (h : TrProjPeelParams env U Γ r ps rOut) : TrProjPeelParams env U Γ' r ps rOut := by
  induction h with
  | nil => exact .nil
  | cons hdeq hp _ ih => exact .cons (hdeq.ctxConv hcl hc) (hp.ctxConv hcl hc) ih

private theorem trProjFields_ctxConv {env : SpecVEnv} {U : Nat} {Γ Γ' : List VExpr}
    {I : VName} {ls : List VLevel} {params idxs : List VExpr} {e' : VExpr}
    {isRec : Bool} {nfields curIdx rem : Nat} {isPropType : Prop} {r projE projTy : VExpr}
    (hcl : env.Closed) (hc : CtxConv env U Γ Γ')
    (h : TrProjFields env U Γ I ls params idxs e' isRec nfields isPropType r curIdx rem
      projE projTy) :
    TrProjFields env U Γ' I ls params idxs e' isRec nfields isPropType r curIdx rem
      projE projTy := by
  induction h with
  | done hdeq hdom hguard hrec =>
    rcases hrec with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact .done (hdeq.ctxConv hcl hc) (hdom.ctxConv hcl hc)
      (fun hp => (hguard hp).ctxConv hcl hc)
      ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
        h1, h2, h3, h4, h5, h6, h7.ctxConv hcl hc, h8, h9, h10, h11, h12, h13.ctxConv hcl hc⟩
  | stepNonDep hdeq hnb _ ih => exact .stepNonDep (hdeq.ctxConv hcl hc) hnb ih
  | stepDep hdeq hb hdom hguard hrec _ ih =>
    rcases hrec with ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact .stepDep (hdeq.ctxConv hcl hc) hb (hdom.ctxConv hcl hc)
      (fun hp => (hguard hp).ctxConv hcl hc)
      ⟨rci, recLs, motive, minor, mDom, mBody, fTys, ihTys,
        h1, h2, h3, h4, h5, h6, h7.ctxConv hcl hc, h8, h9, h10, h11, h12, h13.ctxConv hcl hc⟩ ih

private theorem trProj_ctxConv {env : SpecVEnv} {lkenv : LkEnv} {U : Nat} {Γ Γ' : List VExpr}
    {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (hcl : env.Closed) (hc : CtxConv env U Γ Γ')
    (h : TrProj env lkenv U Γ sname idx e' eTy projE projTy) :
    TrProj env lkenv U Γ' sname idx e' eTy projE projTy := by
  rcases h with ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hdeq, hpeel, hfields⟩
  exact ⟨iv, ctorNm, cv, cci, ls, params, idxs, uTy, rFields,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    hdeq.ctxConv hcl hc, trProjPeelParams_ctxConv hcl hc hpeel,
    trProjFields_ctxConv hcl hc hfields⟩

/-- Standard declarative CIC inversion & inductive structure-$\eta$ metatheory extending
`TcEnvMeta` (`EngineWpFullCic.lean`) for structural `DefEq` proofs (`args`, `app`, `binding`,
`eta_expand_iota`, `try_eta_exp`, `try_eta_struct`, `is_unit_like`). -/
structure TcDefEqMeta (env : SpecVEnv) (lkenv : LkEnv)
    (denE : BitVec 64 → LkExpr → Prop) : Prop extends TcEnvMeta env lkenv denE where
  app_inv : ∀ {U Γ f a T}, env.CtxWF U Γ → env.HasType U Γ (.app f a) T →
    ∃ A B, env.HasType U Γ f (.forallE A B) ∧ env.HasType U Γ a A
  lam_inv : ∀ {U Γ A b T}, env.CtxWF U Γ → env.HasType U Γ (.lam A b) T →
    ∃ u B, env.HasType U Γ A (.sort u) ∧ env.HasType U (A :: Γ) b B
  forallE_inv : ∀ {U Γ A B T}, env.CtxWF U Γ → env.HasType U Γ (.forallE A B) T →
    ∃ u v, env.HasType U Γ A (.sort u) ∧ env.HasType U (A :: Γ) B (.sort v)
  const_inv : ∀ {U Γ c ls T}, env.CtxWF U Γ → env.HasType U Γ (.const c ls) T →
    ∃ ci, env.constants c = some ci ∧ ls.length = ci.uvars ∧ (∀ l ∈ ls, l.WF U)
  /-- Structure-$\eta$ soundness for `try_eta_struct_core`: whenever `indNm` has `hasEta = true`,
  `ctorNm` is its constructor (`numParams`, `numFields`), `ownT' : sTy'`,
  `ownS' = C.mk (params ++ fields) : sTy'` with `params.length = cv.numParams` AND
  `fields.length = cv.numFields`, and every field `j < fields.length` satisfies
  `.proj indNm j ownT ≡ fields[j]`, then `ownT' ≡ ownS' : sTy'`. -/
  struct_eta_defeq : ∀ {lps Δ indNm ctorNm cv ls} {params fields : List LkExpr}
      {ownT ownS ownT' ownS' sTy'},
    env.CtxWF lps.length Δ.toVCtx →
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    (∃ iv, lkenv.find? indNm = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ ownT ownT' →
    TrExprS env lkenv lps Δ ownS ownS' →
    ownS = (params ++ fields).foldl .app (.const ctorNm ls) →
    params.length = cv.numParams →
    fields.length = cv.numFields →
    env.HasType lps.length Δ.toVCtx ownT' sTy' →
    env.HasType lps.length Δ.toVCtx ownS' sTy' →
    (∀ (j : Nat) (hj : j < fields.length),
      ∃ pr' f' Tj, TrExprS env lkenv lps Δ (.proj indNm j ownT) pr' ∧
        TrExprS env lkenv lps Δ fields[j] f' ∧
        env.IsDefEq lps.length Δ.toVCtx pr' f' Tj) →
    env.IsDefEq lps.length Δ.toVCtx ownT' ownS' sTy'
  /-- Structure-$\eta$ projection well-typedness for `try_eta_struct_core`. -/
  struct_eta_proj_typed : ∀ {lps Δ indNm ctorNm cv ls} {params fields : List LkExpr}
      {ownT ownS ownT' ownS' sTy'},
    env.CtxWF lps.length Δ.toVCtx →
    lkenv.find? ctorNm = some (.ctorInfo cv) → cv.induct = indNm →
    (∃ iv, lkenv.find? indNm = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ ownT ownT' →
    TrExprS env lkenv lps Δ ownS ownS' →
    ownS = (params ++ fields).foldl .app (.const ctorNm ls) →
    params.length = cv.numParams →
    fields.length = cv.numFields →
    env.HasType lps.length Δ.toVCtx ownT' sTy' →
    env.HasType lps.length Δ.toVCtx ownS' sTy' →
    ∀ (j : Nat), j < fields.length →
      ∃ pr' Tj, TrExprS env lkenv lps Δ (.proj indNm j ownT) pr' ∧
        env.HasType lps.length Δ.toVCtx pr' Tj
  /-- A well-typed `hasEta = true` structure constructor application never exceeds
  `cv.numParams + cv.numFields` arguments (its codomain `I params` is an inductive, not a `∀`). -/
  hasEta_ctor_arity_bound : ∀ {lps Δ ctorNm cv ls} {args : List LkExpr} {s' Ts},
    env.CtxWF lps.length Δ.toVCtx →
    lkenv.find? ctorNm = some (.ctorInfo cv) →
    (∃ iv, lkenv.find? cv.induct = some (.inductInfo iv) ∧ iv.hasEta = true) →
    TrExprS env lkenv lps Δ (args.foldl .app (.const ctorNm ls)) s' →
    env.HasType lps.length Δ.toVCtx s' Ts →
    args.length ≤ cv.numParams + cv.numFields ∧ cv.numParams + cv.numFields < 2 ^ 64
  /-- Unit-like structure soundness for `is_unit_like`: whenever `indNm` has `hasEta = true`,
  `iv.ctors = ctorNm :: _`, `ind = I.{ls} params : Sort w`, and `cty'` is the `lparams`-instantiated
  and `params`-peeled constructor type of `ctorNm` satisfying `UnitFieldTele ... cty' ind'`, then
  `ind'` is `VEnv.IsUnitLike`! -/
  unit_like_struct_sound : ∀ {lps Δ indNm iv ctorNm cv ls} {params : List LkExpr}
      {bodyE : LkExpr} {ind' w cty'},
    env.CtxWF lps.length Δ.toVCtx →
    lkenv.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = ctorNm :: iv.ctors.tail →
    lkenv.find? ctorNm = some (.ctorInfo cv) →
    cv.induct = indNm →
    params.length = cv.numParams →
    stripPiN cv.numParams
      (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) = some bodyE →
    TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind' →
    TrExprS env lkenv lps Δ (bodyE.instantiatePure 0 params true) cty' →
    env.HasType lps.length Δ.toVCtx ind' (.sort w) →
    UnitFieldTele env lps.length Δ.toVCtx cty' ind' →
    env.IsUnitLike lps.length Δ.toVCtx ind'
  /-- Constructor field-telescope invariant for `is_unit_like` (purely semantic `IsDefEq` codomain
  at non-Pi-defeq endpoints — zero syntactic `cur' = indF'` requirement!). -/
  ctor_field_tele : ∀ {lps Δ indNm iv ctorNm} {cval : LkConstInfo} {ls}
      {params : List LkExpr} {ind' w},
    env.CtxWF lps.length Δ.toVCtx →
    lkenv.find? indNm = some (.inductInfo iv) → iv.hasEta = true →
    iv.ctors = ctorNm :: iv.ctors.tail →
    lkenv.find? ctorNm = some cval →
    TrExprS env lkenv lps Δ (params.foldl .app (.const indNm ls)) ind' →
    env.HasType lps.length Δ.toVCtx ind' (.sort w) →
    ∃ cv : LkConstructorVal, cval = .ctorInfo cv ∧ cv.induct = indNm ∧
      params.length = cv.numParams ∧
      ∀ (bodyE : LkExpr),
        stripPiN params.length
          (cv.toConstantVal.type.instantiateLParamsPure cv.toConstantVal.levelParams ls) =
          some bodyE →
        let cty1E := bodyE.instantiatePure 0 params true
        ∃ (cty1' : VExpr) (wC : VLevel) (R : VLCtx → VExpr → VExpr → Prop),
          lkExprLC cty1E ∧ TrExprS env lkenv lps Δ cty1E cty1' ∧
          WhnfPiExposed env lps.length Δ.toVCtx cty1E cty1' ∧
          env.HasType lps.length Δ.toVCtx cty1' (.sort wC) ∧ R Δ cty1' ind' ∧
          (∀ Δf cur' indF', R Δf cur' indF' →
            (∀ A B wP, ¬ env.IsDefEq lps.length Δf.toVCtx cur' (.forallE A B) (.sort wP)) →
            ∃ wF, env.IsDefEq lps.length Δf.toVCtx cur' indF' (.sort wF)) ∧
          (∀ Δf A B indF' fid nxt wN, R Δf (.forallE A B) indF' →
            env.IsDefEq lps.length (A :: Δf.toVCtx) B nxt (.sort wN) →
            R (Δf.pushLam (some fid) A) nxt (indF'.liftN 1 0))
  /-- Standard declarative CIC typing-uniqueness type-cast (`VEnv.IsDefEq` independent of heap
  pointers, matching `TcEnvMeta.of_type_uniq`). -/
  defeq_cast_v : ∀ {U Γ e1 e2 T1 T2}, env.CtxWF U Γ →
    env.IsDefEq U Γ e1 e2 T1 → env.HasType U Γ e1 T2 → env.IsDefEq U Γ e1 e2 T2
  /-- Pointer-independent `TrExprS` coherence (matching `TcEnvMeta.of_type_uniq`'s `htr`
  hypothesis, needed for the `sameD = true` optimization in `is_def_eq_binding`). -/
  tr_defeq_v : ∀ {lps Δ e e1 e2 T},
    env.CtxWF lps.length Δ.toVCtx →
    TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 →
    env.HasType lps.length Δ.toVCtx e1 T → env.IsDefEq lps.length Δ.toVCtx e1 e2 T
  /-- Standard CIC strengthening for unused binders (`dont_care` path in `is_def_eq_binding`),
  using `IsDefEq` rather than syntactic equality so `.proj` motives with β-redexes are sound! -/
  strengthen_lc : ∀ {lps Δ A e e' T},
    env.CtxWF lps.length (A :: Δ.toVCtx) →
    lkExprLC e →
    TrExprS env lkenv lps (Δ.pushLam none A) e e' →
    env.HasType lps.length (A :: Δ.toVCtx) e' T →
    ∃ e0' T0, TrExprS env lkenv lps Δ e e0' ∧
      env.HasType lps.length Δ.toVCtx e0' T0 ∧
      env.IsDefEq lps.length (A :: Δ.toVCtx) e' (e0'.liftN 1 0) T
  /-- Standard CIC strong-normalization/confluence `∀`-spine depth bound (used by `is_unit_like`
  Loop 1 without strengthening `lk_tc_whnf`'s postcondition). -/
  pi_spine_bound : ∀ {U Γ T w}, env.CtxWF U Γ → env.HasType U Γ T (.sort w) →
    ∃ d : Nat, PiSpineBound env U d Γ T

/-- Well-typed `TrExprS` is invariant under `CtxConv` between contexts with matching lookups! -/
theorem trExprS_ctxConv {env : SpecVEnv} {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hm : TcDefEqMeta env lkenv denE) {lps : List LkName} {Δ : VLCtx} {e : LkExpr} {e' : VExpr}
    (htr : TrExprS env lkenv lps Δ e e') :
    ∀ {Δ' : VLCtx} {T : VExpr},
      env.CtxWF lps.length Δ.toVCtx →
      env.HasType lps.length Δ.toVCtx e' T →
      (∀ i, Δ.lookupBVar i = Δ'.lookupBVar i) →
      (∀ id, Δ.lookupFVar id = Δ'.lookupFVar id) →
      CtxConv env lps.length Δ.toVCtx Δ'.toVCtx →
      TrExprS env lkenv lps Δ' e e' := by
  induction htr with
  | bvar hlu => intro Δ' _ _ _ hb _ _; exact .bvar ((hb _).symm.trans hlu)
  | fvar hlu => intro Δ' _ _ _ _ hf _; exact .fvar ((hf _).symm.trans hlu)
  | sort hu => intro _ _ _ _ _ _ _; exact .sort hu
  | const hus => intro _ _ _ _ _ _ _; exact .const hus
  | app _ _ ihf iha =>
    intro Δ' T hwf hT hb hf hc
    obtain ⟨A, B, hfT, haT⟩ := hm.app_inv hwf hT
    exact .app (ihf hwf hfT hb hf hc) (iha hwf haT hb hf hc)
  | @lam Δ0 nm ty body bi ty' body' _ _ iht ihb =>
    intro Δ' T hwf hT hb hf hc
    obtain ⟨u, B, htyT, hbT⟩ := hm.lam_inv hwf hT
    have htyT' := htyT.ctxConv hm.closed hc
    refine .lam (iht hwf htyT hb hf hc)
      (ihb (.cons hwf htyT) hbT ?_ ?_ (.cons hc htyT'))
    · intro i; cases i with
      | zero => rfl
      | succ j =>
        simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]; exact congrArg _ (hb j)
    · intro id
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]; exact congrArg _ (hf id)
  | @forallE Δ0 nm ty body bi ty' body' _ _ iht ihb =>
    intro Δ' T hwf hT hb hf hc
    obtain ⟨u, v, htyT, hbT⟩ := hm.forallE_inv hwf hT
    have htyT' := htyT.ctxConv hm.closed hc
    refine .forallE (iht hwf htyT hb hf hc)
      (ihb (.cons hwf htyT) hbT ?_ ?_ (.cons hc htyT'))
    · intro i; cases i with
      | zero => rfl
      | succ j =>
        simp only [VLCtx.pushLam, VLCtx.lookupBVar, vLCtxLookupBVar]; exact congrArg _ (hb j)
    · intro id
      simp only [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar]; exact congrArg _ (hf id)
  | @letE Δ0 nm ty val body nd ty' val' body' u _ _ htyT hvalT _ iht ihv ihb =>
    intro Δ' T hwf hT hb hf hc
    refine .letE (iht hwf htyT hb hf hc) (ihv hwf hvalT hb hf hc)
      (htyT.ctxConv hm.closed hc) (hvalT.ctxConv hm.closed hc)
      (ihb hwf hT ?_ ?_ hc)
    · intro i; cases i with
      | zero => rfl
      | succ j => exact hb j
    · intro id; exact hf id
  | lit => intro _ _ _ _ _ _ _; exact .lit
  | mdata _ ihe => intro Δ' T hwf hT hb hf hc; exact .mdata (ihe hwf hT hb hf hc)
  | proj _ heT hpr ihe =>
    intro Δ' _ hwf _ hb hf hc
    exact .proj (ihe hwf heT hb hf hc) (heT.ctxConv hm.closed hc) (trProj_ctxConv hm.closed hc hpr)

/-- Specialized `trExprS_ctxConv` converting the head `(some fid, .vlam A1)` entry to
`(some fid, .vlam A2)` via `hA : env.IsDefEq U Δ.toVCtx A1 A2 (.sort u)`. -/
theorem trExprS_ctxConv_head_vlam {env : SpecVEnv} {lkenv : LkEnv}
    {denE : BitVec 64 → LkExpr → Prop} (hm : TcDefEqMeta env lkenv denE)
    {lps : List LkName} {Δ : VLCtx} {fid : LkName} {A1 A2 : VExpr} {u : VLevel}
    {e : LkExpr} {e' T : VExpr}
    (hwf : env.CtxWF lps.length Δ.toVCtx)
    (hA : env.IsDefEq lps.length Δ.toVCtx A1 A2 (.sort u))
    (htr : TrExprS env lkenv lps (Δ.pushLam (some fid) A1) e e')
    (hT : env.HasType lps.length (A1 :: Δ.toVCtx) e' T) :
    TrExprS env lkenv lps (Δ.pushLam (some fid) A2) e e' :=
  trExprS_ctxConv hm htr (.cons hwf hA.refl_l) hT
    (fun i => by cases i <;> rfl)
    (fun id => by simp [VLCtx.pushLam, VLCtx.lookupFVar, vLCtxLookupFVar])
    (.cons (ctxConv_refl hwf) hA)

private theorem list_snoc_decomp {α : Type _} : ∀ xs : List α,
    xs = [] ∨ ∃ init a, xs = init ++ [a] ∧ init.length + 1 = xs.length
  | [] => Or.inl rfl
  | [x] => Or.inr ⟨[], x, rfl, rfl⟩
  | x :: y :: ys =>
    match list_snoc_decomp (y :: ys) with
    | Or.inl h => by cases h
    | Or.inr ⟨init, a, heq, hlen⟩ =>
      Or.inr ⟨x :: init, a, by simp [heq], by simp [hlen]⟩

private theorem list_rev_ind {α : Type _} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ init a, P init → P (init ++ [a])) : ∀ xs, P xs := by
  intro xs
  have haux : ∀ n xs, xs.length = n → P xs := by
    intro n; induction n with
    | zero => intro xs hl; cases xs with | nil => exact hnil | cons _ _ => cases hl
    | succ k ih =>
      intro xs hl
      rcases list_snoc_decomp xs with rfl | ⟨init, a, rfl, hlen⟩
      · cases hl
      · exact hsnoc init a (ih init (by omega))
  exact haux xs.length xs rfl

/-- Structural inversion of `TrExprS` on left-folded applications `args.foldl .app fn`. -/
theorem trExprS_foldl_app_inv {env : SpecVEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {fn : LkExpr} {args : List LkExpr} {v : VExpr}
    (htr : TrExprS env lkenv lps Δ (args.foldl .app fn) v) :
    ∃ (fn' : VExpr) (argVs : List VExpr),
      argVs.length = args.length ∧ v = VExpr.apps fn' argVs ∧
      TrExprS env lkenv lps Δ fn fn' ∧
      (∀ (i : Nat) (hi : i < args.length),
        ∃ vi, argVs[i]? = some vi ∧ TrExprS env lkenv lps Δ args[i] vi) := by
  have hall := list_rev_ind (P := fun args => ∀ v, TrExprS env lkenv lps Δ (args.foldl .app fn) v →
    ∃ (fn' : VExpr) (argVs : List VExpr),
      argVs.length = args.length ∧ v = VExpr.apps fn' argVs ∧
      TrExprS env lkenv lps Δ fn fn' ∧
      (∀ (i : Nat) (hi : i < args.length),
        ∃ vi, argVs[i]? = some vi ∧ TrExprS env lkenv lps Δ args[i] vi))
    (fun v htr => ⟨v, [], rfl, rfl, htr, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun init a ih v htr => by
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at htr
      cases htr with
      | @app _ _ _ f' a' hf ha =>
        obtain ⟨fn', initVs, hlen, happs, hfnTr, hinitTr⟩ := ih f' hf
        refine ⟨fn', initVs ++ [a'], by simp [hlen], ?_, hfnTr, fun i hi => ?_⟩
        · rw [VExpr.apps_append, ← happs]; rfl
        · by_cases hilt : i < init.length
          · obtain ⟨vi, hvi, htrI⟩ := hinitTr i hilt
            refine ⟨vi, ?_, ?_⟩
            · rw [List.getElem?_append_left (by omega)]; exact hvi
            · rw [List.getElem_append_left hilt]; exact htrI
          · have heq : i = init.length := by
              simp only [List.length_append, List.length_singleton] at hi; omega
            subst heq
            refine ⟨a', ?_, ?_⟩
            · rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl
            · rw [List.getElem_append_right (Nat.le_refl _)]; simpa [Nat.sub_self] using ha) args
  exact hall v htr

/-- Pure iterated-application typing inversion derived directly from single-step `app_inv`! -/
theorem apps_hasType_inv {env : SpecVEnv} {lkenv : LkEnv} {denE : BitVec 64 → LkExpr → Prop}
    (hm : TcDefEqMeta env lkenv denE) {U : Nat} {Γ : List VExpr}
    (hwf : env.CtxWF U Γ) {fn' : VExpr} {argVs : List VExpr} {T : VExpr}
    (hT : env.HasType U Γ (VExpr.apps fn' argVs) T) :
    (∃ Tfn, env.HasType U Γ fn' Tfn) ∧
    (∀ (i : Nat) (hi : i < argVs.length),
      ∃ Ai Bi, env.HasType U Γ (VExpr.apps fn' (argVs.take i)) (.forallE Ai Bi) ∧
        env.HasType U Γ argVs[i] Ai) := by
  have hall := list_rev_ind (P := fun argVs => ∀ T, env.HasType U Γ (VExpr.apps fn' argVs) T →
    (∃ Tfn, env.HasType U Γ fn' Tfn) ∧
    (∀ (i : Nat) (hi : i < argVs.length),
      ∃ Ai Bi, env.HasType U Γ (VExpr.apps fn' (argVs.take i)) (.forallE Ai Bi) ∧
        env.HasType U Γ argVs[i] Ai))
    (fun T hT => ⟨⟨T, hT⟩, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun init a ih T hT => by
      rw [VExpr.apps_append] at hT; dsimp only [VExpr.apps, List.foldl_cons, List.foldl_nil] at hT
      obtain ⟨A0, B0, hfT, haT⟩ := hm.app_inv hwf hT
      obtain ⟨hfn, hinit⟩ := ih _ hfT
      refine ⟨hfn, fun i hi => ?_⟩
      by_cases hilt : i < init.length
      · rw [List.take_append_of_le_length (Nat.le_of_lt hilt), List.getElem_append_left hilt]
        exact hinit i hilt
      · have heq : i = init.length := by
          simp only [List.length_append, List.length_singleton] at hi; omega
        subst heq
        rw [List.take_left, List.getElem_append_right (Nat.le_refl _)]
        have hres : ∃ Ai Bi, env.HasType U Γ (VExpr.apps fn' init) (.forallE Ai Bi) ∧
            env.HasType U Γ a Ai := ⟨A0, B0, hfT, haT⟩
        simpa [Nat.sub_self] using hres) argVs
  exact hall T hT

/-! ## 3. Three Formal Candid Obstruction Theorems on Unmodified `EngineWpFullCic3` -/

/-- **Candid Obstruction #1 (`obstruct_binding_lam_vs_pi_returns_true`):**
In unmodified `EngineWpFullCic3.TcLowerDefEqInv.is_def_eq_binding_realizes` (lines 174-175),
`tE` and `sE` are constrained independently (`(lam ∨ forallE)` and `(lam ∨ forallE)`).
Constructs an explicit environment `Γ` where `t0` has tag `6` (`.lam`), `s0` has tag `7`
(`.forallE`), both domains & bodies are `pProp` (tag `3`, no loose bvars), and
`leanTcIsDefEqBindingSpec` unconditionally returns `(true, true, 0#32, ())` — proving that
`is_def_eq_binding_realizes` MUST require same binder kind `(lam ∧ lam) ∨ (forallE ∧ forallE)`! -/
theorem obstruct_binding_lam_vs_pi_returns_true {rt tc st sh sn t0 s0 pProp dc buf : BitVec 64}
    {m0 : Mem 64} {R : Mem 64 → Prop} (htp : t0 ≠ pProp) (hsp : s0 ≠ pProp)
    (hdc : dc ≠ 0#64) (hp0 : pProp ≠ 0#64) (hbuf : buf ≠ 0#64)
    (hm : (cell64 tc st ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
           cell64 buf 0#64 ⋆ R) m0) :
    let Γ : Env := fun f as bs xs m Q _ =>
      match f, as, bs, xs with
      | "lk_inc", [Ty.bits 64], [], _ => Q () m
      | "lk_dec", [Ty.bits 64, Ty.bits 64], [Ty.bits 32], _ => Q (0#32, ()) m
      | "lk_obj_tag", [Ty.bits 64], [Ty.bits 32], (e, ()) =>
          Q (if e = t0 then 6#32 else if e = s0 then 7#32 else 3#32, ()) m
      | "lk_ctor_get", [Ty.bits 64, Ty.bits 32], [Ty.bits 64], _ => Q (pProp, ()) m
      | "lk_expr_has_loose_bvars", [Ty.bits 64], [Ty.bits 32], _ => Q (0#32, ()) m
      | "lk_tc_mk_dont_care", [Ty.bits 64], [Ty.bits 64], _ => Q (dc, ()) m
      | "lk_tc_vec_next_cap", [Ty.bits 64, Ty.bits 64], [Ty.bits 64], _ => Q (8#64, ()) m
      | "lk_tc_u64_vec_alloc", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _ =>
          Q (buf, ()) m
      | "lk_expr_instantiate_rev", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
          [Ty.bits 64], _ =>
          Q (pProp, ()) m
      | "lk_tc_obj_vec_free", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [], _ => Q () m
      | "lean__tc_is_def_eq", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
          [Ty.bool, Ty.bool, Ty.bits 32], _ => Q (true, true, 0#32, ()) m
      | _, _, _, _ => False
    leanTcIsDefEqBindingSpec Γ (rt, tc, t0, s0, ()) m0
      (fun res _ => res = (true, true, 0#32, ())) (fun _ _ _ _ => False) := by
  intro Γ
  have hInc : ∀ o m k, k m → cInc Γ o k m := fun _ _ _ h => cCall_intro h
  have hDec : ∀ o m k, k m → cDec Γ rt o k m := fun _ _ _ h => cCall_intro h
  have hTag : ∀ e m k, k (if e = t0 then 6#32 else if e = s0 then 7#32 else 3#32) m →
      cTag Γ e k m := fun _ _ _ h => cCall_intro h
  have hGet : ∀ e i m k, k pProp m → cGet Γ e i k m := fun _ _ _ _ h => cCall_intro h
  have hLoose : ∀ e m k, k 0#32 m →
      cCall1 Γ "lk_expr_has_loose_bvars" t1 i32 (e, ()) k m := fun _ _ _ h => cCall_intro h
  have hDc : ∀ m k, k dc m →
      cCall1 Γ "lk_tc_mk_dont_care" t1 i64 (rt, ()) k m := fun _ _ h => cCall_intro h
  have hNext : ∀ a b m k, k 8#64 m →
      cCall1 Γ "lk_tc_vec_next_cap" t2 i64 (a, b, ()) k m := fun _ _ _ _ h => cCall_intro h
  have hAlloc : ∀ a b c m k, k buf m →
      cCall1 Γ "lk_tc_u64_vec_alloc" t3 i64 (a, b, c, ()) k m := fun _ _ _ _ _ h => cCall_intro h
  have hInst : ∀ a b c d m k, k pProp m →
      cCall1 Γ "lk_expr_instantiate_rev" t4 i64 (a, b, c, d, ()) k m :=
    fun _ _ _ _ _ _ h => cCall_intro h
  have hFree : ∀ a b c m k, k m →
      cCall0 Γ "lk_tc_obj_vec_free" t3 (a, b, c, ()) k m := fun _ _ _ _ _ h => cCall_intro h
  have hEq : ∀ a b m k, k (true, true, 0#32, ()) m →
      cCall Γ "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) k m :=
    fun _ _ _ _ h => cCall_intro h
  have hst : (cell64 tc st ⋆
      (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ cell64 buf 0#64 ⋆ R)) m0 := by fperm hm
  have hlc : (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      (cell64 tc st ⋆ cell64 buf 0#64 ⋆ R)) m0 := by fperm hm
  refine ⟨st, _, hst, sh, sn, _, hlc, hInc sh m0 _ (hTag t0 m0 _ ?_)⟩
  simp only [↓reduceIte]
  refine ⟨2, ?_⟩
  dsimp only [leanTcDefEqBindLoop, leanTcBindBody]; rw [ite_eq_left rfl]
  refine hGet t0 1#32 m0 _ (hGet s0 1#32 m0 _ ?_)
  dsimp only [mTcExprEqv]; rw [ite_eq_left rfl, ite_eq_left rfl]
  refine hGet t0 2#32 m0 _ (hGet s0 2#32 m0 _ (hLoose pProp m0 _ ?_))
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine hLoose pProp m0 _ ?_
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  refine hDc m0 _ ?_
  dsimp only [mAdoptExpr]; rw [ite_eq_right hdc]
  dsimp only [mObjVecPushExpr]; rw [ite_eq_left rfl]
  have hult : (0#64 : BitVec 64).ult (0#64 + 1#64) = true := by decide
  rw [ite_eq_right (by rw [hult]; decide)]
  refine hNext 0#64 (0#64 + 1#64) m0 _ ?_
  rw [ite_eq_right (by decide : (8#64 : BitVec 64) ≠ 0#64)]
  refine hAlloc rt 0#64 8#64 m0 _ ?_
  rw [ite_eq_right hbuf]
  have hbufCell : (cell64 (buf + 0#64 * 8#64) 0#64 ⋆
      (cell64 tc st ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R)) m0 := by
    rw [show buf + 0#64 * 8#64 = buf by bv_omega]; fperm hm
  refine ⟨0#64, _, hbufCell, fun m1 hm1 => hDec 1#64 m1 _ ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine hDec 1#64 m1 _ ?_
  rw [ite_eq_right (by decide : ¬ (false = true))]
  refine hTag pProp m1 _ ?_
  have hp1 : ¬ (pProp = t0) := Ne.symm htp
  have hp2 : ¬ (pProp = s0) := Ne.symm hsp
  rw [ite_eq_right hp1, ite_eq_right hp2, ite_eq_right (by decide : ¬ (3#32 : BitVec 32) = 6#32)]
  dsimp only [leanTcBindFinish]
  refine hInst rt pProp (0#64 + 1#64) buf m1 _ ?_; dsimp only [mAdoptExpr]; rw [ite_eq_right hp0]
  refine hInst rt pProp (0#64 + 1#64) buf m1 _ ?_; dsimp only [mAdoptExpr]; rw [ite_eq_right hp0]
  refine hEq pProp pProp m1 _ (hDec pProp m1 _ (hDec pProp m1 _ ?_))
  dsimp only [leanTcBindClean]
  refine hFree rt buf (0#64 + 1#64) m1 _ ?_
  dsimp only [mScopedLctxExit]
  have hlc1 : (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      (cell64 (buf + 0#64 * 8#64) dc ⋆ cell64 tc st ⋆ R)) m1 := by fperm hm1
  exact ⟨sh, sn, _, hlc1, fun m2 _ => hDec sh m2 _ rfl⟩

/-- **Candid Obstruction #2 (`obstruct_tryEtaExp_loose_bvar`):**
When `sE = .bvar 0` (violating `lkExprLC`) in a non-empty `Δ`, `try_eta_expansion_core` constructs
`.lam nm A (.app (.bvar 0) (.bvar 0)) bi` without lifting `sE`, capturing `.bvar 0`: its `TrExprS`
translation is `.lam A' (.app (.bvar 0) (.bvar 0))`, NOT the valid $\eta$-expansion
`.lam A' (.app ((.bvar 0).liftN 1 0) (.bvar 0))`! -/
theorem obstruct_tryEtaExp_loose_bvar (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (Δ : VLCtx) (nm : LkName) (A : LkExpr) (bi : LkBinderInfo) (A' : VExpr)
    (hA : TrExprS env lkenv lps Δ A A') :
    TrExprS env lkenv lps Δ (.lam nm A (.app (.bvar 0) (.bvar 0)) bi)
      (.lam A' (.app (.bvar 0) (.bvar 0))) ∧
    (.lam A' (.app (.bvar 0) (.bvar 0)) : VExpr) ≠
      .lam A' (.app ((VExpr.bvar 0).liftN 1 0) (.bvar 0)) := by
  refine ⟨.lam hA (.app (.bvar rfl) (.bvar rfl)), ?_⟩
  intro h; injection h with _ h1; injection h1 with h2 _; cases h2

/-- **Candid Obstruction #3 (`obstruct_unframed_scratch_vec`):**
If `m0` satisfies an unframed invariant `inv m0` with scratch cell `tData ↦ 0#64`, then NO opaque
unframed callee `hDefEq : inv m' → (∀ m'', inv m'' → Q' m'') → ...` can guarantee that the post-call
state `m''` still satisfies `cell64 tData a` for any non-zero expression pointer `a ≠ 0#64` (because
`m'' := m0` satisfies `inv m0`, where `cell64 tData a` is false)! -/
theorem obstruct_unframed_scratch_vec {inv : Mem 64 → Prop} {tData a : BitVec 64}
    {R0 : Mem 64 → Prop} {m0 : Mem 64} (ha : a ≠ 0#64)
    (hm0 : inv m0) (hzero : (cell64 tData 0#64 ⋆ R0) m0) :
    ¬ (∀ m'', inv m'' → ∃ R, (cell64 tData a ⋆ R) m'') := by
  intro hall
  obtain ⟨R, hcell⟩ := hall m0 hm0
  have h1 := loadVal_cell64 hcell
  have h2 := loadVal_cell64 hzero
  rw [h1] at h2
  exact ha (Option.some.inj h2)

/-- Structural expression size measure (invariant under `instantiatePure _ [.fvar _] false`). -/
@[expose] def lkExprSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => lkExprSize f + lkExprSize a + 1
  | .lam _ t b _ | .forallE _ t b _ => lkExprSize t + lkExprSize b + 1
  | .letE _ t v b _ => lkExprSize t + lkExprSize v + lkExprSize b + 1
  | .mdata _ e | .proj _ _ e => lkExprSize e + 1

/-- Opening a binder with a fresh `fvar` preserves `lkExprSize` identically. -/
theorem lkExprSize_open_fvar (e : LkExpr) (fid : LkName) :
    ∀ off, lkExprSize (e.instantiatePure off [.fvar fid] false) = lkExprSize e := by
  induction e with
  | bvar i =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · have hl : ∀ k, (LkExpr.fvar fid).liftLooseBVarsPure 0 k = .fvar fid := fun k => by
          unfold LkExpr.liftLooseBVarsPure; split <;> rfl
        have hrel : i - off = 0 := by
          rename_i _ hlt1; simp only [List.length_singleton] at hlt1; omega
        simp only [hrel, List.getD, List.getElem?_cons_zero, Option.getD_some]
        split
        · rfl
        · rw [hl]; rfl
      · rfl
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app f a ihf iha =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lkExprSize, ihf, iha]
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lkExprSize, iht, ihb]
  | letE _ t v b _ iht ihv ihb =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lkExprSize, iht, ihv, ihb]
  | mdata _ e ihe | proj _ _ e ihe =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lkExprSize, ihe]

/-- Syntactic leading `forallE` telescope arity (preserved by opening with a fresh `fvar`). -/
@[expose] def lkPiArity : LkExpr → Nat
  | .forallE _ _ b _ => lkPiArity b + 1
  | _ => 0

theorem lkPiArity_open_fvar (e : LkExpr) (fid : LkName) :
    ∀ off, lkPiArity (e.instantiatePure off [.fvar fid] false) = lkPiArity e := by
  induction e with
  | bvar i =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · have hl : ∀ k, (LkExpr.fvar fid).liftLooseBVarsPure 0 k = .fvar fid := fun k => by
          unfold LkExpr.liftLooseBVarsPure; split <;> rfl
        have hrel : i - off = 0 := by
          rename_i _ hlt1; simp only [List.length_singleton] at hlt1; omega
        simp only [hrel, List.getD, List.getElem?_cons_zero, Option.getD_some]
        split
        · rfl
        · rw [hl]; rfl
      · rfl
  | forallE _ _ b _ _ ihb =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lkPiArity, ihb]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app _ _ _ _ | lam _ _ _ _ _ _ | letE _ _ _ _ _ _ _ _ | mdata _ _ _ | proj _ _ _ _ =>
    intro off; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lkPiArity]

/-- Exact frame predicate for a `ScopedU64Vec` (`collectAppArgsSpec`) allocated in `TcFrame`,
including freshness `frBase.allocs data = none` so `lkLiveHeapInvCoreFramed_free_vec` applies! -/
@[expose] def u64VecFrame (frBase : TcFrame) (data : BitVec 64) (xs : List (BitVec 64))
    (fr : TcFrame) : Prop :=
  if data = 0#64 then xs = [] ∧ fr = frBase
  else frBase.allocs data = none ∧ ∃ capB : Nat, 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧
    fr = frBase.pushAlloc data capB (u64VecMem data capB xs)

/-- Exact frame predicate for a growable `ScopedObjVec` (`mObjVecPushExpr`) in `TcFrame`,
including freshness `frBase.allocs data = none` so `realloc`/`free` framing applies cleanly! -/
@[expose] def objVecFrame (frBase : TcFrame) (data cap : BitVec 64) (xs : List (BitVec 64))
    (fr : TcFrame) : Prop :=
  if data = 0#64 then xs = [] ∧ cap = 0#64 ∧ fr = frBase
  else frBase.allocs data = none ∧ ∃ capB : Nat, 8 * cap.toNat ≤ capB ∧ capB < 2 ^ 64 ∧
    xs.length ≤ cap.toNat ∧ fr = frBase.pushAlloc data capB (u64VecMem data capB xs)

theorem nat_max_eq_zero {a b : Nat} (h : a.max b = 0) : a = 0 ∧ b = 0 := by
  dsimp only [Nat.max] at h; omega

theorem list_snoc_cases {α : Type _} : ∀ xs : List α,
    xs = [] ∨ ∃ init a, xs = init ++ [a] ∧ init.length + 1 = xs.length
  | [] => Or.inl rfl
  | [x] => Or.inr ⟨[], x, rfl, rfl⟩
  | x :: y :: ys =>
    match list_snoc_cases (y :: ys) with
    | Or.inl h => by cases h
    | Or.inr ⟨init, a, heq, hlen⟩ =>
      Or.inr ⟨x :: init, a, by simp [heq], by simp [hlen]⟩

theorem foldl_app_unique {f1 f2 : LkExpr} (h1 : ∀ x y, f1 ≠ .app x y)
    (h2 : ∀ x y, f2 ≠ .app x y) :
    ∀ {a1 a2 : List LkExpr}, a1.foldl .app f1 = a2.foldl .app f2 → f1 = f2 ∧ a1 = a2 := by
  intro a1
  have haux : ∀ n (a1 a2 : List LkExpr), a1.length = n →
      a1.foldl .app f1 = a2.foldl .app f2 → f1 = f2 ∧ a1 = a2 := by
    intro n; induction n with
    | zero =>
      intro a1 a2 hl heq; cases a1 with
      | cons _ _ => cases hl
      | nil =>
        simp only [List.foldl_nil] at heq
        rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
        · simp only [List.foldl_nil] at heq; exact ⟨heq, rfl⟩
        · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
          exact absurd heq (h1 _ _)
    | succ k ih =>
      intro a1 a2 hl heq
      rcases list_snoc_cases a1 with rfl | ⟨init1, x1, rfl, hlen1⟩
      · cases hl
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
      rcases list_snoc_cases a2 with rfl | ⟨init2, x2, rfl, _⟩
      · simp only [List.foldl_nil] at heq; exact absurd heq.symm (h2 _ _)
      · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
        injection heq with hf hx; subst hx
        obtain ⟨hfeq, hieq⟩ := ih init1 init2 (by omega) hf
        exact ⟨hfeq, by rw [hieq]⟩
  exact fun {a2} heq => haux a1.length a1 a2 rfl heq

theorem lkExpr_lift_range_le (e : LkExpr) (d : Nat) :
    ∀ off, e.structLooseBVarRange ≤ off →
      (e.liftLooseBVarsPure off d).structLooseBVarRange ≤ off := by
  by_cases hd0 : d = 0
  · subst hd0; intro off hle; unfold LkExpr.liftLooseBVarsPure; simp only [↓reduceIte]; exact hle
  · induction e with
    | bvar j =>
      intro o hj; unfold LkExpr.liftLooseBVarsPure
      dsimp only [LkExpr.structLooseBVarRange] at hj
      have hlt : ¬ (o ≤ j) := by omega
      simp only [hd0, hlt, ↓reduceIte]; dsimp only [LkExpr.structLooseBVarRange]; omega
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro o _; unfold LkExpr.liftLooseBVarsPure; simp only [hd0, ↓reduceIte]; exact Nat.zero_le _
    | app f1 a1 if1 ia1 =>
      intro o hle; unfold LkExpr.liftLooseBVarsPure; simp only [hd0, ↓reduceIte]
      dsimp only [LkExpr.structLooseBVarRange] at hle ⊢
      have hle' : max f1.structLooseBVarRange a1.structLooseBVarRange ≤ o := hle
      have := if1 o (by omega); have := ia1 o (by omega); change max _ _ ≤ o; omega
    | lam _ t1 b1 _ it1 ib1 | forallE _ t1 b1 _ it1 ib1 =>
      intro o hle; unfold LkExpr.liftLooseBVarsPure; simp only [hd0, ↓reduceIte]
      dsimp only [LkExpr.structLooseBVarRange] at hle ⊢
      have hle' : max t1.structLooseBVarRange (b1.structLooseBVarRange - 1) ≤ o := hle
      have := it1 o (by omega); have := ib1 (o + 1) (by omega); change max _ (_ - 1) ≤ o; omega
    | letE _ t1 v1 b1 _ it1 iv1 ib1 =>
      intro o hle; unfold LkExpr.liftLooseBVarsPure; simp only [hd0, ↓reduceIte]
      dsimp only [LkExpr.structLooseBVarRange] at hle ⊢
      have hle' : max (max t1.structLooseBVarRange v1.structLooseBVarRange)
          (b1.structLooseBVarRange - 1) ≤ o := hle
      have := it1 o (by omega); have := iv1 o (by omega); have := ib1 (o + 1) (by omega)
      change max (max _ _) (_ - 1) ≤ o; omega
    | mdata _ x1 ix1 | proj _ _ x1 ix1 =>
      intro o hle; unfold LkExpr.liftLooseBVarsPure; simp only [hd0, ↓reduceIte]
      dsimp only [LkExpr.structLooseBVarRange] at hle ⊢; exact ix1 o hle

theorem lkExpr_instRev_range_le {substEs : List LkExpr}
    (hlcS : ∀ x ∈ substEs, lkExprLC x) (e : LkExpr) :
    ∀ off, e.structLooseBVarRange ≤ off + substEs.length →
      (e.instantiatePure off substEs true).structLooseBVarRange ≤ off := by
  cases hsub : substEs with
  | nil =>
    intro off hle; unfold LkExpr.instantiatePure
    simp only [List.isEmpty_nil, ↓reduceIte]; simp only [List.length_nil] at hle; omega
  | cons s0 ss =>
    have hne : substEs.isEmpty = false := by rw [hsub]; rfl
    rw [← hsub]
    induction e with
    | bvar i =>
      intro off hle; unfold LkExpr.instantiatePure
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      dsimp only [LkExpr.structLooseBVarRange] at hle
      by_cases hlt : i < off
      · simp only [hlt, ↓reduceIte, LkExpr.structLooseBVarRange]; omega
      · simp only [hlt, ↓reduceIte]
        have hlt2 : i - off < substEs.length := by omega
        simp only [hlt2, ↓reduceIte]
        have hidx : substEs.length - 1 - (i - off) < substEs.length := by omega
        have hget : substEs.getD (substEs.length - 1 - (i - off)) (.bvar 0) =
            substEs[substEs.length - 1 - (i - off)] := by
          simp only [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
        rw [hget]
        have hlcEl := hlcS _ (List.getElem_mem hidx)
        by_cases hoff : off = 0
        · subst hoff; simp only [↓reduceIte]; exact Nat.le_of_eq hlcEl
        · simp only [hoff, ↓reduceIte]
          have := lkExpr_lift_range_le _ off 0 (Nat.le_of_eq hlcEl); omega
    | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
      intro off _; unfold LkExpr.instantiatePure
      simp only [hne, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange]
      exact Nat.zero_le _
    | app f a ihf iha =>
      intro off hle; unfold LkExpr.instantiatePure
      simp only [hne, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange] at hle ⊢
      have hle' : max f.structLooseBVarRange a.structLooseBVarRange ≤ off + substEs.length := hle
      have := ihf off (by omega); have := iha off (by omega); change max _ _ ≤ off; omega
    | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
      intro off hle; unfold LkExpr.instantiatePure
      simp only [hne, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange] at hle ⊢
      have hle' : max t.structLooseBVarRange (b.structLooseBVarRange - 1) ≤
          off + substEs.length := hle
      have := iht off (by omega); have := ihb (off + 1) (by omega)
      change max _ (_ - 1) ≤ off; omega
    | letE _ t v b _ iht ihv ihb =>
      intro off hle; unfold LkExpr.instantiatePure
      simp only [hne, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange] at hle ⊢
      have hle' : max (max t.structLooseBVarRange v.structLooseBVarRange)
          (b.structLooseBVarRange - 1) ≤ off + substEs.length := hle
      have := iht off (by omega); have := ihv off (by omega); have := ihb (off + 1) (by omega)
      change max (max _ _) (_ - 1) ≤ off; omega
    | mdata _ e ihe | proj _ _ e ihe =>
      intro off hle; unfold LkExpr.instantiatePure
      simp only [hne, Bool.false_eq_true, ↓reduceIte, LkExpr.structLooseBVarRange] at hle ⊢
      exact ihe off hle

theorem lkExpr_instRev_lc {substEs : List LkExpr} {e : LkExpr}
    (hlcS : ∀ x ∈ substEs, lkExprLC x) (hle : e.structLooseBVarRange ≤ substEs.length) :
    lkExprLC (e.instantiatePure 0 substEs true) :=
  Nat.eq_zero_of_le_zero (lkExpr_instRev_range_le hlcS e 0 (by simpa using hle))

theorem lkExprLC_foldl_app {fn : LkExpr} :
    ∀ {args : List LkExpr}, lkExprLC (args.foldl .app fn) →
      lkExprLC fn ∧ ∀ a ∈ args, lkExprLC a := by
  intro args
  have haux : ∀ n (args : List LkExpr), args.length = n → lkExprLC (args.foldl .app fn) →
      lkExprLC fn ∧ ∀ a ∈ args, lkExprLC a := by
    intro n; induction n with
    | zero =>
      intro args hl hlc; cases args with
      | nil => exact ⟨hlc, fun _ hm => nomatch hm⟩
      | cons _ _ => cases hl
    | succ k ih =>
      intro args hl hlc
      rcases list_snoc_cases args with rfl | ⟨init, a, rfl, hlen⟩
      · cases hl
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, lkExprLC,
        LkExpr.structLooseBVarRange] at hlc
      obtain ⟨h1, h2⟩ := nat_max_eq_zero hlc
      obtain ⟨hfn, hinit⟩ := ih init (by omega) h1
      refine ⟨hfn, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hi | ha
      · exact hinit x hi
      · simp only [List.mem_singleton] at ha; subst ha; exact h2
  exact haux args.length args rfl

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 TcFrame
#assert_std3 TcFrame.empty
#assert_std3 TcFrame.pushAlloc
#assert_std3 LkLiveHeapInvCoreFramed
#assert_std3 lkLiveHeapInvCoreFramed_to_core
#assert_std3 lkLiveHeapInvCoreFramed_empty_iff
#assert_std3 lkExprCtorTag
#assert_std3 denE_func_of_univHeapDen
#assert_std3 denE_func_of_toTcDenUnion
#assert_std3 lkLiveHeapInvCore_ctor_hdr_field
#assert_std3 liveExprIn_tag_spec
#assert_std3 liveExprIn_ctorGet_app
#assert_std3 liveExprIn_ctorGet_lam
#assert_std3 liveExprIn_ctorGet_forallE
#assert_std3 liveExprIn_ctorGet_const
#assert_std3 u64VecMem
#assert_std3 array64_mRd64
#assert_std3 u64VecMem_mRd64
#assert_std3 array64_mWr64
#assert_std3 u64VecMem_push_mWr64
#assert_std3 lkLiveHeapInvCoreFramed_malloc_vec
#assert_std3 lkLiveHeapInvCoreFramed_free_vec
#assert_std3 lkExprLC
#assert_std3 denVOfLc
#assert_std3 denVOfLc_to_denVOf
#assert_std3 vLCtxFreshFVar
#assert_std3 VLCtxIns
#assert_std3 VLCtxIns.toCtxLift
#assert_std3 trExprS_pushLam_of_lc
#assert_std3 VLCtxOpen
#assert_std3 trExprS_open_fvar
#assert_std3 lc_of_open_fvar
#assert_std3 trExprS_of_eqv
#assert_std3 lkExpr_instPure_of_lc
#assert_std3 lkExpr_instRev_drop
#assert_std3 lkExpr_instRev_snoc_fvar
#assert_std3 lkExpr_instRev_snoc_fvar_under
#assert_std3 lkExpr_eqv_instPure
#assert_std3 VEnv.IsUnitLike.of_forall_eq
#assert_std3 PiSpineBound
#assert_std3 WhnfPiExposed
#assert_std3 VLCtxPushFVars
#assert_std3 TcStructDen
#assert_std3 UnitFieldTele
#assert_std3 vExpr_apps_bvars_step
#assert_std3 vExpr_eta_step
#assert_std3 vExpr_eta_symm_step
#assert_std3 vExpr_app_bvar0_hasType
#assert_std3 ctxConv_refl
#assert_std3 TcDefEqMeta
#assert_std3 trExprS_ctxConv
#assert_std3 trExprS_ctxConv_head_vlam
#assert_std3 trExprS_foldl_app_inv
#assert_std3 apps_hasType_inv
#assert_std3 obstruct_binding_lam_vs_pi_returns_true
#assert_std3 obstruct_tryEtaExp_loose_bvar
#assert_std3 obstruct_unframed_scratch_vec
#assert_std3 lkExprSize
#assert_std3 lkExprSize_open_fvar
#assert_std3 lkPiArity
#assert_std3 stripPiN
#assert_std3 lkPiArity_open_fvar
#assert_std3 u64VecFrame
#assert_std3 objVecFrame
#assert_std3 nat_max_eq_zero
#assert_std3 list_snoc_cases
#assert_std3 foldl_app_unique
#assert_std3 lkExpr_lift_range_le
#assert_std3 lkExpr_instRev_range_le
#assert_std3 lkExpr_instRev_lc
#assert_std3 lkExprLC_foldl_app

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
