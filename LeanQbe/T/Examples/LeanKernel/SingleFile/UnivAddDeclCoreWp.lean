/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuot
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Single-File `AddDeclPayloadU` / `AddDeclPayloadB` & `SF-3b` Bridge (`UnivAddDeclCoreWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) top-level assembly on the unified
framed, normal-ST-refcount `UnivAddDeclOwned.sfOpsLkHeapDenFramedWf` (ZERO `StickyHeap`, ZERO
`IntervalNotInLive`, ZERO `2^48` cap, ZERO `mpzBuf? = none`, real one-way `AddDeclCoreExtCompat`):

1. **All 11 fields of `DeclCicBridgeCore.CValHeapFaithful`** (from `UnivAddDeclCoreWpEnv`),
   including genuine freeing ST `rc = 1` temporary drops via `OwnedDropChain`,
2. **`AddConstFaithful` & `CleanUpdFaithful`** (from `UnivAddDeclCoreWpMut`),
3. **`QuotHeapFaithful`** (from `UnivAddDeclCoreWpQuot`),
4. **`AddDeclPayloadU` & `AddDeclPayloadB` for all 6 non-inductive `LkDecl` kinds**:
   `.axDecl`, `.defnDecl`, `.thmDecl`, `.opaqueDecl`, `.quotDecl`, and `.mutualDefnDecl`
   (`sfOpsDen_addDeclPayloadU`, `sfOpsDen_addDeclPayloadB`),
5. **Direct `SF-3b` (`UnivAddDeclIndWpBase` / `UnivAddDeclIndWp`) Bridges**:
   - `sfOpsDenEnvFramedWf_to_sfOpsDenEnvFramed` & `sfOpsDenEnvFramedWf_to_liveEnvCore`,
   - `sfOpsDen_addDeclStepFaithfulB`, `SfAddDeclStepProviderWfB`,
     `sfAddDeclStepProviderWfB_of_core`,
   - `sfOpsDen_addDecl_step_to_sfLoopInv` executing compiled `lk_env_add_decl.body` via
     `DeclCicBridge.lk_env_add_decl_tr_cic_sound_bounded` and preserving `SfDeclLoopInv`,
     `SfEnvLiveCore`, `SfLiveEnvCore (lkConcreteHeapDen rt)`, `SfScratchOwned`, and
     `LkHeapLeOn (HeapReach H0 Roots) H0 H'`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuot

/-! ## 0. Architecture Guard (`0` ISA Imports) -/

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
    s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !bad.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWp leaked forbidden ISA imports: {bad.toList}"

/-! ## 1. Private Constructor Layout & Reachability Helpers -/

private theorem liftCtor_on {S : BitVec 64 → Prop} {H0 H1 : LkHeapMap} (hLe : LkHeapLeOn S H0 H1)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hp : S p) (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨a, b, ⟨o, ho, ht, ho2, hpay⟩ | ⟨_, hp0, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2', _⟩ := hLe _ o hp ho
    exact ⟨a, b, Or.inl ⟨o', ho', by rw [ht', ht], by rw [ho2', ho2], by rw [hp', hpay]⟩⟩
  · cases hp0

private theorem reach_ctor_child {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {p q : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hR : HeapReach H0 Roots p) (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc)
    (hq : q ∈ objs) : HeapReach H0 Roots q :=
  TwoZoneReach.step hR (Or.inl ⟨tag, objs, sc, hc, hq⟩)

private theorem liveCtor_hdr_tag_det {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    {hdr : LeanObjHdr} {R : Mem 64 → Prop}
    (htagLt : tag < 256) (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hHdr : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R) m) :
    hdr.tag = BitVec.ofNat 8 tag := by
  rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [sep_assoc] at hSep
    have hEq := upHdrAt_det ⟨R, hHdr⟩ ⟨_, hSep⟩
    rw [hEq]; apply BitVec.eq_of_toNat_eq
    rw [ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htagLt]
  · cases hp

private theorem cell8_eq_bytes_ad (p : BitVec 64) (b : BitVec 8) :
    cell (t := i8) p b = bytes p [b.toNat.toUInt8] := by
  unfold cell bytes; dsimp only [Ty.size, Ty.bytes, toBits, scalarToBytes]
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h b]

private theorem cell8_det_ad {a : BitVec 64} {v1 v2 : BitVec 8}
    {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell (t := i8) a v1 ⋆ R1) m) (h2 : (cell (t := i8) a v2 ⋆ R2) m) :
    v1 = v2 := by
  have hLoad : ∀ {v : BitVec 8} {R : Mem 64 → Prop}, (cell (t := i8) a v ⋆ R) m →
      m.loadInt a 1 = some (Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 v).toInt)) :=
    fun hm => Mem.loadInt_sep _ a 1 _ m hm (Int.toBytes_length _ _) (by decide)
  have hEq := Option.some.inj ((hLoad h1).symm.trans (hLoad h2))
  have hInj : ∀ x y : BitVec 8,
      Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 x).toInt) =
      Int.ofBytes (Int.toBytes 1 (BitVec.setWidth 8 y).toInt) → x = y := by decide
  exact hInj v1 v2 hEq

private theorem liveCtor_scalar0_det {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    {tag : Nat} {objs : List (BitVec 64)} {b : UInt8}
    {v : BitVec 8} {R : Mem 64 → Prop}
    (hInv : LkLiveHeapInv rt H m)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs [b])
    (hCell : (cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) v ⋆ R) m) :
    v = b.toBitVec := by
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
    dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
    dsimp only [LkObjPayload.atPtr] at hSep
    have hBytes : (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] ⋆
        (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
         region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
           (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)) ⋆ F)) m := by
      have e : ((LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
          (array64 (p + 8#64) objs ⋆
           bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] ⋆
           region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
             (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)))) ⋆ F) =
        (bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] ⋆
          (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ array64 (p + 8#64) objs ⋆
           region (p + BitVec.ofNat 64 (8 + objs.length * 8 + ([b] : List UInt8).length))
             (o.cap - (8 + objs.length * 8 + ([b] : List UInt8).length)) ⋆ F)) := by ac_rfl
      exact e ▸ hSep
    have hEqC : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) [b] =
        cell (t := i8) (p + BitVec.ofNat 64 (8 + objs.length * 8)) b.toBitVec := by
      rw [cell8_eq_bytes_ad, show b.toBitVec.toNat.toUInt8 = b from UInt8.ofNat_toNat]
    rw [hEqC] at hBytes
    exact cell8_det_ad hCell hBytes
  · cases hp

/-! ## 2. `sfOpsDenEnvFramedWf` ↔ `SF-3b` (`sfOpsDenEnvFramed`) Spatial Refinements -/

public section

/-- Level-parameter list carried by a declaration (for `sfOpsLkHeapDenFramedWf`'s `denVExpr`). -/
@[expose] def lkDeclLevelParams : LkDecl → List LkName
  | .axDecl av => av.toConstantVal.levelParams
  | .defnDecl dv => dv.toConstantVal.levelParams
  | .thmDecl tv => tv.toConstantVal.levelParams
  | .opaqueDecl ov => ov.toConstantVal.levelParams
  | .quotDecl => []
  | .mutualDefnDecl _ => []
  | .inductDecl lps _ _ _ => lps

/-- Whether a declaration requires the `pinOn` extra-live safety guard (`true` for `.quotDecl`,
`false` for all other declarations). -/
@[expose] def lkDeclPinOn : LkDecl → Bool
  | .quotDecl => true
  | _ => false

/-- Direct spatial refinement from `sfOpsDenEnvFramedWf` (`SfEnvLiveCoreAt`, well-formed hash
table + `LkDelStackIdleMem`) into `SF-3b`'s `sfOpsDenEnvFramed (lkConcreteHeapDen rt)`. -/
theorem sfOpsDenEnvFramedWf_to_sfOpsDenEnvFramed {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {pinOn : Bool} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv) :
    sfOpsDenEnvFramed (lkConcreteHeapDen rt) addrs opsPtr H0 Roots ExtFrame KeepMeta m envPtr
      lkenv := by
  rcases h with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, _⟩
  let opsM := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad
  have h1 : (SfEnvLiveCore rt H envPtr lkenv ⋆ (opsM ⋆ ExtFrame ⋆ F)) m := by
    have h0 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        (opsM ⋆ ExtFrame ⋆ F)) m := by dsimp only [opsM]; fperm hsep
    exact sep_mono (P' := SfEnvLiveCore rt H envPtr lkenv)
      (fun _ hc => ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hc⟩) h0
  obtain ⟨mS, mR, huS, hdS, hS, hR⟩ := sep_iff.mp h1
  obtain ⟨Ftail, hFt⟩ := sfEnvLiveCore_to_liveHeap_env (by rwa [sep_emp] :
    (SfEnvLiveCore rt H envPtr lkenv ⋆ emp) mS)
  have hAll : ((LkLiveHeapInvCore rt H ⋆ opsM ⋆ lkEnvLiveMem H envPtr lkenv) ⋆
      (ExtFrame ⋆ (Ftail ⋆ F))) m := by
    have t : ((LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr lkenv ⋆ Ftail) ⋆
        (opsM ⋆ ExtFrame ⋆ F)) m := sep_iff.mpr ⟨mS, mR, huS, hdS, hFt, hR⟩
    fperm t
  have hCore := sep_mono (P' := sfOpsEnvCore (lkConcreteHeapDen rt) addrs opsPtr H envPtr lkenv)
    (fun _ hc => ⟨errBuf, pad, hc⟩) hAll
  exact ⟨H, Ftail ⋆ F, hLe, hKm, by fperm hCore⟩

/-- Unpacks `sfOpsDenEnvFramedWf` simultaneously into `SfEnvLiveCore` (well-formed hash table +
idle `delStack`), `SF-3b`'s `SfLiveEnvCore (lkConcreteHeapDen rt)`, `LkLiveHeapInv`,
`SfLiveEnvMem`, `LkHeapLeOn (HeapReach H0 Roots) H0 H`, and `KeepMeta m`! -/
theorem sfOpsDenEnvFramedWf_to_liveEnvCore {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame KeepMeta : Mem 64 → Prop} {pinOn : Bool} {lkenv : LkEnv} {m : Mem 64}
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta pinOn m envPtr lkenv) :
    ∃ (H : LkHeapMap) (F F2 : Mem 64 → Prop),
      LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
      KeepMeta m ∧
      LkLiveHeapInv rt H m ∧
      SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m ∧
      (SfEnvLiveCore rt H envPtr lkenv ⋆ region opsPtr 56 ⋆ ExtFrame ⋆ F) m ∧
      (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆ region opsPtr 56 ⋆
        ExtFrame ⋆ F2) m := by
  have hFr := sfOpsDenEnvFramedWf_to_sfOpsDenEnvFramed h
  rcases h with ⟨H, errBuf, pad, F, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hLe, hKm, hsep, _⟩
  let opsM := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad
  have h1 : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (opsM ⋆ ExtFrame ⋆ F)) m := by
    dsimp only [opsM]; fperm hsep
  have hCore : (SfEnvLiveCore rt H envPtr lkenv ⋆ region opsPtr 56 ⋆ ExtFrame ⋆ F) m := by
    have h2 := sep_mono (P' := SfEnvLiveCore rt H envPtr lkenv)
      (fun _ hc => ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hc⟩) h1
    have h3 : (opsM ⋆ (SfEnvLiveCore rt H envPtr lkenv ⋆ ExtFrame ⋆ F)) m := by fperm h2
    have h4 := sep_mono (P' := region opsPtr 56) (fun _ ho => lkAddDeclTcOpsMem_to_region ho) h3
    fperm h4
  have h5 : (SfEnvLiveCore rt H envPtr lkenv ⋆ (region opsPtr 56 ⋆ ExtFrame ⋆ F)) m := by
    fperm hCore
  obtain ⟨mS, mR, huS, hdS, hS, hR⟩ := sep_iff.mp h5
  obtain ⟨Ftail, hFt⟩ := sfEnvLiveCore_to_liveHeap_env (by rwa [sep_emp] :
    (SfEnvLiveCore rt H envPtr lkenv ⋆ emp) mS)
  have hLive2 : (SfLiveEnvCore (lkConcreteHeapDen rt) H envPtr lkenv ⋆
      region opsPtr 56 ⋆ ExtFrame ⋆ (Ftail ⋆ F)) m := by
    have t : (((LkLiveHeapInvCore rt H ⋆ lkEnvLiveMem H envPtr lkenv) ⋆ Ftail) ⋆
        (region opsPtr 56 ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mS, mR, huS, hdS, by fperm hFt, hR⟩
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm t
  have hMem : SfLiveEnvMem (lkConcreteHeapDen rt) H envPtr lkenv m :=
    sfLiveEnvMem_iff_core.mpr ⟨region opsPtr 56 ⋆ ExtFrame ⋆ (Ftail ⋆ F), by fperm hLive2⟩
  have _ := hFr
  exact ⟨H, F, Ftail ⋆ F, hLe, hKm, sfLiveEnvMem_to_heapInv hMem, hMem, hCore, hLive2⟩

/-! ## 3. Complete 6/6 Non-Inductive `AddDeclPayload[U/B]` on `sfOpsLkHeapDenFramedWf` -/

/-- Complete discharge of `DeclCicBridge.AddDeclPayloadU` on `sfOpsLkHeapDenFramedWf` for ALL **6**
non-inductive `LkDecl` kinds (`.axDecl`, `.defnDecl`, `.thmDecl`, `.opaqueDecl`, `.quotDecl`,
`.mutualDefnDecl`), with ZERO `StickyHeap`, ZERO `IntervalNotInLive`, normal ST refcounts,
genuine freeing ST `lk_dec`, framed `ExtFrame` + `KeepMetaOnFrame`, and real one-way
`AddDeclCoreExtCompat`! -/
theorem sfOpsDen_addDeclPayloadU {allowNested : Bool}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hDecl : decl.Realizes H0 LkPersistMap.empty declPtr)
    (hRootDecl : Roots declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
      (lkDeclPinOn decl) m envPtr lkenv) :
    AddDeclPayloadU allowNested Γext Ψ ro
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
        env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m := by
  obtain ⟨H, _, _, _, _, _, _, _, _, _, _, _, _, hLe, _, _, hInv, _⟩ :=
    sfOpsDenEnvFramedWf_to_core hEnv
  have hReachDecl : HeapReach H0 Roots declPtr := TwoZoneReach.root hRootDecl
  have hDenExprOf : ∀ {ePtr : BitVec 64} {eVal : LkExpr},
      HeapReach H0 Roots ePtr → eVal.Realizes H0 LkPersistMap.empty ePtr →
      ∀ m', sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta false m' envPtr lkenv →
        ∃ H', (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H' ∧ LiveExprIn H' ePtr eVal := by
    intro ePtr eVal hRe he0 m' hEnv'
    obtain ⟨H', _, _, _, _, _, _, _, _, _, _, _, _, hLe', _, hHeapOf', _, _⟩ :=
      sfOpsDenEnvFramedWf_to_core hEnv'
    exact ⟨H', hHeapOf', liveExprIn_mono_on hLe' (heapClosed_reach H0 Roots) hRe he0⟩
  cases decl with
  | axDecl av =>
    obtain ⟨vp0, hc0, cv0, hc1, hcv0⟩ := hDecl
    have hRvp : HeapReach H0 Roots vp0 := reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hRcv : HeapReach H0 Roots cv0 := reach_ctor_child hRvp hc1 List.mem_cons_self
    have hc0H := liftCtor_on hLe hReachDecl hc0
    have hc1H := liftCtor_on hLe hRvp hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      sfOpsDen_addConstFaithful hKmF (ci := .axInfo av) ⟨vp0, hc0, cv0, hc1, hcv0⟩ hRootDecl,
      sfOpsDen_cleanUpdFaithful hExt hKmF ⟨.axInfo av, ⟨vp0, hc0, cv0, hc1, hcv0⟩⟩ hRootDecl⟩
    intro v Rv cv Rcv iu Riu hmv hmcv hmiu
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    refine ⟨fun hsf => ?_, sfOpsDen_cvalHeapFaithful hExt hKmF hOpsAl hcv0 hRcv⟩
    have hsc := liveCtor_scalar0_det hInv hc1H hmiu
    rw [hsf] at hsc; exact hsc
  | defnDecl dv =>
    obtain ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ := hDecl
    have hRvp : HeapReach H0 Roots vp0 := reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hRcv : HeapReach H0 Roots cv0 := reach_ctor_child hRvp hc1 List.mem_cons_self
    have hRval : HeapReach H0 Roots val0 :=
      reach_ctor_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc0H := liftCtor_on hLe hReachDecl hc0
    have hc1H := liftCtor_on hLe hRvp hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      sfOpsDen_addConstFaithful hKmF (ci := .defnInfo dv)
        ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ hRootDecl,
      sfOpsDen_cleanUpdFaithful hExt hKmF
        ⟨.defnInfo dv, ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩⟩ hRootDecl⟩
    intro v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    have hval : val = val0 := liveCtor_field_det hInv hc1H (idx := 1) (by simp) hmval
    subst hval
    refine ⟨fun hsf => ?_, hDenExprOf hRval hval0,
      sfOpsDen_cvalHeapFaithful hExt hKmF hOpsAl hcv0 hRcv⟩
    have hsc := liveCtor_scalar0_det hInv hc1H hmsaf
    rw [hsf] at hsc; exact hsc
  | thmDecl tv =>
    obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl
    have hRvp : HeapReach H0 Roots vp0 := reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hRcv : HeapReach H0 Roots cv0 := reach_ctor_child hRvp hc1 List.mem_cons_self
    have hRval : HeapReach H0 Roots val0 :=
      reach_ctor_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc0H := liftCtor_on hLe hReachDecl hc0
    have hc1H := liftCtor_on hLe hRvp hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      sfOpsDen_addConstFaithful hKmF (ci := .thmInfo tv)
        ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ hRootDecl,
      sfOpsDen_cleanUpdFaithful hExt hKmF
        ⟨.thmInfo tv, ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩⟩ hRootDecl⟩
    intro v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    have hval : val = val0 := liveCtor_field_det hInv hc1H (idx := 1) (by simp) hmval
    subst hval
    have hcv0Save := hcv0
    obtain ⟨_, _, ty0, hcCv, _, _, hty0⟩ := hcv0
    have hRty : HeapReach H0 Roots ty0 :=
      reach_ctor_child hRcv hcCv
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hty : ty = ty0 :=
      liveCtor_field_det hInv (liftCtor_on hLe hRcv hcCv) (idx := 2) (by simp) hmty
    subst hty
    exact ⟨hDenExprOf hRty hty0, hDenExprOf hRval hval0,
      sfOpsDen_cvalHeapFaithful hExt hKmF hOpsAl hcv0Save hRcv⟩
  | opaqueDecl ov =>
    obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl
    have hRvp : HeapReach H0 Roots vp0 := reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hRcv : HeapReach H0 Roots cv0 := reach_ctor_child hRvp hc1 List.mem_cons_self
    have hRval : HeapReach H0 Roots val0 :=
      reach_ctor_child hRvp hc1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc0H := liftCtor_on hLe hReachDecl hc0
    have hc1H := liftCtor_on hLe hRvp hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      sfOpsDen_addConstFaithful hKmF (ci := .opaqueInfo ov)
        ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ hRootDecl,
      sfOpsDen_cleanUpdFaithful hExt hKmF
        ⟨.opaqueInfo ov, ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩⟩ hRootDecl⟩
    intro v Rv cv Rcv val Rval hmv hmcv hmval
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    have hval : val = val0 := liveCtor_field_det hInv hc1H (idx := 1) (by simp) hmval
    subst hval
    exact ⟨hDenExprOf hRval hval0, sfOpsDen_cvalHeapFaithful hExt hKmF hOpsAl hcv0 hRcv⟩
  | quotDecl =>
    exact ⟨hDecl, sfOpsDen_quotHeapFaithful hExt hKmF⟩
  | mutualDefnDecl vs =>
    obtain ⟨vp0, hc0, hvs⟩ := hDecl
    have hRvp : HeapReach H0 Roots vp0 := reach_ctor_child hReachDecl hc0 List.mem_cons_self
    have hc0H := liftCtor_on hLe hReachDecl hc0
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_⟩
    cases vs with
    | nil =>
      intro vsP R0 hmvs
      have hEq : vsP = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmvs
      subst hEq; rw [hvs]; exact Or.inr (by decide)
    | cons first rest =>
      obtain ⟨hd0, tl0, hcCons, hFirst, _⟩ := hvs
      obtain ⟨cv0, val0, hp0, ap0, hcDef, _⟩ := hFirst
      have hRhd : HeapReach H0 Roots hd0 := reach_ctor_child hRvp hcCons List.mem_cons_self
      intro vsP R0 hd R1 saf R2 hmvs hmhd hmsaf hsf
      have hEqVs : vsP = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmvs
      subst hEqVs
      have hEqHd : hd = hd0 :=
        liveCtor_field_det hInv (liftCtor_on hLe hRvp hcCons) (idx := 0) (by simp) hmhd
      subst hEqHd
      have hsc := liveCtor_scalar0_det hInv (liftCtor_on hLe hRhd hcDef) hmsaf
      rw [hsf] at hsc; rw [hsc]; decide
  | inductDecl lps np tys isU =>
    exact absurd rfl (hNotInd lps np tys isU)

/-- Complete discharge of bounded `DeclCicBridge.AddDeclPayloadB` (`Sort 0 .. Sort 8`, `0` hyps
beyond `std3`) on `sfOpsLkHeapDenFramedWf` for ALL **6** non-inductive `LkDecl` kinds! -/
theorem sfOpsDen_addDeclPayloadB {allowNested : Bool} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hDecl : decl.Realizes H0 LkPersistMap.empty declPtr)
    (hRootDecl : Roots declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
      (lkDeclPinOn decl) m envPtr lkenv) :
    AddDeclPayloadB allowNested bud Γext Ψ ro
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
        env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m := by
  have hU := sfOpsDen_addDeclPayloadU (allowNested := allowNested) (Γext := Γext)
    (Ψ := Ψ) (ro := ro) (pool := pool) (env := env) hExt hKmF hOpsAl hDecl hRootDecl hNotInd hEnv
  cases decl with
  | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
  | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | quotDecl | mutualDefnDecl _ => exact hU

/-- Bundles `TcSoundOpsB` + `sfOpsDen_addDeclPayloadB` into `DeclCicBridge.AddDeclStepFaithfulB`
on `sfOpsLkHeapDenFramedWf` for ALL 6 non-inductive `LkDecl` kinds. -/
theorem sfOpsDen_addDeclStepFaithfulB {allowNested : Bool} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {env : Spec.VEnv} {lkenv : LkEnv} {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hDecl : decl.Realizes H0 LkPersistMap.empty declPtr)
    (hRootDecl : Roots declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
      (lkDeclPinOn decl) m envPtr lkenv)
    (hTc : ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
        env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs (Ψ ro) env lkenv envPtr) :
    AddDeclStepFaithfulB allowNested bud Γext Ψ ro
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
        env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m :=
  ⟨hTc, sfOpsDen_addDeclPayloadB hExt hKmF hOpsAl hDecl hRootDecl hNotInd hEnv⟩

/-! ## 4. Direct `SF-3b` (`SfDeclLoopInv` / `SfDeclStepExtFrame`) Step Provider & Bridge -/

/-- Well-formed hash-table (`SfEnvLiveCore` / `sfOpsLkHeapDenFramedWf`) counterpart of `SF-3b`'s
`UnivAddDeclIndWp.SfAddDeclStepProviderB`: shares the exact `SfAdOpsRoMatch`, `SfDeclLoopInv`,
`SfSupportedDecl`, `SfPhase1DeclPolicy`, `LiveDeclIn`, `Roots`, `SfScratchOwned`, and
`SfDeclStepExtFrame`, adding only `SfEnvLiveCore` (hash-table probe-chain invariant + idle
`delStack`), `opsRaw.toNat % 8 = 0`, and (for `.quotDecl` with `lkenv.quotInit = false`)
`ExtraLivePinSafe`! -/
@[expose] def SfAddDeclStepProviderWfB (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState)
    (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) (decl : LkDecl) : Prop :=
  ∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
    (st hooks ctxRaw opsRaw declPtr : BitVec 64)
    (pChk pES pIP pDE pAI : BitVec 64)
    (Roots : BitVec 64 → Prop) (RoFrame F0 : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (m3 : Mem 64),
    SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
    SfDeclLoopInv rt envPtr bud lkenv env H0 m3 →
    SfSupportedDecl decl →
    SfPhase1DeclPolicy env lkenv decl →
    LiveDeclIn H0 declPtr decl →
    Roots declPtr →
    opsRaw.toNat % 8 = 0 →
    SfScratchOwned ScratchOwn kept m3 →
    let ExtFrame := SfDeclStepExtFrame StInitMem ScratchPad rt pool envPtr st hooks ctxRaw
      opsRaw RoFrame
    (SfEnvLiveCore rt H0 envPtr lkenv ⋆
     lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ ExtFrame ⋆ F0) m3 →
    (lkDeclPinOn decl = true → lkenv.quotInit = false →
      ∀ regs live rm R, rm.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m3 →
        ExtraLivePinSafe rt H0 rm live m3) →
    ∃ (addrs : LkTcCallbackAddrs) (lps : List LkName),
      addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
      AddDeclStepFaithfulB false bud Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
          (SfScratchOwned ScratchOwn kept) env lkenv lps (lkDeclPinOn decl))
        addrs env lkenv rt pool envPtr declPtr opsRaw decl m3

/-- **Direct Non-Inductive Bridge into `SfAddDeclStepProviderWfB`**: plugs all wire-supported
non-inductive `LkDecl` kinds (`.axDecl`, `.defnDecl`, `.thmDecl`, `.quotDecl`) directly into
`SfAddDeclStepProviderWfB` using `sfOpsDen_addDeclPayloadB`! -/
theorem sfAddDeclStepProviderWfB_of_core {Γext : Env} {Ψ : RoState → CodeSpecEnv}
    {ro : RoState} {rt pool envPtr : BitVec 64}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {decl : LkDecl}
    (hExt : AddDeclCoreExtCompat Γext)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hKmF : ∀ (ExtFrame : Mem 64 → Prop) (kept : List (BitVec 64 × BitVec 64)),
      KeepMetaOnFrame rt ExtFrame (SfScratchOwned ScratchOwn kept))
    (hMkTc : ∀ (pChk pES pIP pDE pAI ctxRaw : BitVec 64),
      SfAdOpsRoMatch ro pChk pES pIP pDE pAI →
      ∃ addrs : LkTcCallbackAddrs,
        addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
        addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw ∧
        ∀ (bud : VBudget) (lkenv : LkEnv) (env : Spec.VEnv) (H0 : LkHeapMap)
          (opsRaw : BitVec 64) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
          (kept : List (BitVec 64 × BitVec 64)),
          WFStd3B (fun k => k ≤ 8) bud env →
          WFStd3StdHooks env →
          TrEnvStd3 lkenv env →
          EnvFreshAligned lkenv env →
          ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal
            (sfOpsLkHeapDenFramedWf rt addrs opsRaw H0 Roots ExtFrame
              (SfScratchOwned ScratchOwn kept) env lkenv (lkDeclLevelParams decl)
              (lkDeclPinOn decl))
            addrs (Ψ ro) env lkenv envPtr) :
    SfAddDeclStepProviderWfB Γext Ψ ro rt pool envPtr StInitMem ScratchPad ScratchOwn decl := by
  intro bud lkenv env H0 st hooks ctxRaw opsRaw declPtr pChk pES pIP pDE pAI
    Roots RoFrame F0 kept m3 hRo hInv _ _ hDecl hRoot hOpsAl hOwn3 ExtFrame hm3 hPin3
  obtain ⟨addrs, h0, h1, h2, h3, h4, h5, hTcOf⟩ := hMkTc pChk pES pIP pDE pAI ctxRaw hRo
  have hTc := hTcOf bud lkenv env H0 opsRaw Roots ExtFrame kept
    hInv.1 hInv.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1
  have hEnv3 : sfOpsDenEnvFramedWf rt addrs opsRaw H0 Roots ExtFrame
      (SfScratchOwned ScratchOwn kept) (lkDeclPinOn decl) m3 envPtr lkenv := by
    have hsep1 : (SfEnvLiveCore rt H0 envPtr lkenv ⋆
        (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ F0)) m3 := by
      rw [h0, h1, h2, h3, h4, h5]; fperm hm3
    obtain ⟨mS, mR, huS, hdS, ⟨es, cap, len, tomb, ver, upGen, qi, tl, slots, hS⟩, hR⟩ :=
      sep_iff.mp hsep1
    have hsep2 : (SfEnvLiveCoreAt rt H0 envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
        lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
          addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ F0) m3 := by
      have t : (SfEnvLiveCoreAt rt H0 envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (lkAddDeclTcOpsMem opsRaw addrs.checkFn addrs.ensureSortFn addrs.isPropFn
            addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 0#32 ⋆ ExtFrame ⋆ F0)) m3 :=
        sep_iff.mpr ⟨mS, mR, huS, hdS, hS, hR⟩
      fperm t
    exact ⟨H0, 0#32, 0#32, F0, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      LkHeapLeOn.refl _ H0, hOwn3, hsep2, hPin3⟩
  exact ⟨addrs, lkDeclLevelParams decl, h0, h1, h2, h3, h4, h5,
    sfOpsDen_addDeclStepFaithfulB hExt (hKmF ExtFrame kept) hOpsAl hDecl hRoot hNotInd hEnv3 hTc⟩

/-- End-to-end single-step compiled `lk_env_add_decl.body` execution on `sfOpsLkHeapDenFramedWf`
bridging directly to `SF-3b`'s `SfDeclLoopInv` + `SfEnvLiveCore` + `LkSingleFileStepStd3`! -/
theorem sfOpsDen_addDecl_step_to_sfLoopInv
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro)) {ro : RoState}
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv} {decl : LkDecl}
    {m : Mem 64} {Q : Post [i32]}
    (hExt : AddDeclCoreExtCompat Γext)
    (hKmF : KeepMetaOnFrame rt ExtFrame KeepMeta)
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hInv : SfDeclLoopInv rt envPtr bud lkenv env H0 m)
    (hSup : SfSupportedDecl decl)
    (hPol : Std3DeclPolicy env lkenv decl)
    (hDecl : decl.Realizes H0 LkPersistMap.empty declPtr)
    (hRootDecl : Roots declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
      (lkDeclPinOn decl) m envPtr lkenv)
    (hTc : ∃ okVal, TcSoundOpsB (fun k => k ≤ 8) bud okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta
        env lkenv (lkDeclLevelParams decl) (lkDeclPinOn decl))
      addrs (Ψ ro) env lkenv envPtr)
    (hPre : lkAddDeclFullEntrySpec Γext Ψ ro (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q
      (fun _ _ _ _ => False)) :
    lkAddDeclFullBodySpec Γext Ψ ro (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv) (H' : LkHeapMap)
            (F' F2' : Mem 64 → Prop),
            SfDeclLoopInv rt envPtr bud' lkenv' env' H' m' ∧
            (SfEnvLiveCore rt H' envPtr lkenv' ⋆ region opsPtr 56 ⋆ ExtFrame ⋆ F') m' ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
              region opsPtr 56 ⋆ ExtFrame ⋆ F2') m' ∧
            KeepMeta m' ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H' ∧
            env.LE env' ∧
            LkSingleFileStepStd3 lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) := by
  have hStepF := sfOpsDen_addDeclStepFaithfulB (allowNested := false) (bud := bud) (Γext := Γext)
    (Ψ := Ψ) (ro := ro) (pool := pool) hExt hKmF hOpsAl hDecl hRootDecl hNotInd hEnv hTc
  have hWp := lk_env_add_decl_tr_cic_sound_bounded hΨm hcs hInv.2.2.2.1.toTrEnv' hInv.1
    hInv.2.2.2.2.1 hPol hStepF hEnv hPre
  refine wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h) _ m hWp
  rintro ⟨rc, ⟨⟩⟩ m' ⟨hq, hres⟩
  refine ⟨hq, fun hrc => ?_⟩
  obtain ⟨bud', lkenv', env', hDen', hOutB⟩ := hres hrc
  obtain ⟨H', F', F2', hLe', hKm', _, hLive', hCoreWf', hCoreSF'⟩ :=
    sfOpsDenEnvFramedWf_to_liveEnvCore hDen'
  obtain ⟨hInv', hSfStep⟩ := declAddOutcomeBounded_preserves_sfInv hInv hSup hPol hOutB hLive'
  exact ⟨bud', lkenv', env', H', F', F2', hInv', hCoreWf', hCoreSF', hKm', hLe',
    hOutB.2.2.2.1, hSfStep⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkDeclLevelParams
#assert_std3 lkDeclPinOn
#assert_std3 sfOpsDenEnvFramedWf_to_sfOpsDenEnvFramed
#assert_std3 sfOpsDenEnvFramedWf_to_liveEnvCore
#assert_std3 sfOpsDen_addDeclPayloadU
#assert_std3 sfOpsDen_addDeclPayloadB
#assert_std3 sfOpsDen_addDeclStepFaithfulB
#assert_std3 SfAddDeclStepProviderWfB
#assert_std3 sfAddDeclStepProviderWfB_of_core
#assert_std3 sfOpsDen_addDecl_step_to_sfLoopInv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
