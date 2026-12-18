/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuot
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Single-File `AddDeclPayloadU` / `AddDeclPayloadB` Discharge (`UnivAddDeclCoreWp`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) top-level assembly discharging:

1. **All 10 fields of `DeclCicBridgeCore.CValHeapFaithful`** on `univAddDeclDen` (re-exported
   from `UnivAddDeclCoreWpEnv.univAddDeclDen_cvalHeapFaithful`),
2. **`AddConstFaithful` & `CleanUpdFaithful`** on `univAddDeclDen` (re-exported from
   `UnivAddDeclCoreWpMut.univAddDeclDen_addConstFaithful` / `univAddDeclDen_cleanUpdFaithful`),
3. **`QuotHeapFaithful`** on `univAddDeclDen` (re-exported from
   `UnivAddDeclCoreWpQuot.univAddDeclDen_quotHeapFaithful`),
4. **`AddDeclPayloadU` & `AddDeclPayloadB` for all 6 non-inductive `LkDecl` kinds**:
   `.axDecl`, `.defnDecl`, `.thmDecl`, `.opaqueDecl`, `.quotDecl`, and `.mutualDefnDecl`
   (`univAddDeclDen_addDeclPayloadU`, `univAddDeclDen_addDeclPayloadB`, and their specializations
   `univAddDeclDen_addDeclPayloadU_sticky` / `univAddDeclDen_addDeclPayloadB_sticky`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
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

/-! ## 1. Private Constructor Layout & Monotonicity Helpers -/

private theorem lkHeapSub_to_le {Hsub H : LkHeapMap} (hsub : LkHeapSub Hsub H) :
    Hsub ⊆_heap H := fun p o _ ho => ⟨o, hsub p o ho, rfl, rfl, rfl, rfl⟩

private theorem liftCtor_ad {H0 H1 : LkHeapMap} (hLe : H0 ⊆_heap H1)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H0 LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H1 LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨a, b, ⟨o, ho, ht, ho2, hp⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨o', ho', hp', ht', ho2', _⟩ := hLe _ o trivial ho
    exact ⟨a, b, Or.inl ⟨o', ho', by rw [ht', ht], by rw [ho2', ho2], by rw [hp', hp]⟩⟩
  · cases hp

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

/-! ## 2. Sticky Declaration Pinning & Complete 6/6 Non-Inductive `AddDeclPayload[U/B]` -/

public section

/-- Sticky sub-heap pinning predicate: `H` contains a sticky-drop sub-heap `Hsub'` extending a
fixed sticky sub-heap `Hsub`. Preserved across all `LkHeapLeSticky` extensions while fixing every
pointer inside `Hsub` (`declPtr`, value payload, `ConstantVal`, `type`, `value`) across the call. -/
@[expose] def StickySubPinned (Hsub : LkHeapMap) (H : LkHeapMap) : Prop :=
  ∃ Hsub' : LkHeapMap, LkHeapSub Hsub' H ∧ StickyHeap Hsub' ∧ (Hsub ⊆_heap Hsub')

/-- `StickySubPinned Hsub` is sticky-monotone (`StickyMonoPred`). -/
theorem stickySubPinned_mono {Hsub : LkHeapMap} :
    StickyMonoPred (StickySubPinned Hsub) := by
  intro H1 H2 hle ⟨Hs1, hsub1, hst1, hle1⟩
  obtain ⟨Hs2, hsub2, hst2, hle12⟩ := lkHeapSub_push_sticky hsub1 hst1 hle
  exact ⟨Hs2, hsub2, hst2, hle1.trans hle12⟩

/-- Initial introduction of `StickySubPinned Hsub` from `LkHeapSub Hsub H` and `StickyHeap Hsub`. -/
theorem stickySubPinned_of_sub {Hsub H : LkHeapMap}
    (hsub : LkHeapSub Hsub H) (hst : StickyHeap Hsub) :
    StickySubPinned Hsub H :=
  ⟨Hsub, hsub, hst, LkHeapLe.refl Hsub⟩

/-- Witness that `H` contains a sticky-drop sub-heap realizing `decl` at `declPtr`. -/
@[expose] def StickyDeclIn (H : LkHeapMap) (declPtr : BitVec 64) (decl : LkDecl) : Prop :=
  ∃ Hsub : LkHeapMap, LkHeapSub Hsub H ∧ StickyHeap Hsub ∧
    decl.Realizes Hsub LkPersistMap.empty declPtr

/-- `StickyDeclIn · declPtr decl` is sticky-monotone (`StickyMonoPred`). -/
theorem stickyDeclIn_mono {declPtr : BitVec 64} {decl : LkDecl} :
    StickyMonoPred (fun H => StickyDeclIn H declPtr decl) := by
  intro H1 H2 hle ⟨Hsub, hsub, hst, hd⟩
  obtain ⟨Hsub', hsub', hst', hleSub⟩ := lkHeapSub_push_sticky hsub hst hle
  exact ⟨Hsub', hsub', hst', liveDeclIn_mono hleSub hd⟩

/-- Level-parameter list carried by a declaration (for `univAddDeclDen`'s `denVExpr` context). -/
@[expose] def lkDeclLevelParams : LkDecl → List LkName
  | .axDecl av => av.toConstantVal.levelParams
  | .defnDecl dv => dv.toConstantVal.levelParams
  | .thmDecl tv => tv.toConstantVal.levelParams
  | .opaqueDecl ov => ov.toConstantVal.levelParams
  | .quotDecl => []
  | .mutualDefnDecl _ => []
  | .inductDecl lps _ _ _ => lps

/-- Complete discharge of `DeclCicBridge.AddDeclPayloadU` on `univAddDeclDen` for ALL **6**
non-inductive `LkDecl` kinds (`.axDecl`, `.defnDecl`, `.thmDecl`, `.opaqueDecl`, `.quotDecl`,
`.mutualDefnDecl`), assembling:
- ALL 10 fields of `CValHeapFaithful` (`univAddDeclDen_cvalHeapFaithful`),
- `AddConstFaithful` (`univAddDeclDen_addConstFaithful`),
- `CleanUpdFaithful` (`univAddDeclDen_cleanUpdFaithful`),
- `QuotHeapFaithful` (`univAddDeclDen_quotHeapFaithful`), and
- Exact C0 header, field, expression, and safety-byte layout extraction. -/
theorem univAddDeclDen_addDeclPayloadU {allowNested : Bool}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Hsub : LkHeapMap}
    {pinned : LkHeapMap → Prop} {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext) (hMono : StickyMonoPred pinned)
    (hPin : ∀ H, pinned H → StickySubPinned Hsub H)
    (hDecl : decl.Realizes Hsub LkPersistMap.empty declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl) pinned).denEnv
      m envPtr lkenv) :
    AddDeclPayloadU allowNested Γext Ψ ro
      (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl) pinned)
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m := by
  obtain ⟨H, _, _, _, hpinH, hHeapOf, hInv, _⟩ := univAddDeclDenEnv_to_core hEnv
  obtain ⟨Hs, hsubS, hstS, hleS⟩ := hPin H hpinH
  have hLeH : Hsub ⊆_heap H := hleS.trans (lkHeapSub_to_le hsubS)
  have hStH : stickyHeapOf rt opsPtr m Hs := univAddDeclDenEnv_sub_stickyHeapOf hHeapOf hsubS hstS
  have mkStickyCVal : ∀ {cvPtr : BitVec 64} {cv : LkConstantVal},
      cv.Realizes Hsub LkPersistMap.empty cvPtr →
      ∀ H', pinned H' → StickyCValIn H' cvPtr cv := by
    intro cvPtr cv hcv H' hpin'
    obtain ⟨Hs', hsub', hst', hle'⟩ := hPin H' hpin'
    exact ⟨Hs', hsub', hst', liveCValIn_mono_on hle' (heapClosed_true Hsub) trivial hcv⟩
  have mkLiveCInfo : ∀ {ci : LkConstInfo},
      ci.Realizes Hsub LkPersistMap.empty declPtr →
      ∀ H', pinned H' → LiveCInfoIn H' declPtr ci := by
    intro ci hci H' hpin'
    obtain ⟨Hs', hsub', _, hle'⟩ := hPin H' hpin'
    exact liveCInfoIn_mono (hle'.trans (lkHeapSub_to_le hsub')) hci
  cases decl with
  | axDecl av =>
    obtain ⟨vp0, hc0, cv0, hc1, hcv0⟩ := hDecl
    have hc0H := liftCtor_ad hLeH hc0
    have hc1H := liftCtor_ad hLeH hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      univAddDeclDen_addConstFaithful hMono
        (mkLiveCInfo (ci := .axInfo av) ⟨vp0, hc0, cv0, hc1, hcv0⟩),
      univAddDeclDen_cleanUpdFaithful hExt⟩
    intro v Rv cv Rcv iu Riu hmv hmcv hmiu
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by
      simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    refine ⟨fun hsf => ?_, univAddDeclDen_cvalHeapFaithful hExt (mkStickyCVal hcv0)⟩
    have hsc := liveCtor_scalar0_det hInv hc1H hmiu
    rw [hsf] at hsc; exact hsc
  | defnDecl dv =>
    obtain ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩ := hDecl
    have hc0H := liftCtor_ad hLeH hc0
    have hc1H := liftCtor_ad hLeH hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      univAddDeclDen_addConstFaithful hMono
        (mkLiveCInfo (ci := .defnInfo dv)
          ⟨vp0, hc0, cv0, val0, hp0, ap0, hc1, hcv0, hval0, hhints0, hall0⟩),
      univAddDeclDen_cleanUpdFaithful hExt⟩
    intro v Rv cv Rcv val Rval saf Rsaf hmv hmcv hmval hmsaf
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by
      simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    have hval : val = val0 := liveCtor_field_det hInv hc1H (idx := 1) (by simp) hmval
    subst hval
    refine ⟨fun hsf => ?_, ⟨Hs, hStH, liveExprIn_mono hleS hval0⟩,
      univAddDeclDen_cvalHeapFaithful hExt (mkStickyCVal hcv0)⟩
    have hsc := liveCtor_scalar0_det hInv hc1H hmsaf
    rw [hsf] at hsc; exact hsc
  | thmDecl tv =>
    obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl
    have hc0H := liftCtor_ad hLeH hc0
    have hc1H := liftCtor_ad hLeH hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      univAddDeclDen_addConstFaithful hMono
        (mkLiveCInfo (ci := .thmInfo tv) ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩),
      univAddDeclDen_cleanUpdFaithful hExt⟩
    intro v Rv cv Rcv ty Rty val Rval hmv hmcv hmty hmval
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by
      simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    have hval : val = val0 := liveCtor_field_det hInv hc1H (idx := 1) (by simp) hmval
    subst hval
    have hcv0Save := hcv0
    obtain ⟨_, _, ty0, hcCv, _, _, hty0⟩ := hcv0
    have hty : ty = ty0 :=
      liveCtor_field_det hInv (liftCtor_ad hLeH hcCv) (idx := 2) (by simp) hmty
    subst hty
    exact ⟨⟨Hs, hStH, liveExprIn_mono hleS hty0⟩, ⟨Hs, hStH, liveExprIn_mono hleS hval0⟩,
      univAddDeclDen_cvalHeapFaithful hExt (mkStickyCVal hcv0Save)⟩
  | opaqueDecl ov =>
    obtain ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩ := hDecl
    have hc0H := liftCtor_ad hLeH hc0
    have hc1H := liftCtor_ad hLeH hc1
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_,
      univAddDeclDen_addConstFaithful hMono
        (mkLiveCInfo (ci := .opaqueInfo ov) ⟨vp0, hc0, cv0, val0, ap0, hc1, hcv0, hval0, hall0⟩),
      univAddDeclDen_cleanUpdFaithful hExt⟩
    intro v Rv cv Rcv val Rval hmv hmcv hmval
    have hv : v = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmv
    subst hv
    have hmcv' : (cell64 (v + BitVec.ofNat 64 (8 + 0 * 8)) cv ⋆ Rcv) m := by
      simpa using hmcv
    have hcv : cv = cv0 := liveCtor_field_det hInv hc1H (idx := 0) (by simp) hmcv'
    subst hcv
    have hval : val = val0 := liveCtor_field_det hInv hc1H (idx := 1) (by simp) hmval
    subst hval
    exact ⟨⟨Hs, hStH, liveExprIn_mono hleS hval0⟩,
      univAddDeclDen_cvalHeapFaithful hExt (mkStickyCVal hcv0)⟩
  | quotDecl =>
    exact ⟨hDecl, univAddDeclDen_quotHeapFaithful hExt hMono⟩
  | mutualDefnDecl vs =>
    obtain ⟨vp0, hc0, hvs⟩ := hDecl
    have hc0H := liftCtor_ad hLeH hc0
    refine ⟨hc0.2.1, fun hdr R hH => liveCtor_hdr_tag_det (by decide) hInv hc0H hH, ?_⟩
    cases vs with
    | nil =>
      intro vsP R0 hmvs
      have hEq : vsP = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmvs
      subst hEq; rw [hvs]; exact Or.inr (by decide)
    | cons first rest =>
      obtain ⟨hd0, tl0, hcCons, hFirst, _⟩ := hvs
      obtain ⟨cv0, val0, hp0, ap0, hcDef, _⟩ := hFirst
      intro vsP R0 hd R1 saf R2 hmvs hmhd hmsaf hsf
      have hEqVs : vsP = vp0 := liveCtor_field_det hInv hc0H (idx := 0) (by simp) hmvs
      subst hEqVs
      have hEqHd : hd = hd0 :=
        liveCtor_field_det hInv (liftCtor_ad hLeH hcCons) (idx := 0) (by simp) hmhd
      subst hEqHd
      have hsc := liveCtor_scalar0_det hInv (liftCtor_ad hLeH hcDef) hmsaf
      rw [hsf] at hsc; rw [hsc]; decide
  | inductDecl lps np tys isU =>
    exact absurd rfl (hNotInd lps np tys isU)

/-- Complete discharge of bounded `DeclCicBridge.AddDeclPayloadB` (`Sort 0 .. Sort 8`, `0` hyps
beyond `std3`) on `univAddDeclDen` for ALL **6** non-inductive `LkDecl` kinds! -/
theorem univAddDeclDen_addDeclPayloadB {allowNested : Bool} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Hsub : LkHeapMap}
    {pinned : LkHeapMap → Prop} {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext) (hMono : StickyMonoPred pinned)
    (hPin : ∀ H, pinned H → StickySubPinned Hsub H)
    (hDecl : decl.Realizes Hsub LkPersistMap.empty declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl) pinned).denEnv
      m envPtr lkenv) :
    AddDeclPayloadB allowNested bud Γext Ψ ro
      (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl) pinned)
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m := by
  have hU := univAddDeclDen_addDeclPayloadU (allowNested := allowNested) (Γext := Γext)
    (Ψ := Ψ) (ro := ro) (pool := pool) hExt hMono hPin hDecl hNotInd hEnv
  cases decl with
  | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)
  | axDecl _ => exact hU
  | defnDecl _ => exact hU
  | thmDecl _ => exact hU
  | opaqueDecl _ => exact hU
  | quotDecl => exact hU
  | mutualDefnDecl _ => exact hU

/-- Convenience specialization of `univAddDeclDen_addDeclPayloadU` to
`pinned := StickySubPinned Hsub`. -/
theorem univAddDeclDen_addDeclPayloadU_sticky {allowNested : Bool}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Hsub : LkHeapMap}
    {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext)
    (hDecl : decl.Realizes Hsub LkPersistMap.empty declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl)
      (StickySubPinned Hsub)).denEnv m envPtr lkenv) :
    AddDeclPayloadU allowNested Γext Ψ ro
      (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl) (StickySubPinned Hsub))
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m :=
  univAddDeclDen_addDeclPayloadU hExt stickySubPinned_mono (fun _ h => h) hDecl hNotInd hEnv

/-- Convenience specialization of `univAddDeclDen_addDeclPayloadB` to
`pinned := StickySubPinned Hsub`. -/
theorem univAddDeclDen_addDeclPayloadB_sticky {allowNested : Bool} {bud : VBudget}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {env : Spec.VEnv} {lkenv : LkEnv} {Hsub : LkHeapMap}
    {decl : LkDecl} {m : Mem 64}
    (hExt : AddDeclCoreExtCompat Γext)
    (hDecl : decl.Realizes Hsub LkPersistMap.empty declPtr)
    (hNotInd : ∀ lps np tys isU, decl ≠ .inductDecl lps np tys isU)
    (hEnv : (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl)
      (StickySubPinned Hsub)).denEnv m envPtr lkenv) :
    AddDeclPayloadB allowNested bud Γext Ψ ro
      (univAddDeclDen rt addrs opsPtr env lkenv (lkDeclLevelParams decl) (StickySubPinned Hsub))
      addrs env lkenv rt pool envPtr declPtr opsPtr decl m :=
  univAddDeclDen_addDeclPayloadB hExt stickySubPinned_mono (fun _ h => h) hDecl hNotInd hEnv

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 StickySubPinned
#assert_std3 stickySubPinned_mono
#assert_std3 stickySubPinned_of_sub
#assert_std3 StickyDeclIn
#assert_std3 stickyDeclIn_mono
#assert_std3 lkDeclLevelParams
#assert_std3 univAddDeclDen_addDeclPayloadU
#assert_std3 univAddDeclDen_addDeclPayloadB
#assert_std3 univAddDeclDen_addDeclPayloadU_sticky
#assert_std3 univAddDeclDen_addDeclPayloadB_sticky

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWp
