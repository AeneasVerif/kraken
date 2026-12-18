/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotWl
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Generalized Freeing & Non-Freeing ST `lk_dec` on `SfEnvLiveCoreAt` (`UnivAddDeclCoreWpQuotDrop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3` on
100% of public declarations, `0` `sorry`, `0` `maxHeartbeats`) unified ST `lk_dec` engine powering
BOTH `CValHeapFaithful.dec_preserves_env` (`UnivAddDeclCoreWpEnv`) AND `QuotHeapFaithful`
(`UnivAddDeclCoreWpQuotCheck`):

1. **Scoped `TempDagPost` Preservation for `LkWorklistDrop` & `LkWorklistDropOomSafe`:**
   - `lkWorklistDrop_tempDagPost` and `lkWorklistDropOomSafe_tempDagPost`.
2. **Unified `m_active`/`m_passive` Freeing `lk_dec` Step (`sfEnvLiveCoreAt_drop_temp_step`):**
   - ZERO `IntervalNotInLive` (`opsPtr`, `envPtr`, `entries`, `ctxRaw`, `stRaw`, `decls` may all
     be live in `rt->mh`),
   - ZERO `p < 2^48`, ZERO `o.pay.mpzBuf? = none`, ZERO `StickyHeap`, ZERO exact `live` equality!
   - Preserves `SfEnvLiveCoreAt`, `lkAddDeclTcOpsMem`, `ExtFrame`, `F`, `KeepMeta` (via
     `KeepMetaOnFrame`), `LkHeapLeOn (HeapReach H0 Roots)`, `ExtraLivePinSafe`, and yields
     exact `TempDagPost H H_new D B`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnvMut
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotWl

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddDeclCoreWpQuotDrop leaked arch imports: {arch.toList}"

private theorem sep_here {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : ∃ F, (P ⋆ F) m :=
  ⟨emp, by rwa [sep_emp]⟩

private theorem sep_in_l {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, A m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hA, _⟩ := sep_iff.mp h
  obtain ⟨F, hF⟩ := k hA
  have t : ((P ⋆ F) ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hF, rfl⟩
  rw [sep_assoc] at t; exact ⟨F ⋆ Eq m2, t⟩

private theorem sep_in_r {A B P : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B) m) (k : ∀ {m'}, B m' → ∃ F, (P ⋆ F) m') : ∃ F, (P ⋆ F) m :=
  sep_in_l (sep_comm A B ▸ h) k

local syntax "sep_pick " ident : tactic
local macro_rules
  | `(tactic| sep_pick $h) =>
    `(tactic| first
      | exact sep_here $h
      | (refine sep_in_r $h fun $h => ?_; sep_pick $h)
      | (refine sep_in_l $h fun $h => ?_; sep_pick $h))

private theorem sep_disjoint_mem_d {P1 P2 : Mem 64 → Prop} {m : Mem 64} {k : BitVec 64}
    (h : (P1 ⋆ P2) m) (h1 : ∀ m1, P1 m1 → k ∈ m1) (h2 : ∀ m2, P2 m2 → k ∈ m2) : False := by
  obtain ⟨m1, m2, _, hd, hm1, hm2⟩ := sep_iff.mp h
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨h1 m1 hm1, h2 m2 hm2⟩)

private theorem lkHeapObjsMem_perm_d {H : LkHeapMap} :
    ∀ {l1 l2 : List (BitVec 64)}, List.Perm l1 l2 →
      lkHeapObjsMem H l1 = lkHeapObjsMem H l2
  | _, _, .nil => rfl
  | _, _, .cons _ hp => by dsimp only [lkHeapObjsMem]; rw [lkHeapObjsMem_perm_d hp]
  | _, _, .swap _ _ _ => by dsimp only [lkHeapObjsMem]; ac_rfl
  | _, _, .trans h1 h2 => (lkHeapObjsMem_perm_d h1).trans (lkHeapObjsMem_perm_d h2)

private theorem lkHeapObjsMem_append_d {H : LkHeapMap} :
    ∀ (l1 l2 : List (BitVec 64)),
      lkHeapObjsMem H (l1 ++ l2) = (lkHeapObjsMem H l1 ⋆ lkHeapObjsMem H l2)
  | [], l2 => by dsimp only [List.nil_append, lkHeapObjsMem]; rw [sep_comm, sep_emp]
  | a :: as, l2 => by
    dsimp only [List.cons_append, lkHeapObjsMem]
    rw [lkHeapObjsMem_append_d as l2, sep_assoc]

private theorem lkHeapObjsMem_congr_d {H1 H2 : LkHeapMap} :
    ∀ {l : List (BitVec 64)}, (∀ p ∈ l, H1 p = H2 p) → lkHeapObjsMem H1 l = lkHeapObjsMem H2 l
  | [], _ => rfl
  | a :: as, heq => by
    dsimp only [lkHeapObjsMem]
    rw [heq a List.mem_cons_self, lkHeapObjsMem_congr_d (fun p hp =>
      heq p (List.mem_cons_of_mem _ hp))]

private theorem lkDecRc1_fields_d (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 1. Exact `m_active`/`m_passive` Split & `sfEnvLiveCoreAt_drop_free_step` -/

/-- Bundled pre-state witnesses for the freeing `LkTwoZoneInv` branch of `lk_dec`. -/
private structure FreeDropCtx (rt envPtr : BitVec 64) (H : LkHeapMap) (lkenv : LkEnv)
    (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot)
    (Ppass : Mem 64 → Prop) (D B : BitVec 64 → Prop) (parent : BitVec 64 → BitVec 64)
    (m : Mem 64) : Type where
  regs : List RegionEntry
  live : AllocMap
  rm : LkRtMeta
  addrsH : List (BitVec 64)
  H_heap : LkHeapMap
  H_persist : LkPersistMap
  mF2 : Mem 64
  mPass : Mem 64
  addrsZ : List (BitVec 64)
  addrsZ_only : List (BitVec 64)
  hndH : addrsH.Nodup
  hdomH : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH
  hwfH : ∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
    o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
    LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)
  henvNe : envPtr ≠ 0#64
  hqi : ((qi &&& 1#32) != 0#32) = lkenv.quotInit
  htl : tl.toNat = lkenv.trustLevel
  hsl : slots.length = cap.toNat
  hc0 : cap = 0#64 → es = 0#64 ∧ len = 0#64
  hcne : cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
    cap.toNat * 32 ≤ allocCap (cap.toNat * 32) ∧ allocCap (cap.toNat * 32) ≤ 2 ^ 64 ∧
    live es = some (allocCap (cap.toNat * 32))
  hcnt : lkEnvCountUsed slots = len.toNat
  hpwf : LkEnvProbeWf slots
  hsnd : ∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
    ∃ (nm : LkName) (ci : LkConstInfo),
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
      LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci
  hcmp : ∀ nm ci, lkenv.find? nm = some ci →
    ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
      LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci
  hunu : ∀ ent ∈ slots, (ent.state &&& 3#64) ≠ 1#64 → ent.name = 0#64
  hndZ : addrsZ.Nodup
  hdomZ : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrsZ
  hSubHZ : ∀ p, p ∈ addrsH → p ∈ addrsZ
  hZonlyDef : addrsZ_only = addrsZ.filter (fun p => decide (p ∉ addrsH))
  hPermZ : List.Perm addrsZ (addrsH ++ addrsZ_only)
  hZonlySing : ∀ m1 m2,
    lkHeapObjsMem (pinMap m H_heap) addrsZ_only m1 →
    lkHeapObjsMem (pinMap m H_heap) addrsZ_only m2 → m1 = m2
  hZonlyNoMpz : ∀ q oZ, q ∈ addrsZ_only → H_heap q = some oZ → oZ.pay.mpzBuf? = none
  hZonlyTag : ∀ q oZ, q ∈ addrsZ_only → H_heap q = some oZ →
    oZ.hdr.tag.toNat ≤ lkMaxCtorTag ∨ oZ.hdr.tag.toNat = lkTagSArray
  hZonlyLive : ∀ q oZ, H_heap q = some oZ → live q = some oZ.cap
  hwfZ_all : ∀ q oZ, H_heap q = some oZ → oZ.pay.Wf oZ.hdr oZ.cap
  hRecover : ∀ p oH oZ hdr', H p = some oH → H_heap p = some oZ →
    hdr'.tag = oH.hdr.tag ∧ hdr'.other = oH.hdr.other ∧ hdr'.csSz = oH.hdr.csSz →
    oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧ oZ.pay.children = oH.pay.children ∧
    oZ.pay.mpzBuf? = oH.pay.mpzBuf? ∧
    ∀ mx, { pinObj m p oZ with hdr := hdr' }.atPtr p mx → { oH with hdr := hdr' }.atPtr p mx
  hDagPin : TempDagWf (pinMap m H_heap) D
    (fun b => B b ∧ ∃ x o, D x ∧ H x = some o ∧ b ∈ o.pay.children) parent
  hPassM : Ppass mPass
  hPassEq : ∀ m1, (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆
    LkPersistMem H_persist ⋆ Eq mF2) m1 → m1 = mPass
  hPassInZonly : ∀ p c, live p = some c → p ∈ mPass → p ∈ addrsZ_only
  hActiveM : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
    lkHeapObjsMem H addrsH) ⋆ Eq mPass) m
  hPinTzM : (LkTwoZoneInv rt (pinMap m H_heap) H_persist ⋆ Eq mF2) m
  hExtraPin : ExtraLivePinSafe rt H rm live m

private theorem freeDropCtx_build_subHZ {rt : BitVec 64} {H H_heap : LkHeapMap}
    {regsZ : List RegionEntry} {liveZ : AllocMap} {rmZ : LkRtMeta}
    {addrsH addrsZ dsRestZ : List (BitVec 64)} {dsCapZ : Nat}
    {m mHz mP mF2 : Mem 64} {P_objs : Mem 64 → Prop}
    (hndH : addrsH.Nodup) (hdomH : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH)
    (hwfH : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧ ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ liveZ mpD = some lcap)
    (hdomZ : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrsZ)
    (hcapPosZ : 0 < rmZ.delCap →
      rmZ.delStack ≠ 0#64 ∧ liveZ rmZ.delStack = some dsCapZ ∧
      rmZ.delCap * 8 ≤ dsCapZ ∧ dsCapZ ≤ 2 ^ 64 ∧
        ([] : List (BitVec 64)).length + dsRestZ.length = rmZ.delCap)
    (hwfZ : ∀ p o, (H_heap p = some o ∨ LkHeapMap.empty p = some o) →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ liveZ mpD = some lcap)
    (hliveDomZ : ∀ p, (∃ c, liveZ p = some c) ↔
      p ∈ addrsZ ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < rmZ.delCap ∧ p = rmZ.delStack) ∨
      ∃ q oq lcap, (H_heap q = some oq ∨ LkHeapMap.empty q = some oq) ∧
        oq.pay.mpzBuf? = some (p, lcap))
    (hmHz : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
      (if rmZ.delCap = 0 then emp
       else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
      lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) mHz)
    (hExtraM : ExtraLivePinSafe rt H rmZ liveZ m)
    (hHzObjHdr : ∀ q oZ, H_heap q = some oZ →
      ∃ Rq, (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        LeanObjHdr.bytesRep.atPtr q oZ.hdr ⋆ Rq) m)
    (hHzFlat : (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (Eq mP ⋆ Eq mF2)) m)
    (hObjsHFlat : (lkHeapObjsMem H addrsH ⋆ P_objs) m)
    (hNotDelOfH : ∀ p, p ∈ addrsH → 0 < rmZ.delCap → p ≠ rmZ.delStack)
    (hRecover : ∀ p oH oZ hdr', H p = some oH → H_heap p = some oZ →
      hdr'.tag = oH.hdr.tag ∧ hdr'.other = oH.hdr.other ∧ hdr'.csSz = oH.hdr.csSz →
      oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧ oZ.pay.children = oH.pay.children ∧
      oZ.pay.mpzBuf? = oH.pay.mpzBuf? ∧
      ∀ mx, { pinObj m p oZ with hdr := hdr' }.atPtr p mx → { oH with hdr := hdr' }.atPtr p mx) :
    ∀ p, p ∈ addrsH → p ∈ addrsZ := by
  have hExtraZ := hExtraM
  intro p hpH
  obtain ⟨oH, hoH⟩ := (hdomH p).mpr hpH
  have hlvP : liveZ p = some oH.cap := (hwfH p oH hoH).2.2.2.2.1
  rcases (hliveDomZ p).mp ⟨oH.cap, hlvP⟩ with hpZ | hnil | ⟨hpos, hds⟩ | ⟨r, oZr, lcap, hrH, hmp⟩
  · exact hpZ
  · cases hnil
  · exact False.elim (hNotDelOfH p hpH hpos hds)
  · rcases hrH with hrZ | hrQ
    · -- `r` is in `H_heap` with `oZr.pay.mpzBuf? = some (p, lcap)`!
      have hwfR := hwfZ r oZr (Or.inl hrZ)
      have htagR : oZr.hdr.tag.toNat = lkTagMpz := by
        cases hpay : oZr.pay with
        | mpz _ _ _ _ _ =>
          rw [hpay] at hwfR; exact hwfR.2.2.2.2.2.1.1
        | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
        | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
          rw [hpay] at hmp; cases hmp
      have hRNotH : H r = none := by
        cases hrH' : H r with
        | none => rfl
        | some oHr =>
          have hrec := hRecover r oHr oZr oHr.hdr hrH' hrZ ⟨rfl, rfl, rfl⟩
          have hmpH : oHr.pay.mpzBuf? = some (p, lcap) := hrec.2.2.2.1.symm.trans hmp
          have hpr : r ≠ p := (hwfH r oHr hrH').2.2.2.2.2.2.2 p lcap hmpH |>.2.1.symm
          have hcapP : 0 < oH.cap := by
            have hw := (hwfH p oH hoH).2.2.2.2.2.1
            cases hpay : oH.pay <;> rw [hpay] at hw <;> dsimp only [LkObjPayload.Wf] at hw <;> omega
          have hlcapEq : lcap = oH.cap :=
            Option.some.inj ((hwfH r oHr hrH').2.2.2.2.2.2.2 p lcap hmpH |>.2.2.symm.trans hlvP)
          obtain ⟨mO, _, _, _, hO, _⟩ := sep_iff.mp hObjsHFlat
          have hspO := lkHeapObjsMem_split_elem hrH' hndH ((hdomH r).mp ⟨oHr, hrH'⟩) hO
          have hpInEr : p ∈ addrsH.erase r :=
            (List.mem_erase_of_ne hpr.symm).mpr hpH
          have hErP : (H.erase r) p = some oH := by simp [LkHeapMap.erase, hpr.symm, hoH]
          exact False.elim (sep_disjoint_mem_d hspO (k := p)
            (fun m1 hm1 => by
              have h := lkHeapObj_atPtr_has_mpz_byte (hwfH r oHr hrH').2.2.2.2.2.1 hmpH hm1
                (hlcapEq ▸ hcapP)
              rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h)
            (fun m2 hm2 => by
              simpa using lkHeapObjsMem_has_byte_p hcapP hpInEr hErP hm2))
      have hRNotDel : 0 < rmZ.delCap → r ≠ rmZ.delStack := by
        intro hpos heq
        have hrcap : 0 < oZr.cap := by
          have hw := hwfR.2.2.2.2.2.1
          cases hpay : oZr.pay <;> rw [hpay] at hw <;> dsimp only [LkObjPayload.Wf] at hw <;> omega
        have hcb : 0 < dsCapZ := by have := (hcapPosZ hpos).2.2.1; omega
        have hDisjZ : ((array64 rmZ.delStack dsRestZ ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
            lkHeapObjsMem H_heap addrsZ ⋆
            (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
             lkHeapObjsMem LkHeapMap.empty [])) mHz := by
          rw [ite_eq_right (by omega : rmZ.delCap ≠ 0), List.nil_append] at hmHz
          have e : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
              (array64 rmZ.delStack dsRestZ ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                 (dsCapZ - rmZ.delCap * 8)) ⋆
              lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) =
            ((array64 rmZ.delStack dsRestZ ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                (dsCapZ - rmZ.delCap * 8)) ⋆
              lkHeapObjsMem H_heap addrsZ ⋆
              (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
               lkHeapObjsMem LkHeapMap.empty [])) := by ac_rfl
          exact e ▸ hmHz
        rw [sep_assoc] at hDisjZ
        exact sep_disjoint_mem_d hDisjZ (k := r)
          (fun m1 hm1 => by
            have hlZ := (hcapPosZ hpos).2.2.2.2; simp only [List.length_nil, Nat.zero_add] at hlZ
            simpa [heq] using mem_in_array64_reg_p (by rw [hlZ]; exact (hcapPosZ hpos).2.2.1)
              (by rw [hlZ]; exact hm1) hcb)
          (fun m2 hm2 => by
            obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
            rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
            simpa using lkHeapObjsMem_has_byte_p hrcap ((hdomZ r).mp ⟨oZr, hrZ⟩) hrZ ha)
      obtain ⟨Rr, hmR⟩ := lkHeapZoneInv_obj_sep_d hrZ hHzFlat
      have hHdrR : (LeanObjHdr.bytesRep.atPtr r oZr.hdr ⋆ (oZr.pay.atPtr r oZr.cap ⋆ Rr)) m := by
        dsimp only [LkHeapObj.atPtr] at hmR; rwa [sep_assoc] at hmR
      by_cases hMpzOfH : ∃ p2 oH2, H p2 = some oH2 ∧ oH2.pay.mpzBuf? = some (r, oZr.cap)
      · obtain ⟨p2, oH2, hp2, hmp2⟩ := hMpzOfH
        obtain ⟨mpA, mpS, limbs, hpay2, hposL, hnotMpz⟩ :=
          hExtraM.2 p2 oH2 r oZr.cap hp2 hmp2
        obtain ⟨R2, hm2⟩ := lkHeapObjsMem_obj_sep_at hndH ((hdomH p2).mp ⟨oH2, hp2⟩) hp2 hObjsHFlat
        have hrNe0 : r ≠ 0#64 := (hwfH p2 oH2 hp2).2.2.2.2.2.2.2 r oZr.cap hmp2 |>.1
        cases hlimbs : limbs with
        | nil => rw [hlimbs] at hposL; cases hposL
        | cons l0 lrest =>
          have hcellL0 : ∃ Rl, (cell64 r l0 ⋆ Rl) m := by
            dsimp only [LkHeapObj.atPtr] at hm2; rw [hpay2, hlimbs] at hm2
            dsimp only [LkObjPayload.atPtr] at hm2; rw [ite_eq_right hrNe0] at hm2
            rw [array64_cons] at hm2; sep_pick hm2
          obtain ⟨Rl, hRl⟩ := hcellL0
          have hwEq : oZr.hdr.toWord = l0 := upCell64_det ⟨_, hHdrR⟩ ⟨Rl, hRl⟩
          have hne := hnotMpz oZr.hdr (by rw [hlimbs]; exact hwEq) hwfR.2.2.2.1
          exact absurd htagR hne
      · have hExR : ExtraLive H rmZ liveZ r oZr.cap :=
          ⟨hwfR.2.2.2.2.1, hRNotH, hRNotDel, fun p2 oH2 hp2 hmp2 => hMpzOfH ⟨p2, oH2, hp2, hmp2⟩⟩
        obtain ⟨Rr', hRr'⟩ := hHzObjHdr r oZr hrZ
        have hTagOk := hExtraZ.1 r oZr.cap hExR oZr.hdr regsZ rmZ Rr' hRr' hwfR.2.2.2.1
        rw [htagR] at hTagOk
        simp only [lkTagMpz, lkMaxCtorTag, lkTagSArray] at hTagOk; omega
    · cases hrQ

private theorem freeDropCtx_build_pinTz {rt : BitVec 64} {H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {regsZ : List RegionEntry} {liveZ : AllocMap}
    {rmZ : LkRtMeta} {addrsZ dsRestZ : List (BitVec 64)} {dsCapZ : Nat}
    {m mTZ mF2 mHz mP : Mem 64}
    (huTZ : mTZ.union mF2 = m) (hdTZ : mTZ.inter mF2 = ∅)
    (hDisjHP : TwoZoneDisjoint H_heap H_persist)
    (huZ : mHz.union mP = mTZ) (hdZ : mHz.inter mP = ∅)
    (hndZ : addrsZ.Nodup) (hdomZ : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrsZ)
    (hdelLenZ : rmZ.delLen = 0) (hdelLeZ : rmZ.delLen ≤ rmZ.delCap)
    (hliveObjsZ : rmZ.liveObjs = addrsZ.length + ([] : List (BitVec 64)).length)
    (hcap0Z : rmZ.delCap = 0 → rmZ.delStack = 0#64 ∧ dsRestZ = [] ∧ dsCapZ = 0)
    (hcapPosZ : 0 < rmZ.delCap →
      rmZ.delStack ≠ 0#64 ∧ liveZ rmZ.delStack = some dsCapZ ∧
      rmZ.delCap * 8 ≤ dsCapZ ∧ dsCapZ ≤ 2 ^ 64 ∧
        ([] : List (BitVec 64)).length + dsRestZ.length = rmZ.delCap)
    (hwfZ : ∀ p o, (H_heap p = some o ∨ LkHeapMap.empty p = some o) →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ liveZ mpD = some lcap)
    (hliveDomZ : ∀ p, (∃ c, liveZ p = some c) ↔
      p ∈ addrsZ ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < rmZ.delCap ∧ p = rmZ.delStack) ∨
      ∃ q oq lcap, (H_heap q = some oq ∨ LkHeapMap.empty q = some oq) ∧
        oq.pay.mpzBuf? = some (p, lcap))
    (hmHz : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
      (if rmZ.delCap = 0 then emp
       else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
      lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) mHz)
    (hP : LkPersistMem H_persist mP) :
    (LkTwoZoneInv rt (pinMap m H_heap) H_persist ⋆ Eq mF2) m := by
  have hObjsPin : (lkHeapObjsMem (pinMap m H_heap) addrsZ ⋆
      (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
       (if rmZ.delCap = 0 then emp
        else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
             region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) m := by
    have hObjsOrig : (lkHeapObjsMem H_heap addrsZ ⋆
        (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
         (if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) m := by
      have s : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
          Eq mF2) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
      have e : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
          Eq mF2) =
        (lkHeapObjsMem H_heap addrsZ ⋆
          (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
           (if rmZ.delCap = 0 then emp
            else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                 region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                   (dsCapZ - rmZ.delCap * 8)) ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) := by ac_rfl
      exact e ▸ s
    exact (lkHeapObjsMem_pinMap (fun p o ho => (hwfZ p o (Or.inl ho)).2.2.2.2.2.1) hObjsOrig).1
  have hHzPin : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
      (if rmZ.delCap = 0 then emp
       else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
      lkHeapObjsMem (pinMap m H_heap) addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
      Eq mP) ⋆ Eq mF2) m := by
    have e : (lkHeapObjsMem (pinMap m H_heap) addrsZ ⋆
        (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
         (if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) =
      (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        (if rmZ.delCap = 0 then emp
         else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
              region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
        lkHeapObjsMem (pinMap m H_heap) addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
        Eq mP) ⋆ Eq mF2) := by ac_rfl
    exact e ▸ hObjsPin
  obtain ⟨mA, mB, huA, hdA, hA, hB⟩ := sep_iff.mp hHzPin
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hA
  refine sep_iff.mpr ⟨mA, mB, huA, hdA, ⟨fun p => ?_, sep_iff.mpr ⟨m1, m2, hu1, hd1, ?_, ?_⟩⟩, hB⟩
  · rcases hDisjHP p with hN | hP'
    · left; unfold pinMap; rw [hN]; rfl
    · right; exact hP'
  · refine ⟨regsZ, liveZ, rmZ, addrsZ, dsRestZ, dsCapZ, hndZ, List.nodup_nil,
      fun _ => Or.inr rfl, fun p => ?_, fun _ => by simp [LkHeapMap.empty],
      hdelLenZ, by omega, by assumption, hcap0Z, hcapPosZ, ?_, ?_, h1⟩
    · rw [← hdomZ p]; unfold pinMap
      cases H_heap p <;> simp
    · intro p o ho; rcases ho with ho | ho
      · unfold pinMap at ho
        cases h0 : H_heap p with
        | none => rw [h0] at ho; cases ho
        | some oz =>
          rw [h0] at ho; cases ho
          have hw := hwfZ p oz (Or.inl h0)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
            pinObj_wf hw.2.2.2.2.2.1,
            fun mpD lcap hmp =>
              hw.2.2.2.2.2.2 mpD lcap (by simpa [pinObj, pinPayload_mpzBuf] using hmp)⟩
      · cases ho
    · intro p; rw [hliveDomZ p]
      constructor
      · rintro (h | h | h | ⟨q, oq, lc, hq, hmp⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases hq with hq | hq
          · exact Or.inr (Or.inr (Or.inr ⟨q, pinObj m q oq, lc,
              Or.inl (by unfold pinMap; rw [hq]; rfl),
              by simpa [pinObj, pinPayload_mpzBuf] using hmp⟩))
          · cases hq
      · rintro (h | h | h | ⟨q, oq, lc, hq, hmp⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases hq with hq | hq
          · unfold pinMap at hq
            cases h0 : H_heap q with
            | none => rw [h0] at hq; cases hq
            | some oz =>
              rw [h0] at hq; cases hq
              exact Or.inr (Or.inr (Or.inr ⟨q, oz, lc, Or.inl h0,
                by simpa [pinObj, pinPayload_mpzBuf] using hmp⟩))
          · cases hq
  · subst h2; exact hP

private theorem freeDropCtx_build_passEq {rt : BitVec 64} {H H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {regs : List RegionEntry} {liveZ : AllocMap}
    {rm : LkRtMeta} {addrsH addrsZ addrsZ_only : List (BitVec 64)} {m mPass mF2 : Mem 64}
    (hdomH : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH)
    (hwfH : ∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧ ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ liveZ mpD = some lcap)
    (hRmDelLtH : rm.delCap < 2 ^ 64 ∧ rm.delLen < 2 ^ 64)
    (hndZ : addrsZ.Nodup) (hdomZ : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrsZ)
    (hwfZ : ∀ p o, (H_heap p = some o ∨ LkHeapMap.empty p = some o) →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ liveZ p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ liveZ mpD = some lcap)
    (hSubHZ : ∀ p, p ∈ addrsH → p ∈ addrsZ)
    (hPermZ : List.Perm addrsZ (addrsH ++ addrsZ_only))
    (hZonlySing : ∀ m1 m2,
      lkHeapObjsMem (pinMap m H_heap) addrsZ_only m1 →
      lkHeapObjsMem (pinMap m H_heap) addrsZ_only m2 → m1 = m2)
    (hRecover : ∀ p oH oZ hdr', H p = some oH → H_heap p = some oZ →
      hdr'.tag = oH.hdr.tag ∧ hdr'.other = oH.hdr.other ∧ hdr'.csSz = oH.hdr.csSz →
      oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧ oZ.pay.children = oH.pay.children ∧
      oZ.pay.mpzBuf? = oH.pay.mpzBuf? ∧
      ∀ mx, { pinObj m p oZ with hdr := hdr' }.atPtr p mx → { oH with hdr := hdr' }.atPtr p mx)
    (hActiveM : ((MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm liveZ ⋆
      lkHeapObjsMem H addrsH) ⋆ Eq mPass) m)
    (hPinTzM : (LkTwoZoneInv rt (pinMap m H_heap) H_persist ⋆ Eq mF2) m) :
    ∀ m1, (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆
      LkPersistMem H_persist ⋆ Eq mF2) m1 → m1 = mPass := by
  -- Split `hPinTzM` into `(m_active_Z) ⋆ (m_passive_Z)`!
  obtain ⟨mTZ', _, huTZ', hdTZ', ⟨_, hTzSep'⟩, rfl⟩ := sep_iff.mp hPinTzM
  obtain ⟨mHz', mP', huZ', hdZ', hHz', hP'⟩ := sep_iff.mp hTzSep'
  rcases hHz' with ⟨regsZ', liveZ', rmZ', addrsZ', dsRestZ', dsCapZ', hndZ', _, _, hdomZ', _,
    hdelLenZ', _, _, hcap0Z', hcapPosZ', hwfZ', _, hmHz'⟩
  -- Note `liveZ' = liveZ`, `rmZ' = rmZ`, `addrsZ'` is a permutation of `addrsZ`!
  have hPermZ' : List.Perm addrsZ' (addrsH ++ addrsZ_only) := by
    have hP1 : List.Perm addrsZ' addrsZ :=
      (List.perm_ext_iff_of_nodup hndZ' hndZ).mpr fun p => by
        rw [← hdomZ' p, ← hdomZ p]; unfold pinMap; cases H_heap p <;> simp
    exact hP1.trans hPermZ
  have hLiveZ' : liveZ' = liveZ := by
    have h1 : ∃ R, (MultiHeapInv rt regs liveZ ⋆ R) m := by sep_pick hActiveM
    have h2 : ∃ R, (MultiHeapInv rt regsZ' liveZ' ⋆ R) m := by
      have s : (((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
          (if rmZ'.delCap = 0 then emp
           else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
                region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
                  (dsCapZ' - rmZ'.delCap * 8)) ⋆
          lkHeapObjsMem (pinMap m H_heap) addrsZ' ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
          Eq mP') ⋆ Eq mF2) m :=
        sep_iff.mpr ⟨mTZ', mF2, huTZ', hdTZ', sep_iff.mpr ⟨mHz', mP', huZ', hdZ', hmHz', rfl⟩, rfl⟩
      sep_pick s
    obtain ⟨_, h1'⟩ := h1; obtain ⟨_, h2'⟩ := h2
    obtain ⟨_, hm1, _⟩ := sep_tighten_r h1'; obtain ⟨_, hm2, _⟩ := sep_tighten_r h2'
    exact (multiHeapInv_det_split hm2 hm1).2.1
  subst hLiveZ'
  have hRmDelLtZ' : rmZ'.delCap < 2 ^ 64 ∧ rmZ'.delLen < 2 ^ 64 := by
    refine ⟨?_, by rw [hdelLenZ']; decide⟩
    by_cases hc : rmZ'.delCap = 0
    · rw [hc]; decide
    · obtain ⟨_, _, hle, hfit, _⟩ := hcapPosZ' (Nat.pos_of_ne_zero hc); omega
  have hRmZ'DelEq : rmZ'.delStack = rm.delStack ∧ rmZ'.delLen = rm.delLen ∧
      rmZ'.delCap = rm.delCap := by
    have h1 : ∃ R, (lkRtMetaMem rt rm ⋆ R) m := by sep_pick hActiveM
    have h2 : ∃ R, (lkRtMetaMem rt rmZ' ⋆ R) m := by
      have s : (((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
          (if rmZ'.delCap = 0 then emp
           else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
                region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
                  (dsCapZ' - rmZ'.delCap * 8)) ⋆
          lkHeapObjsMem (pinMap m H_heap) addrsZ' ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
          Eq mP') ⋆ Eq mF2) m :=
        sep_iff.mpr ⟨mTZ', mF2, huTZ', hdTZ', sep_iff.mpr ⟨mHz', mP', huZ', hdZ', hmHz', rfl⟩, rfl⟩
      sep_pick s
    obtain ⟨_, h1'⟩ := h1; obtain ⟨_, h2'⟩ := h2
    exact lkRtMeta_del_eq hRmDelLtZ'.1 hRmDelLtH.1 hRmDelLtZ'.2 hRmDelLtH.2 h2' h1'
  have hActiveMZ' : ((MultiHeapInv rt regs liveZ' ⋆ lkRtMetaMem rt rm ⋆
      LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem H addrsH) ⋆ Eq mPass) m := by
    rwa [lkDelStackIdleMem_congr hRmZ'DelEq.1 hRmZ'DelEq.2.1 hRmZ'DelEq.2.2]
  -- Rewrite `lkHeapObjsMem (pinMap m H_heap) addrsZ'` as `addrsH ⋆ addrsZ_only`!
  rw [lkHeapObjsMem_perm_d hPermZ', lkHeapObjsMem_append_d] at hmHz'
  have hDelIdleZ' : ∀ md,
      (if rmZ'.delCap = 0 then emp
       else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
            region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
              (dsCapZ' - rmZ'.delCap * 8)) md →
      LkDelStackIdleMem rmZ' liveZ' md := by
    intro md hmd
    refine ⟨hdelLenZ', fun hc0 => ?_, fun hpos => ?_⟩
    · rw [ite_eq_left hc0] at hmd; exact ⟨(hcap0Z' hc0).1, hmd⟩
    · rw [ite_eq_right (by omega : rmZ'.delCap ≠ 0), List.nil_append] at hmd
      obtain ⟨hne, hlv, hle, hfit, hlen⟩ := hcapPosZ' hpos
      exact ⟨dsRestZ', dsCapZ', hne, hlv, hle, hfit, by simpa using hlen, hmd⟩
  have hDecActive : ((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
      LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem (pinMap m H_heap) addrsH) ⋆
      (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2)) m := by
    have s : (((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
        (if rmZ'.delCap = 0 then emp
         else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
              region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
                (dsCapZ' - rmZ'.delCap * 8)) ⋆
        (lkHeapObjsMem (pinMap m H_heap) addrsH ⋆ lkHeapObjsMem (pinMap m H_heap) addrsZ_only) ⋆
        lkHeapObjsMem LkHeapMap.empty []) ⋆ LkPersistMem H_persist) ⋆ Eq mF2) m :=
      sep_iff.mpr ⟨mTZ', mF2, huTZ', hdTZ', sep_iff.mpr ⟨mHz', mP', huZ', hdZ', hmHz', hP'⟩, rfl⟩
    have s1 : ((if rmZ'.delCap = 0 then emp
        else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
             region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
               (dsCapZ' - rmZ'.delCap * 8)) ⋆
        (MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
         lkHeapObjsMem (pinMap m H_heap) addrsH ⋆
         lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2)) m := by
      dsimp only [lkHeapObjsMem] at s
      have e : (((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
          (if rmZ'.delCap = 0 then emp
           else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
                region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
                  (dsCapZ' - rmZ'.delCap * 8)) ⋆
          (lkHeapObjsMem (pinMap m H_heap) addrsH ⋆ lkHeapObjsMem (pinMap m H_heap) addrsZ_only) ⋆
          emp) ⋆ LkPersistMem H_persist) ⋆ Eq mF2) =
        ((if rmZ'.delCap = 0 then emp
          else array64 rmZ'.delStack ([] ++ dsRestZ') ⋆
               region (rmZ'.delStack + BitVec.ofNat 64 (rmZ'.delCap * 8))
                 (dsCapZ' - rmZ'.delCap * 8)) ⋆
          (MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
           lkHeapObjsMem (pinMap m H_heap) addrsH ⋆
           lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2)) := by
        rw [sep_emp]; ac_rfl
      exact e ▸ s
    have s2 := sep_mono (P' := LkDelStackIdleMem rmZ' liveZ') hDelIdleZ' s1
    have e2 : (LkDelStackIdleMem rmZ' liveZ' ⋆
        (MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
         lkHeapObjsMem (pinMap m H_heap) addrsH ⋆
         lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2)) =
      ((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
        LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem (pinMap m H_heap) addrsH) ⋆
        (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2)) := by
      ac_rfl
    exact e2 ▸ s2
  obtain ⟨mActZ, mPassZ, huAZ, hdAZ, hActZ, hPassZ⟩ := sep_iff.mp hDecActive
  -- Cancel `MultiHeapInv` first (`mMH` identical on both sides!), then `lkRtMetaMem`, then
  -- `LkDelStackIdleMem`, then `lkHeapObjsMem ... addrsH`!
  have hMH_eq : ∃ mRemH mRemZ,
      (MultiHeapInv rt regs liveZ' ⋆ Eq mRemH) m ∧
      (MultiHeapInv rt regsZ' liveZ' ⋆ Eq mRemZ) m ∧
      ((lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem H addrsH) ⋆
        Eq mPass) mRemH ∧
      ((lkRtMetaMem rt rmZ' ⋆ LkDelStackIdleMem rmZ' liveZ' ⋆
        lkHeapObjsMem (pinMap m H_heap) addrsH) ⋆ Eq mPassZ) mRemZ := by
    have tH : (MultiHeapInv rt regs liveZ' ⋆
        ((lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem H addrsH) ⋆
          Eq mPass)) m := by
      have e : ((MultiHeapInv rt regs liveZ' ⋆ lkRtMetaMem rt rm ⋆
          LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem H addrsH) ⋆ Eq mPass) =
        (MultiHeapInv rt regs liveZ' ⋆
          ((lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem H addrsH) ⋆
            Eq mPass)) := by ac_rfl
      exact e ▸ hActiveMZ'
    have tZ : (MultiHeapInv rt regsZ' liveZ' ⋆
        ((lkRtMetaMem rt rmZ' ⋆ LkDelStackIdleMem rmZ' liveZ' ⋆
          lkHeapObjsMem (pinMap m H_heap) addrsH) ⋆ Eq mPassZ)) m := by
      have e : ((MultiHeapInv rt regsZ' liveZ' ⋆ lkRtMetaMem rt rmZ' ⋆
          LkDelStackIdleMem rmZ' liveZ' ⋆ lkHeapObjsMem (pinMap m H_heap) addrsH) ⋆ Eq mPassZ) =
        (MultiHeapInv rt regsZ' liveZ' ⋆
          ((lkRtMetaMem rt rmZ' ⋆ LkDelStackIdleMem rmZ' liveZ' ⋆
            lkHeapObjsMem (pinMap m H_heap) addrsH) ⋆ Eq mPassZ)) := by ac_rfl
      exact e ▸ sep_iff.mpr ⟨mActZ, mPassZ, huAZ, hdAZ, hActZ, rfl⟩
    obtain ⟨mRH, hmRH, hRH⟩ := sep_tighten_r tH
    obtain ⟨mRZ, hmRZ, hRZ⟩ := sep_tighten_r tZ
    exact ⟨mRH, mRZ, hmRH, hmRZ, hRH, hRZ⟩
  obtain ⟨mRemH, mRemZ, hmRH, hmRZ, hRH, hRZ⟩ := hMH_eq
  have hRemEq : mRemH = mRemZ := (multiHeapInv_det_split hmRH hmRZ).2.2
  subst hRemEq
  have hDomObjsEq :
      (fun k => ∃ p ∈ addrsH, ∃ o, H p = some o ∧ lkHeapObjDom p o k) =
      (fun k => ∃ p ∈ addrsH, ∃ o, pinMap m H_heap p = some o ∧ lkHeapObjDom p o k) := by
    funext k; apply propext; constructor
    · rintro ⟨p, hp, oH, hoH, hdk⟩
      obtain ⟨oZ, hoZ⟩ := (hdomZ p).mpr (hSubHZ p hp)
      have hrec := hRecover p oH oZ oH.hdr hoH hoZ ⟨rfl, rfl, rfl⟩
      refine ⟨p, hp, pinObj m p oZ, by unfold pinMap; rw [hoZ]; rfl, ?_⟩
      dsimp only [lkHeapObjDom, pinObj] at hdk ⊢
      rw [pinPayload_mpzBuf, hrec.2.1, hrec.2.2.2.1]; exact hdk
    · rintro ⟨p, hp, oP, hoP, hdk⟩
      unfold pinMap at hoP
      cases hoZ : H_heap p with
      | none => rw [hoZ] at hoP; cases hoP
      | some oZ =>
        rw [hoZ] at hoP; cases hoP
        obtain ⟨oH, hoH⟩ := (hdomH p).mpr hp
        have hrec := hRecover p oH oZ oH.hdr hoH hoZ ⟨rfl, rfl, rfl⟩
        refine ⟨p, hp, oH, hoH, ?_⟩
        dsimp only [lkHeapObjDom, pinObj] at hdk ⊢
        rw [pinPayload_mpzBuf, hrec.2.1, hrec.2.2.2.1] at hdk; exact hdk
  have hDomActH :=
    hasFixedDom_sep
      (hasFixedDom_sep (hasFixedDom_lkRtMetaMem rt rm)
        (hasFixedDom_delStackIdle (fun hpos => (hcapPosZ' hpos).2.1)))
      (hasFixedDom_lkHeapObjsMem_d fun p hp =>
        let ⟨o, ho⟩ := (hdomH p).mpr hp; ⟨o, ho, (hwfH p o ho).2.2.2.2.2.1⟩)
  have hDomActZ0 :=
    hasFixedDom_sep
      (hasFixedDom_sep (hasFixedDom_lkRtMetaMem rt rmZ')
        (hasFixedDom_delStackIdle (fun hpos => (hcapPosZ' hpos).2.1)))
      (hasFixedDom_lkHeapObjsMem_d (H := pinMap m H_heap) fun p hp =>
        let ⟨oZ, hoZ⟩ := (hdomZ p).mpr (hSubHZ p hp)
        ⟨pinObj m p oZ, by unfold pinMap; rw [hoZ]; rfl,
          pinObj_wf (hwfZ p oZ (Or.inl hoZ)).2.2.2.2.2.1⟩)
  have hPassZEq : mPass = mPassZ :=
    sep_fixedDom_cancel hDomActH
      (fun mx hmx k => by rw [hDomActZ0 mx hmx k]; dsimp only; rw [← congrFun hDomObjsEq k])
      hRH hRZ
  intro m1 hm1
  have hSingPass : ∀ ma mb,
      (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2) ma →
      (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆ LkPersistMem H_persist ⋆ Eq mF2) mb →
      ma = mb :=
    isSing_sep_d (isSing_sep_d hZonlySing lkPersistMem_isSing) (isSing_eq_d mF2)
  exact (hSingPass m1 mPassZ hm1 hPassZ).trans hPassZEq.symm

private theorem freeDropCtx_build_dagPin {H H_heap : LkHeapMap}
    {addrsH addrsZ : List (BitVec 64)} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m : Mem 64}
    (hDInH : ∀ x, D x → ∃ ox, H x = some ox) (hDag : TempDagWf H D B parent)
    (hdomH : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrsH)
    (hdomZ : ∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrsZ)
    (hSubHZ : ∀ p, p ∈ addrsH → p ∈ addrsZ)
    (hRecover : ∀ p oH oZ hdr', H p = some oH → H_heap p = some oZ →
      hdr'.tag = oH.hdr.tag ∧ hdr'.other = oH.hdr.other ∧ hdr'.csSz = oH.hdr.csSz →
      oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧ oZ.pay.children = oH.pay.children ∧
      oZ.pay.mpzBuf? = oH.pay.mpzBuf? ∧
      ∀ mx, { pinObj m p oZ with hdr := hdr' }.atPtr p mx → { oH with hdr := hdr' }.atPtr p mx) :
    TempDagWf (pinMap m H_heap) D
      (fun b => B b ∧ ∃ x o, D x ∧ H x = some o ∧ b ∈ o.pay.children) parent := by
  let B_used : BitVec 64 → Prop := fun b => B b ∧ ∃ x o, D x ∧ H x = some o ∧ b ∈ o.pay.children
  refine ⟨fun x hDx hBu => hDag.disj x hDx hBu.1, ?_, ?_, ?_, ?_⟩
  · intro x oP hDx hxP
    unfold pinMap at hxP
    cases hxZ : H_heap x with
    | none => rw [hxZ] at hxP; cases hxP
    | some oZ =>
      rw [hxZ] at hxP; cases hxP
      obtain ⟨oH, hoH⟩ := hDInH x hDx
      have hrec := hRecover x oH oZ oH.hdr hoH hxZ ⟨rfl, rfl, rfl⟩
      intro c hc hc0 hcns
      have hc' : c ∈ oH.pay.children := by
        simpa [pinObj, pinPayload_children, hrec.2.2.1] using hc
      rcases hDag.closed x oH hDx hoH c hc' hc0 hcns with hDc | hBc
      · exact Or.inl hDc
      · exact Or.inr ⟨hBc, x, oH, hDx, hoH, hc'⟩
  · intro b hBu
    obtain ⟨oH, hoH, hnl⟩ := hDag.b_not_last b hBu.1
    obtain ⟨oZ, hoZ⟩ := (hdomZ b).mpr (hSubHZ b ((hdomH b).mp ⟨oH, hoH⟩))
    have hrec := hRecover b oH oZ oH.hdr hoH hoZ ⟨rfl, rfl, rfl⟩
    refine ⟨pinObj m b oZ, by unfold pinMap; rw [hoZ]; rfl, ?_⟩
    simpa [pinObj, hrec.1] using hnl
  · intro b x oP hBu hDx hxP hbMem
    unfold pinMap at hxP
    cases hxZ : H_heap x with
    | none => rw [hxZ] at hxP; cases hxP
    | some oZ =>
      rw [hxZ] at hxP; cases hxP
      obtain ⟨oH, hoH⟩ := hDInH x hDx
      have hrec := hRecover x oH oZ oH.hdr hoH hxZ ⟨rfl, rfl, rfl⟩
      exact hDag.b_unique_parent b x oH hBu.1 hDx hoH
        (by simpa [pinObj, pinPayload_children, hrec.2.2.1] using hbMem)
  · intro b oP hBu hpP
    unfold pinMap at hpP
    cases hpZ : H_heap (parent b) with
    | none => rw [hpZ] at hpP; cases hpP
    | some oZ =>
      rw [hpZ] at hpP; cases hpP
      obtain ⟨hBb, x, ox, hDx, hox, hbm⟩ := hBu
      have hpx : x = parent b := hDag.b_unique_parent b x ox hBb hDx hox hbm
      rw [← hpx] at hpZ
      have hrec := hRecover x ox oZ ox.hdr hox hpZ ⟨rfl, rfl, rfl⟩
      simpa [pinObj, pinPayload_children, hrec.2.2.1] using
        hDag.b_count_le_one b ox hBb (hpx ▸ hox)

/-- Build `FreeDropCtx` from `(SfEnvLiveCoreAt ⋆ P_outer) m` + `ExtraLivePinSafe` +
`(LkTwoZoneInv rt H_heap H_persist ⋆ F2) m`! -/
private theorem freeDropCtx_build {rt envPtr : BitVec 64} {H H_heap : LkHeapMap}
    {H_persist : LkPersistMap} {lkenv : LkEnv}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {P_outer F2 : Mem 64 → Prop} {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {m : Mem 64}
    (hCore : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ P_outer) m)
    (hDInH : ∀ x, D x → ∃ ox, H x = some ox)
    (hDag : TempDagWf H D B parent)
    (hExtra : ∀ regs live rm R, rm.delCap < 2 ^ 64 →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
      ExtraLivePinSafe rt H rm live m)
    (hTz : (LkTwoZoneInv rt H_heap H_persist ⋆ F2) m) :
    let Ppass : Mem 64 → Prop :=
      (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
       (if cap = 0#64 then emp
        else lkEnvSlots es slots ⋆
             region (es + BitVec.ofNat 64 (cap.toNat * 32))
               (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_outer
    ∃ ctx : FreeDropCtx rt envPtr H lkenv es cap len tomb ver upGen qi tl slots Ppass D B parent m,
      ctx.H_heap = H_heap ∧ ctx.H_persist = H_persist ∧ F2 ctx.mF2 := by
  intro Ppass
  -- Unpack `SfEnvLiveCoreAt ⋆ P_outer`
  obtain ⟨mS, mPo, huS, hdS, hS, hPo⟩ := sep_iff.mp hCore
  rcases hS with ⟨regs, live, rm, addrsH, hndH, hdomH, hwfH, henvNe, hqi, htl, hsl, hc0, hcne,
    hcnt, hpwf, hsnd, hcmp, hunu, hmS⟩
  have hSfFlat : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
      lkHeapObjsMem H addrsH) ⋆ Ppass) m := by
    have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ P_outer) m :=
      sep_iff.mpr ⟨mS, mPo, huS, hdS, hmS, hPo⟩
    dsimp only [Ppass]
    have e : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
        LkDelStackIdleMem rm live ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ P_outer) =
      ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
        lkHeapObjsMem H addrsH) ⋆
        ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_outer)) := by ac_rfl
    exact e ▸ t
  obtain ⟨mActH, mPass, huActH, hdActH, hActH, hPassM⟩ := sep_iff.mp hSfFlat
  have hActiveM : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
      lkHeapObjsMem H addrsH) ⋆ Eq mPass) m :=
    sep_iff.mpr ⟨mActH, mPass, huActH, hdActH, hActH, rfl⟩
  have hRmDelLtH : rm.delCap < 2 ^ 64 ∧ rm.delLen < 2 ^ 64 := by
    have hD : ∃ R, (LkDelStackIdleMem rm live ⋆ R) m := by sep_pick hActiveM
    obtain ⟨_, hD'⟩ := hD; obtain ⟨md, _, _, _, hmd, _⟩ := sep_iff.mp hD'
    exact lkDelStackIdleMem_delCap_lt hmd
  have hExtraM : ExtraLivePinSafe rt H rm live m := by
    apply hExtra regs live rm (LkDelStackIdleMem rm live ⋆ lkHeapObjsMem H addrsH ⋆ Eq mPass)
      hRmDelLtH.1
    have e : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
        lkHeapObjsMem H addrsH) ⋆ Eq mPass) =
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        (LkDelStackIdleMem rm live ⋆ lkHeapObjsMem H addrsH ⋆ Eq mPass)) := by ac_rfl
    exact e ▸ hActiveM
  -- Unpack `LkTwoZoneInv ⋆ F2`
  obtain ⟨mF2, hTzT, hF2⟩ := sep_tighten_r hTz
  obtain ⟨mTZ, _, huTZ, hdTZ, ⟨hDisjHP, hTzSep⟩, rfl⟩ := sep_iff.mp hTzT
  obtain ⟨mHz, mP, huZ, hdZ, hHz, hP⟩ := sep_iff.mp hTzSep
  rcases hHz with ⟨regsZ, liveZ, rmZ, addrsZ, dsRestZ, dsCapZ, hndZ, _, _, hdomZ, _,
    hdelLenZ, hdelLeZ, hdelCapLtZ, hcap0Z, hcapPosZ, hwfZ, hliveDomZ, hmHz⟩
  -- Determinism: `liveZ = live` and `rmZ = rm`!
  have hLiveEq : liveZ = live := by
    have h1 : ∃ R, (MultiHeapInv rt regs live ⋆ R) m := by sep_pick hActiveM
    have h2 : ∃ R, (MultiHeapInv rt regsZ liveZ ⋆ R) m := by
      have s : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
          Eq mF2) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
      sep_pick s
    obtain ⟨R1, h1'⟩ := h1; obtain ⟨R2, h2'⟩ := h2
    obtain ⟨m1, hm1, _⟩ := sep_tighten_r h1'; obtain ⟨m2, hm2, _⟩ := sep_tighten_r h2'
    exact (multiHeapInv_det_split hm2 hm1).2.1
  subst hLiveEq
  have hRmDelLtZ : rmZ.delCap < 2 ^ 64 ∧ rmZ.delLen < 2 ^ 64 := by
    refine ⟨?_, by rw [hdelLenZ]; decide⟩
    by_cases hc : rmZ.delCap = 0
    · rw [hc]; decide
    · obtain ⟨_, _, hle, hfit, _⟩ := hcapPosZ (Nat.pos_of_ne_zero hc); omega
  have hRmDelEq : rmZ.delStack = rm.delStack ∧ rmZ.delLen = rm.delLen ∧ rmZ.delCap = rm.delCap := by
    have h1 : ∃ R, (lkRtMetaMem rt rm ⋆ R) m := by sep_pick hActiveM
    have h2 : ∃ R, (lkRtMetaMem rt rmZ ⋆ R) m := by
      have s : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆
          Eq mF2) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
      sep_pick s
    obtain ⟨R1, h1'⟩ := h1; obtain ⟨R2, h2'⟩ := h2
    exact lkRtMeta_del_eq hRmDelLtZ.1 hRmDelLtH.1 hRmDelLtZ.2 hRmDelLtH.2 h2' h1'
  have hExtraZ : ExtraLivePinSafe rt H rmZ liveZ m :=
    (extraLivePinSafe_congr_rm hRmDelEq.1 hRmDelEq.2.2).mpr hExtraM
  have hHzObjHdr : ∀ q oZ, H_heap q = some oZ →
      ∃ Rq, (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
        LeanObjHdr.bytesRep.atPtr q oZ.hdr ⋆ Rq) m := by
    intro q oZ hqZ
    have hmHz' : (lkHeapObjsMem H_heap addrsZ ⋆
        (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
         (if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) m := by
      have t : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆ Eq mF2) m :=
        sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ, sep_iff.mpr ⟨mHz, mP, huZ, hdZ, hmHz, rfl⟩, rfl⟩
      have e : (((MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
          (if rmZ.delCap = 0 then emp
           else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                  (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mP) ⋆ Eq mF2) =
        (lkHeapObjsMem H_heap addrsZ ⋆
          (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
           (if rmZ.delCap = 0 then emp
            else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
                 region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
                   (dsCapZ - rmZ.delCap * 8)) ⋆
           lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) := by ac_rfl
      exact e ▸ t
    obtain ⟨mOZ, mRestZ, huOZ, hdOZ, hOZ, hRestZ⟩ := sep_iff.mp hmHz'
    have hsp := lkHeapObjsMem_split_elem hqZ hndZ ((hdomZ q).mp ⟨oZ, hqZ⟩) hOZ
    have t2 : ((LeanObjHdr.bytesRep.atPtr q oZ.hdr ⋆ oZ.pay.atPtr q oZ.cap ⋆
        lkHeapObjsMem (H_heap.erase q) (addrsZ.erase q)) ⋆
        (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
         (if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) m :=
      sep_iff.mpr ⟨mOZ, mRestZ, huOZ, hdOZ, by dsimp only [LkHeapObj.atPtr] at hsp; exact hsp,
        hRestZ⟩
    have e2 : ((LeanObjHdr.bytesRep.atPtr q oZ.hdr ⋆ oZ.pay.atPtr q oZ.cap ⋆
        lkHeapObjsMem (H_heap.erase q) (addrsZ.erase q)) ⋆
        (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
         (if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) =
      (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆ LeanObjHdr.bytesRep.atPtr q oZ.hdr ⋆
        (oZ.pay.atPtr q oZ.cap ⋆ lkHeapObjsMem (H_heap.erase q) (addrsZ.erase q) ⋆
         (if rmZ.delCap = 0 then emp
          else array64 rmZ.delStack ([] ++ dsRestZ) ⋆
               region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mP ⋆ Eq mF2)) := by ac_rfl
    exact ⟨_, e2 ▸ t2⟩
  have hActiveMZ : ((MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆
      LkDelStackIdleMem rmZ liveZ ⋆ lkHeapObjsMem H addrsH) ⋆ Eq mPass) m := by
    rwa [lkDelStackIdleMem_congr hRmDelEq.1 hRmDelEq.2.1 hRmDelEq.2.2]
  have hHzFlat : (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ (Eq mP ⋆ Eq mF2)) m := by
    have s : ((LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ Eq mP) ⋆ Eq mF2) m :=
      sep_iff.mpr ⟨mTZ, mF2, huTZ, hdTZ,
        sep_iff.mpr ⟨mHz, mP, huZ, hdZ,
          ⟨regsZ, liveZ, rmZ, addrsZ, dsRestZ, dsCapZ, hndZ, List.nodup_nil,
            fun _ => Or.inr rfl, hdomZ, fun _ => by simp [LkHeapMap.empty],
            hdelLenZ, by omega, by assumption, hcap0Z, hcapPosZ, hwfZ, hliveDomZ, hmHz⟩, rfl⟩, rfl⟩
    rwa [sep_assoc] at s
  have hObjsHFlat : (lkHeapObjsMem H addrsH ⋆
      (MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ liveZ ⋆
       Eq mPass)) m := by
    have e : ((MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ liveZ ⋆
        lkHeapObjsMem H addrsH) ⋆ Eq mPass) =
      (lkHeapObjsMem H addrsH ⋆
        (MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ liveZ ⋆
         Eq mPass)) := by ac_rfl
    exact e ▸ hActiveMZ
  -- Helper: any `p ∈ addrsH` has `p ≠ rmZ.delStack` when `0 < rmZ.delCap`!
  have hNotDelOfH : ∀ p, p ∈ addrsH → 0 < rmZ.delCap → p ≠ rmZ.delStack := by
    intro p hp hpos heq
    obtain ⟨oH, hoH⟩ := (hdomH p).mpr hp
    have hwf := hwfH p oH hoH
    have hcapPos : 0 < oH.cap := by
      cases hpay : oH.pay <;> rw [hpay] at hwf <;> dsimp only [LkObjPayload.Wf] at hwf <;> omega
    have hDisj : (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rmZ liveZ ⋆
        (MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ Eq mPass)) m := by
      have e : ((MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rmZ liveZ ⋆
          lkHeapObjsMem H addrsH) ⋆ Eq mPass) =
        (lkHeapObjsMem H addrsH ⋆ LkDelStackIdleMem rmZ liveZ ⋆
          (MultiHeapInv rt regs liveZ ⋆ lkRtMetaMem rt rm ⋆ Eq mPass)) := by ac_rfl
      exact e ▸ hActiveMZ
    rw [sep_assoc] at hDisj
    exact sep_disjoint_mem_d hDisj (k := p)
      (fun m1 hm1 => by simpa using lkHeapObjsMem_has_byte_p hcapPos hp hoH hm1)
      (fun m2 hm2 => by
        obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
        rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
        obtain ⟨dsR, dcb, _, _, hle, _, hlen, hdsM⟩ := ha.2.2 hpos
        have hdPos : 0 < dcb := by omega
        have hb := mem_in_array64_reg_p (by rw [hlen]; exact hle) (by simpa [hlen] using hdsM) hdPos
        simpa [heq] using hb)
  -- Helper: any `p ∈ addrsH` and `p ∈ addrsZ` agree via `pinObj_recover_other`!
  have hRecover : ∀ p oH oZ hdr', H p = some oH → H_heap p = some oZ →
      hdr'.tag = oH.hdr.tag ∧ hdr'.other = oH.hdr.other ∧ hdr'.csSz = oH.hdr.csSz →
      oZ.hdr = oH.hdr ∧ oZ.cap = oH.cap ∧ oZ.pay.children = oH.pay.children ∧
      oZ.pay.mpzBuf? = oH.pay.mpzBuf? ∧
      ∀ mx, { pinObj m p oZ with hdr := hdr' }.atPtr p mx → { oH with hdr := hdr' }.atPtr p mx := by
    intro p oH oZ hdr' hoH hoZ hHdr'
    have hwf1 := hwfZ p oZ (Or.inl hoZ)
    have hwf2 := hwfH p oH hoH
    have hcapEq : oZ.cap = oH.cap := Option.some.inj (hwf1.2.2.2.2.1.symm.trans hwf2.2.2.2.2.1)
    obtain ⟨R1, hm1⟩ := lkHeapZoneInv_obj_sep_d hoZ hHzFlat
    obtain ⟨R2, hm2⟩ := lkHeapObjsMem_obj_sep_at hndH ((hdomH p).mp ⟨oH, hoH⟩) hoH hObjsHFlat
    have hmpCap : ∀ mpD c1 c2, oZ.pay.mpzBuf? = some (mpD, c1) →
        oH.pay.mpzBuf? = some (mpD, c2) → c1 = c2 := fun mpD c1 c2 h1 h2 =>
      Option.some.inj ((hwf1.2.2.2.2.2.2 mpD c1 h1).2.2.symm.trans
        (hwf2.2.2.2.2.2.2.2 mpD c2 h2).2.2)
    have hHdrEq0 : oZ.hdr = oH.hdr := by
      dsimp only [LkHeapObj.atPtr] at hm1 hm2; rw [sep_assoc] at hm1 hm2
      exact upHdrAt_det ⟨_, hm1⟩ ⟨_, hm2⟩
    obtain ⟨hhe, hch, hmp, hrec⟩ := pinObj_recover_other hwf1.2.2.2.2.2.1 hwf2.2.2.2.2.2.1
      hmpCap hcapEq hm1 hm2 (by rw [hHdrEq0]; exact hHdr')
    exact ⟨hhe, hcapEq, hch, hmp, hrec⟩
  -- Prove `addrsH ⊆ addrsZ` via `hExtraM`!
  have hSubHZ : ∀ p, p ∈ addrsH → p ∈ addrsZ :=
    freeDropCtx_build_subHZ hndH hdomH hwfH hdomZ hcapPosZ hwfZ hliveDomZ hmHz
      hExtraZ hHzObjHdr hHzFlat hObjsHFlat hNotDelOfH hRecover
  -- Partition `addrsZ` into `addrsH ++ addrsZ_only`!
  let addrsZ_only := addrsZ.filter (fun p => decide (p ∉ addrsH))
  have hndZonly : addrsZ_only.Nodup := hndZ.filter _
  have hDisjHZonly : ∀ p, p ∈ addrsH → p ∉ addrsZ_only := by
    intro p hpH hpO
    simp only [addrsZ_only, List.mem_filter, decide_eq_true_eq] at hpO
    exact hpO.2 hpH
  have hPermZ : List.Perm addrsZ (addrsH ++ addrsZ_only) := by
    have hndApp : (addrsH ++ addrsZ_only).Nodup :=
      List.nodup_append.mpr ⟨hndH, hndZonly, fun a ha b hb heq => hDisjHZonly a ha (heq ▸ hb)⟩
    refine (List.perm_ext_iff_of_nodup hndZ hndApp).mpr fun p => ?_
    simp only [List.mem_append, addrsZ_only, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hpZ
      by_cases hpH : p ∈ addrsH
      · exact Or.inl hpH
      · exact Or.inr ⟨hpZ, hpH⟩
    · rintro (hpH | ⟨hpZ, _⟩)
      · exact hSubHZ p hpH
      · exact hpZ
  -- Show EVERY `q ∈ addrsZ_only` satisfies `ExtraLive H rmZ liveZ q oZ.cap` → `.ctor`/`.sarray`!
  have hZonlyExtra : ∀ q oZ, q ∈ addrsZ_only → H_heap q = some oZ →
      ExtraLive H rmZ liveZ q oZ.cap := by
    intro q oZ hqO hqZ
    simp only [addrsZ_only, List.mem_filter, decide_eq_true_eq] at hqO
    have hwfQ := hwfZ q oZ (Or.inl hqZ)
    have hqNotH : H q = none := by
      cases hq : H q with
      | none => rfl
      | some oH => exact False.elim (hqO.2 ((hdomH q).mp ⟨oH, hq⟩))
    have hqNotDel : 0 < rmZ.delCap → q ≠ rmZ.delStack := by
      intro hpos heq
      have hqcap : 0 < oZ.cap := by
        have hw := hwfQ.2.2.2.2.2.1
        cases hpay : oZ.pay <;> rw [hpay] at hw <;> dsimp only [LkObjPayload.Wf] at hw <;> omega
      have hcb : 0 < dsCapZ := by have := (hcapPosZ hpos).2.2.1; omega
      have hDisjZ : ((array64 rmZ.delStack dsRestZ ⋆
          region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8)) (dsCapZ - rmZ.delCap * 8)) ⋆
          lkHeapObjsMem H_heap addrsZ ⋆
          (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
           lkHeapObjsMem LkHeapMap.empty [])) mHz := by
        rw [ite_eq_right (by omega : rmZ.delCap ≠ 0), List.nil_append] at hmHz
        have e : (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
            (array64 rmZ.delStack dsRestZ ⋆
             region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
               (dsCapZ - rmZ.delCap * 8)) ⋆
            lkHeapObjsMem H_heap addrsZ ⋆ lkHeapObjsMem LkHeapMap.empty []) =
          ((array64 rmZ.delStack dsRestZ ⋆
            region (rmZ.delStack + BitVec.ofNat 64 (rmZ.delCap * 8))
              (dsCapZ - rmZ.delCap * 8)) ⋆
            lkHeapObjsMem H_heap addrsZ ⋆
            (MultiHeapInv rt regsZ liveZ ⋆ lkRtMetaMem rt rmZ ⋆
             lkHeapObjsMem LkHeapMap.empty [])) := by ac_rfl
        exact e ▸ hmHz
      rw [sep_assoc] at hDisjZ
      exact sep_disjoint_mem_d hDisjZ (k := q)
        (fun m1 hm1 => by
          have hlZ := (hcapPosZ hpos).2.2.2.2; simp only [List.length_nil, Nat.zero_add] at hlZ
          simpa [heq] using mem_in_array64_reg_p (by rw [hlZ]; exact (hcapPosZ hpos).2.2.1)
            (by rw [hlZ]; exact hm1) hcb)
        (fun m2 hm2 => by
          obtain ⟨ma, _, hu, _, ha, _⟩ := sep_iff.mp hm2
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
          simpa using lkHeapObjsMem_has_byte_p hqcap hqO.1 hqZ ha)
    have hqNotMpzH : ∀ p oH, H p = some oH → oH.pay.mpzBuf? ≠ some (q, oZ.cap) := by
      intro p oH hpH hmpH
      have hpZ : p ∈ addrsZ := hSubHZ p ((hdomH p).mp ⟨oH, hpH⟩)
      obtain ⟨oZp, hpZp⟩ := (hdomZ p).mpr hpZ
      have hrec := hRecover p oH oZp oH.hdr hpH hpZp ⟨rfl, rfl, rfl⟩
      have hmpZp : oZp.pay.mpzBuf? = some (q, oZ.cap) := hrec.2.2.2.1.trans hmpH
      have hpq : p ≠ q := (hwfZ p oZp (Or.inl hpZp)).2.2.2.2.2.2 q oZ.cap hmpZp |>.2.1.symm
      have hqcap : 0 < oZ.cap := by
        have hw := hwfQ.2.2.2.2.2.1
        cases hpay : oZ.pay <;> rw [hpay] at hw <;> dsimp only [LkObjPayload.Wf] at hw <;> omega
      have hObjsZ : ∃ R, (lkHeapObjsMem H_heap addrsZ ⋆ R) mHz := by sep_pick hmHz
      obtain ⟨_, hOZ⟩ := hObjsZ
      obtain ⟨mO, _, _, _, hOm, _⟩ := sep_iff.mp hOZ
      have hsp := lkHeapObjsMem_split_elem hpZp hndZ hpZ hOm
      have hqInEr : q ∈ addrsZ.erase p := (List.mem_erase_of_ne hpq.symm).mpr hqO.1
      have hErQ : (H_heap.erase p) q = some oZ := by simp [LkHeapMap.erase, hpq.symm, hqZ]
      exact sep_disjoint_mem_d hsp (k := q)
        (fun m1 hm1 => by
          simpa using lkHeapObj_atPtr_has_mpz_byte (hwfZ p oZp (Or.inl hpZp)).2.2.2.2.2.1
            hmpZp hm1 hqcap)
        (fun m2 hm2 => by
          simpa using lkHeapObjsMem_has_byte_p hqcap hqInEr hErQ hm2)
    exact ⟨hwfQ.2.2.2.2.1, hqNotH, hqNotDel, hqNotMpzH⟩
  have hZonlyTag : ∀ q oZ, q ∈ addrsZ_only → H_heap q = some oZ →
      oZ.hdr.tag.toNat ≤ lkMaxCtorTag ∨ oZ.hdr.tag.toNat = lkTagSArray := by
    intro q oZ hqO hqZ
    obtain ⟨Rq, hRq⟩ := hHzObjHdr q oZ hqZ
    exact hExtraZ.1 q oZ.cap (hZonlyExtra q oZ hqO hqZ) oZ.hdr regsZ rmZ Rq hRq
      (hwfZ q oZ (Or.inl hqZ)).2.2.2.1
  have hZonlySing : ∀ m1 m2,
      lkHeapObjsMem (pinMap m H_heap) addrsZ_only m1 →
      lkHeapObjsMem (pinMap m H_heap) addrsZ_only m2 → m1 = m2 := by
    refine lkHeapObjsMem_isSing_of_each fun q hqO => ?_
    have hqZmem : q ∈ addrsZ := by
      simp only [addrsZ_only, List.mem_filter] at hqO; exact hqO.1
    obtain ⟨oZ, hoZ⟩ := (hdomZ q).mpr hqZmem
    refine ⟨pinObj m q oZ, by unfold pinMap; rw [hoZ]; rfl,
      pinObj_isSing_of_ctor_or_sarray (hwfZ q oZ (Or.inl hoZ)).2.2.2.2.2.1
        (hZonlyTag q oZ hqO hoZ)⟩
  have hZonlyNoMpz : ∀ q oZ, q ∈ addrsZ_only → H_heap q = some oZ → oZ.pay.mpzBuf? = none := by
    intro q oZ hqO hoZ
    have ht := hZonlyTag q oZ hqO hoZ
    have hwf := (hwfZ q oZ (Or.inl hoZ)).2.2.2.2.2.1
    cases hpay : oZ.pay with
    | mpz _ _ _ _ _ =>
      rw [hpay] at hwf; simp only [LkObjPayload.Wf, lkTagMpz, lkMaxCtorTag, lkTagSArray] at hwf ht
      omega
    | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
    | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ => rfl
  -- Pin `H_heap` inside `LkTwoZoneInv`!
  have hPinTzM : (LkTwoZoneInv rt (pinMap m H_heap) H_persist ⋆ Eq mF2) m :=
    freeDropCtx_build_pinTz huTZ hdTZ hDisjHP huZ hdZ hndZ hdomZ hdelLenZ hdelLeZ
      hdelCapLtZ hcap0Z hcapPosZ hwfZ hliveDomZ hmHz hP
  have hPassEq : ∀ m1, (lkHeapObjsMem (pinMap m H_heap) addrsZ_only ⋆
      LkPersistMem H_persist ⋆ Eq mF2) m1 → m1 = mPass :=
    freeDropCtx_build_passEq hdomH hwfH hRmDelLtH hndZ hdomZ hwfZ hSubHZ hPermZ
      hZonlySing hRecover hActiveM hPinTzM
  -- Any `p ∈ mPass` with `liveZ p = some c` MUST lie in `addrsZ_only`!
  have hPassInZonly : ∀ p c, liveZ p = some c → p ∈ mPass → p ∈ addrsZ_only := by
    intro p c hlv hpM
    have hNotInH : p ∉ addrsH := fun hpH => by
      obtain ⟨oH, hoH⟩ := (hdomH p).mpr hpH
      have hcapPos : 0 < oH.cap := by
        have hw := (hwfH p oH hoH).2.2.2.2.2.1
        cases hpay : oH.pay <;> rw [hpay] at hw <;> dsimp only [LkObjPayload.Wf] at hw <;> omega
      exact sep_disjoint_mem_d hActiveM (k := p)
        (fun m1 hm1 => by
          obtain ⟨_, mO, hu, _, _, hO⟩ := sep_iff.mp hm1
          rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
          simpa using lkHeapObjsMem_has_byte_p hcapPos hpH hoH hO)
        (fun m2 hm2 => by subst hm2; exact hpM)
    have hNotDel : 0 < rmZ.delCap → p ≠ rmZ.delStack := fun hpos heq => by
      exact sep_disjoint_mem_d hActiveMZ (k := p)
        (fun m1 hm1 => by
          obtain ⟨m12, _, hu1, _, h12, _⟩ := sep_iff.mp hm1
          obtain ⟨_, mD, hu2, _, _, hD⟩ := sep_iff.mp h12
          rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
          rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
          obtain ⟨dsR, dcb, _, _, hleD, _, hlenD, hdsM⟩ := hD.2.2 hpos
          have hdPos : 0 < dcb := by omega
          simpa [heq] using mem_in_array64_reg_p (by rw [hlenD]; exact hleD)
            (by simpa [hlenD] using hdsM) hdPos)
        (fun m2 hm2 => by subst hm2; exact hpM)
    rcases (hliveDomZ p).mp ⟨c, hlv⟩ with hpZ | hnil | ⟨hpos, hds⟩ | ⟨q, oZq, lcap, hqZ, hmp⟩
    · simp only [addrsZ_only, List.mem_filter, decide_eq_true_eq]; exact ⟨hpZ, hNotInH⟩
    · cases hnil
    · exact False.elim (hNotDel hpos hds)
    · rcases hqZ with hqZ | hqQ
      · by_cases hqH : q ∈ addrsH
        · obtain ⟨oHq, hoHq⟩ := (hdomH q).mpr hqH
          have hrec := hRecover q oHq oZq oHq.hdr hoHq hqZ ⟨rfl, rfl, rfl⟩
          have hmpH : oHq.pay.mpzBuf? = some (p, lcap) := hrec.2.2.2.1.symm.trans hmp
          have hlPos : 0 < lcap := by
            have hlEq : lcap = c :=
              Option.some.inj ((hwfH q oHq hoHq).2.2.2.2.2.2.2 p lcap hmpH |>.2.2.symm.trans hlv)
            -- `p` is live in `liveZ` with `c = lcap`; wait: check `0 < lcap` via `p ∈ mPass`?
            -- Even simpler: `p` is in `liveZ` with `liveZ p = some lcap`, and in `MultiHeap`,
            -- every live block has `16 ≤ lcap`? Let's check: or if `lcap = 0`... wait: if `lcap =
            -- 0`
            -- then `oZq.pay.mpzBuf? = some (p, 0)` has `limbs = []` and `mpD = p`!
            -- Wait: `hExtraM.2` gives `0 < limbs.length`, so `8 ≤ limbs.length * 8 ≤ lcap`!!
            obtain ⟨_, _, limbs, hpayQ, hposL, _⟩ := hExtraM.2 q oHq p lcap hoHq hmpH
            have hw := (hwfH q oHq hoHq).2.2.2.2.2.1
            have hpNe0 : p ≠ 0#64 := (hwfH q oHq hoHq).2.2.2.2.2.2.2 p lcap hmpH |>.1
            rw [hpayQ] at hw; have h8 := (hw.2.2.2.2 hpNe0).2.2.1; omega
          exact False.elim (sep_disjoint_mem_d hActiveM (k := p)
            (fun m1 hm1 => by
              obtain ⟨_, mO, hu, _, _, hO⟩ := sep_iff.mp hm1
              rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
              simpa using lkHeapObjsMem_has_mpz_byte_p (hwfH q oHq hoHq).2.2.2.2.2.1 hmpH hlPos
                hqH hoHq hO)
            (fun m2 hm2 => by subst hm2; exact hpM))
        · have hqO : q ∈ addrsZ_only := by
            simp only [addrsZ_only, List.mem_filter, decide_eq_true_eq]
            exact ⟨(hdomZ q).mp ⟨oZq, hqZ⟩, hqH⟩
          rw [hZonlyNoMpz q oZq hqO hqZ] at hmp; cases hmp
      · cases hqQ
  -- Build `TempDagWf (pinMap m H_heap) D B_used parent`!
  have hDagPin : TempDagWf (pinMap m H_heap) D
      (fun b => B b ∧ ∃ x o, D x ∧ H x = some o ∧ b ∈ o.pay.children) parent :=
    freeDropCtx_build_dagPin hDInH hDag hdomH hdomZ hSubHZ hRecover
  exact ⟨⟨regs, liveZ, rm, addrsH, H_heap, H_persist, mF2, mPass, addrsZ, addrsZ_only,
    hndH, hdomH, hwfH, henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu,
    hndZ, hdomZ, hSubHZ, rfl, hPermZ, hZonlySing, hZonlyNoMpz, hZonlyTag,
    fun q oZ hqZ => (hwfZ q oZ (Or.inl hqZ)).2.2.2.2.1,
    fun q oZ hqZ => (hwfZ q oZ (Or.inl hqZ)).2.2.2.2.2.1, hRecover, hDagPin,
    hPassM, hPassEq, hPassInZonly, hActiveM, hPinTzM, hExtraM⟩, rfl, rfl, hF2⟩

private theorem freeDropCtx_reconstruct_extraOut {rt envPtr : BitVec 64}
    {H H_new H_pin_end : LkHeapMap}
    {lkenv : LkEnv} {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {P_outer : Mem 64 → Prop} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m m' mTZ' mHz' mP' : Mem 64}
    {regs' : List RegionEntry} {live' : AllocMap} {rm' : LkRtMeta}
    {addrsH' addrsZ' dsRest' : List (BitVec 64)} {dsCap' : Nat}
    (ctx : FreeDropCtx rt envPtr H lkenv es cap len tomb ver upGen qi tl slots
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_outer)
      D B parent m)
    (hHnewDef : H_new = fun x =>
      match H x with
      | none => none
      | some oH =>
        match H_pin_end x with
        | none => none
        | some oEnd => some { oH with hdr := oEnd.hdr })
    (hAddrsH'Def : addrsH' = ctx.addrsH.filter (fun p => decide (p ∈ addrsZ')))
    (huTZ' : mTZ'.union ctx.mF2 = m') (hdTZ' : mTZ'.inter ctx.mF2 = ∅)
    (huZ' : mHz'.union mP' = mTZ') (hdZ' : mHz'.inter mP' = ∅)
    (hndZ' : addrsZ'.Nodup) (hdomZ' : ∀ p, (∃ o, H_pin_end p = some o) ↔ p ∈ addrsZ')
    (hdelLen' : rm'.delLen = 0) (hdelLe' : rm'.delLen ≤ rm'.delCap)
    (hliveObjs' : rm'.liveObjs = addrsZ'.length + ([] : List (BitVec 64)).length)
    (hcap0' : rm'.delCap = 0 → rm'.delStack = 0#64 ∧ dsRest' = [] ∧ dsCap' = 0)
    (hcapPos' : 0 < rm'.delCap →
      rm'.delStack ≠ 0#64 ∧ live' rm'.delStack = some dsCap' ∧
      rm'.delCap * 8 ≤ dsCap' ∧ dsCap' ≤ 2 ^ 64 ∧
        ([] : List (BitVec 64)).length + dsRest'.length = rm'.delCap)
    (hwfZ' : ∀ p o, (H_pin_end p = some o ∨ LkHeapMap.empty p = some o) →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live' p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live' mpD = some lcap)
    (hliveDom' : ∀ p, (∃ c, live' p = some c) ↔
      p ∈ addrsZ' ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < rm'.delCap ∧ p = rm'.delStack) ∨
      ∃ q oq lcap, (H_pin_end q = some oq ∨ LkHeapMap.empty q = some oq) ∧
        oq.pay.mpzBuf? = some (p, lcap))
    (hZonlyEq : ∀ q ∈ ctx.addrsZ_only, H_pin_end q = pinMap m ctx.H_heap q)
    (hPermZ' : List.Perm addrsZ' (addrsH' ++ ctx.addrsZ_only))
    (hmHz' : (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
      (if rm'.delCap = 0 then emp
       else array64 rm'.delStack ([] ++ dsRest') ⋆
            region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
      (lkHeapObjsMem H_pin_end addrsH' ⋆ lkHeapObjsMem (pinMap m ctx.H_heap) ctx.addrsZ_only) ⋆
      lkHeapObjsMem LkHeapMap.empty []) mHz')
    (hDomH' : ∀ p, (∃ o, H_new p = some o) ↔ p ∈ addrsH')
    (hEndFields : ∀ p oH oZ oEnd, H p = some oH → ctx.H_heap p = some oZ →
      H_pin_end p = some oEnd →
      oEnd.pay = (pinObj m p oZ).pay ∧ oEnd.cap = oZ.cap ∧
      oEnd.hdr.tag = oH.hdr.tag ∧ oEnd.hdr.other = oH.hdr.other ∧
      oEnd.hdr.csSz = oH.hdr.csSz)
    (hPostSplit : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
      LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH') ⋆ Eq ctx.mPass) m') :
    ∀ regs1 live1 rm1 R1, rm1.delCap < 2 ^ 64 →
      (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m' →
      ExtraLivePinSafe rt H_new rm1 live1 m' := by
  intro regs1 live1 rm1 R1 hDc1 hM1
  have hLive1Eq : live1 = live' := by
    have hA : ∃ R, (MultiHeapInv rt regs' live' ⋆ R) m' := by sep_pick hPostSplit
    obtain ⟨_, hA'⟩ := hA
    obtain ⟨_, hmA, _⟩ := sep_tighten_r hA'
    obtain ⟨_, hmB, _⟩ := sep_tighten_r (show (MultiHeapInv rt regs1 live1 ⋆
      (lkRtMetaMem rt rm1 ⋆ R1)) m' by rwa [sep_assoc] at hM1)
    exact (multiHeapInv_det_split hmB hmA).2.1
  subst live1
  have hRmDelLt' : rm'.delCap < 2 ^ 64 ∧ rm'.delLen < 2 ^ 64 := by
    refine ⟨?_, by rw [hdelLen']; decide⟩
    by_cases hc : rm'.delCap = 0
    · rw [hc]; decide
    · obtain ⟨_, _, hle, hfit, _⟩ := hcapPos' (Nat.pos_of_ne_zero hc); omega
  -- Check `rm1`'s `delStack`/`delCap` via `hM1` vs `hPostSplit`!
  have hRm1DelEq : rm1.delStack = rm'.delStack ∧ rm1.delCap = rm'.delCap →
      ExtraLivePinSafe rt H_new rm1 live' m' := by
    intro hDelEq
    rw [extraLivePinSafe_congr_rm hDelEq.1 hDelEq.2]
    refine ⟨?_, ?_⟩
    · intro q c ⟨hlvQ, hNotNew, hNotDel, hNotMpzNew⟩ hdr regsQ rmQ Rq hHdrQ hrcNe
      have hHdrOnly : (LeanObjHdr.bytesRep.atPtr q hdr ⋆
          (MultiHeapInv rt regsQ live' ⋆ lkRtMetaMem rt rmQ ⋆ Rq)) m' := by
        have e : (MultiHeapInv rt regsQ live' ⋆ lkRtMetaMem rt rmQ ⋆
            LeanObjHdr.bytesRep.atPtr q hdr ⋆ Rq) =
          (LeanObjHdr.bytesRep.atPtr q hdr ⋆
            (MultiHeapInv rt regsQ live' ⋆ lkRtMetaMem rt rmQ ⋆ Rq)) := by ac_rfl
        exact e ▸ hHdrQ
      rcases (hliveDom' q).mp ⟨c, hlvQ⟩ with hqZ' | hnil | ⟨hpos, hds⟩ | ⟨r, oEr, lc, hrE, hmpE⟩
      · have hqO : q ∈ ctx.addrsZ_only := by
          rcases List.mem_append.mp (hPermZ'.subset hqZ') with hqH' | hqO
          · obtain ⟨oNew, hoNew⟩ := (hDomH' q).mpr hqH'; rw [hoNew] at hNotNew; cases hNotNew
          · exact hqO
        have hqZ : q ∈ ctx.addrsZ := by
          rw [ctx.hZonlyDef] at hqO; simp only [List.mem_filter] at hqO; exact hqO.1
        obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ q).mpr hqZ
        have hoEnd : H_pin_end q = some (pinObj m q oZ) := by
          rw [hZonlyEq q hqO]; unfold pinMap; rw [hoZ]; rfl
        have hHz'Flat : (LkHeapZoneInv rt H_pin_end [] LkHeapMap.empty ⋆
            (Eq mP' ⋆ Eq ctx.mF2)) m' := by
          have s : ((LkHeapZoneInv rt H_pin_end [] LkHeapMap.empty ⋆ Eq mP') ⋆ Eq ctx.mF2) m' := by
            refine sep_iff.mpr ⟨mTZ', ctx.mF2, huTZ', hdTZ',
              sep_iff.mpr ⟨mHz', mP', huZ', hdZ', ?_, rfl⟩, rfl⟩
            refine ⟨regs', live', rm', addrsZ', dsRest', dsCap', hndZ', List.nodup_nil,
              fun _ => Or.inr rfl, hdomZ', fun _ => by simp [LkHeapMap.empty],
              hdelLen', by omega, by assumption, hcap0', hcapPos', hwfZ', hliveDom', ?_⟩
            rw [lkHeapObjsMem_perm_d hPermZ', lkHeapObjsMem_append_d,
              lkHeapObjsMem_congr_d hZonlyEq]
            exact hmHz'
          rwa [sep_assoc] at s
        obtain ⟨Rq', hqM'⟩ := lkHeapZoneInv_obj_sep_d hoEnd hHz'Flat
        have hHdrEq : hdr = oZ.hdr := by
          dsimp only [LkHeapObj.atPtr, pinObj] at hqM'; rw [sep_assoc] at hqM'
          exact upHdrAt_det ⟨_, hHdrOnly⟩ ⟨_, hqM'⟩
        rw [hHdrEq]; exact ctx.hZonlyTag q oZ hqO hoZ
      · cases hnil
      · exact False.elim (hNotDel hpos hds)
      · rcases hrE with hrE | hrQ
        · have hrZ' : r ∈ addrsZ' := (hdomZ' r).mp ⟨oEr, hrE⟩
          rcases List.mem_append.mp (hPermZ'.subset hrZ') with hrH' | hrO
          · obtain ⟨oNew, hoNew⟩ := (hDomH' r).mpr hrH'
            have hwfE := hwfZ' r oEr (Or.inl hrE)
            have hlcEq : lc = c :=
              Option.some.inj ((hwfE.2.2.2.2.2.2 q lc hmpE).2.2.symm.trans hlvQ)
            subst hlcEq
            have hmpNew : oNew.pay.mpzBuf? = some (q, lc) := by
              have hrH : r ∈ ctx.addrsH := by
                rw [hAddrsH'Def] at hrH'; simp only [List.mem_filter] at hrH'; exact hrH'.1
              obtain ⟨oHr, hoHr⟩ := (ctx.hdomH r).mpr hrH
              obtain ⟨oZr, hoZr⟩ := (ctx.hdomZ r).mpr (ctx.hSubHZ r hrH)
              have hrec := ctx.hRecover r oHr oZr oHr.hdr hoHr hoZr ⟨rfl, rfl, rfl⟩
              have hpeEq : oEr.pay = (pinObj m r oZr).pay :=
                (hEndFields r oHr oZr oEr hoHr hoZr hrE).1
              have hoNewEq : oNew = { oHr with hdr := oEr.hdr } := by
                rw [hHnewDef] at hoNew; dsimp only at hoNew
                rw [hoHr, hrE] at hoNew; exact Option.some.inj hoNew.symm
              rw [hoNewEq]; dsimp only
              rw [← hrec.2.2.2.1, ← pinPayload_mpzBuf (m := m) (p := r) (cap := oZr.cap),
                show pinPayload m r oZr.cap oZr.pay = (pinObj m r oZr).pay from rfl,
                ← hpeEq]; exact hmpE
            exact False.elim (hNotMpzNew r oNew hoNew hmpNew)
          · have hrZ : r ∈ ctx.addrsZ := by
              rw [ctx.hZonlyDef] at hrO; simp only [List.mem_filter] at hrO; exact hrO.1
            obtain ⟨oZr, hoZr⟩ := (ctx.hdomZ r).mpr hrZ
            rw [hZonlyEq r hrO] at hrE; unfold pinMap at hrE; rw [hoZr] at hrE; cases hrE
            dsimp only [pinObj] at hmpE; rw [pinPayload_mpzBuf,
              ctx.hZonlyNoMpz r oZr hrO hoZr] at hmpE
            cases hmpE
        · cases hrQ
    · intro p o mpD lcap ho hmp
      rw [hHnewDef] at ho; dsimp only at ho
      cases hx : H p with
      | none => rw [hx] at ho; cases ho
      | some oH =>
        rw [hx] at ho
        cases hpe : H_pin_end p with
        | none => rw [hpe] at ho; cases ho
        | some oEnd =>
          rw [hpe] at ho; cases ho
          exact ctx.hExtraPin.2 p oH mpD lcap hx hmp
  have hA : ∃ R, (lkRtMetaMem rt rm' ⋆ R) m' := by sep_pick hPostSplit
  obtain ⟨_, hA'⟩ := hA
  have hB : (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live' ⋆ R1)) m' := by
    have e : (MultiHeapInv rt regs1 live' ⋆ lkRtMetaMem rt rm1 ⋆ R1) =
      (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live' ⋆ R1)) := by ac_rfl
    exact e ▸ hM1
  have hStCap : rm1.delStack = rm'.delStack ∧ rm1.delCap = rm'.delCap :=
    lkRtMeta_delStack_cap_eq hDc1 hRmDelLt'.1
      (show (lkRtMetaMem rt rm1 ⋆ (MultiHeapInv rt regs1 live' ⋆ R1)) m' from hB) hA'
  exact hRm1DelEq hStCap

/-- Reconstruct post-state `(SfEnvLiveCoreAt ⋆ P_outer) m'`, `TempDagPost H H_new D B`,
`ExtraLivePinSafe`, and `live' p = some c` for every `p ∈ mPass` from ANY post-drop `(H_pin_end,
  m')`
satisfying `LkTwoZoneInv rt H_pin_end ctx.H_persist ⋆ Eq ctx.mF2`! -/
private theorem freeDropCtx_reconstruct {rt envPtr : BitVec 64} {H : LkHeapMap} {lkenv : LkEnv}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {P_outer : Mem 64 → Prop} {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {m m' : Mem 64} {H_pin_end : LkHeapMap}
    (ctx : FreeDropCtx rt envPtr H lkenv es cap len tomb ver upGen qi tl slots
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_outer)
      D B parent m)
    (hDInH : ∀ x, D x → ∃ ox, H x = some ox)
    (hPresSlots : ∀ H_new, TempDagPost H H_new D B →
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H_new ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H_new ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H_new ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_new ent.cinfo ci))
    (hDag : TempDagWf H D B parent)
    (hPostPin : TempDagPost (pinMap m ctx.H_heap) H_pin_end D
      (fun b => B b ∧ ∃ x o, D x ∧ H x = some o ∧ b ∈ o.pay.children))
    (hTz' : (LkTwoZoneInv rt H_pin_end ctx.H_persist ⋆ Eq ctx.mF2) m') :
    ∃ (H_new : LkHeapMap) (regs' : List RegionEntry) (live' : AllocMap) (rm' : LkRtMeta),
      TempDagPost H H_new D B ∧
      (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆ P_outer) m' ∧
      (MultiHeapInv rt regs' live' ⋆ Eq ctx.mPass ⋆
        (lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆
          fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)) m' ∧
      (∀ p c, ctx.live p = some c → p ∈ ctx.mPass → live' p = some c) ∧
      (∀ regs1 live1 rm1 R1, rm1.delCap < 2 ^ 64 →
        (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m' →
        ExtraLivePinSafe rt H_new rm1 live1 m') := by
  let B_used : BitVec 64 → Prop := fun b => B b ∧ ∃ x o, D x ∧ H x = some o ∧ b ∈ o.pay.children
  have hPostPinB : TempDagPost (pinMap m ctx.H_heap) H_pin_end D B := by
    refine ⟨fun x hnd hnb => hPostPin.1 x hnd (fun hb => hnb hb.1), fun b hBb => ?_, hPostPin.2.2⟩
    by_cases hbu : B_used b
    · exact hPostPin.2.1 b hbu
    · exact Or.inl (hPostPin.1 b (fun hd => hDag.disj b hd hBb) hbu)
  -- Unpack post-state `LkTwoZoneInv rt H_pin_end ctx.H_persist ⋆ Eq ctx.mF2`
  obtain ⟨mTZ', _, huTZ', hdTZ', ⟨_, hTzSep'⟩, rfl⟩ := sep_iff.mp hTz'
  obtain ⟨mHz', mP', huZ', hdZ', hHz', hP'⟩ := sep_iff.mp hTzSep'
  rcases hHz' with ⟨regs', live', rm', addrsZ', dsRest', dsCap', hndZ', _, _, hdomZ', _,
    hdelLen', hdelLe', hdelCapLt', hcap0', hcapPos', hwfZ', hliveDom', hmHz'⟩
  -- Every `q ∈ ctx.addrsZ_only` is NOT in `D ∪ B`, so `H_pin_end q = pinMap m ctx.H_heap q`!
  have hZonlyNotDB : ∀ q, q ∈ ctx.addrsZ_only → ¬ D q ∧ ¬ B q := by
    intro q hqO
    have hqNotH : q ∉ ctx.addrsH := by
      rw [ctx.hZonlyDef] at hqO; simp only [List.mem_filter, decide_eq_true_eq] at hqO; exact hqO.2
    refine ⟨fun hD => ?_, fun hB => ?_⟩
    · obtain ⟨oH, hoH⟩ := hDInH q hD; exact hqNotH ((ctx.hdomH q).mp ⟨oH, hoH⟩)
    · obtain ⟨oH, hoH, _⟩ := hDag.b_not_last q hB; exact hqNotH ((ctx.hdomH q).mp ⟨oH, hoH⟩)
  have hZonlyEq : ∀ q ∈ ctx.addrsZ_only, H_pin_end q = pinMap m ctx.H_heap q := by
    intro q hqO; obtain ⟨hnd, hnb⟩ := hZonlyNotDB q hqO; exact hPostPinB.1 q hnd hnb
  -- Every surviving `p ∈ addrsZ'` is in `ctx.addrsZ` (since `H_pin_end` never allocates new nodes!)
  have hDomZ'Sub : ∀ p, p ∈ addrsZ' → p ∈ ctx.addrsZ := by
    intro p hpZ'
    obtain ⟨oEnd, hoEnd⟩ := (hdomZ' p).mpr hpZ'
    by_cases hD : D p
    · obtain ⟨o0, ho0, _⟩ := hPostPinB.2.2 p oEnd hD hoEnd
      unfold pinMap at ho0
      cases h0 : ctx.H_heap p with
      | none => rw [h0] at ho0; cases ho0
      | some oZ => exact (ctx.hdomZ p).mp ⟨oZ, h0⟩
    · by_cases hB : B p
      · rcases hPostPinB.2.1 p hB with heq | hdec
        · rw [heq] at hoEnd; unfold pinMap at hoEnd
          cases h0 : ctx.H_heap p with
          | none => rw [h0] at hoEnd; cases hoEnd
          | some oZ => exact (ctx.hdomZ p).mp ⟨oZ, h0⟩
        · rw [hdec] at hoEnd; simp only [LkHeapMap.decSharedAt] at hoEnd
          rcases h1 : ctx.H_heap p with _ | oZ
          · simp [pinMap, h1] at hoEnd
          · exact (ctx.hdomZ p).mp ⟨oZ, h1⟩
      · rw [hPostPinB.1 p hD hB] at hoEnd; unfold pinMap at hoEnd
        cases h0 : ctx.H_heap p with
        | none => rw [h0] at hoEnd; cases hoEnd
        | some oZ => exact (ctx.hdomZ p).mp ⟨oZ, h0⟩
  -- Define `addrsH'` and `H_new`!
  let addrsH' : List (BitVec 64) := ctx.addrsH.filter (fun p => decide (p ∈ addrsZ'))
  have hndH' : addrsH'.Nodup := ctx.hndH.filter _
  have hPermZ' : List.Perm addrsZ' (addrsH' ++ ctx.addrsZ_only) := by
    have hndZonly : ctx.addrsZ_only.Nodup := by rw [ctx.hZonlyDef]; exact ctx.hndZ.filter _
    have hndApp : (addrsH' ++ ctx.addrsZ_only).Nodup :=
      List.nodup_append.mpr ⟨hndH', hndZonly, fun a ha b hb heq => by
        subst heq; simp only [addrsH', List.mem_filter] at ha
        rw [ctx.hZonlyDef] at hb; simp only [List.mem_filter, decide_eq_true_eq] at hb
        exact hb.2 ha.1⟩
    refine (List.perm_ext_iff_of_nodup hndZ' hndApp).mpr fun p => ?_
    simp only [List.mem_append, addrsH', List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hpZ'
      by_cases hpH : p ∈ ctx.addrsH
      · exact Or.inl ⟨hpH, hpZ'⟩
      · right; rw [ctx.hZonlyDef]; simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨hDomZ'Sub p hpZ', hpH⟩
    · rintro (⟨_, hpZ'⟩ | hpO)
      · exact hpZ'
      · have hpZ : p ∈ ctx.addrsZ := by
          rw [ctx.hZonlyDef] at hpO; simp only [List.mem_filter] at hpO; exact hpO.1
        obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ p).mpr hpZ
        exact (hdomZ' p).mp ⟨pinObj m p oZ, by rw [hZonlyEq p hpO]; unfold pinMap; rw [hoZ]; rfl⟩
  let H_new : LkHeapMap := fun x =>
    match H x with
    | none => none
    | some oH =>
      match H_pin_end x with
      | none => none
      | some oEnd => some { oH with hdr := oEnd.hdr }
  -- Prove `TempDagPost H H_new D B`!
  have hPostH : TempDagPost H H_new D B := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hnd hnb; dsimp only [H_new]
      cases hx : H x with
      | none => rfl
      | some oH =>
        obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ x).mpr (ctx.hSubHZ x ((ctx.hdomH x).mp ⟨oH, hx⟩))
        have hrec := ctx.hRecover x oH oZ oH.hdr hx hoZ ⟨rfl, rfl, rfl⟩
        rw [hPostPinB.1 x hnd hnb]; cases oH
        simp only [pinMap, hoZ, Option.map_some, pinObj, hrec.1]
    · intro b hBb; dsimp only [H_new]
      obtain ⟨oH, hoH, _⟩ := hDag.b_not_last b hBb
      obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ b).mpr (ctx.hSubHZ b ((ctx.hdomH b).mp ⟨oH, hoH⟩))
      have hrec := ctx.hRecover b oH oZ oH.hdr hoH hoZ ⟨rfl, rfl, rfl⟩
      rw [hoH]
      rcases hPostPinB.2.1 b hBb with heq | hdec
      · left; rw [heq]; cases oH
        simp only [pinMap, hoZ, Option.map_some, pinObj, hrec.1]
      · right; rw [hdec]
        simp only [LkHeapMap.decSharedAt, pinMap, hoZ, Option.map_some, LkHeapMap.insert,
          ↓reduceIte, pinObj, hrec.1, hoH]
    · intro x ox' hDx hx'; dsimp only [H_new] at hx'
      cases hx : H x with
      | none => rw [hx] at hx'; cases hx'
      | some oH =>
        rw [hx] at hx'
        cases hpe : H_pin_end x with
        | none => rw [hpe] at hx'; cases hx'
        | some oEnd =>
          rw [hpe] at hx'; cases hx'
          obtain ⟨o0, ho0, _, _, ht, hoth, hcs⟩ := hPostPinB.2.2 x oEnd hDx hpe
          unfold pinMap at ho0
          cases hoZ : ctx.H_heap x with
          | none => rw [hoZ] at ho0; cases ho0
          | some oZ =>
            rw [hoZ] at ho0; cases ho0
            have hrec := ctx.hRecover x oH oZ oH.hdr hx hoZ ⟨rfl, rfl, rfl⟩
            exact ⟨oH, rfl, rfl, rfl,
              ht.trans (by simpa [pinObj] using congrArg LeanObjHdr.tag hrec.1),
              hoth.trans (by simpa [pinObj] using congrArg LeanObjHdr.other hrec.1),
              hcs.trans (by simpa [pinObj] using congrArg LeanObjHdr.csSz hrec.1)⟩
  -- Every `p ∈ addrsH'` has `H_pin_end p = some oEnd` weakening to `H_new p = some oNew`!
  have hDomH' : ∀ p, (∃ o, H_new p = some o) ↔ p ∈ addrsH' := by
    intro p; simp only [addrsH', List.mem_filter, decide_eq_true_eq, H_new]
    constructor
    · rintro ⟨o, ho⟩
      cases hx : H p with
      | none => rw [hx] at ho; cases ho
      | some oH =>
        rw [hx] at ho
        cases hpe : H_pin_end p with
        | none => rw [hpe] at ho; cases ho
        | some oEnd => exact ⟨(ctx.hdomH p).mp ⟨oH, hx⟩, (hdomZ' p).mp ⟨oEnd, hpe⟩⟩
    · rintro ⟨hpH, hpZ'⟩
      obtain ⟨oH, hoH⟩ := (ctx.hdomH p).mpr hpH
      obtain ⟨oEnd, hoEnd⟩ := (hdomZ' p).mpr hpZ'
      exact ⟨{ oH with hdr := oEnd.hdr }, by rw [hoH, hoEnd]⟩
  have hEndFields : ∀ p oH oZ oEnd, H p = some oH → ctx.H_heap p = some oZ →
      H_pin_end p = some oEnd →
      oEnd.pay = (pinObj m p oZ).pay ∧ oEnd.cap = oZ.cap ∧
      oEnd.hdr.tag = oH.hdr.tag ∧ oEnd.hdr.other = oH.hdr.other ∧
      oEnd.hdr.csSz = oH.hdr.csSz := by
    intro p oH oZ oEnd hoH hoZ hoEnd
    have hrec0 := ctx.hRecover p oH oZ oH.hdr hoH hoZ ⟨rfl, rfl, rfl⟩
    by_cases hD : D p
    · obtain ⟨o0, ho0, hcapE, hpay, ht, hoth, hcs⟩ := hPostPinB.2.2 p oEnd hD hoEnd
      unfold pinMap at ho0; rw [hoZ] at ho0; cases ho0
      exact ⟨hpay, hcapE, ht.trans (by simpa [pinObj] using congrArg LeanObjHdr.tag hrec0.1),
        hoth.trans (by simpa [pinObj] using congrArg LeanObjHdr.other hrec0.1),
        hcs.trans (by simpa [pinObj] using congrArg LeanObjHdr.csSz hrec0.1)⟩
    · by_cases hB : B p
      · rcases hPostPinB.2.1 p hB with heq | hdec
        · rw [heq] at hoEnd; unfold pinMap at hoEnd; rw [hoZ] at hoEnd; cases hoEnd
          exact ⟨rfl, rfl, by simpa [pinObj] using congrArg LeanObjHdr.tag hrec0.1,
            by simpa [pinObj] using congrArg LeanObjHdr.other hrec0.1,
            by simpa [pinObj] using congrArg LeanObjHdr.csSz hrec0.1⟩
        · rw [hdec] at hoEnd; simp only [LkHeapMap.decSharedAt, pinMap, hoZ, Option.map_some,
            LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hoEnd
          rcases hoEnd with rfl
          have hfl := lkDecRc1_fields_d (pinObj m p oZ).hdr
          exact ⟨rfl, rfl, hfl.1.trans (by simpa [pinObj] using congrArg LeanObjHdr.tag hrec0.1),
            hfl.2.1.trans (by simpa [pinObj] using congrArg LeanObjHdr.other hrec0.1),
            hfl.2.2.trans (by simpa [pinObj] using congrArg LeanObjHdr.csSz hrec0.1)⟩
      · rw [hPostPinB.1 p hD hB] at hoEnd; unfold pinMap at hoEnd; rw [hoZ] at hoEnd; cases hoEnd
        exact ⟨rfl, rfl, by simpa [pinObj] using congrArg LeanObjHdr.tag hrec0.1,
          by simpa [pinObj] using congrArg LeanObjHdr.other hrec0.1,
          by simpa [pinObj] using congrArg LeanObjHdr.csSz hrec0.1⟩
  have hPinEndToNew : ∀ p ∈ addrsH', ∀ oEnd, H_pin_end p = some oEnd →
      ∃ oNew, H_new p = some oNew ∧ ∀ mx, oEnd.atPtr p mx → oNew.atPtr p mx := by
    intro p hpH' oEnd hoEnd
    have hpH : p ∈ ctx.addrsH := by simp only [addrsH', List.mem_filter] at hpH'; exact hpH'.1
    obtain ⟨oH, hoH⟩ := (ctx.hdomH p).mpr hpH
    obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ p).mpr (ctx.hSubHZ p hpH)
    obtain ⟨hpayE, hcapE, htE, hothE, hcsE⟩ := hEndFields p oH oZ oEnd hoH hoZ hoEnd
    have hrec := ctx.hRecover p oH oZ oEnd.hdr hoH hoZ ⟨htE, hothE, hcsE⟩
    refine ⟨{ oH with hdr := oEnd.hdr }, by dsimp only [H_new]; rw [hoH, hoEnd], fun mx hmx => ?_⟩
    apply hrec.2.2.2.2 mx
    have hoEndEq : oEnd = { pinObj m p oZ with hdr := oEnd.hdr } := by
      cases oEnd; dsimp only [pinObj] at hpayE hcapE ⊢; subst hpayE; subst hcapE; rfl
    rwa [← hoEndEq]
  -- Split post-state memory into `m_active'` ⋆ `Eq ctx.mPass`!
  rw [lkHeapObjsMem_perm_d hPermZ', lkHeapObjsMem_append_d,
    lkHeapObjsMem_congr_d hZonlyEq] at hmHz'
  have hDelIdle' : ∀ md,
      (if rm'.delCap = 0 then emp
       else array64 rm'.delStack ([] ++ dsRest') ⋆
            region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) md →
      LkDelStackIdleMem rm' live' md := by
    intro md hmd
    refine ⟨hdelLen', fun hc0 => ?_, fun hpos => ?_⟩
    · rw [ite_eq_left hc0] at hmd; exact ⟨(hcap0' hc0).1, hmd⟩
    · rw [ite_eq_right (by omega : rm'.delCap ≠ 0), List.nil_append] at hmd
      obtain ⟨hne, hlv, hle, hfit, hlen⟩ := hcapPos' hpos
      exact ⟨dsRest', dsCap', hne, hlv, hle, hfit, by simpa using hlen, hmd⟩
  have hPostSplit : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
      LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH') ⋆ Eq ctx.mPass) m' := by
    have s : (((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
        (if rm'.delCap = 0 then emp
         else array64 rm'.delStack ([] ++ dsRest') ⋆
              region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
        (lkHeapObjsMem H_pin_end addrsH' ⋆ lkHeapObjsMem (pinMap m ctx.H_heap) ctx.addrsZ_only) ⋆
        lkHeapObjsMem LkHeapMap.empty []) ⋆ LkPersistMem ctx.H_persist) ⋆ Eq ctx.mF2) m' :=
      sep_iff.mpr ⟨mTZ', ctx.mF2, huTZ', hdTZ', sep_iff.mpr ⟨mHz', mP', huZ', hdZ', hmHz', hP'⟩,
        rfl⟩
    have s1 : ((if rm'.delCap = 0 then emp
        else array64 rm'.delStack ([] ++ dsRest') ⋆
             region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
        (lkHeapObjsMem H_pin_end addrsH' ⋆
         ((lkHeapObjsMem (pinMap m ctx.H_heap) ctx.addrsZ_only ⋆
           LkPersistMem ctx.H_persist ⋆ Eq ctx.mF2) ⋆
          (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm')))) m' := by
      dsimp only [lkHeapObjsMem] at s
      have e : (((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
          (if rm'.delCap = 0 then emp
           else array64 rm'.delStack ([] ++ dsRest') ⋆
                region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8))
                  (dsCap' - rm'.delCap * 8)) ⋆
          (lkHeapObjsMem H_pin_end addrsH' ⋆ lkHeapObjsMem (pinMap m ctx.H_heap) ctx.addrsZ_only) ⋆
          emp) ⋆ LkPersistMem ctx.H_persist) ⋆ Eq ctx.mF2) =
        ((if rm'.delCap = 0 then emp
          else array64 rm'.delStack ([] ++ dsRest') ⋆
               region (rm'.delStack + BitVec.ofNat 64 (rm'.delCap * 8)) (dsCap' - rm'.delCap * 8)) ⋆
          (lkHeapObjsMem H_pin_end addrsH' ⋆
           ((lkHeapObjsMem (pinMap m ctx.H_heap) ctx.addrsZ_only ⋆
             LkPersistMem ctx.H_persist ⋆ Eq ctx.mF2) ⋆
            (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm')))) := by
        rw [sep_emp]; ac_rfl
      exact e ▸ s
    have s2 := sep_mono (P' := LkDelStackIdleMem rm' live') hDelIdle' s1
    have s3 := sep_mono_r (fun _ h => sep_mono (P' := lkHeapObjsMem H_new addrsH')
      (fun _ ho => lkHeapObjsMem_map_obj hPinEndToNew ho) h) s2
    have s4 := sep_mono_r (fun _ h => sep_mono_r (fun _ h2 =>
      sep_mono (P' := Eq ctx.mPass) (fun _ hp => (ctx.hPassEq _ hp).symm) h2) h) s3
    have e4 : (LkDelStackIdleMem rm' live' ⋆
        (lkHeapObjsMem H_new addrsH' ⋆
         (Eq ctx.mPass ⋆ (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm')))) =
      ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
        LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH') ⋆ Eq ctx.mPass) := by ac_rfl
    exact e4 ▸ s4
  -- `live' p = some c` for EVERY `p ∈ ctx.mPass` with `ctx.live p = some c`!
  have hLivePresPass : ∀ p c, ctx.live p = some c → p ∈ ctx.mPass → live' p = some c := by
    intro p c hlv hpM
    have hpO : p ∈ ctx.addrsZ_only := ctx.hPassInZonly p c hlv hpM
    have hpZ : p ∈ ctx.addrsZ := by
      rw [ctx.hZonlyDef] at hpO; simp only [List.mem_filter] at hpO; exact hpO.1
    obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ p).mpr hpZ
    have hcapEq : oZ.cap = c := Option.some.inj ((ctx.hZonlyLive p oZ hoZ).symm.trans hlv)
    have hoEnd : H_pin_end p = some (pinObj m p oZ) := by
      rw [hZonlyEq p hpO]; unfold pinMap; rw [hoZ]; rfl
    have hlv' := (hwfZ' p (pinObj m p oZ) (Or.inl hoEnd)).2.2.2.2.1
    simpa [pinObj, hcapEq] using hlv'
  -- Assemble all `SfEnvLiveCoreAt` fields for `H_new`!
  have hWfNew : ∀ p o, H_new p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live' p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live' mpD = some lcap) := by
    intro p o ho
    dsimp only [H_new] at ho
    cases hx : H p with
    | none => rw [hx] at ho; cases ho
    | some oH =>
      rw [hx] at ho
      cases hpe : H_pin_end p with
      | none => rw [hpe] at ho; cases ho
      | some oEnd =>
        rw [hpe] at ho; cases ho
        have hwf0 := ctx.hwfH p oH hx
        have hwfE := hwfZ' p oEnd (Or.inl hpe)
        obtain ⟨oZ, hoZ⟩ := (ctx.hdomZ p).mpr (ctx.hSubHZ p ((ctx.hdomH p).mp ⟨oH, hx⟩))
        have hrec0 := ctx.hRecover p oH oZ oH.hdr hx hoZ ⟨rfl, rfl, rfl⟩
        have hFl := hEndFields p oH oZ oEnd hx hoZ hpe
        have hpayWf : oH.pay.Wf oEnd.hdr oH.cap := by
          have hw := hwf0.2.2.2.2.2.1
          cases hpy : oH.pay <;> rw [hpy] at hw <;>
            simp only [LkObjPayload.Wf] at hw ⊢ <;>
            simp only [hFl.2.2.1, hFl.2.2.2.1] <;> exact hw
        have hcsWf : LkObjCsSzWf { oH with hdr := oEnd.hdr } := by
          have hc := hwf0.2.2.2.2.2.2.1
          dsimp only [LkObjCsSzWf] at hc ⊢
          cases hpy : oH.pay <;> rw [hpy] at hc <;>
            simp only [hFl.2.2.2.2] <;> exact hc
        refine ⟨hwf0.1, hwf0.2.1, hwf0.2.2.1, hwfE.2.2.2.1, ?_, hpayWf, hcsWf, ?_⟩
        · rw [← hrec0.2.1, ← hFl.2.1]; exact hwfE.2.2.2.2.1
        · intro mpD lcap hmp
          have hmpE : oEnd.pay.mpzBuf? = some (mpD, lcap) := by
            rw [hFl.1, pinObj, pinPayload_mpzBuf, hrec0.2.2.2.1]; exact hmp
          exact hwfE.2.2.2.2.2.2 mpD lcap hmpE
  have hSlotsNew := hPresSlots H_new hPostH
  have hEsInPass : cap ≠ 0#64 → es ∈ ctx.mPass := by
    intro hcn
    obtain ⟨mE, _, huE, _, hE, _⟩ := sep_iff.mp ctx.hPassM
    rw [← huE, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left
    rw [ite_eq_right hcn] at hE
    obtain ⟨_, mSl, hu2, _, _, hSl⟩ := sep_iff.mp hE
    rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
    have hcapPos : 0 < cap.toNat := by
      by_cases hz : cap.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hcn
      · omega
    have h0lt : 0 < allocCap (cap.toNat * 32) := by
      have := (ctx.hcne hcn).2.2.2.1; omega
    have hSl' : (lkEnvSlots es slots ⋆
        region (es + BitVec.ofNat 64 (slots.length * 32))
          (allocCap (cap.toNat * 32) - slots.length * 32)) mSl := by
      rw [ctx.hsl]; exact hSl
    simpa using mem_in_lkEnvSlots_reg_p (by rw [ctx.hsl]; exact (ctx.hcne hcn).2.2.2.1) hSl' h0lt
  have hCoreOut : (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      P_outer) m' := by
    have h2 : (((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
        LkDelStackIdleMem rm' live' ⋆
        (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
         (if cap = 0#64 then emp
          else lkEnvSlots es slots ⋆
               region (es + BitVec.ofNat 64 (cap.toNat * 32))
                 (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆ P_outer) m' := by
      have s := sep_mono_r (P := MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
          LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH')
        (fun _ h => h ▸ ctx.hPassM) hPostSplit
      have e : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
          LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH') ⋆
          ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ P_outer)) =
        (((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ lkHeapObjsMem H_new addrsH' ⋆
          LkDelStackIdleMem rm' live' ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32))))) ⋆ P_outer) := by ac_rfl
      exact e ▸ s
    refine sep_mono (P' := SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl
      slots) (fun _ hc => ⟨regs', live', rm', addrsH', hndH', hDomH', hWfNew,
        ctx.henvNe, ctx.hqi, ctx.htl, ctx.hsl, ctx.hc0, fun hcn =>
          let ⟨a, b, c, d, e, hlvE⟩ := ctx.hcne hcn
          ⟨a, b, c, d, e, hLivePresPass es _ hlvE (hEsInPass hcn)⟩,
        ctx.hcnt, ctx.hpwf, hSlotsNew.1, hSlotsNew.2, ctx.hunu, hc⟩) h2
  -- Preserve `ExtraLivePinSafe H_new rm1 live1 m'`!
  have hExtraOut : ∀ regs1 live1 rm1 R1, rm1.delCap < 2 ^ 64 →
      (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m' →
      ExtraLivePinSafe rt H_new rm1 live1 m' :=
    freeDropCtx_reconstruct_extraOut ctx rfl rfl huTZ' hdTZ' huZ' hdZ' hndZ' hdomZ'
      hdelLen' hdelLe' hdelCapLt' hcap0' hcapPos' hwfZ' hliveDom' hZonlyEq hPermZ' hmHz'
      hDomH' hEndFields hPostSplit
  refine ⟨H_new, regs', live', rm', hPostH, hCoreOut, ?_, hLivePresPass, hExtraOut⟩
  have hM : ((MultiHeapInv rt regs' live' ⋆ Eq ctx.mPass) ⋆
      (lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH')) m' := by
    have e : ((MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆
        LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH') ⋆ Eq ctx.mPass) =
      ((MultiHeapInv rt regs' live' ⋆ Eq ctx.mPass) ⋆
        (lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆ lkHeapObjsMem H_new addrsH')) :=
          by ac_rfl
    exact e ▸ hPostSplit
  have hM2 : ((MultiHeapInv rt regs' live' ⋆ Eq ctx.mPass) ⋆
      (lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆
        fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)) m' :=
    sep_mono_r (P := MultiHeapInv rt regs' live' ⋆ Eq ctx.mPass)
      (fun _ h => sep_mono_r (P := lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live')
        (Q' := fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)
        (fun _ h3 => ⟨addrsH', h3⟩) h) hM
  exact hM2

/-- Extract `KeepMeta m'` from `KeepMetaOnFrame rt Frame KeepMeta` and `freeDropCtx_reconstruct`. -/
private theorem keepMeta_of_freeDrop {rt envPtr : BitVec 64} {H H_new : LkHeapMap}
    {lkenv : LkEnv} {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32}
    {slots : List LkEnvSlot} {Frame P_rest KeepMeta : Mem 64 → Prop}
    {D B : BitVec 64 → Prop} {parent : BitVec 64 → BitVec 64}
    {regs' : List RegionEntry} {live' : AllocMap} {rm' : LkRtMeta} {m m' : Mem 64}
    (ctx : FreeDropCtx rt envPtr H lkenv es cap len tomb ver upGen qi tl slots
      ((lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
        (if cap = 0#64 then emp
         else lkEnvSlots es slots ⋆
              region (es + BitVec.ofNat 64 (cap.toNat * 32))
                (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ (Frame ⋆ P_rest))
      D B parent m)
    (hKmF : KeepMetaOnFrame rt Frame KeepMeta)
    (hKm : KeepMeta m)
    (hPostM : (MultiHeapInv rt regs' live' ⋆ Eq ctx.mPass ⋆
      (lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆
        fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)) m')
    (hLivePres : ∀ p c, ctx.live p = some c → p ∈ ctx.mPass → live' p = some c) :
    KeepMeta m' := by
  obtain ⟨mEnv, mFP, hu1, hd1, _, hFP⟩ := sep_iff.mp ctx.hPassM
  obtain ⟨mF, mRest, hu2, hd2, hF, _⟩ := sep_iff.mp hFP
  have hSubPass : ∀ k, k ∈ mF → k ∈ ctx.mPass := fun k hk => by
    rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; right
    rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; left; exact hk
  have hmPassEq : Eq ctx.mPass = (Eq mF ⋆ (Eq mEnv ⋆ Eq mRest)) := by
    have h1 : (Eq mF ⋆ (Eq mEnv ⋆ Eq mRest)) ctx.mPass := by
      have t : (Eq mEnv ⋆ (Eq mF ⋆ Eq mRest)) ctx.mPass :=
        sep_iff.mpr ⟨mEnv, mFP, hu1, hd1, rfl, sep_iff.mpr ⟨mF, mRest, hu2, hd2, rfl, rfl⟩⟩
      have e : (Eq mEnv ⋆ (Eq mF ⋆ Eq mRest)) = (Eq mF ⋆ (Eq mEnv ⋆ Eq mRest)) := by ac_rfl
      exact e ▸ t
    funext mx; apply propext; constructor
    · intro h; subst h; exact h1
    · intro h; exact (isSing_sep_d (isSing_eq_d mF) (isSing_sep_d (isSing_eq_d mEnv)
        (isSing_eq_d mRest)) mx ctx.mPass h h1).symm
  have hm1 : (MultiHeapInv rt ctx.regs ctx.live ⋆ Eq mF ⋆
      (Eq mEnv ⋆ Eq mRest ⋆ lkRtMetaMem rt ctx.rm ⋆ LkDelStackIdleMem ctx.rm ctx.live ⋆
       lkHeapObjsMem H ctx.addrsH)) m := by
    have t := ctx.hActiveM
    rw [hmPassEq] at t
    have e : ((MultiHeapInv rt ctx.regs ctx.live ⋆ lkRtMetaMem rt ctx.rm ⋆
        LkDelStackIdleMem ctx.rm ctx.live ⋆ lkHeapObjsMem H ctx.addrsH) ⋆
        (Eq mF ⋆ (Eq mEnv ⋆ Eq mRest))) =
      (MultiHeapInv rt ctx.regs ctx.live ⋆ Eq mF ⋆
        (Eq mEnv ⋆ Eq mRest ⋆ lkRtMetaMem rt ctx.rm ⋆ LkDelStackIdleMem ctx.rm ctx.live ⋆
         lkHeapObjsMem H ctx.addrsH)) := by ac_rfl
    exact e ▸ t
  have hm2 : (MultiHeapInv rt regs' live' ⋆ Eq mF ⋆
      (Eq mEnv ⋆ Eq mRest ⋆ lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆
       fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)) m' := by
    have t := hPostM
    rw [hmPassEq] at t
    have e : (MultiHeapInv rt regs' live' ⋆ (Eq mF ⋆ (Eq mEnv ⋆ Eq mRest)) ⋆
        (lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆
          fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)) =
      (MultiHeapInv rt regs' live' ⋆ Eq mF ⋆
        (Eq mEnv ⋆ Eq mRest ⋆ lkRtMetaMem rt rm' ⋆ LkDelStackIdleMem rm' live' ⋆
         fun mx => ∃ addrsH', lkHeapObjsMem H_new addrsH' mx)) := by ac_rfl
    exact e ▸ t
  exact hKmF hF hm1 hm2 (fun p c hlv hpF => hLivePres p c hlv (hSubPass p hpF)) hKm

/-- Unpin `LkTwoZoneInv rt (pinMap m H_end) H_persist ⋆ Eq mF2` back to `H_end` + `F2`. -/
private theorem lkTwoZoneInv_unpin_post {rt : BitVec 64} {H_pre H_end : LkHeapMap}
    {H_persist : LkPersistMap} {F2 : Mem 64 → Prop} {m m' mF2 : Mem 64}
    (hwfPre : ∀ q oZ, H_pre q = some oZ → oZ.pay.Wf oZ.hdr oZ.cap)
    (htzPre : (LkTwoZoneInv rt H_pre H_persist ⋆ F2) m)
    (hRev : LkHeapLeCap H_end H_pre)
    (hF2m : F2 mF2)
    (hTz' : (LkTwoZoneInv rt (pinMap m H_end) H_persist ⋆ Eq mF2) m') :
    (LkTwoZoneInv rt H_end H_persist ⋆ F2) m' := by
  have hHzPre : ∃ R0, (LkHeapZoneInv rt H_pre [] LkHeapMap.empty ⋆ R0) m := by
    obtain ⟨mT0, mF0, hu0, hd0, ⟨_, hS0⟩, _⟩ := sep_iff.mp htzPre
    obtain ⟨mH0, mP0, hu1, hd1, hH0, _⟩ := sep_iff.mp hS0
    have s : ((LkHeapZoneInv rt H_pre [] LkHeapMap.empty ⋆ Eq mP0) ⋆ Eq mF0) m :=
      sep_iff.mpr ⟨mT0, mF0, hu0, hd0, sep_iff.mpr ⟨mH0, mP0, hu1, hd1, hH0, rfl⟩, rfl⟩
    rw [sep_assoc] at s; exact ⟨_, s⟩
  obtain ⟨Rpre, hHzPre⟩ := hHzPre
  obtain ⟨mTZ', _, hu1, hd1, ⟨hDisj', hSep'⟩, rfl⟩ := sep_iff.mp hTz'
  obtain ⟨mHz', mP', hu2, hd2, hHz', hP'⟩ := sep_iff.mp hSep'
  rcases hHz' with ⟨regs1, live1, rm1, addrs1, dsR1, dsC1, hnd1, _, _, hdom1, _,
    hdL1, hdLe1, hlO1, hc01, hcP1, hwf1, hlD1, hmHz1⟩
  have hdom1' : ∀ p, (∃ o, H_end p = some o) ↔ p ∈ addrs1 := fun p => by
    rw [← hdom1 p]; unfold pinMap; cases H_end p <;> simp
  have hwf1' : ∀ p o, (H_end p = some o ∨ LkHeapMap.empty p = some o) →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live1 p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live1 mpD = some lcap) := by
    intro p o ho; rcases ho with ho | ho
    · have hpP : pinMap m H_end p = some (pinObj m p o) := by unfold pinMap; rw [ho]; rfl
      have hw := hwf1 p (pinObj m p o) (Or.inl hpP)
      obtain ⟨o0, ho0, hcap0, hpay0, ht0, hoth0, hcs0⟩ := hRev p o ho
      have hwf0 : o0.pay.Wf o0.hdr o0.cap := hwfPre p o0 ho0
      have hpayWf : o.pay.Wf o.hdr o.cap := by
        rw [← hpay0, ← hcap0]; cases hpy : o0.pay <;> rw [hpy] at hwf0 <;>
          simp only [LkObjPayload.Wf] at hwf0 ⊢ <;> simp only [← ht0, ← hoth0] <;> exact hwf0
      exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hpayWf,
        fun mpD lcap hmp => hw.2.2.2.2.2.2 mpD lcap
          (by simpa [pinObj, pinPayload_mpzBuf] using hmp)⟩
    · cases ho
  have hmHz1' : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
      (if rm1.delCap = 0 then emp
       else array64 rm1.delStack ([] ++ dsR1) ⋆
            region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8)) (dsC1 - rm1.delCap * 8)) ⋆
      lkHeapObjsMem H_end addrs1 ⋆ lkHeapObjsMem LkHeapMap.empty []) mHz' := by
    have h1 : (lkHeapObjsMem (pinMap m H_end) addrs1 ⋆
        (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
         (if rm1.delCap = 0 then emp
          else array64 rm1.delStack ([] ++ dsR1) ⋆
               region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8)) (dsC1 - rm1.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [])) mHz' := by
      have e : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
          (if rm1.delCap = 0 then emp
           else array64 rm1.delStack ([] ++ dsR1) ⋆
                region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8)) (dsC1 - rm1.delCap * 8)) ⋆
          lkHeapObjsMem (pinMap m H_end) addrs1 ⋆ lkHeapObjsMem LkHeapMap.empty []) =
        (lkHeapObjsMem (pinMap m H_end) addrs1 ⋆
          (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
           (if rm1.delCap = 0 then emp
            else array64 rm1.delStack ([] ++ dsR1) ⋆
                 region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8)) (dsC1 - rm1.delCap * 8)) ⋆
           lkHeapObjsMem LkHeapMap.empty [])) := by ac_rfl
      exact e ▸ hmHz1
    have h2 := sep_mono (P' := lkHeapObjsMem H_end addrs1)
      (fun _ ho => lkHeapObjsMem_unpin (fun p o hpo => (hwf1' p o (Or.inl hpo)).2.2.2.2.2.1)
        (fun p o hpo mx hmx => by
          obtain ⟨o0, ho0, hcap0, hpay0, _, _, _⟩ := hRev p o hpo
          obtain ⟨Ro0, hmo0⟩ := lkHeapZoneInv_obj_sep_d ho0 hHzPre
          dsimp only [LkHeapObj.atPtr, pinObj] at hmx ⊢
          refine sep_mono_r (fun mp hp => ?_) hmx
          rw [← hpay0, ← hcap0] at hp ⊢
          exact pinPayload_atPtr_weaken (hwfPre p o0 ho0) hmo0 mp hp) ho) h1
    have e2 : (lkHeapObjsMem H_end addrs1 ⋆
        (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
         (if rm1.delCap = 0 then emp
          else array64 rm1.delStack ([] ++ dsR1) ⋆
               region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8)) (dsC1 - rm1.delCap * 8)) ⋆
         lkHeapObjsMem LkHeapMap.empty [])) =
      (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆
        (if rm1.delCap = 0 then emp
         else array64 rm1.delStack ([] ++ dsR1) ⋆
              region (rm1.delStack + BitVec.ofNat 64 (rm1.delCap * 8)) (dsC1 - rm1.delCap * 8)) ⋆
        lkHeapObjsMem H_end addrs1 ⋆ lkHeapObjsMem LkHeapMap.empty []) := by ac_rfl
    exact e2 ▸ h2
  refine sep_iff.mpr ⟨mTZ', mF2, hu1, hd1, ⟨fun p => ?_,
    sep_iff.mpr ⟨mHz', mP', hu2, hd2,
      ⟨regs1, live1, rm1, addrs1, dsR1, dsC1, hnd1, List.nodup_nil,
        fun _ => Or.inr rfl, hdom1', fun _ => by simp [LkHeapMap.empty],
        hdL1, hdLe1, hlO1, hc01, hcP1, hwf1', ?_, hmHz1'⟩, hP'⟩⟩, hF2m⟩
  · rcases hDisj' p with hN | hP0
    · left; unfold pinMap at hN; cases h0 : H_end p <;> simp [h0] at hN ⊢
    · exact Or.inr hP0
  · intro p; rw [hlD1 p]; constructor
    · rintro (a | b | c | ⟨q, oq, lc, hq, hmp⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · rcases hq with hq | hq
        · unfold pinMap at hq
          cases h0 : H_end q with
          | none => rw [h0] at hq; cases hq
          | some oz =>
            rw [h0] at hq; cases hq
            exact Or.inr (Or.inr (Or.inr ⟨q, oz, lc, Or.inl h0,
              by simpa [pinObj, pinPayload_mpzBuf] using hmp⟩))
        · cases hq
    · rintro (a | b | c | ⟨q, oq, lc, hq, hmp⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · rcases hq with hq | hq
        · exact Or.inr (Or.inr (Or.inr ⟨q, pinObj m q oq, lc,
            Or.inl (by unfold pinMap; rw [hq]; rfl),
            by simpa [pinObj, pinPayload_mpzBuf] using hmp⟩))
        · cases hq

public section

/-- **Unified Freeing ST `lk_dec` Transition (`sfEnvLiveCoreAt_drop_free_step`)**:
for ANY last-ref object `root` (`H root = some o_root`, `lkRcIsLastRef o_root.hdr.rc = true`)
rooting a closed temporary DAG `TempDagWf H D B parent` disjoint from `EnvSlotsReach H slots`:
- Discharges BOTH `lkDecSpec` (`LkWorklistDrop`) AND `lkDecUncondSpec` (`LkWorklistDropOomSafe`)
  inside `lkDecCoreSpec (rt, root, ())`,
- ZERO `IntervalNotInLive`, ZERO `p < 2^48`, ZERO `o.pay.mpzBuf? = none`, ZERO `StickyHeap`,
  ZERO exact `live` equality!
- Preserves `SfEnvLiveCoreAt rt H_new ... ⋆ Frame ⋆ P_rest`, `KeepMeta m'` (via
  `KeepMetaOnFrame rt Frame KeepMeta`), `ExtraLivePinSafe`, and produces `TempDagPost H H_new D B`!
-/
theorem sfEnvLiveCoreAt_drop_free_step_gen {rt envPtr root : BitVec 64} {H : LkHeapMap}
    {o_root : LkHeapObj} {lkenv : LkEnv}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {Frame P_rest KeepMeta : Mem 64 → Prop} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hCore : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (Frame ⋆ P_rest)) m)
    (hKmF : KeepMetaOnFrame rt Frame KeepMeta) (hKm : KeepMeta m)
    (hExtra : ∀ regs live rm R, rm.delCap < 2 ^ 64 →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
      ExtraLivePinSafe rt H rm live m)
    (hRoot : H root = some o_root) (hLast : lkRcIsLastRef o_root.hdr.rc = true)
    (hRootD : D root) (hDInH : ∀ x, D x → ∃ ox, H x = some ox)
    (hPresSlots : ∀ H_new, TempDagPost H H_new D B →
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H_new ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H_new ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H_new ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H_new ent.cinfo ci))
    (hDag : TempDagWf H D B parent)
    (hDec : lkDecCoreSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, root, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        TempDagPost H H_new D B ∧
        KeepMeta m' ∧
        (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (Frame ⋆ P_rest)) m' ∧
        (∀ regs1 live1 rm1 R1, rm1.delCap < 2 ^ 64 →
          (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m' →
          ExtraLivePinSafe rt H_new rm1 live1 m'))
      (fun _ _ _ _ => False) := by
  have hRootMeta : root ≠ 0#64 ∧ isTaggedScalar root = false ∧ o_root.hdr.rc ≠ 0#32 ∧
      ∃ Rh, (LeanObjHdr.bytesRep.atPtr root o_root.hdr ⋆ Rh) m := by
    obtain ⟨mS, mFP, huS, hdS, hS, _⟩ := sep_iff.mp hCore
    rcases hS with ⟨regs, live, rm, addrsH, hndH, hdomH, hwfH, _, _, _, _, _, _, _, _, _, _, _, hmS⟩
    have hw := hwfH root o_root hRoot
    have hObjs : (lkHeapObjsMem H addrsH ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
         (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
          (if cap = 0#64 then emp
           else lkEnvSlots es slots ⋆
                region (es + BitVec.ofNat 64 (cap.toNat * 32))
                  (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mFP)) m := by
      have t : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mFP) m :=
        sep_iff.mpr ⟨mS, mFP, huS, hdS, hmS, rfl⟩
      have e : (((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrsH) ⋆
          LkDelStackIdleMem rm live ⋆
          (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
           (if cap = 0#64 then emp
            else lkEnvSlots es slots ⋆
                 region (es + BitVec.ofNat 64 (cap.toNat * 32))
                   (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆ Eq mFP) =
        (lkHeapObjsMem H addrsH ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkDelStackIdleMem rm live ⋆
           (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 upGen ⋆
            (if cap = 0#64 then emp
             else lkEnvSlots es slots ⋆
                  region (es + BitVec.ofNat 64 (cap.toNat * 32))
                    (allocCap (cap.toNat * 32) - cap.toNat * 32))) ⋆ Eq mFP)) := by ac_rfl
      exact e ▸ t
    obtain ⟨Ro, hRo⟩ := lkHeapObjsMem_obj_sep_at hndH ((hdomH root).mp ⟨o_root, hRoot⟩) hRoot hObjs
    dsimp only [LkHeapObj.atPtr] at hRo; rw [sep_assoc] at hRo
    exact ⟨hw.1, hw.2.1, hw.2.2.2.1, _, hRo⟩
  obtain ⟨hRootNe, hRootNs, hRootRcNe, Rh, hHdrRoot⟩ := hRootMeta
  rcases hDec with (hSpec | hUnc) | hNf
  · rcases hSpec with ⟨H_heap, H_persist, F2, htz, hbr⟩
    rcases hbr with ⟨po, hpo, _⟩ | ⟨hcond, _⟩ | ⟨eoZ, H_heap', maxStack, hhp, hlrZ, hdrop, hcapM,
      hQ'⟩
    · exact False.elim (lkTwoZoneInv_persist_disj_hdr htz hpo hHdrRoot hRootRcNe)
    · rcases hcond with h0 | hs | ⟨eoZ, hhp, hnl⟩
      · exact absurd h0 hRootNe
      · rw [hRootNs] at hs; cases hs
      · obtain ⟨ctx, rfl, _, _⟩ := freeDropCtx_build hCore hDInH hDag hExtra htz
        have hrec := ctx.hRecover root o_root eoZ o_root.hdr hRoot hhp ⟨rfl, rfl, rfl⟩
        rw [hrec.1, hLast] at hnl; cases hnl
    · obtain ⟨ctx, hHeq, hPeq, hF2m⟩ := freeDropCtx_build hCore hDInH hDag hExtra htz
      subst hHeq; subst hPeq
      have hPinRoot : pinMap m ctx.H_heap root = some (pinObj m root eoZ) := by
        unfold pinMap; rw [hhp]; rfl
      have hDropPin : LkWorklistDrop ctx.H_persist root (pinObj m root eoZ)
          ((pinMap m ctx.H_heap).erase root) [] LkHeapMap.empty maxStack (pinMap m H_heap') :=
        lkWorklistDrop_pinMap (m := m) hdrop
      have hPostPin := lkWorklistDrop_tempDagPost hPinRoot hRootD ctx.hDagPin hDropPin
      have hRev := (lkWorklistDrop_sticky_and_rev hhp hlrZ hdrop).1
      left; left; dsimp only [lkDecSpec]
      refine ⟨pinMap m ctx.H_heap, ctx.H_persist, Eq ctx.mF2, ctx.hPinTzM,
        Or.inr (Or.inr ⟨pinObj m root eoZ, pinMap m H_heap', maxStack, hPinRoot,
          by simpa [pinObj] using hlrZ, hDropPin, hcapM, fun m' hDelP hTz' => ?_⟩)⟩
      have hTzUnpin := lkTwoZoneInv_unpin_post ctx.hwfZ_all htz hRev hF2m hTz'
      obtain ⟨H_new, regs', live', rm', hPostH, hCoreOut, hPostM, hLivePres, hExtraOut⟩ :=
        freeDropCtx_reconstruct ctx hDInH hPresSlots hDag hPostPin hTz'
      exact ⟨hQ' m' hDelP hTzUnpin, H_new, hPostH,
        keepMeta_of_freeDrop ctx hKmF hKm hPostM hLivePres, hCoreOut, hExtraOut⟩
  · rcases hUnc with ⟨H_heap, H_persist, F2, htz, hbr⟩
    rcases hbr with ⟨po, hpo, _⟩ | ⟨hcond, _⟩ | ⟨eoZ, steps, PostH, hhp, hlrZ, hdrop, hQ'⟩
    · exact False.elim (lkTwoZoneInv_persist_disj_hdr htz hpo hHdrRoot hRootRcNe)
    · rcases hcond with h0 | hs | ⟨eoZ, hhp, hnl⟩
      · exact absurd h0 hRootNe
      · rw [hRootNs] at hs; cases hs
      · obtain ⟨ctx, rfl, _, _⟩ := freeDropCtx_build hCore hDInH hDag hExtra htz
        have hrec := ctx.hRecover root o_root eoZ o_root.hdr hRoot hhp ⟨rfl, rfl, rfl⟩
        rw [hrec.1, hLast] at hnl; cases hnl
    · obtain ⟨ctx, hHeq, hPeq, hF2m⟩ := freeDropCtx_build hCore hDInH hDag hExtra htz
      subst hHeq; subst hPeq
      have hPinRoot : pinMap m ctx.H_heap root = some (pinObj m root eoZ) := by
        unfold pinMap; rw [hhp]; rfl
      have hDropRev := lkWorklistDropOomSafe_sticky_and_rev hhp hlrZ hdrop
      have hDropPin0 : LkWorklistDropOomSafe ctx.H_persist
          (fun Hp_end => ∃ H_orig, PostH H_orig ∧ LkHeapLeCap H_orig ctx.H_heap ∧
            Hp_end = pinMap m H_orig)
          steps root (pinObj m root eoZ) ((pinMap m ctx.H_heap).erase root) [] LkHeapMap.empty := by
        have h0 := lkWorklistDropOomSafe_pinMap (m := m) hDropRev
        have hChildMono : ∀ {H0 Hq0 : LkHeapMap} {Q0 : List (BitVec 64)} {c : BitVec 64}
            {P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
            LkDecChildOomPost H0 Hq0 ctx.H_persist Q0 c P1 →
            (∀ a b d, P1 a b d → P2 a b d) →
            LkDecChildOomPost H0 Hq0 ctx.H_persist Q0 c P2 := by
          intro H0 Hq0 Q0 c P1 P2 hx hi
          unfold LkDecChildOomPost at hx ⊢
          by_cases h0c : c = 0#64 ∨ isTaggedScalar c = true
          · rw [ite_eq_left h0c] at hx ⊢; exact hi _ _ _ hx
          rw [ite_eq_right h0c] at hx ⊢
          cases hpc : ctx.H_persist c with
          | some _ => simp only [hpc] at hx ⊢; exact hi _ _ _ hx
          | none =>
            simp only [hpc] at hx ⊢
            cases hhc : H0 c with
            | none => simp only [hhc] at hx
            | some eo =>
              simp only [hhc] at hx ⊢
              by_cases hlr : lkRcIsLastRef eo.hdr.rc = true
              · rw [ite_eq_left hlr] at hx ⊢; exact ⟨hi _ _ _ hx.1, hi _ _ _ hx.2⟩
              · rw [ite_eq_right hlr] at hx ⊢; exact hi _ _ _ hx
        have hChildrenMono : ∀ (cs : List (BitVec 64)) (H0 Hq0 : LkHeapMap) (Q0 : List (BitVec 64))
            (P1 P2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
            LkDecChildrenOomPost ctx.H_persist H0 Q0 Hq0 cs P1 →
            (∀ a b d, P1 a b d → P2 a b d) →
            LkDecChildrenOomPost ctx.H_persist H0 Q0 Hq0 cs P2 := by
          intro cs; induction cs with
          | nil => intro _ _ _ _ _ h hi; exact hi _ _ _ h
          | cons c cs ih =>
            intro _ _ _ _ _ h hi
            exact hChildMono h fun _ _ _ hr => ih _ _ _ _ _ hr hi
        have hMono : ∀ k Post1 Post2 r0 o0 Hc Q0 Hq0,
            (∀ H1, Post1 H1 → Post2 H1) →
            LkWorklistDropOomSafe ctx.H_persist Post1 k r0 o0 Hc Q0 Hq0 →
            LkWorklistDropOomSafe ctx.H_persist Post2 k r0 o0 Hc Q0 Hq0 := by
          intro k; induction k with
          | zero =>
            intro _ _ _ _ _ _ _ himp h0'
            exact hChildrenMono _ _ _ _ _ _ h0' fun _ _ _ ⟨a, b, c⟩ => ⟨a, b, himp _ c⟩
          | succ k' ih =>
            intro _ _ _ _ _ _ _ himp h0'
            exact hChildrenMono _ _ _ _ _ _ h0' fun _ _ _ hbr' => by
              rcases hbr' with ⟨a, b, c⟩ | ⟨q', nx, onx, e, hq', hr'⟩
              · exact Or.inl ⟨a, b, himp _ c⟩
              · exact Or.inr ⟨q', nx, onx, e, hq', ih _ _ _ _ _ _ _ himp hr'⟩
        exact hMono _ _ _ _ _ _ _ _ (fun _ ⟨Ho, ⟨hp, hrev, _⟩, heq⟩ => ⟨Ho, hp, hrev, heq⟩) h0
      have hDropPin := lkWorklistDropOomSafe_tempDagPost hPinRoot hRootD ctx.hDagPin hDropPin0
      left; right; dsimp only [lkDecUncondSpec]
      refine ⟨pinMap m ctx.H_heap, ctx.H_persist, Eq ctx.mF2, ctx.hPinTzM,
        Or.inr (Or.inr ⟨pinObj m root eoZ, steps, _, hPinRoot,
          by simpa [pinObj] using hlrZ, hDropPin,
          fun H_pin_end m' ⟨⟨H_orig, hPostOrig, hRevOrig, hPinEq⟩, hPostPin⟩ hTz' => ?_⟩)⟩
      subst hPinEq
      have hTzUnpin := lkTwoZoneInv_unpin_post ctx.hwfZ_all htz hRevOrig hF2m hTz'
      obtain ⟨H_new, regs', live', rm', hPostH, hCoreOut, hPostM, hLivePres, hExtraOut⟩ :=
        freeDropCtx_reconstruct ctx hDInH hPresSlots hDag hPostPin hTz'
      exact ⟨hQ' H_orig m' hPostOrig hTzUnpin, H_new, hPostH,
        keepMeta_of_freeDrop ctx hKmF hKm hPostM hLivePres, hCoreOut, hExtraOut⟩
  · dsimp only [lkDecNonFreeSpec] at hNf
    have hnb : ¬ (root = 0#64 ∨ isTaggedScalar root = true) := fun h => by
      rcases h with rfl | hs
      · exact hRootNe rfl
      · rw [hRootNs] at hs; cases hs
    rw [ite_eq_right hnb] at hNf
    rcases hNf with ⟨hdr0, R0, hnl0, hm0, _⟩
    have heq := upHdrAt_det ⟨R0, hm0⟩ ⟨Rh, hHdrRoot⟩
    rw [heq, hLast] at hnl0; cases hnl0

theorem sfEnvLiveCoreAt_drop_free_step {rt envPtr root : BitVec 64} {H : LkHeapMap}
    {o_root : LkHeapObj} {lkenv : LkEnv}
    {es cap len tomb ver upGen : BitVec 64} {qi tl : BitVec 32} {slots : List LkEnvSlot}
    {Frame P_rest KeepMeta : Mem 64 → Prop} {D B : BitVec 64 → Prop}
    {parent : BitVec 64 → BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hCore : (SfEnvLiveCoreAt rt H envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
      (Frame ⋆ P_rest)) m)
    (hKmF : KeepMetaOnFrame rt Frame KeepMeta) (hKm : KeepMeta m)
    (hExtra : ∀ regs live rm R, rm.delCap < 2 ^ 64 →
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m →
      ExtraLivePinSafe rt H rm live m)
    (hRoot : H root = some o_root) (hLast : lkRcIsLastRef o_root.hdr.rc = true)
    (hRootD : D root) (hDInH : ∀ x, D x → ∃ ox, H x = some ox)
    (hDNotEnv : ∀ x, D x → ¬ EnvSlotsReach H slots x)
    (hDag : TempDagWf H D B parent)
    (hDec : lkDecCoreSpec (rt, root, ()) m Q (fun _ _ _ _ => False)) :
    lkDecCoreSpec (rt, root, ()) m
      (fun r m' => Q r m' ∧ ∃ H_new : LkHeapMap,
        TempDagPost H H_new D B ∧
        KeepMeta m' ∧
        (SfEnvLiveCoreAt rt H_new envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
          (Frame ⋆ P_rest)) m' ∧
        (∀ regs1 live1 rm1 R1, rm1.delCap < 2 ^ 64 →
          (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m' →
          ExtraLivePinSafe rt H_new rm1 live1 m'))
      (fun _ _ _ _ => False) := by
  have hSlotsOrig :
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H ent.cinfo ci) := by
    obtain ⟨_, _, _, _, hS, _⟩ := sep_iff.mp hCore
    rcases hS with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsnd, hcmp, _, _⟩
    exact ⟨hsnd, hcmp⟩
  refine sfEnvLiveCoreAt_drop_free_step_gen hCore hKmF hKm hExtra hRoot hLast hRootD hDInH ?_
    hDag hDec
  intro H_new hPostH
  have hLeEnv : LkHeapLeOn (EnvSlotsReach H slots) H H_new :=
    tempDagPost_lkHeapLeOn hDNotEnv hPostH
  have hClEnv : HeapClosed H (EnvSlotsReach H slots) := heapClosed_reach H _
  refine ⟨fun ent hmem hst => ?_, fun nm ci hf => ?_⟩
  · obtain ⟨nm, ci, hnm, hh, hci, hcnm, hf⟩ := hSlotsOrig.1 ent hmem hst
    exact ⟨nm, ci,
      liveNameIn_mono_on hLeEnv hClEnv (TwoZoneReach.root ⟨ent, hmem, hst, Or.inl rfl⟩) hnm, hh,
      liveCInfoIn_mono_on hLeEnv hClEnv (TwoZoneReach.root ⟨ent, hmem, hst, Or.inr rfl⟩) hci,
      hcnm, hf⟩
  · obtain ⟨ent, hmem, hst, hnm, hh, hci⟩ := hSlotsOrig.2 nm ci hf
    exact ⟨ent, hmem, hst,
      liveNameIn_mono_on hLeEnv hClEnv (TwoZoneReach.root ⟨ent, hmem, hst, Or.inl rfl⟩) hnm, hh,
      liveCInfoIn_mono_on hLeEnv hClEnv (TwoZoneReach.root ⟨ent, hmem, hst, Or.inr rfl⟩) hci⟩

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfEnvLiveCoreAt_drop_free_step_gen
#assert_std3 sfEnvLiveCoreAt_drop_free_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotDrop
