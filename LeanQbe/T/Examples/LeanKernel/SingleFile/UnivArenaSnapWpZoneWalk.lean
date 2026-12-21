/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpMut
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zone `AddDecl` Walkers (`SingleFile/UnivArenaSnapWpZoneWalk`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 zone walkers closing `[P0-R2-2]` & `[P0-R2-3]`:
- `sfOpsDenZone_dec_preserves_env` (`0` `ExtraLivePinSafe`!),
- `sfLeanCheckConstantValRealSpec_castB_sound_zone`,
- `sfLeanCheckValHasTypeRealSpec_castB_sound_zone`,
- `sfEnvStoreConst0_walk_zone`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsCoreAlgExprEq2 Core.Abstract Core.Cert Core.FullCert
open Env.Decl Env.Environment Env.Quot Env.AddDecl Env.Spec Env.ProofsDecl Env.ProofsUpstreamBase
open Env.ProofsEnv Env.ProofsEnvMut Env.Cert Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.QuotProofs Env.AddDeclProofs Env.AddDeclFullCert Env.InductiveWp5 Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.State
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono
open Kernel Wp Wp2 FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL2Api
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWpEnv UnivAddDeclCoreWpMut UnivAddDeclCoreWpQuotWl
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaSnapWpExprBase UnivArenaSnapWpExpr
open UnivArenaSnapWpCleanCore UnivArenaSnapWpBase
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneWalk leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfDecRealSpec

private theorem lkCps_def_w {a b : List Ty} (S : Spec a b) (xs : Tup Val a) (k : Post b)
    (m : Mem 64) : Env.QuotProofs.lkCps S xs k m = S xs m k (fun _ _ _ _ => False) := rfl

private theorem qCps_to_spec_l {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : Env.QuotProofs.lkCps S xs K m) : S xs m K (fun _ _ _ _ => False) :=
  (lkCps_def_w S xs K m).mp h

private theorem spec_to_qCps_l {a b : List Ty} {S : Spec a b} {xs : Tup Val a} {m : Mem 64}
    {K : Post b} (h : S xs m K (fun _ _ _ _ => False)) : Env.QuotProofs.lkCps S xs K m :=
  (lkCps_def_w S xs K m).mpr h

private theorem lkCheckNoMVarNoFVarSpec_mono_l : SpecMono lkCheckNoMVarNoFVarSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoMVarNoFVarSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
  by_cases h2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h2] at hbr ⊢
  by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h11] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h11] at hbr ⊢
  by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩

private theorem lkCheckNoLooseBVarsSpec_mono_l : SpecMono lkCheckNoLooseBVarsSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkCheckNoLooseBVarsSpec] at h ⊢
  by_cases h0 : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
  by_cases h1 : hdr.tag.setWidth 32 = 0#32 ∨ (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
  · rw [ite_eq_left h1] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right h1] at hbr ⊢
  by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
  · rw [ite_eq_left hsz] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hi _ _ hq⟩


private theorem ownedDropChainZone_mono {S1 S2 : BitVec 64 → Prop} (hSub : ∀ q, S2 q → S1 q)
    {H : LkHeapMap} {os : List (BitVec 64)} (h : OwnedDropChainZone S1 H os) :
    OwnedDropChainZone S2 H os := by
  induction h with
  | nil => exact .nil
  | scalar hSc _ ih => exact .scalar hSc ih
  | nonLast hP hNl _ ih => exact .nonLast hP hNl ih
  | freeTemp hP hLast hD hDisj hDag hWd _ ih =>
    exact .freeTemp hP hLast hD (fun x hx h2 => hDisj x hx (hSub x h2)) hDag hWd
      fun H' hp => ih H' hp


public section

/-! ## 2. Zone `axDecl` / `defnDecl` / `thmDecl` Walkers (`0` `ExtraLivePinSafe`!) -/

/-- Freeing & non-freeing `sfDecRealSpec` preservation on `sfOpsDenOwnFramedZone` (`0`
`ExtraLivePinSafe`!): peels one owned handle off `OwnedDropChainZone` via `lkDecDisj_dropOne` +
`sfDecRealSpec_conj`, preserving `SfZoneEnvCoreAt`, `kept`, `LkHeapLeOn (HeapReach H0 Roots)`, and
`ExtFrame`! -/
theorem sfOpsDenZone_dec_preserves_env (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr o : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {rest : List (BitVec 64)}
    {m : Mem 64} {Q : Post [i32]}
    (hOwn : sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv (o :: rest))
    (hDec : sfDecRealSpec (rt, o, ()) m Q (fun _ _ _ _ => False)) :
    sfDecRealSpec (rt, o, ()) m
      (fun r m' => Q r m' ∧
        sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv rest)
      (fun _ _ _ _ => False) := by
  rcases hOwn with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots,
    hLe, hKept, hSep, hChain⟩
  obtain ⟨mZ, mR, huZ, hdZ, hEnvZ, hRestZ⟩ := sep_iff.mp (by fperm hSep :
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆ _) m)
  rcases hEnvZ with ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, hmZ⟩
  let envFoot := lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 up ⋆
    (if cap = 0#64 then emp
     else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32))
  let opsM := lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
    addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd
  have hmCore : (SfZoneCore rt H raw ⋆ (envFoot ⋆ opsM ⋆ ExtFrame ⋆ F)) m := by
    have t : ((SfZoneCore rt H raw ⋆ envFoot) ⋆ (opsM ⋆ ExtFrame ⋆ F)) m :=
      sep_iff.mpr ⟨mZ, mR, huZ, hdZ, by dsimp only [envFoot]; fperm hmZ,
        by dsimp only [opsM]; fperm hRestZ⟩
    fperm t
  have hDrop : lkDecDisjSpec (rt, o, ()) m
      (fun _ m' => sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv
        rest)
      (fun _ _ _ _ => False) := by
    cases hChain with
    | scalar hSc hRest =>
      have hEq : H.decSharedAt o = H := by
        obtain ⟨m1, m2, hu, hd, ⟨w, hw⟩, hF⟩ := sep_iff.mp hmCore
        unfold LkHeapMap.decSharedAt
        cases hp : H o with
        | none => rfl
        | some obj =>
          have hw' := w.objWf o obj (Or.inl hp)
          rcases hSc with rfl | hs
          · exact absurd rfl hw'.1
          · rw [hs] at hw'; cases hw'.2.1
      refine ⟨H, raw, envFoot ⋆ opsM ⋆ ExtFrame ⋆ F, hmCore,
        Or.inl ⟨hSc.elim Or.inl (Or.inr ∘ Or.inl), fun m' hm' => ?_⟩⟩
      rw [hEq] at hm'
      change (SfZoneCore rt H raw ⋆ (envFoot ⋆ opsM ⋆ ExtFrame ⋆ F)) m' at hm'
      have hZ' : (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
          (opsM ⋆ ExtFrame ⋆ F)) m' :=
        sep_mono (P := SfZoneCore rt H raw ⋆ envFoot) (fun _ hx =>
          ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu,
           by dsimp only [envFoot] at hx; fperm hx⟩) (by fperm hm')
      exact ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hKept,
        by dsimp only [opsM] at hZ'; fperm hZ', hRest⟩
    | @nonLast _ _ obj _ hP hNl hRest =>
      refine ⟨H, raw, envFoot ⋆ opsM ⋆ ExtFrame ⋆ F, hmCore,
        Or.inl ⟨Or.inr (Or.inr ⟨obj, hP, hNl⟩), fun m' hm' => ?_⟩⟩
      have hEqD : H.decSharedAt o = H.insert o { obj with hdr := lkDecRc1 obj.hdr } := by
        unfold LkHeapMap.decSharedAt; rw [hP]
      rw [hEqD] at hm'
      let H' := H.insert o { obj with hdr := lkDecRc1 obj.hdr }
      change (SfZoneCore rt H' raw ⋆ (envFoot ⋆ opsM ⋆ ExtFrame ⋆ F)) m' at hm'
      have hLe' : H ⊆_heap H' := fun q oq _ hq => by
        dsimp only [H']
        by_cases hqo : q = o
        · subst hqo; rw [hP] at hq; injection hq with he; subst he
          refine ⟨{ obj with hdr := lkDecRc1 obj.hdr }, by simp [LkHeapMap.insert], rfl, ?_⟩
          unfold lkDecRc1; split
          · exact ⟨rfl, rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl, rfl⟩
        · exact ⟨oq, by simp [LkHeapMap.insert, hqo, hq], rfl, rfl, rfl, rfl⟩
      have hLe0' : LkHeapLeOn (HeapReach H0 Roots) H0 H' := hLe.trans hLe'.to_on
      have hZ' : (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
          (opsM ⋆ ExtFrame ⋆ F)) m' :=
        sep_mono (P := SfZoneCore rt H' raw ⋆ envFoot) (fun _ hx =>
          ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf,
           fun ent hmE huE =>
             let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hmE huE
             ⟨nm, ci, liveNameIn_mono hLe' hnm, hh, liveCInfoIn_mono hLe' hci, hcn, hf⟩,
           fun nm ci hf =>
             let ⟨ent, hmE, huE, hnm, hh, hci⟩ := hcmp nm ci hf
             ⟨ent, hmE, huE, liveNameIn_mono hLe' hnm, hh, liveCInfoIn_mono hLe' hci⟩,
           hunu, by dsimp only [envFoot] at hx; fperm hx⟩) (by fperm hm')
      exact ⟨H', raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe0', hKept,
        by dsimp only [opsM] at hZ'; fperm hZ',
        ownedDropChainZone_mono (fun q hq => (sfProtected_eq_of_decAt hP q).mp hq) hRest⟩
    | @freeTemp _ _ obj steps PostH D B parent _ hP hLast hD hDisj hDag hWd hRest =>
      refine ⟨H, raw, envFoot ⋆ opsM ⋆ ExtFrame ⋆ F, hmCore,
        Or.inr ⟨obj, steps, _, hP, hLast, lkWorklistDropOomSafe_tempDagPost hP hD hDag hWd,
          fun H' m' hp hm' => ?_⟩⟩
      have hLe' : LkHeapLeOn (SfProtected H0 Roots H slots) H H' :=
        tempDagPost_lkHeapLeOn hDisj hp.2
      have hLe0' : LkHeapLeOn (HeapReach H0 Roots) H0 H' := fun q o0 hRq ho0 => by
        obtain ⟨oh, hoh, a, b, c, d⟩ := hLe q o0 hRq ho0
        obtain ⟨o', ho', a', b', c', d'⟩ := hLe' q oh (Or.inl hRq) hoh
        exact ⟨o', ho', a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
      have hLeE : LkHeapLeOn (EnvSlotsReach H slots) H H' :=
        fun q o hq ho => hLe' q o (Or.inr hq) ho
      have hClE : HeapClosed H (EnvSlotsReach H slots) := heapClosed_reach H _
      have hZ' : (SfZoneEnvCoreAt rt H' raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
          (opsM ⋆ ExtFrame ⋆ F)) m' := by
        change (SfZoneCore rt H' raw ⋆ (envFoot ⋆ opsM ⋆ ExtFrame ⋆ F)) m' at hm'
        exact sep_mono (P := SfZoneCore rt H' raw ⋆ envFoot) (fun _ hx =>
          ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf,
           fun ent hmE huE =>
             let ⟨nm, ci, hnm, hh, hci, hcn, hf⟩ := hsnd ent hmE huE
             ⟨nm, ci, liveNameIn_mono_on hLeE hClE
                (TwoZoneReach.root ⟨ent, hmE, huE, Or.inl rfl⟩) hnm, hh,
              liveCInfoIn_mono_on hLeE hClE
                (TwoZoneReach.root ⟨ent, hmE, huE, Or.inr rfl⟩) hci, hcn, hf⟩,
           fun nm ci hf =>
             let ⟨ent, hmE, huE, hnm, hh, hci⟩ := hcmp nm ci hf
             ⟨ent, hmE, huE, liveNameIn_mono_on hLeE hClE
                (TwoZoneReach.root ⟨ent, hmE, huE, Or.inl rfl⟩) hnm, hh,
              liveCInfoIn_mono_on hLeE hClE
                (TwoZoneReach.root ⟨ent, hmE, huE, Or.inr rfl⟩) hci⟩,
           hunu, by dsimp only [envFoot] at hx; fperm hx⟩) (by fperm hm')
      exact ⟨H', raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe0', hKept,
        by dsimp only [opsM] at hZ'; fperm hZ',
        ownedDropChainZone_mono (sfProtected_sub_of_tempDagPost hp.2) (hRest H' hp.2)⟩
  exact sfDecRealSpec_conj hDec (lkDecDisjSpec_le_sfDecReal hnd (rt, o, ()) m _ _ hDrop)

end

private theorem sfZoneEnv_errZero_stable {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv}
    {m mOther mw : Mem 64} {oldE : BitVec 32}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hm1 : (cell (t := i32) (opsPtr + 48#64) oldE ⋆ Eq mOther) m)
    (hmw : (cell (t := i32) (opsPtr + 48#64) 0#32 ⋆ Eq mOther) mw) :
    sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept mw envPtr lkenv ∧
    (∀ os, sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv os →
      sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept mw envPtr lkenv os) ∧
    (∀ ePtr eVal, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H ePtr eVal) →
      ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr mw H ∧ LiveExprIn H ePtr eVal) ∧
    (∀ ePtr v {env lps},
      (∃ H eE, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H ePtr eE ∧
        TrExprS env lkenv lps .empty eE v) →
      ∃ H eE, (lkConcreteHeapDen rt).cvalHeapOf opsPtr mw H ∧ LiveExprIn H ePtr eE ∧
        TrExprS env lkenv lps .empty eE v) ∧
    (∀ lPtr lVal, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveLpsIn H lPtr lVal) →
      ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr mw H ∧ LiveLpsIn H lPtr lVal) := by
  have hStep : ∀ {H raw eb pd F es cap len tomb ver up qi tl slots},
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆ ExtFrame ⋆ F) m →
      (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
       lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
         addrs.isDefEqFn addrs.addIndFn addrs.tcCtx 0#32 pd ⋆ ExtFrame ⋆ F) mw := by
    intro H raw eb pd F es cap len tomb ver up qi tl slots hSep
    have h1 : (cell (t := i32) (opsPtr + 48#64) eb ⋆
        (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
         cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
         cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
         cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
         cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by
      unfold lkAddDeclTcOpsMem at hSep; fperm hSep
    obtain ⟨mR0, hC0, hRest0⟩ := sep_tighten_r h1
    have hEq := sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _)
      (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _) hC0 hm1
    subst hEq
    have hm2 := sep_mono_r (fun _ h => h ▸ hRest0) hmw
    unfold lkAddDeclTcOpsMem; fperm hm2
  have hHeapOf : ∀ {H}, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H →
      (lkConcreteHeapDen rt).cvalHeapOf opsPtr mw H := by
    intro H ⟨e0, R0, hSep0⟩
    have h2 : (cell (t := i32) (opsPtr + 48#64) e0 ⋆ ((lkConcreteHeapDen rt).heapCore H ⋆ R0)) m :=
      by fperm hSep0
    obtain ⟨mR1, hC1, hRest1⟩ := sep_tighten_r h2
    have hEq1 := sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _)
      (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _) hC1 hm1
    subst hEq1
    exact ⟨0#32, R0, by fperm (sep_mono_r (fun _ h => h ▸ hRest1) hmw)⟩
  refine ⟨?_, ?_, fun _ _ ⟨H, hH, hE⟩ => ⟨H, hHeapOf hH, hE⟩,
    fun _ _ _ _ ⟨H, eE, hH, hE, hT⟩ => ⟨H, eE, hHeapOf hH, hE, hT⟩,
    fun _ _ ⟨H, hH, hL⟩ => ⟨H, hHeapOf hH, hL⟩⟩
  · rcases hEnv with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK, hSep⟩
    exact ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK, hStep hSep⟩
  · intro os ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK, hSep, hCh⟩
    exact ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK,
      hStep hSep, hCh⟩

private theorem sfZoneEnv_exprStruct_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr ePtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv}
    {m : Mem 64} {Q : Post [i32]}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hSpec : sfExprCheckStructuralGenSpec (rt, ePtr, ()) m Q (fun _ _ _ _ => False)) :
    sfExprCheckStructuralGenSpec (rt, ePtr, ()) m
      (fun (rc, ()) m' => Q (rc, ()) m' ∧
        sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv ∧
        (∀ a eVal, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H a eVal) →
          ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H ∧ LiveExprIn H a eVal) ∧
        (∀ a lVal, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveLpsIn H a lVal) →
          ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H ∧ LiveLpsIn H a lVal))
      (fun _ _ _ _ => False) := by
  rcases hSpec with ⟨hrt, Hs, eE, regs, live, mR, hInvS, heE, hmS, hQ⟩
  rcases hEnv with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK, hSep⟩
  obtain ⟨mZ, mRest, huZ, hdZ, hEnvZ, hRestZ⟩ := sep_iff.mp (by fperm hSep :
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆ _) m)
  rcases hEnvZ with ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu, hmZ⟩
  obtain ⟨mCore, mEnvF, huC, hdC, ⟨w, hw⟩, hEnvF⟩ := sep_iff.mp (by fperm hmZ :
    (SfZoneCore rt H raw ⋆ _) mZ)
  have hMh0 : (MultiHeapInv rt w.regs w.live ⋆
      ((lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mEnvF ⋆ Eq mRest)) m := by
    have t : (((MultiHeapInv rt w.regs w.live ⋆
        (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) ⋆ Eq mEnvF) ⋆ Eq mRest) m :=
      sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, sep_iff.mpr ⟨mCore, mEnvF, huC, hdC,
        by dsimp only [LkDecodeZoneData.mem] at hw; fperm hw, rfl⟩, rfl⟩
    fperm t
  obtain ⟨mA0, hMh0T, hA0⟩ := sep_tighten_r hMh0
  obtain ⟨hRgEq, hLvEq, hAEq⟩ := multiHeapInv_det_split hMh0T hmS
  subst hRgEq; subst hLvEq; subst hAEq
  refine ⟨hrt, Hs, eE, w.regs, w.live, mA0, hInvS, heE, hmS, fun rc regs' m' hGeom hm' => ?_⟩
  have hm'0 := sep_mono_r (fun _ h => h ▸ hA0) hm'
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty := { w with regs := regs' }
  have hZ' : (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆ ExtFrame ⋆ F) m' := by
    obtain ⟨m1, m2, hu1, hd1, hMh', hRest1⟩ := sep_iff.mp hm'0
    obtain ⟨mTailE, mR1, hu2, hd2, hTailE, rfl⟩ := sep_iff.mp hRest1
    obtain ⟨mTail, mE1, hu3, hd3, hTail, rfl⟩ := sep_iff.mp hTailE
    have hCore' : (SfZoneCore rt H raw ⋆ Eq mEnvF ⋆ Eq mRest) m' := by
      have t : (w'.mem ⋆ (Eq mEnvF ⋆ Eq mRest)) m' := by
        have t0 : ((MultiHeapInv rt regs' w.live ⋆
            (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
             lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [])) ⋆
            (Eq mEnvF ⋆ Eq mRest)) m' := by
          have s0 : (MultiHeapInv rt regs' w.live ⋆
              (((lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
                 lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mEnvF) ⋆
               Eq mRest)) m' :=
            sep_iff.mpr ⟨m1, m2, hu1, hd1, hMh',
              sep_iff.mpr ⟨mTailE, mRest, hu2, hd2,
                sep_iff.mpr ⟨mTail, mEnvF, hu3, hd3, hTail, rfl⟩, rfl⟩⟩
          fperm s0
        exact sep_mono (fun _ hx => by dsimp only [LkDecodeZoneData.mem, w']; fperm hx) t0
      fperm (sep_mono (P' := SfZoneCore rt H raw) (fun _ hx => ⟨w', hx⟩) t)
    have hFull' : ((SfZoneCore rt H raw ⋆ (lkEnvFullMem envPtr es cap len tomb qi tl ver 0#64 up ⋆
        (if cap = 0#64 then emp else lkEnvSlots es slots ⋆
          region (es + BitVec.ofNat 64 (cap.toNat * 32))
            (allocCap (cap.toNat * 32) - cap.toNat * 32)))) ⋆
        (lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
           addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eb pd ⋆ ExtFrame ⋆ F)) m' := by
      have t1 : (Eq mEnvF ⋆ (SfZoneCore rt H raw ⋆ Eq mRest)) m' := by fperm hCore'
      have t2 := sep_mono (fun _ h => h ▸ hEnvF) t1
      have t3 : (Eq mRest ⋆ (SfZoneCore rt H raw ⋆ (lkEnvFullMem envPtr es cap len tomb qi tl ver
          0#64 up ⋆ (if cap = 0#64 then emp else lkEnvSlots es slots ⋆
            region (es + BitVec.ofNat 64 (cap.toNat * 32))
              (allocCap (cap.toNat * 32) - cap.toNat * 32))))) m' := by fperm t2
      have t4 := sep_mono (fun _ h => h ▸ hRestZ) t3
      fperm t4
    have hDone := sep_mono (P' := SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi
        tl slots) (fun _ hx => ⟨henvNe, hqi, htl, hsl, hc0, hcne, hcnt, hpwf, hsnd, hcmp, hunu,
      by fperm hx⟩) hFull'
    fperm hDone
  have hSameCval : ∀ {Ha}, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m Ha →
      (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' Ha := by
    intro Ha ⟨e0, R0, hSep0⟩
    have hSep0' : (LkLiveHeapInvCore rt Ha ⋆ (cell (t := i32) (opsPtr + 48#64) e0 ⋆ R0)) m := by
      dsimp only [lkConcreteHeapDen] at hSep0; fperm hSep0
    rcases sep_iff.mp hSep0' with
      ⟨mC0, mO0, hu0, hd0, ⟨rg0, lv0, rm0, ad0, nd0, dm0, wf0, hmC0⟩, hO0⟩
    have hmA : (MultiHeapInv rt rg0 lv0 ⋆
        ((lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem Ha ad0) ⋆ Eq mO0)) m := by
      have t : ((MultiHeapInv rt rg0 lv0 ⋆ (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem Ha ad0)) ⋆ Eq mO0)
          m := sep_iff.mpr ⟨mC0, mO0, hu0, hd0, by fperm hmC0, rfl⟩
      fperm t
    obtain ⟨mB0, hMhB, hB0⟩ := sep_tighten_r hmA
    obtain ⟨hR, hL, hM⟩ := multiHeapInv_det_split hMhB hmS
    subst hR; subst hL; subst hM
    have hmB' := sep_mono_r (fun _ h => h ▸ hB0) hm'
    obtain ⟨m1, m2, hu1, hd1, hMh1, h2⟩ := sep_iff.mp hmB'
    obtain ⟨m2a, m2b, hu2, hd2, h2a, rfl⟩ := sep_iff.mp h2
    have hCoreA : ((MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem Ha ad0) ⋆
        Eq mO0) m' := by
      have s : (MultiHeapInv rt regs' w.live ⋆ ((lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem Ha ad0) ⋆
          Eq mO0)) m' :=
        sep_iff.mpr ⟨m1, m2, hu1, hd1, hMh1, sep_iff.mpr ⟨m2a, mO0, hu2, hd2, h2a, rfl⟩⟩
      fperm s
    have hCoreA2 := sep_mono (P' := LkLiveHeapInvCore rt Ha)
      (fun _ hx => ⟨regs', w.live, rm0, ad0, nd0, dm0, wf0, hx⟩) hCoreA
    exact ⟨e0, R0,
      by dsimp only [lkConcreteHeapDen]; fperm (sep_mono_r (fun _ h => h ▸ hO0) hCoreA2)⟩
  exact ⟨hQ rc regs' m' hGeom hm',
    ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK, hZ'⟩,
    fun _ _ ⟨Ha, hH, hE⟩ => ⟨Ha, hSameCval hH, hE⟩,
    fun _ _ ⟨Ha, hH, hL⟩ => ⟨Ha, hSameCval hH, hL⟩⟩

private theorem sfCVal_convert_struct_l {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {den : Env.InductiveCicBridge.LkHeapDen} {addrs : LkTcCallbackAddrs}
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {env : Spec.VEnv} {lkenv : LkEnv}
    {cv : LkConstantVal}
    (hfh : CValHeapFaithful den addrs
      (cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnvGen Ψ ro) "lk_expr_check_structural"
        t2 [i32])
      rt pool envPtr cvalPtr opsPtr env lkenv cv) :
    CValHeapFaithful den addrs sfExprCheckStructuralGenSpec
      rt pool envPtr cvalPtr opsPtr env lkenv cv where
  ops_slot := hfh.ops_slot
  own_nil := hfh.own_nil
  err_zero_stable := hfh.err_zero_stable
  cval_fields := hfh.cval_fields
  cval_lps_ty := hfh.cval_lps_ty
  check_name_faithful := hfh.check_name_faithful
  check_dup_faithful := hfh.check_dup_faithful
  struct_faithful := fun {eP eVal m Q} hEnv hE hS => by
    have hEnter : cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnvGen Ψ ro)
        "lk_expr_check_structural" t2 [i32] (rt, eP, ()) m Q (fun _ _ _ _ => False) :=
      lkFullLayer3Base_enter_extern
        (notin_lkAddDeclIndFullFns_of_any_false "lk_expr_check_structural" (by t_kernel_rfl))
        (Or.inl ⟨⟨rfl, rfl, rfl⟩, hS⟩)
    obtain ⟨Q', hE0, hQ'⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hfh.struct_faithful hEnv hE hEnter)
    rcases hE0 with ⟨_, hs⟩ | ⟨hne, _⟩
    · exact sfExprCheckStructuralGenSpec_mono _ _ _ _ (fun _ _ _ _ => False) _ hs hQ'
    · exact absurd ⟨rfl, rfl, rfl⟩ hne
  expr_data_faithful := hfh.expr_data_faithful
  ty_denV := hfh.ty_denV
  dec_preserves_env := hfh.dec_preserves_env

private theorem sfExprFlags_cic_walk_zone {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr ePtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {env : Spec.VEnv} {lkenv : LkEnv} {pool cvalPtr : BitVec 64} {cv : LkConstantVal}
    {eVal : LkExpr} {m : Mem 64} {E1 E2 : BitVec 32 → Mem 64 → Prop} {K1 K2 : Mem 64 → Prop}
    (hfh : CValHeapFaithful
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) env lkenv cv.levelParams false)
      addrs sfExprCheckStructuralGenSpec rt pool envPtr cvalPtr opsPtr env lkenv cv)
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hE : ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H ePtr eVal)
    (hErr : ∀ (e : BitVec 32) m', e ≠ 0#32 → E1 e m' → E2 e m')
    (hCont : ∀ m', sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv →
      (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H ∧ LiveExprIn H ePtr eVal) →
      lkCheckNoMVarNoFVarPure eVal = 0 → lkCheckNoLooseBVarsPure eVal = true →
      (∀ a lVal, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveLpsIn H a lVal) →
        ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H ∧ LiveLpsIn H a lVal) →
      (∀ a xVal, (∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H a xVal) →
        ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m' H ∧ LiveExprIn H a xVal) →
      K1 m' → K2 m')
    (hSpec : lkCps sfExprCheckStructuralGenSpec (rt, ePtr, ()) (fun (e0s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0s, ()) E1
      (lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (e0, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0, ()) E1
      (lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) E1 K1))))) m) :
    lkCps sfExprCheckStructuralGenSpec (rt, ePtr, ()) (fun (e0s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0s, ()) E2
      (lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (e0, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0, ()) E2
      (lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) E2 K2))))) m := by
  have hNoMem : ∀ {m1 : Mem 64} {P : Mem 64 → Prop},
      lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (e0, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (rt, e0, ()) E1
        (lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (e1, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) E1 K1))) m1 →
      P m1 →
      lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (e0, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (rt, e0, ()) E1
        (lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (e1, ()) =>
        lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) E1 (fun m' => K1 m' ∧ P m')))) m1 := by
    intro m1 P h hP
    have hMvEq : ∀ {Q1 : Post [i32]},
        lkCheckNoMVarNoFVarSpec (ePtr, ()) m1 Q1 (fun _ _ _ _ => False) →
        lkCheckNoMVarNoFVarSpec (ePtr, ()) m1 (fun r m' => Q1 r m' ∧ m' = m1)
          (fun _ _ _ _ => False) := by
      intro Q1 h0; dsimp only [lkCheckNoMVarNoFVarSpec] at h0 ⊢
      by_cases hb : ePtr = 0#64 ∨ isTaggedScalar ePtr = true
      · rw [ite_eq_left hb] at h0 ⊢; exact ⟨h0, rfl⟩
      rw [ite_eq_right hb] at h0 ⊢; rcases h0 with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
      by_cases h2 : hdr.tag.setWidth 32 = 2#32; · rw [ite_eq_left h2] at hbr ⊢; exact ⟨hbr, rfl⟩
      rw [ite_eq_right h2] at hbr ⊢
      by_cases h11 : (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left h11] at hbr ⊢; exact ⟨hbr, rfl⟩
      rw [ite_eq_right h11] at hbr ⊢
      by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hsz] at hbr ⊢; exact ⟨hbr, rfl⟩
      rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hq, rfl⟩
    have hLbEq : ∀ {ma : Mem 64} {Q1 : Post [i32]},
        lkCheckNoLooseBVarsSpec (ePtr, ()) ma Q1 (fun _ _ _ _ => False) →
        lkCheckNoLooseBVarsSpec (ePtr, ()) ma (fun r m' => Q1 r m' ∧ m' = ma)
          (fun _ _ _ _ => False) := by
      intro ma Q1 h0; dsimp only [lkCheckNoLooseBVarsSpec] at h0 ⊢
      by_cases hb : ePtr = 0#64 ∨ isTaggedScalar ePtr = true
      · rw [ite_eq_left hb] at h0 ⊢; exact ⟨h0, rfl⟩
      rw [ite_eq_right hb] at h0 ⊢; rcases h0 with ⟨hdr, Rh, hm, hbr⟩; refine ⟨hdr, Rh, hm, ?_⟩
      by_cases h1 : hdr.tag.setWidth 32 = 0#32 ∨
          (11#32 : BitVec 32).ult (hdr.tag.setWidth 32) = true
      · rw [ite_eq_left h1] at hbr ⊢; exact ⟨hbr, rfl⟩
      rw [ite_eq_right h1] at hbr ⊢
      by_cases hsz : hdr.csSz.toNat < 16 + hdr.other.toNat * 8
      · rw [ite_eq_left hsz] at hbr ⊢; exact ⟨hbr, rfl⟩
      rw [ite_eq_right hsz] at hbr ⊢; rcases hbr with ⟨d, Rd, hmd, hq⟩; exact ⟨d, Rd, hmd, hq, rfl⟩
    refine lkCheckNoMVarNoFVarSpec_mono_l _ m1 _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (hMvEq h) fun ⟨e0, ⟨⟩⟩ m2 ⟨h1, hm2⟩ => ?_
    subst hm2
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    by_cases he0 : e0 ≠ 0#32
    · rw [ite_eq_left he0] at h1 ⊢; simp only [↓reduceIte] at h1 ⊢; exact h1
    rw [ite_eq_right he0] at h1 ⊢; simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    refine lkCheckNoLooseBVarsSpec_mono_l _ m2 _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (hLbEq h1) fun ⟨e1, ⟨⟩⟩ m3 ⟨h2, hm3⟩ => ?_
    subst hm3
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h2 ⊢
    by_cases he1 : e1 ≠ 0#32
    · rw [ite_eq_left he1] at h2 ⊢; simp only [↓reduceIte] at h2 ⊢; exact h2
    rw [ite_eq_right he1] at h2 ⊢; simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
    exact ⟨h2, hP⟩
  have hStep1 : lkCps sfExprCheckStructuralGenSpec (rt, ePtr, ()) (fun (e0s, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0s, ()) E1
      (lkCps lkCheckNoMVarNoFVarSpec (ePtr, ()) (fun (e0, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e0, ()) E1
      (lkCps lkCheckNoLooseBVarsSpec (ePtr, ()) (fun (e1, ()) =>
      lkExpVoidCps lkExpectOkRcSpec (rt, e1, ()) E1
        (fun m' => K1 m' ∧
          sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv)))))) m := by
    refine sfExprCheckStructuralGenSpec_mono _ m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      (sfZoneEnv_exprStruct_step hEnv hSpec) fun ⟨e0s, ⟨⟩⟩ m1 ⟨h1, hEnv1, _, _⟩ => ?_
    dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h1 ⊢
    by_cases he0s : e0s ≠ 0#32
    · rw [ite_eq_left he0s] at h1 ⊢; simp only [↓reduceIte] at h1 ⊢; exact h1
    rw [ite_eq_right he0s] at h1 ⊢; simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
    exact hNoMem h1 hEnv1
  exact lkExprFlags_cic_walk sfExprCheckStructuralGenSpec_mono hfh
    (sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv) hE hErr
    (fun m1 _ hE1 hMv hLb hLps1 hEx1 _ ⟨hk1, hEnv1⟩ => hCont m1 hEnv1 hE1 hMv hLb hLps1 hEx1 hk1)
    hStep1

private theorem lkCheckNameSpec_eq_mem_up0 {pool env nm : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hup : ∃ R0, (cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (h : lkCheckNameSpec (pool, env, nm, ()) m Q (fun _ _ _ _ => False)) :
    lkCheckNameSpec (pool, env, nm, ()) m (fun r m' => Q r m' ∧ m' = m) (fun _ _ _ _ => False) := by
  dsimp only [lkCheckNameSpec] at h ⊢
  by_cases hb : env = 0#64 ∨ nm = 0#64
  · rw [ite_eq_left hb] at h ⊢; exact ⟨h, rfl⟩
  rw [ite_eq_right hb] at h ⊢
  dsimp only [lkCps, lkEnvContainsSpec, lkEnvFindRawSpec] at h ⊢
  rw [ite_eq_right hb] at h ⊢
  rcases h with ⟨es, cap, up, R1, hm1, hbr⟩
  obtain ⟨R0, hm0⟩ := hup
  have hupEq : up = 0#64 := Option.some.inj
    ((loadVal_cell64 (by fperm hm1 : (cell64 (env + 48#64) up ⋆ _) m)).symm.trans
      (loadVal_cell64 hm0))
  subst hupEq; refine ⟨es, cap, 0#64, R1, hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨sl, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨sl, kns, qnm, Rs, h1, h2, h3, h4, h5, h6, ?_⟩
    cases hm : lkEnvFindSlot sl kns qnm.hash qnm (cap - 1#64) (qnm.hash &&& (cap - 1#64)) cap.toNat
    · rw [hm, ite_eq_left rfl] at h7; rw [ite_eq_left rfl]; exact ⟨h7, rfl⟩
    · rw [hm] at h7; exact ⟨h7, rfl⟩
  · rw [ite_eq_right hloc, ite_eq_left rfl] at hbr ⊢; exact ⟨hbr, rfl⟩

private theorem sfZoneEnv_up0 {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop}
    {ExtFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {m : Mem 64}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv) :
    ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := by
  obtain ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, _, _, hm⟩ := hEnv
  obtain ⟨m123, mF0, hu0, hd0, h123, _⟩ := sep_iff.mp hm
  obtain ⟨m12, mE0, hu0b, hd0b, h12, _⟩ := sep_iff.mp h123
  obtain ⟨mZ, mO0, huZ, hdZ, hZ, _⟩ := sep_iff.mp h12
  obtain ⟨mCF, mS, hu1, hd1, hCF, _⟩ := sep_iff.mp hZ.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨mC, mF, hu2, hd2, _, hF⟩ := sep_iff.mp hCF
  unfold lkEnvFullMem at hF
  obtain ⟨mA48, m56, hu3, hd3, hA48, _⟩ := sep_iff.mp hF
  obtain ⟨mA40, m48, hu4, hd4, _, h48⟩ := sep_iff.mp hA48
  have t1 : (cell64 (envPtr + 48#64) 0#64 ⋆ Eq mA40) mA48 := by
    have t : (Eq mA40 ⋆ cell64 (envPtr + 48#64) 0#64) mA48 :=
      sep_iff.mpr ⟨mA40, m48, hu4, hd4, rfl, h48⟩
    rwa [sep_comm] at t
  have t2 : (cell64 (envPtr + 48#64) 0#64 ⋆ (Eq mA40 ⋆ Eq m56)) mF := by
    have t : ((cell64 (envPtr + 48#64) 0#64 ⋆ Eq mA40) ⋆ Eq m56) mF :=
      sep_iff.mpr ⟨mA48, m56, hu3, hd3, t1, rfl⟩
    rwa [sep_assoc] at t
  have t3 : (cell64 (envPtr + 48#64) 0#64 ⋆ (Eq mC ⋆ (Eq mA40 ⋆ Eq m56))) mCF := by
    have t : (Eq mC ⋆ (cell64 (envPtr + 48#64) 0#64 ⋆ (Eq mA40 ⋆ Eq m56))) mCF :=
      sep_iff.mpr ⟨mC, mF, hu2, hd2, rfl, t2⟩
    rw [← sep_assoc, sep_comm (Eq mC), sep_assoc] at t; exact t
  have t4 : (cell64 (envPtr + 48#64) 0#64 ⋆ ((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS)) mZ := by
    have t : ((cell64 (envPtr + 48#64) 0#64 ⋆ (Eq mC ⋆ (Eq mA40 ⋆ Eq m56))) ⋆ Eq mS) mZ :=
      sep_iff.mpr ⟨mCF, mS, hu1, hd1, t3, rfl⟩
    rwa [sep_assoc] at t
  have t5 : (cell64 (envPtr + 48#64) 0#64 ⋆ (((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS) ⋆ Eq mO0))
      m12 := by
    have t : ((cell64 (envPtr + 48#64) 0#64 ⋆ ((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS)) ⋆ Eq mO0)
        m12 := sep_iff.mpr ⟨mZ, mO0, huZ, hdZ, t4, rfl⟩
    rwa [sep_assoc] at t
  have t6 : (cell64 (envPtr + 48#64) 0#64 ⋆
      ((((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS) ⋆ Eq mO0) ⋆ Eq mE0)) m123 := by
    have t : ((cell64 (envPtr + 48#64) 0#64 ⋆
        (((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS) ⋆ Eq mO0)) ⋆ Eq mE0) m123 :=
      sep_iff.mpr ⟨m12, mE0, hu0b, hd0b, t5, rfl⟩
    rwa [sep_assoc] at t
  have t7 : (cell64 (envPtr + 48#64) 0#64 ⋆
      (((((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS) ⋆ Eq mO0) ⋆ Eq mE0) ⋆ Eq mF0)) m := by
    have t : ((cell64 (envPtr + 48#64) 0#64 ⋆
        ((((Eq mC ⋆ (Eq mA40 ⋆ Eq m56)) ⋆ Eq mS) ⋆ Eq mO0) ⋆ Eq mE0)) ⋆ Eq mF0) m :=
      sep_iff.mpr ⟨m123, mF0, hu0, hd0, t6, rfl⟩
    rwa [sep_assoc] at t
  exact ⟨_, t7⟩

private theorem lkExpVoid_okRc_step {rt : BitVec 64} {rc : BitVec 32} {m : Mem 64}
    {E1 E2 : BitVec 32 → Mem 64 → Prop} {K1 K2 : Mem 64 → Prop}
    (hErr : ∀ e, e ≠ 0#32 → E1 e m → E2 e m) (hOk : rc = 0#32 → K1 m → K2 m)
    (h : lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) E1 K1 m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) E2 K2 m := by
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps] at h ⊢
  by_cases hne : rc ≠ 0#32
  · rw [ite_eq_left hne] at h ⊢; rw [ite_eq_left rfl] at h ⊢; exact hErr rc hne h
  · rw [ite_eq_right hne] at h ⊢
    rw [ite_eq_right (by decide : ¬ (true : Bool) = false)] at h ⊢
    exact hOk (Classical.not_not.mp hne) h

private theorem sfExpValTcCall_unwrap {Ψ : CodeSpecEnv} {slotOff : BitVec 64} {nullErr : BitVec 32}
    {rt ops env a b : BitVec 64} {saf : BitVec 32} {m : Mem 64}
    {E1 E2 : BitVec 32 → Mem 64 → Prop} {K1 K2 : BitVec 64 → Mem 64 → Prop}
    (hΨm : CodeSpecMono Ψ)
    (hStep : ∀ fnPtr tcCtx oldE R1,
      (cell64 (ops + slotOff) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
        cell (t := i32) (ops + 48#64) oldE ⋆ R1) m →
      (∀ mw, (cell64 (ops + slotOff) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
        cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i64]
          (tcCtx, env, saf, a, b, ops + 48#64, ()) mw
          (fun (raw, ()) m1 =>
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 ∨ raw = 0#64 then
                let ec := if err ≠ 0#32 then err else nullErr
                if raw ≠ 0#64 then lkCps sfDecRealSpec (rt, raw, ()) (fun _ m2 => E1 ec m2) m1
                else E1 ec m1
              else K1 raw m1) (fun _ _ _ _ => False)) →
      ∃ fnPtr' tcCtx' oldE' R1',
        (cell64 (ops + slotOff) fnPtr' ⋆ cell64 (ops + 40#64) tcCtx' ⋆
          cell (t := i32) (ops + 48#64) oldE' ⋆ R1') m ∧
        ∀ mw, (cell64 (ops + slotOff) fnPtr' ⋆ cell64 (ops + 40#64) tcCtx' ⋆
          cell (t := i32) (ops + 48#64) 0#32 ⋆ R1') mw →
          Ψ fnPtr' [i64, i64, i32, i64, i64, i64] [i64]
            (tcCtx', env, saf, a, b, ops + 48#64, ()) mw
            (fun (raw, ()) m1 =>
              ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
                (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
                if err ≠ 0#32 ∨ raw = 0#64 then
                  let ec := if err ≠ 0#32 then err else nullErr
                  if raw ≠ 0#64 then lkCps sfDecRealSpec (rt, raw, ()) (fun _ m2 => E2 ec m2) m1
                  else E2 ec m1
                else K2 raw m1) (fun _ _ _ _ => False))
    (h : lkExpValCps (sfTcExprCallRealSpec Ψ slotOff nullErr) (rt, ops, env, saf, a, b, ())
      E1 K1 m) :
    lkExpValCps (sfTcExprCallRealSpec Ψ slotOff nullErr) (rt, ops, env, saf, a, b, ())
      E2 K2 m := by
  dsimp only [lkExpValCps] at h ⊢
  replace h := qCps_to_spec_l h
  refine spec_to_qCps_l ?_
  dsimp only [sfTcExprCallRealSpec] at h ⊢
  rcases h with ⟨fnPtr, tcCtx, oldE, R1, hm1, hk1⟩
  have hk1' : ∀ mw, (cell64 (ops + slotOff) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
      cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
      Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i64]
        (tcCtx, env, saf, a, b, ops + 48#64, ()) mw
        (fun (raw, ()) m1 =>
          ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
            (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
            if err ≠ 0#32 ∨ raw = 0#64 then
              let ec := if err ≠ 0#32 then err else nullErr
              if raw ≠ 0#64 then lkCps sfDecRealSpec (rt, raw, ()) (fun _ m2 => E1 ec m2) m1
              else E1 ec m1
            else K1 raw m1) (fun _ _ _ _ => False) := fun mw hmw =>
    hΨm _ _ _ _ _ _ _ (hk1 mw hmw) fun ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩ => by
      refine ⟨err, R2, hm2, ?_⟩
      by_cases hb : err ≠ 0#32 ∨ raw = 0#64
      · rw [ite_eq_left hb] at hbr ⊢
        by_cases hr : raw ≠ 0#64
        · rw [ite_eq_left hr] at hbr ⊢
          exact lkCps_mono sfDecRealSpec_mono hbr fun _ m2 hq => by
            rw [ite_eq_left rfl] at hq; exact hq
        · rw [ite_eq_right hr] at hbr ⊢; rw [ite_eq_left rfl] at hbr; exact hbr
      · rw [ite_eq_right hb] at hbr ⊢
        rw [ite_eq_right (by decide : ¬ (true : Bool) = false)] at hbr; exact hbr
  obtain ⟨fnPtr', tcCtx', oldE', R1', hm1', hk2⟩ := hStep fnPtr tcCtx oldE R1 hm1 hk1'
  refine ⟨fnPtr', tcCtx', oldE', R1', hm1', fun mw hmw =>
    hΨm _ _ _ _ _ _ _ (hk2 mw hmw) fun ⟨raw, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩ => ?_⟩
  refine ⟨err, R2, hm2, ?_⟩
  by_cases hb : err ≠ 0#32 ∨ raw = 0#64
  · rw [ite_eq_left hb] at hbr ⊢
    by_cases hr : raw ≠ 0#64
    · rw [ite_eq_left hr] at hbr ⊢
      exact lkCps_mono sfDecRealSpec_mono hbr fun _ m2 hq => by rw [ite_eq_left rfl]; exact hq
    · rw [ite_eq_right hr] at hbr ⊢; rw [ite_eq_left rfl]; exact hbr
  · rw [ite_eq_right hb] at hbr ⊢
    rw [ite_eq_right (by decide : ¬ (true : Bool) = false)]; exact hbr

private theorem sfExpBoolDefEq_unwrap {Ψ : CodeSpecEnv}
    {rt ops env t s : BitVec 64} {saf : BitVec 32} {m : Mem 64}
    {E1 E2 : BitVec 32 → Mem 64 → Prop} {K1 K2 : Bool → Mem 64 → Prop}
    (hΨm : CodeSpecMono Ψ)
    (hStep : ∀ fnPtr tcCtx oldE R1,
      (cell64 (ops + 24#64) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
        cell (t := i32) (ops + 48#64) oldE ⋆ R1) m →
      (∀ mw, (cell64 (ops + 24#64) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
        cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
        Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i32]
          (tcCtx, env, saf, t, s, ops + 48#64, ()) mw
          (fun (r, ()) m1 =>
            ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
              (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
              if err ≠ 0#32 then E1 err m1 else K1 (decide (r ≠ 0#32)) m1)
          (fun _ _ _ _ => False)) →
      ∃ fnPtr' tcCtx' oldE' R1',
        (cell64 (ops + 24#64) fnPtr' ⋆ cell64 (ops + 40#64) tcCtx' ⋆
          cell (t := i32) (ops + 48#64) oldE' ⋆ R1') m ∧
        ∀ mw, (cell64 (ops + 24#64) fnPtr' ⋆ cell64 (ops + 40#64) tcCtx' ⋆
          cell (t := i32) (ops + 48#64) 0#32 ⋆ R1') mw →
          Ψ fnPtr' [i64, i64, i32, i64, i64, i64] [i32]
            (tcCtx', env, saf, t, s, ops + 48#64, ()) mw
            (fun (r, ()) m1 =>
              ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
                (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
                if err ≠ 0#32 then E2 err m1 else K2 (decide (r ≠ 0#32)) m1)
            (fun _ _ _ _ => False))
    (h : lkExpBoolCps (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ) (rt, ops, env, saf, t, s, ()) E1 K1 m) :
    lkExpBoolCps (Env.AddDeclProofs.lkTcIsDefEqSpec Ψ) (rt, ops, env, saf, t, s, ()) E2 K2 m := by
  dsimp only [lkExpBoolCps, Env.AddDeclProofs.lkTcIsDefEqSpec, lkCps] at h ⊢
  rcases h with ⟨fnPtr, tcCtx, oldE, R1, hm1, hk1⟩
  have hk1' : ∀ mw, (cell64 (ops + 24#64) fnPtr ⋆ cell64 (ops + 40#64) tcCtx ⋆
      cell (t := i32) (ops + 48#64) 0#32 ⋆ R1) mw →
      Ψ fnPtr [i64, i64, i32, i64, i64, i64] [i32]
        (tcCtx, env, saf, t, s, ops + 48#64, ()) mw
        (fun (r, ()) m1 =>
          ∃ (err : BitVec 32) (R2 : Mem 64 → Prop),
            (cell (t := i32) (ops + 48#64) err ⋆ R2) m1 ∧
            if err ≠ 0#32 then E1 err m1 else K1 (decide (r ≠ 0#32)) m1)
        (fun _ _ _ _ => False) := fun mw hmw =>
    hΨm _ _ _ _ _ _ _ (hk1 mw hmw) fun ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩ => by
      refine ⟨err, R2, hm2, ?_⟩
      by_cases he : err ≠ 0#32
      · rw [ite_eq_left he] at hbr ⊢; rw [ite_eq_left rfl] at hbr; exact hbr
      · rw [ite_eq_right he] at hbr ⊢
        rw [ite_eq_right (by decide : ¬ (true : Bool) = false)] at hbr; exact hbr
  obtain ⟨fnPtr', tcCtx', oldE', R1', hm1', hk2⟩ := hStep fnPtr tcCtx oldE R1 hm1 hk1'
  refine ⟨fnPtr', tcCtx', oldE', R1', hm1', fun mw hmw =>
    hΨm _ _ _ _ _ _ _ (hk2 mw hmw) fun ⟨r, ⟨⟩⟩ m1 ⟨err, R2, hm2, hbr⟩ => ?_⟩
  refine ⟨err, R2, hm2, ?_⟩
  by_cases he : err ≠ 0#32
  · rw [ite_eq_left he] at hbr ⊢; rw [ite_eq_left rfl]; exact hbr
  · rw [ite_eq_right he] at hbr ⊢
    rw [ite_eq_right (by decide : ¬ (true : Bool) = false)]; exact hbr

private theorem sfOpsDenZone_dec_cps (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {addrs : LkTcCallbackAddrs} {opsPtr envPtr o : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {rest : List (BitVec 64)}
    {m : Mem 64} {Q : Post [i32]}
    (hOwn : sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv (o :: rest))
    (hDec : lkCps sfDecRealSpec (rt, o, ()) Q m) :
    lkCps sfDecRealSpec (rt, o, ())
      (fun r m' => Q r m' ∧
        sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv rest) m :=
  spec_to_qCps_l (sfOpsDenZone_dec_preserves_env hnd hOwn (qCps_to_spec_l hDec))

private theorem sfOpsDen_cvalHeapFaithful_struct
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hCVal0 : cv.Realizes H0 LkPersistMap.empty cvalPtr)
    (hReachCv : HeapReach H0 Roots cvalPtr) :
    CValHeapFaithful
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) env lkenv cv.levelParams false)
      addrs sfExprCheckStructuralGenSpec rt pool envPtr cvalPtr opsPtr env lkenv cv :=
  sfCVal_convert_struct_l
    (sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
      (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty)
      (pool := pool) (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
      sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hCVal0 hReachCv)

public section

/-- Direct real-`sfDecRealSpec` soundness of `lean__check_constant_val` on
`sfOpsLkHeapDenFramedZone` (`0` `ExtraLivePinSafe`!) -/
theorem sfLeanCheckConstantValRealSpec_castB_sound_zone
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rt pool envPtr cvalPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs} {Ψ : CodeSpecEnv}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal} (okVal : List Nat → Prop)
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hCVal0 : cv.Realizes H0 LkPersistMap.empty cvalPtr)
    (hReachCv : HeapReach H0 Roots cvalPtr)
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsPtr H0 Roots ExtFrame kept env lkenv cv.levelParams)
      addrs Ψ lkenv envPtr)
    (hLvlB : ∀ us, us.length = cv.levelParams.length → okVal us →
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) cv.type)
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hSpec : sfLeanCheckConstantValRealSpec Ψ lkCheckNameSpec
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfLeanCheckConstantValRealSpec Ψ lkCheckNameSpec
      (rt, pool, envPtr, cvalPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true →
          lkenv.find? cv.name = none ∧ cv.levelParams.Nodup ∧ lkExprLC cv.type ∧
          sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv ∧
          ∃ (ty' : VExpr) (u : VLevel),
            TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
            ty'.WF cv.levelParams.length 0 ∧
            ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = cv.levelParams.length → okVal us →
              u.eval (fun i => us.getD i 0) ≤ 8 ∧
              HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
                (fun i => us.getD i 0) [] ty' (.sort u)))
      (fun _ _ _ _ => False) := by
  have hfh := sfOpsDen_cvalHeapFaithful_struct (pool := pool) (envPtr := envPtr) (addrs := addrs)
    (env := env) (lkenv := lkenv) hKmF hOpsAl hCVal0 hReachCv
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → lkenv.find? cv.name = none ∧ cv.levelParams.Nodup ∧ lkExprLC cv.type ∧
      sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv ∧
      ∃ (ty' : VExpr) (u : VLevel),
        TrExprS env lkenv cv.levelParams .empty cv.type ty' ∧
        ty'.WF cv.levelParams.length 0 ∧
        ty'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = cv.levelParams.length → okVal us →
          u.eval (fun i => us.getD i 0) ≤ 8 ∧
          HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
            (fun i => us.getD i 0) [] ty' (.sort u))
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [sfLeanCheckConstantValRealSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, esFn, R0, hm0, hbr⟩; refine ⟨chkFn, esFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ esFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  rcases hbr with ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, hChkNm⟩
  have hEnvWf := sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv
  have hFields := hfh.cval_fields hEnvWf hmn0 hml0 hmt0
  refine ⟨nmP, Rn0, hmn0, lpsP, Rl0, hml0, tyP, Rt0, hmt0, ?_⟩
  have hChkN := lkCheckNameSpec_eq_mem_up0 (sfZoneEnv_up0 hEnv)
    (hfh.check_name_faithful hEnvWf hFields.1 hChkNm)
  refine lkCheckNameSpec_mono_cic _ m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hChkN
    fun ⟨e1, ⟨⟩⟩ m1 ⟨⟨h1, hFresh1⟩, hm1Eq⟩ => ?_
  subst hm1Eq
  refine lkExpVoid_okRc_step (fun e he hq => hErr he m1 hq) (fun he10 h1 => ?_) h1
  have hFresh := (hFresh1 he10).1
  replace h1 := qCps_to_spec_l h1
  refine spec_to_qCps_l ?_
  dsimp only [lkCheckDupUnivParamsSpec] at h1 ⊢
  by_cases hl0 : lpsP = 0#64
  · rw [ite_eq_left hl0] at h1 ⊢
    exact lkExpVoid_okRc_step (fun e he hq => hErr he m1 hq) (fun h => absurd h (by decide)) h1
  rw [ite_eq_right hl0] at h1 ⊢
  rcases h1 with ⟨xs, hxs, h2⟩; refine ⟨xs, hxs, ?_⟩
  have hxsEq : xs = cv.levelParams := hfh.check_dup_faithful hFields.2.1 hxs; subst hxsEq
  by_cases hnd : cv.levelParams.Nodup
  · rw [ite_eq_left hnd] at h2 ⊢
    refine lkExpVoid_okRc_step (fun e he hq => hErr he m1 hq) (fun _ h2 => ?_) h2
    refine sfExprFlags_cic_walk_zone hfh hEnv
      hFields.2.2 (fun e m' he hq => hErr he m' hq)
      (fun m2 hEnv2 hTy2 hMvPure hLbPure hLps2Fn _ h5 => ?_) h2
    have hLps2 := hLps2Fn lpsP cv.levelParams hFields.2.1
    refine sfExpValTcCall_unwrap htc.codeSpec_mono (fun fn1 tc1 oe1 R1 hm1 hk1 => ?_) h5
    have hEnv2Wf := sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv2
    obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2Wf hm1
    have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
    obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm1)
    refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
      fun mw1 hmw1 => ?_⟩
    obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
    obtain ⟨hEnvW1, hOwnW1, hExprW1, _, hLpsW1⟩ := sfZoneEnv_errZero_stable hEnv2 hmO1 hmw1O
    have hCall1 := htc.check_cast hEnvW1 (hOwnW1 [] (sfOpsDenEnvFramedZone_own_nil hEnv2))
      (hLpsW1 lpsP cv.levelParams hLps2) (hExprW1 tyP cv.type hTy2) hnd hMvPure hLbPure hLvlB
      (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
      fun ⟨raw1, ⟨⟩⟩ m3 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
    refine ⟨err1, R2, hm2, ?_⟩
    by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
    · rw [ite_eq_left hb1] at hbr1 ⊢
      have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
        by_cases h1e : err1 ≠ 0#32; · rwa [ite_eq_left h1e]
        · rw [ite_eq_right h1e]; decide
      by_cases hr1 : raw1 ≠ 0#64
      · rw [ite_eq_left hr1] at hbr1 ⊢
        exact lkCps_mono sfDecRealSpec_mono hbr1 fun _ m4 hq4 => hErr hec1 m4 hq4
      · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m3 hbr1
    rw [ite_eq_right hb1] at hbr1 ⊢
    have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
    have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
    subst he10'
    obtain ⟨ty', sortE', htrTy, hDenSort, hTyWf, _, hTyUses, _, hHasSort,
      hEnv3, hOwn3, hExpr3Fn, _⟩ := hS1 ⟨R2, hm2⟩ hr1ne
    have hTy3 := hExpr3Fn tyP cv.type (hExprW1 tyP cv.type hTy2)
    refine sfExpValTcCall_unwrap htc.codeSpec_mono (fun fn2 tc2 oe2 R3 hm3 hk2 => ?_) hbr1
    have hEnv3Wf := sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv3
    obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv3Wf hm3
    have rflFn2 : fn2 = addrs.ensureSortFn := hfn2s.2.1 rfl; subst rflFn2
    obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
      (by simpa only [sep_assoc] using hm3)
    refine ⟨addrs.ensureSortFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
      fun mw2 hmw2 => ?_⟩
    obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
    obtain ⟨hEnvW2, hOwnW2, hExprW2, hVExprW2, _⟩ := sfZoneEnv_errZero_stable hEnv3 hmO3 hmw2O
    have hCall2 := htc.ensure_sort_cast hEnvW2 (hOwnW2 [raw1] hOwn3)
      (hVExprW2 raw1 sortE' hDenSort) (hExprW2 tyP cv.type hTy3) htrTy hHasSort
      (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
    refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
      fun ⟨raw2, ⟨⟩⟩ m4 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
    refine ⟨err2, R4, hm4, ?_⟩
    by_cases hb2 : err2 ≠ 0#32 ∨ raw2 = 0#64
    · rw [ite_eq_left hb2] at hbr2 ⊢
      have hec2 : (if err2 ≠ 0#32 then err2 else 7#32) ≠ 0#32 := by
        by_cases h2e : err2 ≠ 0#32; · rwa [ite_eq_left h2e]
        · rw [ite_eq_right h2e]; decide
      by_cases hr2 : raw2 ≠ 0#64
      · rw [ite_eq_left hr2] at hbr2 ⊢
        exact lkCps_mono sfDecRealSpec_mono hbr2 fun _ _ h5' =>
          lkCps_mono sfDecRealSpec_mono h5' fun _ m6 hq6 => hErr hec2 m6 hq6
      · rw [ite_eq_right hr2] at hbr2 ⊢
        exact lkCps_mono sfDecRealSpec_mono hbr2 fun _ m5 hq5 => hErr hec2 m5 hq5
    rw [ite_eq_right hb2] at hbr2 ⊢
    have he20' : err2 = 0#32 := Classical.not_not.mp fun hx => hb2 (Or.inl hx)
    have hr2ne : raw2 ≠ 0#64 := fun hx => hb2 (Or.inr hx)
    subst he20'
    obtain ⟨u', _, hHasSortU, _, hEnv4, hOwn4, _, _⟩ := hS2 ⟨R4, hm4⟩ hr2ne
    refine lkCps_mono sfDecRealSpec_mono (sfOpsDenZone_dec_cps hndRt hOwn4 hbr2)
      fun _ m5 ⟨h5', hOwn5⟩ => ?_
    exact lkCps_mono sfDecRealSpec_mono (sfOpsDenZone_dec_cps hndRt hOwn5 h5')
      fun _ m6 ⟨hq6, hOwn6⟩ =>
        ⟨hq6, (fun h => by cases h), fun _ =>
          ⟨hFresh, hnd, lkExprLC_of_checkNoLooseBVarsPure hLbPure,
           sfOpsDenOwnFramedZone_to_denEnv hOwn6,
           ty', u', htrTy, hTyWf, hTyUses, hHasSortU⟩⟩
  · rw [ite_eq_right hnd] at h2 ⊢
    exact lkExpVoid_okRc_step (fun e he hq => hErr he m1 hq) (fun h => absurd h (by decide)) h2

/-- Direct real-`sfDecRealSpec` soundness of `lean__check_val_has_type` on
`sfOpsLkHeapDenFramedZone` (`0` `ExtraLivePinSafe`!) -/
theorem sfLeanCheckValHasTypeRealSpec_castB_sound_zone
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rt pool envPtr cvalPtr valPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {Ψ : CodeSpecEnv} {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal} {valE : LkExpr}
    {ty' : VExpr} {u : VLevel} (okVal : List Nat → Prop)
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hOpsAl : opsPtr.toNat % 8 = 0)
    (hCVal0 : cv.Realizes H0 LkPersistMap.empty cvalPtr)
    (hReachCv : HeapReach H0 Roots cvalPtr)
    (htc : TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
      (sfOpsLkHeapDenFramedZone rt addrs opsPtr H0 Roots ExtFrame kept env lkenv cv.levelParams)
      addrs Ψ lkenv envPtr)
    (hnd : cv.levelParams.Nodup)
    (htrTy : TrExprS env lkenv cv.levelParams .empty cv.type ty')
    (hTySort : ∀ us, us.length = cv.levelParams.length → okVal us →
      u.eval (fun i => us.getD i 0) ≤ 8 ∧
      HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
        (fun i => us.getD i 0) [] ty' (.sort u))
    (hValLvlB : ∀ us, us.length = cv.levelParams.length → okVal us →
      LkExprLevelsBound (fun k => k ≤ 8) bud env cv.levelParams (fun i => us.getD i 0) valE)
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hVal : ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H valPtr valE)
    (hSpec : sfLeanCheckValHasTypeRealSpec Ψ
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    sfLeanCheckValHasTypeRealSpec Ψ
      (rt, envPtr, cvalPtr, valPtr, 1#32, opsPtr, ()) m
      (fun (ok, err, ()) m' =>
        Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true →
          sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv ∧
          ∃ val' : VExpr,
            TrExprS env lkenv cv.levelParams .empty valE val' ∧
            val'.WF cv.levelParams.length 0 ∧
            val'.hasConst (fun n => (env.constants n).isNone) = false ∧
            ∀ us, us.length = cv.levelParams.length → okVal us →
              HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
                (fun i => us.getD i 0) [] val' ty'))
      (fun _ _ _ _ => False) := by
  have hfh := sfOpsDen_cvalHeapFaithful_struct (pool := pool) (envPtr := envPtr) (addrs := addrs)
    (env := env) (lkenv := lkenv) hKmF hOpsAl hCVal0 hReachCv
  let Q' : Post [.bool, i32] := fun (ok, err, ()) m' =>
    Q (ok, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
    (ok = true → sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m' envPtr lkenv ∧
      ∃ val' : VExpr, TrExprS env lkenv cv.levelParams .empty valE val' ∧
        val'.WF cv.levelParams.length 0 ∧
        val'.hasConst (fun n => (env.constants n).isNone) = false ∧
        ∀ us, us.length = cv.levelParams.length → okVal us →
          HasTypeCastB (fun k => k ≤ 8) bud env oc cv.levelParams.length
            (fun i => us.getD i 0) [] val' ty')
  have hErr : ∀ {e : BitVec 32}, e ≠ 0#32 → ∀ m', Q (false, e, ()) m' → Q' (false, e, ()) m' :=
    fun he _ hq => ⟨hq, fun _ => he, fun h => by cases h⟩
  dsimp only [sfLeanCheckValHasTypeRealSpec] at hSpec ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64 ∨ cvalPtr = 0#64 ∨ isTaggedScalar cvalPtr = true
  · rw [ite_eq_left h0] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right h0] at hSpec ⊢
  by_cases hops : opsPtr = 0#64
  · rw [ite_eq_left hops] at hSpec ⊢; exact hErr (by decide) m hSpec
  rw [ite_eq_right hops] at hSpec ⊢
  rcases hSpec with ⟨chkFn, deqFn, R0, hm0, hbr⟩; refine ⟨chkFn, deqFn, R0, hm0, ?_⟩
  by_cases hfn : chkFn = 0#64 ∨ deqFn = 0#64
  · rw [ite_eq_left hfn] at hbr ⊢; exact hErr (by decide) m hbr
  rw [ite_eq_right hfn] at hbr ⊢
  refine sfExprFlags_cic_walk_zone hfh hEnv hVal
    (fun e m' he hq => hErr he m' hq)
    (fun m1 hEnv1 hVal1 hMvPure hLbPure _ _ ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, h4⟩ => ?_) hbr
  have hEnv1Wf := sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv1
  obtain ⟨hLps1, hTy1⟩ := hfh.cval_lps_ty hEnv1Wf hml1 hmt1
  refine ⟨lpsP, Rl1, hml1, tyP, Rt1, hmt1, ?_⟩
  refine sfExpValTcCall_unwrap htc.codeSpec_mono (fun fn1 tc1 oe1 R1 hm1 hk1 => ?_) h4
  obtain ⟨hfn1s, rfl⟩ := ops_slot_fn_ctx hfh hEnv1Wf hm1
  have rflFn1 : fn1 = addrs.checkFn := hfn1s.1 rfl; subst rflFn1
  obtain ⟨mR1, mO1, hm1T, hmO1, hFrame1⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm1)
  refine ⟨addrs.checkFn, addrs.tcCtx, oe1, Eq mR1, by simpa only [sep_assoc] using hm1T,
    fun mw1 hmw1 => ?_⟩
  obtain ⟨hmw1R, hmw1O⟩ := hFrame1 mw1 (by simpa only [sep_assoc] using hmw1)
  obtain ⟨hEnvW1, hOwnW1, hExprW1, _, hLpsW1⟩ := sfZoneEnv_errZero_stable hEnv1 hmO1 hmw1O
  have hCall1 := htc.check_cast hEnvW1 (hOwnW1 [] (sfOpsDenEnvFramedZone_own_nil hEnv1))
    (hLpsW1 lpsP cv.levelParams hLps1) (hExprW1 valPtr valE hVal1) hnd hMvPure hLbPure hValLvlB
    (hk1 mw1 (by simpa only [sep_assoc] using hmw1R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall1
    fun ⟨raw1, ⟨⟩⟩ m2 ⟨⟨err1, R2, hm2, hbr1⟩, hS1⟩ => ?_
  refine ⟨err1, R2, hm2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ raw1 = 0#64
  · rw [ite_eq_left hb1] at hbr1 ⊢
    have hec1 : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases h1e : err1 ≠ 0#32; · rwa [ite_eq_left h1e]
      · rw [ite_eq_right h1e]; decide
    by_cases hr1 : raw1 ≠ 0#64
    · rw [ite_eq_left hr1] at hbr1 ⊢
      exact lkCps_mono sfDecRealSpec_mono hbr1 fun _ m3 hq3 => hErr hec1 m3 hq3
    · rw [ite_eq_right hr1] at hbr1 ⊢; exact hErr hec1 m2 hbr1
  rw [ite_eq_right hb1] at hbr1 ⊢
  have he10' : err1 = 0#32 := Classical.not_not.mp fun hx => hb1 (Or.inl hx)
  have hr1ne : raw1 ≠ 0#64 := fun hx => hb1 (Or.inr hx)
  subst he10'
  obtain ⟨val', valTy', htrVal, hDenValTy, hValWf, _, hValUses, _, hHasValTyB,
    hEnv2, hOwn2, hExpr2Fn, _⟩ := hS1 ⟨R2, hm2⟩ hr1ne
  have hTy2 := hExpr2Fn tyP cv.type (hExprW1 tyP cv.type hTy1)
  have hEnv2Wf := sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv2
  have hDenTy2 := hfh.ty_denV hEnv2Wf hTy2 htrTy
  refine sfExpBoolDefEq_unwrap htc.codeSpec_mono (fun fn2 tc2 oe2 R3 hm3 hk2 => ?_) hbr1
  obtain ⟨hfn2s, rfl⟩ := ops_slot_fn_ctx hfh hEnv2Wf hm3
  have rflFn2 : fn2 = addrs.isDefEqFn := hfn2s.2.2.2.1 rfl; subst rflFn2
  obtain ⟨mR3, mO3, hm3T, hmO3, hFrame3⟩ := sep_err_zero_frame (sep_cell64_pair_sing _ _ _ _)
    (by simpa only [sep_assoc] using hm3)
  refine ⟨addrs.isDefEqFn, addrs.tcCtx, oe2, Eq mR3, by simpa only [sep_assoc] using hm3T,
    fun mw2 hmw2 => ?_⟩
  obtain ⟨hmw2R, hmw2O⟩ := hFrame3 mw2 (by simpa only [sep_assoc] using hmw2)
  obtain ⟨hEnvW2, hOwnW2, _, hVExprW2, _⟩ := sfZoneEnv_errZero_stable hEnv2 hmO3 hmw2O
  have hCall2 := htc.is_def_eq_cast hEnvW2 (hOwnW2 [raw1] hOwn2)
    (hVExprW2 raw1 valTy' hDenValTy) (hVExprW2 tyP ty' hDenTy2)
    hHasValTyB hTySort (hk2 mw2 (by simpa only [sep_assoc] using hmw2R))
  refine htc.codeSpec_mono _ _ _ _ _ _ _ hCall2
    fun ⟨r2, ⟨⟩⟩ m3 ⟨⟨err2, R4, hm4, hbr2⟩, hS2⟩ => ?_
  refine ⟨err2, R4, hm4, ?_⟩
  by_cases he2 : err2 ≠ 0#32
  · rw [ite_eq_left he2] at hbr2 ⊢
    exact lkCps_mono sfDecRealSpec_mono hbr2 fun _ m4 hq4 => hErr he2 m4 hq4
  rw [ite_eq_right he2] at hbr2 ⊢
  have he20 : err2 = 0#32 := Classical.not_not.mp he2; subst he20
  by_cases hr2 : r2 = 0#32
  · subst hr2
    exact lkCps_mono sfDecRealSpec_mono hbr2 fun _ m4 hq4 => by
      rw [ite_eq_left (by decide)] at hq4 ⊢; exact hErr (by decide) m4 hq4
  obtain ⟨hDefEq, hEnv3, hOwn3, _⟩ := hS2 ⟨R4, hm4⟩ hr2
  refine lkCps_mono sfDecRealSpec_mono (sfOpsDenZone_dec_cps hndRt hOwn3 hbr2)
    fun _ m4 ⟨hq4, hOwn4⟩ => by
      rw [ite_eq_right (by simp [hr2])] at hq4 ⊢
      exact ⟨hq4, (fun h => by cases h), fun _ =>
        ⟨sfOpsDenOwnFramedZone_to_denEnv hOwn4, val', htrVal, hValWf, hValUses, fun us hl hok =>
          let ⟨_, huB, hdeqB⟩ := hDefEq us hl hok
          .defeq huB hdeqB (hHasValTyB us hl hok).1⟩⟩

/-- Direct `0`-upstream `sfEnvStoreConst0Spec` walker on `sfOpsDenEnvFramedZone`, yielding
`sfOpsDenEnvFramedWf ... false` (`0` `ExtraLivePinSafe`!) and `lkenv.addConst ci = some lkenv'`. -/
theorem sfEnvStoreConst0_walk_zone
    {rt pool envPtr declPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {lkenv : LkEnv} {ci : LkConstInfo}
    {m : Mem 64} {Q1 Q2 : Post [.bool, i32]}
    (hKmF : KeepMetaOnFrame rt ExtFrame (SfScratchOwned (sfScratchOwn rt) kept))
    (hCi0 : LiveCInfoIn H0 declPtr ci) (hRootDecl : Roots declPtr)
    (hEnv : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hFresh : lkenv.find? ci.name = none)
    (hErr : ∀ e m', e ≠ 0#32 → Q1 (false, e, ()) m' → Q2 (false, e, ()) m')
    (hOk : ∀ lkenv' m',
      sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
        (SfScratchOwned (sfScratchOwn rt) kept) false m' envPtr lkenv' →
      lkenv.addConst ci = some lkenv' → Q1 (true, 0#32, ()) m' → Q2 (true, 0#32, ()) m')
    (hSpec : sfEnvStoreConst0Spec (rt, pool, envPtr, declPtr, 1#32, ()) m Q1
      (fun _ _ _ _ => False)) :
    sfEnvStoreConstLocalSpec (rt, pool, envPtr, declPtr, 1#32, ()) m Q2
      (fun _ _ _ _ => False) := by
  have hAddF := @sfOpsDen_addConstFaithful rt pool envPtr declPtr opsPtr addrs H0 Roots ExtFrame
    (SfScratchOwned (sfScratchOwn rt) kept) Spec.VEnv.empty lkenv lkenv [] ci hKmF hCi0 hRootDecl
  have hUpdF := @sfOpsDen_cleanUpdFaithful sfRealC0AddDeclCoreExtEnvGen
    (fun _ => fun _ _ _ _ _ _ _ => False) RoState.empty rt pool envPtr declPtr opsPtr addrs H0
    Roots ExtFrame (SfScratchOwned (sfScratchOwn rt) kept) Spec.VEnv.empty lkenv []
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF ⟨ci, hCi0⟩ hRootDecl
  dsimp only [sfEnvStoreConst0Spec, sfEnvStoreConstLocalSpec, lkEnvStoreConstSpec, lkCps] at hSpec ⊢
  rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)] at hSpec ⊢
  rcases hSpec with ⟨hrt, henv, hup, hIns⟩
  have hRehM : SpecMono lkEnvRehashSpec := by
    rintro ⟨mh, env, nc, ⟨⟩⟩ mx Q1 Q2 _ _ ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
    refine ⟨oe, oc, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
    by_cases hbad : nc = 0#64 ∨ (nc &&& (nc - 1#64)) ≠ 0#64 ∨
        0x04000000 < nc.toNat ∨ nc.toNat ≤ len.toNat
    · rw [ite_eq_left hbad] at hbr ⊢; exact ⟨hbr.1, hi _ _ hbr.2⟩
    · rw [ite_eq_right hbad] at hbr ⊢
      rcases hbr with ⟨regs, live, oldSlots, oldAlloc, hOk, hm, hOom, hPost⟩
      exact ⟨regs, live, oldSlots, oldAlloc, hOk, hm,
        fun m1 hoom hm1 => hi _ _ (hOom m1 hoom hm1),
        fun ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1 =>
          hi _ _ (hPost ne regs' na m1 h1 h2 h3 h4 h5 h6 h7 hm1)⟩
  have hInsToLoc : ∀ {Q' : Post [i32]},
      lkEnvInsertCoreSpec (rt, pool, envPtr, declPtr, 0#32, ()) m Q' (fun _ _ _ _ => False) →
      lkSfEnvInsertCoreLocalSpec (rt, pool, envPtr, declPtr, 0#32, ()) m Q'
        (fun _ _ _ _ => False) := by
    intro Q' h
    have hWrap : ∀ (e c n h0 : BitVec 64) es cap len tm qi tl ver up ug sl R mx P,
        lkEnvInsertSlotWrap e c n h0 0#32 es cap len tm qi tl ver up ug sl R mx P →
        lkSfEnvInsertSlotWrap e c n h0 0#32 mx P := by
      intro e c n h0 es cap len tm qi tl ver up ug sl R mx P hw
      dsimp only [lkEnvInsertSlotWrap, lkSfEnvInsertSlotWrap] at hw ⊢
      rw [ite_eq_left rfl] at hw ⊢; exact ⟨es, cap, len, tm, qi, tl, ver, up, ug, sl, R, hw⟩
    have hAfter : ∀ (r e c n h0 : BitVec 64) es cap len tm qi tl ver ug sl R mx P,
        lkEnvInsertAfterLocalSpec r e c n h0 0#32 es cap len tm qi tl ver 0#64 ug sl R mx P →
        lkSfEnvInsertAfterLocalSpec r e c n h0 0#32 cap len tm mx P := by
      intro r e c n h0 es cap len tm qi tl ver ug sl R mx P ha
      dsimp only [lkEnvInsertAfterLocalSpec, lkEnvInsertAfterUpSpec,
        lkSfEnvInsertAfterLocalSpec] at ha ⊢
      rw [ite_eq_right (fun hx => hx.2 rfl)] at ha
      by_cases hc : cap = 0#64
      · rw [ite_eq_left hc] at ha ⊢
        refine lkCps_mono hRehM ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
        dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
        rw [ite_eq_right ho] at h2 ⊢
        rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
        exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
      · rw [ite_eq_right hc] at ha ⊢
        by_cases hg : (cap * 3#64).ult ((len + tm + 1#64) * 4#64) = true
        · rw [ite_eq_left hg] at ha ⊢
          refine lkCps_mono hRehM ha fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
          dsimp only at h2 ⊢; by_cases ho : ok = 0#64; · rw [ite_eq_left ho] at h2 ⊢; exact h2
          rw [ite_eq_right ho] at h2 ⊢
          rcases h2 with ⟨es1, c1, l1, t1, q1, tl1, v1, u1, g1, s1, R1, hw⟩
          exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
        · rw [ite_eq_right hg] at ha ⊢; exact hWrap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
    dsimp only [lkEnvInsertCoreSpec, lkSfEnvInsertCoreLocalSpec] at h ⊢
    by_cases hci : declPtr = 0#64 ∨ isTaggedScalar declPtr = true
    · rw [ite_eq_left hci] at h; rw [ite_eq_left (Or.inr (Or.inr hci))]; exact h
    rw [ite_eq_right hci] at h
    rw [ite_eq_right (by rintro (rfl | rfl | hc); exact hrt rfl; exact henv rfl; exact hci hc)]
    have hns : ¬ isTaggedScalar declPtr = true := fun hs => hci (Or.inr hs)
    dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoKindSpec, lkObjTagSpec] at h ⊢
    rw [ite_eq_right hns] at h ⊢
    rcases h with ⟨hdr, Rh, hmH, hbr0⟩; refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases hk7 : 7 < (hdr.tag.setWidth 32).toNat
    · rw [ite_eq_left hk7] at hbr0 ⊢; exact hbr0
    rw [ite_eq_right hk7] at hbr0 ⊢
    dsimp only [TypeChecker.EngineWpState.lkCps, lkCinfoCValFieldSpec] at hbr0 ⊢
    rcases hbr0 with ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, hbr1⟩
    refine ⟨vp, cv, nm, R1, R2, R3, hm1, hm2, hm3, ?_⟩
    by_cases hnm : nm = 0#64; · rw [ite_eq_left hnm] at hbr1 ⊢; exact hbr1
    rw [ite_eq_right hnm] at hbr1 ⊢
    rcases hbr1 with ⟨qnm, es, cap, len, tm, qi, tl, ver, upEnv, upGen, slots, R, hUpNm, hmEnv, hBr⟩
    obtain ⟨R0, hm0⟩ := hup
    have hUpEq : upEnv = 0#64 := Option.some.inj
      ((loadVal_cell64 (by unfold lkEnvFullMem at hmEnv; fperm hmEnv :
          (cell64 (envPtr + 48#64) upEnv ⋆ _) m)).symm.trans (loadVal_cell64 hm0))
    subst hUpEq
    refine ⟨qnm, hUpNm, es, cap, len, tm, qi, tl, ver, 0#64, upGen, slots, R, ?_, ?_⟩
    · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
      · rw [ite_eq_left hc] at hmEnv ⊢; exact hmEnv
      · rw [ite_eq_right hc] at hmEnv ⊢; fperm hmEnv
    · by_cases hc : cap ≠ 0#64 ∧ es ≠ 0#64
      · rw [ite_eq_left hc] at hBr ⊢
        rcases hBr with ⟨kns, hpow, hlt, hsl, hms, hpr⟩
        refine ⟨kns, hpow, hlt, hsl, hms, ?_⟩
        cases hfs : lkEnvFindSlot slots kns qnm.hash qnm (cap - 1#64)
            (qnm.hash &&& (cap - 1#64)) cap.toNat with
        | some j => rw [hfs] at hpr; exact hpr
        | none => rw [hfs] at hpr; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpr
      · rw [ite_eq_right hc] at hBr ⊢; exact hAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBr
  have hAdd := hAddF (sfOpsDenEnvFramedZone_to_sfOpsDenEnvFramedWf_false hEnv) hFresh hIns
  have hLoc := hInsToLoc hAdd
  refine sfEnvAddConstLocalSpec_mono _ m _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False) hLoc
    fun ⟨rc, ⟨⟩⟩ m2 ⟨hq, hres⟩ => ?_
  dsimp only at hq ⊢
  by_cases hrc : rc ≠ 0#32
  · rw [ite_eq_left hrc] at hq ⊢
    exact hErr (lkQuotErrOfEnvRc rc) m2 (lkQuotErrOfEnvRc_ne_zero hrc) hq
  · have hrc0 : rc = 0#32 := Classical.not_not.mp hrc; subst hrc0
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hq ⊢
    obtain ⟨lkenv', hDen', hAddLk⟩ := hres rfl
    have hEnter : cSpec (lkFullLayer3Base sfRealC0AddDeclCoreExtEnvGen
        (fun _ => fun _ _ _ _ _ _ _ => False) RoState.empty) "lk_env_update_clean_single" t4 [i32]
        (rt, pool, envPtr, declPtr, ()) m2 (fun _ m3 => Q1 (true, 0#32, ()) m3)
        (fun _ _ _ _ => False) :=
      lkFullLayer3Base_enter_extern
        (notin_lkAddDeclIndFullFns_of_any_false "lk_env_update_clean_single" (by t_kernel_rfl))
        (Or.inr ⟨by decide, Or.inl ⟨⟨rfl, rfl, rfl⟩, hq⟩⟩)
    obtain ⟨Q', hEu, hQ'⟩ := lkFullLayer3Base_unwrap_extern (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hUpdF hDen' hEnter)
    have hU2 : sfEnvUpdateCleanSingleGenSpec (rt, pool, envPtr, declPtr, ()) m2
        (fun _ m3 => Q1 (true, 0#32, ()) m3 ∧
          sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame
            (SfScratchOwned (sfScratchOwn rt) kept) false m3 envPtr lkenv')
        (fun _ _ _ _ => False) := by
      rcases hEu with ⟨hne, _⟩ | ⟨_, hs⟩
      · exact absurd hne.1 (by decide)
      · rcases hs with ⟨_, hs1⟩ | ⟨hne, _⟩
        · exact sfEnvUpdateCleanSingleGenSpec_mono _ _ _ _ (fun _ _ _ _ => False) _ hs1 hQ'
        · exact absurd ⟨rfl, rfl, rfl⟩ hne
    exact sfEnvUpdateCleanSingleGenSpec_mono _ _ _ _ (fun _ _ _ _ => False) _ hU2
      fun _ m3 ⟨hq2, hDen3⟩ => hOk lkenv' m3 hDen3 hAddLk hq2

end

#assert_std3 sfOpsDenZone_dec_preserves_env
#assert_std3 sfLeanCheckConstantValRealSpec_castB_sound_zone
#assert_std3 sfLeanCheckValHasTypeRealSpec_castB_sound_zone
#assert_std3 sfEnvStoreConst0_walk_zone

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneWalk
