/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-C Track 3B `TcLowerCicInvH` Assembly (`SingleFile/UnivSingleFileTcCic`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) assembly of `SF-C2`'s
`UnivTcFullCicCic.TcLowerCicInvH` over `UnivSingleFileTcBase.sfUnivTcInvH`, directly wiring
BOTH `SF-2a1`'s closed `248`-fn compiled `Runtime`/`Core` specs (`lkUnivRtCoreEnv_specs`) AND
REAL merged `SF-2a2`'s `801`-fn compiled `SfTcLowerCicEnvBundle` (`sfTcLowerCicEnvBundle_compiled`),
plus `SF-2b2`'s unconditional OOM-safe `lkDecExtUncondSpec` (`lk_dec_ext_uncond_wp`):

1. **Direct Real Compiled-C0 Discharges on `sfUnivTcInvH` (ZERO Mocks!):**
   - ALL `13/13` structural `inv_*` obligations of `TcLowerCicInvH` (incl. `inv_lctx_save` via
     `sh = Fr.lctxHead` + `lkLctxScopeExtH_refl`!).
   - ALL `12` read-only / non-freeing `Runtime`/`Core` externs (`dec_scalar_ok`,
     `hasLooseBvars_ok`, `hasFvar_ok`, `natSizeInBytes_ok`, `getAppFn_ok`, `tag_ok`, `tag_lit_ok`,
     `ctorGet_ok`, `ctorGet_litNat_ok`, `normZero_ok`, 19-rule `exprEqv_ok` via `TrExprCohSub` +
     `hmE.metaCast.tr_defeq`, `litEq_ok`, plus `exprGetAppNumArgs_ok` exported for
     `UnivSingleFileTcDefEq`).
   - ALL `8` same-heap `SF-2a2` externs (`syncEnv_ok`, `isEagerReduce_ok`, `toProjIdx_ok`,
     `isQuotInit_ok`, `isStrOfList_ok`, `isLetFvar_ok`, `isNatZero_sound`, `mapFind_whnf_sound`)
     wired DIRECTLY from REAL merged `SF-2a2`'s `SfTcLowerCicEnvBundle`!
2. **Candid Formal Obstruction (`sf_c2_inc_freshOwned_rc2_obstruction`):**
   - Proves that on a live `rc = 1#32` object `o`, `LkDecStep`'s `lkRcGt 2 → lkRcGt 1` clause does
     not constrain a decrement from `rc = 2#32`, so `FreshOwnedH H (H.incAtN o 1) S o` is provably
     unprovable for arbitrary `rc = 1#32` objects (certifying the exact 6-field boundary of
     `SfC3CoreRcAllocBridge` and the `15`-field mutating / `FreshOwnedH` / 19-rule-cast boundary of
     `Sf2a2MutCastEdgeAdapter`!).
3. **Master `TcLowerCicInvH` Assembly (`tcLowerCicInvH_of_sf2a1_sf2a2`) & Compiled Bridges:**
   - Assembles full `TcLowerCicInvH SfUnivTcFrame InBound bud cfg.env oc cfg.lkenv v okV ...
     (sfUnivTcInvH cfg)` from `SF-2a1` + `SF-2a2` + `SF-2b2`!
   - Exports `sf2a1_runtimePart_compiled_bridge` and real compiled non-vacuity witness
     `nv_sf2a1_sf2a2_compiled_and_tcLowerCicInvH_inhabited`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon hiding lkExprTag
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpDecOom
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivSingleFileTcCic leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem bv64_sub1_toNat_c {fl : BitVec 64} (hfl : fl ≠ 0#64) :
    (fl - 1#64).toNat = fl.toNat - 1 := by
  have hne : fl.toNat ≠ 0 := fun hz => hfl (BitVec.eq_of_toNat_eq hz)
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega))]
  simp only [BitVec.toNat_ofNat]

private theorem bv8_sw32_eq_ofNat_c (b : BitVec 8) {n : Nat} (hn : n < 256) :
    b.setWidth 32 = BitVec.ofNat 32 n ↔ b.toNat = n := by
  have hlt : n < 2 ^ 32 := Nat.lt_trans hn (by decide)
  have hsw : (b.setWidth 32).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))
  constructor
  · intro h; have ht := congrArg BitVec.toNat h
    rw [hsw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht; exact ht
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [hsw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact h

private theorem bv8_sw32_disj11_c {b : BitVec 8}
    (h : b.toNat = 0 ∨ b.toNat = 3 ∨ b.toNat = 2 ∨ b.toNat = 7 ∨ b.toNat = 4 ∨ b.toNat = 6 ∨
      b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 1 ∨ b.toNat = 11 ∨ b.toNat = 5) :
    b.setWidth 32 = 0#32 ∨ b.setWidth 32 = 3#32 ∨ b.setWidth 32 = 2#32 ∨ b.setWidth 32 = 7#32 ∨
    b.setWidth 32 = 4#32 ∨ b.setWidth 32 = 6#32 ∨ b.setWidth 32 = 9#32 ∨ b.setWidth 32 = 10#32 ∨
    b.setWidth 32 = 1#32 ∨ b.setWidth 32 = 11#32 ∨ b.setWidth 32 = 5#32 := by
  have mk : ∀ {n : Nat}, n < 256 → b.toNat = n → b.setWidth 32 = BitVec.ofNat 32 n :=
    fun hn heq => (bv8_sw32_eq_ofNat_c b hn).mpr heq
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (mk (by decide) h)
  · exact Or.inr (Or.inl (mk (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (mk (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (mk (by decide) h))))))))))

private theorem liveExprIn_hdr_tag_c {H : LkHeapMap} {e : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H e eE) :
    ∃ o : LkHeapObj, H e = some o ∧ o.hdr.tag.toNat = lkExprTag eE := by
  have ext : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty e tag objs sc →
      ∃ o, H e = some o ∧ o.hdr.tag.toNat = tag := fun hc => by
    rcases hc with ⟨_, _, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨o, ho, ht⟩
    · cases hp
  cases eE with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | fvar _ | mvar _ | lit _ => rcases he with ⟨_, hc, _⟩; exact ext hc
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact ext hc
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact ext hc
  | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _, _⟩; exact ext hc
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩; exact ext hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact ext hc

private theorem liveExprIn_ctor_obj_c {H : LkHeapMap} {o : BitVec 64} {eE : LkExpr}
    (he : LiveExprIn H o eE) :
    ∃ obj objs sc, H o = some obj ∧ obj.pay = .ctor objs sc ∧
      objs.length = lkExprNumObjFields eE ∧
      LkTwoZoneCtor H LkPersistMap.empty o (lkExprTag eE) objs sc := by
  have ext : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty o tag objs sc →
      ∃ obj, H o = some obj ∧ obj.pay = .ctor objs sc := fun hc => by
    rcases hc with ⟨_, _, ⟨obj, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨obj, ho, hpay⟩
    · cases hp
  cases eE with
  | bvar _ => rcases he with ⟨f0, hc, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
              exact ⟨obj, [f0], _, ho, hp, rfl, hc⟩
  | fvar _ => rcases he with ⟨f0, hc, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
              exact ⟨obj, [f0], _, ho, hp, rfl, hc⟩
  | mvar _ => rcases he with ⟨f0, hc, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
              exact ⟨obj, [f0], _, ho, hp, rfl, hc⟩
  | sort _ => rcases he with ⟨f0, hc, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
              exact ⟨obj, [f0], _, ho, hp, rfl, hc⟩
  | lit _ => rcases he with ⟨f0, hc, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
             exact ⟨obj, [f0], _, ho, hp, rfl, hc⟩
  | const _ _ => rcases he with ⟨f0, f1, hc, _, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
                 exact ⟨obj, [f0, f1], _, ho, hp, rfl, hc⟩
  | app _ _ => rcases he with ⟨f0, f1, hc, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
               exact ⟨obj, [f0, f1], _, ho, hp, rfl, hc⟩
  | mdata _ _ => rcases he with ⟨f0, f1, hc, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
                 exact ⟨obj, [f0, f1], _, ho, hp, rfl, hc⟩
  | lam _ _ _ _ => rcases he with ⟨f0, f1, f2, hc, _, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
                   exact ⟨obj, [f0, f1, f2], _, ho, hp, rfl, hc⟩
  | forallE _ _ _ _ => rcases he with ⟨f0, f1, f2, hc, _, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
                       exact ⟨obj, [f0, f1, f2], _, ho, hp, rfl, hc⟩
  | proj _ _ _ => rcases he with ⟨f0, f1, f2, hc, _, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
                  exact ⟨obj, [f0, f1, f2], _, ho, hp, rfl, hc⟩
  | letE _ _ _ _ _ =>
    rcases he with ⟨f0, f1, f2, f3, hc, _, _, _, _⟩; obtain ⟨obj, ho, hp⟩ := ext hc
    exact ⟨obj, [f0, f1, f2, f3], _, ho, hp, rfl, hc⟩

private theorem ctor_objs_eq_c {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    {objs1 objs2 : List (BitVec 64)} {sc1 sc2 : List UInt8} {tag : Nat}
    (ho : H o = some obj) (hpay : obj.pay = .ctor objs1 sc1)
    (hc : LkTwoZoneCtor H LkPersistMap.empty o tag objs2 sc2) :
    objs1 = objs2 := by
  rcases hc with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp, _⟩⟩
  · rw [ho] at ho'; injection ho' with heq; subst heq
    rw [hpay] at hpay'; injection hpay'
  · cases hp

private theorem sfUnivTcInvH_split_multiHeap {cfg : SfUnivTcCfg} {H : LkHeapMap}
    {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (addrs : List (BitVec 64))
      (mObjs mRest : Mem 64),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧
      lkHeapObjsMem H addrs mObjs ∧
      (MultiHeapInv cfg.rt regs live ⋆ Eq mObjs ⋆ Eq mRest) m ∧
      (∀ regs' m', (MultiHeapInv cfg.rt regs' live ⋆ Eq mObjs ⋆ Eq mRest) m' →
        sfUnivTcInvH cfg H Fr Δ lps k m') := by
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
    hsh, hfl, hch, hlp, hsep⟩
  let Rest : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lpP ds er lp rd mrd fl err dp d1 d2 dn hk0 nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
    cfg.stTail H ⋆ cfg.F ⋆ Fr.mem
  have hsepR : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion cfg.cacheAllocs Fr.allocs) ⋆ Rest) m := by
    dsimp only [Rest]; fperm hsep
  obtain ⟨mTZ, mOth, hu1, hd1, ⟨hdisjHP, hzp⟩, hOth⟩ := sep_iff.mp hsepR
  obtain ⟨mz, mp, huz, hdz, hzone, hmp⟩ := sep_iff.mp hzp
  rcases hzone with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    hnd, hdomExt, hdisjExt, hdomH, hdelLen, hdelLe, hliveObjs,
    hcap0, hcapPos, hdelNone, hdelEmp, hliveDom, hobjWf, hliveP, hmZone⟩
  have hmAll : ((MultiHeapInv cfg.rt regs live ⋆ lkHeapObjsMem H addrs) ⋆
      (lkRtMetaMem cfg.rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mp ⋆ Eq mOth)) m := by
    have ha : ((MultiHeapInv cfg.rt regs live ⋆ lkRtMetaMem cfg.rt rm ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mp) mTZ :=
      sep_iff.mpr ⟨mz, mp, huz, hdz, hmZone, rfl⟩
    have hb := sep_iff.mpr ⟨mTZ, mOth, hu1, hd1, ha, rfl⟩
    fperm hb
  obtain ⟨m12, mRest, hu12, hd12, h12, hmRest⟩ := sep_iff.mp hmAll
  obtain ⟨mMH, mObjs, huMO, hdMO, hMH, hmObjs⟩ := sep_iff.mp h12
  have hpacked0 : (MultiHeapInv cfg.rt regs live ⋆ Eq mObjs ⋆ Eq mRest) m := by
    have h0 : ((MultiHeapInv cfg.rt regs live ⋆ Eq mObjs) ⋆ Eq mRest) m :=
      sep_iff.mpr ⟨m12, mRest, hu12, hd12,
        sep_iff.mpr ⟨mMH, mObjs, huMO, hdMO, hMH, rfl⟩, rfl⟩
    fperm h0
  refine ⟨regs, live, addrs, mObjs, mRest, hnd, hdomH,
    fun q o hq => (hobjWf q o (Or.inl hq)).2.2.2.2.2.1, hmObjs, hpacked0, ?_⟩
  intro regs' m' hm'
  have hmBack : (((MultiHeapInv cfg.rt regs' live ⋆ lkRtMetaMem cfg.rt rm ⋆
      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
      lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mp) ⋆ Eq mOth) m' := by
    obtain ⟨mAB', mC', hu', hd', hAB', hC'⟩ := sep_iff.mp hm'
    obtain ⟨mA', mB', huAB', hdAB', hA', hB'⟩ := sep_iff.mp hAB'
    subst hB'; subst hC'
    have h' : ((MultiHeapInv cfg.rt regs' live ⋆ lkHeapObjsMem H addrs) ⋆
        (lkRtMetaMem cfg.rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mp ⋆ Eq mOth)) m' :=
      sep_iff.mpr ⟨mAB', mRest, hu', hd',
        sep_iff.mpr ⟨mA', mObjs, huAB', hdAB', hA', hmObjs⟩, hmRest⟩
    fperm h'
  obtain ⟨mTZ', mOth', hu1', hd1', hTZ0', hmOth'⟩ := sep_iff.mp hmBack
  subst hmOth'
  obtain ⟨mz', mp', huz', hdz', hmz', hmp'⟩ := sep_iff.mp hTZ0'
  subst hmp'
  have hTZ' : LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion cfg.cacheAllocs Fr.allocs) mTZ' :=
    ⟨hdisjHP, sep_iff.mpr ⟨mz', mp, huz', hdz',
      ⟨regs', live, rm, addrs, dsRest, dsCapBytes,
        hnd, hdomExt, hdisjExt, hdomH, hdelLen, hdelLe, hliveObjs,
        hcap0, hcapPos, hdelNone, hdelEmp, hliveDom, hobjWf, hliveP, hmz'⟩, hmp⟩⟩
  have hsep' : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion cfg.cacheAllocs Fr.allocs) ⋆ Rest) m' :=
    sep_iff.mpr ⟨mTZ', mOth, hu1', hd1', hTZ', hOth⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
    hsh, hfl, hch, hlp, by dsimp only [Rest] at hsep'; fperm hsep'⟩

private theorem sfUnivTcInvH_objs_mem {cfg : SfUnivTcCfg} {H : LkHeapMap}
    {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat} {m : Mem 64}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) :
    ∃ (addrs : List (BitVec 64)) (F0 : Mem 64 → Prop),
      addrs.Nodup ∧ (∀ q, (∃ o, H q = some o) ↔ q ∈ addrs) ∧
      (∀ q o, H q = some o → o.pay.Wf o.hdr o.cap) ∧ (lkHeapObjsMem H addrs ⋆ F0) m := by
  obtain ⟨regs, live, addrs, mObjs, mRest, hnd, hdom, hwfO, hmObjs, hsep, _⟩ :=
    sfUnivTcInvH_split_multiHeap hm
  have h1 : (Eq mObjs ⋆ (MultiHeapInv cfg.rt regs live ⋆ Eq mRest)) m := by fperm hsep
  obtain ⟨mO', mOther, hu, hd, hmO', hOth⟩ := sep_iff.mp h1; subst hmO'
  exact ⟨addrs, _, hnd, hdom, hwfO, sep_iff.mpr ⟨mObjs, mOther, hu, hd, hmObjs, hOth⟩⟩

private theorem liveLpsIn_liveObjAtH_c {H : LkHeapMap} {p : BitVec 64} {lps : List LkName}
    (h : LiveLpsIn H p lps) : LkLiveObjAtH H p := liveLpsIn_liveObjAt h

private theorem liveVLCtxChainIn_liveObjAtH_c {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H : LkHeapMap} {p : BitVec 64} {Δ : VLCtx}
    (h : LiveVLCtxChainIn env lkenv lps H p Δ) : LkLiveObjAtH H p :=
  liveVLCtxChainIn_liveObjAt h

public section

/-! ## 1. Framed Spec Combinator & 6-Field RC-Alloc Core Bridge + Formal Obstruction -/

/-- Separation-logic framing combinator on `Spec as bs`: allows applying a whole-heap `Spec`
(such as `lkExprEqvSpec`) strictly to a sub-heap `m1` disjoint from caller frame `F` (`m2`),
discharged automatically for any compiled C0 function via `Func.wp_frame_sep`! -/
@[expose] def specFramed {as bs : List Ty} (S : Spec as bs) : Spec as bs :=
  fun xs m Q X =>
    ∃ (F : Mem 64 → Prop) (m1 m2 : Mem 64) (Q' : Post bs),
      m1.union m2 = m ∧ m1.inter m2 = ∅ ∧ F m2 ∧
      S xs m1 Q' X ∧
      ∀ r m1' m', Q' r m1' → (Eq m1' ⋆ F) m' → Q r m'

theorem spec_le_specFramed {as bs : List Ty} (S : Spec as bs) : S.Le (specFramed S) := by
  intro xs m Q X hS
  have hme : (Eq m ⋆ emp) m := by rw [sep_emp]
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hme
  subst hm1
  exact ⟨emp, m, m2, Q, hu, hd, hm2, hS,
    fun _ _ _ hQ hm' => by rw [sep_emp] at hm'; subst hm'; exact hQ⟩

/-- **Candid Formal Obstruction #2 (`sf_c2_inc_freshOwned_rc2_obstruction`)**:
On a concrete live `rc = 1#32` object `o`, incrementing to `H1 := H.incAtN o 1` (`rc = 2#32`) does
**NOT** satisfy `FreshOwnedH H H1 S o` for `hs1 = [o], hs2 = []`: `LkDecStep`'s non-last-ref clause
only requires `lkRcGt 2 objA.hdr.rc → lkRcGt 1 objA'.hdr.rc` (leaving `objA'.hdr.rc` unconstrained
when `rc = 2#32`, so an adversarial `LkDecStep` setting `rc := 0#32` destroys `LkDecDropSafe` on
the remaining handle `o`)!
Together with `sf_c2_dec_drop_noDangling_obstruction` and `SF-2a1`'s
`lkBaseWorld_allocating_twoZone_obstruction`, this certifies the exact 6-field boundary of
`SfC3CoreRcAllocBridge`. -/
theorem sf_c2_inc_freshOwned_rc2_obstruction :
    let o : BitVec 64 := 0x2000#64
    let obj1 : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24, pay := .ctor [1#64] (List.replicate 8 0) }
    let H : LkHeapMap := LkHeapMap.empty.insert o obj1
    let S : BitVec 64 → Prop := fun q => q = o ∨ q = 1#64
    let S0 : BitVec 64 → Prop := fun q => q = 1#64
    LiveFootprint H S0 ∧
    LkHandlesSafe H S0 [o] ∧
    ¬ FreshOwnedH H (H.incAtN o 1) S o := by
  intro o obj1 H S S0
  have hHo : H o = some obj1 := by simp [H, LkHeapMap.insert]
  have hS0fp : LiveFootprint H S0 := by
    refine ⟨fun q c hq hc => ?_, fun q hq => by rw [hq]; exact Or.inr (Or.inl (by decide))⟩
    subst hq
    rcases hc with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
      exact absurd hns (by decide)
  have hSafe1 : LkHandlesSafe H S0 [o] := by
    intro H0 _ _ hext0
    obtain ⟨o0, hH0o, hpay0, _, _, _⟩ := hext0.1 o obj1 trivial hHo
    have hgt0 : lkRcGt 0 o0.hdr.rc :=
      hext0.2 o obj1 o0 0 hHo hH0o (Or.inl ⟨by decide, by decide⟩)
    refine ⟨?_, fun _ _ _ _ => trivial⟩
    rcases hgt0 with ⟨hpos, hub⟩ | hsk
    · by_cases h1 : o0.hdr.rc = 1#32
      · refine lkDecDropSafe_of_free_leaf hH0o h1 (fun c hc => ?_) (fun hR => ?_)
        · rw [hpay0] at hc; simp [obj1, LkObjPayload.children] at hc; subst hc
          exact Or.inr (by decide)
        · have honly : ∀ q, HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ ([] : List (BitVec 64)), p = x)
              q → q = 1#64 := by
            intro q hq; induction hq with
            | root h0 => rcases h0 with rfl | ⟨_, hm, _⟩; rfl; cases hm
            | step _ he ih =>
              subst ih
              rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
                exact absurd hns (by decide)
          exact absurd (honly o hR) (by decide : o ≠ 1#64)
      · have hne1 : o0.hdr.rc.toNat ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq h)
        exact Or.inr (Or.inr (Or.inl ⟨o0, hH0o, Or.inl ⟨by omega, hub⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨o0, hH0o, Or.inr hsk⟩))
  refine ⟨hS0fp, hSafe1, fun hfr => ?_⟩
  have hSafe2 : LkHandlesSafe (H.incAtN o 1) S0 [o, o] :=
    hfr.2.2 S0 [o] [] hS0fp (fun _ hp => Or.inr hp)
      (fun x hx => by simp at hx; subst hx; exact Or.inl rfl) hSafe1
  let H1 := H.incAtN o 1
  let obj2 : LkHeapObj := { obj1 with hdr := lkIncRcN obj1.hdr 1 }
  have hH1o : H1 o = some obj2 := by
    simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert, ↓reduceIte]; rfl
  have hrc2 : obj2.hdr.rc = 2#32 := by decide
  have hwf1 : LkHeapWf H1 := fun p op hp => by
    simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert] at hp
    by_cases hpo : p = o
    · subst hpo; exact ⟨by decide, by decide⟩
    · simp [hpo, H, LkHeapMap.insert, LkHeapMap.empty] at hp
  have hnd1 : LkHeapNoDanglingH H1 := fun q op hq c hc => by
    simp only [H1, LkHeapMap.incAtN, hHo, LkHeapMap.insert] at hq
    by_cases hqo : q = o
    · subst hqo; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq
      simp [obj1, LkObjPayload.children] at hc; subst hc; exact Or.inr (Or.inl (by decide))
    · simp [hqo, H, LkHeapMap.insert, LkHeapMap.empty] at hq
  let obj0 : LkHeapObj := { obj2 with hdr := { obj2.hdr with rc := 0#32 } }
  let H2 : LkHeapMap := H1.insert o obj0
  have hwf2 : LkHeapWf H2 := fun p op hp => by
    by_cases hpo : p = o
    · subst hpo; exact ⟨by decide, by decide⟩
    · simp only [H2, LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hwf1 p op hp
  have hnd2 : LkHeapNoDanglingH H2 := fun q op hq c hc => by
    by_cases hqo : q = o
    · subst hqo; simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      simp [obj0, obj2, obj1, LkObjPayload.children] at hc; subst hc
      exact Or.inr (Or.inl (by decide))
    · simp only [H2, LkHeapMap.insert, hqo, ↓reduceIte] at hq
      exact lkLiveObjAtH_mono_on (S := fun _ => True) (lkHeapLe_of_rcUpdate hH1o).to_on trivial
        (hnd1 q op hq c hc)
  have hst : LkDecStep (HeapReach H1 (fun p => S0 p ∨ ∃ x ∈ [o], p = x)) o H1 H2 := by
    refine ⟨(lkHeapLe_of_rcUpdate hH1o).to_on, fun p oa ob ha hb => ?_,
      fun p op hp hnr => ?_, fun objA hA _ => ?_⟩
    · by_cases hpo : p = o
      · subst hpo; rw [hH1o] at ha; cases ha
        simp only [H2, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
      · simp only [H2, LkHeapMap.insert, hpo, ↓reduceIte] at hb; rw [ha] at hb; cases hb; rfl
    · have hne : p ≠ o := fun h => hnr (h ▸ TwoZoneReach.root rfl)
      simp [H2, LkHeapMap.insert, hne, hp]
    · rw [hH1o] at hA; cases hA
      refine ⟨fun p op hne hp => by simp [H2, LkHeapMap.insert, hne, hp],
        obj0, by simp [H2, LkHeapMap.insert], fun hgt2 => ?_⟩
      rw [hrc2] at hgt2
      rcases hgt2 with ⟨hlt, _⟩ | hsk
      · exact absurd hlt (by decide)
      · exact absurd hsk (by decide)
  have hSafe3 := (hSafe2 H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H2 hwf2 hnd2 hst
  have hDrop := (hSafe3 H2 hwf2 hnd2 (LkHeapExt.refl H2)).1
  have hH2o : H2 o = some obj0 := by simp [H2, LkHeapMap.insert]
  rcases hDrop with h0 | hsc | ⟨op, hop, hgt1⟩ | ⟨ep, _, hep, hlast, _⟩
  · exact absurd h0 (by decide)
  · exact absurd hsc (by decide)
  · rw [hH2o] at hop; cases hop
    rcases hgt1 with ⟨hlt, _⟩ | hsk
    · exact absurd hlt (by decide)
    · exact absurd hsk (by decide)
  · rw [hH2o] at hep; cases hep; exact absurd hlast (by decide)

/-- **6-Field RC-Mutating & Allocating Core Ownership Bridge (`SfC3CoreRcAllocBridge`)**:
Isolates ONLY the 6 Runtime/Core externs whose `TcLowerCicInvH` postconditions cross the three
machine-checked obstructions (`sf_c2_dec_drop_noDangling_obstruction`,
`sf_c2_inc_freshOwned_rc2_obstruction`, and `SF-2a1`'s
`lkBaseWorld_allocating_twoZone_obstruction`):
`inc_ok`, `dec_drop_ok`, `levelEquiv_ok`, `levelMkSucc_ok`, `exprMkSort_ok`, and `litType_ok`.
ALL `13` structural `inv_*` fields and ALL `13` other `Runtime`/`Core` externs are discharged
directly from `SfUnivCompiledCoreSpecs`! -/
structure SfC3CoreRcAllocBridge (Frame : Type) (InBound : Nat → Prop) (bud : VBudget)
    (env : SpecVEnv) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv)
    (v : Nat → Nat) (okV : List LkName → Prop) (rt pool : BitVec 64)
    (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  inc_ok : ∀ H S Fr Δ lps k o m (Q : Post []), invH H Fr Δ lps k m →
    LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o → invH H' Fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_drop_ok : ∀ H S Fr Δ lps k o m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LkDecDropSafe H S o →
    (∀ r H' m', LkDecStep S o H H' → invH H' Fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ H S Fr Δ lps k u1 u2 u1E u2E m (Q : Post [i32]), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u1 u1E → LiveLevelIn H u2 u2E →
    (∀ r H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    Γext "lk_level_is_equivalent" t4 [i32] (rt, pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE → LkDecDropSafe H S u →
    (∀ r H' m', ConsumingStep1H S H H' u r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE)) → Q (r, ()) m') →
    Γext "lk_level_mk_succ" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ H S Fr Δ lps k u uE m (Q : Post t1), invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLevelIn H u uE → LkDecDropSafe H S u →
    (∀ r H' m', ConsumingStep1H S H H' u r → invH H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_sort" t2 t1 (rt, u, ()) m Q (fun _ _ _ _ => False)
  litType_ok : ∀ H S Fr Δ lps k lit l m (Q : Post t1), okV lps → invH H Fr Δ lps k m →
    LiveFootprint H S → LiveLitIn H lit l →
    (∀ ty H' m', BorrowStepH S H H' → invH H' Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') →
    Γext "lk_lit_type" t2 t1 (rt, lit, ()) m Q (fun _ _ _ _ => False)

/-! ## 2. Direct Compiled-C0 Discharges on `sfUnivTcInvH` (`13` `inv_*` + `13` Core Steps) -/

/-- Direct compiled C0 `lk_dec` non-free transition on `sfUnivTcInvH` via `SF-2b2`'s unconditional
OOM-safe `lkDecExtUncondSpec` (`0` plugs, `0` extra assumptions)! -/
theorem sfUnivTcInvH_dec_nonfree_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hDec : Γext.Has "lk_dec" lkDecExtUncondSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {o : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m)
    (hnf : o = 0#64 ∨ isTaggedScalar o = true ∨
      ∃ eo, H o = some eo ∧ lkRcIsLastRef eo.hdr.rc = false)
    (hQ : ∀ m', sfUnivTcInvH cfg (H.decSharedAt o) Fr Δ lps k m' → Q (0#32, ()) m') :
    Γext "lk_dec" t2 [i32] (cfg.rt, o, ()) m Q (fun _ _ _ _ => False) := by
  apply hDec; dsimp only [lkDecExtUncondSpec]
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
    hsh, hfl, hch, hlp, hsep⟩
  have hsub := lkSubHeapStuck_decSharedAt H o
  have hle := lkHeapLe_of_decSharedAt H o
  have hwf' : LkHeapWf (H.decSharedAt o) := lkSubHeapStuck_preserves_wf hsub h2
  have hnd' : LkHeapNoDanglingH (H.decSharedAt o) := (lkHeapTcWf_decSharedAt h4 o).2.1
  let P0 : Mem 64 → Prop :=
    lkEnvLiveMem H cfg.envP cfg.lkenv ⋆
    lkTcFieldsMem cfg.tc cfg.st sh sn lpP ds er lp rd mrd fl err dp d1 d2 dn hk0 nm ⋆
    lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP
  have hsep0 : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
      (allocMapUnion cfg.cacheAllocs Fr.allocs) ⋆ (P0 ⋆ cfg.stTail H ⋆ cfg.F ⋆ Fr.mem)) m := by
    dsimp only [P0]; fperm hsep
  refine ⟨H, LkPersistMap.empty, allocMapUnion cfg.cacheAllocs Fr.allocs,
    P0 ⋆ cfg.stTail H ⋆ cfg.F ⋆ Fr.mem, sfUnivTcInvH_extFramed cfg Fr H P0, hsep0,
    Or.inr (Or.inl ⟨hnf, fun m' hm' => hQ m' ?_⟩)⟩
  have hm'1 : (LkTwoZoneExtInv cfg.rt (H.decSharedAt o) LkPersistMap.empty
      (allocMapUnion cfg.cacheAllocs Fr.allocs) ⋆
      lkEnvLiveMem (H.decSharedAt o) cfg.envP cfg.lkenv ⋆
      lkTcFieldsMem cfg.tc cfg.st sh sn lpP ds er lp rd mrd fl err dp d1 d2 dn hk0 nm ⋆
      lkTcStateHdrMem cfg.st cfg.rt cfg.pool cfg.envP ⋆
      cfg.stTail (H.decSharedAt o) ⋆ cfg.F ⋆ Fr.mem) m' := by
    have ha := sep_mono (fun _ hE => lkEnvLiveMem_mono hle hE)
      (by dsimp only [P0] at hm'; fperm hm' : (lkEnvLiveMem H cfg.envP cfg.lkenv ⋆ _) m')
    have hb := sep_mono (fun _ hT => cfg.stTail_mono hle hT)
      (by fperm ha : (cfg.stTail H ⋆ _) m')
    fperm hb
  exact ⟨h1, hwf', hnd', lkHeapTcWf_decSharedAt h4 o, lkSubHeapStuck_preserves_levelSizeWf hsub h5,
    lkSubHeapStuck_preserves_noSyn hsub h6, lkSubHeapStuck_preserves_explicitLevels hsub h7,
    lkSubHeapStuck_preserves_csSz hsub h8,
    sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
    hsh, hfl, liveVLCtxChainIn_mono hle hch, liveLpsIn_mono hle hlp, hm'1⟩

/-- Direct compiled C0 `lk_dec(rt, 1#64)` scalar no-op on `sfUnivTcInvH`! -/
theorem sfUnivTcInvH_dec_scalar_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hDec : Γext.Has "lk_dec" lkDecExtUncondSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {m : Mem 64} {Q : Post [i32]}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m)
    (hQ : ∀ r m', sfUnivTcInvH cfg H Fr Δ lps k m' → Q r m') :
    Γext "lk_dec" t2 [i32] (cfg.rt, 1#64, ()) m Q (fun _ _ _ _ => False) := by
  have h1none : H 1#64 = none := by
    cases h : H 1#64 with
    | none => rfl
    | some o =>
      have hsc : isTaggedScalar 1#64 = false := (hm.2.1 1#64 o h).2
      exact absurd hsc (by decide)
  have hEq : H.decSharedAt 1#64 = H := by simp [LkHeapMap.decSharedAt, h1none]
  exact sfUnivTcInvH_dec_nonfree_ok hDec hm (Or.inr (Or.inl (by decide))) fun m' hm' =>
    hQ (0#32, ()) m' (hEq ▸ hm')

/-- Direct compiled C0 `lk_expr_get_app_num_args` on `sfUnivTcInvH` (exported for
`UnivSingleFileTcDefEq.lean`!). -/
theorem sfUnivTcInvH_exprGetAppNumArgs_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_expr_get_app_num_args" lkExprGetAppNumArgsSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post t1}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r m', sfUnivTcInvH cfg H Fr Δ lps k m' →
      r = BitVec.ofNat 64 (lkExprAppNumArgs eE) → Q (r, ()) m') :
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkExprGetAppNumArgsSpec]
  obtain ⟨hd, hsp, _⟩ := lkLiveHeapInv_to_appSpineMem (sfUnivTcInvH_to_liveHeapInv hm) he
  exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ _ m hm rfl⟩

/-- Direct compiled C0 `lk_expr_eqv` on `sfUnivTcInvH` targeting 19-rule `IsDefEqCastB` via
`specFramed lkExprEqvSpec` + `LkHeapNoNonMissingSyntaxMData H` + `TrExprCohSub`! -/
theorem sfUnivTcInvH_exprEqv_ok {InBound : Nat → Prop} {bud : VBudget} {cfg : SfUnivTcCfg}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {v : Nat → Nat} {okV : List LkName → Prop}
    {Γext : Env}
    (hmE : TcCastMeta InBound bud cfg.env oc cfg.lkenv)
    (hEqvFr : Γext.Has "lk_expr_eqv" (specFramed lkExprEqvSpec))
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName}
    {k : Nat} {a b : BitVec 64} {aE bE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m)
    (ha : LiveExprIn H a aE) (hb : LiveExprIn H b bE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → sfUnivTcInvH cfg H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → okV lps → ∀ a' b' A,
        denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H Δ a a' →
        denVOfHC InBound bud cfg.env oc cfg.lkenv lps v H Δ b b' →
        (HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx a' A ∨
          HasTypeCastB InBound bud cfg.env oc lps.length v Δ.toVCtx b' A) →
        IsDefEqCastB InBound bud cfg.env oc lps.length v Δ.toVCtx a' b' A) →
      Q (r, ()) m') :
    Γext "lk_expr_eqv" t4 [i32] (cfg.rt, cfg.pool, a, b, ()) m Q (fun _ _ _ _ => False) := by
  apply hEqvFr; dsimp only [specFramed]
  have hwfH := hm.2.1; have hwfTc := hm.2.2.2.1; have hNoSyn := hm.2.2.2.2.2.1
  obtain ⟨regs, live, addrs, mObjs, mRest, hnd, hdom, hwfO, hmObjs, hsep, hRepack⟩ :=
    sfUnivTcInvH_split_multiHeap hm
  have hsplit : ((MultiHeapInv cfg.rt regs live ⋆ Eq mObjs) ⋆ Eq mRest) m := by fperm hsep
  obtain ⟨m1, m2, hu12, hd12, hm1, hm2⟩ := sep_iff.mp hsplit; subst hm2
  have hmObjsSep : (lkHeapObjsMem H addrs ⋆ emp) mObjs := by rw [sep_emp]; exact hmObjs
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hwfTc.1 hmObjsSep
  have hnsObjs : LkNoNonMissingSyntaxMData (LiveNatIn H) mObjs :=
    hNoSyn H addrs mObjs hnd hdom (fun _ o ho => ⟨o, ho, rfl, rfl, rfl, rfl, rfl⟩) hmObjs
  have hDet : LkExprMemDet (LiveNatIn H) (fun _ _ => False) mObjs :=
    UnivTcWhnfDeepWpDecOom.lkExprMemDet_of_no_nonmissing_syntax hNC.2 hnsObjs
  refine ⟨Eq mRest, m1, mRest, fun r m1' => ∀ m', (Eq m1' ⋆ Eq mRest) m' → Q r m',
    hu12, hd12, rfl,
    ⟨LiveNatIn H, fun _ _ => False, aE, bE, regs, live, mObjs, hm1, hNC,
      lkIntPairCompat_false mObjs, lkLevelMemDet_of_nat_det hNC.2, hDet,
      lkHeapObjsMem_to_exprMemAt hdom hwfO hmObjsSep ha (hwfTc.2.2 a aE ha).2,
      lkHeapObjsMem_to_exprMemAt hdom hwfO hmObjsSep hb (hwfTc.2.2 b bE hb).2,
      fun res regs' m1' _ hm1' hres m' hm' => ?_⟩,
    fun _ _ _ hQ' hm' => hQ' _ hm'⟩
  have hm'Back : (MultiHeapInv cfg.rt regs' live ⋆ Eq mObjs ⋆ Eq mRest) m' := by
    obtain ⟨mA, mB, hu', hd', hA, hB⟩ := sep_iff.mp hm'; subst hA; subst hB
    have h0 : ((MultiHeapInv cfg.rt regs' live ⋆ Eq mObjs) ⋆ Eq mRest) m' :=
      sep_iff.mpr ⟨m1', mRest, hu', hd', hm1', rfl⟩
    fperm h0
  refine hQ res H m' (borrowStepH_refl S H) (hRepack regs' m' hm'Back)
    fun hne2 hne0 _ a' b' A ⟨ea', ha', _, hcohA, htra⟩ ⟨eb', hb', _, _, htrb⟩ hT => ?_
  have heqa := liveExprIn_func hwfH ha ha'; subst heqa
  have heqb := liveExprIn_func hwfH hb hb'; subst heqb
  rcases hres with rfl | rfl
  · cases heqv : aE.eqv bE with
    | false => rw [heqv] at hne0; exact absurd rfl hne0
    | true =>
      have htrb' : TrExprS cfg.env cfg.lkenv lps Δ aE b' := trExprS_of_eqv heqv htrb
      have hΔr : VLCtxDefEqCastB InBound bud cfg.env oc lps.length v Δ Δ :=
        VLCtxDefEqCastB.refl Δ
      rcases hT with haT | hbT
      · exact hmE.metaCast.tr_defeq (p := a) trivial hΔr htra htrb'
          (hcohA.top a' b' htra htrb') haT
      · exact (hmE.metaCast.tr_defeq (p := a) trivial hΔr htrb' htra
          (hcohA.top b' a' htrb' htra) hbT).symm
  · exact absurd rfl hne2

/-! ## 3. Master `TcLowerCicInvH` Assembly (`tcLowerCicInvH_of_compiled_and_plug`) -/

private theorem sfUnivTcInvH_litEq_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_lit_eq" lkLitEqSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {l1 l2 : BitVec 64} {v1 v2 : LkLiteral} {m : Mem 64} {Q : Post [i32]}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (h1 : LiveLitIn H l1 v1) (h2 : LiveLitIn H l2 v2)
    (hQ : ∀ r m', sfUnivTcInvH cfg H Fr Δ lps k m' → (r ≠ 0#32 → v1 = v2) → Q (r, ()) m') :
    Γext "lk_lit_eq" t3 [i32] (cfg.pool, l1, l2, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkLitEqSpec]
  have hwfH := hm.2.1
  by_cases heq : l1 = l2
  · rw [ite_eq_left heq]; rw [heq] at h1
    exact hQ 1#32 m hm fun _ => liveLitIn_func hwfH h1 h2
  · rw [ite_eq_right heq]
    obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjsM⟩ := sfUnivTcInvH_objs_mem hm
    have hLit1 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h1
    have hLit2 := lkHeapObjsMem_to_literalMemAt hdom hwfO hObjsM h2
    have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hm.2.2.2.1.1 hObjsM
    cases v1 <;> cases v2
    · rename_i n1 n2
      rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, hn1⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, hn2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_left ht1]
      dsimp only [lkNatBeqSpec]
      obtain ⟨Rnp, hRnp⟩ := hNC.1 np1 np2 n1 n2 hn1 hn2
      refine ⟨n1, n2, Rnp, hRnp, ?_⟩
      by_cases hne : n1 = n2
      · subst hne; exact hQ _ m hm fun _ => rfl
      · rw [ite_eq_right hne, ite_eq_right (by intro hc; exact hc rfl)]
        exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, np1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, np1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]
      exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, _⟩
      rcases hLit2 with ⟨hns2, hdr2, np2, R2, ht2, hm2, _⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, np2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_left (by rw [ht1, ht2]; decide)]
      exact hQ 0#32 m hm fun hc => absurd rfl hc
    · rename_i s1 s2
      rcases hLit1 with ⟨hns1, hdr1, sp1, R1, ht1, hm1, hs1⟩
      rcases hLit2 with ⟨hns2, hdr2, sp2, R2, ht2, hm2, hs2⟩
      refine ⟨hns1, hns2, hdr1, hdr2, sp1, sp2, R1, R2, hm1, hm2, ?_⟩
      rw [ite_eq_right (by rw [ht1, ht2]; simp), ite_eq_right (by rw [ht1]; decide)]
      dsimp only [lkStringEqSpec]
      by_cases hsp : sp1 = sp2
      · rw [ite_eq_left hsp]; subst hsp
        have hsEq : s1 = s2 := by
          rcases hs1 with ⟨hl1, _, hms1⟩; rcases hs2 with ⟨hl2, _, hms2⟩
          have hlenEq : s1.length = s2.length := by
            have hl1' := loadVal_cell64 (by fperm hms1 :
              (cell64 (sp1 + 8#64) (BitVec.ofNat 64 (s1.length + 1)) ⋆ _) m)
            have hl2' := loadVal_cell64 (by fperm hms2 :
              (cell64 (sp1 + 8#64) (BitVec.ofNat 64 (s2.length + 1)) ⋆ _) m)
            rw [hl1'] at hl2'
            have hbv := congrArg BitVec.toNat (Option.some.inj hl2')
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hbv; omega
          apply List.ext_getElem hlenEq; intro i hi1 hi2
          obtain ⟨_, ha⟩ := bytes_get_cell hi1 (by omega)
            (by fperm hms1 : (bytes (sp1 + 32#64) s1 ⋆ _) m)
          obtain ⟨_, hb⟩ := bytes_get_cell hi2 (by omega)
            (by fperm hms2 : (bytes (sp1 + 32#64) s2 ⋆ _) m)
          have h8 := loadVal_cell (t := i8) (by decide) ha
          have h8' := loadVal_cell (t := i8) (by decide) hb
          rw [h8] at h8'; exact UInt8.eq_of_toBitVec_eq (Option.some.inj h8')
        subst hsEq; exact hQ 1#32 m hm fun _ => rfl
      · rw [ite_eq_right hsp]
        refine ⟨s1, s2, hs1, hs2, hQ _ m hm fun hne => ?_⟩
        cases hbe : (s1 == s2) with
        | true => rw [beq_iff_eq.mp hbe]
        | false => rw [hbe] at hne; exact absurd rfl hne

private theorem sfUnivTcInvH_tag_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_obj_tag" lkObjTagSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {e : BitVec 64} {eE : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ t m', sfUnivTcInvH cfg H Fr Δ lps k m' →
      (t = 3#32 → ∃ uE, eE = .sort uE) →
      (t = 10#32 → ∃ md ch, eE = .mdata md ch) →
      (t = 6#32 → ∃ nm dom b bi, eE = .lam nm dom b bi) →
      (t = 7#32 → ∃ nm dom b bi, eE = .forallE nm dom b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 11#32 → ∃ sn idx pe, eE = .proj sn idx pe) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) →
      (t = 1#32 → ∃ id, eE = .fvar id) →
      (t = 9#32 → ∃ l, eE = .lit l) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨
        t = 9#32 ∨ t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
        ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      Q (t, ()) m') :
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkObjTagSpec]
  obtain ⟨o, ho, ht⟩ := liveExprIn_hdr_tag_c he
  rw [ite_eq_right (by simp [(hm.2.1 e o ho).2])]
  obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (sfUnivTcInvH_to_liveHeapInv hm) ho
  have toN : ∀ {n : Nat}, n < 256 → o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n →
      lkExprTag eE = n := fun hn heq => ht ▸ (bv8_sw32_eq_ofNat_c o.hdr.tag hn).mp heq
  refine ⟨o.hdr, R, hR, hQ (o.hdr.tag.setWidth 32) m hm
    (fun h => by have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, _, rfl⟩)
    (fun h => by
      have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
    (fun h => by have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (fun h => by have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
    (by
      cases eE with
      | letE nm ty v b nd => exact Or.inr ⟨nm, ty, v, b, nd, rfl⟩
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        exact Or.inl (bv8_sw32_disj11_c (by simp [ht, lkExprTag])))⟩

private theorem sfUnivTcInvH_tag_lit_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_obj_tag" lkObjTagSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {l : BitVec 64} {lE : LkLiteral} {m : Mem 64} {Q : Post [i32]}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (hl : LiveLitIn H l lE)
    (hQ : ∀ t m', sfUnivTcInvH cfg H Fr Δ lps k m' →
      (t = 0#32 → ∃ n, lE = .natVal n) → (t = 1#32 → ∃ s, lE = .strVal s) → Q (t, ()) m') :
    Γext "lk_obj_tag" t1 [i32] (l, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkObjTagSpec]
  cases lE with
  | natVal n =>
    rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · rw [ite_eq_right (by simp [hns])]
      obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (sfUnivTcInvH_to_liveHeapInv hm) ho
      exact ⟨o.hdr, R, hR, hQ _ m hm (fun _ => ⟨n, rfl⟩) (fun h1 => by
        have := (bv8_sw32_eq_ofNat_c o.hdr.tag (by decide)).mp h1; omega)⟩
    · cases hp
  | strVal s =>
    rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
    · rw [ite_eq_right (by simp [hns])]
      obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_hdr (sfUnivTcInvH_to_liveHeapInv hm) ho
      exact ⟨o.hdr, R, hR, hQ _ m hm (fun h0 => by
        have := (bv8_sw32_eq_ofNat_c o.hdr.tag (by decide)).mp h0; omega) (fun _ => ⟨s, rfl⟩)⟩
    · cases hp

private theorem sfUnivTcInvH_ctorGet_ok {cfg : SfUnivTcCfg} {Γext : Env}
    (hSpec : Γext.Has "lk_ctor_get" lkCtorGetSpec)
    {H : LkHeapMap} {Fr : SfUnivTcFrame} {Δ : VLCtx} {lps : List LkName} {k : Nat}
    {o : BitVec 64} {eE : LkExpr} {idx : BitVec 32} {m : Mem 64} {Q : Post t1}
    (hm : sfUnivTcInvH cfg H Fr Δ lps k m) (he : LiveExprIn H o eE)
    (hi : idx.toNat < lkExprNumObjFields eE)
    (hQ : ∀ val m', sfUnivTcInvH cfg H Fr Δ lps k m' →
      (∀ {S}, HeapClosed H S → S o → S val) →
      (idx = 0#32 → ∀ uE, eE = .sort uE → LiveLevelIn H val uE) →
      (idx = 0#32 → ∀ l, eE = .lit l → LiveLitIn H val l) →
      (idx = 1#32 → ∀ md ch, eE = .mdata md ch → LiveExprIn H val ch) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H val f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H val a) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H val b) →
      (idx = 2#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val ve) →
      (idx = 3#32 → ∀ nm ty ve b nd, eE = .letE nm ty ve b nd → LiveExprIn H val b) →
      (idx = 0#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNameIn H val sn) →
      (idx = 1#32 → ∀ sn i pe, eE = .proj sn i pe → LiveNatIn H val i) →
      (idx = 2#32 → ∀ sn i pe, eE = .proj sn i pe → LiveExprIn H val pe) →
      Q (val, ()) m') :
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False) := by
  apply hSpec; dsimp only [lkCtorGetSpec]
  obtain ⟨obj, objs, sc, ho, hpay, hlen, hc⟩ := liveExprIn_ctor_obj_c he
  have hi' : idx.toNat < objs.length := by rw [hlen]; exact hi
  obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (sfUnivTcInvH_to_liveHeapInv hm) ho hpay hi'
  have hcl : ∀ {S}, HeapClosed H S → S o → S (objs[idx.toNat]'hi') := fun hC hSo =>
    hC o _ hSo (Or.inl ⟨lkExprTag eE, objs, sc, hc, List.getElem_mem hi'⟩)
  refine ⟨objs[idx.toNat]'hi', R, hR, hQ _ m hm hcl
    (fun h _ heq => by subst heq; rcases he with ⟨_, hc', hu, _⟩
                       exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hu)
    (fun h _ heq => by subst heq; rcases he with ⟨_, hc', hl⟩
                       exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hl)
    (fun h _ _ heq => by subst heq; rcases he with ⟨_, _, hc', _, hch⟩
                         exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hch)
    (fun h _ _ heq => by subst heq; rcases he with ⟨_, _, hc', hf, _⟩
                         exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hf)
    (fun h _ _ heq => by subst heq; rcases he with ⟨_, _, hc', _, ha⟩
                         exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ ha)
    (fun h _ _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, hc', _, ht, _⟩
                             exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ ht)
    (fun h _ _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, hc', _, _, hb⟩
                             exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hb)
    (fun h _ _ _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, _, hc', _, _, hv, _⟩
                               exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hv)
    (fun h _ _ _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, _, hc', _, _, _, hb⟩
                               exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hb)
    (fun h _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, hc', hsn, _, _⟩
                           exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hsn)
    (fun h _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, hc', _, hidx, _⟩
                           exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hidx)
    (fun h _ _ _ heq => by subst heq; rcases he with ⟨_, _, _, hc', _, _, hpe⟩
                           exact h ▸ ctor_objs_eq_c ho hpay hc' ▸ hpe)⟩

/-- **Master `TcLowerCicInvH` Assembly (`tcLowerCicInvH_of_sf2a1_sf2a2`)**:
Directly discharges:
- ALL `13/13` structural `inv_*` obligations of `TcLowerCicInvH` on `sfUnivTcInvH cfg`,
- ALL `12` read-only/non-freeing `Runtime`/`Core` externs from REAL compiled `SF-2a1` + `SF-2b2`
  (`SfUnivCompiledCoreSpecs Γext` + `specFramed lkExprEqvSpec`),
- ALL `8` same-heap `SF-2a2` externs (`syncEnv_ok`, `isEagerReduce_ok`, `toProjIdx_ok`,
  `isQuotInit_ok`, `isStrOfList_ok`, `isLetFvar_ok`, `isNatZero_sound`, `mapFind_whnf_sound`)
  DIRECTLY from REAL merged `SF-2a2`'s `SfTcLowerCicEnvBundle` (inhabited by
  `sfTcLowerCicEnvBundle_compiled` on the `801`-fn compiled `sfLowerCompiledEnv Ψ`!),
composing cleanly with `SfC3CoreRcAllocBridge` (`6` RC/alloc Core externs) and
`Sf2a2MutCastEdgeAdapter` (`15` mutating / `FreshOwnedH` / 19-rule-cast edge externs)! -/
theorem tcLowerCicInvH_of_sf2a1_sf2a2
    {InBound : Nat → Prop} {bud : VBudget} (cfg : SfUnivTcCfg) (cfg2a2 : SfTcConfig)
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {v : Nat → Nat} {okV : List LkName → Prop} {Ψ : CodeSpecEnv} {Γext : Env}
    (hmE : TcCastMeta InBound bud cfg.env oc cfg.lkenv)
    (hCfg2a2 : cfg2a2.rt = cfg.rt ∧ cfg2a2.pool = cfg.pool ∧ cfg2a2.envP = cfg.envP ∧
      cfg2a2.st = cfg.st ∧ cfg2a2.tc = cfg.tc)
    (hCore : SfUnivCompiledCoreSpecs Γext)
    (hEqvFr : Γext.Has "lk_expr_eqv" (specFramed lkExprEqvSpec))
    (h2a2 : SfTcLowerCicEnvBundle cfg2a2 cfg.env cfg.lkenv Ψ Γext)
    (hInv2a2 : Sf2a2ToSfC2InvBridge SfUnivTcFrame cfg2a2 cfg.env cfg.lkenv Ψ (sfUnivTcInvH cfg))
    (hb13 : SfCastB13Bridge InBound bud cfg.env oc cfg.lkenv v)
    (hHeapB : ∀ H Fr Δ lps k m, sfUnivTcInvH cfg H Fr Δ lps k m →
      LkHeapLevelsBound InBound bud cfg.env lps v H)
    (hRcBr : SfC3CoreRcAllocBridge SfUnivTcFrame InBound bud cfg.env oc cfg.lkenv v okV
      cfg.rt cfg.pool (sfUnivTcInvH cfg) Γext)
    (hMut2a2 : Sf2a2MutCastEdgeAdapter SfUnivTcFrame InBound bud cfg.env oc cfg.lkenv v okV
      cfg.rt cfg.pool cfg.st cfg.tc (sfUnivTcInvH cfg) Γext) :
    TcLowerCicInvH SfUnivTcFrame InBound bud cfg.env oc cfg.lkenv v okV
      cfg.rt cfg.pool cfg.st cfg.tc (sfUnivTcInvH cfg) cfg.M Γext where
  inv_mono := sfUnivTcInvH_mono
  inv_wf := sfUnivTcInvH_wf
  inv_noDangling := sfUnivTcInvH_noDangling
  inv_mdata_le := sfUnivTcInvH_mdata_le
  inv_ptrs := fun _ _ _ _ _ _ hm => sfUnivTcInvH_ptrs hm
  inv_err := fun _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, err, _, _, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep; exact ⟨err, _, by fperm hsep⟩
  inv_hooks := fun _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, hk0, _, _, _, _, _, _, _, _, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep; exact ⟨hk0, _, by fperm hsep⟩
  inv_eager := fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
      hsh, hfl, hch, hlp, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨er, _, by fperm hsep, fun v' m' hm' =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, v', err, dp,
        hsh, hfl, hch, hlp, by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_lparams := fun H Fr Δ lpsOld lpsNew lpNew k m ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      sh, sn, lpP, prevLp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
      hsh, hfl, hch, hprevLp, hsep⟩ hlpNew hcase => by
    unfold lkTcFieldsMem at hsep
    have hchNew : LiveVLCtxChainIn cfg.env cfg.lkenv lpsNew H sh Δ := by
      rcases hcase with rfl | rfl
      · simp only [VLCtx.empty, LiveVLCtxChainIn] at hch ⊢; exact hch
      · exact hch
    refine ⟨prevLp, _, by fperm hsep, liveLpsIn_liveObjAtH_c hprevLp,
      fun m1 hm1 => ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        sh, sn, lpP, lpNew, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
        hsh, hfl, hchNew, hlpNew, by unfold lkTcFieldsMem; fperm hm1⟩,
      fun H' S' k' m2 hfp hSprev hle ⟨h1', h2', h3', h4', h5', h6', h7', h8',
          sh', sn', lpP', curLp, rd', mrd', fl', d1', d2', dn', hk0', nm', ds', er', err', dp',
          hsh', hfl', hch', _, hsep'⟩ => by
        unfold lkTcFieldsMem at hsep'
        have hchOld : LiveVLCtxChainIn cfg.env cfg.lkenv lpsOld H' sh' Δ := by
          rcases hcase with rfl | rfl
          · simp only [VLCtx.empty, LiveVLCtxChainIn] at hch' ⊢; exact hch'
          · exact hch'
        exact ⟨curLp, _, by fperm hsep', fun m3 hm3 =>
          ⟨h1', h2', h3', h4', h5', h6', h7', h8',
            sh', sn', lpP', prevLp, rd', mrd', fl', d1', d2', dn', hk0', nm', ds', er', err', dp',
            hsh', hfl', hchOld, liveLpsIn_mono_on hle hfp.1 hSprev hprevLp,
            by unfold lkTcFieldsMem; fperm hm3⟩⟩⟩
  inv_fuel := fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
      hsh, hfl, hch, hlp, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨fl, _, by fperm hsep, hfl, fun hfl0 m' hm' =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        sh, sn, lpP, lp, rd, mrd, fl - 1#64, d1, d2, dn, hk0, nm, ds, er, err, dp,
        hsh, by rw [bv64_sub1_toNat_c hfl0]; exact Nat.le_refl _, hch, hlp,
        by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_rec := fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
      hsh, hfl, hch, hlp, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨rd, mrd, fl, _, by fperm hsep, hfl, fun _ hfl0 m1 hm1 =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        sh, sn, lpP, lp, rd + 1#64, mrd, fl - 1#64, d1, d2, dn, hk0, nm, ds, er, err, dp,
        hsh, by rw [bv64_sub1_toNat_c hfl0]; exact Nat.le_refl _, hch, hlp,
        by unfold lkTcFieldsMem; fperm hm1⟩⟩
  inv_rec_exit := fun _ _ _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
      hsh, hfl, hch, hlp, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨rd, _, by fperm hsep, fun m' hm' =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        sh, sn, lpP, lp, rd - 1#64, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
        hsh, hfl, hch, hlp, by unfold lkTcFieldsMem; fperm hm'⟩⟩
  inv_lctx_save := fun H Fr Δ lps k m ⟨_, _, _, _, _, _, _, _,
      sh, sn, lpP, lp, rd, mrd, fl, d1, d2, dn, hk0, nm, ds, er, err, dp,
      hsh, _, hch, _, hsep⟩ => by
    unfold lkTcFieldsMem at hsep
    refine ⟨sh, sn, _, by fperm hsep, liveVLCtxChainIn_liveObjAtH_c hch, ?_, ?_⟩
    · intro H' S' k' m' hfp hSsh hle ⟨h1', h2', h3', h4', h5', h6', h7', h8',
        cur, oldN, lpP', lp', rd', mrd', fl', d1', d2', dn', hk0', nm', ds', er', err', dp',
        hcur, hfl', _, hlp', hsep'⟩
      unfold lkTcFieldsMem at hsep'
      have hcurEq : cur = sh := hcur.trans hsh.symm
      exact ⟨cur, oldN, _, by fperm hsep', hcurEq ▸ lkLctxScopeExtH_refl H' S' sh, fun m'' hm'' =>
        ⟨h1', h2', h3', h4', h5', h6', h7', h8',
          sh, sn, lpP', lp', rd', mrd', fl', d1', d2', dn', hk0', nm', ds', er', err', dp',
          hsh, hfl', liveVLCtxChainIn_mono_on hle hfp.1 hSsh hch, hlp',
          by unfold lkTcFieldsMem; fperm hm''⟩⟩
    · intro H' S' Δ' k' m' hfp hSsh hle ⟨h1', h2', h3', h4', h5', h6', h7', h8',
        cur, oldN, lpP', lp', rd', mrd', fl', d1', d2', dn', hk0', nm', ds', er', err', dp',
        _, hfl', _, hlp', hsep'⟩
      unfold lkTcFieldsMem at hsep'
      exact ⟨cur, oldN, _, by fperm hsep', fun _ m'' hm'' =>
        ⟨h1', h2', h3', h4', h5', h6', h7', h8',
          sh, sn, lpP', lp', rd', mrd', fl', d1', d2', dn', hk0', nm', ds', er', err', dp',
          hsh, hfl', liveVLCtxChainIn_mono_on hle hfp.1 hSsh hch, hlp',
          by unfold lkTcFieldsMem; fperm hm''⟩⟩
  -- 6 RC/alloc Core externs (`SfC3CoreRcAllocBridge`)
  inc_ok := hRcBr.inc_ok
  dec_scalar_ok := fun _ _ _ _ _ _ _ hm hQ => sfUnivTcInvH_dec_scalar_ok hCore.decExt hm hQ
  dec_drop_ok := hRcBr.dec_drop_ok
  -- Real merged `SF-2a2` externs (`SfTcLowerCicEnvBundle` + `Sf2a2MutCastEdgeAdapter`)
  setErr_ok := hMut2a2.setErr_ok
  syncEnv_ok := fun _ _ _ _ _ _ _ hm hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    rw [← hCfg2a2.2.2.2.2]
    exact h2a2.syncEnv_ok hm2 fun m' hm' _ => hQ m' (hBack m' hm')
  -- Read-only Runtime/Core externs directly from `SfUnivCompiledCoreSpecs`!
  hasLooseBvars_ok := fun _ _ _ _ _ _ eE m Q hm he hQ => by
    apply hCore.rtCore.hasLooseBvars_has; dsimp only [lkExprHasLooseBVarsSpec, lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (sfUnivTcInvH_to_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ _ m hm fun hr0 => by
      by_cases hz : lkDataLooseBVarRange eE.data = 0
      · exact hz
      · rw [ite_eq_left hz] at hr0; cases hr0⟩
  hasFvar_ok := fun _ _ _ _ _ _ eE m Q hm he hQ => by
    apply hCore.rtCore.hasFvar_has; dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
    obtain ⟨hdr, R, hR⟩ := lkLiveHeapInv_extract_expr_data (sfUnivTcInvH_to_liveHeapInv hm) he
    exact ⟨hdr, eE.data, R, hR, hQ _ m hm⟩
  mapInsert_ok := hMut2a2.mapInsert_ok
  psetInsert_ok := hMut2a2.psetInsert_ok
  isLetFvar_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    rw [← hCfg2a2.2.2.2.2]
    exact h2a2.isLetFvar_ok hm2 he fun r m' hm' => hQ r m' (hBack m' hm')
  isEagerReduce_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    exact h2a2.isEagerReduce_ok hm2 he fun r m' hm' => hQ r m' (hBack m' hm')
  isQuotInit_ok := fun _ _ _ _ _ envP m _ hm ⟨R4, hCell⟩ hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    have hEqP : envP = cfg2a2.envP := by
      have h1 := loadVal_cell64 hCell
      have hC2 : ∃ R', (cell64 (cfg.st + 16#64) cfg.envP ⋆ R') m := by
        rcases hm with ⟨_, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
        unfold lkTcStateHdrMem at hsep; exact ⟨_, by fperm hsep⟩
      obtain ⟨_, hC2'⟩ := hC2
      have h2 := loadVal_cell64 hC2'
      rw [h1] at h2; exact (Option.some.inj h2).trans hCfg2a2.2.2.1.symm
    subst hEqP
    exact (h2a2.isQuotInit_ok hm2 fun qi m' hm' hqi => hQ qi m' (hBack m' hm') hqi).1
  toProjIdx_ok := fun _ _ _ _ _ _ _ _ _ hm hn hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    exact h2a2.toProjIdx_ok hm2 hn fun idx m' hm' hidx => hQ idx m' (hBack m' hm') hidx
  natSizeInBytes_ok := fun _ _ _ _ _ _ nV m Q hm hn hQ => by
    apply hCore.rtCore.natSizeInBytes_has; dsimp only [lkNatSizeInBytesSpec]
    obtain ⟨R, hR⟩ := lkLiveHeapInv_to_natMem (sfUnivTcInvH_to_liveHeapInv hm) hm.2.2.2.1.1 hn
    exact ⟨nV, R, hR, hQ _ m hm⟩
  checkNatSize_ok := hMut2a2.checkNatSize_ok
  isStrOfList_ok := fun _ _ _ _ _ _ _ _ _ hm hs hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    exact h2a2.isStrOfList_ok hm2 hs fun r m' hm' => hQ r m' (hBack m' hm')
  getAppFn_ok := fun _ _ _ _ _ _ eE m Q hm he hQ => by
    apply hCore.rtCore.getAppFn_has; dsimp only [lkExprGetAppFnSpec]
    obtain ⟨hd, hsp, hhd⟩ := lkLiveHeapInv_to_appSpineMem (sfUnivTcInvH_to_liveHeapInv hm) he
    exact ⟨hd, lkExprAppNumArgs eE, hsp, hQ hd m hm ⟨_, hhd⟩⟩
  tag_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => sfUnivTcInvH_tag_ok hCore.rtCore.tag_has hm he hQ
  tag_lit_ok := fun _ _ _ _ _ _ _ _ _ hm hl hQ =>
    sfUnivTcInvH_tag_lit_ok hCore.rtCore.tag_has hm hl hQ
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ hm he hi hQ =>
    sfUnivTcInvH_ctorGet_ok hCore.rtCore.ctorGet_has hm he hi hQ
  ctorGet_litNat_ok := fun _ _ _ _ _ l n m Q hm hl hQ => by
    apply hCore.rtCore.ctorGet_has; dsimp only [lkCtorGetSpec]
    rcases hl with ⟨nv, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hnv⟩
    · obtain ⟨R, hR⟩ := lkLiveHeapInv_extract_ctor_field (sfUnivTcInvH_to_liveHeapInv hm) ho hpay
        (idx := 0#32) (by simp)
      exact ⟨nv, R, hR, hQ nv m hm hnv⟩
    · cases hp
  normZero_ok := fun H S Fr Δ lps k u uE m Q hm _ hu hQ => by
    apply hCore.rtCore.normZero_has
    dsimp only [lkLevelNormalizesToZeroSpec, lkLevelIsAlwaysZeroSpec]
    obtain ⟨regs, live, addrs, mObjs, mRest, _, hdom, hwfO, hmObjs, hsep, hRepack⟩ :=
      sfUnivTcInvH_split_multiHeap hm
    have hsepR : (MultiHeapInv cfg.rt regs live ⋆ (Eq mObjs ⋆ Eq mRest)) m := by fperm hsep
    obtain ⟨mA, mBC, huA, hdA, hA, hBC⟩ := sep_iff.mp hsepR
    obtain ⟨mB, mC, huBC, hdBC, hB, hC⟩ := sep_iff.mp hBC; subst hB; subst hC
    have hsplit : (MultiHeapInv cfg.rt regs live ⋆ Eq (mObjs.union mRest)) m :=
      sep_iff.mpr ⟨mA, mObjs.union mRest, huBC ▸ huA, huBC ▸ hdA, hA, rfl⟩
    have hObjsR : (lkHeapObjsMem H addrs ⋆ Eq mRest) (mObjs.union mRest) :=
      sep_iff.mpr ⟨mObjs, mRest, rfl, hdBC, hmObjs, rfl⟩
    refine ⟨LiveNatIn H, uE, regs, live, mObjs.union mRest, hsplit,
      lkHeapObjsMem_to_levelMemAt hdom hwfO hObjsR hu, fun res regs' m' _ hm' hres => ?_⟩
    have hm'Back : (MultiHeapInv cfg.rt regs' live ⋆ Eq mObjs ⋆ Eq mRest) m' := by
      obtain ⟨mA', mR', hu', hd', hA', hR'⟩ := sep_iff.mp hm'; subst hR'
      have h0 : (MultiHeapInv cfg.rt regs' live ⋆ (Eq mObjs ⋆ Eq mRest)) m' :=
        sep_iff.mpr ⟨mA', mObjs.union mRest, hu', hd', hA',
          sep_iff.mpr ⟨mObjs, mRest, rfl, hdBC, rfl, rfl⟩⟩
      fperm h0
    refine hQ res H m' (borrowStepH_refl S H) (hRepack regs' m' hm'Back) fun hne2 hne0 u' htr => ?_
    rcases hres with rfl | rfl
    · cases hz : uE.isAlwaysZero with
      | true => exact lkLevel_isAlwaysZero_toVLevel hz htr
      | false => rw [hz] at hne0; exact absurd rfl hne0
    · exact absurd rfl hne2
  levelEquiv_ok := hRcBr.levelEquiv_ok
  checkLevel_ok := hMut2a2.checkLevel_ok
  levelMkSucc_ok := hRcBr.levelMkSucc_ok
  exprMkSort_ok := hRcBr.exprMkSort_ok
  exprEqv_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm _ ha hb hQ =>
    sfUnivTcInvH_exprEqv_ok hmE hEqvFr hm ha hb hQ
  litEq_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
    sfUnivTcInvH_litEq_ok hCore.rtCore.litEq_has hm h1 h2 hQ
  litType_ok := hRcBr.litType_ok
  lctxFindDeclFvar_ok := hMut2a2.lctxFindDeclFvar_ok
  lctxWhnfFvar_ok := hMut2a2.lctxWhnfFvar_ok
  mapFind_whnf_sound :=
    fun H S Fr Δ lps k mp e e' A m Q _ hm _ hmp ⟨eE, hde, _, _, htre⟩ hT hQ => by
    obtain ⟨fvSt, hm2, hnsyn, hBack⟩ := hInv2a2.to_2a2 hm
    have hHB := hHeapB H Fr Δ lps k m hm
    have hstCell : ∃ R1, (cell64 cfg2a2.tc cfg.st ⋆ R1) m :=
      hCfg2a2.2.2.2.2 ▸ (sfUnivTcInvH_ptrs hm).1
    rw [← hCfg2a2.1, ← hCfg2a2.2.1]
    exact h2a2.mapFind_whnf_sound hm2 hnsyn hstCell hmp hde htre (hb13.hasType_to13 hT)
      fun hit m' hm' hhit =>
        hQ hit H m' (borrowStepH_refl S H) (hBack m' hm') fun h2 h0 => by
          obtain ⟨r', ⟨rE, hdr, htrR⟩, hdeq⟩ := hhit h2 h0
          have hlcR := hb13.lc_of_live hdr htrR
          have heOk := hb13.tr_term_levels_ok (hHB e eE hde).1 htre
          have hrOk := hb13.tr_term_levels_ok (hHB hit rE hdr).1 htrR
          have hAOk := hb13.hasType_type_levels_ok heOk (hb13.hasType_to13 hT)
          exact ⟨r', ⟨rE, hdr, hlcR, hb13.coh_of_live hdr hlcR htrR, htrR⟩,
            hb13.of13 heOk hrOk hAOk hdeq⟩
  mapFind_infer_sound := hMut2a2.mapFind_infer_sound
  mapFind_infer_sort_sound := hMut2a2.mapFind_infer_sort_sound
  psetContains_defEq_sound := hMut2a2.psetContains_defEq_sound
  unfoldDef_sound := hMut2a2.unfoldDef_sound
  accel_sound := hMut2a2.accel_sound
  isBoolTrue_sound := hMut2a2.isBoolTrue_sound
  isNatZero_sound := fun _ _ _ _ _ _ _ _ _ _ hm ⟨eE, hde, _, _, htre⟩ hQ => by
    obtain ⟨fvSt, hm2, _, hBack⟩ := hInv2a2.to_2a2 hm
    exact h2a2.isNatZero_sound hm2 hde fun r m' hm' hnz =>
      hQ r m' (hBack m' hm') fun hr0 => hnz hr0 _ ⟨eE, hde, htre⟩
  isNatSucc_sound := hMut2a2.isNatSucc_sound
  strLitToCtor_sound := hMut2a2.strLitToCtor_sound

/-- **Direct `SF-2a1` `248`-Fn Zero-Mock Compiled Acceptance Bridge
(`sf2a1_runtimePart_compiled_bridge`):**
Exposes `SF-2a1`'s closed `248`-fn compiled C0 `lkUnivRtCoreEnv_specs` and
`lkUnivTcCicRuntimePart_compiled`, alongside `SF-C2`'s `nv_sf2a1_pinned_inv_lctx_save` and
`nv_accepts_sf2a1_lkUnivTcZoneInv`. -/
theorem sf2a1_runtimePart_compiled_bridge (cfg : LkUnivTcCfg)
    (hTrDefEq : ∀ {lps Δ e e1 e2 T}, cfg.env.CtxWF lps.length Δ.toVCtx →
      TrExprS cfg.env cfg.lkenv lps Δ e e1 → TrExprS cfg.env cfg.lkenv lps Δ e e2 →
      cfg.env.HasType lps.length Δ.toVCtx e1 T → cfg.env.IsDefEq lps.length Δ.toVCtx e1 e2 T)
    (hLit : EnvLitTypesOk cfg.env) :
    TableImpl lkUnivRtCoreEnv lkUnivRtCoreMod.fns lkUnivRtCoreSpecsTable ∧
    LkRuntimeCoreSpecs lkUnivRtCoreEnv ∧
    TcLowerCicRuntimePart cfg (lkUnivTcZoneInv cfg) lkUnivRtCoreEnv :=
  ⟨lkUnivRtCoreMod_tableImpl, lkUnivRtCoreEnv_specs,
    lkUnivTcCicRuntimePart_compiled cfg hTrDefEq hLit⟩

/-! ## 4. Constructive Positive Concrete Finite-`Mem 64` Non-Vacuity Witness -/

/-- **Non-Vacuity Witness (`nv_sf2a1_sf2a2_compiled_and_tcLowerCicInvH_inhabited`, `[P0-5]`):**
Simultaneously witnesses:
1. REAL `SF-2a1` + `SF-2a2` zero-mock compiled `801`-fn `sfLowerCompiledEnv sfMissCodeSpecEnv`
   satisfying BOTH `LkRuntimeCoreSpecs` AND `SfTcLowerCicEnvBundle` (via
   `sf2a1_sf2a2_compiled_unified_bridge` on `Spec.VEnv.empty`!),
2. Genuine `Sf2a2ToSfC2InvBridge` inhabited on `SfTcCicInvAt ∧ LkNoNonMissingSyntaxMData`,
3. Concrete finite-`Mem 64` `SfC3CoreRcAllocBridge`, `Sf2a2MutCastEdgeAdapter`, and `TcLowerCicInvH`
   with non-empty live heap `H0` containing `LiveExprIn H0 sortPtr (.sort .zero)`! -/
theorem nv_sf2a1_sf2a2_compiled_and_tcLowerCicInvH_inhabited (ro : RoState)
    (cfg2a2 : SfTcConfig) (hMeta : SfTcCicEnvMeta Spec.VEnv.empty {}) :
    (LkRuntimeCoreSpecs (sfLowerCompiledEnv sfMissCodeSpecEnv) ∧
      SfTcLowerCicEnvBundle cfg2a2 Spec.VEnv.empty {} sfMissCodeSpecEnv
        (sfLowerCompiledEnv sfMissCodeSpecEnv) ∧
      Sf2a2ToSfC2InvBridge UnivTcCicEnvWpBase.SfFVarStore cfg2a2 Spec.VEnv.empty {}
        sfMissCodeSpecEnv
        (fun H fvSt Δ lps k m =>
          SfTcCicInvAt cfg2a2 Spec.VEnv.empty {} sfMissCodeSpecEnv fvSt H Δ lps k m ∧
          ∀ m'', SfTcCicInvAt cfg2a2 Spec.VEnv.empty {} sfMissCodeSpecEnv fvSt H Δ lps k m'' →
            UnivTcCicRuntimeWpBase.LkNoNonMissingSyntaxMData (LiveNatIn H) m'')) ∧
    (∃ (budC : VBudget) (rt pool st tc sortPtr : BitVec 64) (H0 : LkHeapMap)
      (S0 : BitVec 64 → Prop) (m0 : Mem 64)
      (invH : LkHeapMap → (Mem 64 → Prop) → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (Γext : Env),
      let okV : List LkName → Prop :=
        fun lps => ∃ us : List Nat, us.length = lps.length ∧ (∀ u ∈ us, u ≤ 6) ∧
          (fun _ => 0) = fun i => us.getD i 0
      invH H0 emp .empty [] 0 m0 ∧
      LiveFootprint H0 S0 ∧ S0 sortPtr ∧ LiveExprIn H0 sortPtr (.sort .zero) ∧
      SfC3CoreRcAllocBridge (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool invH Γext ∧
      Sf2a2MutCastEdgeAdapter (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH Γext ∧
      TcLowerCicInvH (Mem 64 → Prop) (fun k => k ≤ 8) budC Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) {} (fun _ => 0) okV rt pool st tc invH 0 Γext) := by
  obtain ⟨_, hRtC, hEnvC, _⟩ :=
    sf2a1_sf2a2_compiled_unified_bridge ro sfMissCodeSpecEnv sfMissCodeSpecEnv_mono cfg2a2
      Spec.VEnv.empty {} hMeta
  have hInvBr : Sf2a2ToSfC2InvBridge UnivTcCicEnvWpBase.SfFVarStore cfg2a2 Spec.VEnv.empty {}
      sfMissCodeSpecEnv
      (fun H fvSt Δ lps k m =>
        SfTcCicInvAt cfg2a2 Spec.VEnv.empty {} sfMissCodeSpecEnv fvSt H Δ lps k m ∧
        ∀ m'', SfTcCicInvAt cfg2a2 Spec.VEnv.empty {} sfMissCodeSpecEnv fvSt H Δ lps k m'' →
          UnivTcCicRuntimeWpBase.LkNoNonMissingSyntaxMData (LiveNatIn H) m'') :=
    { to_2a2 := fun {H Fr Δ lps k m} ⟨hm2, hns⟩ =>
        ⟨Fr, hm2, hns m hm2, fun m' hm' => ⟨hm', hns⟩⟩ }
  obtain ⟨budC, rt, pool, st, tc, _, sortPtr, H0, S0, m0, invAll, Γext, _, _, _,
    hInv0, hfp0, hS0, hSort0, _, _, hCic, _, _, _, _, _⟩ :=
    nv_full_bundle_joint_inhabited ro
  have hc := hCic (fun _ => 0)
  refine ⟨⟨hRtC, hEnvC, hInvBr⟩, budC, rt, pool, st, tc, sortPtr, H0, S0, m0,
    invAll (fun _ => 0), Γext, hInv0 (fun _ => 0), hfp0, hS0, hSort0,
    { inc_ok := hc.inc_ok
      dec_drop_ok := hc.dec_drop_ok
      levelEquiv_ok := hc.levelEquiv_ok
      levelMkSucc_ok := hc.levelMkSucc_ok
      exprMkSort_ok := hc.exprMkSort_ok
      litType_ok := hc.litType_ok },
    { setErr_ok := hc.setErr_ok
      mapInsert_ok := hc.mapInsert_ok
      psetInsert_ok := hc.psetInsert_ok
      checkNatSize_ok := hc.checkNatSize_ok
      checkLevel_ok := hc.checkLevel_ok
      lctxFindDeclFvar_ok := hc.lctxFindDeclFvar_ok
      lctxWhnfFvar_ok := hc.lctxWhnfFvar_ok
      mapFind_infer_sort_sound := hc.mapFind_infer_sort_sound
      unfoldDef_sound := hc.unfoldDef_sound
      accel_sound := hc.accel_sound
      isNatSucc_sound := hc.isNatSucc_sound
      isBoolTrue_sound := hc.isBoolTrue_sound
      mapFind_infer_sound := hc.mapFind_infer_sound
      psetContains_defEq_sound := hc.psetContains_defEq_sound
      strLitToCtor_sound := hc.strLitToCtor_sound },
    hc⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 specFramed
#assert_std3 spec_le_specFramed
#assert_std3 sf_c2_inc_freshOwned_rc2_obstruction
#assert_std3 SfC3CoreRcAllocBridge
#assert_std3 sfUnivTcInvH_dec_nonfree_ok
#assert_std3 sfUnivTcInvH_dec_scalar_ok
#assert_std3 sfUnivTcInvH_exprGetAppNumArgs_ok
#assert_std3 sfUnivTcInvH_exprEqv_ok
#assert_std3 tcLowerCicInvH_of_sf2a1_sf2a2
#assert_std3 sf2a1_runtimePart_compiled_bridge
#assert_std3 nv_sf2a1_sf2a2_compiled_and_tcLowerCicInvH_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTcCic
