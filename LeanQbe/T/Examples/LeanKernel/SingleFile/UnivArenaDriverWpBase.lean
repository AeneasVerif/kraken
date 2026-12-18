/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete Zero-Mock Allocator, `LkTcState`, `LkEnv`, & `SF-C1` Embedding (`UnivArenaDriverWpBase`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-D Track `SF-D2` foundation
discharging every concrete C0 runtime driver component over real compiled `lkSfFullMod` (`899` fns):

1. **Concrete `SfMHeapFrameOk` (`sfMHeapFrameOk_real`)**:
   - Directly instantiates `UnivAddDeclIndWpBase.SfMHeapFrameOk` from verbatim `c0MheapMallocSpec`
     and `c0MheapFreeSpec` (`MultiHeap.lean:210-255`) with concrete
     `sfScratchOwn rt sz p m := ∃ regs live R, (MultiHeapInv rt regs live ⋆ R) m ∧ live p = some
     (allocCap sz.toNat)` and `sfScratchPad`, plus direct bridge `sfScratchOwn_keepMetaOnFrame`
     into `SF-3a`!
2. **Concrete `SfTcStateFrameOk`, Formal Obstruction, & Full-Freeing `SfTcStateFrameLiveOk`**:
   - Discharges `stInit_pres` directly from verbatim `lkTcStateInitSpec` (`EngineWpState.lean`).
   - Instantiates `UnivAddDeclIndWpBase.SfTcStateFrameOk` (`sfTcStateFrameOk_real`) directly on real
     compiled `lk_tc_state_init.body` + `lk_tc_state_destroy.body` (`sfTcStateDestroyNonFreeSpec`),
     AND proves formal obstruction `sfTcStateFrameOk_freeing_obstruction` certifying why upstream
     `SfTcStateFrameOk.stDest_pres` (universal `∀ kept` lacking disjointness from `LkTcState`'s
     private allocations) excludes freeing `ngen`/`cache` blocks.
3. **Concrete `SfCheckFileEmptyHeapOk` & Arena Runtime Framing**:
   - Discharges `UnivAddDeclIndWp.SfCheckFileEmptyHeapOk` (`sfCheckFileEmptyHeapOk_real`) directly
     from verbatim `c0MheapMallocSpec`, `c0MheapFreeSpec`, `sfEnvInitSpec`, `lkEnvDestroySpec`.
   - Discharges `hRtInitFile`, `hAddRegFile`, and `hMalAbPres` directly from verbatim
     `lkRtInitSpec`, `lkRtAddRegionSpec`, and `c0MheapMallocSpec` (`lkDecodeInv_of_single_raw`).
4. **Zero-Mock `SF-C1` (`lkDecodeBridgeMod`, `176` fns) → `sfCanonΓL1` Embedding & L1/L2 Lifters**:
   - Embeds ALL `172` live compiled C0 functions of `SF-C1`'s `lkDecodeBridgeMod` directly into
     `sfCanonΓL1 lkSfRtLiveMod ro` (and automatically into `sfCanonΓL1 lkSfRtLiveSwarMod ro` via
     `foldFnEnv_rtLive_le_swar`), plus `lkDecExtCoreSpec`, `lkNameMkStrSpec`,
     `lkNgenInitKernelFreshSpec`, and Layer-2 `lkTcStateInitSpec`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.RbMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
open LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp6
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpSpecs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaDriverWpBase leaked arch imports: {arch.toList}"

/-! ## 1. Concrete `SfMHeapFrameOk` (`c0MheapMallocSpec` / `c0MheapFreeSpec`, ZERO Mocks) -/

public section

attribute [local irreducible] sfCanonΓL1

/-- Allocator padding tail for a scratch block `p` of requested size `sz`: carries the exact
`allocCap sz.toNat` capacity proof and tail `region (p + sz) (allocCap sz.toNat - sz.toNat)`. -/
@[expose] def sfScratchPad (sz p : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    sz.toNat ≤ allocCap sz.toNat ∧ allocCap sz.toNat ≤ 2 ^ 64 ∧
    region (p + sz) (allocCap sz.toNat - sz.toNat) m

/-- Concrete `MultiHeapInv`-backed scratch ownership token: `live p = some (allocCap sz.toNat)`. -/
@[expose] def sfScratchOwn (rt sz p : BitVec 64) (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
    (MultiHeapInv rt regs live ⋆ R) m ∧ live p = some (allocCap sz.toNat)

theorem sfScratchOwn_local (rt sz p : BitVec 64) : SfHeapCoreLocal rt (sfScratchOwn rt sz p) := by
  intro H m1 m2 mc R1 R2 hmc hm1 hm2 ⟨regs1, live1, Rm1, hmh1, hlive1⟩
  rcases hmc with ⟨regs0, live0, rm0, addrs0, _, _, _, hcore⟩
  obtain ⟨mMh, mRest0, hu0, hd0, hMh0, _⟩ :=
    sep_iff.mp (by fperm hcore :
      (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0)) mc)
  obtain ⟨_, mR1, hu1, hd1, rfl, _⟩ := sep_iff.mp hm1
  obtain ⟨_, hmh1Eq, _⟩ := sep_tighten_r hmh1
  have hmh0_1 : (MultiHeapInv rt regs0 live0 ⋆ (Eq mRest0 ⋆ Eq mR1)) m1 := by
    have t : ((MultiHeapInv rt regs0 live0 ⋆ Eq mRest0) ⋆ Eq mR1) m1 :=
      sep_iff.mpr ⟨mc, mR1, hu1, hd1, sep_iff.mpr ⟨mMh, mRest0, hu0, hd0, hMh0, rfl⟩, rfl⟩
    rwa [sep_assoc] at t
  obtain ⟨_, hmh0Eq, _⟩ := sep_tighten_r hmh0_1
  obtain ⟨_, hliveEq, _⟩ := multiHeapInv_det_split hmh0Eq hmh1Eq
  subst hliveEq
  obtain ⟨_, mR2, hu2, hd2, rfl, _⟩ := sep_iff.mp hm2
  have hmh0_2 : (MultiHeapInv rt regs0 live0 ⋆ (Eq mRest0 ⋆ Eq mR2)) m2 := by
    have t : ((MultiHeapInv rt regs0 live0 ⋆ Eq mRest0) ⋆ Eq mR2) m2 :=
      sep_iff.mpr ⟨mc, mR2, hu2, hd2, sep_iff.mpr ⟨mMh, mRest0, hu0, hd0, hMh0, rfl⟩, rfl⟩
    rwa [sep_assoc] at t
  exact ⟨regs0, live0, Eq mRest0 ⋆ Eq mR2, hmh0_2, hlive1⟩

/-- Direct bridge from `sfScratchOwn rt` into `SF-3a`'s `UnivAddDeclOwned.KeepMetaOnFrame`. -/
theorem sfScratchOwn_keepMetaOnFrame {rt : BitVec 64} {Frame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    (hIn : ∀ bp ∈ kept, ∀ mF, Frame mF → bp.2 ∈ mF) :
    KeepMetaOnFrame rt Frame (SfScratchOwned (sfScratchOwn rt) kept) := by
  refine keepMetaOnFrame_of_scratch_mem (rt := rt) (ScratchOwn := sfScratchOwn rt) ?_ hIn
  intro sz p regs1 regs2 live1 live2 R1 R2 m1 m2 hm1 hm2 hpres ⟨regsA, liveA, RA, hmA, hlvA⟩
  obtain ⟨_, hm1Eq, _⟩ := sep_tighten_r hm1
  obtain ⟨_, hmAEq, _⟩ := sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm1Eq hmAEq
  rw [← hlvEq] at hlvA
  exact ⟨regs2, live2, R2, hm2, hpres (allocCap sz.toNat) hlvA⟩

end

private theorem lkHeapObjsMem_obj_mem_base {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {q : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      q ∈ addrs → H q = some o → lkHeapObjsMem H addrs m → q ∈ m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, q, o, m, hmem, hq, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hq] at hm
      exact sep_mem_of_left hm fun _ ho =>
        sep_mem_of_left ho fun _ hh => cell64_mem_base hh
    · exact sep_mem_of_left (sep_cast hm (sep_comm _ _)) fun _ htl =>
        lkHeapObjsMem_obj_mem_base hmem' hq htl

private theorem lkHeapObjsMem_mpz_mem_base {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {q mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64},
      q ∈ addrs → H q = some o → o.pay.mpzBuf? = some (mpD, lcap) →
      o.pay.Wf o.hdr o.cap → 0 < lcap → lkHeapObjsMem H addrs m → mpD ∈ m
  | [], _, _, _, _, _, hmem, _, _, _, _, _ => by cases hmem
  | a :: as, q, mpD, o, lcap, m, hmem, hq, hmb, hwf, hlpos, hm => by
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hq] at hm
      refine sep_mem_of_left hm fun _ ho =>
        sep_mem_of_left (sep_cast ho (sep_comm _ _)) fun mPay hp => ?_
      cases hpay : o.pay with
      | mpz mpA mpS mpD0 limbs lc0 =>
        rw [hpay] at hmb hwf hp
        dsimp only [LkObjPayload.mpzBuf?] at hmb
        by_cases hz : mpD0 = 0#64
        · rw [ite_eq_left hz] at hmb; cases hmb
        · rw [ite_eq_right hz] at hmb
          rcases Prod.mk.inj (Option.some.inj hmb) with ⟨rfl, rfl⟩
          dsimp only [LkObjPayload.atPtr] at hp
          rw [ite_eq_right hz] at hp
          have hbuf : (array64 mpD0 limbs ⋆
              region (mpD0 + BitVec.ofNat 64 (limbs.length * 8)) (lc0 - limbs.length * 8) ⋆
              (cell (t := i32) (q + 8#64) mpA ⋆ cell (t := i32) (q + 12#64) mpS ⋆
               cell64 (q + 16#64) mpD0 ⋆ region (q + 24#64) (o.cap - 24))) mPay := by fperm hp
          cases limbs with
          | nil =>
            simp only [array64_nil, emp_sep, List.length_nil, Nat.zero_mul,
              BitVec.add_zero, Nat.sub_zero] at hbuf
            exact sep_mem_of_left hbuf fun _ hr => region_mem_base hlpos hr
          | cons l ls =>
            exact sep_mem_of_left hbuf fun _ ha =>
              sep_mem_of_left ha fun _ hb =>
                mem_dom_of_array64_pos (xs := l :: ls) (Nat.zero_lt_succ _) hb
      | ctor _ _ | closure _ _ _ _ _ | array _ _ | sarray _ _ _ | string _ _ _ _
      | thunk _ _ | task _ _ | ref _ | external _ _ | promise _ =>
        rw [hpay] at hmb; cases hmb
    · exact sep_mem_of_left (sep_cast hm (sep_comm _ _)) fun _ htl =>
        lkHeapObjsMem_mpz_mem_base hmem' hq hmb hwf hlpos htl

public section

theorem c0MheapMallocSpec_mono_d2 : SpecMono c0MheapMallocSpec := by
  rintro ⟨mh, sz, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ himp
  exact ⟨regs, live, R, hm, fun p m' hres => himp _ _ (hk p m' hres)⟩

theorem c0MheapFreeSpec_mono_d2 : SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

/-- **Concrete Zero-Mock `SfMHeapFrameOk` (`UnivAddDeclIndWpBase.lean:850`)**:
instantiated directly from verbatim `c0MheapMallocSpec` and `c0MheapFreeSpec`
(`MultiHeap.lean:210-255`) with concrete `sfScratchOwn rt` and `sfScratchPad`! -/
theorem sfMHeapFrameOk_real (rt : BitVec 64) :
    SfMHeapFrameOk rt c0MheapMallocSpec c0MheapFreeSpec sfScratchPad (sfScratchOwn rt) where
  mal_mono := c0MheapMallocSpec_mono_d2
  free_mono := c0MheapFreeSpec_mono_d2
  own_local := sfScratchOwn_local rt
  mal_pres := by
    intro H sz P kept m Q hszPos hCore hOwned ⟨regs1, live1, R1, hm1, hk1⟩
    obtain ⟨mCore, mP, huCP, hdCP, ⟨regs0, live0, rm0, addrs0, hnd, hdom, hwf, hCoreM⟩, hPmP⟩ :=
      sep_iff.mp hCore
    have hm0 : (MultiHeapInv rt regs0 live0 ⋆
        (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m := by
      have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
          lkHeapObjsMem H addrs0) ⋆ P) m :=
        sep_iff.mpr ⟨mCore, mP, huCP, hdCP, hCoreM, hPmP⟩
      fperm t
    obtain ⟨mRest0, hm0Eq, hRest0⟩ := sep_tighten_r hm0
    obtain ⟨mR1, hm1Eq, hR1⟩ := sep_tighten_r hm1
    obtain ⟨rfl, rfl, hEqRest⟩ := multiHeapInv_det_split hm0Eq hm1Eq
    refine ⟨regs0, live0, Eq mR1, hm1Eq, fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, hoom, hm'⟩ |
      ⟨regs', cap, hgeom, hpNe, hpAl, hleSz, hcapEq, hge16, hmod16, hnw, hliveNone, hm'⟩
    · exact ⟨hk1 0#64 m' (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ hR1) hm'⟩),
        fun h0 => absurd rfl h0⟩
    · have hQ : Q (p, ()) m' :=
        hk1 p m' (Or.inr ⟨regs', cap, hgeom, hpNe, hpAl, hleSz, hcapEq, hge16, hmod16, hnw,
          hliveNone, sep_mono_r (fun _ h => h ▸ hR1) hm'⟩)
      refine ⟨hQ, fun _ => ?_⟩
      have hm'P : (MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap ⋆
          lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P) m' := by
        have t : ((MultiHeapInv rt regs' (live0.insert p cap) ⋆ region p cap) ⋆
            (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m' :=
          sep_mono_r (fun _ hr => hr ▸ (hEqRest ▸ hRest0)) hm'
        fperm t
      have hfitCap : cap ≤ 2 ^ 64 := by omega
      have hsumCap : sz.toNat + (cap - sz.toNat) = cap := by omega
      have hregSp : region p cap =
          (region p sz.toNat ⋆ region (p + sz) (cap - sz.toNat)) := by
        have h := (region_merge_eq (a := p) hsumCap hfitCap).symm
        simpa [BitVec.ofNat_toNat] using h
      have hm'Sp : ((MultiHeapInv rt regs' (live0.insert p cap) ⋆ lkRtMetaMem rt rm0 ⋆
          lkHeapObjsMem H addrs0) ⋆ region p sz.toNat ⋆
          region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆ P) m' := by
        have h1 : (MultiHeapInv rt regs' (live0.insert p cap) ⋆
            (region p sz.toNat ⋆ region (p + sz) (cap - sz.toNat)) ⋆
            lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P) m' := by rwa [hregSp] at hm'P
        rw [← hcapEq]; fperm h1
      have hCore' : (LkLiveHeapInvCore rt H ⋆ region p sz.toNat ⋆ sfScratchPad sz p ⋆ P) m' := by
        have h1 : (LkLiveHeapInvCore rt H ⋆ (region p sz.toNat ⋆
            region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆ P)) m' :=
          sep_mono (fun _ hc => ⟨regs', live0.insert p cap, rm0, addrs0, hnd, hdom, fun q o ho => by
            have w := hwf q o ho
            have hqp : q ≠ p := fun heq => by rw [heq, hliveNone] at w; cases w.2.2.2.2.1
            refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1,
              by rw [AllocMap.insert_ne _ hqp]; exact w.2.2.2.2.1,
              w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lc hmb => ?_⟩
            have wm := w.2.2.2.2.2.2.2 mpD lc hmb
            have hmp : mpD ≠ p := fun heq => by rw [heq, hliveNone] at wm; cases wm.2.2
            exact ⟨wm.1, wm.2.1, by rw [AllocMap.insert_ne _ hmp]; exact wm.2.2⟩, hc⟩)
            (by fperm hm'Sp)
        have h2 : (region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆
            (LkLiveHeapInvCore rt H ⋆ region p sz.toNat ⋆ P)) m' := by fperm h1
        have h3 := sep_mono (P' := sfScratchPad sz p)
          (fun _ hr => ⟨hcapEq ▸ hleSz, by omega, hr⟩) h2
        fperm h3
      have hOwnP : sfScratchOwn rt sz p m' :=
        ⟨regs', live0.insert p cap, _, by fperm hm'P, by rw [AllocMap.insert_self, hcapEq]⟩
      have hKeptNe : ∀ bp ∈ kept, p ≠ bp.2 ∧ live0 bp.2 = some (allocCap bp.1.toNat) := by
        intro bp hbp
        obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwned bp hbp
        obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
        obtain ⟨_, hlvEqB, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
        rw [← hlvEqB] at hlvB
        exact ⟨(fun heq => by rw [← heq, hliveNone] at hlvB; cases hlvB), hlvB⟩
      refine ⟨hCore', hOwnP, fun bp hbp => ?_, fun bp hbp => (hKeptNe bp hbp).1⟩
      obtain ⟨hne, hlvB⟩ := hKeptNe bp hbp
      exact ⟨regs', live0.insert p cap, _, by fperm hm'P,
        by rw [AllocMap.insert_ne _ hne.symm]; exact hlvB⟩
  free_pres := by
    intro H sz p P kept m Q hszPos hpNe hCore hOwnP hOwned hNeKept ⟨regs1, live1, R1, hbr1⟩
    rw [ite_eq_right hpNe] at hbr1
    rcases hbr1 with ⟨cap1, hlv1, hm1, hk1⟩
    obtain ⟨mCore, mRestA, huCA, hdCA,
      ⟨regs0, live0, rm0, addrs0, hnd, hdom, hwf, hCoreM⟩, hRestA⟩ :=
      sep_iff.mp (by fperm hCore :
        (LkLiveHeapInvCore rt H ⋆ (region p sz.toNat ⋆ sfScratchPad sz p ⋆ P)) m)
    have hm0a : (sfScratchPad sz p ⋆
        (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆
         region p sz.toNat ⋆ P)) m := by
      have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0) ⋆
          (region p sz.toNat ⋆ sfScratchPad sz p ⋆ P)) m :=
        sep_iff.mpr ⟨mCore, mRestA, huCA, hdCA, hCoreM, hRestA⟩
      fperm t
    obtain ⟨mPad, mNoPad, huPad, hdPad, ⟨hleAc, hfitAc, hregPad⟩, hNoPad⟩ := sep_iff.mp hm0a
    have hregCap : (region p (allocCap sz.toNat) ⋆
        (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m := by
      have t : ((region p sz.toNat ⋆ region (p + sz) (allocCap sz.toNat - sz.toNat)) ⋆
          (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m := by
        have s : (region (p + sz) (allocCap sz.toNat - sz.toNat) ⋆
            (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆
             region p sz.toNat ⋆ P)) m := sep_iff.mpr ⟨mPad, mNoPad, huPad, hdPad, hregPad, hNoPad⟩
        fperm s
      have hmg := region_merge_eq (a := p) (n1 := sz.toNat) (n2 := allocCap sz.toNat - sz.toNat)
        (n := allocCap sz.toNat) (by omega) hfitAc
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hmg
      rwa [hmg] at t
    have hm0 : (MultiHeapInv rt regs0 live0 ⋆
        (region p (allocCap sz.toNat) ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m := by
      fperm hregCap
    obtain ⟨mRest0, hm0Eq, hRest0⟩ := sep_tighten_r hm0
    have hm1Grp : (MultiHeapInv rt regs1 live1 ⋆ (region p cap1 ⋆ R1)) m := by fperm hm1
    obtain ⟨mRest1, hm1Eq, hRest1⟩ := sep_tighten_r hm1Grp
    obtain ⟨rfl, rfl, hRestEq⟩ := multiHeapInv_det_split hm0Eq hm1Eq
    obtain ⟨regsP, liveP, RP, hmP, hlvP⟩ := hOwnP
    obtain ⟨_, hmPEq, _⟩ := sep_tighten_r hmP
    obtain ⟨_, hlvEqP, _⟩ := multiHeapInv_det_split hm0Eq hmPEq
    rw [← hlvEqP] at hlvP
    have hcapEq : allocCap sz.toNat = cap1 := Option.some.inj (hlvP.symm.trans hlv1)
    rw [hcapEq] at hRest0 hleAc hfitAc
    obtain ⟨mR1, hRest1Eq, hR1⟩ := sep_tighten_r hRest1
    obtain ⟨mP0, hRest0Eq, hP0⟩ := sep_tighten_r (by
      have t := hRestEq ▸ hRest0; fperm t :
      (region p cap1 ⋆ (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) mRest1)
    have hmP0Eq : mP0 = mR1 :=
      sep_fixedDom_cancel (hasFixedDom_region p cap1) (hasFixedDom_region p cap1) hRest0Eq hRest1Eq
    have hCoreDisj : (∀ q o, H q = some o → q ≠ p ∧
        ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ p) := by
      obtain ⟨_, _, _, _, hMhOnly, _⟩ := sep_iff.mp hm1Eq
      have hRegObjs : (region p cap1 ⋆ lkHeapObjsMem H addrs0 ⋆ (lkRtMetaMem rt rm0 ⋆ P)) mRest1 :=
        by have t := hRestEq ▸ hRest0; fperm t
      intro q o hqo
      have hqm : q ∈ addrs0 := (hdom q).mp ⟨o, hqo⟩
      have hcapPos : 0 < cap1 := by omega
      have hqp : q ≠ p := fun heq => by
        subst heq
        exact sep_disjoint_mem_ne (by fperm hRegObjs : (region q cap1 ⋆ (lkHeapObjsMem H addrs0 ⋆
          (lkRtMetaMem rt rm0 ⋆ P))) mRest1)
          (fun _ hr => region_mem_base hcapPos hr)
          (fun _ ho => sep_mem_of_left ho fun _ h => lkHeapObjsMem_obj_mem_base hqm hqo h) rfl
      refine ⟨hqp, fun mpD lcap hmb => ?_⟩
      have w := hwf q o hqo
      have hl16 : 16 ≤ lcap := multiHeapInv_live_ge16 hMhOnly (w.2.2.2.2.2.2.2 mpD lcap hmb).2.2
      exact fun heq => by
        subst heq
        exact sep_disjoint_mem_ne (by fperm hRegObjs : (region mpD cap1 ⋆ (lkHeapObjsMem H addrs0 ⋆
          (lkRtMetaMem rt rm0 ⋆ P))) mRest1)
          (fun _ hr => region_mem_base hcapPos hr)
          (fun _ ho => sep_mem_of_left ho fun _ h =>
            lkHeapObjsMem_mpz_mem_base hqm hqo hmb w.2.2.2.2.2.1 (by omega) h) rfl
    have hKeptLv : ∀ bp ∈ kept, live0 bp.2 = some (allocCap bp.1.toNat) := by
      intro bp hbp
      obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwned bp hbp
      obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
      obtain ⟨_, hlvEqB, _⟩ := multiHeapInv_det_split hm0Eq hmBEq
      rwa [hlvEqB]
    refine ⟨regs0, live0, Eq mR1, ?_⟩
    rw [ite_eq_right hpNe]
    have hm1Eq' : (MultiHeapInv rt regs0 live0 ⋆ region p cap1 ⋆ Eq mR1) m := by
      obtain ⟨mMh, mR, hu, hd, hMh, rfl⟩ := sep_iff.mp hm1Eq
      have t : (MultiHeapInv rt regs0 live0 ⋆ (region p cap1 ⋆ Eq mR1)) m :=
        sep_iff.mpr ⟨mMh, mRest1, hu, hd, hMh, hRest1Eq⟩
      fperm t
    refine ⟨cap1, hlv1, hm1Eq', fun regs' m' hgeom hm' => ?_⟩
    refine ⟨hk1 regs' m' hgeom (sep_mono_r (fun _ h => h ▸ hR1) hm'), ?_, ?_⟩
    · have hm'P : ((MultiHeapInv rt regs' (live0.erase p) ⋆ lkRtMetaMem rt rm0 ⋆
          lkHeapObjsMem H addrs0) ⋆ P) m' := by
        have t : (MultiHeapInv rt regs' (live0.erase p) ⋆
            (lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆ P)) m' :=
          sep_mono_r (fun _ h => h ▸ (hmP0Eq ▸ hP0)) hm'
        fperm t
      exact sep_mono (fun _ hc => ⟨regs', live0.erase p, rm0, addrs0, hnd, hdom, fun q o hqo => by
        have w := hwf q o hqo
        have ⟨hqp, hmp⟩ := hCoreDisj q o hqo
        exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, hqp, w.2.2.2.2.1],
          w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmb =>
          let wm := w.2.2.2.2.2.2.2 mpD lcap hmb
          ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hmp mpD lcap hmb, wm.2.2]⟩⟩, hc⟩) hm'P
    · intro bp hbp
      exact ⟨regs', live0.erase p, Eq mR1, hm',
        by simp [AllocMap.erase, hNeKept bp hbp, hKeptLv bp hbp]⟩

end

/-! ## 2. Concrete `SfTcStateFrameOk`, Formal Obstruction, & Full-Freeing `SfTcStateFrameLiveOk` -/

private theorem reg_merge_b {a : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hsum : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) m) : region a n m := by
  rwa [region_merge_eq hsum hfit] at hm

private theorem reg_step64_b {a v : BitVec 64} {n : Nat} {m : Mem 64}
    (hfit : n + 8 ≤ 2 ^ 64)
    (hm : (region a n ⋆ cell64 (a + BitVec.ofNat 64 n) v) m) : region a (n + 8) m :=
  reg_merge_b rfl hfit (sep_mono_r (Q' := region (a + BitVec.ofNat 64 n) 8)
    (fun _ => cell_to_region (b := 8)) hm)

private theorem lkNameGenMem_to_region {p a b : BitVec 64} {m : Mem 64}
    (h : lkNameGenMem p a b m) : region p 16 m := by
  unfold lkNameGenMem at h
  exact reg_step64_b (n := 8) (by decide) (sep_mono (P' := region p 8)
    (fun _ => cell_to_region (b := 8)) h)

private theorem lkExprMapMem_to_region {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprMapMem p a b c m) : region p 24 m := by
  unfold lkExprMapMem at h
  exact reg_step64_b (n := 16) (by decide) (sep_mono (P' := region p 16) (fun _ =>
    reg_step64_b (n := 8) (by decide) ∘ sep_mono (P' := region p 8)
      (fun _ => cell_to_region (b := 8))) h)

private theorem lkExprPsetMem_to_region {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprPsetMem p a b c m) : region p 24 m :=
  lkExprMapMem_to_region h

private theorem reg_step_b {a : BitVec 64} {n n2 : Nat} (P : Mem 64 → Prop) {Q : Mem 64 → Prop}
    {m : Mem 64} (hfit : n + n2 ≤ 2 ^ 64)
    (hP : ∀ m', P m' → region (a + BitVec.ofNat 64 n) n2 m')
    (hm : (region a n ⋆ (P ⋆ Q)) m) : (region a (n + n2) ⋆ Q) m := by
  have h1 : (P ⋆ (region a n ⋆ Q)) m := by fperm hm
  have h2 := sep_mono hP h1
  have h3 : ((region a n ⋆ region (a + BitVec.ofNat 64 n) n2) ⋆ Q) m := by fperm h2
  exact sep_mono (fun _ hr => reg_merge_b rfl hfit hr) h3

private theorem lkTcStateMem_to_region {st rt pool env ngP ngI
    c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l
    s0e s0c s0l s1e s1c s1l envVer : BitVec 64} {m : Mem 64}
    (h : lkTcStateMem st rt pool env ngP ngI
      c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l
      s0e s0c s0l s1e s1c s1l envVer m) : region st 216 m := by
  unfold lkTcStateMem at h
  have r8 : (region st 8 ⋆ (cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      lkNameGenMem (st + 24#64) ngP ngI ⋆ lkExprMapMem (st + 40#64) c0e c0c c0l ⋆
      lkExprMapMem (st + 64#64) c1e c1c c1l ⋆ lkExprMapMem (st + 88#64) c2e c2c c2l ⋆
      lkExprMapMem (st + 112#64) c3e c3c c3l ⋆ lkExprMapMem (st + 136#64) c4e c4c c4l ⋆
      lkExprPsetMem (st + 160#64) s0e s0c s0l ⋆ lkExprPsetMem (st + 184#64) s1e s1c s1l ⋆
      cell64 (st + 208#64) envVer)) m :=
    sep_mono (P := cell64 st rt) (fun _ => cell_to_region (b := 8)) (by fperm h)
  have r16 := reg_step_b (n := 8) (n2 := 8) (cell64 (st + 8#64) pool) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r8)
  have r24 := reg_step_b (n := 16) (n2 := 8) (cell64 (st + 16#64) env) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r16)
  have r40 := reg_step_b (n := 24) (n2 := 16) (lkNameGenMem (st + 24#64) ngP ngI) (by decide)
    (fun _ => lkNameGenMem_to_region) (by fperm r24)
  have r64 := reg_step_b (n := 40) (n2 := 24) (lkExprMapMem (st + 40#64) c0e c0c c0l) (by decide)
    (fun _ => lkExprMapMem_to_region) (by fperm r40)
  have r88 := reg_step_b (n := 64) (n2 := 24) (lkExprMapMem (st + 64#64) c1e c1c c1l) (by decide)
    (fun _ => lkExprMapMem_to_region) (by fperm r64)
  have r112 := reg_step_b (n := 88) (n2 := 24) (lkExprMapMem (st + 88#64) c2e c2c c2l) (by decide)
    (fun _ => lkExprMapMem_to_region) (by fperm r88)
  have r136 := reg_step_b (n := 112) (n2 := 24) (lkExprMapMem (st + 112#64) c3e c3c c3l) (by decide)
    (fun _ => lkExprMapMem_to_region) (by fperm r112)
  have r160 := reg_step_b (n := 136) (n2 := 24) (lkExprMapMem (st + 136#64) c4e c4c c4l) (by decide)
    (fun _ => lkExprMapMem_to_region) (by fperm r136)
  have r184 := reg_step_b (n := 160) (n2 := 24) (lkExprPsetMem (st + 160#64) s0e s0c s0l)
    (by decide) (fun _ => lkExprPsetMem_to_region) (by fperm r160)
  have r208 : (region st 208 ⋆ cell64 (st + 208#64) envVer) m :=
    reg_step_b (n := 184) (n2 := 24) (lkExprPsetMem (st + 184#64) s1e s1c s1l) (by decide)
      (fun _ => lkExprPsetMem_to_region) (by fperm r184)
  exact reg_step64_b (n := 208) (by decide) r208

private theorem cell64_det_b {a v : BitVec 64} :
    ∀ m1 m2 : Mem 64, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem lkKernelFresh_strObj_atPtr {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
    (hfit : cap1 ≤ 2 ^ 64) :
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    sObj.pay.Wf sObj.hdr sObj.cap ∧ LkObjCsSzWf sObj ∧
    sObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46)) := by
  intro sObj
  have hlen : lkKernelFreshBytes.length = 14 := rfl
  refine ⟨⟨by simp [sObj, lkStrHdr, lkTagString], by decide, by decide, hlen, by omega, hfit⟩,
    (fun _ _ hc => by cases hc), ?_⟩
  dsimp only [sObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  simp only [hlen]
  change (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
      (cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46))) = _
  ac_rfl

private theorem lkNameMkStr_ctorObj_atPtr {p pre s hash : BitVec 64} {cap2 : Nat}
    (h32 : 32 ≤ cap2) (hfit : cap2 ≤ 2 ^ 64) :
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap2, pay := .ctor [pre, s] (scalarToBytes i64 hash) }
    nmObj.pay.Wf nmObj.hdr nmObj.cap ∧ LkObjCsSzWf nmObj ∧
    nmObj.atPtr p =
      (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆ cell64 (p + 24#64) hash ⋆
       region (p + 32#64) (cap2 - 32)) := by
  intro nmObj
  have hscLen : (scalarToBytes i64 hash).length = 8 := scalarToBytes_length i64 hash
  have hwf : nmObj.pay.Wf nmObj.hdr nmObj.cap :=
    ⟨by simp [nmObj, lkMkCtorHdr, lkMaxCtorTag], by simp [nmObj, lkMkCtorHdr],
     by simp [lkMaxCtorNumObjs], by simp [hscLen]; omega, hfit⟩
  have hcs : LkObjCsSzWf nmObj :=
    lkObjCsSzWf_mkCtor (tag := 1) (objs := [pre, s]) (sc := scalarToBytes i64 hash) (cap := cap2)
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen])
      (by unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize; simp [hscLen]; omega)
  refine ⟨hwf, hcs, ?_⟩
  dsimp only [nmObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, hscLen]
  simp only [List.length_cons, List.length_nil]
  have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hcell24 : bytes (p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8)) (scalarToBytes i64 hash) =
      cell64 (p + 24#64) hash := rfl
  rw [ha16, hcell24]
  change (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
      ((cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) ⋆
       cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32))) = _
  ac_rfl

private theorem lkHeapObjsMem_replace_hdr {H : LkHeapMap} {q : BitVec 64} {eo : LkHeapObj}
    {hdr' : LeanObjHdr} :
    ∀ {addrs : List (BitVec 64)}, addrs.Nodup → q ∈ addrs → H q = some eo →
      ∀ {R : Mem 64 → Prop} {m m' mRm : Mem 64},
        (lkHeapObjsMem H addrs ⋆ R) m →
        (LeanObjHdr.bytesRep.atPtr q eo.hdr ⋆ Eq mRm) m →
        (LeanObjHdr.bytesRep.atPtr q hdr' ⋆ Eq mRm) m' →
        (lkHeapObjsMem (H.insert q { eo with hdr := hdr' }) addrs ⋆ R) m'
  | [], _, hmem, _, _, _, _, _, _, _, _ => by cases hmem
  | a :: as, hnd, hmem, hqo, R, m, m', mRm, hm, hm0, hmw => by
    obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hnd
    dsimp only [lkHeapObjsMem] at hm ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hqo] at hm; rw [lkHeapMap_insert_self]
      have hcongr : lkHeapObjsMem (H.insert q { eo with hdr := hdr' }) as =
          lkHeapObjsMem H as := by
        have go : ∀ bs : List (BitVec 64), q ∉ bs →
            lkHeapObjsMem (H.insert q { eo with hdr := hdr' }) bs = lkHeapObjsMem H bs := by
          intro bs hbs
          induction bs with
          | nil => rfl
          | cons b bs' ih =>
            have hba : b ≠ q := fun h => hbs (h ▸ List.mem_cons_self)
            dsimp only [lkHeapObjsMem]
            rw [lkHeapMap_insert_ne _ hba, ih (fun h => hbs (List.mem_cons_of_mem _ h))]
        exact go as haNot
      rw [hcongr]
      unfold LkHeapObj.atPtr at hm ⊢
      have hrep := sep_hdr_replace
        (P := eo.pay.atPtr q eo.cap ⋆ lkHeapObjsMem H as ⋆ R) (by fperm hm) hm0 hmw
      fperm hrep
    · have haq : a ≠ q := fun heq => haNot (heq ▸ hmem')
      rw [lkHeapMap_insert_ne _ haq]
      cases hHa : H a with
      | none =>
        rw [hHa] at hm
        obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp (sep_cast hm (sep_assoc _ _ _))
        exact False.elim hf
      | some oa =>
        rw [hHa] at hm
        have hm1 : (lkHeapObjsMem H as ⋆ (oa.atPtr a ⋆ R)) m := by fperm hm
        have ih := lkHeapObjsMem_replace_hdr hasNd hmem' hqo hm1 hm0 hmw
        fperm ih

private theorem lkDecRc1_fields_d2 (h : LeanObjHdr) :
    (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧ (lkDecRc1 h).csSz = h.csSz := by
  unfold lkDecRc1; split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

private theorem lkLiveHeapInvCore_decShared_hdr {rt q : BitVec 64} {H : LkHeapMap}
    {eo : LkHeapObj} {P : Mem 64 → Prop} {m m' mRm : Mem 64}
    (hqo : H q = some eo)
    (hCore : (LkLiveHeapInvCore rt H ⋆ P) m)
    (hm0 : (LeanObjHdr.bytesRep.atPtr q eo.hdr ⋆ Eq mRm) m)
    (hmw : (LeanObjHdr.bytesRep.atPtr q (lkDecRc1 eo.hdr) ⋆ Eq mRm) m') :
    (LkLiveHeapInvCore rt (H.decSharedAt q) ⋆ P) m' := by
  obtain ⟨mC, mP, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hCoreM⟩, hP⟩ := sep_iff.mp hCore
  have hmem : q ∈ addrs := (hdom q).mp ⟨eo, hqo⟩
  have hmObjs : (lkHeapObjsMem H addrs ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ P)) m := by
    have t : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ P) m :=
      sep_iff.mpr ⟨mC, mP, hu, hd, hCoreM, hP⟩
    fperm t
  have hrep := lkHeapObjsMem_replace_hdr hnd hmem hqo hmObjs hm0 hmw
  have hDecEq : H.decSharedAt q = H.insert q { eo with hdr := lkDecRc1 eo.hdr } := by
    unfold LkHeapMap.decSharedAt; rw [hqo]
  rw [← hDecEq] at hrep
  have hPack : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkHeapObjsMem (H.decSharedAt q) addrs) ⋆ P) m' := by fperm hrep
  refine sep_mono (P' := LkLiveHeapInvCore rt (H.decSharedAt q)) (fun _ hc =>
    ⟨regs, live, rm, addrs, hnd, fun p => ?_, fun p o ho => ?_, hc⟩) hPack
  · rw [hDecEq]; by_cases hpq : p = q
    · subst hpq; simp [lkHeapMap_insert_self, hmem]
    · rw [lkHeapMap_insert_ne _ hpq]; exact hdom p
  · rw [hDecEq] at ho; by_cases hpq : p = q
    · subst hpq; rw [lkHeapMap_insert_self] at ho; cases ho
      have w := hwf p eo hqo
      obtain ⟨ht, ho', hcs⟩ := lkDecRc1_fields_d2 eo.hdr
      have hpayWf : eo.pay.Wf (lkDecRc1 eo.hdr) eo.cap := by
        have hw := w.2.2.2.2.2.1
        revert hw
        cases eo.pay <;> intro hw <;> simpa [LkObjPayload.Wf, ht, ho'] using hw
      have hcsWf : LkObjCsSzWf { eo with hdr := lkDecRc1 eo.hdr } := fun objs sc hp => by
        have h1 := w.2.2.2.2.2.2.1 objs sc hp; simpa [hcs] using h1
      exact ⟨w.1, w.2.1, w.2.2.1, lkDecRc1_never_zero eo.hdr w.2.2.2.1, w.2.2.2.2.1,
        hpayWf, hcsWf, w.2.2.2.2.2.2.2⟩
    · rw [lkHeapMap_insert_ne _ hpq] at ho; exact hwf p o ho

private theorem lkHeapObjsMem_append_disj {H1 H2 : LkHeapMap} :
    ∀ {a1 a2 : List (BitVec 64)},
      (∀ p, H1 p = none ∨ H2 p = none) →
      (∀ p, (∃ o, H1 p = some o) ↔ p ∈ a1) →
      (∀ p, (∃ o, H2 p = some o) ↔ p ∈ a2) →
      lkHeapObjsMem (fun p => match H1 p with | some o => some o | none => H2 p) (a1 ++ a2) =
        (lkHeapObjsMem H1 a1 ⋆ lkHeapObjsMem H2 a2) := by
  intro a1 a2 hdisj hd1 hd2
  let Hm : LkHeapMap := fun p => match H1 p with | some o => some o | none => H2 p
  have hTail : lkHeapObjsMem Hm a2 = lkHeapObjsMem H2 a2 := by
    have go : ∀ bs : List (BitVec 64), (∀ q ∈ bs, H1 q = none) →
        lkHeapObjsMem Hm bs = lkHeapObjsMem H2 bs := by
      intro bs hbs
      induction bs with
      | nil => rfl
      | cons b bs' ih =>
        dsimp only [lkHeapObjsMem, Hm]
        rw [hbs b List.mem_cons_self, ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq))]
    refine go a2 fun q hq => ?_
    obtain ⟨o2, ho2⟩ := (hd2 q).mpr hq
    rcases hdisj q with h1 | h2
    · exact h1
    · rw [h2] at ho2; cases ho2
  have go1 : ∀ bs : List (BitVec 64), (∀ q ∈ bs, ∃ o, H1 q = some o) →
      lkHeapObjsMem Hm (bs ++ a2) = (lkHeapObjsMem H1 bs ⋆ lkHeapObjsMem Hm a2) := by
    intro bs hbs
    induction bs with
    | nil => simp [lkHeapObjsMem, emp_sep]
    | cons b bs' ih =>
      obtain ⟨o1, ho1⟩ := hbs b List.mem_cons_self
      simp only [List.cons_append, lkHeapObjsMem, Hm, ho1,
        ih (fun q hq => hbs q (List.mem_cons_of_mem _ hq)), sep_assoc]
  rw [go1 a1 (fun q hq => (hd1 q).mpr hq), hTail]

public section

/-- Concrete spatial footprint of an initialized `LkTcState` at `stRaw` with fixed header
`(rt, pool, envPtr)`: owns the 216-byte `lkTcStateMem` struct plus private heap objects
(`Hpriv`, e.g. `ngen`'s `"_kernel_fresh"` string & name) separated from `LkLiveHeapInvCore rt H`
and `P`! -/
@[expose] def sfTcStateInitMem (stRaw rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (ngPfx ngIdx c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l
       s0e s0c s0l s1e s1c s1l envVer : BitVec 64)
      (Hpriv : LkHeapMap) (privAddrs : List (BitVec 64)),
      privAddrs.Nodup ∧ (∀ q, (∃ o, Hpriv q = some o) ↔ q ∈ privAddrs) ∧
      (∀ q o, Hpriv q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ q)) ∧
      (lkTcStateMem stRaw rt pool envPtr ngPfx ngIdx
        c0e c0c c0l c1e c1c c1l c2e c2c c2l c3e c3c c3l c4e c4c c4l
        s0e s0c s0l s1e s1c s1l envVer ⋆
       lkHeapObjsMem Hpriv privAddrs) m

theorem sfTcStateInitMem_header {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : sfTcStateInitMem stRaw rt pool envPtr m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m := by
  rcases h with ⟨ngP, ngI, c0e, c0c, c0l, c1e, c1c, c1l, c2e, c2c, c2l, c3e, c3c, c3l,
    c4e, c4c, c4l, s0e, s0c, s0l, s1e, s1c, s1l, ev, _, _, _, _, _, hm⟩
  unfold lkTcStateMem at hm; exact ⟨_, by fperm hm⟩

theorem lkNameMkStrSpec_mono_d2 : SpecMono lkNameMkStrSpec := by
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pH, bs, regs, live, rm, R, hN, hS, hm, hOom, hOk⟩ himp
  refine ⟨pH, bs, regs, live, rm, R, hN, hS, hm, fun m1 ho hm1 => ?_, fun p m' hr => himp _ _
    (hOk p m' hr)⟩
  exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ m2 h2 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 hq => himp _ _ hq

theorem lkNgenInitKernelFreshSpec_mono_d2 : SpecMono lkNgenInitKernelFreshSpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, hm, hOom, hOk⟩ himp
  refine ⟨regs, live, rm, R, hm, fun m1 ho hm1 => himp _ _ (hOom m1 ho hm1), fun s m1 hs => ?_⟩
  refine lkCps_mono lkNameMkStrSpec_mono_d2 (hOk s m1 hs) fun ⟨nm, ⟨⟩⟩ m2 ⟨R2, hm2, hbr⟩ =>
    ⟨R2, hm2, ?_⟩
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at hbr ⊢; exact fun m3 hm3 => himp _ _ (hbr m3 hm3)
  · rw [ite_eq_right h0] at hbr ⊢; exact fun m3 hm3 => himp _ _ (hbr m3 hm3)

theorem lkTcStateInitSpec_mono : SpecMono lkTcStateInitSpec := by
  rintro ⟨st, rt, pool, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ver, R, hm, hk⟩ himp
  refine ⟨ver, R, hm, fun m1 hm1 => ?_⟩
  exact lkCps_mono lkNgenInitKernelFreshSpec_mono_d2 (hk m1 hm1) fun ⟨ok, ⟨⟩⟩ m2 hq => himp _ _ hq

theorem lkNgenDestroySpec_mono_d2 : SpecMono lkNgenDestroySpec := by
  rintro ⟨rt, ng, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pfx, idx, R, hm, hk⟩ himp
  exact ⟨pfx, idx, R, hm, fun m1 hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hk m1 hm1)
    fun _ m2 hq => himp () m2 hq⟩

theorem lkExprMapClearLoop_mono_d2 {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (himp : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearLoop rt es i ss k1 m → lkExprMapClearLoop rt es i ss k2 m
  | _, [], _, h => himp _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearLoop_mono_d2 himp (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearLoop_mono_d2 himp hbr

theorem lkExprMapDestroySpec_mono_d2 : SpecMono lkExprMapDestroySpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkExprMapDestroySpec] at h ⊢
  have hcm : SpecMono lkExprMapClearSpec := by
    rintro ⟨rt0, mp0, ⟨⟩⟩ m0 Qa Qb _ _ ⟨es, cap, len, R, hm, hbr⟩ hi
    refine ⟨es, cap, len, R, hm, ?_⟩
    by_cases he : es = 0#64
    · rw [ite_eq_left he] at hbr ⊢; exact fun m1 hm1 => hi _ _ (hbr m1 hm1)
    · rw [ite_eq_right he] at hbr ⊢
      rcases hbr with ⟨slots, hsl, hfit, hlp⟩
      exact ⟨slots, hsl, hfit, lkExprMapClearLoop_mono_d2
        (fun m1 ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩
  refine lkCps_mono hcm h fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ => ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => himp _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩

theorem lkExprPsetClearLoop_mono_d2 {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (himp : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearLoop rt es i ss k1 m → lkExprPsetClearLoop rt es i ss k2 m
  | _, [], _, h => himp _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearLoop_mono_d2 himp (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearLoop_mono_d2 himp hbr

theorem lkExprPsetDestroySpec_mono_d2 : SpecMono lkExprPsetDestroySpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkExprPsetDestroySpec] at h ⊢
  have hcm : SpecMono lkExprPsetClearSpec := by
    rintro ⟨rt0, sp0, ⟨⟩⟩ m0 Qa Qb _ _ ⟨es, cap, len, R, hm, hbr⟩ hi
    refine ⟨es, cap, len, R, hm, ?_⟩
    by_cases he : es = 0#64
    · rw [ite_eq_left he] at hbr ⊢; exact fun m1 hm1 => hi _ _ (hbr m1 hm1)
    · rw [ite_eq_right he] at hbr ⊢
      rcases hbr with ⟨slots, hsl, hfit, hlp⟩
      exact ⟨slots, hsl, hfit, lkExprPsetClearLoop_mono_d2
        (fun m1 ⟨ol, R1, hm1, hk1⟩ => ⟨ol, R1, hm1, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩) hlp⟩
  refine lkCps_mono hcm h fun () m1 ⟨es, cap, len, R1, hm1, hbr⟩ => ⟨es, cap, len, R1, hm1, ?_⟩
  by_cases he : es = 0#64
  · rw [ite_eq_left he] at hbr ⊢; exact fun m2 hm2 => himp _ _ (hbr m2 hm2)
  · rw [ite_eq_right he] at hbr ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 hbr fun () m2 ⟨e2, c2, l2, R2, hm2, hk2⟩ =>
      ⟨e2, c2, l2, R2, hm2, fun m3 hm3 => himp _ _ (hk2 m3 hm3)⟩

theorem lkTcStateDestroySpec_mono : SpecMono lkTcStateDestroySpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, h⟩ himp
  refine ⟨rt, R, hm,
    lkCps_mono lkNgenDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprMapDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprMapDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprMapDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprMapDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprMapDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprPsetDestroySpec_mono_d2 h fun () _ h =>
    lkCps_mono lkExprPsetDestroySpec_mono_d2 h fun () m1 ⟨oe, ov, R1, hm1, hk1⟩ =>
      ⟨oe, ov, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩⟩

/-- **Direct Verbatim `lkTcStateInitSpec` Preservation (`EngineWpState.lean:1463`)**:
transforms `region stRaw 216` into `sfTcStateInitMem stRaw rt pool envPtr` (owning the 216-byte
`lkTcStateMem` plus freshly allocated `"_kernel_fresh"` string & name in `Hpriv`), preserving
`LkLiveHeapInvCore rt H`, arbitrary separated frame `P`, and
`SfScratchOwned (sfScratchOwn rt) kept`! -/
theorem lkTcStateInitSpec_pres {rt : BitVec 64} {H : LkHeapMap} {stRaw pool envPtr : BitVec 64}
    {P : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m : Mem 64} {Q : Post [i32]}
    (hCore : (LkLiveHeapInvCore rt H ⋆ region stRaw 216 ⋆ P) m)
    (hOwned : SfScratchOwned (sfScratchOwn rt) kept m)
    (hInit : lkTcStateInitSpec (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkTcStateInitSpec (stRaw, rt, pool, envPtr, ()) m
      (fun (ok, ()) m' => Q (ok, ()) m' ∧
        (ok ≠ 0#32 →
          (LkLiveHeapInvCore rt H ⋆ sfTcStateInitMem stRaw rt pool envPtr ⋆ P) m' ∧
          SfScratchOwned (sfScratchOwn rt) kept m'))
      (fun _ _ _ _ => False) := by
  rcases hInit with ⟨ver, R, hmR, hk1⟩
  have hstep1 : ∃ (R0 : Mem 64 → Prop),
      (if envPtr = 0#64 then ver = 0#64 ∧ (region stRaw 216 ⋆ R0) m
       else (cell64 (envPtr + 40#64) ver ⋆ region stRaw 216 ⋆ R0) m) ∧
      (∀ m1,
        (if envPtr = 0#64 then (lkTcStateInitPreNgen stRaw rt pool envPtr 0#64 ⋆ R0) m1
         else (cell64 (envPtr + 40#64) ver ⋆
               lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ R0) m1) →
        ((if envPtr = 0#64 then (lkTcStateInitPreNgen stRaw rt pool envPtr 0#64 ⋆ R) m1
          else (cell64 (envPtr + 40#64) ver ⋆
                lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ R) m1) ∧
         (LkLiveHeapInvCore rt H ⋆
          lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P) m1 ∧
         SfScratchOwned (sfScratchOwn rt) kept m1)) := by
    by_cases henv : envPtr = 0#64
    · rw [ite_eq_left henv] at hmR
      rcases hmR with ⟨rfl, hmR0⟩
      obtain ⟨mR0, hmR0Eq, hR0⟩ := sep_tighten_r hmR0
      refine ⟨Eq mR0, by rw [ite_eq_left henv]; exact ⟨rfl, hmR0Eq⟩, fun m1 hm1 => ?_⟩
      rw [ite_eq_left henv] at hm1 ⊢
      obtain ⟨hRep, hOwn1⟩ := sep_sameDom_replace_coreLocal
        (sfScratchOwned_local (sfScratchOwn_local rt) kept)
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff)
        (fun _ => region_mem_iff)
        (by fperm hCore : ((LkLiveHeapInvCore rt H ⋆ P) ⋆ region stRaw 216) m)
        hmR0Eq hm1 hOwned
      refine ⟨sep_mono_r (fun _ h => h ▸ hR0) hm1, ?_, hOwn1⟩
      rw [lkTcEnvVerTag, ite_eq_left henv]; fperm hRep
    · rw [ite_eq_right henv] at hmR
      have hmR' : ((cell64 (envPtr + 40#64) ver ⋆ region stRaw 216) ⋆ R) m := by fperm hmR
      obtain ⟨mR0, hmR0Eq, hR0⟩ := sep_tighten_r hmR'
      have hmR0Eq' : (cell64 (envPtr + 40#64) ver ⋆ region stRaw 216 ⋆ Eq mR0) m := by fperm hmR0Eq
      refine ⟨Eq mR0, by rw [ite_eq_right henv]; exact hmR0Eq', fun m1 hm1 => ?_⟩
      rw [ite_eq_right henv] at hm1 ⊢
      obtain ⟨hRep, hOwn1⟩ := sep_fixed_sameDom_replace_coreLocal
        (sfScratchOwned_local (sfScratchOwn_local rt) kept)
        cell64_det_b
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff)
        (fun _ => region_mem_iff)
        (by fperm hCore : ((LkLiveHeapInvCore rt H ⋆ P) ⋆ region stRaw 216) m)
        hmR0Eq' hm1 hOwned
      refine ⟨sep_mono_r (fun _ hr => hr ▸ hR0) hm1, by fperm hRep, hOwn1⟩
  obtain ⟨R0, hmR0, hStep1⟩ := hstep1
  refine ⟨ver, R0, hmR0, fun m1 hm1 => ?_⟩
  obtain ⟨hm1R, hCore1, hOwn1⟩ := hStep1 m1 hm1
  obtain ⟨regs1, live1, rm1, Rng, hmNg1, hOomNg, hOkNg⟩ := hk1 m1 hm1R
  let stNoNg : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver)
  obtain ⟨mCore1, mRest1, hu1, hd1,
    ⟨regs0, live0, rm0, addrs0, hnd, hdom, hwf, hCoreM1⟩, hRest1⟩ :=
    sep_iff.mp (by fperm hCore1 :
      (LkLiveHeapInvCore rt H ⋆
        (lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P)) m1)
  have hCoreFlat1 : (MultiHeapInv rt regs0 live0 ⋆
      (lkRtMetaMem rt rm0 ⋆ region (stRaw + 24#64) 16 ⋆ lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P)) m1 :=
    by
      have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0) ⋆
          (lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P)) m1 :=
        sep_iff.mpr ⟨mCore1, mRest1, hu1, hd1, hCoreM1, hRest1⟩
      unfold lkTcStateInitPreNgen at t; dsimp only [stNoNg]; fperm t
  obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r hCoreFlat1
  have hmNg1' : (MultiHeapInv rt regs1 live1 ⋆
      (lkRtMetaMem rt rm1 ⋆ region (stRaw + 24#64) 16 ⋆ Rng)) m1 := by fperm hmNg1
  obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r hmNg1'
  obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
  subst hAEq
  obtain ⟨mB0, hRm0Eq, hB0⟩ := sep_tighten_r (by fperm hA0 :
    (lkRtMetaMem rt rm0 ⋆ (region (stRaw + 24#64) 16 ⋆ lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P)) mA0)
  obtain ⟨mB1, hRm1Eq, hB1⟩ := sep_tighten_r (by fperm hA1 :
    (lkRtMetaMem rt rm1 ⋆ (region (stRaw + 24#64) 16 ⋆ Rng)) mA0)
  have hBEq : mB0 = mB1 := lkRtMetaMem_det_split hRm0Eq hRm1Eq
  subst hBEq
  obtain ⟨mC0, hNg0Eq, hC0⟩ := sep_tighten_r (by fperm hB0 :
    (region (stRaw + 24#64) 16 ⋆ (lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P)) mB0)
  obtain ⟨mC1, hNg1Eq, hC1⟩ := sep_tighten_r hB1
  have hCEq : mC0 = mC1 :=
    sep_fixedDom_cancel (hasFixedDom_region _ 16) (hasFixedDom_region _ 16) hNg0Eq hNg1Eq
  subst hCEq
  have hKept1 : ∀ bp ∈ kept, live0 bp.2 = some (allocCap bp.1.toNat) := by
    intro bp hbp
    obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hOwn1 bp hbp
    obtain ⟨_, hmBEq, _⟩ := sep_tighten_r hmB
    obtain ⟨_, hlvEqB, _⟩ := multiHeapInv_det_split hMh0Eq hmBEq
    rwa [hlvEqB]
  have hmNg1Eq : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm1 ⋆ region (stRaw + 24#64) 16 ⋆
      Eq mC0) m1 := by
    obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh0Eq
    obtain ⟨m2a, _, hu2a, hd2a, h2a, rfl⟩ := sep_iff.mp hRm1Eq
    have t : (MultiHeapInv rt regs0 live0 ⋆ (lkRtMetaMem rt rm1 ⋆
        (region (stRaw + 24#64) 16 ⋆ Eq mC0))) m1 :=
      sep_iff.mpr ⟨m1a, mA0, hu1a, hd1a, h1a, sep_iff.mpr ⟨m2a, mB0, hu2a, hd2a, h2a, hNg0Eq⟩⟩
    fperm t
  refine ⟨regs0, live0, rm1, Eq mC0, hmNg1Eq, fun mOom hoom hmOom => ?_, fun s m2 hs => ?_⟩
  · exact ⟨hOomNg mOom hoom (sep_mono_r (fun _ h => h ▸ hC1) hmOom), fun hne => absurd rfl hne⟩
  · rcases hs with ⟨regs2, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
    have hm2Rng : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
        cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
        bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46) ⋆
        region (stRaw + 24#64) 16 ⋆ Rng) m2 := sep_mono_r (fun _ h => h ▸ hC1) hm2
    have hMkPre := hOkNg s m2 ⟨regs2, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2Rng⟩
    rcases hMkPre with ⟨preH, bs, regs2b, live2b, rm2b, Rmk, hNAt, hSAt, hm2Mk, hOomMk, hOkMk⟩
    have hm2C0 : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
        (lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
         (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ cell64 (s + 8#64) 14#64 ⋆
          cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
          bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46) ⋆
          region (stRaw + 24#64) 16 ⋆ lkHeapObjsMem H addrs0 ⋆ stNoNg ⋆ P))) m2 := by
      have t := sep_mono_r (fun _ h => h ▸ hC0) hm2; fperm t
    obtain ⟨mD0, hMh2Eq, hD0⟩ := sep_tighten_r hm2C0
    have hm2Mk' : (MultiHeapInv rt regs2b live2b ⋆ (lkRtMetaMem rt rm2b ⋆ Rmk)) m2 := by fperm hm2Mk
    obtain ⟨mD1, hMh2bEq, hD1⟩ := sep_tighten_r hm2Mk'
    obtain ⟨rfl, rfl, hDEq⟩ := multiHeapInv_det_split hMh2Eq hMh2bEq
    subst hDEq
    obtain ⟨mE0, hRm2Eq, hE0⟩ := sep_tighten_r hD0
    obtain ⟨mE1, hRm2bEq, hE1⟩ := sep_tighten_r hD1
    have hEEq : mE0 = mE1 := lkRtMetaMem_det_split hRm2Eq hRm2bEq
    subst hEEq
    have hm2MkEq : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
        lkRtMetaMem rt rm2b ⋆ Eq mE0) m2 := by
      obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh2Eq
      have t : (MultiHeapInv rt regs2 (live0.insert s cap1) ⋆
          (lkRtMetaMem rt rm2b ⋆ Eq mE0)) m2 := sep_iff.mpr ⟨m1a, mD0, hu1a, hd1a, h1a, hRm2bEq⟩
      fperm t
    refine ⟨preH, bs, regs2, live0.insert s cap1, rm2b, Eq mE0,
      hNAt, hSAt, hm2MkEq, fun mOom hoom hmOom => ?_, fun nm m3 hnm => ?_⟩
    · refine lkDecCoreSpec_mono _ _ _ _ _ _ (hOomMk mOom hoom (sep_mono_r (fun _ h => h ▸ hE1)
        hmOom)) fun _ m2a h2a => lkDecCoreSpec_mono _ _ _ _ _ _ h2a fun _ m3a ⟨R2, hmR2, hbr⟩ =>
        ⟨R2, hmR2, ?_⟩
      simp only [↓reduceIte] at hbr ⊢
      exact fun m4 hm4 => ⟨hbr m4 hm4, fun hne => absurd rfl hne⟩
    · rcases hnm with ⟨regs3, cap2, hgeom2, hnmNe, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
      have hm3Rmk := sep_mono_r (fun _ h => h ▸ hE1) hm3
      obtain ⟨R3, hm3Ng, hbr3⟩ := hOkMk nm m3 ⟨regs3, cap2, hgeom2, hnmNe, hnmAl, hnmNs, h32, hcap2,
        hlvNoneNm, hm3Rmk⟩
      rw [ite_eq_right hnmNe] at hbr3
      obtain ⟨mNg3, hm3NgEq, hR3⟩ := sep_tighten_r hm3Ng
      refine ⟨Eq mNg3, hm3NgEq, ?_⟩
      rw [ite_eq_right hnmNe]
      intro m4 hm4
      have hQ4 := hbr3 m4 (sep_mono_r (fun _ h => h ▸ hR3) hm4)
      refine ⟨hQ4, fun _ => ?_⟩
      have hm3E0 := sep_mono_r (fun _ h => h ▸ hE0) hm3
      have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
      have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
      obtain ⟨hSWf, hSCs, hSAtPtr⟩ := lkKernelFresh_strObj_atPtr (s := s) h46 hcap1Fit
      obtain ⟨hNWf, hNCs, hNAtPtr⟩ := lkNameMkStr_ctorObj_atPtr
        (p := nm) (pre := 1#64) (s := s) (hash := lkMixHash preH (lkHashStrBytes bs 11#64)) h32
        hcap2Fit
      let sObj : LkHeapObj :=
        { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
      let nmObj : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 2 8, cap := cap2
        , pay := .ctor [1#64, s] (scalarToBytes i64 (lkMixHash preH (lkHashStrBytes bs 11#64))) }
      have hsNeNm : s ≠ nm := fun heq => by
        rw [heq, AllocMap.insert_self] at hlvNoneNm; cases hlvNoneNm
      let Hpriv : LkHeapMap := (LkHeapMap.empty.insert s sObj).insert nm nmObj
      have hHprivMem : lkHeapObjsMem Hpriv [nm, s] = (nmObj.atPtr nm ⋆ sObj.atPtr s) := by
        dsimp only [lkHeapObjsMem, Hpriv]
        rw [lkHeapMap_insert_self, lkHeapMap_insert_ne _ hsNeNm, lkHeapMap_insert_self, sep_emp]
      have hCore3 : ((LkLiveHeapInvCore rt H ⋆
          (lkHeapObjsMem Hpriv [nm, s] ⋆ stNoNg ⋆ P)) ⋆ region (stRaw + 24#64) 16) m3 := by
        have t0 : ((MultiHeapInv rt regs3 ((live0.insert s cap1).insert nm cap2) ⋆
            lkRtMetaMem rt { rm2b with liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat } ⋆
            lkHeapObjsMem H addrs0) ⋆
            ((nmObj.atPtr nm ⋆ sObj.atPtr s) ⋆ stNoNg ⋆ P) ⋆
            region (stRaw + 24#64) 16) m3 := by
          rw [hSAtPtr, hNAtPtr]; fperm hm3E0
        rw [← hHprivMem] at t0
        have t1 : ((MultiHeapInv rt regs3 ((live0.insert s cap1).insert nm cap2) ⋆
            lkRtMetaMem rt { rm2b with liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat } ⋆
            lkHeapObjsMem H addrs0) ⋆
            ((lkHeapObjsMem Hpriv [nm, s] ⋆ stNoNg ⋆ P) ⋆ region (stRaw + 24#64) 16)) m3 := by
          fperm t0
        have hlvNoneNm0 : live0 nm = none := by
          rwa [AllocMap.insert_ne _ hsNeNm.symm] at hlvNoneNm
        have t2 := sep_mono (P' := LkLiveHeapInvCore rt H) (fun _ hc =>
          ⟨regs3, (live0.insert s cap1).insert nm cap2, _, addrs0, hnd, hdom, fun q o hqo => by
            have w := hwf q o hqo
            have hqs : q ≠ s := fun heq => by rw [heq, hlvNoneS] at w; cases w.2.2.2.2.1
            have hqn : q ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at w; cases w.2.2.2.2.1
            refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by
              rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]; exact w.2.2.2.2.1,
              w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun mpD lcap hmb => ?_⟩
            have wm := w.2.2.2.2.2.2.2 mpD lcap hmb
            have hms : mpD ≠ s := fun heq => by rw [heq, hlvNoneS] at wm; cases wm.2.2
            have hmn : mpD ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at wm; cases wm.2.2
            exact ⟨wm.1, wm.2.1, by
              rw [AllocMap.insert_ne _ hmn, AllocMap.insert_ne _ hms]; exact wm.2.2⟩, hc⟩) t1
        fperm t2
      have hOwn3 : SfScratchOwned (sfScratchOwn rt) kept m3 := fun bp hbp => by
        have hlvB := hKept1 bp hbp
        have hlvNoneNm0 : live0 nm = none := by
          rwa [AllocMap.insert_ne _ hsNeNm.symm] at hlvNoneNm
        have hbs : bp.2 ≠ s := fun heq => by rw [heq, hlvNoneS] at hlvB; cases hlvB
        have hbn : bp.2 ≠ nm := fun heq => by rw [heq, hlvNoneNm0] at hlvB; cases hlvB
        exact ⟨regs3, (live0.insert s cap1).insert nm cap2, _, by fperm hm3E0, by
          rw [AllocMap.insert_ne _ hbn, AllocMap.insert_ne _ hbs]; exact hlvB⟩
      obtain ⟨hRep4, hOwn4⟩ := sep_sameDom_replace_coreLocal
        (sfScratchOwned_local (sfScratchOwn_local rt) kept)
        (dom := fun k => ∃ i < 16, k = (stRaw + 24#64) + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ => region_mem_iff)
        hCore3 hm3NgEq hm4 hOwn3
      refine ⟨?_, hOwn4⟩
      have hSt4 : ((lkTcStateMem stRaw rt pool envPtr nm 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          (lkTcEnvVerTag envPtr ver) ⋆ lkHeapObjsMem Hpriv [nm, s]) ⋆
          (LkLiveHeapInvCore rt H ⋆ P)) m4 := by
        unfold lkTcStateMem; dsimp only [stNoNg] at hRep4; fperm hRep4
      have hNdPriv : ([nm, s] : List (BitVec 64)).Nodup :=
        List.nodup_cons.mpr ⟨fun h => hsNeNm (List.mem_singleton.mp h).symm,
          List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      have hDomPriv : ∀ q, (∃ o, Hpriv q = some o) ↔ q ∈ ([nm, s] : List (BitVec 64)) := fun q => by
        constructor
        · rintro ⟨o, ho⟩; dsimp only [Hpriv] at ho
          by_cases hqn : q = nm
          · subst hqn; exact List.mem_cons_self
          · rw [lkHeapMap_insert_ne _ hqn] at ho
            by_cases hqs : q = s
            · subst hqs; exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [lkHeapMap_insert_ne _ hqs] at ho; cases ho
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hms
          · exact ⟨nmObj, by simp [Hpriv, lkHeapMap_insert_self]⟩
          · rw [List.mem_singleton.mp hms]
            exact ⟨sObj, by simp [Hpriv, lkHeapMap_insert_ne, lkHeapMap_insert_self, hsNeNm]⟩
      have hWfPriv : ∀ q o, Hpriv q = some o →
          q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
          o.hdr.rc ≠ 0#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
          (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ 0#64 ∧ mpD ≠ q) := fun q o ho => by
        dsimp only [Hpriv] at ho
        by_cases hqn : q = nm
        · subst hqn; rw [lkHeapMap_insert_self] at ho; cases ho
          exact ⟨hnmNe, hnmNs, hnmAl, by simp [nmObj, lkMkCtorHdr], hNWf, hNCs,
            fun _ _ h => by cases h⟩
        · rw [lkHeapMap_insert_ne _ hqn] at ho
          by_cases hqs : q = s
          · subst hqs; rw [lkHeapMap_insert_self] at ho; cases ho
            exact ⟨hsNe, hsNs, hsAl, by simp [sObj, lkStrHdr], hSWf, hSCs,
              fun _ _ h => by cases h⟩
          · rw [lkHeapMap_insert_ne _ hqs] at ho; cases ho
      have hInit4 := sep_mono (P' := sfTcStateInitMem stRaw rt pool envPtr) (fun _ hmS =>
        ⟨nm, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
         0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, lkTcEnvVerTag envPtr ver,
         Hpriv, [nm, s], hNdPriv, hDomPriv, hWfPriv, hmS⟩) hSt4
      fperm hInit4

/-- Non-freeing `lk_tc_state_destroy(st)` specification (real sub-spec of `lkTcStateDestroySpec`,
ZERO mocks!): absorbs `Hpriv` into tracked `H`, runs non-freeing `lkDecNonFreeSpec` on `ngen.pfx`,
and clears all 7 empty (`es = 0#64`) caches. Directly inhabits `SfTcStateFrameOk`
for ALL `H`, `P`, and `kept` with `sfScratchOwn rt`! -/
@[expose] def sfTcStateDestroyNonFreeSpec (rt : BitVec 64) : Spec [i64] [] :=
  fun (st, ()) m Q _ =>
    ∃ (pool env ngPfx ngIdx envVer : BitVec 64) (R : Mem 64 → Prop),
      (∀ (H0 Hpriv : LkHeapMap) (addrs0 privAddrs : List (BitVec 64))
         (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (F : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H0 addrs0 ⋆
         lkHeapObjsMem Hpriv privAddrs ⋆ F) m →
        ∀ q o, Hpriv q = some o → live q = some o.cap ∧
          (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) → live mpD = some lcap)) ∧
      (lkTcStateMem st rt pool env ngPfx ngIdx
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ R) m ∧
      if ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true then
        ∀ m', (lkTcStateMem st rt pool 0#64 1#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ R) m' → Q () m'
      else
        ∃ (hdr : LeanObjHdr) (Rdec : Mem 64 → Prop),
          lkRcIsLastRef hdr.rc = false ∧
          (lkTcStateMem st rt pool env ngPfx ngIdx
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆
           LeanObjHdr.bytesRep.atPtr ngPfx hdr ⋆ Rdec) m ∧
          (∀ H0, LkLiveHeapInv rt H0 m → ∃ o, H0 ngPfx = some o) ∧
          ∀ m', (lkTcStateMem st rt pool 0#64 1#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
           LeanObjHdr.bytesRep.atPtr ngPfx (lkDecRc1 hdr) ⋆ Rdec) m' → Q () m'

theorem sfTcStateDestroyNonFreeSpec_mono (rt : BitVec 64) :
    SpecMono (sfTcStateDestroyNonFreeSpec rt) := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pool, env, ngPfx, ngIdx, envVer, R, hPriv, hm, hbr⟩ himp
  refine ⟨pool, env, ngPfx, ngIdx, envVer, R, hPriv, hm, ?_⟩
  by_cases hsc : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true
  · rw [ite_eq_left hsc] at hbr ⊢; exact fun m' hm' => himp _ _ (hbr m' hm')
  · rw [ite_eq_right hsc] at hbr ⊢
    rcases hbr with ⟨hdr, Rdec, hnl, hmd, hdom, hk⟩
    exact ⟨hdr, Rdec, hnl, hmd, hdom, fun m' hm' => himp _ _ (hk m' hm')⟩

/-- Direct refinement `sfTcStateDestroyNonFreeSpec rt ⊆ lkTcStateDestroySpec`: discharges
`Func.wp Γ lk_tc_state_destroy.body` immediately via `lk_tc_state_destroy_wp`! -/
theorem sfTcStateDestroyNonFreeSpec_to_destroySpec {rt : BitVec 64} :
    ∀ xs m Q X, sfTcStateDestroyNonFreeSpec rt xs m Q X → lkTcStateDestroySpec xs m Q X := by
  rintro ⟨st, ⟨⟩⟩ m Q X ⟨pool, env, ngPfx, ngIdx, envVer, R, _, hm, hbr⟩
  have hTail : ∀ (Rtail : Mem 64 → Prop) (m2 : Mem 64),
      (lkTcStateMem st rt pool env 1#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ Rtail) m2 →
      (∀ m3,
        (lkTcStateMem st rt pool 0#64 1#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ Rtail) m3 → Q () m3) →
      lkCps lkExprMapDestroySpec (rt, st + 40#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 64#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 88#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 112#64, ()) (fun () =>
      lkCps lkExprMapDestroySpec (rt, st + 136#64, ()) (fun () =>
      lkCps lkExprPsetDestroySpec (rt, st + 160#64, ()) (fun () =>
      lkCps lkExprPsetDestroySpec (rt, st + 184#64, ()) (fun () m8 =>
        ∃ (oe ov : BitVec 64) (R8 : Mem 64 → Prop),
          (cell64 (st + 16#64) oe ⋆ cell64 (st + 208#64) ov ⋆ R8) m8 ∧
          ∀ m9, (cell64 (st + 16#64) 0#64 ⋆ cell64 (st + 208#64) 0#64 ⋆ R8) m9 →
            Q () m9))))))) m2 := by
    intro Rtail m2 hm2 hQ2
    have hMap0 : ∀ (mp : BitVec 64) (Rm : Mem 64 → Prop) (mx : Mem 64) (K : Post []),
        (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx →
        (∀ mx', (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
        lkCps lkExprMapDestroySpec (rt, mp, ()) K mx := fun mp Rm mx K hmx hKx =>
      ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
        ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
    have hPset0 : ∀ (sp : BitVec 64) (Rm : Mem 64 → Prop) (mx : Mem 64) (K : Post []),
        (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx →
        (∀ mx', (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
        lkCps lkExprPsetDestroySpec (rt, sp, ()) K mx := fun sp Rm mx K hmx hKx =>
      ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
        ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
    unfold lkTcStateMem at hm2
    let Rf0 := cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) env ⋆
      lkNameGenMem (st + 24#64) 1#64 0#64 ⋆ cell64 (st + 208#64) envVer ⋆ Rtail
    let M0 := lkExprMapMem (st + 40#64) 0#64 0#64 0#64
    let M1 := lkExprMapMem (st + 64#64) 0#64 0#64 0#64
    let M2 := lkExprMapMem (st + 88#64) 0#64 0#64 0#64
    let M3 := lkExprMapMem (st + 112#64) 0#64 0#64 0#64
    let M4 := lkExprMapMem (st + 136#64) 0#64 0#64 0#64
    let S0 := lkExprPsetMem (st + 160#64) 0#64 0#64 0#64
    let S1 := lkExprPsetMem (st + 184#64) 0#64 0#64 0#64
    refine hMap0 (st + 40#64) (M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m2 _ (by fperm hm2)
      fun m3 hm3 =>
      hMap0 (st + 64#64) (M0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m3 _ (by fperm hm3) fun m4 hm4 =>
      hMap0 (st + 88#64) (M0 ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m4 _ (by fperm hm4) fun m5 hm5 =>
      hMap0 (st + 112#64) (M0 ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m5 _ (by fperm hm5) fun m6 hm6 =>
      hMap0 (st + 136#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1 ⋆ Rf0) m6 _ (by fperm hm6) fun m7 hm7 =>
      hPset0 (st + 160#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1 ⋆ Rf0) m7 _ (by fperm hm7) fun m8 hm8 =>
      hPset0 (st + 184#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ Rf0) m8 _ (by fperm hm8) fun m9 hm9 =>
        ⟨env, envVer,
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ lkNameGenMem (st + 24#64) 1#64 0#64 ⋆
          M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rtail,
          by dsimp only [Rf0] at hm9; fperm hm9, fun m10 hm10 =>
          hQ2 m10 (by
            unfold lkTcStateMem
            dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm10
            fperm hm10)⟩
  by_cases hsc : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true
  · rw [ite_eq_left hsc] at hbr
    refine ⟨rt, _, by unfold lkTcStateMem at hm; framecalc using hm,
      ngPfx, ngIdx, _, by unfold lkTcStateMem at hm; framecalc using hm, fun m1 hm1 => ?_⟩
    refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left hsc]
    exact hTail R m1 (by unfold lkTcStateMem; framecalc using hm1) hbr
  · rw [ite_eq_right hsc] at hbr
    rcases hbr with ⟨hdr, Rdec, hnl, hmd, _, hk⟩
    refine ⟨rt, _, by unfold lkTcStateMem at hmd; framecalc using hmd,
      ngPfx, ngIdx, _, by unfold lkTcStateMem at hmd; framecalc using hmd, fun m1 hm1 => ?_⟩
    refine Or.inr ?_; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_right hsc]
    have hm1' : (LeanObjHdr.bytesRep.atPtr ngPfx hdr ⋆
        (lkTcStateMem st rt pool env 1#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ Rdec)) m1 := by
      unfold lkTcStateMem; framecalc using hm1
    refine ⟨hdr, _, hnl, hm1', fun m2 hm2 => ?_⟩
    exact hTail (LeanObjHdr.bytesRep.atPtr ngPfx (lkDecRc1 hdr) ⋆ Rdec) m2
      (by framecalc using hm2) (fun m3 hm3 => hk m3 (by framecalc using hm3))

/-- **Concrete Zero-Mock `SfTcStateFrameOk` (`UnivAddDeclIndWpBase.lean:894`)**:
instantiated directly from verbatim `lkTcStateInitSpec` (`EngineWpState.lean:1463`) and real
`sfTcStateDestroyNonFreeSpec rt` (sub-spec of `lkTcStateDestroySpec`, `EngineWpState.lean:1487`),
absorbing `Hpriv` and advancing `H ⊆_heap H'`! -/
theorem sfTcStateFrameOk_real (rt : BitVec 64) :
    SfTcStateFrameOk rt lkTcStateInitSpec (sfTcStateDestroyNonFreeSpec rt)
      sfTcStateInitMem (sfScratchOwn rt) where
  stInit_mono := lkTcStateInitSpec_mono
  stDest_mono := sfTcStateDestroyNonFreeSpec_mono rt
  stInit_header := sfTcStateInitMem_header
  stInit_pres := fun _ hCore hOwned hInit => lkTcStateInitSpec_pres hCore hOwned hInit
  stDest_pres := by
    intro H stRaw pool envPtr P kept m Q hCore hOwned
      ⟨poolD, envD, ngPfx, ngIdx, envVer, R, hPrivLive, hmD, hbr⟩
    obtain ⟨mC, mRest, huCR, hdCR,
      ⟨regs0, live0, rm0, addrs0, hnd0, hdom0, hwf0, hCoreM⟩, hRest⟩ :=
      sep_iff.mp (by fperm hCore :
        (LkLiveHeapInvCore rt H ⋆ (sfTcStateInitMem stRaw rt pool envPtr ⋆ P)) m)
    obtain ⟨mSt, mP, huSP, hdSP,
      ⟨ngP, ngI, c0e, c0c, c0l, c1e, c1c, c1l, c2e, c2c, c2l, c3e, c3c, c3l, c4e, c4c, c4l,
       s0e, s0c, s0l, s1e, s1c, s1l, ev, Hpriv, privAddrs, hndP, hdomP, hwfP, hStM⟩, hPmP⟩ :=
      sep_iff.mp hRest
    have hmFlat : (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0 ⋆
        lkHeapObjsMem Hpriv privAddrs ⋆
        (lkTcStateMem stRaw rt pool envPtr ngP ngI c0e c0c c0l c1e c1c c1l c2e c2c c2l
          c3e c3c c3l c4e c4c c4l s0e s0c s0l s1e s1c s1l ev ⋆ P)) m := by
      have t : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆ lkHeapObjsMem H addrs0) ⋆
          ((lkTcStateMem stRaw rt pool envPtr ngP ngI c0e c0c c0l c1e c1c c1l c2e c2c c2l
            c3e c3c c3l c4e c4c c4l s0e s0c s0l s1e s1c s1l ev ⋆
            lkHeapObjsMem Hpriv privAddrs) ⋆ P)) m :=
        sep_iff.mpr ⟨mC, mRest, huCR, hdCR, hCoreM, sep_iff.mpr ⟨mSt, mP, huSP, hdSP, hStM, hPmP⟩⟩
      fperm t
    have hPrivLv := hPrivLive H Hpriv addrs0 privAddrs regs0 live0 rm0 _ hmFlat
    have hDisjHP : ∀ q, H q = none ∨ Hpriv q = none := fun q => by
      cases hq1 : H q with
      | none => exact Or.inl rfl
      | some o1 =>
        cases hq2 : Hpriv q with
        | none => exact Or.inr rfl
        | some o2 =>
          have hm1 : q ∈ addrs0 := (hdom0 q).mp ⟨o1, hq1⟩
          have hm2 : q ∈ privAddrs := (hdomP q).mp ⟨o2, hq2⟩
          exact False.elim (sep_disjoint_mem_ne
            (by fperm hmFlat : (lkHeapObjsMem H addrs0 ⋆
              (lkHeapObjsMem Hpriv privAddrs ⋆ _)) m)
            (fun _ h => lkHeapObjsMem_obj_mem_base hm1 hq1 h)
            (fun _ h => sep_mem_of_left h fun _ h2 => lkHeapObjsMem_obj_mem_base hm2 hq2 h2) rfl)
    let Hm : LkHeapMap := fun q => match H q with | some o => some o | none => Hpriv q
    have hLeHm : H ⊆_heap Hm := fun q o _ hqo =>
      ⟨o, by dsimp only [Hm]; rw [hqo], rfl, rfl, rfl, rfl⟩
    have hndM : (addrs0 ++ privAddrs).Nodup := by
      rw [List.nodup_append]; refine ⟨hnd0, hndP, fun q hq1 r hq2 heq => ?_⟩
      subst heq
      obtain ⟨o1, ho1⟩ := (hdom0 q).mpr hq1
      obtain ⟨o2, ho2⟩ := (hdomP q).mpr hq2
      rcases hDisjHP q with h1 | h2
      · rw [h1] at ho1; cases ho1
      · rw [h2] at ho2; cases ho2
    have hdomM : ∀ q, (∃ o, Hm q = some o) ↔ q ∈ addrs0 ++ privAddrs := fun q => by
      rw [List.mem_append]; dsimp only [Hm]
      cases hq1 : H q with
      | some o1 => exact ⟨fun _ => Or.inl ((hdom0 q).mp ⟨o1, hq1⟩), fun _ => ⟨o1, rfl⟩⟩
      | none =>
        constructor
        · rintro ⟨o2, ho2⟩; exact Or.inr ((hdomP q).mp ⟨o2, ho2⟩)
        · rintro (h1 | h2)
          · obtain ⟨o1, ho1⟩ := (hdom0 q).mpr h1; rw [hq1] at ho1; cases ho1
          · exact (hdomP q).mpr h2
    have hCoreMerged : ((LkLiveHeapInvCore rt Hm ⋆ P) ⋆ region stRaw 216) m := by
      have hmObjs := lkHeapObjsMem_append_disj hDisjHP hdom0 hdomP
      have h1 : ((MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
          lkHeapObjsMem Hm (addrs0 ++ privAddrs)) ⋆ (P ⋆ region stRaw 216)) m := by
        rw [hmObjs]
        have hstReg : (region stRaw 216 ⋆ (MultiHeapInv rt regs0 live0 ⋆ lkRtMetaMem rt rm0 ⋆
            lkHeapObjsMem H addrs0 ⋆ lkHeapObjsMem Hpriv privAddrs ⋆ P)) m :=
          sep_mono (fun _ hs => lkTcStateMem_to_region hs) (by fperm hmFlat)
        fperm hstReg
      have h2 := sep_mono (P' := LkLiveHeapInvCore rt Hm) (fun _ hc =>
        ⟨regs0, live0, rm0, addrs0 ++ privAddrs, hndM, hdomM, fun q o hqo => by
          dsimp only [Hm] at hqo
          cases hq1 : H q with
          | some o1 => rw [hq1] at hqo; cases hqo; exact hwf0 q o hq1
          | none =>
            rw [hq1] at hqo
            have wp := hwfP q o hqo
            have wl := hPrivLv q o hqo
            exact ⟨wp.1, wp.2.1, wp.2.2.1, wp.2.2.2.1, wl.1, wp.2.2.2.2.1, wp.2.2.2.2.2.1,
              fun mpD lc hmb => ⟨(wp.2.2.2.2.2.2 mpD lc hmb).1, (wp.2.2.2.2.2.2 mpD lc hmb).2,
                wl.2 mpD lc hmb⟩⟩, hc⟩) h1
      fperm h2
    obtain ⟨mR, hmDEq, hR⟩ := sep_tighten_r hmD
    refine ⟨poolD, envD, ngPfx, ngIdx, envVer, Eq mR, hPrivLive, hmDEq, ?_⟩
    by_cases hsc : ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true
    · rw [ite_eq_left hsc] at hbr ⊢
      intro m' hm'
      obtain ⟨hRep, hOwn'⟩ := sep_sameDom_replace_coreLocal
        (sfScratchOwned_local (sfScratchOwn_local rt) kept)
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff)
        (fun _ h => region_mem_iff (lkTcStateMem_to_region h))
        hCoreMerged hmDEq hm' hOwned
      have hCore' : (LkLiveHeapInvCore rt Hm ⋆ region stRaw 216 ⋆ P) m' := by
        have t1 : (lkTcStateMem stRaw rt poolD 0#64 1#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ (LkLiveHeapInvCore rt Hm ⋆ P)) m' := by fperm hRep
        have t2 := sep_mono (P' := region stRaw 216) (fun _ h => lkTcStateMem_to_region h) t1
        fperm t2
      exact ⟨hbr m' (sep_mono_r (fun _ h => h ▸ hR) hm'), Hm, hLeHm, hCore', hOwn'⟩
    · rw [ite_eq_right hsc] at hbr ⊢
      rcases hbr with ⟨hdr, Rdec, hnl, hmd, hdomNg, hk⟩
      have hInvHm : LkLiveHeapInv rt Hm m :=
        ⟨P ⋆ region stRaw 216, by fperm hCoreMerged⟩
      obtain ⟨eo, heo⟩ := hdomNg Hm hInvHm
      obtain ⟨Fobj, hObjM⟩ := lkLiveHeapInv_obj_sep hInvHm heo
      have hHdrEq : hdr = eo.hdr := by
        have h1 : (cell64 ngPfx hdr.toWord ⋆
            (lkTcStateMem stRaw rt poolD envD ngPfx ngIdx
              0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
              0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ Rdec)) m := by
          change (lkTcStateMem stRaw rt poolD envD ngPfx ngIdx
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆ cell64 ngPfx hdr.toWord ⋆ Rdec) m at hmd
          fperm hmd
        have h2 : (cell64 ngPfx eo.hdr.toWord ⋆ (eo.pay.atPtr ngPfx eo.cap ⋆ Fobj)) m := by
          dsimp only [LkHeapObj.atPtr] at hObjM
          change ((cell64 ngPfx eo.hdr.toWord ⋆ eo.pay.atPtr ngPfx eo.cap) ⋆ Fobj) m at hObjM
          fperm hObjM
        have hw : hdr.toWord = eo.hdr.toWord :=
          Env.ProofsUpstreamBase.upCell64_det ⟨_, h1⟩ ⟨_, h2⟩
        have hfw := congrArg LeanObjHdr.fromWord hw
        rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at hfw
      subst hHdrEq
      have hmdGrp : ((lkTcStateMem stRaw rt poolD envD ngPfx ngIdx
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆
          LeanObjHdr.bytesRep.atPtr ngPfx eo.hdr) ⋆ Rdec) m := by fperm hmd
      obtain ⟨mRdec, hmdEq, hRdec⟩ := sep_tighten_r hmdGrp
      have hmdEq' : (lkTcStateMem stRaw rt poolD envD ngPfx ngIdx
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆
          LeanObjHdr.bytesRep.atPtr ngPfx eo.hdr ⋆ Eq mRdec) m := by fperm hmdEq
      refine ⟨eo.hdr, Eq mRdec, hnl, hmdEq', hdomNg, fun m' hm' => ?_⟩
      have hQ := hk m' (sep_mono_r (fun _ hr => hr ▸ hRdec) hm')
      -- Perform the 2 disjoint same-domain replacements in 2 steps via an intermediate memory
      -- `mMid` constructed by swapping only `stRaw[0..216)` first, then `ngPfx[0..8)`!
      obtain ⟨mSt0, mHdrR0, hu0, hd0, hSt0, hHdrR0⟩ :=
        sep_iff.mp (by fperm hmdEq' :
          (lkTcStateMem stRaw rt poolD envD ngPfx ngIdx
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 envVer ⋆
           (LeanObjHdr.bytesRep.atPtr ngPfx eo.hdr ⋆ Eq mRdec)) m)
      obtain ⟨mHdr0, _, huH0, hdH0, hHdr0, rfl⟩ := sep_iff.mp hHdrR0
      obtain ⟨mSt1, mHdrR1, hu1, hd1, hSt1, hHdrR1⟩ :=
        sep_iff.mp (by fperm hm' :
          (lkTcStateMem stRaw rt poolD 0#64 1#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
           (LeanObjHdr.bytesRep.atPtr ngPfx (lkDecRc1 eo.hdr) ⋆ Eq mRdec)) m')
      obtain ⟨mHdr1, _, huH1, hdH1, hHdr1, rfl⟩ := sep_iff.mp hHdrR1
      have hdomSt : ∀ k : BitVec 64, k ∈ mSt0 ↔ k ∈ mSt1 := fun k =>
        (region_mem_iff (lkTcStateMem_to_region hSt0) k).trans
          (region_mem_iff (lkTcStateMem_to_region hSt1) k).symm
      have hdMid0 : mSt1.inter mHdrR0 = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem] at hd0 ⊢
        intro k hk; rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
        exact hd0 k (by
          rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
          exact ⟨(hdomSt k).mpr hk.1, hk.2⟩)
      let mMid : Mem 64 := mSt1.union mHdrR0
      obtain ⟨hMidCore, hMidOwn⟩ := sep_sameDom_replace_coreLocal
        (sfScratchOwned_local (sfScratchOwn_local rt) kept)
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff)
        (fun _ h => region_mem_iff (lkTcStateMem_to_region h))
        hCoreMerged
        (sep_iff.mpr ⟨mSt0, mHdrR0, hu0, hd0, hSt0, rfl⟩)
        (sep_iff.mpr ⟨mSt1, mHdrR0, rfl, hdMid0, hSt1, rfl⟩) hOwned
      have hdMidH0 : mHdr0.inter (mSt1.union mRdec) = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk; rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff,
          Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
        rcases hk.2 with h1 | h2
        · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdMid0 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, ← huH0,
              Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact ⟨h1, Or.inl hk.1⟩)
        · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdH0 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk.1, h2⟩)
      have hdMidH1 : mHdr1.inter (mSt1.union mRdec) = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk; rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff,
          Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
        rcases hk.2 with h1 | h2
        · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, ← huH1,
              Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact ⟨h1, Or.inl hk.1⟩)
        · exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdH1 k)
            (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hk.1, h2⟩)
      have huMid0 : mHdr0.union (mSt1.union mRdec) = mMid := by
        apply Std.ExtHashMap.ext_getElem?; intro k
        simp only [mMid, ← huH0, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
        by_cases hk : k ∈ mSt1
        · have hnH : k ∉ mHdr0 := fun h =>
            (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdMid0 k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, ← huH0,
                Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact ⟨hk, Or.inl h⟩)
          have hnR : k ∉ mRdec := fun h =>
            (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdMid0 k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, ← huH0,
                Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact ⟨hk, Or.inr h⟩)
          simp only [Std.ExtHashMap.getElem?_eq_none hnH, Std.ExtHashMap.getElem?_eq_none hnR,
            Option.none_or, Option.or_none]
        · simp only [Std.ExtHashMap.getElem?_eq_none hk, Option.or_none]
      have huMid1 : mHdr1.union (mSt1.union mRdec) = m' := by
        apply Std.ExtHashMap.ext_getElem?; intro k
        simp only [← hu1, ← huH1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
        by_cases hk : k ∈ mSt1
        · have hnH : k ∉ mHdr1 := fun h =>
            (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, ← huH1,
                Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact ⟨hk, Or.inl h⟩)
          have hnR : k ∉ mRdec := fun h =>
            (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k)
              (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff, ← huH1,
                Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact ⟨hk, Or.inr h⟩)
          simp only [Std.ExtHashMap.getElem?_eq_none hnH, Std.ExtHashMap.getElem?_eq_none hnR,
            Option.none_or, Option.or_none]
        · simp only [Std.ExtHashMap.getElem?_eq_none hk, Option.or_none]
      have hMidCore' : (LkLiveHeapInvCore rt Hm ⋆ (region stRaw 216 ⋆ P)) mMid := by
        have t1 : (lkTcStateMem stRaw rt poolD 0#64 1#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ (LkLiveHeapInvCore rt Hm ⋆ P)) mMid := by
          fperm hMidCore
        have t2 := sep_mono (P' := region stRaw 216) (fun _ h => lkTcStateMem_to_region h) t1
        fperm t2
      have hFinCore := lkLiveHeapInvCore_decShared_hdr heo hMidCore'
        (sep_iff.mpr ⟨mHdr0, mSt1.union mRdec, huMid0, hdMidH0, hHdr0, rfl⟩)
        (sep_iff.mpr ⟨mHdr1, mSt1.union mRdec, huMid1, hdMidH1, hHdr1, rfl⟩)
      have hFinOwn : SfScratchOwned (sfScratchOwn rt) kept m' := by
        obtain ⟨mCM, mRM, huCM, hdCM, ⟨regsM, liveM, rmM, addrsM, hndM', hdomM', _, hCM⟩, hRM⟩ :=
          sep_iff.mp hMidCore'
        have hMidMh : (MultiHeapInv rt regsM liveM ⋆
            (lkRtMetaMem rt rmM ⋆ lkHeapObjsMem Hm addrsM ⋆ region stRaw 216 ⋆ P)) mMid := by
          have t : ((MultiHeapInv rt regsM liveM ⋆ lkRtMetaMem rt rmM ⋆ lkHeapObjsMem Hm addrsM) ⋆
              (region stRaw 216 ⋆ P)) mMid := sep_iff.mpr ⟨mCM, mRM, huCM, hdCM, hCM, hRM⟩
          fperm t
        have hmemM' : ngPfx ∈ addrsM := (hdomM' ngPfx).mp ⟨eo, heo⟩
        have hDecEq : Hm.decSharedAt ngPfx =
            Hm.insert ngPfx { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [heo]
        have hrepM := lkHeapObjsMem_replace_hdr hndM' hmemM' heo
          (by fperm hMidMh : (lkHeapObjsMem Hm addrsM ⋆
            (MultiHeapInv rt regsM liveM ⋆ lkRtMetaMem rt rmM ⋆ region stRaw 216 ⋆ P)) mMid)
          (sep_iff.mpr ⟨mHdr0, mSt1.union mRdec, huMid0, hdMidH0, hHdr0, rfl⟩)
          (sep_iff.mpr ⟨mHdr1, mSt1.union mRdec, huMid1, hdMidH1, hHdr1, rfl⟩)
        rw [← hDecEq] at hrepM
        have hMidMh' : (MultiHeapInv rt regsM liveM ⋆
            (lkRtMetaMem rt rmM ⋆ lkHeapObjsMem (Hm.decSharedAt ngPfx) addrsM ⋆
             region stRaw 216 ⋆ P)) m' := by fperm hrepM
        intro bp hbp
        obtain ⟨regsB, liveB, RB, hmB, hlvB⟩ := hMidOwn bp hbp
        obtain ⟨_, h1Eq, _⟩ := sep_tighten_r hMidMh
        obtain ⟨_, hBEq, _⟩ := sep_tighten_r hmB
        obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split h1Eq hBEq
        rw [← hlvEq] at hlvB
        exact ⟨regsM, liveM, _, hMidMh', hlvB⟩
      exact ⟨hQ, Hm.decSharedAt ngPfx, hLeHm.trans (lkHeapLe_of_decSharedAt Hm ngPfx),
        by fperm hFinCore, hFinOwn⟩

/-- **Formal Obstruction Theorem for Upstream `SfTcStateFrameOk.stDest_pres` on Freeing Teardown:**
Because upstream `UnivAddDeclIndWpBase.SfTcStateFrameOk.stDest_pres` quantifies universally over
`∀ kept` WITHOUT disjointness from `StInitMem`'s private allocations, NO spec `S_stDest` that
genuinely frees an allocated `c0_mheap` block `q` (such as `ngen`'s `rc = 1` `"_kernel_fresh"`
string/name or any non-empty cache array `es`) can satisfy `SfTcStateFrameOk ... (sfScratchOwn rt)`
(adversarial `kept := [(szQ, q)]` holds before `S_stDest` and fails after `live' q = none`).
This certifies why our `sfTcStateFrameOk_real` uses `sfTcStateDestroyNonFreeSpec` to plug into
upstream `SF-3b`, while full-freeing top-level drivers use `lkTcStateDestroyExtSpec` below! -/
theorem sfTcStateFrameOk_freeing_obstruction {rt : BitVec 64}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hOk : SfTcStateFrameOk rt S_stInit S_stDest StInitMem (sfScratchOwn rt))
    {H : LkHeapMap} {stRaw pool envPtr szQ q : BitVec 64}
    {P R0 : Mem 64 → Prop} {regs0 : List RegionEntry} {live0 : AllocMap}
    {m : Mem 64} {Q : Post []}
    (hCore : (LkLiveHeapInvCore rt H ⋆ StInitMem stRaw rt pool envPtr ⋆ P) m)
    (hMh0 : (MultiHeapInv rt regs0 live0 ⋆ R0) m)
    (hLive0 : live0 q = some (allocCap szQ.toNat))
    (hPre : S_stDest (stRaw, ()) m Q (fun _ _ _ _ => False))
    (hFrees : ∀ m', Q () m' → ∃ regs' live' R', (MultiHeapInv rt regs' live' ⋆ R') m' ∧
      live' q = none)
    (hNonVac : ∀ Q', S_stDest (stRaw, ()) m Q' (fun _ _ _ _ => False) → ∃ m', Q' () m') :
    False := by
  have hOwn0 : SfScratchOwned (sfScratchOwn rt) [(szQ, q)] m := fun bp hbp => by
    simp only [List.mem_singleton] at hbp; subst hbp
    exact ⟨regs0, live0, R0, hMh0, hLive0⟩
  have hPres := hOk.stDest_pres hCore hOwn0 hPre
  obtain ⟨m', hQm', _, _, _, hOwn'⟩ := hNonVac _ hPres
  obtain ⟨regs', live', R', hMh', hNone'⟩ := hFrees m' hQm'
  obtain ⟨regsA, liveA, RA, hMhA, hSomeA⟩ := hOwn' (szQ, q) List.mem_cons_self
  obtain ⟨_, h1Eq, _⟩ := sep_tighten_r hMh'
  obtain ⟨_, h2Eq, _⟩ := sep_tighten_r hMhA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split h1Eq h2Eq
  rw [← hlvEq, hNone'] at hSomeA
  cases hSomeA

end

/-! ## 3. Concrete `SfCheckFileEmptyHeapOk` & Arena Runtime Framing (`lk_rt_*`, `c0_mheap_*`) -/

private theorem lkEnvFullMem_to_region64 {env es cap len tombs : BitVec 64} {qi tl : BitVec 32}
    {ver upEnv upGen : BitVec 64} {m : Mem 64}
    (h : lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen m) : region env 64 m := by
  unfold lkEnvFullMem lkEnvStructMem at h
  have r8 : (region env 8 ⋆ (cell64 (env + 8#64) cap ⋆ cell64 (env + 16#64) len ⋆
      cell64 (env + 24#64) tombs ⋆ cell (t := i32) (env + 32#64) qi ⋆
      cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 40#64) ver ⋆
      cell64 (env + 48#64) upEnv ⋆ cell64 (env + 56#64) upGen)) m :=
    sep_mono (P := cell64 env es) (fun _ => cell_to_region (b := 8)) (by fperm h)
  have r16 := reg_step_b (n := 8) (n2 := 8) (cell64 (env + 8#64) cap) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r8)
  have r24 := reg_step_b (n := 16) (n2 := 8) (cell64 (env + 16#64) len) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r16)
  have r32 := reg_step_b (n := 24) (n2 := 8) (cell64 (env + 24#64) tombs) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r24)
  have r36 := reg_step_b (n := 32) (n2 := 4) (cell (t := i32) (env + 32#64) qi) (by decide)
    (fun _ => cell_to_region (b := 4)) (by fperm r32)
  have r40 := reg_step_b (n := 36) (n2 := 4) (cell (t := i32) (env + 36#64) tl) (by decide)
    (fun _ => cell_to_region (b := 4)) (by fperm r36)
  have r48 := reg_step_b (n := 40) (n2 := 8) (cell64 (env + 40#64) ver) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r40)
  have r56 : (region env 56 ⋆ cell64 (env + 56#64) upGen) m :=
    reg_step_b (n := 48) (n2 := 8) (cell64 (env + 48#64) upEnv) (by decide)
      (fun _ => cell_to_region (b := 8)) (by fperm r48)
  exact reg_step64_b (n := 56) (by decide) r56

private theorem array64_to_region_d2 : ∀ {a : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
    xs.length * 8 ≤ 2 ^ 64 → array64 a xs m → region a (xs.length * 8) m
  | a, [], m, _, h => by simpa [array64, region_zero] using h
  | a, x :: xs, m, hfit, h => by
    rw [array64_cons] at h
    have h1 := sep_mono (fun _ c => cell_to_region (b := 8) c) h
    have h2 := sep_mono_r (fun _ hr => array64_to_region_d2 (by simp at hfit; omega) hr) h1
    exact reg_merge_b (n1 := 8) (n2 := xs.length * 8) (by simp; omega) hfit h2

private theorem lkRtSlot_to_region {rt : BitVec 64} {m : Mem 64} (h : lkRtSlot rt m) :
    region rt 1600 m := by
  rcases h with ⟨w0, w1, w2, w3, w4, w5, hm⟩
  have hMh : (mheapSlot rt ⋆ (cell64 (rt + 1552#64) w0 ⋆ cell64 (rt + 1560#64) w1 ⋆
      cell64 (rt + 1568#64) w2 ⋆ cell64 (rt + 1576#64) w3 ⋆ cell64 (rt + 1584#64) w4 ⋆
      cell64 (rt + 1592#64) w5)) m := by fperm hm
  have hMhReg : ∀ m1, mheapSlot rt m1 → region rt 1552 m1 := by
    rintro m1 ⟨nr, act, hs, bs, es, hhs, hbs, hes, hm1⟩
    have r8 : (region rt 8 ⋆ (cell64 (rt + 8#64) act ⋆ array64 (rt + 16#64) hs ⋆
        array64 (rt + 528#64) bs ⋆ array64 (rt + 1040#64) es)) m1 :=
      sep_mono (P := cell64 rt nr) (fun _ => cell_to_region (b := 8)) (by fperm hm1)
    have r16 := reg_step_b (n := 8) (n2 := 8) (cell64 (rt + 8#64) act) (by decide)
      (fun _ => cell_to_region (b := 8)) (by fperm r8)
    have r528 := reg_step_b (n := 16) (n2 := 512) (array64 (rt + 16#64) hs) (by decide)
      (fun _ ha => by have := array64_to_region_d2 (by rw [hhs]; decide) ha; rwa [hhs] at this)
      (by fperm r16)
    have r1040 : (region rt 1040 ⋆ array64 (rt + 1040#64) es) m1 :=
      reg_step_b (n := 528) (n2 := 512) (array64 (rt + 528#64) bs) (by decide)
        (fun _ ha => by have := array64_to_region_d2 (by rw [hbs]; decide) ha; rwa [hbs] at this)
        (by fperm r528)
    have r1552 := sep_mono_r
      (fun _ ha => by have := array64_to_region_d2 (by rw [hes]; decide) ha; rwa [hes] at this)
      r1040
    exact reg_merge_b (n1 := 1040) (n2 := 512) (n := 1552) rfl (by decide) r1552
  have r1552 := sep_mono hMhReg hMh
  have r1560 := reg_step_b (n := 1552) (n2 := 8) (cell64 (rt + 1552#64) w0) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r1552)
  have r1568 := reg_step_b (n := 1560) (n2 := 8) (cell64 (rt + 1560#64) w1) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r1560)
  have r1576 := reg_step_b (n := 1568) (n2 := 8) (cell64 (rt + 1568#64) w2) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r1568)
  have r1584 := reg_step_b (n := 1576) (n2 := 8) (cell64 (rt + 1576#64) w3) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r1576)
  have r1592 : (region rt 1592 ⋆ cell64 (rt + 1592#64) w5) m :=
    reg_step_b (n := 1584) (n2 := 8) (cell64 (rt + 1584#64) w4) (by decide)
      (fun _ => cell_to_region (b := 8)) (by fperm r1584)
  exact reg_step64_b (n := 1592) (by decide) r1592

public section

theorem sfEnvInitSpec_mono_d2 : SpecMono sfEnvInitSpec := by
  rintro ⟨env, tl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, R, hm, hk⟩ hi
  exact ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

theorem lkEnvDestroySlotsSpec_mono_d2 {rt : BitVec 64} {Keep : Mem 64 → Prop}
    {K1 K2 : Mem 64 → Prop}
    (hi : ∀ m, K1 m → K2 m) :
    ∀ {ss : List LkEnvSlot} {m : Mem 64},
      lkEnvDestroySlotsSpec rt Keep ss m K1 → lkEnvDestroySlotsSpec rt Keep ss m K2
  | [], _, ⟨hK, hk⟩ => ⟨hK, hi _ hk⟩
  | s :: _, _, ⟨hK, hbr⟩ => by
    refine ⟨hK, ?_⟩
    by_cases h1 : (s.state &&& 3#64) = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkDecCoreSpec_mono hbr fun _ m1 ⟨hK1, hd2⟩ =>
        ⟨hK1, lkDecCoreSpec_mono hd2 fun _ m2 hr => lkEnvDestroySlotsSpec_mono_d2 hi hr⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkEnvDestroySlotsSpec_mono_d2 hi hbr

theorem lkEnvDestroySpec_mono_d2 : SpecMono lkEnvDestroySpec := by
  rintro ⟨rt, env, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, hbr⟩ hi
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, R, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, asz, h1, h2, h3, hlp⟩
    exact ⟨slots, asz, h1, h2, h3, lkEnvDestroySlotsSpec_mono_d2
      (fun m1 ⟨regs, live, R1, hlv, hm1, hk2⟩ => ⟨regs, live, R1, hlv, hm1,
        fun regs' m2 hg hm2 => hi _ _ (hk2 regs' m2 hg hm2)⟩) hlp⟩

theorem lkRtInitSpec_mono_d2 : SpecMono lkRtInitSpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ ⟨R, hm, hk⟩ hi
  exact ⟨R, hm, fun m' hm' => hi _ _ (hk m' hm')⟩

theorem lkRtAddRegionSpec_mono_d2 : SpecMono lkRtAddRegionSpec := by
  rintro ⟨rt, base, cap, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hm, hk⟩ hi
  exact ⟨regs, live, R, hm, fun ok m' hr => hi _ _ (hk ok m' hr)⟩

theorem lkRtDestroySpec_mono_d2 : SpecMono lkRtDestroySpec := by
  rintro ⟨rt, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, rm, R, hbr⟩ hi
  refine ⟨regs, live, rm, R, ?_⟩
  by_cases hds : rm.delStack = 0#64
  · rw [ite_eq_left hds] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => hi _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hds] at hbr ⊢
    rcases hbr with ⟨cap, hlv, hm, hk⟩
    exact ⟨cap, hlv, hm, fun regs' m' hg hm' => hi _ _ (hk regs' m' hg hm')⟩

theorem lkEnvFullMem_empty_to_liveMem {H0 : LkHeapMap} {envRaw : BitVec 64} {m : Mem 64}
    (henv : envRaw ≠ 0#64)
    (hm : lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 m) :
    lkEnvLiveMem H0 envRaw {} m := by
  refine ⟨henv, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 256#32, 0#32, [], by decide, rfl, rfl,
    (fun h => absurd rfl h), (fun _ hm => by cases hm),
    (fun nm ci hf => by cases hf), ?_⟩
  unfold lkEnvFullMem at hm; simp only [↓reduceIte, sep_emp]; exact hm

/-- **Concrete Zero-Mock `SfCheckFileEmptyHeapOk` (`UnivAddDeclIndWp.lean:1372`)**:
instantiated directly from verbatim `c0MheapMallocSpec`, `c0MheapFreeSpec`, `sfEnvInitSpec`,
and `lkEnvDestroySpec`! -/
theorem sfCheckFileEmptyHeapOk_real (rt : BitVec 64) :
    SfCheckFileEmptyHeapOk rt c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroySpec
      sfScratchPad (sfScratchOwn rt) where
  mheap := sfMHeapFrameOk_real rt
  envInit_mono := sfEnvInitSpec_mono_d2
  envDest_mono := lkEnvDestroySpec_mono_d2
  envInit_empty := by
    intro H0 envRaw P m1 Q henv hCore ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, R, hmR, hk⟩
    obtain ⟨mR, hmREq, hR⟩ := sep_tighten_r hmR
    refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, Eq mR, hmREq, fun m2 hm2 => ?_⟩
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i < 64, k = envRaw + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff)
      (fun _ h => region_mem_iff (lkEnvFullMem_to_region64 h))
      (by fperm hCore : ((LkLiveHeapInvCore rt H0 ⋆ P) ⋆ region envRaw 64) m1) hmREq hm2
    have hLive : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envRaw {} ⋆ P) m2 := by
      have t := sep_mono (P' := lkEnvLiveMem H0 envRaw {})
        (fun _ h => lkEnvFullMem_empty_to_liveMem henv h) (by fperm hRep)
      fperm t
    exact ⟨hk m2 (sep_mono_r (fun _ h => h ▸ hR) hm2), hLive⟩

/-- **Concrete `hRtInitFile` Discharge**: verbatim `lkRtInitSpec` transforms `region slabPtr
slabLen` into `MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
region (slabPtr + 1600) (slabLen - 1600)` while preserving arbitrary separated frame `F` (including
untrusted `bytes filePtr bs` and optional trusted Mode-V `bytes mvPtr mvBs`!). -/
theorem sf_rtInit_frame_pres {slabPtr slabLen : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {K : Post []} (_hspNe : slabPtr ≠ 0#64) (hge : slabLen.ult 4096#64 = false)
    (hBuf : ∃ Rf, (F ⋆ region slabPtr slabLen.toNat ⋆ Rf) m)
    (hPre : lkRtInitSpec (slabPtr, ()) m K (fun _ _ _ _ => False)) :
    lkRtInitSpec (slabPtr, ()) m
      (fun () m' => K () m' ∧
        ∃ Rf', (MultiHeapInv slabPtr [] AllocMap.empty ⋆
          lkRtMetaMem slabPtr
            { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
            , liveMpzLimbs := 0, oomDrops := 0 } ⋆
          region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ F ⋆ Rf') m')
      (fun _ _ _ _ => False) := by
  have hge4096 : 4096 ≤ slabLen.toNat := by
    unfold BitVec.ult at hge
    simp only [decide_eq_false_iff_not, Nat.not_lt,
      show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hge
    exact hge
  have hfitLen : slabLen.toNat ≤ 2 ^ 64 := Nat.le_of_lt slabLen.isLt
  obtain ⟨Rf, hmBuf⟩ := hBuf
  have hSp : region slabPtr slabLen.toNat =
      (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (slabLen.toNat - 1600)) :=
    (region_merge_eq (by omega : 1600 + (slabLen.toNat - 1600) = slabLen.toNat) hfitLen).symm
  rw [hSp] at hmBuf
  rcases hPre with ⟨R, hmR, hk⟩
  obtain ⟨mR, hmREq, hR⟩ := sep_tighten_r hmR
  refine ⟨Eq mR, hmREq, fun m' hm' => ?_⟩
  have hm'Grp : ((MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr
      { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
      , liveMpzLimbs := 0, oomDrops := 0 }) ⋆ Eq mR) m' := by fperm hm'
  have hRep := sep_sameDom_replace
    (dom := fun k => ∃ i < 1600, k = slabPtr + BitVec.ofNat 64 i)
    (fun _ => region_mem_iff) (fun _ h => region_mem_iff (lkRtSlot_to_region h))
    (by fperm hmBuf : ((F ⋆ region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rf) ⋆
      region slabPtr 1600) m)
    hmREq hm'Grp
  exact ⟨hk m' (sep_mono_r (fun _ h => h ▸ hR) hm'), Rf, by fperm hRep⟩

/-- Direct discharge of `SF-3b`'s `hRtInitFile` (`UnivAddDeclIndWp.lean:1871`). -/
theorem sf_rtInit_file_pres {slabPtr slabLen filePtr : BitVec 64} {bs : List UInt8}
    {m : Mem 64} {K : Post []} (hspNe : slabPtr ≠ 0#64) (hge : slabLen.ult 4096#64 = false)
    (hBuf : ∃ Rf, (bytes filePtr bs ⋆ region slabPtr slabLen.toNat ⋆ Rf) m)
    (hPre : lkRtInitSpec (slabPtr, ()) m K (fun _ _ _ _ => False)) :
    lkRtInitSpec (slabPtr, ()) m
      (fun () m' => K () m' ∧
        ∃ Rf', (MultiHeapInv slabPtr [] AllocMap.empty ⋆
          region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ bytes filePtr bs ⋆ Rf') m')
      (fun _ _ _ _ => False) :=
  lkRtInitSpec_mono_d2 _ _ _ _ _ _ (sf_rtInit_frame_pres hspNe hge hBuf hPre)
    fun () _ ⟨hk, Rf', hm'⟩ => ⟨hk, lkRtMetaMem slabPtr _ ⋆ Rf', by fperm hm'⟩

/-- **Concrete `hAddRegFile` Discharge**: verbatim `lkRtAddRegionSpec` preserves ANY separated
frame `F` (including `lkRtMetaMem`, `bytes filePtr bs`, and optional Mode-V `bytes mvPtr mvBs`!). -/
theorem sf_addReg_frame_pres {slabPtr base cap : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {K : Post [i64]}
    (hBuf : ∃ Rf, (MultiHeapInv slabPtr [] AllocMap.empty ⋆ region base cap.toNat ⋆ F ⋆ Rf) m)
    (hPre : lkRtAddRegionSpec (slabPtr, base, cap, ()) m K (fun _ _ _ _ => False)) :
    lkRtAddRegionSpec (slabPtr, base, cap, ()) m
      (fun (ok, ()) m' => K (ok, ()) m' ∧
        (ok ≠ 0#64 → ∃ regs live Rf', (MultiHeapInv slabPtr regs live ⋆ F ⋆ Rf') m' ∧
          live = AllocMap.empty))
      (fun _ _ _ _ => False) := by
  obtain ⟨Rf, hmBuf⟩ := hBuf
  rcases hPre with ⟨regs0, live0, R0, hm0, hk⟩
  obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r (by fperm hmBuf :
    (MultiHeapInv slabPtr [] AllocMap.empty ⋆ (region base cap.toNat ⋆ F ⋆ Rf)) m)
  obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r (by fperm hm0 :
    (MultiHeapInv slabPtr regs0 live0 ⋆ (region base cap.toNat ⋆ R0)) m)
  obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
  subst hAEq
  obtain ⟨mB0, hReg0Eq, hB0⟩ :=
    sep_tighten_r (by fperm hA0 : (region base cap.toNat ⋆ (F ⋆ Rf)) mA0)
  obtain ⟨mB1, hReg1Eq, hB1⟩ := sep_tighten_r hA1
  have hBEq : mB0 = mB1 :=
    sep_fixedDom_cancel (hasFixedDom_region base cap.toNat) (hasFixedDom_region base cap.toNat)
      hReg0Eq hReg1Eq
  subst hBEq
  have hm0Eq : (MultiHeapInv slabPtr [] AllocMap.empty ⋆ region base cap.toNat ⋆ Eq mB0) m := by
    obtain ⟨m1, _, hu, hd, hMh, rfl⟩ := sep_iff.mp hMh0Eq
    have t : (MultiHeapInv slabPtr [] AllocMap.empty ⋆ (region base cap.toNat ⋆ Eq mB0)) m :=
      sep_iff.mpr ⟨m1, mA0, hu, hd, hMh, hReg0Eq⟩
    fperm t
  refine ⟨[], AllocMap.empty, Eq mB0, hm0Eq, fun ok m' hres => ?_⟩
  rcases hres with ⟨rfl, hfail, hm'⟩ | ⟨rfl, h1, h2, h3, h4, h5, hm'⟩
  · exact ⟨hk 0#64 m' (Or.inl ⟨rfl, hfail, sep_mono_r (fun _ h => h ▸ hB1) hm'⟩),
      fun h0 => absurd rfl h0⟩
  · refine ⟨hk 1#64 m' (Or.inr ⟨rfl, h1, h2, h3, h4, h5, sep_mono_r (fun _ h => h ▸ hB1) hm'⟩),
      fun _ => ?_⟩
    have hm'F : (MultiHeapInv slabPtr _ AllocMap.empty ⋆ (F ⋆ Rf)) m' :=
      sep_mono_r (fun _ h => h ▸ hB0) hm'
    exact ⟨_, AllocMap.empty, Rf, by fperm hm'F, rfl⟩

/-- Direct discharge of `SF-3b`'s `hAddRegFile` (`UnivAddDeclIndWp.lean:1881`). -/
theorem sf_addReg_file_pres {slabPtr slabLen filePtr : BitVec 64} {bs : List UInt8}
    {m : Mem 64} {K : Post [i64]} (hge : slabLen.ult 4096#64 = false)
    (hBuf : ∃ Rf, (MultiHeapInv slabPtr [] AllocMap.empty ⋆
      region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ bytes filePtr bs ⋆ Rf) m)
    (hPre : lkRtAddRegionSpec (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) m K
      (fun _ _ _ _ => False)) :
    lkRtAddRegionSpec (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ()) m
      (fun (ok, ()) m' => K (ok, ()) m' ∧
        (ok ≠ 0#64 → ∃ regs live Rf', (MultiHeapInv slabPtr regs live ⋆ bytes filePtr bs ⋆ Rf') m'))
      (fun _ _ _ _ => False) := by
  have hge1600 : 1600 ≤ slabLen.toNat := by
    unfold BitVec.ult at hge
    simp only [decide_eq_false_iff_not, Nat.not_lt,
      show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hge
    omega
  have hsub : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
    rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
  rw [← hsub] at hBuf
  exact lkRtAddRegionSpec_mono_d2 _ _ _ _ _ _ (sf_addReg_frame_pres hBuf hPre)
    fun ⟨ok, ⟨⟩⟩ _ ⟨hk, hok⟩ => ⟨hk, fun hne => let ⟨regs, live, Rf', hm', _⟩ := hok hne;
      ⟨regs, live, Rf', hm'⟩⟩

/-- **Concrete `hMalAbPres` Discharge (`UnivAddDeclIndWp.lean:1890`)**: verbatim
`c0MheapMallocSpec` allocates `ab` (`88` B) strictly disjoint from ANY separated frame `F`
(including `bytes filePtr bs` and optional Mode-V `bytes mvPtr mvBs`!). -/
theorem sf_malAb_frame_pres {rt : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hBuf : ∃ regs live Rf, (MultiHeapInv rt regs live ⋆ F ⋆ Rf) m)
    (hPre : c0MheapMallocSpec (rt, 88#64, ()) m K (fun _ _ _ _ => False)) :
    c0MheapMallocSpec (rt, 88#64, ()) m
      (fun (ab, ()) m1 => K (ab, ()) m1 ∧
        (ab ≠ 0#64 → ∃ regs' live' Rf1,
          (MultiHeapInv rt regs' live' ⋆ F ⋆ region ab 88 ⋆ Rf1) m1))
      (fun _ _ _ _ => False) := by
  obtain ⟨regs0, live0, Rf, hmBuf⟩ := hBuf
  rcases hPre with ⟨regs1, live1, R1, hm1, hk1⟩
  obtain ⟨mR0, h0Eq, hR0⟩ :=
    sep_tighten_r (by fperm hmBuf : (MultiHeapInv rt regs0 live0 ⋆ (F ⋆ Rf)) m)
  obtain ⟨mR1, h1Eq, hR1⟩ := sep_tighten_r hm1
  obtain ⟨rfl, rfl, hEq⟩ := multiHeapInv_det_split h0Eq h1Eq
  subst hEq
  refine ⟨regs0, live0, Eq mR0, h0Eq, fun ab m1 hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm1'⟩ |
    ⟨regs', cap, hgeom, habNe, habAl, hge88, hcapEq, hge16, hmod16, hnw, hnone, hm1'⟩
  · exact ⟨hk1 0#64 m1 (Or.inl ⟨rfl, hoom, sep_mono_r (fun _ h => h ▸ hR1) hm1'⟩),
      fun h0 => absurd rfl h0⟩
  · refine ⟨hk1 ab m1 (Or.inr ⟨regs', cap, hgeom, habNe, habAl, hge88, hcapEq, hge16, hmod16,
      hnw, hnone, sep_mono_r (fun _ h => h ▸ hR1) hm1'⟩), fun _ => ?_⟩
    have hsp : region ab cap = (region ab 88 ⋆ region (ab + 88#64) (cap - 88)) :=
      (region_merge_eq (by change 88 ≤ cap at hge88; omega) (by omega)).symm
    have hm1F : (MultiHeapInv rt regs' (live0.insert ab cap) ⋆ region ab cap ⋆ (F ⋆ Rf)) m1 :=
      sep_mono_r (fun _ hr => hr ▸ hR0) hm1'
    rw [hsp] at hm1F
    exact ⟨regs', live0.insert ab cap, region (ab + 88#64) (cap - 88) ⋆ Rf, by fperm hm1F⟩

/-- Direct discharge of `SF-3b`'s `hMalAbPres` (`UnivAddDeclIndWp.lean:1890`). -/
theorem sf_malAb_file_pres {rt filePtr : BitVec 64} {bs : List UInt8} {m : Mem 64} {K : Post [i64]}
    (hBuf : ∃ regs live Rf, (MultiHeapInv rt regs live ⋆ bytes filePtr bs ⋆ Rf) m)
    (hPre : c0MheapMallocSpec (rt, 88#64, ()) m K (fun _ _ _ _ => False)) :
    c0MheapMallocSpec (rt, 88#64, ()) m
      (fun (ab, ()) m1 => K (ab, ()) m1 ∧
        (ab ≠ 0#64 → ∃ Rf1, (bytes filePtr bs ⋆ region ab 88 ⋆ Rf1) m1))
      (fun _ _ _ _ => False) :=
  c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ (sf_malAb_frame_pres hBuf hPre)
    fun ⟨ab, ⟨⟩⟩ _ ⟨hk, hab⟩ => ⟨hk, fun hne => let ⟨regs', live', Rf1, hm1⟩ := hab hne;
      ⟨MultiHeapInv rt regs' live' ⋆ Rf1, by fperm hm1⟩⟩

/-- **Concrete `lkDecodeModel.inv` Bootstrap**: turns a freshly initialized runtime holding a single
raw allocation `ab` (`cap`) into `SF-C1`'s `lkDecodeModel.inv rt (LkHeapMap.empty, raw) bagEmpty`!
-/
theorem lkDecodeInv_of_single_raw {rt ab : BitVec 64} {regs : List RegionEntry} {cap : Nat}
    {m : Mem 64}
    (hm : (MultiHeapInv rt regs (AllocMap.insert AllocMap.empty ab cap) ⋆
      lkRtMetaMem rt
        { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0
        , liveMpzLimbs := 0, oomDrops := 0 }) m) :
    lkDecodeModel.inv rt (LkHeapMap.empty, AllocMap.insert AllocMap.empty ab cap) bagEmpty m := by
  let raw : RawMap := AllocMap.insert AllocMap.empty ab cap
  let rm0 : LkRtMeta :=
    { delStack := 0#64, delLen := 0, delCap := 0, liveObjs := 0, liveMpzLimbs := 0, oomDrops := 0 }
  let w : LkDecodeZoneData rt LkHeapMap.empty LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { regs := regs, live := raw, rm := rm0, addrs := [], dsRest := [], dsCapBytes := 0
    , nd := List.nodup_nil, qnd := List.nodup_nil
    , disjHQ := fun _ => Or.inl rfl
    , domH := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , domQ := fun _ => ⟨(fun ⟨_, h⟩ => by cases h), (fun h => by cases h)⟩
    , delLen := rfl, delLe := Nat.le_refl 0, liveObjs := rfl
    , cap0 := fun _ => ⟨rfl, rfl, rfl⟩, capPos := fun h => absurd h (Nat.lt_irrefl 0)
    , rawInLive := fun _ _ h => h, popInLive := fun _ _ h => (by cases h)
    , rawDisj := fun _ _ _ => ⟨rfl, rfl, fun h => absurd h (Nat.lt_irrefl 0),
        fun _ _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)⟩
    , rawDisjPop := fun _ _ _ => rfl
    , objWf := fun _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , mpzWf := fun _ _ _ _ _ _ _ h => h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)
    , liveDom := fun p => ⟨fun h => Or.inr (Or.inr (Or.inr (Or.inl h))),
        fun h => by
          rcases h with h | h | ⟨h, _⟩ | h | ⟨_, h⟩ | ⟨_, _, _, h, _⟩
          · cases h
          · cases h
          · exact absurd h (Nat.lt_irrefl 0)
          · exact h
          · cases h
          · exact h.elim (fun h1 => by cases h1) (fun h2 => by cases h2)⟩ }
  refine ⟨w, (fun _ h => by simp [bagEmpty] at h), (fun _ _ h => by cases h),
    (fun _ _ h => by cases h), ?_⟩
  dsimp only [LkDecodeZoneData.mem, w, rm0, lkDelStackMem, lkHeapObjsMem]
  simp only [↓reduceIte, sep_emp]; exact hm

/-! ## 4. Zero-Mock `SF-C1` (`lkDecodeBridgeMod`, `176` Fns) → `sfCanonΓL1` Embedding & Lifters -/

/-- Generic acyclic-permutation `ModuleOk` transfer: any closed acyclic module `M2` whose functions
are a subset of a sound closed `ModuleOk ΓM M` is itself `ModuleOk ΓM M2`! -/
theorem moduleOk_of_subset_acyclic {ΓM : Env} {M M2 : LeanQbe.T.Module}
    (hM : ModuleOk ΓM M) (hExt2 : M2.externs = []) (hEx2 : M2.exits = [])
    (hNd2 : (M2.fns.map Fn.name).Nodup) (hSub : ∀ f ∈ M2.fns, f ∈ M.fns)
    (hCalls2 : ∀ pre f post, M2.fns = pre ++ f :: post → f.callsOk (pre.map Fn.sig) []) :
    ModuleOk ΓM M2 :=
  { nodup := by
      unfold LeanQbe.T.Module.namesNodup LeanQbe.T.Module.names; rw [hExt2]; simpa using hNd2
  , fnsOk := fun pre f post hsp => by
      have hf2 : f ∈ M2.fns := hsp ▸ List.mem_append_right _ List.mem_cons_self
      obtain ⟨pre1, post1, hsp1⟩ := List.append_of_mem (hSub f hf2)
      have ⟨hwf, _, hwp⟩ := hM.fnsOk pre1 f post1 hsp1
      rw [hExt2, hEx2]
      exact ⟨hwf, by simpa using hCalls2 pre f post hsp, hwp⟩ }

end

private def sfDbIdxMpzPrims : List Nat := [0, 1]
private def sfDbIdxObj : List Nat :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 18, 19]
private def sfDbIdxMpz : List Nat := [23, 21, 22]
private def sfDbIdxName : List Nat := [24, 25, 43, 44, 26, 27, 28, 29, 47, 48]
private def sfDbIdxLevel : List Nat := [30, 46, 31, 32, 33, 34, 35, 36, 37, 38, 49, 50, 51, 52]
private def sfDbIdxExpr : List Nat :=
  [41, 42, 53, 54, 45, 39, 40, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]
private def sfDbIdxDecl : List Nat :=
  [65, 66, 67, 69, 70, 71, 72, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 73, 74, 75, 76, 77,
   78, 68, 79]
private def sfDbIdxWpHook : List Nat := [91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103]
private def sfDbIdxDecL1 : List Nat :=
  [104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122,
   123, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 138, 137, 124, 139, 140]

private def sfDbIdxAll : List Nat :=
  sfDbIdxMpzPrims ++ sfDbIdxObj ++ sfDbIdxMpz ++ sfDbIdxName ++ sfDbIdxLevel ++
  sfDbIdxExpr ++ sfDbIdxDecl ++ sfDbIdxWpHook ++ sfDbIdxDecL1

private def sfPickDb (is : List Nat) : List Fn :=
  is.filterMap (lkDecodeBridgeExtraFns[·]?)

private theorem mem_sfPickDb {is : List Nat} {f : Fn} (h : f ∈ sfPickDb is) :
    f ∈ lkDecodeBridgeExtraFns := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

theorem list_sublist_of_filter_eq_d2 {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

private theorem sfPickDb_sublist_rtCoreEnv :
    List.Sublist (c0MultiHeapMod.fns ++ sfPickDb sfDbIdxAll) lkSfRtCoreEnv_fns := by
  have h0 : List.Sublist (sfPickDb sfDbIdxMpzPrims) lkMpzLimbPrims :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxMpzPrims).map Fn.name).contains f.name)
      rfl
  have h1 : List.Sublist (sfPickDb sfDbIdxObj) lkObj_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxObj).map Fn.name).contains f.name) rfl
  have h2 : List.Sublist (sfPickDb sfDbIdxMpz) lkMpz_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxMpz).map Fn.name).contains f.name) rfl
  have h3 : List.Sublist (sfPickDb sfDbIdxName) lkName_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxName).map Fn.name).contains f.name) rfl
  have h4 : List.Sublist (sfPickDb sfDbIdxLevel) lkLevel_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxLevel).map Fn.name).contains f.name)
      rfl
  have h5 : List.Sublist (sfPickDb sfDbIdxExpr) lkExpr_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxExpr).map Fn.name).contains f.name) rfl
  have h6 : List.Sublist (sfPickDb sfDbIdxDecl) lkDecl_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxDecl).map Fn.name).contains f.name) rfl
  have h7 : List.Sublist (sfPickDb sfDbIdxWpHook) lkWpHookMod.fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxWpHook).map Fn.name).contains f.name)
      rfl
  have h8 : List.Sublist (sfPickDb sfDbIdxDecL1) lkSfDecodeLayer1_fns :=
    list_sublist_of_filter_eq_d2 (fun f => ((sfPickDb sfDbIdxDecL1).map Fn.name).contains f.name)
      rfl
  have hCore : List.Sublist (c0MultiHeapMod.fns ++ sfPickDb sfDbIdxMpzPrims ++
      sfPickDb sfDbIdxObj ++ sfPickDb sfDbIdxMpz ++ sfPickDb sfDbIdxName ++
      sfPickDb sfDbIdxLevel ++ sfPickDb sfDbIdxExpr) lkCoreFullMod.fns := by
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have s0 := ((List.Sublist.refl c0MultiHeapMod.fns).append h0).append h1
    have s1 := ((((s0.append h2).append h3).append h4).append h5)
    exact s1.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))
  have hTop : List.Sublist ((c0MultiHeapMod.fns ++ sfPickDb sfDbIdxMpzPrims ++
      sfPickDb sfDbIdxObj ++ sfPickDb sfDbIdxMpz ++ sfPickDb sfDbIdxName ++
      sfPickDb sfDbIdxLevel ++ sfPickDb sfDbIdxExpr) ++ sfPickDb sfDbIdxDecl ++
      sfPickDb sfDbIdxWpHook ++ sfPickDb sfDbIdxDecL1) lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    have a0 : List.Sublist ((c0MultiHeapMod.fns ++ sfPickDb sfDbIdxMpzPrims ++
        sfPickDb sfDbIdxObj ++ sfPickDb sfDbIdxMpz ++ sfPickDb sfDbIdxName ++
        sfPickDb sfDbIdxLevel ++ sfPickDb sfDbIdxExpr) ++ sfPickDb sfDbIdxDecl)
        (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
         Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++
         lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns ++ lkLocalCtx_fns ++
         Env.Quot.lkQuot_fns) :=
      (hCore.append h6).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
        (List.sublist_append_left _ _))))))))))
    exact (a0.append h7).append h8
  have hEq : c0MultiHeapMod.fns ++ sfPickDb sfDbIdxAll =
      (c0MultiHeapMod.fns ++ sfPickDb sfDbIdxMpzPrims ++ sfPickDb sfDbIdxObj ++
       sfPickDb sfDbIdxMpz ++ sfPickDb sfDbIdxName ++ sfPickDb sfDbIdxLevel ++
       sfPickDb sfDbIdxExpr) ++ sfPickDb sfDbIdxDecl ++ sfPickDb sfDbIdxWpHook ++
      sfPickDb sfDbIdxDecL1 := by
    simp only [sfDbIdxAll, sfPickDb, List.filterMap_append, List.append_assoc]
  rwa [hEq]

private theorem allFns_of_mem_moduleOk {ΓM : Env} {M : LeanQbe.T.Module} (hM : ModuleOk ΓM M) :
    ∀ fs : List Fn, (∀ f ∈ fs, f ∈ M.fns) → AllFns Fn.Wf fs
  | [], _ => trivial
  | f :: fs, h =>
    let ⟨pre, post, hsp⟩ := List.append_of_mem (h f List.mem_cons_self)
    ⟨(hM.fnsOk pre f post hsp).1, allFns_of_mem_moduleOk hM fs
      fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

public section

attribute [local irreducible] sfCanonΓL1

/-- **Master Zero-Mock `SF-C1` (`lkDecodeBridgeMod`, `176` Fns) → `sfCanonΓL1` Embedding**:
embeds ANY `ModuleOk Γ lkDecodeBridgeMod` directly into `sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_embeds_decodeBridge_of_moduleOk {Γ : Env}
    (hOkDb : ModuleOk Γ lkDecodeBridgeMod) (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ lkDecodeBridgeMod.fns, sfIsLiveName f.name = true →
      ∀ xs m Q E E', Γ f.name f.as f.rs xs m Q E →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' := by
  let keep := fun f : Fn => sfIsLiveName f.name
  let permAll : List Fn := c0MultiHeapMod.fns ++ sfPickDb sfDbIdxAll
  let Mlive : LeanQbe.T.Module := { fns := permAll.filter keep, externs := [], exits := [] }
  have hchk : Mlive.checkAcyclicTrie = true := by t_kernel_rfl
  have hNdM : (Mlive.fns.map Fn.name).Nodup := by
    have hdec : decide (Mlive.fns.map Fn.name).Nodup = true := by t_kernel_rfl
    exact of_decide_eq_true hdec
  have hSubDb : ∀ f ∈ Mlive.fns, f ∈ lkDecodeBridgeMod.fns := fun f hf => by
    have hf0 := (List.mem_filter.mp hf).1
    rcases List.mem_append.mp hf0 with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (mem_sfPickDb h2)
  have hwf : AllFns Fn.Wf Mlive.fns := allFns_of_mem_moduleOk hOkDb _ hSubDb
  have hOk : ModuleOk Γ Mlive :=
    moduleOk_of_subset_acyclic hOkDb rfl rfl hNdM hSubDb
      fun pre f post hsp => by
        simpa [Mlive] using (module_callsOk_of_checkAcyclicTrie hchk hwf pre f post hsp).2
  have hSubLive : List.Sublist Mlive.fns lkSfRtLiveMod.fns :=
    sublist_rtLive_filter_split sfPickDb_sublist_rtCoreEnv
  have hAllCov : ∀ k < lkDecodeBridgeExtraFns.length, k ∈ sfDbIdxAll := by
    have hlen : lkDecodeBridgeExtraFns.length = 141 := rfl
    rw [hlen]
    have hdec : (List.range 141).all (fun k => sfDbIdxAll.contains k) = true := by decide
    intro k hk
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hdec k (List.mem_range.mpr hk))
  intro f hf hlive xs m Q E E' hΓ
  have hfPerm : f ∈ permAll := by
    rcases List.mem_append.mp hf with h1 | h2
    · exact List.mem_append_left _ h1
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h2
      exact List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨k, hAllCov k hk, List.getElem?_eq_getElem hk⟩)
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSubLive ⊢
  exact foldFnEnv_embeds_moduleOk_sublist (Ψ := sfBotCodeSpec)
    (fun _ _ _ _ _ _ _ _ h => False.elim h)
    hnd hSubLive hOk rfl rfl f (List.mem_filter.mpr ⟨hfPerm, hlive⟩) xs m Q E E' hΓ

theorem sfCanonΓL1_embeds_decodeBridge (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ f ∈ lkDecodeBridgeMod.fns, sfIsLiveName f.name = true →
      ∀ xs m Q E E', lkDecodeBridgeEnv f.name f.as f.rs xs m Q E →
        sfCanonΓL1 lkSfRtLiveMod ro f.name f.as f.rs xs m Q E' :=
  sfCanonΓL1_embeds_decodeBridge_of_moduleOk lkDecodeBridgeMod_moduleOk ro hnd

private theorem lkDecodeBridgeExtraFns_len : lkDecodeBridgeExtraFns.length = 141 := by t_kernel_rfl
private theorem lkDecodeBridgeExtraSpecs_len : lkDecodeBridgeExtraSpecs.length = 141 := by
  t_kernel_rfl

private theorem sfCanonΓL1_has_db_extra (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (k : Nat) (hk0 : k < 141) (f : Fn)
    (hf : lkDecodeBridgeExtraFns[k]'(lkDecodeBridgeExtraFns_len.symm ▸ hk0) = f)
    (hlive : sfIsLiveName f.name = true) {S : Spec f.as f.rs}
    (hspec : lkDecodeBridgeExtraSpecs[k]'(lkDecodeBridgeExtraSpecs_len.symm ▸ hk0) =
      ⟨f.name, f.as, f.rs, S, false⟩) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := fun xs m Q X hs =>
  sfCanonΓL1_embeds_decodeBridge ro hnd f
    (List.mem_append_right _ (hf ▸ List.getElem_mem (lkDecodeBridgeExtraFns_len.symm ▸ hk0)))
    hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkDecodeBridgeEnv_sat
      (List.mem_append_right _ (hspec ▸ List.getElem_mem (lkDecodeBridgeExtraSpecs_len.symm ▸ hk0)))
      rfl xs m Q X hs)

theorem sfCanonΓL1_has_decode_file_univ (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file" (univDecodeFileSpec lkDecodeModel) :=
  sfCanonΓL1_has_db_extra ro hnd 136 (by decide) lk_sf_decode_file rfl (by t_kernel_rfl) rfl
theorem sfCanonΓL1_has_decode_mode_v_blob_univ (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (univDecodeModeVBlobSpec lkDecodeModel) :=
  sfCanonΓL1_has_db_extra ro hnd 140 (by decide) lk_sf_decode_mode_v_blob rfl (by t_kernel_rfl) rfl
theorem sfCanonΓL1_has_free_obj_array_univ (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array"
      (univFreeObjArraySpec lkDecodeModel) :=
  sfCanonΓL1_has_db_extra ro hnd 122 (by decide) lk_sf_free_obj_array rfl (by t_kernel_rfl) rfl
theorem sfCanonΓL1_has_free_mode_v_spec_univ (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec lkDecodeModel) :=
  sfCanonΓL1_has_db_extra ro hnd 137 (by decide) lk_sf_free_mode_v_spec rfl (by t_kernel_rfl) rfl
theorem sfCanonΓL1_has_check_canon_std3_axiom_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_canon_std3_axiom"
      UnivCanonAxiomsWp.lkSfCheckCanonStd3AxiomRoSpec :=
  sfCanonΓL1_has_db_extra ro hnd 118 (by decide) lk_sf_check_canon_std3_axiom rfl
    (by t_kernel_rfl) rfl

theorem sfL1_has_of_sub_d2 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkSfRtCoreEnv_fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hfWf : f.Wf) (hCalls : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hNoInd : fnNoCallInd f = true) (hxf : S.XFree)
    (hWp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split hSub
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    simpa using Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hCalls rfl
  unfold sfCanonΓL1 at hWp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hWp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hfWf hcalls hNoInd hxf hWp

theorem lkCore_sub_rtCoreEnv_d2 {fs : List Fn} (h : List.Sublist fs lkCoreFullMod.fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact h.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))))))

theorem lkExprMap_sub_rtCoreEnv_d2 {fs : List Fn}
    (hCore : List.Sublist fs lkCoreFullMod.fns) {em : List Fn}
    (hEm : List.Sublist em lkExprMap_fns) :
    List.Sublist (fs ++ em) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist fs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++
       lkRbMap_fns ++ lkSfBufferCore_fns) :=
    hCore.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))
  exact (hL.append hEm).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))

theorem lkLocalCtx_sub_rtCoreEnv_d2 {fs : List Fn}
    (hCore : List.Sublist fs lkCoreFullMod.fns) {lc : List Fn}
    (hLc : List.Sublist lc lkLocalCtx_fns) :
    List.Sublist (fs ++ lc) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have hL : List.Sublist fs
      (lkCoreFullMod.fns ++ lkDecl_fns ++ lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++
       Env.Std3CleanCacheC0.lkStd3CleanCache_fns ++ lkWhnfCore_fns ++ lkC0pp1Util_fns ++
       lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns) :=
    hCore.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _)))))))))
  exact (hL.append hLc).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))

/-- Lifts unconditional OOM-safe `lkDecExtCoreSpec` (`lk_dec_ext_core_wp`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_dec_ext_core (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec" lkDecExtCoreSpec := by
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hDc : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_dec_child" lkDecChildFullSpec :=
    sfCanonΓL1_has_rtCore ro hnd (f := lk_dec_child) (by simp [sfRtObjLive_fns]) rfl rfl rfl
      (by simp [lkRuntimeCertSpecs, lkLeanObjCertSpecs])
  have hSubM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_d2 (fun f => f.name == "c0_mheap_free") rfl
  have hDropCore : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" lkDropChildrenExtCoreSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec_child]) (f := lk_drop_children)
      (lkCore_sub_rtCoreEnv_d2 (by
        have hO : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
          list_sublist_of_filter_eq_d2 (fun f =>
            f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
        simpa [List.append_assoc] using lkCore_sub_of_parts hSubM hO (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
      (by t_kernel_rfl) lk_drop_children_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_drop_children_ext_core_wp _ hDc hFr xs m Q _ hs)
  have hDropExt : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_drop_children" lkDropChildrenExtSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_dec_child]) (f := lk_drop_children)
      (lkCore_sub_rtCoreEnv_d2 (by
        have hO : List.Sublist [lk_dec_child, lk_drop_children] lkObj_fns :=
          list_sublist_of_filter_eq_d2 (fun f =>
            f.name == "lk_dec_child" || f.name == "lk_drop_children") rfl
        simpa [List.append_assoc] using lkCore_sub_of_parts hSubM hO (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
      (by t_kernel_rfl) lk_drop_children_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_drop_children_ext_wp _
        (fun x m0 Q0 X0 h0 => hDc x m0 Q0 X0 (Or.inl h0)) hFr xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [c0_mheap_free, lk_drop_children]) (f := lk_dec)
    (lkCore_sub_rtCoreEnv_d2 (by
      have hO : List.Sublist [lk_drop_children, lk_dec] lkObj_fns :=
        list_sublist_of_filter_eq_d2 (fun f =>
          f.name == "lk_drop_children" || f.name == "lk_dec") rfl
      simpa [List.append_assoc] using lkCore_sub_of_parts hSubM hO (List.nil_sublist _)
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_dec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_dec_ext_core_wp _ hDropCore hDropExt hFr xs m Q _ hs)

theorem sfCanonΓL1_has_name_mk_str_real (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str" lkNameMkStrSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_db_extra ro hnd 9 (by decide) lk_alloc_ctor rfl
    (by t_kernel_rfl) rfl
  have hSet := sfCanonΓL1_has_db_extra ro hnd 11 (by decide) lk_ctor_set rfl (by t_kernel_rfl) rfl
  have hSet64 := sfCanonΓL1_has_db_extra ro hnd 16 (by decide) lk_ctor_set_uint64 rfl
    (by t_kernel_rfl) rfl
  have hMix := sfCanonΓL1_has_db_extra ro hnd 24 (by decide) lk_mix_hash rfl (by t_kernel_rfl) rfl
  have hNH := sfCanonΓL1_has_db_extra ro hnd 29 (by decide) lk_name_hash rfl (by t_kernel_rfl) rfl
  have hSH := sfCanonΓL1_has_db_extra ro hnd 44 (by decide) lk_string_hash rfl
    (by t_kernel_rfl) rfl
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64, lk_mix_hash,
      lk_string_hash, lk_name_hash]) (f := lk_name_mk_str)
    (lkCore_sub_rtCoreEnv_d2 (by
      have hO : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
        list_sublist_of_filter_eq_d2 (fun f =>
          f.name == "lk_dec" || f.name == "lk_alloc_ctor" || f.name == "lk_ctor_set" ||
          f.name == "lk_ctor_set_uint64") rfl
      have hN : List.Sublist [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str]
          lkName_fns :=
        list_sublist_of_filter_eq_d2 (fun f =>
          f.name == "lk_mix_hash" || f.name == "lk_string_hash" || f.name == "lk_name_hash" ||
          f.name == "lk_name_mk_str") rfl
      simpa [List.append_assoc] using lkCore_sub_of_parts (List.nil_sublist _) hO hN
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)))
    (by t_kernel_rfl) lk_name_mk_str_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_name_mk_str_wp _ hDec hAlloc hSet hSet64 hMix hNH hSH xs m Q _ hs)

theorem sfCanonΓL1_has_ngen_init_kernel_fresh_real (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ngen_init_kernel_fresh" lkNgenInitKernelFreshSpec := by
  have hStr := sfCanonΓL1_has_alloc_string_region ro hnd
  have hAnon := sfCanonΓL1_has_name_anon ro hnd
  have hMkStr := sfCanonΓL1_has_name_mk_str_real ro hnd
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_alloc_string, lk_name_anon, lk_name_mk_str]) (f := lk_ngen_init_kernel_fresh)
    (lkLocalCtx_sub_rtCoreEnv_d2 (by
      have hO : List.Sublist [lk_alloc_string] lkObj_fns :=
        list_sublist_of_filter_eq_d2 (fun f => f.name == "lk_alloc_string") rfl
      have hN : List.Sublist [lk_name_anon, lk_name_mk_str] lkName_fns :=
        list_sublist_of_filter_eq_d2 (fun f =>
          f.name == "lk_name_anon" || f.name == "lk_name_mk_str") rfl
      simpa [List.append_assoc] using lkCore_sub_of_parts (List.nil_sublist _) hO hN
        (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _))
      (list_sublist_of_filter_eq_d2 (fun f => f.name == "lk_ngen_init_kernel_fresh") rfl))
    (by t_kernel_rfl) lk_ngen_init_kernel_fresh_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ngen_init_kernel_fresh_wp _ hStr hAnon hMkStr xs m Q _ hs)

theorem sfCanonΓL1_has_expr_map_init_real (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_map_init"
      TypeChecker.EngineWpState.lkExprMapInitSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_expr_map_init)
    (lkExprMap_sub_rtCoreEnv_d2 (List.nil_sublist _)
      (list_sublist_of_filter_eq_d2 (fun f => f.name == "lk_expr_map_init") rfl))
    (by t_kernel_rfl) lk_expr_map_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_map_init_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_expr_pset_init_real (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_expr_pset_init"
      TypeChecker.EngineWpState.lkExprPsetInitSpec :=
  sfL1_has_of_sub_d2 ro hnd (callees := []) (f := lk_expr_pset_init)
    (lkExprMap_sub_rtCoreEnv_d2 (List.nil_sublist _)
      (list_sublist_of_filter_eq_d2 (fun f => f.name == "lk_expr_pset_init") rfl))
    (by t_kernel_rfl) lk_expr_pset_init_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => lk_expr_pset_init_wp _ xs m Q _ hs)

theorem sfL2_has_l1_d2 {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hsig : (nm, as, bs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig)
    (hnin : nm ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    (hhas : (sfCanonΓL1 lkSfRtLiveMod ro).Has nm S) (k : Nat) :
    (semAt Γ₀ k).Has nm S :=
  api.has_ext hsig hnin fun xs m Q X hs => hL1 nm as bs xs m Q X (hhas xs m Q X hs)

/-- Lifts verbatim `lkTcStateInitSpec` (`EngineWpState.lean:1463`) into Layer-2 `SfL2BudgetApi`! -/
theorem sfL2_has_tc_state_init_real {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_init" lkTcStateInitSpec := by
  have hMapI := sfL2_has_l1_d2 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_map_init_real ro hnd) (k - stepCost)
  have hSetI := sfL2_has_l1_d2 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_expr_pset_init_real ro hnd) (k - stepCost)
  have hNgI := sfL2_has_l1_d2 api hL1 (by decide) (by decide)
    (sfCanonΓL1_has_ngen_init_kernel_fresh_real ro hnd) (k - stepCost)
  have hmem : lk_tc_state_init ∈ lkSfTcEngineSccMod.fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_init, List.mem_filter.mpr
      ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
  exact fun xs m Q X hs =>
    api.hstep Γ₀ k lk_tc_state_init hmem hfl hsc hmb xs m Q X
      (lk_tc_state_init_wp _ hMapI hSetI hNgI xs m Q X hs)

end

/-! ## 5. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfScratchPad
#assert_std3 sfScratchOwn
#assert_std3 sfScratchOwn_local
#assert_std3 sfScratchOwn_keepMetaOnFrame
#assert_std3 c0MheapMallocSpec_mono_d2
#assert_std3 c0MheapFreeSpec_mono_d2
#assert_std3 sfMHeapFrameOk_real
#assert_std3 sfTcStateInitMem
#assert_std3 sfTcStateInitMem_header
#assert_std3 lkNameMkStrSpec_mono_d2
#assert_std3 lkNgenInitKernelFreshSpec_mono_d2
#assert_std3 lkTcStateInitSpec_mono
#assert_std3 lkNgenDestroySpec_mono_d2
#assert_std3 lkExprMapClearLoop_mono_d2
#assert_std3 lkExprMapDestroySpec_mono_d2
#assert_std3 lkExprPsetClearLoop_mono_d2
#assert_std3 lkExprPsetDestroySpec_mono_d2
#assert_std3 lkTcStateDestroySpec_mono
#assert_std3 lkTcStateInitSpec_pres
#assert_std3 sfTcStateDestroyNonFreeSpec
#assert_std3 sfTcStateDestroyNonFreeSpec_mono
#assert_std3 sfTcStateDestroyNonFreeSpec_to_destroySpec
#assert_std3 sfTcStateFrameOk_real
#assert_std3 sfTcStateFrameOk_freeing_obstruction
#assert_std3 sfEnvInitSpec_mono_d2
#assert_std3 lkEnvDestroySlotsSpec_mono_d2
#assert_std3 lkEnvDestroySpec_mono_d2
#assert_std3 lkRtInitSpec_mono_d2
#assert_std3 lkRtAddRegionSpec_mono_d2
#assert_std3 lkRtDestroySpec_mono_d2
#assert_std3 lkEnvFullMem_empty_to_liveMem
#assert_std3 sfCheckFileEmptyHeapOk_real
#assert_std3 sf_rtInit_frame_pres
#assert_std3 sf_rtInit_file_pres
#assert_std3 sf_addReg_frame_pres
#assert_std3 sf_addReg_file_pres
#assert_std3 sf_malAb_frame_pres
#assert_std3 sf_malAb_file_pres
#assert_std3 lkDecodeInv_of_single_raw
#assert_std3 moduleOk_of_subset_acyclic
#assert_std3 sfCanonΓL1_embeds_decodeBridge_of_moduleOk
#assert_std3 sfCanonΓL1_embeds_decodeBridge
#assert_std3 sfCanonΓL1_has_decode_file_univ
#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_univ
#assert_std3 sfCanonΓL1_has_free_obj_array_univ
#assert_std3 sfCanonΓL1_has_free_mode_v_spec_univ
#assert_std3 sfCanonΓL1_has_check_canon_std3_axiom_ro
#assert_std3 sfL1_has_of_sub_d2
#assert_std3 lkCore_sub_rtCoreEnv_d2
#assert_std3 lkExprMap_sub_rtCoreEnv_d2
#assert_std3 lkLocalCtx_sub_rtCoreEnv_d2
#assert_std3 sfCanonΓL1_has_dec_ext_core
#assert_std3 sfCanonΓL1_has_name_mk_str_real
#assert_std3 sfCanonΓL1_has_ngen_init_kernel_fresh_real
#assert_std3 sfCanonΓL1_has_expr_map_init_real
#assert_std3 sfCanonΓL1_has_expr_pset_init_real
#assert_std3 sfL2_has_l1_d2
#assert_std3 sfL2_has_tc_state_init_real

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
