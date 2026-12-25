/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverAd4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignPostLeaves
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpLoop
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafeTcAdapters
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Piece 2d: Mode-V Per-Declaration Aligned Total Safety
(`SingleFile/UnivV2LoopAlignDriverLoopStepBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. `MultiHeapInv` live-block bounds & disjointness (`dl_live_bounds`, `dl_live_in_region_eq`),
   region ↔ struct conversions (`dl_region40_to_ctx`, `dl_region56_to_ops`,
   `dl_region64_to_envFull`), and `ctxRaw`/`opsRaw` deallocation (`dl_free_co_generic`).
2. `v2MvBlkMem` (Mode-V Kissat block + `pins` + `SfNativeBinTableMem` + outer frame `Eq mOut`)
   and `v2AlignMvDeclStepSafe`: full Mode-V per-declaration total memory safety for
   `lk_sf_v2_check_decl_hooks` with **ZERO `hTc4`, ZERO `hInd`, ZERO `hΓ1b`, ZERO
   `hCacheWfBridge`, ZERO `hJitExec`, ZERO `hCbMiss`, ZERO `hNb5Safe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps)
open TypeChecker.Spec TypeChecker.LocalCtxProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkExprMapMem lkExprPsetMem
  LkExprMapSlot LkExprPsetSlot)
open Kernel KernelV2 SimpleInductV2 Wp Wp2 NativeBinCb NativeBinMulti NativeBinWpCore
open FullWpCanon FullWpDecode FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp UnivDecodeHelpersWp7
  UnivDecodeHelpersWp8
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivAddDeclIndWpBase (region_mem_iff)
open UnivAddIndTotalSafeBase (lkDecodeTcStateData_preserve_on)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp rcFull)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivModeVTotalSafeBase hiding sfSafeEnvInv sfSafeExprMapInv sfSafeExprPsetInv
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open UnivSafeSnapTcTotalBase (sfSafeEnvInv_to_lkEnvLiveMemVerCov)
open UnivV2AccelTcSafeCbLifts (sfV2AccelCbEnv)
open UnivV2AccelTcSafeTop (sfV2AdTcEnv)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn lkMpzAllocClosedOn_mono)
open UnivV2SimpleIndSafeState (v2EnvRecArityOk v2HeapInv v2HeapInv_weaken)
open UnivV2SimpleIndSafeSpecs (v2TcCacheBufs v2ExtFramedSplit)
open UnivV2SimpleIndSafeTcAdapters (v2ExtFramed_of_split)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2CapstoneMemSafe (v2IndDispatch_of_wired86_Γ1b)
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop
open UnivV2LoopInvAlignState
open UnivV2LoopAlignPostLeavesBase UnivV2LoopAlignPostLeavesGuard
open UnivV2LoopAlignPostLeavesStd3 UnivV2LoopAlignPostLeavesNonInd
open UnivV2LoopAlignDriverBase UnivV2LoopAlignDriverAd4
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverLoopStepBase leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: `MultiHeapInv` Live-Block Disjointness, Regions, & Framing -/

private theorem dl_regionsMem_at :
    ∀ {rs : List RegionEntry} {m : Mem 64} (i : Nat) (hi : i < rs.length),
      regionsMem rs m →
      ∃ mI, AllocHeapInv (rs[i]'hi).h (rs[i]'hi).base (rs[i]'hi).cap (rs[i]'hi).live mI
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, hm =>
    let ⟨mI, _, _, _, hI, _⟩ := sep_iff.mp hm; ⟨mI, hI⟩
  | _ :: _tl, _, i + 1, hi, hm =>
    let ⟨_, _mR, _, _, _, hR⟩ := sep_iff.mp hm
    dl_regionsMem_at i (Nat.lt_of_succ_lt_succ hi) hR

private theorem dl_multiLive_idx :
    ∀ {rs : List RegionEntry} {p : BitVec 64} {c : Nat},
      multiLive rs p = some c →
      ∃ (i : Nat) (hi : i < rs.length), (rs[i]'hi).live p = some c
  | [], _, _, h => by simp [multiLive, AllocMap.empty] at h
  | r :: rs, p, c, h => by
    simp only [multiLive] at h
    cases hr : r.live p with
    | some c0 => rw [hr] at h; cases h; exact ⟨0, Nat.zero_lt_succ _, hr⟩
    | none =>
      rw [hr] at h
      obtain ⟨i, hi, hri⟩ := dl_multiLive_idx h
      exact ⟨i + 1, Nat.succ_lt_succ hi, hri⟩

private theorem dl_slabCount_mul_stride_le :
    ∀ sc < numClasses, slabCount sc * slabStride sc ≤ 4096 := by decide

private theorem dl_heapState_live_in_range {st : HeapState} {h poolBase : BitVec 64}
    {poolCap : Nat} (hwf : st.Wf h poolBase poolCap) {p q : BitVec 64} {capP capQ : Nat}
    (hp : st.liveAt p = some capP) (hq : st.liveAt q = some capQ)
    (hlo : p.toNat ≤ q.toNat) (hhi : q.toNat < p.toNat + capP) :
    q = p ∧ capQ = capP := by
  have hbw := hwf.2.1.1
  have hplen : st.pages.length = st.numPages := hwf.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hwf.1
  unfold HeapState.liveAt at hp hq
  split at hp <;> try cases hp
  rename_i hrp
  split at hq <;> try cases hq
  rename_i hrq
  dsimp only at hp hq
  let offP := p.toNat - st.dataBase.toNat
  let offQ := q.toNat - st.dataBase.toNat
  let pidxP := offP >>> pageShift
  let poP := offP &&& pageMask
  let pidxQ := offQ >>> pageShift
  let poQ := offQ &&& pageMask
  have hpidxP_eq : pidxP = offP / 4096 := by
    dsimp only [pidxP]; rw [Nat.shiftRight_eq_div_pow]; rfl
  have hpoP_eq : poP = offP % 4096 := by
    dsimp only [poP]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpidxQ_eq : pidxQ = offQ / 4096 := by
    dsimp only [pidxQ]; rw [Nat.shiftRight_eq_div_pow]; rfl
  have hpoQ_eq : poQ = offQ % 4096 := by
    dsimp only [poQ]; unfold pageMask
    rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpidxP_lt : pidxP < st.pages.length := by unfold pageSize at hde; omega
  have hpidxQ_lt : pidxQ < st.pages.length := by unfold pageSize at hde; omega
  rw [List.getElem?_eq_getElem hpidxP_lt] at hp
  rw [List.getElem?_eq_getElem hpidxQ_lt] at hq
  dsimp only at hp hq
  have hgdP : st.pages.getD pidxP default = st.pages[pidxP]'hpidxP_lt := by
    simp [List.getD, List.getElem?_eq_getElem hpidxP_lt]
  have hgdQ : st.pages.getD pidxQ default = st.pages[pidxQ]'hpidxQ_lt := by
    simp [List.getD, List.getElem?_eq_getElem hpidxQ_lt]
  have hEq : q = p := by
    apply BitVec.eq_of_toNat_eq
    by_cases hlg : (st.pages[pidxP]'hpidxP_lt).state = pageLarge ∧ poP = 0
    · rw [ite_eq_left hlg] at hp
      have hcapEq : capP = (st.pages[pidxP]'hpidxP_lt).run_pages.toNat * pageSize :=
        (Option.some.inj hp).symm
      have hlb := (hbw pidxP hpidxP_lt).2.2.1 (hgdP.symm ▸ hlg.1); rw [hgdP] at hlb
      have hqLt : pidxQ < pidxP + (st.pages[pidxP]'hpidxP_lt).run_pages.toNat := by
        unfold pageSize at hcapEq; omega
      by_cases hpiEq : pidxP = pidxQ
      · have hpgEq : st.pages[pidxQ]'hpidxQ_lt = st.pages[pidxP]'hpidxP_lt := by simp [hpiEq]
        have hpoQ0 : poQ = 0 := by
          by_cases h0 : poQ = 0
          · exact h0
          · rw [hpgEq, ite_eq_right (fun h => h0 h.2), ite_eq_right (by rw [hlg.1]; decide)] at hq
            cases hq
        omega
      · have hpiLt : pidxP < pidxQ := by omega
        have hint := hlb.2.2 pidxQ hpiLt hqLt; rw [hgdQ] at hint
        rw [ite_eq_right (fun h => by rw [hint] at h; cases h.1),
            ite_eq_right (by rw [hint]; decide)] at hq
        cases hq
    · rw [ite_eq_right hlg] at hp
      by_cases hsl : (st.pages[pidxP]'hpidxP_lt).state = pageSlab
      · rw [ite_eq_left hsl] at hp
        split at hp
        · rename_i hscP
          have hcapEq : capP = slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat :=
            (Option.some.inj hp).symm
          have hsw := (hbw pidxP hpidxP_lt).2.2.2 (hgdP.symm ▸ hsl); rw [hgdP] at hsw
          have hle4096 := dl_slabCount_mul_stride_le _ hsw.1
          have hpoBound : poP + capP ≤ 4096 := by
            rw [hcapEq]
            have h1 := Nat.mul_le_mul_right
              (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat) hscP.2.1
            have h2 := Nat.div_add_mod poP (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
            rw [hscP.1, Nat.add_zero, Nat.mul_comm] at h2
            rw [Nat.succ_mul] at h1
            dsimp only [poP, offP] at h2 ⊢; rw [h2] at h1; omega
          have hP_eq : 4096 * pidxP + poP = p.toNat - st.dataBase.toNat := by
            rw [hpidxP_eq, hpoP_eq]; exact Nat.div_add_mod offP 4096
          have hQ_eq : 4096 * pidxQ + poQ = q.toNat - st.dataBase.toNat := by
            rw [hpidxQ_eq, hpoQ_eq]; exact Nat.div_add_mod offQ 4096
          have hpoP_lt : poP < 4096 := by rw [hpoP_eq]; exact Nat.mod_lt _ (by decide)
          have hpoQ_lt : poQ < 4096 := by rw [hpoQ_eq]; exact Nat.mod_lt _ (by decide)
          have hpiEq : pidxQ = pidxP := by omega
          have hpgEq : st.pages[pidxQ]'hpidxQ_lt = st.pages[pidxP]'hpidxP_lt := by simp [hpiEq]
          rw [hpgEq, ite_eq_right (fun h => by rw [hsl] at h; cases h.1), ite_eq_left hsl] at hq
          split at hq
          · rename_i hscQ
            have hpoLe : poP ≤ poQ := by omega
            have hpoLt : poQ < poP + capP := by omega
            have hdiv : poP / capP = poQ / capP := by
              rw [hcapEq] at hpoLt ⊢
              have h1 := Nat.div_add_mod poP (slabStride
                (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
              rw [hscP.1, Nat.add_zero, Nat.mul_comm] at h1
              have h2 := Nat.div_add_mod poQ (slabStride
                (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
              rw [hscQ.1, Nat.add_zero, Nat.mul_comm] at h2
              have h3 : poQ < (poP / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat + 1) *
                  slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              have h4 := Nat.div_le_div_right (c :=
                slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
                hpoLe
              have h5 : poQ / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat <
                  poP / slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat + 1 :=
                Classical.byContradiction fun hge => by
                  have hmul := Nat.mul_le_mul_right
                    (slabStride (st.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat) (Nat.le_of_not_lt hge)
                  omega
              omega
            have hpoEq : poQ = poP := by
              have h1 := Nat.div_add_mod poP capP; have h2 := Nat.div_add_mod poQ capP
              rw [hcapEq] at h1 h2 hdiv; rw [hscP.1] at h1; rw [hscQ.1] at h2
              rw [hdiv] at h1; omega
            omega
          · cases hq
        · cases hp
      · rw [ite_eq_right hsl] at hp; cases hp
  subst hEq
  exact ⟨rfl, Option.some.inj (hq.symm.trans hp)⟩

public section

theorem dl_live_bounds {rt p : BitVec 64} {c : Nat}
    {H : LkHeapMap} {ext : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m)
    (hp : ext p = some c) :
    p ≠ 0#64 ∧ 16 ≤ c ∧ p.toNat + c < 2 ^ 64 := by
  obtain ⟨_, h1⟩ := sep_pure_l.mp hm
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ R)) m)
  obtain ⟨mMH, _, _, _, hMH, _⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW : (MultiHeapInv rt w.regs w.live ⋆ _) m)
  obtain ⟨st, _, hRegsEq, hml, hmSt⟩ := hMH
  rw [← hRegsEq] at hml
  obtain ⟨i, hi, hri⟩ := dl_multiLive_idx (hml.symm ▸ w.extra p c hp)
  obtain ⟨mRegs, _, _, _, hRegs, _⟩ := sep_iff.mp (by
    unfold mheapMem at hmSt; fperm hmSt : (regionsMem st.regs ⋆ _) mMH)
  obtain ⟨_, stI, hIwf, hIlive, _⟩ := dl_regionsMem_at i hi hRegs
  have hb := LeanQbe.T.Std.Alloc.Proofs.Lib.liveAt_some_bounds hIwf.1 (hIlive.symm ▸ hri)
  exact ⟨hb.1, hb.2.2.1, hb.2.2.2.2⟩

theorem dl_live_in_region_eq {rt p q : BitVec 64} {capP capQ : Nat}
    {H : LkHeapMap} {ext : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ R) m)
    (hp : ext p = some capP) (hq : ext q = some capQ)
    (hIn : ∃ mP, region p capP mP ∧ q ∈ mP) :
    q = p ∧ capQ = capP := by
  obtain ⟨_, _, hpFit⟩ := dl_live_bounds hm hp
  obtain ⟨mP, hmP, hqIn⟩ := hIn
  obtain ⟨k, hkLt, hqEq⟩ := (region_mem_iff hmP q).mp hqIn
  have hlo : p.toNat ≤ q.toNat := by
    rw [hqEq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hhi : q.toNat < p.toNat + capP := by
    rw [hqEq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨_, h1⟩ := sep_pure_l.mp hm
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm h1 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ R)) m)
  obtain ⟨mMH, _, _, _, hMH, _⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW; fperm hmW : (MultiHeapInv rt w.regs w.live ⋆ _) m)
  obtain ⟨st, hstWf, hRegsEq, hml, hmSt⟩ := hMH
  rw [← hRegsEq] at hml
  obtain ⟨i, hi, hri⟩ := dl_multiLive_idx (hml.symm ▸ w.extra p capP hp)
  obtain ⟨j, hj, hrj⟩ := dl_multiLive_idx (hml.symm ▸ w.extra q capQ hq)
  obtain ⟨mRegs, _, _, _, hRegs, _⟩ := sep_iff.mp (by
    unfold mheapMem at hmSt; fperm hmSt : (regionsMem st.regs ⋆ _) mMH)
  obtain ⟨_, stI, hIwf, hIlive, _⟩ := dl_regionsMem_at i hi hRegs
  have hrij : i = j := Classical.byContradiction fun hne => by
    have hdisj := hstWf.2.2.2.2.2.2.1 i j hi hj hne
    have hqj := (hstWf.2.2.2.2.2.2.2 j hj).1.2.2.2.2.2 q capQ hrj
    have hpi : p.toNat + capP ≤ (st.regs[i]'hi).base.toNat + (st.regs[i]'hi).cap := by
      have hlay := hIwf.1.1
      have hde := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataEnd_toNat hlay
      have htot := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_total_le_cap hlay
      have hhdr := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_hdrAddr_toNat hlay
      have hdb := LeanQbe.T.Std.Alloc.Proofs.Lib.layoutWf_dataBase_toNat hlay
      have hbw := hIwf.1.2.1.1
      have hplen : stI.pages.length = stI.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hpL := hIlive.symm ▸ hri
      unfold HeapState.liveAt at hpL
      split at hpL <;> try cases hpL
      rename_i hrp; dsimp only at hpL
      let offP := p.toNat - stI.dataBase.toNat
      let pidxP := offP >>> pageShift
      let poP := offP &&& pageMask
      have hpidxP_eq : pidxP = offP / 4096 := by
        dsimp only [pidxP]; rw [Nat.shiftRight_eq_div_pow]; rfl
      have hpoP_eq : poP = offP % 4096 := by
        dsimp only [poP]; unfold pageMask
        rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have hpidxP_lt : pidxP < stI.pages.length := by unfold pageSize at hde; omega
      rw [List.getElem?_eq_getElem hpidxP_lt] at hpL; dsimp only at hpL
      have hgdP : stI.pages.getD pidxP default = stI.pages[pidxP]'hpidxP_lt := by
        simp [List.getD, List.getElem?_eq_getElem hpidxP_lt]
      have hEnd : p.toNat + capP ≤ stI.dataEnd.toNat := by
        by_cases hlg : (stI.pages[pidxP]'hpidxP_lt).state = pageLarge ∧ poP = 0
        · rw [ite_eq_left hlg] at hpL
          have hcapEq := (Option.some.inj hpL).symm
          have hlb := (hbw pidxP hpidxP_lt).2.2.1 (hgdP.symm ▸ hlg.1); rw [hgdP, hplen] at hlb
          have hmul : (pidxP + (stI.pages[pidxP]'hpidxP_lt).run_pages.toNat) * 4096 ≤
              stI.numPages * 4096 := Nat.mul_le_mul_right 4096 hlb.2.1
          rw [Nat.add_mul] at hmul; unfold pageSize at hcapEq hde; omega
        · rw [ite_eq_right hlg] at hpL
          by_cases hsl : (stI.pages[pidxP]'hpidxP_lt).state = pageSlab
          · rw [ite_eq_left hsl] at hpL
            split at hpL
            · rename_i hscP
              have hcapEq := (Option.some.inj hpL).symm
              have hsw := (hbw pidxP hpidxP_lt).2.2.2 (hgdP.symm ▸ hsl); rw [hgdP] at hsw
              have hle4096 := dl_slabCount_mul_stride_le _ hsw.1
              have h1 := Nat.mul_le_mul_right
                (slabStride (stI.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat) hscP.2.1
              have h2 := Nat.div_add_mod poP (slabStride
                (stI.pages[pidxP]'hpidxP_lt).sc_or_ord.toNat)
              rw [hscP.1, Nat.add_zero, Nat.mul_comm] at h2
              rw [Nat.succ_mul] at h1
              dsimp only [poP, offP] at h2; rw [h2] at h1
              have hP_eq : 4096 * pidxP + poP = p.toNat - stI.dataBase.toNat := by
                rw [hpidxP_eq, hpoP_eq]; exact Nat.div_add_mod offP 4096
              have hpoP_lt : poP < 4096 := by rw [hpoP_eq]; exact Nat.mod_lt _ (by decide)
              dsimp only [poP, offP] at hP_eq hpoP_lt
              unfold pageSize at hde; omega
            · cases hpL
          · rw [ite_eq_right hsl] at hpL; cases hpL
      unfold heapBytes metaBytes at hdb
      unfold heapBytes pageStride at htot
      unfold pageSize at hde; omega
    have hpi0 := (hstWf.2.2.2.2.2.2.2 i hi).1.2.2.2.2.2 p capP hri
    unfold RegionEntry.contains at hpi0 hqj; unfold DisjointInterval at hdisj; omega
  subst hrij
  exact dl_heapState_live_in_range hIwf.1 (hIlive.symm ▸ hri) (hIlive.symm ▸ hrj) hlo hhi

private theorem dl_region8_to_cell64 {a : BitVec 64} {m : Mem 64} (h : region a 8 m) :
    ∃ v : BitVec 64, cell64 a v m := by
  obtain ⟨vs, hlen, hm⟩ := sf_region_split_u64s (base := a) (n := 1) (by decide)
    (R := emp) (by rw [sep_emp]; simpa using h)
  rcases vs with _ | ⟨v, _ | _⟩ <;> try (simp at hlen)
  simp only [array64_cons, array64_nil, sep_emp] at hm; exact ⟨v, hm⟩

public theorem dl_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  rw [← region_merge_eq hs hfit] at hm; fperm hm

private theorem dl_region4_to_cell32 {a : BitVec 64} {m : Mem 64} (h : region a 4 m) :
    ∃ v : BitVec 32, cell (t := i32) a v m := by
  rcases h with ⟨bs, hlen, rfl⟩
  refine ⟨scalarFromBytes i32 bs, ?_⟩
  unfold cell
  change (scalarToBytes i32 (scalarFromBytes i32 bs)).At a = bs.At a
  rw [scalarToBytes_fromBytes i32 rfl bs hlen]

theorem dl_region64_to_envFull {p : BitVec 64} {m : Mem 64} (h : region p 64 m) :
    ∃ (es0 c0 l0 t0 : BitVec 64) (q0 tl0 : BitVec 32) (v0 u0 g0 : BitVec 64),
      lkEnvFullMem p es0 c0 l0 t0 q0 tl0 v0 u0 g0 m := by
  have h0 : (region p 64 ⋆ emp) m := by rwa [sep_emp]
  have s0 := dl_region_split (p := p) (n1 := 8) (n2 := 56) (n := 64) (by decide) (by decide) h0
  have s1 := dl_region_split (p := p + 8#64) (n1 := 8) (n2 := 48) (n :=
    56) (by decide) (by decide) (by fperm s0)
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] at s1
  have s2 := dl_region_split (p := p + 16#64) (n1 := 8) (n2 := 40) (n :=
    48) (by decide) (by decide) (by fperm s1)
  rw [show p + 16#64 + 8#64 = p + 24#64 by bv_omega] at s2
  have s3 := dl_region_split (p := p + 24#64) (n1 := 8) (n2 := 32) (n :=
    40) (by decide) (by decide) (by fperm s2)
  rw [show p + 24#64 + 8#64 = p + 32#64 by bv_omega] at s3
  have s4 := dl_region_split (p := p + 32#64) (n1 := 4) (n2 := 28) (n :=
    32) (by decide) (by decide) (by fperm s3)
  rw [show p + 32#64 + 4#64 = p + 36#64 by bv_omega] at s4
  have s5 := dl_region_split (p := p + 36#64) (n1 := 4) (n2 := 24) (n :=
    28) (by decide) (by decide) (by fperm s4)
  rw [show p + 36#64 + 4#64 = p + 40#64 by bv_omega] at s5
  have s6 := dl_region_split (p := p + 40#64) (n1 := 8) (n2 := 16) (n :=
    24) (by decide) (by decide) (by fperm s5)
  rw [show p + 40#64 + 8#64 = p + 48#64 by bv_omega] at s6
  have s7 := dl_region_split (p := p + 48#64) (n1 := 8) (n2 := 8) (n :=
    16) (by decide) (by decide) (by fperm s6)
  rw [show p + 48#64 + 8#64 = p + 56#64 by bv_omega] at s7
  have h1 : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 4 ⋆ (region (p + 36#64) 4 ⋆ (region (p + 40#64) 8 ⋆
        (region (p + 48#64) 8 ⋆ region (p + 56#64) 8)))))))) m := by
    have t : (emp ⋆ (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆
      (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 4 ⋆ (region (p + 36#64) 4 ⋆ (region (p + 40#64) 8 ⋆
        (region (p + 48#64) 8 ⋆ region (p + 56#64) 8))))))))) m := by fperm s7
    rwa [emp_sep] at t
  obtain ⟨m0, mR0, hu0, hd0, h0, hR0⟩ := sep_iff.mp h1
  obtain ⟨m1, mR1, hu1, hd1, h1', hR1⟩ := sep_iff.mp hR0
  obtain ⟨m2, mR2, hu2, hd2, h2, hR2⟩ := sep_iff.mp hR1
  obtain ⟨m3, mR3, hu3, hd3, h3, hR3⟩ := sep_iff.mp hR2
  obtain ⟨m4, mR4, hu4, hd4, h4, hR4⟩ := sep_iff.mp hR3
  obtain ⟨m5, mR5, hu5, hd5, h5, hR5⟩ := sep_iff.mp hR4
  obtain ⟨m6, mR6, hu6, hd6, h6, hR6⟩ := sep_iff.mp hR5
  obtain ⟨m7, m8, hu7, hd7, h7, h8⟩ := sep_iff.mp hR6
  obtain ⟨e0, he0⟩ := dl_region8_to_cell64 h0
  obtain ⟨e1, he1⟩ := dl_region8_to_cell64 h1'
  obtain ⟨e2, he2⟩ := dl_region8_to_cell64 h2
  obtain ⟨e3, he3⟩ := dl_region8_to_cell64 h3
  obtain ⟨e4, he4⟩ := dl_region4_to_cell32 h4
  obtain ⟨e5, he5⟩ := dl_region4_to_cell32 h5
  obtain ⟨e6, he6⟩ := dl_region8_to_cell64 h6
  obtain ⟨e7, he7⟩ := dl_region8_to_cell64 h7
  obtain ⟨e8, he8⟩ := dl_region8_to_cell64 h8
  refine ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, ?_⟩
  have hAll := sep_iff.mpr ⟨m0, mR0, hu0, hd0, he0,
    sep_iff.mpr ⟨m1, mR1, hu1, hd1, he1,
      sep_iff.mpr ⟨m2, mR2, hu2, hd2, he2,
        sep_iff.mpr ⟨m3, mR3, hu3, hd3, he3,
          sep_iff.mpr ⟨m4, mR4, hu4, hd4, he4,
            sep_iff.mpr ⟨m5, mR5, hu5, hd5, he5,
              sep_iff.mpr ⟨m6, mR6, hu6, hd6, he6,
                sep_iff.mpr ⟨m7, m8, hu7, hd7, he7, he8⟩⟩⟩⟩⟩⟩⟩⟩
  unfold lkEnvFullMem lkEnvStructMem; fperm hAll

end

public theorem dl_cell64_base {a v : BitVec 64} {m : Mem 64} (h : cell64 a v m) : a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) h)

public theorem dl_reg_join {a : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : n1 + n2 ≤ 2 ^ 64) (hm : (region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region a (n1 + n2) ⋆ R) m := by
  have h0 : ((region a n1 ⋆ region (a + BitVec.ofNat 64 n1) n2) ⋆ R) m := by fperm hm
  rwa [region_merge_eq rfl hfit] at h0

public theorem dl_ctx_to_region40 {p a0 a1 a2 a3 : BitVec 64} {a4 a5 : BitVec 32} {m : Mem 64}
    (hm : lkSfCtxMem p a0 a1 a2 a3 a4 a5 m) : region p 40 m := by
  unfold lkSfCtxMem at hm
  have h0 := sep_mono (P := cell64 p a0) (fun _ h => cell_to_region (b := 8) h) (by fperm hm)
  have h1 := sep_mono (P := cell64 (p + 8#64) a1) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h0)
  have h2 := sep_mono (P := cell64 (p + 16#64) a2) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h1)
  have h3 := sep_mono (P := cell64 (p + 24#64) a3) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h2)
  have h4 := sep_mono (P := cell (t := i32) (p + 32#64) a4) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h3)
  have h5 := sep_mono (P := cell (t := i32) (p + 36#64) a5) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h4)
  have m16 := dl_reg_join (a := p) (n1 := 8) (n2 := 8) (by decide) (by fperm h5)
  have m24 := dl_reg_join (a := p) (n1 := 16) (n2 := 8) (by decide) (by fperm m16)
  have m32 := dl_reg_join (a := p) (n1 := 24) (n2 := 8) (by decide) (by fperm m24)
  have m36 := dl_reg_join (a := p) (n1 := 32) (n2 := 4) (by decide) (by fperm m32)
  have m40 := dl_reg_join (a := p) (n1 := 36) (n2 := 4) (by decide)
    (by rw [← sep_emp (p := region (p + 36#64) 4)]; fperm m36)
  rwa [sep_emp] at m40

public theorem dl_ops_to_region56 {p a0 a1 a2 a3 a4 a5 : BitVec 64} {a6 a7 : BitVec 32}
    {m : Mem 64} (hm : lkAddDeclTcOpsMem p a0 a1 a2 a3 a4 a5 a6 a7 m) : region p 56 m := by
  unfold lkAddDeclTcOpsMem at hm
  have h0 := sep_mono (P := cell64 p a0) (fun _ h => cell_to_region (b := 8) h) (by fperm hm)
  have h1 := sep_mono (P := cell64 (p + 8#64) a1) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h0)
  have h2 := sep_mono (P := cell64 (p + 16#64) a2) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h1)
  have h3 := sep_mono (P := cell64 (p + 24#64) a3) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h2)
  have h4 := sep_mono (P := cell64 (p + 32#64) a4) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h3)
  have h5 := sep_mono (P := cell64 (p + 40#64) a5) (fun _ h => cell_to_region (b :=
    8) h) (by fperm h4)
  have h6 := sep_mono (P := cell (t := i32) (p + 48#64) a6) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h5)
  have h7 := sep_mono (P := cell (t := i32) (p + 52#64) a7) (fun _ h => cell_to_region (b := 4) h)
    (by fperm h6)
  have m16 := dl_reg_join (a := p) (n1 := 8) (n2 := 8) (by decide) (by fperm h7)
  have m24 := dl_reg_join (a := p) (n1 := 16) (n2 := 8) (by decide) (by fperm m16)
  have m32 := dl_reg_join (a := p) (n1 := 24) (n2 := 8) (by decide) (by fperm m24)
  have m40 := dl_reg_join (a := p) (n1 := 32) (n2 := 8) (by decide) (by fperm m32)
  have m48 := dl_reg_join (a := p) (n1 := 40) (n2 := 8) (by decide) (by fperm m40)
  have m52 := dl_reg_join (a := p) (n1 := 48) (n2 := 4) (by decide) (by fperm m48)
  have m56 := dl_reg_join (a := p) (n1 := 52) (n2 := 4) (by decide)
    (by rw [← sep_emp (p := region (p + 52#64) 4)]; fperm m52)
  rwa [sep_emp] at m56

public theorem dl_region40_to_ctx {p : BitVec 64} {m : Mem 64} (h : region p 40 m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32), lkSfCtxMem p c0 c1 c2 c3 c4 c5 m := by
  have h0 : (region p 40 ⋆ emp) m := by rwa [sep_emp]
  have s0 := dl_region_split (p := p) (n1 := 8) (n2 := 32) (n := 40) (by decide) (by decide) h0
  have s1 := dl_region_split (p := p + 8#64) (n1 := 8) (n2 := 24) (n :=
    32) (by decide) (by decide) (by fperm s0)
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] at s1
  have s2 := dl_region_split (p := p + 16#64) (n1 := 8) (n2 := 16) (n :=
    24) (by decide) (by decide) (by fperm s1)
  rw [show p + 16#64 + 8#64 = p + 24#64 by bv_omega] at s2
  have s3 := dl_region_split (p := p + 24#64) (n1 := 8) (n2 := 8) (n :=
    16) (by decide) (by decide) (by fperm s2)
  rw [show p + 24#64 + 8#64 = p + 32#64 by bv_omega] at s3
  have s4 := dl_region_split (p := p + 32#64) (n1 := 4) (n2 := 4) (n :=
    8) (by decide) (by decide) (by fperm s3)
  rw [show p + 32#64 + 4#64 = p + 36#64 by bv_omega] at s4
  have h1 : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 4 ⋆ region (p + 36#64) 4))))) m := by
    have t : (emp ⋆ (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆
      (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 4 ⋆ region (p + 36#64) 4)))))) m := by fperm s4
    rwa [emp_sep] at t
  obtain ⟨m0, mR0, hu0, hd0, h0, hR0⟩ := sep_iff.mp h1
  obtain ⟨m1, mR1, hu1, hd1, h1', hR1⟩ := sep_iff.mp hR0
  obtain ⟨m2, mR2, hu2, hd2, h2, hR2⟩ := sep_iff.mp hR1
  obtain ⟨m3, mR3, hu3, hd3, h3, hR3⟩ := sep_iff.mp hR2
  obtain ⟨m4, m5, hu4, hd4, h4, h5⟩ := sep_iff.mp hR3
  obtain ⟨c0, hc0⟩ := dl_region8_to_cell64 h0
  obtain ⟨c1, hc1⟩ := dl_region8_to_cell64 h1'
  obtain ⟨c2, hc2⟩ := dl_region8_to_cell64 h2
  obtain ⟨c3, hc3⟩ := dl_region8_to_cell64 h3
  obtain ⟨c4, hc4⟩ := dl_region4_to_cell32 h4
  obtain ⟨c5, hc5⟩ := dl_region4_to_cell32 h5
  refine ⟨c0, c1, c2, c3, c4, c5, ?_⟩
  have hAll := sep_iff.mpr ⟨m0, mR0, hu0, hd0, hc0,
    sep_iff.mpr ⟨m1, mR1, hu1, hd1, hc1,
      sep_iff.mpr ⟨m2, mR2, hu2, hd2, hc2,
        sep_iff.mpr ⟨m3, mR3, hu3, hd3, hc3,
          sep_iff.mpr ⟨m4, m5, hu4, hd4, hc4, hc5⟩⟩⟩⟩⟩
  unfold lkSfCtxMem; fperm hAll

public theorem dl_region56_to_ops {p : BitVec 64} {m : Mem 64} (h : region p 56 m) :
    ∃ (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
      lkAddDeclTcOpsMem p o0 o1 o2 o3 o4 o5 o6 o7 m := by
  have h0 : (region p 56 ⋆ emp) m := by rwa [sep_emp]
  have s0 := dl_region_split (p := p) (n1 := 8) (n2 := 48) (n := 56) (by decide) (by decide) h0
  have s1 := dl_region_split (p := p + 8#64) (n1 := 8) (n2 := 40) (n :=
    48) (by decide) (by decide) (by fperm s0)
  rw [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] at s1
  have s2 := dl_region_split (p := p + 16#64) (n1 := 8) (n2 := 32) (n :=
    40) (by decide) (by decide) (by fperm s1)
  rw [show p + 16#64 + 8#64 = p + 24#64 by bv_omega] at s2
  have s3 := dl_region_split (p := p + 24#64) (n1 := 8) (n2 := 24) (n :=
    32) (by decide) (by decide) (by fperm s2)
  rw [show p + 24#64 + 8#64 = p + 32#64 by bv_omega] at s3
  have s4 := dl_region_split (p := p + 32#64) (n1 := 8) (n2 := 16) (n :=
    24) (by decide) (by decide) (by fperm s3)
  rw [show p + 32#64 + 8#64 = p + 40#64 by bv_omega] at s4
  have s5 := dl_region_split (p := p + 40#64) (n1 := 8) (n2 := 8) (n :=
    16) (by decide) (by decide) (by fperm s4)
  rw [show p + 40#64 + 8#64 = p + 48#64 by bv_omega] at s5
  have s6 := dl_region_split (p := p + 48#64) (n1 := 4) (n2 := 4) (n :=
    8) (by decide) (by decide) (by fperm s5)
  rw [show p + 48#64 + 4#64 = p + 52#64 by bv_omega] at s6
  have h1 : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆ (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 8 ⋆ (region (p + 40#64) 8 ⋆ (region (p + 48#64) 4 ⋆
        region (p + 52#64) 4))))))) m := by
    have t : (emp ⋆ (region p 8 ⋆ (region (p + 8#64) 8 ⋆ (region (p + 16#64) 8 ⋆
      (region (p + 24#64) 8 ⋆
      (region (p + 32#64) 8 ⋆ (region (p + 40#64) 8 ⋆ (region (p + 48#64) 4 ⋆
        region (p + 52#64) 4)))))))) m := by fperm s6
    rwa [emp_sep] at t
  obtain ⟨m0, mR0, hu0, hd0, h0, hR0⟩ := sep_iff.mp h1
  obtain ⟨m1, mR1, hu1, hd1, h1', hR1⟩ := sep_iff.mp hR0
  obtain ⟨m2, mR2, hu2, hd2, h2, hR2⟩ := sep_iff.mp hR1
  obtain ⟨m3, mR3, hu3, hd3, h3, hR3⟩ := sep_iff.mp hR2
  obtain ⟨m4, mR4, hu4, hd4, h4, hR4⟩ := sep_iff.mp hR3
  obtain ⟨m5, mR5, hu5, hd5, h5, hR5⟩ := sep_iff.mp hR4
  obtain ⟨m6, m7, hu6, hd6, h6, h7⟩ := sep_iff.mp hR5
  obtain ⟨o0, ho0⟩ := dl_region8_to_cell64 h0
  obtain ⟨o1, ho1⟩ := dl_region8_to_cell64 h1'
  obtain ⟨o2, ho2⟩ := dl_region8_to_cell64 h2
  obtain ⟨o3, ho3⟩ := dl_region8_to_cell64 h3
  obtain ⟨o4, ho4⟩ := dl_region8_to_cell64 h4
  obtain ⟨o5, ho5⟩ := dl_region8_to_cell64 h5
  obtain ⟨o6, ho6⟩ := dl_region4_to_cell32 h6
  obtain ⟨o7, ho7⟩ := dl_region4_to_cell32 h7
  refine ⟨o0, o1, o2, o3, o4, o5, o6, o7, ?_⟩
  have hAll := sep_iff.mpr ⟨m0, mR0, hu0, hd0, ho0,
    sep_iff.mpr ⟨m1, mR1, hu1, hd1, ho1,
      sep_iff.mpr ⟨m2, mR2, hu2, hd2, ho2,
        sep_iff.mpr ⟨m3, mR3, hu3, hd3, ho3,
          sep_iff.mpr ⟨m4, mR4, hu4, hd4, ho4,
            sep_iff.mpr ⟨m5, mR5, hu5, hd5, ho5,
              sep_iff.mpr ⟨m6, m7, hu6, hd6, ho6, ho7⟩⟩⟩⟩⟩⟩⟩
  unfold lkAddDeclTcOpsMem; fperm hAll

public theorem dl_alignTc_heap_mono {H H' : LkHeapMap} {ext : AllocMap}
    {stRaw envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hle : LkHeapLeOn (HeapReach H (rcSupp td.bag)) H H')
    (h : v2AlignTcInv (H, ext) stRaw envRaw td) : v2AlignTcInv (H', ext) stRaw envRaw td :=
  ⟨sfSafeTcInv_preserve (KeepRaw := fun _ => True) h.1
    (lkDecodePreservesOn_of_heapLeOn hle fun _ _ _ h' => h'), h.2⟩

public theorem dl_env_mem_base {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64} (hm : ed.mem (H, ext) envRaw m) : envRaw ∈ m := by
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
    exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw _ ⋆ _) m) fun _ h => dl_cell64_base h
  · rw [ite_eq_right hes] at hm
    cases ht : ed.tokEs with
    | none => rw [ht] at hm; exact False.elim hm
    | some _ =>
      rw [ht] at hm; unfold lkEnvFullMem lkEnvStructMem at hm
      exact sep_mem_of_left (by fperm hm.2.2 : (cell64 envRaw _ ⋆ _) m) fun _ h => dl_cell64_base h

private theorem dl_env_es_mem {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {m : Mem 64}
    (hm : ed.mem (H, ext) envRaw m) (hne : ed.es ≠ 0#64) : ed.es ∈ m := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
  cases ht : ed.tokEs with
  | none => rw [ht] at hm; exact False.elim hm
  | some c0 =>
    rw [ht] at hm; obtain ⟨hslen, hraw, hsp⟩ := hm
    exact sep_mem_of_left (by fperm hsp :
      ((lkEnvSlots ed.es ed.slots ⋆ lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) c0) ⋆ _) m)
      fun mS hS => by
        cases hs : ed.slots with
        | nil =>
          have hc0 : ed.cap.toNat = 0 := by rw [← hslen, hs]; rfl
          rw [hs, hc0] at hS; simp only [lkEnvSlots, Nat.zero_mul] at hS
          dsimp only [lkDecodeModel, lkDecodeRawSlack] at hS
          simp only [BitVec.add_zero, Nat.sub_zero, emp_sep] at hS
          exact region_mem_base (by have := hraw.2.2.2.1; omega) hS
        | cons s _ =>
          rw [hs] at hS; unfold lkEnvSlots LkEnvSlot.atPtr at hS
          exact sep_mem_of_left (by fperm hS : (cell64 ed.es s.name ⋆ _) mS)
            fun _ hc => dl_cell64_base hc

public theorem dl_tc_mem_base {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (H, ext) stRaw rt pool envRaw m) : stRaw ∈ m := by
  unfold LkDecodeTcStateData.mem at hm
  exact sep_mem_of_left (by fperm hm : (cell64 stRaw rt ⋆ _) m) fun _ h => dl_cell64_base h

public theorem dl_tc_cacheBufs_mem {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td) {q : BitVec 64} {c : Nat}
    (hq : v2TcCacheBufs td q = some c) {mT : Mem 64}
    (hmT : td.mem (H, ext) stRaw rt pool envRaw mT) : q ∈ mT := by
  obtain ⟨hCsWf, hBufEq, _, hmCs⟩ :=
    UnivSafeSnapTcTotalBase.sfSafeTcInv_to_sfTcCaches hTc hmT
  have hq' : (UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).bufLive q = some c := by
    rw [hBufEq]; exact hq
  exact sep_mem_of_left
    (by fperm hmCs : ((UnivSafeSnapTcTotalBase.lkDecodeTcToSfCaches td).mem stRaw ⋆ _) mT)
    fun _ hC => UnivTcTotalTermBase.sfMemSafeCachesWf_extFramed (st := stRaw) hCsWf q c hq' _ hC

public theorem dl_pins_base {pins : BitVec 64} {pes : List PinEntryTuple} {m : Mem 64}
    (hpos : 0 < pes.length) (h : univPinArrayMem pins pes m) : pins ∈ m := by
  cases pes with
  | nil => simp at hpos
  | cons p _ =>
    unfold univPinArrayMem univPinEntryMem at h
    exact sep_mem_of_left (by fperm h : (cell64 pins p.1 ⋆ _) m) fun _ hc => dl_cell64_base hc

private theorem dl_sep_reg_disj {p q : BitVec 64} {n : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hn : 0 < n) (hm : (region p n ⋆ P ⋆ R) m) (hPin : ∀ mP, P mP → q ∈ mP) : q ≠ p := by
  intro heq; subst heq
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp (by fperm hm : (region q n ⋆ (P ⋆ R)) m)
  have hm1 : q ∈ m1 := region_mem_base hn h1
  have hm2 : q ∈ m2 := sep_mem_of_left h2 hPin
  have := mem_inter_iff.mpr ⟨hm1, hm2⟩; rw [← inter_eq, hd] at this
  exact ExtHashMap.not_mem_empty this

private theorem dl_sep_reg_not_mem {p : BitVec 64} {n : Nat} {mP : Mem 64} {R : Mem 64 → Prop}
    {m : Mem 64} (hn : 0 < n) (hm : (region p n ⋆ Eq mP ⋆ R) m) : p ∉ mP :=
  fun hp => dl_sep_reg_disj hn hm (fun _ he => he ▸ hp) rfl

private theorem dl_alignEnv_erase {H : LkHeapMap} {ext : AllocMap}
    {envRaw p : BitVec 64} {ed : LkDecodeEnvData}
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed) :
    v2AlignEnvInv (H, ext.erase p) envRaw ed := hEnv

private theorem dl_env_mem_erase {H : LkHeapMap} {ext : AllocMap}
    {envRaw p : BitVec 64} {ed : LkDecodeEnvData} {m : Mem 64}
    (hm : ed.mem (H, ext) envRaw m) (hne : ed.es ≠ 0#64 → ed.es ≠ p) :
    ed.mem (H, ext.erase p) envRaw m := by
  unfold LkDecodeEnvData.mem at hm ⊢
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hm ⊢; exact hm
  · rw [ite_eq_right hes] at hm ⊢
    cases ht : ed.tokEs with
    | none => rw [ht] at hm; exact False.elim hm
    | some c =>
      rw [ht] at hm
      refine ⟨hm.1, ?_, hm.2.2⟩
      obtain ⟨h1, h2⟩ := hm.2.1
      exact ⟨by dsimp only; rw [AllocMap.erase_ne _ (hne hes)]; exact h1, h2⟩

private theorem dl_alignTc_erase {H : LkHeapMap} {ext : AllocMap}
    {stRaw envRaw p : BitVec 64} {td : LkDecodeTcStateData}
    (hTc : v2AlignTcInv (H, ext) stRaw envRaw td) :
    v2AlignTcInv (H, ext.erase p) stRaw envRaw td := hTc

private theorem dl_tc_mem_erase {H : LkHeapMap} {ext : AllocMap}
    {stRaw rt pool envRaw p : BitVec 64} {td : LkDecodeTcStateData} {m : Mem 64}
    (hm : td.mem (H, ext) stRaw rt pool envRaw m) (hNotIn : p ∉ m) :
    td.mem (H, ext.erase p) stRaw rt pool envRaw m :=
  lkDecodeTcStateData_preserve_on hm fun q _ tk hq hl => by
    obtain ⟨h1, h2⟩ := hl
    refine ⟨?_, h2⟩
    dsimp only; rw [AllocMap.erase_ne _ (fun heq => by subst heq; exact hNotIn hq)]; exact h1

public theorem dl_free_co_generic {rt envRaw stRaw ctxRaw opsRaw : BitVec 64}
    {cCap oCap : Nat} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {mF : Mem 64} {F_extra : Mem 64 → Prop}
    {c0 c1 c2 c3 : BitVec 64} {c4 c5 : BitVec 32}
    {o0 o1 o2 o3 o4 o5 : BitVec 64} {o6 o7 : BitVec 32}
    {m : Mem 64} {Q : Mem 64 → Prop}
    (hCtxNe : ctxRaw ≠ 0#64) (hOpsNe : opsRaw ≠ 0#64)
    (hc40 : 40 ≤ cCap) (hcFit : ctxRaw.toNat + cCap < 2 ^ 64)
    (ho56 : 56 ≤ oCap) (hoFit : opsRaw.toNat + oCap < 2 ^ 64)
    (hextC : ext ctxRaw = some cCap) (hextO : ext opsRaw = some oCap)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      v2TcCacheBufs td q = some c ∨ q = ctxRaw ∨ q = opsRaw ∨ q ∈ mF)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hTc : v2AlignTcInv (H, ext) stRaw envRaw td)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
      td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆
      lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆ region (opsRaw + 56#64) (oCap - 56) ⋆
      Eq mF ⋆ F_extra) m)
    (hQ : ∀ m',
      let ext' := (ext.erase opsRaw).erase ctxRaw
      (∀ q c, q ∈ mF → ext q = some c → ext' q = some c) →
      v2AlignEnvInv (H, ext') envRaw ed →
      v2AlignTcInv (H, ext') stRaw envRaw td →
      v2ExtFramedSplit ext' 0#64 stRaw envRaw ed td (Eq mF) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext' ⋆ ed.mem (H, ext') envRaw ⋆
        td.mem (H, ext') stRaw rt 0#64 envRaw ⋆ Eq mF ⋆ F_extra) m' → Q m') :
    lkCps c0MheapFreeSpec (rt, opsRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, ctxRaw, ()) (fun () m2 => Q m2) m1) m := by
  have hmReg : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region opsRaw oCap ⋆
      (region ctxRaw cCap ⋆ ed.mem (H, ext) envRaw ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
       Eq mF ⋆ F_extra)) m := by
    have h1 := sep_mono (P := lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5)
      (fun _ h => dl_ctx_to_region40 h) (by fperm hm)
    have h2 := sep_mono (P := lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7)
      (fun _ h => dl_ops_to_region56 h) (by fperm h1)
    have h3 : ((region ctxRaw 40 ⋆ region (ctxRaw + 40#64) (cCap - 40)) ⋆
        (region opsRaw 56 ⋆ region (opsRaw + 56#64) (oCap - 56)) ⋆
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆
         td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mF ⋆ F_extra)) m := by fperm h2
    rw [region_merge_eq (by omega : 40 + (cCap - 40) = cCap) (by omega),
        region_merge_eq (by omega : 56 + (oCap - 56) = oCap) (by omega)] at h3
    fperm h3
  have hNeCO : ctxRaw ≠ opsRaw :=
    dl_sep_reg_disj (by omega) (by fperm hmReg : (region opsRaw oCap ⋆ region ctxRaw cCap ⋆ _) m)
      fun _ h => region_mem_base (by omega) h
  have hOpsNotF : opsRaw ∉ mF :=
    dl_sep_reg_not_mem (by omega) (by fperm hmReg : (region opsRaw oCap ⋆ Eq mF ⋆ _) m)
  have hCtxNotF : ctxRaw ∉ mF :=
    dl_sep_reg_not_mem (by omega) (by fperm hmReg : (region ctxRaw cCap ⋆ Eq mF ⋆ _) m)
  obtain ⟨mT, mRT, huT, hdT, hmT, hmRT⟩ := sep_iff.mp (by fperm hmReg :
    (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ _) m)
  have hmRegT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region opsRaw oCap ⋆
      (region ctxRaw cCap ⋆ ed.mem (H, ext) envRaw ⋆ Eq mT ⋆ Eq mF ⋆ F_extra)) m := by
    have h0 := sep_iff.mpr ⟨mT, mRT, huT, hdT, rfl, hmRT⟩; fperm h0
  have hOpsNotT : opsRaw ∉ mT :=
    dl_sep_reg_not_mem (by omega) (by fperm hmRegT : (region opsRaw oCap ⋆ Eq mT ⋆ _) m)
  have hCtxNotT : ctxRaw ∉ mT :=
    dl_sep_reg_not_mem (by omega) (by fperm hmRegT : (region ctxRaw cCap ⋆ Eq mT ⋆ _) m)
  have hFr1 : LkExtFramed (ext.erase opsRaw)
      (region ctxRaw cCap ⋆ ed.mem (H, ext) envRaw ⋆ Eq mT ⋆ Eq mF ⋆ F_extra) := by
    intro q c hqc mx hmx
    have hneO : q ≠ opsRaw := fun heq => by subst heq; simp [AllocMap.erase] at hqc
    have hOld : ext q = some c := by rw [AllocMap.erase_ne _ hneO] at hqc; exact hqc
    rcases hSp q c hOld with rfl | rfl | ⟨hneE, rfl⟩ | hBuf | rfl | rfl | hF
    · exact sep_mem_of_left (by fperm hmx : (Eq mT ⋆ _) mx) fun _ he => he ▸ dl_tc_mem_base hmT
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
        fun _ h => dl_env_es_mem h hneE
    · exact sep_mem_of_left (by fperm hmx : (Eq mT ⋆ _) mx)
        fun _ he => he ▸ dl_tc_cacheBufs_mem hTc.1 hBuf hmT
    · exact sep_mem_of_left (by fperm hmx : (region q cCap ⋆ _) mx)
        fun _ h => region_mem_base (by omega) h
    · exact absurd rfl hneO
    · exact sep_mem_of_left (by fperm hmx : (Eq mF ⋆ _) mx) fun _ he => he ▸ hF
  refine lkTwoZoneExt_free_buf hOpsNe (by omega) hextO hFr1 hmRegT fun m1 hm1 => ?_
  have hextC1 : ext.erase opsRaw ctxRaw = some cCap := by
    rw [AllocMap.erase_ne _ hNeCO]; exact hextC
  have hFr2 : LkExtFramed ((ext.erase opsRaw).erase ctxRaw)
      (ed.mem (H, ext) envRaw ⋆ Eq mT ⋆ Eq mF ⋆ F_extra) := by
    intro q c hqc mx hmx
    have hneC : q ≠ ctxRaw := fun heq => by subst heq; simp [AllocMap.erase] at hqc
    have hq1 : ext.erase opsRaw q = some c := by rw [AllocMap.erase_ne _ hneC] at hqc; exact hqc
    have hneO : q ≠ opsRaw := fun heq => by subst heq; simp [AllocMap.erase] at hq1
    have hOld : ext q = some c := by rw [AllocMap.erase_ne _ hneO] at hq1; exact hq1
    rcases hSp q c hOld with rfl | rfl | ⟨hneE, rfl⟩ | hBuf | rfl | rfl | hF
    · exact sep_mem_of_left (by fperm hmx : (Eq mT ⋆ _) mx) fun _ he => he ▸ dl_tc_mem_base hmT
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
        fun _ h => dl_env_mem_base h
    · exact sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
        fun _ h => dl_env_es_mem h hneE
    · exact sep_mem_of_left (by fperm hmx : (Eq mT ⋆ _) mx)
        fun _ he => he ▸ dl_tc_cacheBufs_mem hTc.1 hBuf hmT
    · exact absurd rfl hneC
    · exact absurd rfl hneO
    · exact sep_mem_of_left (by fperm hmx : (Eq mF ⋆ _) mx) fun _ he => he ▸ hF
  refine lkTwoZoneExt_free_buf hCtxNe (by omega) hextC1 hFr2 (by fperm hm1) fun m2 hm2 => ?_
  have hmOpsEd : (region opsRaw oCap ⋆ ed.mem (H, ext) envRaw ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region ctxRaw cCap ⋆
       td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mF ⋆ F_extra)) m := by fperm hmReg
  have hmCtxEd : (region ctxRaw cCap ⋆ ed.mem (H, ext) envRaw ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region opsRaw oCap ⋆
       td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mF ⋆ F_extra)) m := by fperm hmReg
  have hmOpsTd : (region opsRaw oCap ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region ctxRaw cCap ⋆
       ed.mem (H, ext) envRaw ⋆ Eq mF ⋆ F_extra)) m := by fperm hmReg
  have hmCtxTd : (region ctxRaw cCap ⋆ td.mem (H, ext) stRaw rt 0#64 envRaw ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ region opsRaw oCap ⋆
       ed.mem (H, ext) envRaw ⋆ Eq mF ⋆ F_extra)) m := by fperm hmReg
  have hEsNeO : ed.es ≠ 0#64 → ed.es ≠ opsRaw := fun hne =>
    dl_sep_reg_disj (by omega) hmOpsEd fun _ h => dl_env_es_mem h hne
  have hEsNeC : ed.es ≠ 0#64 → ed.es ≠ ctxRaw := fun hne =>
    dl_sep_reg_disj (by omega) hmCtxEd fun _ h => dl_env_es_mem h hne
  have hBufNeO : ∀ q c, v2TcCacheBufs td q = some c → q ≠ opsRaw := fun q c hq =>
    dl_sep_reg_disj (by omega) hmOpsTd fun _ h => dl_tc_cacheBufs_mem hTc.1 hq h
  have hBufNeC : ∀ q c, v2TcCacheBufs td q = some c → q ≠ ctxRaw := fun q c hq =>
    dl_sep_reg_disj (by omega) hmCtxTd fun _ h => dl_tc_cacheBufs_mem hTc.1 hq h
  have hEnv' := dl_alignEnv_erase (p := ctxRaw) (dl_alignEnv_erase (p := opsRaw) hEnv)
  have hTc' := dl_alignTc_erase (p := ctxRaw) (dl_alignTc_erase (p := opsRaw) hTc)
  have hSp' : v2ExtFramedSplit ((ext.erase opsRaw).erase ctxRaw) 0#64 stRaw envRaw ed td
    (Eq mF) := by
    intro q c hqc
    have hneC : q ≠ ctxRaw := fun heq => by subst heq; simp [AllocMap.erase] at hqc
    have hq1 : ext.erase opsRaw q = some c := by rw [AllocMap.erase_ne _ hneC] at hqc; exact hqc
    have hneO : q ≠ opsRaw := fun heq => by subst heq; simp [AllocMap.erase] at hq1
    have hOld : ext q = some c := by rw [AllocMap.erase_ne _ hneO] at hq1; exact hq1
    rcases hSp q c hOld with h1 | h2 | h3 | h4 | rfl | rfl | h7
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact absurd rfl hneC
    · exact absurd rfl hneO
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun _ he => he ▸ h7))))
  have hmT' := dl_tc_mem_erase (dl_tc_mem_erase hmT hOpsNotT) hCtxNotT
  have hm2a := sep_mono (P := ed.mem (H, ext) envRaw)
    (fun _ h => dl_env_mem_erase (dl_env_mem_erase h hEsNeO) hEsNeC) (by fperm hm2)
  have hm2b := sep_mono (P := Eq mT) (fun _ he => he ▸ hmT') (by fperm hm2a)
  exact hQ m2 (fun q c hq hqc => by
    rw [AllocMap.erase_ne _ (fun he => by subst he; exact hCtxNotF hq),
        AllocMap.erase_ne _ (fun he => by subst he; exact hOpsNotF hq)]; exact hqc)
    hEnv' hTc' hSp' (by fperm hm2b)

/-! ## 1. Mode-V Block Invariant (`v2MvBlkMem`) & `v2AlignMvDeclStepSafe` -/

public section

/-- Mode-V Kissat block spatial & alignment invariant preserved across every declaration step
(ZERO new `structure`s; plain `Prop` predicate!). -/
@[expose] def v2MvBlkMem
    (rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64)
    (blkCap pinCap : Nat) (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (ext0 : AllocMap) (mOut : Mem 64)
    (st : DecodeSt) (hBag : Bag) (mH : Mem 64) : Prop :=
  let (H, ext) := st
  blk ≠ 0#64 ∧ blk + 216#64 ≠ 0#64 ∧ blk + 248#64 ≠ 0#64 ∧ blk + 296#64 ≠ 0#64 ∧
  blk + 448#64 ≠ 0#64 ∧ blk + 504#64 ≠ 0#64 ∧ blk + 608#64 ≠ 0#64 ∧ blk + 624#64 ≠ 0#64 ∧
  632 ≤ blkCap ∧ blk.toNat + blkCap < 2 ^ 64 ∧ ext blk = some blkCap ∧
  pins ≠ 0#64 ∧ 1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pes.length = np.toNat ∧
  np.toNat * 32 ≤ pinCap ∧ pins.toNat + pinCap < 2 ^ 64 ∧ ext pins = some pinCap ∧
  nbTbl ≠ 0#64 ∧
  (∀ q c, q ∈ mOut → ext0 q = some c → ext q = some c) ∧
  LkMpzAllocClosedOn H (rcSupp (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)) ∧
  ModeVBlobDen lkDecodeModel (H, AllocMap.empty) rsl ev 0#64 0#64 0#64 csH pes mvM ∧
  (csH ≠ 0#64 → ∃ shE : LkExpr, lkDecodeModel.den (H, AllocMap.empty) csH (.expr shE)) ∧
  ∃ (mvEnv : BitVec 64) (mvTc : LkDecodeTcStateData)
    (hits misses rej : BitVec 64) (t0 t1 : BitVec 32)
    (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
    (nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64),
    hBag = bagAdd mvTc.bag (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes) ∧
    v2AlignTcInv (H, ext) blk mvEnv mvTc ∧
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
       0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     array64 (blk + 624#64) [csH] ⋆
     region (blk + 632#64) (blkCap - 632) ⋆
     univPinArrayMem pins pes ⋆
     region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
     Eq mOut) mH

end

public theorem dl_mvBlkMem_mono
    {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {ext0 : AllocMap} {mOut : Mem 64}
    {HA HB : LkHeapMap} {extA extB : AllocMap} {hB : Bag} {mH : Mem 64}
    (hle : LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB)
    (hKeep : ∀ q c, q ∈ mH → extA q = some c → extB q = some c)
    (h : v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (HA, extA) hB mH) :
    v2MvBlkMem rt blk pCb pExec nbTbl pins np rsl ev csH blkCap pinCap pes mvM ext0 mOut
      (HB, extB) hB mH := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hBlkE, h11, h12, h13, h14,
    h15, h16, hPinE, h17, hOutE, hCl, hDen, hCsD,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hMvTc, hmH⟩
  have hBlkIn : blk ∈ mH :=
    sep_mem_of_left (by fperm hmH : (mvTc.mem (HA, extA) blk rt 0#64 mvEnv ⋆ _) mH)
      fun _ h => dl_tc_mem_base h
  have hPinIn : pins ∈ mH :=
    sep_mem_of_left (by fperm hmH : (univPinArrayMem pins pes ⋆ _) mH)
      fun _ h => dl_pins_base (by omega) h
  have hmHOut : (Eq mOut ⋆ (mvTc.mem (HA, extA) blk rt 0#64 mvEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32))) mH := by fperm hmH
  have hOutIn : ∀ q, q ∈ mOut → q ∈ mH := fun q hq =>
    sep_mem_of_left hmHOut fun _ he => he ▸ hq
  have hleMv : LkHeapLeOn (HeapReach HA (rcSupp mvTc.bag)) HA HB :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hleRts : LkHeapLeOn (HeapReach HA (rcSupp (sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes)))
      HA HB :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd] at hq ⊢; omega
  have hDenMono : ∀ q v, 0 < sfModeVRootsBag rsl ev 0#64 0#64 0#64 csH pes q →
      lkDecodeModel.den (HA, AllocMap.empty) q v → lkDecodeModel.den (HB, AllocMap.empty) q v :=
    fun q v hq hd =>
      lkDecodeDenNz_mono_on hleRts (heapClosed_reach HA _) (TwoZoneReach.root hq) hd
  obtain ⟨mM, mRM, huM, hdM, hmM, hmRM⟩ := sep_iff.mp (by fperm hmH :
    (mvTc.mem (HA, extA) blk rt 0#64 mvEnv ⋆ _) mH)
  have hKeepM : ∀ q c, q ∈ mM → extA q = some c → extB q = some c := fun q c hq hqc =>
    hKeep q c (by rw [← huM, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl hq) hqc
  have hmM' : mvTc.mem (HB, extB) blk rt 0#64 mvEnv mM :=
    lkDecodeTcStateData_preserve_on hmM fun q _ tk hq hl => ⟨hKeepM q tk hq hl.1, hl.2⟩
  have hMvTc1 : v2AlignTcInv (HB, extB) blk mvEnv mvTc := dl_alignTc_heap_mono hleMv hMvTc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hKeep blk blkCap hBlkIn hBlkE,
    h11, h12, h13, h14, h15, h16, hKeep pins pinCap hPinIn hPinE, h17,
    fun q c hq hqc => hKeep q c (hOutIn q hq) (hOutE q c hq hqc),
    lkMpzAllocClosedOn_mono hleRts hCl,
    modeVBlobDen_preserve_of_den hDen hDenMono (fun _ hx => hx),
    fun hne => let ⟨shE, hsh⟩ := hCsD hne
      ⟨shE, hDenMono csH (.expr shE) (by
        unfold sfModeVRootsBag bagOfOpt bagAdd bagSingle; rw [ite_eq_right hne]; simp; omega) hsh⟩,
    mvEnv, mvTc, hits, misses, rej, t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
    nb0, nb1, nb2, nb3, nb4, nb5, nb6, nbMrd, nbFl, nbRsv, rfl, hMvTc1, ?_⟩
  have h0 := sep_iff.mpr ⟨mM, mRM, huM, hdM, hmM', hmRM⟩; fperm h0

private theorem dl_exprMap_to_reg24 {H : LkHeapMap} {ext : AllocMap}
    {dm : LkDecodeExprMapData} {p : BitVec 64} {mX : Mem 64}
    (hD : dm.mem (H, ext) p mX) :
    ∃ m24 mS, region p 24 m24 ∧ (Eq m24 ⋆ Eq mS) mX ∧
      (∀ q, q ∈ mS → dm.es ≠ 0#64 ∧ ∃ cap, dm.tokEs = some cap ∧ ext dm.es = some cap ∧
        ∃ mR, region dm.es cap mR ∧ q ∈ mR) := by
  unfold LkDecodeExprMapData.mem at hD
  have h24 : ∀ {a b c : BitVec 64} {m24 : Mem 64}, lkExprMapMem p a b c m24 → region p 24 m24 := by
    intro a b c m24 h; unfold lkExprMapMem at h
    have h0 := sep_mono (P := cell64 p a) (fun _ hx => cell_to_region (b := 8) hx) (by fperm h)
    have h1 := sep_mono (P := cell64 (p + 8#64) b) (fun _ hx => cell_to_region (b :=
      8) hx) (by fperm h0)
    have h2 := sep_mono (P := cell64 (p + 16#64) c) (fun _ hx => cell_to_region (b :=
      8) hx) (by fperm h1)
    have m16 := dl_reg_join (a := p) (n1 := 8) (n2 := 8) (by decide) (by fperm h2)
    have m24' := dl_reg_join (a := p) (n1 := 16) (n2 := 8) (by decide)
      (by rw [← sep_emp (p := region (p + 16#64) 8)]; fperm m16)
    rwa [sep_emp] at m24'
  by_cases hes : dm.es = 0#64
  · rw [ite_eq_left hes] at hD
    have hEqEmp : Eq (∅ : Mem 64) = emp :=
      funext fun mx => propext ⟨fun h => emp_iff.mpr h.symm, fun h => (emp_iff.mp h).symm⟩
    exact ⟨mX, ∅, h24 hD.2.2, by rw [hEqEmp, sep_emp],
      fun _ hq => absurd hq ExtHashMap.not_mem_empty⟩
  · rw [ite_eq_right hes] at hD
    cases ht : dm.tokEs with
    | none => rw [ht] at hD; exact False.elim hD
    | some cap =>
      rw [ht] at hD; obtain ⟨hsl, hfit24, hraw, hsp⟩ := hD
      obtain ⟨m24, mS, hu, hd, hm24, hmS⟩ := sep_iff.mp (by fperm hsp :
        (lkExprMapMem p dm.es dm.cap dm.len ⋆ _) mX)
      refine ⟨m24, mS, h24 hm24, sep_iff.mpr ⟨m24, mS, hu, hd, rfl, rfl⟩,
        fun q hq => ⟨hes, cap, rfl, hraw.1, mS, ?_, hq⟩⟩
      have hSlotsReg : ∀ (base : BitVec 64) (xs : List LkExprMapSlot) (m1 : Mem 64),
          xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs m1 →
            region base (xs.length * 24) m1 := by
        intro base xs; induction xs generalizing base with
        | nil => intro m1 _ h; simpa [lkExprMapSlotsMem, region_zero] using h
        | cons s tl ih =>
          intro m1 hfit h; simp only [List.length_cons] at hfit ⊢
          unfold lkExprMapSlotsMem at h
          have hs24 : ∀ {m0 : Mem 64}, s.atPtr base m0 → region base 24 m0 := fun h0 => by
            unfold LkExprMapSlot.atPtr at h0
            have a0 := sep_mono (P := cell64 base s.key) (fun _ hx => cell_to_region (b :=
              8) hx) (by fperm h0)
            have a1 := sep_mono (P := cell64 (base + 8#64) s.val) (fun _ hx => cell_to_region (b :=
              8) hx) (by fperm a0)
            have a2 := sep_mono (P := cell (t := i32) (base + 16#64) s.kh) (fun _ hx =>
              cell_to_region (b := 4) hx) (by fperm a1)
            have a3 := sep_mono (P := cell (t := i32) (base + 20#64) s.st) (fun _ hx =>
              cell_to_region (b := 4) hx) (by fperm a2)
            have m16 := dl_reg_join (a := base) (n1 := 8) (n2 := 8) (by decide) (by fperm a3)
            have m20 := dl_reg_join (a := base) (n1 := 16) (n2 := 4) (by decide) (by fperm m16)
            have m24' := dl_reg_join (a := base) (n1 := 20) (n2 := 4) (by decide)
              (by rw [← sep_emp (p := region (base + 20#64) 4)]; fperm m20)
            rwa [sep_emp] at m24'
          have h1 := sep_mono (fun _ h0 => hs24 h0) h
          have h2 := sep_mono_r (fun _ htl => ih (base + 24#64) _ (by omega) htl) h1
          rwa [← region_merge_eq (by omega : 24 + tl.length * 24 = (tl.length + 1) * 24) hfit]
      have h1 := sep_mono (fun _ h0 => hSlotsReg dm.es dm.slots _ (by omega) h0) hmS
      rw [hsl] at h1; dsimp only [lkDecodeModel, lkDecodeRawSlack] at h1
      rwa [region_merge_eq (n := cap) (by have := hraw.2.2.1; omega)
        (by have := hraw.2.2.2.2; omega)] at h1

private theorem dl_exprPset_to_reg24 {H : LkHeapMap} {ext : AllocMap}
    {dp : LkDecodeExprPsetData} {p : BitVec 64} {mX : Mem 64}
    (hD : dp.mem (H, ext) p mX) :
    ∃ m24 mS, region p 24 m24 ∧ (Eq m24 ⋆ Eq mS) mX ∧
      (∀ q, q ∈ mS → dp.es ≠ 0#64 ∧ ∃ cap, dp.tokEs = some cap ∧ ext dp.es = some cap ∧
        ∃ mR, region dp.es cap mR ∧ q ∈ mR) := by
  unfold LkDecodeExprPsetData.mem at hD
  have h24 : ∀ {a b c : BitVec 64} {m24 : Mem 64}, lkExprPsetMem p a b c m24 → region p 24 m24 := by
    intro a b c m24 h; unfold lkExprPsetMem at h
    have h0 := sep_mono (P := cell64 p a) (fun _ hx => cell_to_region (b := 8) hx) (by fperm h)
    have h1 := sep_mono (P := cell64 (p + 8#64) b) (fun _ hx => cell_to_region (b :=
      8) hx) (by fperm h0)
    have h2 := sep_mono (P := cell64 (p + 16#64) c) (fun _ hx => cell_to_region (b :=
      8) hx) (by fperm h1)
    have m16 := dl_reg_join (a := p) (n1 := 8) (n2 := 8) (by decide) (by fperm h2)
    have m24' := dl_reg_join (a := p) (n1 := 16) (n2 := 8) (by decide)
      (by rw [← sep_emp (p := region (p + 16#64) 8)]; fperm m16)
    rwa [sep_emp] at m24'
  by_cases hes : dp.es = 0#64
  · rw [ite_eq_left hes] at hD
    have hEqEmp : Eq (∅ : Mem 64) = emp :=
      funext fun mx => propext ⟨fun h => emp_iff.mpr h.symm, fun h => (emp_iff.mp h).symm⟩
    exact ⟨mX, ∅, h24 hD.2.2, by rw [hEqEmp, sep_emp],
      fun _ hq => absurd hq ExtHashMap.not_mem_empty⟩
  · rw [ite_eq_right hes] at hD
    cases ht : dp.tokEs with
    | none => rw [ht] at hD; exact False.elim hD
    | some cap =>
      rw [ht] at hD; obtain ⟨hsl, hfit32, hraw, hsp⟩ := hD
      obtain ⟨m24, mS, hu, hd, hm24, hmS⟩ := sep_iff.mp (by fperm hsp :
        (lkExprPsetMem p dp.es dp.cap dp.len ⋆ _) mX)
      refine ⟨m24, mS, h24 hm24, sep_iff.mpr ⟨m24, mS, hu, hd, rfl, rfl⟩,
        fun q hq => ⟨hes, cap, rfl, hraw.1, mS, ?_, hq⟩⟩
      have hSlotsReg : ∀ (base : BitVec 64) (xs : List LkExprPsetSlot) (m1 : Mem 64),
          xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs m1 →
            region base (xs.length * 32) m1 := by
        intro base xs; induction xs generalizing base with
        | nil => intro m1 _ h; simpa [lkExprPsetSlotsMem, region_zero] using h
        | cons s tl ih =>
          intro m1 hfit h; simp only [List.length_cons] at hfit ⊢
          unfold lkExprPsetSlotsMem at h
          have hs32 : ∀ {m0 : Mem 64}, s.atPtr base m0 → region base 32 m0 := fun h0 => by
            unfold LkExprPsetSlot.atPtr at h0
            have a0 := sep_mono (P := cell64 base s.a) (fun _ hx => cell_to_region (b :=
              8) hx) (by fperm h0)
            have a1 := sep_mono (P := cell64 (base + 8#64) s.b) (fun _ hx => cell_to_region (b :=
              8) hx) (by fperm a0)
            have a2 := sep_mono (P := cell (t := i32) (base + 16#64) s.ha) (fun _ hx =>
              cell_to_region (b := 4) hx) (by fperm a1)
            have a3 := sep_mono (P := cell (t := i32) (base + 20#64) s.hb) (fun _ hx =>
              cell_to_region (b := 4) hx) (by fperm a2)
            have a4 := sep_mono (P := cell64 (base + 24#64) s.st) (fun _ hx => cell_to_region (b :=
              8) hx) (by fperm a3)
            have m16 := dl_reg_join (a := base) (n1 := 8) (n2 := 8) (by decide) (by fperm a4)
            have m20 := dl_reg_join (a := base) (n1 := 16) (n2 := 4) (by decide) (by fperm m16)
            have m24' := dl_reg_join (a := base) (n1 := 20) (n2 := 4) (by decide) (by fperm m20)
            have m32 := dl_reg_join (a := base) (n1 := 24) (n2 := 8) (by decide)
              (by rw [← sep_emp (p := region (base + 24#64) 8)]; fperm m24')
            rwa [sep_emp] at m32
          have h1 := sep_mono (fun _ h0 => hs32 h0) h
          have h2 := sep_mono_r (fun _ htl => ih (base + 32#64) _ (by omega) htl) h1
          rwa [← region_merge_eq (by omega : 32 + tl.length * 32 = (tl.length + 1) * 32) hfit]
      have h1 := sep_mono (fun _ h0 => hSlotsReg dp.es dp.slots _ (by omega) h0) hmS
      rw [hsl] at h1; dsimp only [lkDecodeModel, lkDecodeRawSlack] at h1
      rwa [region_merge_eq (n := cap) (by have := hraw.2.2.1; omega)
        (by have := hraw.2.2.2.2; omega)] at h1

private theorem dl_mvTc_to_reg216 {rt blk mvEnv : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {mvTc : LkDecodeTcStateData} {mMv : Mem 64}
    (hmMv : mvTc.mem (H, ext) blk rt 0#64 mvEnv mMv) :
    ∃ s0 s1 s2 s3 s4 s5 s6 : Mem 64,
      (region blk 216 ⋆ Eq s0 ⋆ Eq s1 ⋆ Eq s2 ⋆ Eq s3 ⋆ Eq s4 ⋆ Eq s5 ⋆ Eq s6) mMv ∧
      (∀ q, q ∈ s0 → mvTc.c0.es ≠ 0#64 ∧ ∃ cap, mvTc.c0.tokEs = some cap ∧
        ext mvTc.c0.es = some cap ∧
        ∃ mR, region mvTc.c0.es cap mR ∧ q ∈ mR) ∧
      (∀ q, q ∈ s1 → mvTc.c1.es ≠ 0#64 ∧ ∃ cap, mvTc.c1.tokEs = some cap ∧
        ext mvTc.c1.es = some cap ∧
        ∃ mR, region mvTc.c1.es cap mR ∧ q ∈ mR) ∧
      (∀ q, q ∈ s2 → mvTc.c2.es ≠ 0#64 ∧ ∃ cap, mvTc.c2.tokEs = some cap ∧
        ext mvTc.c2.es = some cap ∧
        ∃ mR, region mvTc.c2.es cap mR ∧ q ∈ mR) ∧
      (∀ q, q ∈ s3 → mvTc.c3.es ≠ 0#64 ∧ ∃ cap, mvTc.c3.tokEs = some cap ∧
        ext mvTc.c3.es = some cap ∧
        ∃ mR, region mvTc.c3.es cap mR ∧ q ∈ mR) ∧
      (∀ q, q ∈ s4 → mvTc.c4.es ≠ 0#64 ∧ ∃ cap, mvTc.c4.tokEs = some cap ∧
        ext mvTc.c4.es = some cap ∧
        ∃ mR, region mvTc.c4.es cap mR ∧ q ∈ mR) ∧
      (∀ q, q ∈ s5 → mvTc.s0.es ≠ 0#64 ∧ ∃ cap, mvTc.s0.tokEs = some cap ∧
        ext mvTc.s0.es = some cap ∧
        ∃ mR, region mvTc.s0.es cap mR ∧ q ∈ mR) ∧
      (∀ q, q ∈ s6 → mvTc.s1.es ≠ 0#64 ∧ ∃ cap, mvTc.s1.tokEs = some cap ∧
        ext mvTc.s1.es = some cap ∧
        ∃ mR, region mvTc.s1.es cap mR ∧ q ∈ mR) ∧
      (∀ p cp, v2TcCacheBufs mvTc p = some cp → ext p = some cp) := by
  unfold LkDecodeTcStateData.mem at hmMv
  obtain ⟨mc0, mR0, huc0, hdc0, hmc0, hmR0⟩ := sep_iff.mp (by fperm hmMv : (mvTc.c0.mem (H,
    ext) (blk + 40#64) ⋆ _) mMv)
  obtain ⟨mc1, mR1, huc1, hdc1, hmc1, hmR1⟩ := sep_iff.mp (by fperm hmR0 : (mvTc.c1.mem (H,
    ext) (blk + 64#64) ⋆ _) mR0)
  obtain ⟨mc2, mR2, huc2, hdc2, hmc2, hmR2⟩ := sep_iff.mp (by fperm hmR1 : (mvTc.c2.mem (H,
    ext) (blk + 88#64) ⋆ _) mR1)
  obtain ⟨mc3, mR3, huc3, hdc3, hmc3, hmR3⟩ := sep_iff.mp (by fperm hmR2 : (mvTc.c3.mem (H,
    ext) (blk + 112#64) ⋆ _) mR2)
  obtain ⟨mc4, mR4, huc4, hdc4, hmc4, hmR4⟩ := sep_iff.mp (by fperm hmR3 : (mvTc.c4.mem (H,
    ext) (blk + 136#64) ⋆ _) mR3)
  obtain ⟨ms0, mR5, hus0, hds0, hms0, hmR5⟩ := sep_iff.mp (by fperm hmR4 : (mvTc.s0.mem (H,
    ext) (blk + 160#64) ⋆ _) mR4)
  obtain ⟨ms1, mHdr, hus1, hds1, hms1, hmHdr⟩ := sep_iff.mp (by fperm hmR5 : (mvTc.s1.mem (H,
    ext) (blk + 184#64) ⋆ _) mR5)
  have hMapExt : ∀ {dm : LkDecodeExprMapData} {p : BitVec 64} {mx : Mem 64},
      dm.mem (H, ext) p mx → dm.es ≠ 0#64 → ∀ c, dm.tokEs = some c → ext dm.es = some c := by
    intro dm p mx hD hne c ht; unfold LkDecodeExprMapData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hPsetExt : ∀ {dp : LkDecodeExprPsetData} {p : BitVec 64} {mx : Mem 64},
      dp.mem (H, ext) p mx → dp.es ≠ 0#64 → ∀ c, dp.tokEs = some c → ext dp.es = some c := by
    intro dp p mx hD hne c ht; unfold LkDecodeExprPsetData.mem at hD
    rw [ite_eq_right hne, ht] at hD; exact hD.2.2.1.1
  have hSub : ∀ p cp, v2TcCacheBufs mvTc p = some cp → ext p = some cp := by
    intro p cp hp; unfold v2TcCacheBufs at hp
    have hStep : ∀ (am : AllocMap) (x : BitVec 64) (tok : Option Nat),
        (∀ y cy, am y = some cy → ext y = some cy) →
        (x ≠ 0#64 → ∀ cx, tok = some cx → ext x = some cx) →
        ∀ y cy, (if x = 0#64 then am else
          match tok with
          | some v => AllocMap.insert am x v
          | none => am)
          y = some cy → ext y = some cy := fun am x tok hA hX y cy hy => by
      by_cases hx : x = 0#64
      · rw [ite_eq_left hx] at hy; exact hA y cy hy
      · rw [ite_eq_right hx] at hy; cases ht : tok with
        | none => rw [ht] at hy; exact hA y cy hy
        | some vx =>
          rw [ht] at hy; dsimp only at hy
          by_cases hyx : y = x
          · subst hyx; rw [AllocMap.insert_self] at hy; cases hy; exact hX hx cy ht
          · rw [AllocMap.insert_ne _ hyx] at hy; exact hA y cy hy
    exact hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _ (hStep _ _ _
      (hStep _ _ _ (fun _ _ h => by simp [AllocMap.empty] at h)
        (hMapExt hmc0)) (hMapExt hmc1)) (hMapExt hmc2)) (hMapExt hmc3))
      (hMapExt hmc4)) (hPsetExt hms0)) (hPsetExt hms1) p cp hp
  obtain ⟨r0, s0, hr0, hs0, hq0⟩ := dl_exprMap_to_reg24 hmc0
  obtain ⟨r1, s1, hr1, hs1, hq1⟩ := dl_exprMap_to_reg24 hmc1
  obtain ⟨r2, s2, hr2, hs2, hq2⟩ := dl_exprMap_to_reg24 hmc2
  obtain ⟨r3, s3, hr3, hs3, hq3⟩ := dl_exprMap_to_reg24 hmc3
  obtain ⟨r4, s4, hr4, hs4, hq4⟩ := dl_exprMap_to_reg24 hmc4
  obtain ⟨r5, s5, hr5, hs5, hq5⟩ := dl_exprPset_to_reg24 hms0
  obtain ⟨r6, s6, hr6, hs6, hq6⟩ := dl_exprPset_to_reg24 hms1
  refine ⟨s0, s1, s2, s3, s4, s5, s6, ?_, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hSub⟩
  have hPack := sep_iff.mpr ⟨mc0, mR0, huc0, hdc0, hs0,
    sep_iff.mpr ⟨mc1, mR1, huc1, hdc1, hs1,
      sep_iff.mpr ⟨mc2, mR2, huc2, hdc2, hs2,
        sep_iff.mpr ⟨mc3, mR3, huc3, hdc3, hs3,
          sep_iff.mpr ⟨mc4, mR4, huc4, hdc4, hs4,
            sep_iff.mpr ⟨ms0, mR5, hus0, hds0, hs5,
              sep_iff.mpr ⟨ms1, mHdr, hus1, hds1, hs6, hmHdr⟩⟩⟩⟩⟩⟩⟩
  have hA : (cell64 blk rt ⋆ cell64 (blk + 8#64) 0#64 ⋆ cell64 (blk + 16#64) mvEnv ⋆
      lkNameGenMem (blk + 24#64) mvTc.ngPfx mvTc.ngIdx ⋆
      region (blk + 40#64) 24 ⋆ region (blk + 64#64) 24 ⋆ region (blk + 88#64) 24 ⋆
      region (blk + 112#64) 24 ⋆ region (blk + 136#64) 24 ⋆ region (blk + 160#64) 24 ⋆
      region (blk + 184#64) 24 ⋆ cell64 (blk + 208#64) mvTc.envVer ⋆
      (Eq s0 ⋆ Eq s1 ⋆ Eq s2 ⋆ Eq s3 ⋆ Eq s4 ⋆ Eq s5 ⋆ Eq s6)) mMv := by
    have p0 := sep_mono (P := Eq r0) (fun _ h => h ▸ hr0) (by fperm hPack)
    have p1 := sep_mono (P := Eq r1) (fun _ h => h ▸ hr1) (by fperm p0)
    have p2 := sep_mono (P := Eq r2) (fun _ h => h ▸ hr2) (by fperm p1)
    have p3 := sep_mono (P := Eq r3) (fun _ h => h ▸ hr3) (by fperm p2)
    have p4 := sep_mono (P := Eq r4) (fun _ h => h ▸ hr4) (by fperm p3)
    have p5 := sep_mono (P := Eq r5) (fun _ h => h ▸ hr5) (by fperm p4)
    have p6 := sep_mono (P := Eq r6) (fun _ h => h ▸ hr6) (by fperm p5)
    fperm p6
  unfold lkNameGenMem at hA
  rw [show blk + 24#64 + 8#64 = blk + 32#64 by bv_omega] at hA
  have hC8 : ∀ {a v : BitVec 64} {mx : Mem 64}, cell64 a v mx → region a 8 mx :=
    fun h => cell_to_region (b := 8) h
  have b0 := sep_mono (P := cell64 blk rt) (fun _ h => hC8 h) (by fperm hA)
  have b1 := sep_mono (P := cell64 (blk + 8#64) 0#64) (fun _ h => hC8 h) (by fperm b0)
  have b2 := sep_mono (P := cell64 (blk + 16#64) mvEnv) (fun _ h => hC8 h) (by fperm b1)
  have b3 := sep_mono (P := cell64 (blk + 24#64) mvTc.ngPfx) (fun _ h => hC8 h) (by fperm b2)
  have b4 := sep_mono (P := cell64 (blk + 32#64) mvTc.ngIdx) (fun _ h => hC8 h) (by fperm b3)
  have b5 := sep_mono (P := cell64 (blk + 208#64) mvTc.envVer) (fun _ h => hC8 h) (by fperm b4)
  have m16 := dl_reg_join (a := blk) (n1 := 8) (n2 := 8) (by decide) (by fperm b5)
  have m24 := dl_reg_join (a := blk) (n1 := 16) (n2 := 8) (by decide) (by fperm m16)
  have m32 := dl_reg_join (a := blk) (n1 := 24) (n2 := 8) (by decide) (by fperm m24)
  have m40 := dl_reg_join (a := blk) (n1 := 32) (n2 := 8) (by decide) (by fperm m32)
  have m64 := dl_reg_join (a := blk) (n1 := 40) (n2 := 24) (by decide) (by fperm m40)
  have m88 := dl_reg_join (a := blk) (n1 := 64) (n2 := 24) (by decide) (by fperm m64)
  have m112 := dl_reg_join (a := blk) (n1 := 88) (n2 := 24) (by decide) (by fperm m88)
  have m136 := dl_reg_join (a := blk) (n1 := 112) (n2 := 24) (by decide) (by fperm m112)
  have m160 := dl_reg_join (a := blk) (n1 := 136) (n2 := 24) (by decide) (by fperm m136)
  have m184 := dl_reg_join (a := blk) (n1 := 160) (n2 := 24) (by decide) (by fperm m160)
  have m208 := dl_reg_join (a := blk) (n1 := 184) (n2 := 24) (by decide) (by fperm m184)
  have m216 := dl_reg_join (a := blk) (n1 := 208) (n2 := 8) (by decide) (by fperm m208)
  fperm m216

public theorem dl_mvBlk_ext_partition
    {rt blk pCb pExec nbTbl pins np rsl ev csH : BitVec 64}
    {blkCap pinCap : Nat} {pes : List PinEntryTuple}
    {mOut : Mem 64} {H : LkHeapMap} {ext : AllocMap}
    {mvEnv : BitVec 64} {mvTc : LkDecodeTcStateData}
    {hits misses rej : BitVec 64} {t0 t1 : BitVec 32}
    {t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64}
    {nb0 nb1 nb2 nb3 nb4 nb5 nb6 nbMrd nbFl nbRsv : BitVec 64}
    {R : Mem 64 → Prop} {mH m : Mem 64}
    (h632 : 632 ≤ blkCap) (hFitB : blk.toNat + blkCap < 2 ^ 64)
    (hBlkE : ext blk = some blkCap)
    (hNpLe : np.toNat ≤ 256) (hPesL : pes.length = np.toNat)
    (hPin32 : np.toNat * 32 ≤ pinCap) (hFitP : pins.toNat + pinCap < 2 ^ 64)
    (hPinE : ext pins = some pinCap)
    (hmAll : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ Eq mH ⋆ R) m)
    (hmH : (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64 (blk + 448#64) (blk + 624#64)
        0#64 0#64 0#64 nbMrd nbFl nbRsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) [csH] ⋆
      region (blk + 632#64) (blkCap - 632) ⋆
      univPinArrayMem pins pes ⋆
      region (pins + BitVec.ofNat 64 (np.toNat * 32)) (pinCap - np.toNat * 32) ⋆
      Eq mOut) mH) :
    ∀ q c, ext q = some c → q ∈ mH →
      q = blk ∨ q = pins ∨ v2TcCacheBufs mvTc q = some c ∨ q ∈ mOut := by
  obtain ⟨mMv, mRest0, hu0, hd0, hmMv, hmRest0⟩ := sep_iff.mp (by fperm hmH :
    (mvTc.mem (H, ext) blk rt 0#64 mvEnv ⋆ _) mH)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hm216, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hSub⟩ :=
    dl_mvTc_to_reg216 hmMv
  -- Now convert the rest of `blk` (`216..632` + `blkCap - 632`) to `region blk blkCap`,
  -- and `univPinArrayMem + slack` to `region pins pinCap`!
  have hmFull : (region blk blkCap ⋆ (region pins pinCap ⋆
      (Eq s0 ⋆ (Eq s1 ⋆ (Eq s2 ⋆ (Eq s3 ⋆ (Eq s4 ⋆ (Eq s5 ⋆ (Eq s6 ⋆ Eq mOut))))))))) mH := by
    have h0 := sep_iff.mpr ⟨mMv, mRest0, hu0, hd0, hm216, hmRest0⟩
    have hMid := sep_mono
      (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          0#64 0#64 0#64 csH pExec u8 u9 u10 u11 u12)
      (fun _ hm => by
        simpa [sep_emp] using UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184
          (R := emp) (by rwa [sep_emp])) (by fperm h0)
    have hHk := sep_mono
      (P := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej)
      (fun _ hm => by
        simpa [sep_emp] using UnivArenaDriverWpModeV.lkAccelHooksMem_to_region48
          (R := emp) (by rwa [sep_emp])) (by fperm hMid)
    have hArrReg : ∀ (p : BitVec 64) (xs : List (BitVec 64)) (m1 : Mem 64),
        xs.length * 8 ≤ 2 ^ 64 → array64 p xs m1 → region p (xs.length * 8) m1 :=
          fun p xs m1 hfit ha => by
      have := sf_array64_to_region (base := p) (vs := xs) hfit (R :=
        emp) (by rw [sep_emp]; exact ha)
      rwa [sep_emp] at this
    have hNbTr := sep_mono (P := lkSfNativeBinTrigMem (blk + 448#64) nb0 nb1 nb2 nb3 nb4 nb5 nb6)
      (fun m1 hm => hArrReg (blk + 448#64) [nb0, nb1, nb2, nb3, nb4, nb5, nb6] m1 (by simp)
        (by unfold lkSfNativeBinTrigMem at hm
            simp only [array64, sep_emp, BitVec.add_assoc] at hm ⊢
            framecalc using hm)) (by fperm hHk)
    have hNbCtx := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl 1#64
        (blk + 448#64) (blk + 624#64) 0#64 0#64 0#64 nbMrd nbFl nbRsv)
      (fun m1 hm => hArrReg (blk + 504#64) [blk, pins, np, nbTbl, 1#64, blk + 448#64, blk + 624#64,
        0#64, 0#64, 0#64, nbMrd, nbFl, nbRsv] m1 (by simp)
        (by unfold lkSfNativeBinCtxMem at hm
            simp only [array64, sep_emp, BitVec.add_assoc] at hm ⊢
            framecalc using hm)) (by fperm hNbTr)
    have hActx := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
      (fun m1 hm => hArrReg (blk + 608#64) [blk + 296#64, blk + 504#64] m1 (by simp)
        (by unfold lkSfV2AccelCtxMem at hm
            simp only [array64, sep_emp, BitVec.add_assoc] at hm ⊢
            framecalc using hm)) (by fperm hNbCtx)
    have hSh := sep_mono (P := array64 (blk + 624#64) [csH])
      (fun m1 hm => hArrReg (blk + 624#64) [csH] m1 (by simp) hm) (by fperm hActx)
    have hPins := sep_mono (P := univPinArrayMem pins pes)
      (fun _ hm => by
        have := univPinArrayMem_to_region (base := pins) (xs := pes) (by omega)
          (R := emp) (by rw [sep_emp]; exact hm)
        rw [hPesL, sep_emp] at this; exact this) (by fperm hSh)
    have m400 := dl_reg_join (a := blk) (n1 := 216) (n2 := 184) (by decide) (by fperm hPins)
    have m448 := dl_reg_join (a := blk) (n1 := 400) (n2 := 48) (by decide) (by fperm m400)
    have m504 := dl_reg_join (a := blk) (n1 := 448) (n2 := 56) (by decide) (by fperm m448)
    have m608 := dl_reg_join (a := blk) (n1 := 504) (n2 := 104) (by decide) (by fperm m504)
    have m624 := dl_reg_join (a := blk) (n1 := 608) (n2 := 16) (by decide) (by fperm m608)
    have m632 := dl_reg_join (a := blk) (n1 := 624) (n2 := 8) (by decide) (by fperm m624)
    have mBlk := dl_reg_join (a := blk) (n1 := 632) (n2 := blkCap - 632) (by omega) (by fperm m632)
    rw [show 632 + (blkCap - 632) = blkCap by omega] at mBlk
    have mPin := dl_reg_join (a := pins) (n1 := np.toNat * 32) (n2 := pinCap - np.toNat * 32)
      (by omega) (by fperm mBlk)
    rw [show np.toNat * 32 + (pinCap - np.toNat * 32) = pinCap by omega] at mPin
    fperm mPin
  -- Now walk `q ∈ mH`!
  intro q c hq hqIn
  have hInOr : ∀ {P Q : Mem 64 → Prop} {m1 : Mem 64}, (P ⋆ Q) m1 → q ∈ m1 →
      (∃ a, P a ∧ q ∈ a) ∨ (∃ b, Q b ∧ q ∈ b) := fun {P Q m1} h hq1 => by
    obtain ⟨a, b, hu, _, ha, hb⟩ := sep_iff.mp h
    rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hq1
    exact hq1.imp (fun h1 => ⟨a, ha, h1⟩) (fun h2 => ⟨b, hb, h2⟩)
  -- Helper: if `q` is inside cache buffer `es_i` (live at `ext es_i = some cap`), then `q = es_i`
  -- and `v2TcCacheBufs mvTc q = some c`!
  have hmAll' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ (Eq mH ⋆ R)) m := by fperm hmAll
  have hBufOf : ∀ (es : BitVec 64) (tok : Option Nat) (cap : Nat) (hNe : es ≠ 0#64)
      (hTok : tok = some cap) (hExt : ext es = some cap) (mR : Mem 64),
      region es cap mR → q ∈ mR →
      (∀ (q' : BitVec 64), q' = es → v2TcCacheBufs mvTc q' = some cap) →
      v2TcCacheBufs mvTc q = some c := fun es _ cap _ _ hExt mR hmR hqR hV2 => by
    obtain ⟨rfl, rfl⟩ := dl_live_in_region_eq hmAll' hExt hq ⟨mR, hmR, hqR⟩
    exact hV2 q rfl
  -- Note: `v2TcCacheBufs mvTc q` equals `ext q` whenever `q` is one of the 7 non-null `mvTc.*.es`!
  have hV2Eq : ∀ {es : BitVec 64} {cap : Nat},
      (es = mvTc.c0.es ∧ mvTc.c0.tokEs = some cap ∨
       es = mvTc.c1.es ∧ mvTc.c1.tokEs = some cap ∨
       es = mvTc.c2.es ∧ mvTc.c2.tokEs = some cap ∨
       es = mvTc.c3.es ∧ mvTc.c3.tokEs = some cap ∨
       es = mvTc.c4.es ∧ mvTc.c4.tokEs = some cap ∨
       es = mvTc.s0.es ∧ mvTc.s0.tokEs = some cap ∨
       es = mvTc.s1.es ∧ mvTc.s1.tokEs = some cap) →
      es ≠ 0#64 → ext es = some cap → v2TcCacheBufs mvTc es = some cap := by
    intro es cap hC hNe hExt
    have hSome : ∃ cp, v2TcCacheBufs mvTc es = some cp := by
      have hIn : ∀ (x : BitVec 64) (tok : Option Nat) (am : AllocMap),
          x ≠ 0#64 → tok = some cap →
          ∃ cp, (if x = 0#64 then am else
            match tok with
            | some v => AllocMap.insert am x v
            | none => am)
            x = some cp := fun x tok am hx ht => by
        rw [ite_eq_right hx, ht]; exact ⟨cap, AllocMap.insert_self _ _ _⟩
      have hLift : ∀ (x : BitVec 64) (tok : Option Nat) (am : AllocMap),
          (∃ cp, am es = some cp) →
          ∃ cp, (if x = 0#64 then am else
            match tok with
            | some v => AllocMap.insert am x v
            | none => am)
            es = some cp := fun x tok am ⟨cp, hcp⟩ => by
        by_cases hx : x = 0#64
        · rw [ite_eq_left hx]; exact ⟨cp, hcp⟩
        · rw [ite_eq_right hx]; cases tok with
          | none => exact ⟨cp, hcp⟩
          | some vx =>
            dsimp only
            by_cases hesx : es = x
            · subst hesx; exact ⟨vx, AllocMap.insert_self _ _ _⟩
            · exact ⟨cp, by rw [AllocMap.insert_ne _ hesx]; exact hcp⟩
      unfold v2TcCacheBufs
      rcases hC with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl,
        ht⟩
      · exact hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hLift _ _ _
          (hIn _ _ _ hNe ht))))))
      · exact hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hIn _ _ _ hNe ht)))))
      · exact hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hIn _ _ _ hNe ht))))
      · exact hLift _ _ _ (hLift _ _ _ (hLift _ _ _ (hIn _ _ _ hNe ht)))
      · exact hLift _ _ _ (hLift _ _ _ (hIn _ _ _ hNe ht))
      · exact hLift _ _ _ (hIn _ _ _ hNe ht)
      · exact hIn _ _ _ hNe ht
    obtain ⟨cp, hcp⟩ := hSome
    have hEq := Option.some.inj ((hSub es cp hcp).symm.trans hExt)
    exact hEq ▸ hcp
  rcases hInOr hmFull hqIn with ⟨mB, hmB, hqB⟩ | ⟨m1, hm1, hq1'⟩
  · exact Or.inl (dl_live_in_region_eq hmAll' hBlkE hq ⟨mB, hmB, hqB⟩).1
  rcases hInOr hm1 hq1' with ⟨mP, hmP, hqP⟩ | ⟨m2, hm2, hq2'⟩
  · exact Or.inr (Or.inl (dl_live_in_region_eq hmAll' hPinE hq ⟨mP, hmP, hqP⟩).1)
  rcases hInOr hm2 hq2' with ⟨_, rfl, hqs⟩ | ⟨m3, hm3, hq3'⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq0 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inl ⟨rfl, hTok⟩) hNe hExt)))
  rcases hInOr hm3 hq3' with ⟨_, rfl, hqs⟩ | ⟨m4, hm4, hq4'⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq1 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inr (Or.inl ⟨rfl, hTok⟩)) hNe hExt)))
  rcases hInOr hm4 hq4' with ⟨_, rfl, hqs⟩ | ⟨m5, hm5, hq5'⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq2 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inr (Or.inr (Or.inl ⟨rfl, hTok⟩))) hNe hExt)))
  rcases hInOr hm5 hq5' with ⟨_, rfl, hqs⟩ | ⟨m6, hm6, hq6'⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq3 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hTok⟩)))) hNe hExt)))
  rcases hInOr hm6 hq6' with ⟨_, rfl, hqs⟩ | ⟨m7, hm7, hq7'⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq4 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hTok⟩))))) hNe hExt)))
  rcases hInOr hm7 hq7' with ⟨_, rfl, hqs⟩ | ⟨m8, hm8, hq8'⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq5 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        hTok⟩)))))) hNe hExt)))
  rcases hInOr hm8 hq8' with ⟨_, rfl, hqs⟩ | ⟨_, rfl, hqO⟩
  · obtain ⟨hNe, cap, hTok, hExt, mR, hmR, hqR⟩ := hq6 q hqs
    exact Or.inr (Or.inr (Or.inl (hBufOf _ _ cap hNe hTok hExt mR hmR hqR
      fun _ hEq => hEq ▸ hV2Eq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
        hTok⟩)))))) hNe hExt)))
  · exact Or.inr (Or.inr (Or.inr hqO))

@[expose] public def dl_envPin (ed : LkDecodeEnvData) (envRaw : BitVec 64) (mE : Mem 64) : Prop :=
  ∃ qi' upGen', (qi' &&& 1#32) = (ed.qi &&& 1#32) ∧
    (if ed.es = 0#64 then
       lkEnvFullMem envRaw 0#64 ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' mE
     else
       (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs qi' ed.tl ed.ver 0#64 upGen' ⋆
        lkEnvSlots ed.es ed.slots) mE)

public theorem dl_envPin_closed (ed : LkDecodeEnvData) (envRaw : BitVec 64) :
    ∀ mA mB, dl_envPin ed envRaw mA →
      UnivV2LoopAlignDriverRoPin.v2EnvCacheMut envRaw mA mB → dl_envPin ed envRaw mB := by
  intro mA mB ⟨qi1, up1, hb1, hmA⟩ hMut
  unfold dl_envPin
  by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hmA
    obtain ⟨qi2, up2, hb2, hmB⟩ := hMut (by unfold lkEnvFullMem lkEnvStructMem at hmA; fperm hmA :
      (cell (t := i32) (envRaw + 32#64) qi1 ⋆ cell64 (envRaw + 56#64) up1 ⋆ _) mA)
    refine ⟨qi2, up2, hb2.trans hb1, ?_⟩
    rw [ite_eq_left hes]; unfold lkEnvFullMem lkEnvStructMem; fperm hmB
  · rw [ite_eq_right hes] at hmA
    obtain ⟨qi2, up2, hb2, hmB⟩ := hMut (by unfold lkEnvFullMem lkEnvStructMem at hmA; fperm hmA :
      (cell (t := i32) (envRaw + 32#64) qi1 ⋆ cell64 (envRaw + 56#64) up1 ⋆ _) mA)
    refine ⟨qi2, up2, hb2.trans hb1, ?_⟩
    rw [ite_eq_right hes]; unfold lkEnvFullMem lkEnvStructMem; fperm hmB

public theorem dl_ed_split_pin {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {rest : Bag} {mEd : Mem 64}
    (hwfH : LkHeapWf H) (hEnv : v2AlignEnvInv (H, ext) envRaw ed) (hmEd : ed.mem (H,
      ext) envRaw mEd) :
    let edSlack : Mem 64 → Prop :=
      if ed.es = 0#64 then emp
      else match ed.tokEs with
           | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
           | none => fun _ => False
    ∃ (lkenv : LkEnv) (mEnv mSl : Mem 64),
      mEnv.union mSl = mEd ∧ mEnv.inter mSl = ∅ ∧
      lkEnvLiveMemVerCov H (bagAdd ed.bag rest) envRaw ed.ver lkenv mEnv ∧
      dl_envPin ed envRaw mEnv ∧ edSlack mSl ∧
      (∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
        rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64) ∧
      envRaw ∈ mEnv ∧ (ed.es ≠ 0#64 → ed.es ∈ mEnv) := by
  obtain ⟨lkenv, _, _, hSlotBack, hmCov⟩ :=
    sfSafeEnvInv_to_lkEnvLiveMemVerCov (rest := rest) hwfH hEnv.1 hmEd
  have hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64 := fun nm rv hf =>
    let ⟨s, hs, hst, hci⟩ := hSlotBack nm (.recInfo rv) hf; hEnv.2 s rv hs hst hci
  obtain ⟨mEnv, mSl, hu, hd, hmEnv, hmSl⟩ := sep_iff.mp hmCov
  have hPin : dl_envPin ed envRaw mEnv := by
    unfold dl_envPin
    unfold LkDecodeEnvData.mem at hmEd
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmEd hmSl
      have hSl0 := emp_iff.mp hmSl; subst hSl0
      have hu' : mEnv = mEd := ExtHashMap.ext_getElem? fun k => by
        rw [← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_empty]
        cases mEnv[k]? <;> rfl
      exact ⟨ed.qi, ed.upGen, rfl, by rw [ite_eq_left hes]; exact hu' ▸ hmEd.2.2⟩
    · rw [ite_eq_right hes] at hmEd hmSl
      cases ht : ed.tokEs with
      | none => rw [ht] at hmEd; exact False.elim hmEd
      | some c =>
        rw [ht] at hmEd hmSl
        obtain ⟨hsl, hraw, hsp⟩ := hmEd
        -- Show `mEnv` has `lkEnvFullMem ⋆ lkEnvSlots`: both `mEnv ∪ mSl = mEd` and `mBody ∪ mSl' =
        -- mEd`
        -- where `mSl` and `mSl'` are both `region (ed.es + cap*32) (c - cap*32)` -> same domain!
        obtain ⟨mBody, mSl', hu', hd', hBody, hSl'⟩ := sep_iff.mp (by fperm hsp :
          ((lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
            lkEnvSlots ed.es ed.slots) ⋆
           lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) c) mEd)
        have hdomSl : ∀ k, k ∈ mSl ↔ k ∈ mSl' := fun k =>
          (region_mem_iff hmSl k).trans (region_mem_iff hSl' k).symm
        have hEqBody : mEnv = mBody := by
          apply ExtHashMap.ext_getElem?; intro k
          by_cases hk : k ∈ mSl
          · have hk' : k ∈ mSl' := (hdomSl k).mp hk
            have h1 : k ∉ mEnv := fun h => by
              have hm : k ∈ mEnv.inter mSl := by
                rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hk⟩
              rw [hd] at hm; exact ExtHashMap.not_mem_empty hm
            have h2 : k ∉ mBody := fun h => by
              have hm : k ∈ mBody.inter mSl' := by
                rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hk'⟩
              rw [hd'] at hm; exact ExtHashMap.not_mem_empty hm
            rw [ExtHashMap.getElem?_eq_none h1, ExtHashMap.getElem?_eq_none h2]
          · have hk' : k ∉ mSl' := fun h => hk ((hdomSl k).mpr h)
            have h1 : mEd[k]? = mEnv[k]? := by
              rw [← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
                ExtHashMap.getElem?_eq_none hk]
              cases mEnv[k]? <;> rfl
            have h2 : mEd[k]? = mBody[k]? := by
              rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union,
                ExtHashMap.getElem?_eq_none hk']
              cases mBody[k]? <;> rfl
            exact h1.symm.trans h2
        exact ⟨ed.qi, ed.upGen, rfl, by rw [ite_eq_right hes]; exact hEqBody ▸ hBody⟩
  have hEnvIn : envRaw ∈ mEnv := by
    obtain ⟨qi1, up1, _, hmP⟩ := hPin
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmP; unfold lkEnvFullMem lkEnvStructMem at hmP
      exact sep_mem_of_left (by fperm hmP : (cell64 envRaw 0#64 ⋆ _) mEnv) fun _ hc =>
        dl_cell64_base hc
    · rw [ite_eq_right hes] at hmP; unfold lkEnvFullMem lkEnvStructMem at hmP
      exact sep_mem_of_left (by fperm hmP : (cell64 envRaw ed.es ⋆ _) mEnv) fun _ hc =>
        dl_cell64_base hc
  have hEsIn : ed.es ≠ 0#64 → ed.es ∈ mEnv := fun hes => by
    obtain ⟨qi1, up1, _, hmP⟩ := hPin; rw [ite_eq_right hes] at hmP
    have hCapPos := (hEnv.1.2.2 hes).1
    have hLen := (hEnv.1.2.2 hes).2.2.2.2.2.2.1
    cases hs : ed.slots with
    | nil => rw [hs] at hLen; simp at hLen; omega
    | cons s0 _ =>
      rw [hs] at hmP; unfold lkEnvSlots LkEnvSlot.atPtr at hmP
      exact sep_mem_of_left (by fperm hmP : (cell64 ed.es s0.name ⋆ _) mEnv)
        fun _ hc => dl_cell64_base hc
  exact ⟨lkenv, mEnv, mSl, hu, hd, hmEnv, hPin, hmSl, hRecAr, hEnvIn, hEsIn⟩

public theorem dl_envPin_repack {H H' : LkHeapMap} {ext ext' : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {mEd mEnv' mEd' : Mem 64}
    (hwfH' : LkHeapWf H') (hleE : LkHeapLeOn (HeapReach H (rcSupp ed.bag)) H H')
    (hKeepEs : ed.es ≠ 0#64 → ∀ c, ext ed.es = some c → ext' ed.es = some c)
    (hEnv : v2AlignEnvInv (H, ext) envRaw ed)
    (hmEd : ed.mem (H, ext) envRaw mEd)
    (hPin : dl_envPin ed envRaw mEnv')
    (hmEd' : (Eq mEnv' ⋆ (if ed.es = 0#64 then emp
      else match ed.tokEs with
           | some allocSz => lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) allocSz
           | none => fun _ => False)) mEd') :
    ∃ ed' : LkDecodeEnvData,
      ed'.bag = ed.bag ∧ ed'.es = ed.es ∧
      v2AlignEnvInv (H', ext') envRaw ed' ∧ ed'.mem (H', ext') envRaw mEd' := by
  obtain ⟨qi', upGen', _, hmE'⟩ := hPin
  let ed' : LkDecodeEnvData := { ed with qi := qi', upGen := upGen' }
  have hEnv1 : v2AlignEnvInv (H', ext) envRaw ed := v2AlignEnvInv_mono hEnv hwfH' hleE
  have hEnv' : v2AlignEnvInv (H', ext') envRaw ed' := hEnv1
  have hMem' : ed'.mem (H', ext') envRaw mEd' := by
    unfold LkDecodeEnvData.mem at hmEd ⊢; dsimp only [ed']
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hmE' hmEd' ⊢
      rw [sep_emp] at hmEd'; subst hmEd'
      exact ⟨(hEnv.1.2.1 hes).2.2.2.1, (hEnv.1.2.1 hes).2.2.2.2, hmE'⟩
    · rw [ite_eq_right hes] at hmEd hmE' hmEd' ⊢
      obtain ⟨_, _, _, _, _, htokEq, hsl, _⟩ := hEnv.1.2.2 hes
      rw [htokEq] at hmEd hmEd' ⊢
      obtain ⟨_, hRaw, _⟩ := hmEd
      obtain ⟨hExtC, hne, hle, hb1, hb2⟩ := hRaw
      refine ⟨hsl, ⟨hKeepEs hes _ hExtC, hne, hle, hb1, hb2⟩, ?_⟩
      have h1 := sep_mono (fun _ he => he ▸ hmE') hmEd'
      fperm h1
  exact ⟨ed', rfl, rfl, hEnv', hMem'⟩

#assert_std3 dl_live_bounds
#assert_std3 dl_live_in_region_eq
#assert_std3 dl_region64_to_envFull
#assert_std3 dl_cell64_base
#assert_std3 dl_reg_join
#assert_std3 dl_ctx_to_region40
#assert_std3 dl_ops_to_region56
#assert_std3 dl_region40_to_ctx
#assert_std3 dl_region56_to_ops
#assert_std3 dl_alignTc_heap_mono
#assert_std3 dl_env_mem_base
#assert_std3 dl_tc_mem_base
#assert_std3 dl_tc_cacheBufs_mem
#assert_std3 dl_pins_base
#assert_std3 dl_free_co_generic
#assert_std3 v2MvBlkMem
#assert_std3 dl_mvBlkMem_mono
#assert_std3 dl_mvBlk_ext_partition
#assert_std3 dl_envPin
#assert_std3 dl_envPin_closed
#assert_std3 dl_ed_split_pin
#assert_std3 dl_envPin_repack
#assert_std3 dl_region_split

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverLoopStepBase
