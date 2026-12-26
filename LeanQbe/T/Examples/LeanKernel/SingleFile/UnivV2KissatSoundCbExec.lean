/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbRecog
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivM4ArbCircuitSound
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Kissat Callback Tier-2 `bv_solve_bytes_buf` Execution & Dynamic Pin-Verify Soundness
(`SingleFile/UnivV2KissatSoundCbExec`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Kissat_nb5RunBin_sound`**: executes real compiled `bv_solve_bytes_buf` via
   `lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]` (`nativeBinRcSpec bvSolveVerifiedBin`) and
   proves on every non-zero hit `outE ≠ 0#64`:
   - Exact `rc = evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp`,
   - Exact heap output `LiveExprIn H' outE (lkV2Nb5OutExpr rc)` (`= .lit (.natVal rc.toNat)`),
   - `NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc` & uniqueness,
   - Simultaneous arbitrary-circuit UNSAT soundness (`rc = 20 → prog.Unsat`) AND SAT
     anti-unsoundness (`¬ prog.Unsat → rc ≠ 20`) via `m4_bvSolve_arbCircuit_exact_and_unsat`!
2. **`lkEnvCovPinsCacheSound`**, **`v2Kissat_verifyEnvPinned_sound`**, &
   **`v2Kissat_verifyEnvPinned_kwPinBlob_sound`**: upgrades compiled `lk_sf_verify_env_pinned`
   on `lkEnvLiveMemVerCov` so every `ok ≠ 0#32` dynamically proves
   `ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins` (and `LkEnvBlobPinsMatch` + `lkSfEnvPassesPins`
   for `kwPinBlob kissatWorkCap8K 20`) with ZERO global pin assumptions on `lkenv`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbExec

open _root_.Std _root_.Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Native.BvSolve LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.ProofsWhnf Env.ProofsUpstreamBase Env.Std3CleanCacheWp
open TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel.Qbe3WpKernelSound Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 WpDecode FullWpCanon FullWpBadHdr
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase (lkDecodeModel)
open UnivArenaDriverWpBase (c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2)
open UnivArenaDriverWpModeV (lkSfVerifyEnvPinnedRealSpec)
open UnivModeVTotalSafeBase (lkConstInfoToRo)
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem SfNativeBinTrigsMem rb_sep_to_roLoadMem)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp heapReach_mono_root)
open UnivTcFullCicBase (lkExprLC)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase (LkHeapMpzBoundWfOnReach)
open UnivV2AccelSoundBase (lkV2Nb5OutExpr)
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RunBinSpec)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3
open UnivV2AccelTcPlugOps UnivV2AccelTcPlugNb4
open UnivV2PinRoDecode UnivV2PinDynSem UnivV2PinFullLink
open UnivM4ArbCircuitSound
open UnivV2KissatSoundCbRecog
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2KissatSoundCbExec leaked arch imports: {arch.toList}"

/-! ## 0. Private Exact-`rc` Execution & Pin-Verify Helpers -/

private theorem ksx_allocCopyBuf_mObj {H : LkHeapMap} {rt sbNat lenSlot : BitVec 64}
    {bs : ByteArray} {n : Nat} {rgs : List RegionEntry} {lv : AllocMap}
    {mObjOk mObjBad m0 : Mem 64} {Rf : Mem 64 → Prop} {K : Post [i64]}
    (hfit : bs.size ≤ qbe3MaxBytes) (hEnc : encodeBytesU8 bs.data.toList = n)
    (hRoOk : LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk) (hBad : LkBadMpzRo H mObjBad)
    (hn : LiveNatIn H sbNat n)
    (hm0 : (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆
            Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m0)
    (hOom : ∀ rgs' vL' m1, SameRegionsGeom rgs rgs' →
      (MultiHeapInv rt rgs' lv ⋆ cell64 lenSlot vL' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m1 →
      K (0#64, ()) m1)
    (hOk : ∀ (p : BitVec 64) (cap : Nat) (rgs' : List RegionEntry) (m1 : Mem 64),
      SameRegionsGeom rgs rgs' → p ≠ 0#64 → bs.size ≤ cap → p.toNat + cap < 2 ^ 64 →
      lv p = none →
      (MultiHeapInv rt rgs' (lv.insert p cap) ⋆
       bytes p bs.data.toList ⋆ region (p + BitVec.ofNat 64 bs.size) (cap - bs.size) ⋆
       cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m1 → K (p, ()) m1) :
    lkCps (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (rt, sbNat, lenSlot, ()) K m0 := by
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hbsTn : (BitVec.ofNat 64 bs.size).toNat = bs.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let capReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size)
    then BitVec.ofNat 64 bs.size else 1#64
  have hcapLe : bs.size ≤ capReq.toNat := by
    dsimp only [capReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size) = true
    · rw [ite_eq_left h0, hbsTn]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hbsTn] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨BitVec.ofNat 64 bs.size, MultiHeapInv rt rgs lv ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf,
    by framecalc using hm0, rgs, lv,
    cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf,
    by framecalc using hm0, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨rgs1, cap, hG1, hraw0, _, hcapGe, _, _, _, hnw, hlvNone, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom rgs _ m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ (by framecalc using hm1)
  dsimp only; rw [ite_eq_right hraw0]
  have hsp1 := sf_region_split (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
    (by omega) (by rw [Nat.add_sub_of_le hcapGe]; fperm hm1)
  obtain ⟨mA, mB, hu, hd, ⟨dst0, hdst0L, hdst0At⟩, hmB⟩ := sep_iff.mp (by fperm hsp1 :
    (region raw capReq.toNat ⋆ _) m1)
  have hm1d : (Eq (dst0.At raw) ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆
      Eq mObjOk ⋆ Eq mObjBad ⋆
      region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
      MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) m1 := by
    have h0 := sep_iff.mpr ⟨mA, mB, hu, hd, hdst0At.symm, hmB⟩; framecalc using h0
  have hFree : ∀ vL' (bs' : List UInt8) m2, bs'.length = capReq.toNat →
      (Eq (bs'.At raw) ⋆ cell64 lenSlot vL' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
       MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) m2 →
      lkCps c0MheapFreeSpec (rt, raw, ()) (fun _ m3 => K (0#64, ()) m3) m2 := by
    intro vL' bs' m2 hlen' hm2
    have hrg : (region raw capReq.toNat ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ cell64 lenSlot vL' ⋆
         Eq mObjOk ⋆ Eq mObjBad ⋆ Rf)) m2 :=
      sep_mono (P := Eq (bs'.At raw)) (fun _ h => ⟨bs', hlen', h.symm⟩) (by fperm hm2)
    have hmg := sf_region_merge (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
      (by omega) (by fperm hrg)
    rw [Nat.add_sub_of_le hcapGe] at hmg
    refine ⟨rgs1, lv.insert raw cap, cell64 lenSlot vL' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf, ?_⟩
    rw [ite_eq_right hraw0]
    refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmg, fun rgs2 m3 hG2 hm3 => ?_⟩
    have her : AllocMap.erase (lv.insert raw cap) raw = lv := by
      funext q; by_cases hq : q = raw
      · subst hq; simp [AllocMap.erase, hlvNone]
      · simp [AllocMap.erase, AllocMap.insert, hq]
    rw [her] at hm3
    have hG12 : SameRegionsGeom rgs rgs2 := by
      refine ⟨hG2.1.trans hG1.1, fun i hi hi2 => ?_⟩
      have hi1 : i < rgs1.length := by rw [hG1.1]; exact hi
      obtain ⟨a1, b1, c1⟩ := hG1.2 i hi hi1
      obtain ⟨a2, b2, c2⟩ := hG2.2 i hi1 hi2
      exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩
    exact hOom rgs2 vL' m3 hG12 (by framecalc using hm3)
  rcases plug_liveNat_roOrBadMpz hRoOk hBad hn with hRo |
      ⟨hdrB, mpAB, mpSB, mpDB, Rbad, hneB, hevB, htgB, hsltB, hmBad⟩
  · refine Or.inl ⟨mObjOk, n, dst0, BitVec.ofNat 64 bs.size,
      Eq mObjBad ⋆ region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
      MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf, hRo, hdst0L, by framecalc using hm1d, ?_, ?_⟩
    · intro cp tl m2 hct _ hEncCp hm2
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨BitVec.ofNat 64 cp.length, _, by framecalc using hm2, ?_⟩
      by_cases hne : BitVec.ofNat 64 cp.length ≠ BitVec.ofNat 64 bs.size
      · rw [ite_eq_left hne]
        exact hFree _ (cp ++ tl) m2 (by rw [List.length_append]; omega) (by framecalc using hm2)
      rw [ite_eq_right hne]
      have hEqBs : cp = bs.data.toList := by
        have h1 : encodeBytesU8 cp = encodeBytesU8 bs.data.toList := hEncCp.trans hEnc.symm
        have h2 : encodeBytes cp = encodeBytes bs.data.toList := by
          simpa only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native] using h1
        have h3 := congrArg decodeBytes h2
        rwa [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at h3
      subst hEqBs
      have hbsL : bs.data.toList.length = bs.size := by rw [Array.length_toList]; rfl
      have hsp2 : (bytes raw bs.data.toList ⋆
          region (raw + BitVec.ofNat 64 bs.size) tl.length ⋆
          region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
          MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆
          cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m2 := by
        have hA : (Eq ((bs.data.toList ++ tl).At raw) ⋆
            (cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
             region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
             MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf)) m2 := by fperm hm2
        have hB := sep_mono (P := Eq ((bs.data.toList ++ tl).At raw))
          (P' := bytes raw bs.data.toList ⋆ region (raw + BitVec.ofNat 64 bs.size) tl.length)
          (fun _ hx => by
            have hs := bytes_append_split raw bs.data.toList tl bs.size hbsL
              (by rw [List.length_append, hbsL]; omega)
            have h1 : (bytes raw bs.data.toList ⋆ bytes (raw + BitVec.ofNat 64 bs.size) tl)
                ((bs.data.toList ++ tl).At raw) := hs ▸ rfl
            rw [← hx]
            exact sep_mono_r (fun _ h => ⟨tl, rfl, h.symm⟩) h1) hA
        framecalc using hB
      have htlEq : tl.length = capReq.toNat - bs.size := by
        rw [hbsL] at hct; exact Nat.eq_sub_of_add_eq' hct
      rw [htlEq] at hsp2
      have hbc : bs.size ≤ cap := Nat.le_trans hcapLe hcapGe
      have hSubAdd : capReq.toNat - bs.size + (cap - capReq.toNat) = cap - bs.size := by
        rw [Nat.add_comm, Nat.sub_add_sub_cancel hcapGe hcapLe]
      have hmgTail := sf_region_merge (a := raw + BitVec.ofNat 64 bs.size)
        (n₁ := capReq.toNat - bs.size) (n₂ := cap - capReq.toNat)
        (by rw [hSubAdd]; omega)
        (by rw [show raw + BitVec.ofNat 64 bs.size + BitVec.ofNat 64 (capReq.toNat - bs.size) =
                raw + BitVec.ofNat 64 capReq.toNat by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
            fperm hsp2)
      rw [hSubAdd] at hmgTail
      exact hOk raw cap rgs1 m2 hG1 hraw0 hbc hnw hlvNone (by framecalc using hmgTail)
    · intro v' m2 hm2; dsimp only; rw [ite_eq_left rfl]
      exact hFree v' dst0 m2 hdst0L (by framecalc using hm2)
  · have hm1Bad : ∃ Rb, (lkMpzCell sbNat hdrB mpAB mpSB mpDB ⋆ Rb) m1 := by
      have h1 := sep_mono (P := Eq mObjBad) (P' := lkMpzCell sbNat hdrB mpAB mpSB mpDB ⋆ Rbad)
        (fun _ hx => hx ▸ hmBad) (by fperm hm1d : (Eq mObjBad ⋆ _) m1)
      exact ⟨_, by fperm h1⟩
    obtain ⟨Rb, hmRb⟩ := hm1Bad
    refine Or.inr ⟨hdrB, mpAB, mpSB, mpDB, Rb, hneB, hevB, hmRb, htgB, hsltB, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    exact hFree (BitVec.ofNat 64 bs.size) dst0 m1 hdst0L (by framecalc using hm1d)

private theorem ksx_nbExecRaw_exact {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt tbl nctx trBuf fnPtr b0N b1N : BitVec 64} {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {K_oom : BitVec 64 → BitVec 64 → Mem 64 → Prop} {K_ok : BitVec 64 → Mem 64 → Prop}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 (zeroByteArray workCap))
    (hSt : LkAlgHeapInvLe M H R)
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ v0' v1' m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → K_oom v0' v1' m')
    (hOk : ∀ (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      K_ok (evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        b0 b1 workCap hwp).toBitVec m') :
    lkCps (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
        (rt, b0N, trBuf + 24#64, ()) (fun (b0Raw, ()) m1 =>
      if b0Raw = 0#64 then ∃ v0', K_oom v0' (BitVec.ofNat 64 b1.size) m1
      else ∃ (b1N' : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (trBuf + 16#64) b1N' ⋆ R1) m1 ∧
        lkCps (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
            (rt, b1N', trBuf + 32#64, ()) (fun (b1Raw, ()) m2 =>
          if b1Raw = 0#64 then
            lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m3 =>
              ∃ v1', K_oom (BitVec.ofNat 64 b0.size) v1' m3) m2
          else lkCps (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
              (rt, BitVec.ofNat 64 workCap, ()) (fun (workRaw, ()) m3 =>
            if workRaw = 0#64 then
              lkCps c0MheapFreeSpec (rt, b1Raw, ()) (fun () m4 =>
              lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m5 =>
                K_oom (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m5) m4) m3
            else ∃ (fnPtr' : BitVec 64) (Rf : Mem 64 → Prop),
              (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr' ⋆ Rf) (roLoadMem ro.mem m3) ∧
              Ψ fnPtr' qbe3Sig [i64]
                (b0Raw, BitVec.ofNat 64 b0.size, b1Raw, BitVec.ofNat 64 b1.size,
                 workRaw, BitVec.ofNat 64 workCap, ()) m3
                (fun (rc, ()) m4 =>
                  lkCps c0MheapFreeSpec (rt, workRaw, ()) (fun () m5 =>
                  lkCps c0MheapFreeSpec (rt, b1Raw, ()) (fun () m6 =>
                  lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m7 =>
                    K_ok rc m7) m6) m5) m4)
                (fun _ _ _ _ => False)) m2) m1) m := by
  let Ff : Mem 64 → Prop := cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hSt (by fperm hm)
  let RtMeta : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty []
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
      RtMeta ⋆ Ff) m := by
    dsimp only [RtMeta, Ff]; framecalc using hmSp
  have hRepack : ∀ rgs' v0' v1' m',
      (MultiHeapInv rt rgs' w.live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       RtMeta ⋆ Ff) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' := fun rgs' v0' v1' m' hm' => by
    have h1 := hRepackSp rgs'
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Ff) m'
      (by dsimp only [RtMeta] at hm'; framecalc using hm')
    dsimp only [Ff] at h1; fperm h1
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEraseIns : ∀ (lv : AllocMap) (p : BitVec 64) (c : Nat), lv p = none →
      AllocMap.erase (lv.insert p c) p = lv := fun lv p c h => by
    funext q; by_cases hq : q = p
    · subst hq; simp [AllocMap.erase, h]
    · simp [AllocMap.erase, AllocMap.insert, hq]
  refine ksx_allocCopyBuf_mObj
    (Rf := cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)
    (by omega) hEnc0 hRoOk hBad hn0 (by fperm hmUnp)
    (fun rgs' v0' m1 _ hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact ⟨v0', hOom v0' (BitVec.ofNat 64 b1.size) m1
        (hRepack rgs' v0' (BitVec.ofNat 64 b1.size) m1 (by fperm hm1))⟩)
    fun p0 cap0 rgs1 m1 _ hp0 hle0 hnw0 hlv0 hm1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, _, by framecalc using hm1, ?_⟩
  refine ksx_allocCopyBuf_mObj
    (Rf := bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)
    (by omega) hEnc1 hRoOk hBad hn1 (by fperm hm1)
    (fun rgs2 v1' m2 _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hrg0 : (region p0 b0.size ⋆
          (MultiHeapInv rt rgs2 (w.live.insert p0 cap0) ⋆
           cell64 (trBuf + 32#64) v1' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
           region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)) m2 :=
        sep_mono (P := bytes p0 b0.data.toList)
          (fun _ h => ⟨b0.data.toList, by rw [Array.length_toList]; rfl, h.symm⟩)
          (by fperm hm2)
      have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
        (by fperm hrg0)
      rw [Nat.add_sub_of_le hle0] at hmg0
      refine ⟨rgs2, w.live.insert p0 cap0,
        cell64 (trBuf + 32#64) v1' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
        cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff, ?_⟩; rw [ite_eq_right hp0]
      refine ⟨cap0, AllocMap.insert_self _ _ _, by fperm hmg0, fun rgs3 m3 _ hm3 => ?_⟩
      rw [hEraseIns w.live p0 cap0 hlv0] at hm3
      exact ⟨v1', hOom (BitVec.ofNat 64 b0.size) v1' m3
        (hRepack rgs3 (BitVec.ofNat 64 b0.size) v1' m3 (by fperm hm3))⟩)
    fun p1 cap1 rgs2 m2 _ hp1 hle1 hnw1 hlv1 hm2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  let Fbuf : Mem 64 → Prop :=
    cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
    cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
    cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ RtMeta ⋆ Ff
  have hFreeB1B0 : ∀ rgsX mX,
      (MultiHeapInv rt rgsX ((w.live.insert p0 cap0).insert p1 cap1) ⋆
       region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) mX →
      ∀ (K2 : Mem 64 → Prop),
        (∀ mY, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) mY → K2 mY) →
        lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ mA =>
          lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ mB => K2 mB) mA) mX := by
    intro rgsX mX hmX K2 hK2
    have hmg1 := sf_region_merge (a := p1) (n₁ := b1.size) (n₂ := cap1 - b1.size) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hle1] at hmg1
    refine ⟨rgsX, (w.live.insert p0 cap0).insert p1 cap1,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Fbuf, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, AllocMap.insert_self _ _ _, by framecalc using hmg1, fun rgsA mA _ hmA => ?_⟩
    rw [hEraseIns (w.live.insert p0 cap0) p1 cap1 hlv1] at hmA
    have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
      (by fperm hmA)
    rw [Nat.add_sub_of_le hle0] at hmg0
    refine ⟨rgsA, w.live.insert p0 cap0, Fbuf, ?_⟩; rw [ite_eq_right hp0]
    refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgsB mB _ hmB => ?_⟩
    rw [hEraseIns w.live p0 cap0 hlv0] at hmB
    exact hK2 mB (hRepack rgsB _ _ mB (by dsimp only [Fbuf] at hmB; framecalc using hmB))
  dsimp only [lkSfNbAllocZeroWorkSpec, lkCps]
  let capW : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hcapWLe : workCap ≤ capW.toNat := by
    dsimp only [capW]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left h0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hwToNat] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨rgs2, (w.live.insert p0 cap0).insert p1 cap1,
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by dsimp only [Fbuf]; fperm hm2, fun pw m3 hresW => ?_⟩
  rcases hresW with ⟨rfl, _, hm3⟩ |
      ⟨rgs3, cap2, _, hpw0, _, hcap2Ge, _, _, _, hnw2, hlv2, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm3r : (MultiHeapInv rt rgs2 ((w.live.insert p0 cap0).insert p1 cap1) ⋆
        region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) m3 := by
      have h0 := sep_mono (P := bytes p0 b0.data.toList) (P' := region p0 b0.size)
        (fun _ h => ⟨b0.data.toList, by simp, h.symm⟩) (by fperm hm3)
      have h1 := sep_mono (P := bytes p1 b1.data.toList) (P' := region p1 b1.size)
        (fun _ h => ⟨b1.data.toList, by simp, h.symm⟩) (by fperm h0)
      fperm h1
    exact hFreeB1B0 rgs2 m3 hm3r _ fun mY hmY => hOom _ _ mY hmY
  dsimp only; rw [ite_eq_right hpw0]
  have hwcLe2 : workCap ≤ cap2 := Nat.le_trans hcapWLe hcap2Ge
  have hspW := sf_region_split (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
    (by rw [Nat.add_sub_of_le hwcLe2]; fperm hm3)
  dsimp only [lkSfNbZeroBytesSpec]
  refine ⟨MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2) ⋆
    region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by omega, by rw [hwToNat]; fperm hspW, fun m3z hm3z => ?_⟩
  have hzb : bytes pw (List.replicate (BitVec.ofNat 64 workCap).toNat 0) =
      bytes pw (zeroByteArray workCap).data.toList := by
    rw [hwToNat]; simp [zeroByteArray]
  rw [hzb] at hm3z
  rw [ite_eq_right hpw0]
  have hm3zRo : (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
      (MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2) ⋆
       bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
       bytes pw (zeroByteArray workCap).data.toList ⋆
       region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       RtMeta ⋆ F)) m3z := by dsimp only [Fbuf, Ff] at hm3z; fperm hm3z
  obtain ⟨RfRo, hmRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hm3zRo
  refine ⟨fnPtr, RfRo, hmRo, hΨNb _ _ _ _ _ _ _
    ⟨bvSolveVerifiedBin, List.mem_cons_self, rfl, rfl, hAddr, ?_⟩⟩
  have hNoWrap3 : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
      (pw, (zeroByteArray workCap).data.toList)] := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [zeroByteArray] <;> omega
  refine ⟨b0, b1, workCap, hwp, _, rfl, rfl, rfl, hp0, hp1, hpw0,
    by omega, hfit, hwLe, hNoWrap3,
    by dsimp only [Fbuf, RtMeta, Ff, bytes] at hm3z ⊢; framecalc using hm3z, fun m4 hm4 => ?_⟩
  have hmgW := sf_region_merge (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
    (by fperm hm4)
  rw [Nat.add_sub_of_le hwcLe2] at hmgW
  refine ⟨rgs3, ((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2,
    region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf, ?_⟩
  rw [ite_eq_right hpw0]
  refine ⟨cap2, AllocMap.insert_self _ _ _,
    by dsimp only [Fbuf, RtMeta, Ff]; framecalc using hmgW, fun rgs4 m5 _ hm5 => ?_⟩
  rw [hEraseIns ((w.live.insert p0 cap0).insert p1 cap1) pw cap2 hlv2] at hm5
  exact hFreeB1B0 rgs4 m5 (by framecalc using hm5) _ fun m7 hm7 => hOk m7 hm7

private theorem ksx_envFindSlot_some_props {slots : List LkEnvSlot} {kns : Nat → Option LkName}
    {h mask pos : BitVec 64} {qnm : LkName} {fuel j : Nat}
    (hfs : lkEnvFindSlot slots kns h qnm mask pos fuel = some j) :
    ∃ hj : j < slots.length,
      ((slots[j]'hj).state &&& 3#64) = 1#64 ∧ kns j = some qnm := by
  induction fuel generalizing pos with
  | zero => simp [lkEnvFindSlot] at hfs
  | succ f ihf =>
    unfold lkEnvFindSlot at hfs
    cases hget : slots[pos.toNat]? with
    | none => rw [hget] at hfs; cases hfs
    | some ent =>
      rw [hget] at hfs; dsimp only at hfs
      have hltP : pos.toNat < slots.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hentEq : ent = slots[pos.toNat]'hltP :=
        Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hltP))
      by_cases hst0 : (ent.state &&& 3#64) = 0#64
      · rw [ite_eq_left hst0] at hfs; cases hfs
      rw [ite_eq_right hst0] at hfs
      by_cases hhit : (ent.state &&& 3#64) = 1#64 ∧ ent.hash = h ∧ kns pos.toNat = some qnm
      · rw [ite_eq_left hhit] at hfs
        have hjEq : pos.toNat = j := Option.some.inj hfs
        subst hjEq
        exact ⟨hltP, hentEq ▸ hhit.1, hhit.2.2⟩
      · rw [ite_eq_right hhit] at hfs; exact ihf hfs

private theorem ksx_mem_union_l {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem ksx_mem_union_r {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m2) : q ∈ m := by
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr h

private theorem ksx_qi_bit0_eq (qi : BitVec 32) (np : BitVec 64) :
    (((((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)) &&& 1#32) != 0#32) =
    ((qi &&& 1#32) != 0#32) := by
  have h1 : ((((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)) &&& 1#32) =
      (qi &&& 1#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro i
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [hi0]
  rw [h1]

private theorem ksx_region_split {p : BitVec 64} {n1 n2 n : Nat}
    (h12 : n1 + n2 = n) (hfit : n ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  subst h12; rw [region_split hfit] at hm; fperm hm

private theorem ksx_region_merge {p : BitVec 64} {n1 n2 : Nat}
    (hfit : n1 + n2 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region p (n1 + n2) ⋆ R) m := by
  rw [region_split hfit]; fperm hm

private theorem ksx_region_split_u64s {a : BitVec 64} {n : Nat}
    (hfit : a.toNat + n * 8 < 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a (n * 8) ⋆ F) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 a ws ⋆ F) m := by
  induction n generalizing a F with
  | zero => exact ⟨[], rfl, by simp [region_zero, array64] at hm ⊢; exact hm⟩
  | succ k ih =>
    have hsp := ksx_region_split (p := a) (n1 := 8) (n2 := k * 8) (n := (k + 1) * 8)
      (by omega) (by omega) hm
    obtain ⟨m1, m2, hu, hd, hr1, hr2⟩ := sep_iff.mp (by fperm hsp :
      (region a 8 ⋆ (region (a + 8#64) (k * 8) ⋆ F)) m)
    obtain ⟨v0, hv0⟩ := region_to_cell_bits (b := 8) hr1
    have hcell : (cell64 a v0 ⋆ (region (a + 8#64) (k * 8) ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hv0, hr2⟩
    have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨ws, hlen, hmw⟩ := ih (a := a + 8#64) (by omega) (F := cell64 a v0 ⋆ F) (by fperm hcell)
    exact ⟨v0 :: ws, by simp [hlen], by unfold array64; fperm hmw⟩

private theorem ksx_array64_to_region {a : BitVec 64} {vs : List (BitVec 64)}
    (hfit : a.toNat + vs.length * 8 < 2 ^ 64) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a vs ⋆ F) m) : (region a (vs.length * 8) ⋆ F) m := by
  induction vs generalizing a F with
  | nil => unfold array64 at hm; simp only [List.length_nil, Nat.zero_mul, region_zero]; exact hm
  | cons v vt ih =>
    unfold array64 at hm
    have ha8 : (a + 8#64).toNat = a.toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by simp at hfit; omega)]
    have htl := ih (a := a + 8#64) (by simp only [List.length_cons] at hfit; omega)
      (F := cell64 a v ⋆ F) (by fperm hm)
    have hhd : (region a 8 ⋆ (region (a + 8#64) (vt.length * 8) ⋆ F)) m :=
      sep_mono (P := cell64 a v)
        (fun _ hc => ⟨Int.toBytes 8 v.toInt, by rw [Int.toBytes_length], hc.symm⟩) (by fperm htl)
    have hmg := ksx_region_merge (p := a) (n1 := 8) (n2 := vt.length * 8)
      (by simp only [List.length_cons] at hfit; omega) (by fperm hhd)
    have hlen : 8 + vt.length * 8 = (v :: vt).length * 8 := by simp only [List.length_cons]; omega
    rw [hlen] at hmg; exact hmg

private theorem ksx_pinEntriesAt_of_univPinArray {pins : BitVec 64} {pes : List PinEntryTuple}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (univPinArrayMem pins pes ⋆ F) m) :
    lkSfPinEntriesAt pins 0 (pes.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
  have go : ∀ (idx : Nat) (ps : List PinEntryTuple) (F0 : Mem 64 → Prop),
      (univPinArrayMem (pins + BitVec.ofNat 64 (idx * 32)) ps ⋆ F0) m →
      lkSfPinEntriesAt pins idx (ps.map fun e => (e.1, e.2.1, e.2.2.1)) m := by
    intro idx ps; induction ps generalizing idx with
    | nil => intro _ _; trivial
    | cons e rest ih =>
      intro F0 hmp; unfold univPinArrayMem univPinEntryMem at hmp
      refine ⟨⟨_, by framecalc using hmp⟩, ?_⟩
      have hnext : pins + BitVec.ofNat 64 (idx * 32) + 32#64 =
          pins + BitVec.ofNat 64 ((idx + 1) * 32) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (idx + 1) * 32 = idx * 32 + 32 by omega, BitVec.ofNat_add]
      rw [hnext] at hmp; exact ih (idx + 1) _ (by framecalc using hmp)
  exact go 0 pes F (by rwa [show BitVec.ofNat 64 (0 * 32) = 0#64 from rfl, BitVec.add_zero])

private theorem ksx_pinEntriesAt_get {pins : BitVec 64} {m : Mem 64} :
    ∀ {idx : Nat} {ps : List (BitVec 64 × BitVec 64 × BitVec 32)} {k : Nat} (hk : k < ps.length),
      lkSfPinEntriesAt pins idx ps m →
      ∃ R, (cell64 (pins + BitVec.ofNat 64 ((idx + k) * 32)) (ps[k]'hk).1 ⋆
            cell64 (pins + BitVec.ofNat 64 ((idx + k) * 32) + 8#64) (ps[k]'hk).2.1 ⋆
            cell (t := i32) (pins + BitVec.ofNat 64 ((idx + k) * 32) + 16#64) (ps[k]'hk).2.2 ⋆
            R) m
  | _, [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | idx, _ :: _, 0, _, h => by simpa [Nat.add_zero] using h.1
  | idx, _ :: rest, k + 1, hk, h => by
    have h1 := ksx_pinEntriesAt_get (idx := idx + 1) (ps := rest) (k := k) (by simpa using hk) h.2
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using h1

private theorem ksx_envEntries_to_slots (p : BitVec 64) (xs : List LkEnvEntryVal) (m : Mem 64)
    (h : lkEnvEntriesMem p xs m) :
    lkEnvSlots p (xs.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩) m := by
  induction xs generalizing p m with
  | nil => exact h
  | cons x xs ih =>
    unfold lkEnvEntriesMem at h; unfold lkEnvSlots; simp only [List.map_cons]
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
    exact sep_iff.mpr ⟨m1, m2, hu, hd, h1, ih (p + 32#64) m2 h2⟩

private theorem ksx_bytes_same_dom {bs1 bs2 : List UInt8} {p : BitVec 64} {m1 m2 : Mem 64}
    (hl : bs1.length = bs2.length) (h1 : bs1.At p = m1) (h2 : bs2.At p = m2) :
    ∀ q, q ∈ m1 → q ∈ m2 := fun q hq => by
  rw [← h2, mem_At_iff, ← hl]; rw [← h1, mem_At_iff] at hq; exact hq

private theorem ksx_envCov_split_cells {H : LkHeapMap} {R_env : BitVec 64 → Nat}
    {envP envVer : BitVec 64} {lkenv : LkEnv} {mEnv : Mem 64}
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv) :
    ∃ (es cap upGen : BitVec 64) (qi : BitVec 32) (slots : List LkEnvEntryVal)
      (Rem : Mem 64 → Prop),
      envP ≠ 0#64 ∧
      slots.length = cap.toNat ∧
      (cap ≠ 0#64 → es ≠ 0#64 ∧ (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59) ∧
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        HeapReach H (rcSupp R_env) ent.name ∧ HeapReach H (rcSupp R_env) ent.cinfo ∧
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
       cell64 (envP + 56#64) upGen ⋆ Rem) mEnv ∧
      (cap ≠ 0#64 → ∃ Rs, (lkEnvSlots es (slots.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆
        Rs) mEnv) ∧
      (∀ (qi' : BitVec 32) (upGen' : BitVec 64) (mEnv' : Mem 64),
        ((qi' &&& 1#32) != 0#32) = ((qi &&& 1#32) != 0#32) →
        (cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi' ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
         cell64 (envP + 56#64) upGen' ⋆ Rem) mEnv' →
        lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' ∧
        ∀ q, q ∈ mEnv → q ∈ mEnv') := by
  obtain ⟨⟨henvNe, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    hqi, htl, hlen, hcapNe, hOcc, hCompl, hmE⟩, hUpVer, hCapPow⟩ := hmEnv
  have hveq : ver = envVer := by
    obtain ⟨Rv, hmv⟩ := hUpVer
    exact Option.some.inj ((loadVal_cell64 (by fperm hmE)).symm.trans (loadVal_cell64 hmv))
  subst ver
  obtain ⟨mFixed, mRem, huR, hdR, hmFix, hmRem⟩ := sep_iff.mp
    (by unfold lkEnvStructMem at hmE; fperm hmE :
      ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆ cell (t := i32) (envP + 32#64) qi ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (envP + 48#64) 0#64 ⋆
        cell64 (envP + 56#64) upGen) ⋆
       (cell64 (envP + 16#64) len ⋆ cell64 (envP + 24#64) tomb ⋆
        cell (t := i32) (envP + 36#64) tl ⋆
        (if cap = 0#64 then emp else lkEnvEntriesMem es slots))) mEnv)
  refine ⟨es, cap, upGen, qi, slots, Eq mRem, henvNe, hlen,
    fun hcap0 => by
      have ⟨Rc, hRc⟩ : ∃ Rc, (cell64 (envP + 8#64) cap ⋆ Rc) mEnv :=
        ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩
      exact ⟨hcapNe hcap0, hCapPow cap Rc hRc hcap0⟩,
    hOcc, by have h0 := sep_iff.mpr ⟨mFixed, mRem, huR, hdR, hmFix, rfl⟩; fperm h0,
    fun hcap0 => by
      rw [ite_eq_right hcap0] at hmE
      have h1 := sep_mono (P := lkEnvEntriesMem es slots)
        (fun _ hx => ksx_envEntries_to_slots es slots _ hx) (by fperm hmE)
      exact ⟨_, by fperm h1⟩,
    fun fl' up' mEnv' hbit0 hmE' => ?_⟩
  obtain ⟨mFix', mRem', huR', hdR', hmFix', hEqR⟩ := sep_iff.mp
    (by fperm hmE' : ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
      cell (t := i32) (envP + 32#64) fl' ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) up') ⋆ Eq mRem) mEnv')
  subst hEqR
  have hmE'' : (lkEnvStructMem envP es cap len tomb fl' tl ⋆ cell64 (envP + 40#64) envVer ⋆
      cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) up' ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem es slots)) mEnv' := by
    have h0 := sep_iff.mpr ⟨mFix', mRem, huR', hdR', hmFix', hmRem⟩
    unfold lkEnvStructMem; fperm h0
  have hCov' : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' := by
    refine ⟨⟨henvNe, es, cap, len, tomb, envVer, up', fl', tl, slots,
      by rw [hbit0]; exact hqi, htl, hlen, hcapNe, hOcc, hCompl, hmE''⟩,
      ⟨_, by fperm hmE''⟩, fun c Rc hRc hc0 => ?_⟩
    have hcEq : c = cap := Option.some.inj
      ((loadVal_cell64 hRc).symm.trans
        (loadVal_cell64 (by unfold lkEnvStructMem at hmE''; fperm hmE'')))
    subst hcEq
    have ⟨Rc0, hRc0⟩ : ∃ Rc0, (cell64 (envP + 8#64) c ⋆ Rc0) mEnv :=
      ⟨_, by unfold lkEnvStructMem at hmE; fperm hmE⟩
    exact hCapPow c Rc0 hRc0 hc0
  have hDom64 : ∀ {p v1 v2 : BitVec 64} {m1 m2 : Mem 64},
      cell64 p v1 m1 → cell64 p v2 m2 → ∀ q, q ∈ m1 → q ∈ m2 :=
    fun h1 h2 => ksx_bytes_same_dom (by simp [Int.toBytes_length]) h1 h2
  have hDom32 : ∀ {p : BitVec 64} {v1 v2 : BitVec 32} {m1 m2 : Mem 64},
      cell (t := i32) p v1 m1 → cell (t := i32) p v2 m2 → ∀ q, q ∈ m1 → q ∈ m2 :=
    fun h1 h2 => ksx_bytes_same_dom (by simp [Int.toBytes_length]) h1 h2
  have hDom6 : ∀ {p1 p2 p3 p4 p5 p6 : BitVec 64} {v1 v2 v4 v5 v6 v6' : BitVec 64}
      {v3 v3' : BitVec 32} {mA mB : Mem 64},
      (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3 ⋆ cell64 p4 v4 ⋆
        cell64 p5 v5 ⋆ cell64 p6 v6) mA →
      (cell64 p1 v1 ⋆ cell64 p2 v2 ⋆ cell (t := i32) p3 v3' ⋆ cell64 p4 v4 ⋆
        cell64 p5 v5 ⋆ cell64 p6 v6') mB → ∀ q, q ∈ mA → q ∈ mB := by
    intro p1 p2 p3 p4 p5 p6 v1 v2 v4 v5 v6 v6' v3 v3' mA mB hA hB q hq
    obtain ⟨a1, a6, huA6, _, hA5, ha6⟩ := sep_iff.mp hA
    obtain ⟨b1, b6, huB6, _, hB5, hb6⟩ := sep_iff.mp hB
    obtain ⟨a2, a5, huA5, _, hA4, ha5⟩ := sep_iff.mp hA5
    obtain ⟨b2, b5, huB5, _, hB4, hb5⟩ := sep_iff.mp hB5
    obtain ⟨a3, a4, huA4, _, hA3, ha4⟩ := sep_iff.mp hA4
    obtain ⟨b3, b4, huB4, _, hB3, hb4⟩ := sep_iff.mp hB4
    obtain ⟨a4x, a3x, huA3, _, hA2, ha3⟩ := sep_iff.mp hA3
    obtain ⟨b4x, b3x, huB3, _, hB2, hb3⟩ := sep_iff.mp hB3
    obtain ⟨a1x, a2x, huA2, _, ha1, ha2⟩ := sep_iff.mp hA2
    obtain ⟨b1x, b2x, huB2, _, hb1, hb2⟩ := sep_iff.mp hB2
    have hMemOr : ∀ {x y z : Mem 64}, x.union y = z → q ∈ z → q ∈ x ∨ q ∈ y := fun hu hz => by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hz; exact hz
    rcases hMemOr huA6 hq with h5 | h6
    · refine ksx_mem_union_l huB6 ?_
      rcases hMemOr huA5 h5 with h4 | h5'
      · refine ksx_mem_union_l huB5 ?_
        rcases hMemOr huA4 h4 with h3 | h4'
        · refine ksx_mem_union_l huB4 ?_
          rcases hMemOr huA3 h3 with h2 | h3'
          · refine ksx_mem_union_l huB3 ?_
            rcases hMemOr huA2 h2 with h1 | h2'
            · exact ksx_mem_union_l huB2 (hDom64 ha1 hb1 q h1)
            · exact ksx_mem_union_r huB2 (hDom64 ha2 hb2 q h2')
          · exact ksx_mem_union_r huB3 (hDom32 ha3 hb3 q h3')
        · exact ksx_mem_union_r huB4 (hDom64 ha4 hb4 q h4')
      · exact ksx_mem_union_r huB5 (hDom64 ha5 hb5 q h5')
    · exact ksx_mem_union_r huB6 (hDom64 ha6 hb6 q h6)
  refine ⟨hCov', fun q hq => ?_⟩
  rw [← huR, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hq
  rcases hq with h1 | h2
  · exact ksx_mem_union_l huR' (hDom6 hmFix hmFix' q h1)
  · exact ksx_mem_union_r huR' h2

/-! ## 1. Semantic Tier-2 `bv_solve_bytes_buf` Execution Soundness (`v2Kissat_nb5RunBin_sound`) -/

public section

/-- **Semantic Tier-2 `lk_sf_v2_nb5_run_bin` Soundness (`v2Kissat_nb5RunBin_sound`):**
executes REAL compiled `bv_solve_bytes_buf` through `lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]`
and proves on every non-zero hit `outE ≠ 0#64`:
1. Exact `rc = evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp`,
2. Exact heap output `LiveExprIn H' outE (lkV2Nb5OutExpr rc)` (`= .lit (.natVal rc.toNat)`),
3. `NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc` & uniqueness,
4. Simultaneous arbitrary-circuit UNSAT soundness (`rc = 20 → prog.Unsat`) AND SAT
   anti-unsoundness (`¬ prog.Unsat → rc ≠ 20`) via `m4_bvSolve_arbCircuit_exact_and_unsat`! -/
theorem v2Kissat_nb5RunBin_sound {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt wctx nctx trBuf tbl fnPtr b0N b1N : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hFr : LkExtFramed ext
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 (nctx + 24#64) tbl ⋆ cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆
       cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F))
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ H' v0' v1' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R → LkHeapMpzBoundWfOnReach H' (rcSupp R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ (outE : BitVec 64) (H' : LkHeapMap) (m' : Mem 64)
        (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1
          (zeroByteArray workCap)),
      let rc := evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp
      outE ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (rcAdd1 R outE) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (rcAdd1 R outE)) →
      LiveExprIn H' outE (lkV2Nb5OutExpr rc) →
      lkExprLC (lkV2Nb5OutExpr rc) →
      lkDataIsGround (lkV2Nb5OutExpr rc).data = true →
      NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc →
      (∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' → rc = rc') →
      (rc = 20 → ∀ prog : BVLogicalExpr, BVProg.parse b0.data.toList = some prog → prog.Unsat) →
      (∀ prog : BVLogicalExpr, BVProg.parse b0.data.toList = some prog → ¬ prog.Unsat → rc ≠ 20) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfV2Nb5RunBinSpec ro Ψ
        (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
        lkNatFromU64Spec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
      (rt, wctx, nctx, ()) Q m := by
  obtain ⟨hwp, hall⟩ := m4_bvSolve_arbCircuit_exact_and_unsat b0 b1 workCap hfit
  obtain ⟨hsi, _, _, h20, hsat⟩ := hall hwp
  dsimp only [lkCps, lkSfV2Nb5RunBinSpec]
  refine ⟨trBuf, tbl, 0#64, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, _, by framecalc using hm, ?_⟩
  have hExec := ksx_nbExecRaw_exact (F := F)
    (K_oom := fun v0' v1' m' => sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (K_ok := fun rc m7 =>
      lkCps lkNatFromU64Spec (rt, rc, ()) (fun (rcNat, ()) m8 =>
        if rcNat = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
        else lkCps (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
            (rt, rcNat, ()) (fun (outE, ()) m9 =>
          if outE = 0#64 then sfPropOomToWctx wctx 15#32 m9 fun m10 => Q (0#64, ()) m10
          else Q (outE, ()) m9) m8) m7)
    hΨNb hAddr hfit hwLe hwp hSt hn0 hn1 hEnc0 hEnc1 hm
    (fun v0' v1' m' hm' => hOom H v0' v1' m' (LkHeapLeOn.refl _ _) hSt hB hm')
    fun m7 hm7 => by
      let rcU := evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf" b0 b1 workCap hwp
      refine plug_natFromU64_mr128 hSt hB (by fperm hm7)
        fun rcNat H1 m8 hle1 hSt1 hB1 hm8 hrcNat => ?_
      dsimp only
      by_cases hrn0 : rcNat = 0#64
      · rw [ite_eq_left hrn0]; subst hrn0; rw [ite_eq_left rfl] at hSt1 hB1
        exact hOom H1 _ _ m8 hle1 hSt1 hB1 (by fperm hm8)
      rw [ite_eq_right hrn0]; rw [ite_eq_right hrn0] at hSt1 hB1
      refine plug_mkNatLit_mr128 (fun q c hq mx hmx => hFr q c hq mx (by fperm hmx))
        hSt1 hB1 (hrcNat hrn0) hm8 fun outE H2 m9 hle2 hSt2 hB2 hm9 hout => ?_
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 :=
        plug_heapLeOn_trans hle1 (hle2.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp] at hq ⊢; exact hq))
      dsimp only
      by_cases ho0 : outE = 0#64
      · rw [ite_eq_left ho0]; subst ho0; rw [ite_eq_left rfl] at hSt2 hB2
        exact hOom H2 _ _ m9 hle02 hSt2 hB2 (by fperm hm9)
      · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt2 hB2
        have hLiveOut : LiveExprIn H2 outE (lkV2Nb5OutExpr rcU) := by
          have htoN : rcU.toBitVec.toNat = rcU.toNat := rfl
          simpa [lkV2Nb5OutExpr, htoN] using (hout ho0).2
        have hUniq : ∀ rc', NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc' →
            rcU = rc' := fun rc' hsi' => evalNativeBinRc_eq_of_alignedSlabIndep hsi' hwp
        exact hOk outE H2 m9 hwp ho0 hle02 hSt2 hB2 hLiveOut rfl (lkDataIsGround_lit _)
          hsi hUniq (fun h => (h20 h).2) (fun prog hp hn => (hsat prog hp hn).1) (by fperm hm9)
  have hAcM : SpecMono (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec
      lkRoSizedBytesCopySafeSpec) := by
    rintro ⟨rt', sn, ls, ⟨⟩⟩ m' Q1 Q2 _ _ ⟨len, R0, hm0, h0⟩ hi
    refine ⟨len, R0, hm0, lkCps_mono c0MheapMallocSpec_mono_d2 h0 fun ⟨buf, ⟨⟩⟩ m1 h1 => ?_⟩
    dsimp only at h1 ⊢
    by_cases hb : buf = 0#64
    · rw [ite_eq_left hb] at h1 ⊢; exact hi _ _ h1
    · rw [ite_eq_right hb] at h1 ⊢
      refine lkCps_mono lkRoSizedBytesCopySafeSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases hok : ok = 0#32
      · rw [ite_eq_left hok] at h2 ⊢
        exact lkCps_mono c0MheapFreeSpec_mono_d2 h2 fun () m3 h3 => hi _ _ h3
      · rw [ite_eq_right hok] at h2 ⊢
        rcases h2 with ⟨gotLen, R2, hm2, h3⟩
        refine ⟨gotLen, R2, hm2, ?_⟩
        by_cases hg : gotLen ≠ len
        · rw [ite_eq_left hg] at h3 ⊢
          exact lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () m3 h4 => hi _ _ h4
        · rw [ite_eq_right hg] at h3 ⊢; exact hi _ _ h3
  refine lkCps_mono hAcM hExec fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : b0Raw = 0#64
  · rw [ite_eq_left h0] at h1 ⊢; exact h1.choose_spec
  rw [ite_eq_right h0] at h1 ⊢
  rcases h1 with ⟨b1N', R1, hm1, h2⟩
  refine ⟨b1N', R1, hm1, lkCps_mono hAcM h2 fun ⟨b1Raw, ⟨⟩⟩ m2 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases h10 : b1Raw = 0#64
  · rw [ite_eq_left h10] at h3 ⊢
    exact lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun _ _ hx => hx.choose_spec
  rw [ite_eq_right h10] at h3 ⊢; exact h3

/-! ## 2. Dynamic `lk_sf_verify_env_pinned == 1` → `LkEnvPinsMatch` on `lkEnvLiveMemVerCov` -/

/-- Pure pin-cache soundness predicate on `mEnv` (`0` new structures!):
whenever `env->quot_init` has both `0x100` (clean-valid) and `0x200` (pins-cached) bits set,
`env->quot_init >>> 16 = np`, and `env->upstream_gen = lkSfPinsDigest pins pes`, then
`LkEnvPinsMatch lkenv mvPins` ALREADY holds! Trivially satisfied on fresh/uncached envs! -/
@[expose] def lkEnvCovPinsCacheSound (lkenv : LkEnv) (envP pins np : BitVec 64)
    (pes : List PinEntryTuple) (mvPins : List UnivPinSpec) (mEnv : Mem 64) : Prop :=
  ∀ (qi : BitVec 32) (upGen : BitVec 64) (R1 R2 : Mem 64 → Prop),
    (cell (t := i32) (envP + 32#64) qi ⋆ R1) mEnv →
    (cell64 (envP + 56#64) upGen ⋆ R2) mEnv →
    (qi &&& 0x100#32) ≠ 0#32 → (qi &&& 0x200#32) ≠ 0#32 →
    (qi >>> 16#32).zeroExtend 64 = np →
    upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1)) →
    LkEnvPinsMatch lkenv mvPins

/-- **Dynamic Pin-Verification Soundness on `lkEnvLiveMemVerCov`
(`v2Kissat_verifyEnvPinned_sound`):**
whenever REAL compiled `lk_sf_verify_env_pinned` returns `ok ≠ 0#32`, dynamically proves
`ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins` (AND preserves `lkEnvCovPinsCacheSound` across cache
updates)! -/
theorem v2Kissat_verifyEnvPinned_sound {M : Nat} {rt envP envVer pins np : BitVec 64}
    {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat} {A_tot : AllocMap}
    {S_okRoot : BitVec 64 → Prop}
    {pes : List PinEntryTuple} {mvPins : List UnivPinSpec}
    {H : LkHeapMap} {mEnv m : Mem 64} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hPinsDen : PinsDen lkDecodeModel (H, AllocMap.empty) pes mvPins)
    (hNoMd : ∀ p ∈ mvPins, LkConstInfoNoMData p.expected)
    (hAlg : LkAlgHeapInvLe M H R_tot)
    (hAllocCl : LkMpzAllocClosedOn H S_okRoot)
    (hEnvSub : ∀ q, 0 < R_env q → S_okRoot q)
    (hPinsSub : ∀ pe ∈ pes, S_okRoot pe.2.1)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins np pes mvPins mEnv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (mEnv' m' : Mem 64),
      lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins np pes mvPins mEnv' →
      (∀ q, q ∈ mEnv → q ∈ mEnv') →
      (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedRealSpec (rt, envP, pins, np, ()) Q m := by
  obtain ⟨es, cap, upGen, qi, slots, Rem, henv0, hlen, hCapOk, hOcc,
    hmFix, hmSlots, hRepEnv⟩ := ksx_envCov_split_cells hmEnv
  have hmLiftEnv : ∀ {P : Mem 64 → Prop} {mX : Mem 64} {RX : Mem 64 → Prop},
      P mEnv → (Eq mEnv ⋆ RX) mX → (P ⋆ RX) mX := fun hP hmX =>
    sep_mono (P := Eq mEnv) (fun _ h => h ▸ hP) hmX
  have hmCells0 := hmLiftEnv hmFix (by fperm hm)
  dsimp only [lkSfVerifyEnvPinnedRealSpec, lkSfVerifyEnvPinnedSpec, lkCps]
  rw [ite_eq_right (fun h => h.elim hrt0 henv0)]
  refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  by_cases hpn : pins = 0#64 ∨ np = 0#64
  · rw [ite_eq_left hpn]
    exact hOut 0#32 mEnv m hmEnv hCache (fun _ h => h) (fun h => absurd rfl h) hm
  rw [ite_eq_right hpn]; have ⟨hpins0, hnp0⟩ := not_or.mp hpn
  have hnpLe65 : (65535#64 : BitVec 64).ult np = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [show (65535#64 : BitVec 64).toNat = 65535 from rfl]; omega
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hAlg (by fperm hm)
  have hBackTZ : ∀ rgs' (RX : Mem 64 → Prop) m',
      (MultiHeapInv rt rgs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObjOk ⋆ Eq mObjBad ⋆ RX) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ RX) m' := fun rgs' RX m' hm' =>
    hRepackSp rgs' RX m' (by framecalc using hm')
  have hSlow : ∀ (pinKey : BitVec 64),
      lkSfVerifyEnvPinnedSlow lkEnvPinsCacheSetSpec c0MheapMallocSpec c0MheapFreeSpec
        lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec rt envP pins np pinKey m Q := by
    intro pinKey
    let RtKeep : Mem 64 → Prop :=
      lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mEnv ⋆
      univPinArrayMem pins pes ⋆ F
    refine ⟨w.regs, w.live, RtKeep, by dsimp only [RtKeep]; framecalc using hmSp,
      fun raw m1 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨regs', rawCap, _, hraw0, _, hcapGe, _, _, _, hfitRaw, hrawNone, hm1⟩
    · dsimp only; rw [ite_eq_left rfl]
      exact hOut 0#32 mEnv m1 hmEnv hCache (fun _ h => h) (fun h => absurd rfl h)
        (by have h := hBackTZ w.regs (Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F) m1
              (by dsimp only [RtKeep] at hm1; framecalc using hm1); fperm h)
    dsimp only; rw [ite_eq_right hraw0]
    have h2072 : (2072#64 : BitVec 64).toNat = 2072 := rfl; rw [h2072] at hcapGe
    have hspCap := ksx_region_split (p := raw) (n1 := 2072) (n2 := rawCap - 2072) (n := rawCap)
      (by omega) (by omega) (by fperm hm1 : (region raw rawCap ⋆ _) m1)
    have hsp24 := ksx_region_split (p := raw) (n1 := 24) (n2 := 2048) (n := 2072)
      (by decide) (by omega) (by fperm hspCap : (region raw 2072 ⋆ _) m1)
    obtain ⟨wsHdr, hwsHL, hm1a⟩ := ksx_region_split_u64s (a := raw) (n := 3) (by omega)
      (by fperm hsp24)
    rcases wsHdr with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> try (simp at hwsHL)
    simp only [array64, sep_emp, BitVec.add_assoc] at hm1a
    refine ⟨w0, w1, w2, _, by unfold lkSfWorklistMem; framecalc using hm1a, fun m2 hm2 => ?_⟩
    obtain ⟨wsP, hwsPL, hm2p⟩ := ksx_region_split_u64s (a := raw + 24#64) (n := 256)
      (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega)
      (by fperm hm2 : (region (raw + 24#64) (256 * 8) ⋆ _) m2)
    have hm2w : (worklistMem raw (raw + 24#64) 128#64 65536#64 wsP ⋆
        MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
        region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) m2 := by
      unfold lkSfWorklistMem at hm2p; unfold worklistMem; dsimp only [RtKeep] at hm2p ⊢
      framecalc using hm2p
    let psTriples := pes.map fun e => (e.1, e.2.1, e.2.2.1)
    refine ⟨psTriples, by simp [psTriples, hpesLen], by omega, ?_⟩
    have hAfterLoop : ∀ (ok : BitVec 32) (ws' : List (BitVec 64)) (m3 : Mem 64),
        ws'.length = 256 →
        (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvPinsMatch lkenv mvPins) →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 ws' ⋆
         MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
         region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) m3 →
        lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
          if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
            lkCps lkEnvPinsCacheSetSpec (envP, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
          else Q (ok, ()) m4) m3 := by
      intro ok ws' m3 hwsL' hOkMatch hm3
      unfold worklistMem at hm3
      have hreg24 := ksx_array64_to_region (a := raw) (vs := [raw + 24#64, 128#64, 65536#64])
        (by simp; omega)
        (show (array64 raw [raw + 24#64, 128#64, 65536#64] ⋆ _) m3 by
          simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm3)
      have hreg2048 := ksx_array64_to_region (a := raw + 24#64) (vs := ws')
        (by rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
                Nat.mod_eq_of_lt (by omega), hwsL']; omega)
        (show (array64 (raw + 24#64) ws' ⋆ _) m3 by framecalc using hreg24)
      rw [hwsL'] at hreg2048
      have hreg2072 := ksx_region_merge (p := raw) (n1 := 24) (n2 := 2048) (by omega)
        (by fperm hreg2048)
      have hregFull := ksx_region_merge (p := raw) (n1 := 2072) (n2 := rawCap - 2072) (by omega)
        (by fperm hreg2072)
      rw [Nat.add_sub_of_le hcapGe] at hregFull
      refine ⟨regs', w.live.insert raw rawCap, RtKeep, ?_⟩
      rw [ite_eq_right hraw0]
      refine ⟨rawCap, AllocMap.insert_self _ _ _,
        by dsimp only [RtKeep] at hregFull ⊢; framecalc using hregFull,
        fun regs'' m4 _ hm4 => ?_⟩
      have her : AllocMap.erase (w.live.insert raw rawCap) raw = w.live := by
        funext q; by_cases hq : q = raw
        · subst hq; simp [AllocMap.erase, hrawNone]
        · simp [AllocMap.erase, AllocMap.insert, hq]
      rw [her] at hm4
      have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
          univPinArrayMem pins pes ⋆ F) m4 := by
        have h := hBackTZ regs'' (Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F) m4
          (by dsimp only [RtKeep] at hm4; framecalc using hm4)
        fperm h
      dsimp only
      by_cases hset : ok ≠ 0#32 ∧ pinKey ≠ 0#64
      · rw [ite_eq_left hset]; dsimp only [lkEnvPinsCacheSetSpec, lkCps]; rw [ite_eq_right henv0]
        have hmCells4 := hmLiftEnv hmFix (by fperm hm4')
        refine ⟨0#64, _, by framecalc using hmCells4, ?_⟩
        rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
        rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hset.2 h; exact hnp0 h
                             exact absurd h (by rw [hnpLe65]; decide))]
        refine ⟨qi, upGen, _, by framecalc using hmCells4, ?_⟩
        by_cases hcv0 : (qi &&& 0x100#32) = 0#32
        · rw [ite_eq_left hcv0]; exact hOut ok mEnv m4 hmEnv hCache (fun _ h => h) hOkMatch hm4'
        · rw [ite_eq_right hcv0]; intro m5 hm5
          let fl' := ((qi &&& 0xFFFF#32) ||| 0x200#32) ||| (np.setWidth 32 <<< 16#32)
          obtain ⟨mEnv', mR5, hu5, hd5, hmE5, hmR5⟩ := sep_iff.mp
            (by fperm hm5 : ((cell64 envP es ⋆ cell64 (envP + 8#64) cap ⋆
              cell (t := i32) (envP + 32#64) fl' ⋆ cell64 (envP + 40#64) envVer ⋆
              cell64 (envP + 48#64) 0#64 ⋆ cell64 (envP + 56#64) pinKey ⋆ Rem) ⋆ _) m5)
          obtain ⟨hCov', hDom'⟩ := hRepEnv fl' pinKey mEnv' (ksx_qi_bit0_eq qi np) hmE5
          have hCache' : lkEnvCovPinsCacheSound lkenv envP pins np pes mvPins mEnv' :=
            fun _ _ _ _ _ _ _ _ _ _ => (hOkMatch hset.1).2
          have hm5' : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
              univPinArrayMem pins pes ⋆ F) m5 := by
            have h := sep_iff.mpr ⟨mEnv', mR5, hu5, hd5, rfl, hmR5⟩; fperm h
          exact hOut ok mEnv' m5 hCov' hCache' hDom' hOkMatch hm5'
      · rw [ite_eq_right hset]
        exact hOut ok mEnv m4 hmEnv hCache (fun _ h => h) hOkMatch hm4'
    have hpesEq : pes.length = mvPins.length := hPinsDen.1
    have hGotNotRefl : ∀ {p0 : BitVec 64} {ci0 : LkConstInfo},
        LiveCInfoIn H p0 ci0 → ∀ iv, ci0 = .inductInfo iv → iv.isReflexive = false := by
      intro p0 ci0 hci0 iv hEq; subst hEq
      rcases hci0 with ⟨_, _, hRefl, _⟩
      exact hRefl
    have hfuel : ∀ (n idx : Nat), pes.length - idx ≤ n →
        ∀ wsCur mCur, (hle : idx ≤ pes.length) → wsCur.length = 256 →
        (∀ j (hj : j < idx),
          let p := mvPins[j]'(by omega)
          ∃ got, lkenv.find? p.name = some got ∧
            LkPinConstMatch got p.expected p.pinKind ∧
            (∀ iv, got = .inductInfo iv → iv.isReflexive = false)) →
        (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
         MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
         region (raw + 2072#64) (rawCap - 2072) ⋆ RtKeep) mCur →
        lkSfPinLoopSpec lkSfEnvFindLocalSpec lkRoCheckPinEntrySpec envP pins raw idx
          (psTriples.drop idx) mCur (fun (ok, ()) m3 =>
            lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m4 =>
              if ok ≠ 0#32 ∧ pinKey ≠ 0#64 then
                lkCps lkEnvPinsCacheSetSpec (envP, pinKey, np, ()) (fun () m5 => Q (ok, ()) m5) m4
              else Q (ok, ()) m4) m3) := by
      intro n; induction n with
      | zero =>
        intro idx hidx wsCur mCur hle hwsL hPrev hmC
        rw [List.drop_eq_nil_of_le (by dsimp only [psTriples]; rw [List.length_map]; omega)]
        refine hAfterLoop 1#32 wsCur mCur hwsL (fun _ => ⟨rfl, fun p hp => ?_⟩) hmC
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨got, hfd, hpm, hrefl⟩ := hPrev j (by omega)
        exact ⟨got, hfd, hpm, hrefl⟩
      | succ k ih =>
        intro idx hidx wsCur mCur hle hwsL hPrev hmC
        by_cases hlt : idx < pes.length
        · have hltT : idx < psTriples.length := by simpa [psTriples] using hlt
          rw [List.drop_eq_getElem_cons hltT]
          have hpeAt := ksx_pinEntriesAt_of_univPinArray
            (by dsimp only [RtKeep] at hmC; fperm hmC : (univPinArrayMem pins pes ⋆ _) mCur)
          obtain ⟨Rp, hmPin⟩ := ksx_pinEntriesAt_get hltT hpeAt
          rw [Nat.zero_add] at hmPin
          have hElemEq : psTriples[idx]'hltT =
              ((pes[idx]'hlt).1, (pes[idx]'hlt).2.1, (pes[idx]'hlt).2.2.1) := by simp [psTriples]
          rw [hElemEq] at hmPin ⊢
          dsimp only [lkSfPinLoopSpec]
          refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
          obtain ⟨hnmNe, _, _, _, hnmDen, hciExpDen, hPkEq⟩ := hPinsDen.2 idx hlt (by omega)
          dsimp only [lkSfEnvFindLocalSpec, lkCps]
          rw [ite_eq_right (fun h => h.elim henv0 hnmNe)]
          have hmCellsC := hmLiftEnv hmFix (by dsimp only [RtKeep] at hmC; fperm hmC)
          refine ⟨es, cap, _, by framecalc using hmCellsC, ?_⟩
          by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
          · rw [ite_eq_left hloc]
            obtain ⟨_, hpow, hcapLt⟩ := hCapOk hloc.1
            obtain ⟨Rs0, hmSl0⟩ := hmSlots hloc.1
            have hmSlM : ∃ Rs, (lkEnvSlots es (slots.map fun e =>
                ⟨e.name, e.hash, e.cinfo, e.state⟩) ⋆ Rs) mCur := by
              have h1 := hmLiftEnv hmSl0 (by dsimp only [RtKeep] at hmC; fperm hmC)
              exact ⟨_, by fperm h1⟩
            obtain ⟨Rs, hmSl⟩ := hmSlM
            have hmObjC : (Eq mObjOk ⋆ Eq mObjBad ⋆
              (worklistMem raw (raw + 24#64) 128#64 65536#64 wsCur ⋆
                MultiHeapInv rt regs' (w.live.insert raw rawCap) ⋆
                region (raw + 2072#64) (rawCap - 2072) ⋆ lkRtMetaMem rt w.rm ⋆
                lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                Eq mEnv ⋆ univPinArrayMem pins pes ⋆ F)) mCur := by
              dsimp only [RtKeep] at hmC; framecalc using hmC
            let slotsS : List LkEnvSlot := slots.map fun e => ⟨e.name, e.hash, e.cinfo, e.state⟩
            have hSlOcc : ∀ (j : Nat) (hj : j < slotsS.length),
                ((slotsS[j]'hj).state &&& 3#64) = 1#64 →
                HeapReach H (rcSupp R_env) (slotsS[j]'hj).cinfo ∧
                ∃ (nm : LkName) (ci : LkConstInfo),
                  LiveNameIn H (slotsS[j]'hj).name nm ∧ (slotsS[j]'hj).hash = nm.hash ∧
                  LiveCInfoIn H (slotsS[j]'hj).cinfo ci ∧ lkenv.find? nm = some ci := by
              intro j hj hst
              have hj' : j < slots.length := by simpa [slotsS] using hj
              have hst' : ((slots[j]'hj').state &&& 3#64) = 1#64 := by simpa [slotsS] using hst
              obtain ⟨_, hrcCi, nm, ci, hnm, hh, hci, _, hfind⟩ :=
                hOcc (slots[j]'hj') (List.getElem_mem hj') hst'
              exact ⟨by simpa [slotsS] using hrcCi, nm, ci, by simpa [slotsS] using hnm,
                by simpa [slotsS] using hh, by simpa [slotsS] using hci, hfind⟩
            let kns : Nat → Option LkName := fun j =>
              if hj : j < slotsS.length then
                if hst : ((slotsS[j]'hj).state &&& 3#64) = 1#64 then
                  some (hSlOcc j hj hst).2.choose
                else none
              else none
            have hMeta : LkEnvSlotsMeta mCur slotsS kns := fun j hj hst => by
              obtain ⟨_, hnm, _, _, _⟩ := (hSlOcc j hj hst).2.choose_spec
              have hup := plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjC hnm
              exact ⟨_, by simp [kns, hj, hst], UpNameAt.ne_zero hup, hup⟩
            refine ⟨slotsS, kns, (mvPins[idx]'(by omega)).name, Rs, hpow, hcapLt,
              by simpa [slotsS] using hlen, hmSl,
              plug_liveName_to_upNameAt hRoOk hBad hAlg.2.2.2.2.1 hmObjC hnmDen.2, hMeta, ?_⟩
            cases hfs : lkEnvFindSlot slotsS kns (mvPins[idx]'(by omega)).name.hash
                (mvPins[idx]'(by omega)).name (cap - 1#64)
                ((mvPins[idx]'(by omega)).name.hash &&& (cap - 1#64)) cap.toNat with
            | none =>
              dsimp only; rw [ite_eq_left rfl]
              exact hAfterLoop 0#32 wsCur mCur hwsL (fun h => absurd rfl h) hmC
            | some j =>
              dsimp only
              obtain ⟨hjLt, hjSt, hKnsJ⟩ := ksx_envFindSlot_some_props hfs
              have hgetEq : slotsS[j]! = slotsS[j]'hjLt := by
                rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjLt]; rfl
              rw [hgetEq]
              have hNmEqJ : (hSlOcc j hjLt hjSt).2.choose = (mvPins[idx]'(by omega)).name := by
                simp only [kns, hjLt, hjSt, ↓reduceDIte, Option.some.injEq] at hKnsJ; exact hKnsJ
              obtain ⟨gotCiVal, _, _, hGotCi, hGotFind⟩ := (hSlOcc j hjLt hjSt).2.choose_spec
              have hGotReach := (hSlOcc j hjLt hjSt).1
              rw [hNmEqJ] at hGotFind
              have hGotNe0 : (slotsS[j]'hjLt).cinfo ≠ 0#64 := by
                cases gotCiVal with
                | axInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | defnInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | thmInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | opaqueInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | quotInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | inductInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | ctorInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
                | recInfo _ => rcases hGotCi with ⟨_, hc, _⟩; exact hc.1
              rw [ite_eq_right hGotNe0]
              refine ⟨⟨_, by framecalc using hmPin⟩, ?_⟩
              have hGotCiOk : LiveCInfoIn (lkHeapGoodMpz H) (slotsS[j]'hjLt).cinfo gotCiVal :=
                plug_liveCInfo_to_goodMpz_reach hAlg.1 hAllocCl
                  (heapReach_mono_root hEnvSub _ hGotReach) hGotCi
              have hExpCiOk : LiveCInfoIn (lkHeapGoodMpz H) (pes[idx]'hlt).2.1
                  (mvPins[idx]'(by omega)).expected :=
                plug_liveCInfo_to_goodMpz hAlg.1 hAllocCl
                  (hPinsSub (pes[idx]'hlt) (List.getElem_mem hlt)) hciExpDen.2
              refine ⟨mObjOk, lkConstInfoToRo gotCiVal,
                lkConstInfoToRo (mvPins[idx]'(by omega)).expected,
                raw + 24#64, 128#64, 65536#64, wsCur, _,
                lkDecodeObjsRo_roConstInfo hRoOk hGotCiOk,
                lkDecodeObjsRo_roConstInfo hRoOk hExpCiOk,
                hraw0, by rw [hwsL]; decide, by decide,
                by dsimp only [RtKeep] at hmC; framecalc using hmC,
                fun pok ws' m2 hwsL' hPokTrue hPokOr hm2 => ?_⟩
              dsimp only
              by_cases hpok : pok = 0#32
              · rw [ite_eq_left hpok]
                exact hAfterLoop 0#32 ws' m2 (by omega) (fun h => absurd rfl h)
                  (by dsimp only [RtKeep]; framecalc using hm2)
              · rw [ite_eq_right hpok]
                have hpok1 : pok = 1#32 := hPokOr.resolve_left hpok
                have hRoTrue := hPokTrue hpok1
                have hltM : idx < mvPins.length := by omega
                have hPkBv : (pes[idx]'hlt).2.2.1 =
                    BitVec.ofNat 32 (mvPins[idx]'hltM).pinKind := by
                  apply BitVec.eq_of_toNat_eq
                  rw [hPkEq, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by rw [← hPkEq]; exact (pes[idx]'hlt).2.2.1.isLt)]
                rw [hPkBv] at hRoTrue
                have hMatchCur : LkPinConstMatch gotCiVal (mvPins[idx]'hltM).expected
                    (mvPins[idx]'hltM).pinKind :=
                  roCheckPinEntryPure_lkConstInfo_sound
                    (by rw [← hPkEq]; exact (pes[idx]'hlt).2.2.1.isLt)
                    (hNoMd _ (List.getElem_mem hltM)) hRoTrue
                refine ih (idx + 1) (by omega) ws' m2 (by omega) (by omega)
                  (fun j' hj' => ?_) (by dsimp only [RtKeep]; framecalc using hm2)
                by_cases hlt' : j' < idx
                · exact hPrev j' hlt'
                · have hjEq : j' = idx := by omega
                  subst hjEq; exact ⟨gotCiVal, hGotFind, hMatchCur, hGotNotRefl hGotCi⟩
          · rw [ite_eq_right hloc]; rw [ite_eq_left rfl]
            exact hAfterLoop 0#32 wsCur mCur hwsL (fun h => absurd rfl h) hmC
        · rw [List.drop_eq_nil_of_le (by dsimp only [psTriples]; rw [List.length_map]; omega)]
          refine hAfterLoop 1#32 wsCur mCur hwsL (fun _ => ⟨rfl, fun p hp => ?_⟩) hmC
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          obtain ⟨got, hfd, hpm, hrefl⟩ := hPrev j (by omega)
          exact ⟨got, hfd, hpm, hrefl⟩
    exact hfuel pes.length 0 (by omega) wsP m2 (Nat.zero_le _) hwsPL
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) hm2w
  dsimp only [lkEnvCleanValidSpec]; rw [ite_eq_right henv0]
  refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
  refine ⟨qi, _, by framecalc using hmCells0, ?_⟩
  by_cases hcv : (if (qi &&& 0x100#32) ≠ 0#32 then 1#32 else 0#32) ≠ 0#32 ∧
      np.ule 65535#64 = true
  · rw [ite_eq_left hcv]
    refine ⟨pes.map fun e => (e.1, e.2.1, e.2.2.1), by simp [hpesLen],
      ksx_pinEntriesAt_of_univPinArray (by fperm hm), ?_⟩
    dsimp only [lkEnvPinsCacheHitSpec]; rw [ite_eq_right henv0]
    refine ⟨0#64, _, by framecalc using hmCells0, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    have hpkNe : lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1)) ≠ 0#64 := by
      intro hz; unfold lkSfPinsDigest at hz
      have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) hz; simp at hb
    rw [ite_eq_right (by intro h; rcases h with h | h | h; exact hpkNe h; exact hnp0 h
                         exact absurd h (by rw [hnpLe65]; decide))]
    refine ⟨qi, _, by framecalc using hmCells0, ?_⟩
    by_cases hfl : (qi &&& 0x100#32) = 0#32 ∨ (qi &&& 0x200#32) = 0#32
    · rw [ite_eq_left hfl]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hfl]
    by_cases hcnt : (qi >>> 16#32).zeroExtend 64 ≠ np
    · rw [ite_eq_left hcnt]; rw [ite_eq_right (by decide)]; exact hSlow _
    rw [ite_eq_right hcnt]
    refine ⟨upGen, _, by framecalc using hmCells0, ?_⟩
    by_cases hhit : upGen = lkSfPinsDigest pins (pes.map fun e => (e.1, e.2.1, e.2.2.1))
    · rw [ite_eq_left hhit]; rw [ite_eq_left (by decide)]
      have ⟨h100, h200⟩ := not_or.mp hfl
      have hPinM := hCache qi upGen _ _ (by fperm hmFix) (by fperm hmFix) h100 h200
        (Classical.not_not.mp hcnt) hhit
      exact hOut 1#32 mEnv m hmEnv hCache (fun _ h => h) (fun _ => ⟨rfl, hPinM⟩) hm
    · rw [ite_eq_right hhit]; rw [ite_eq_right (by decide)]; exact hSlow _
  · rw [ite_eq_right hcv]; exact hSlow 0#64

/-- **`mv_kissat_cic` (`workCap = 8192`, `stubRet = 20`) Corollary of
`v2Kissat_verifyEnvPinned_sound`:**
whenever `lk_sf_verify_env_pinned` returns `ok ≠ 0#32`, proves BOTH
`LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20)` AND
`lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)`! -/
theorem v2Kissat_verifyEnvPinned_kwPinBlob_sound {M : Nat} {rt envP envVer pins : BitVec 64}
    {lkenv : LkEnv} {R_env R_tot : BitVec 64 → Nat} {A_tot : AllocMap}
    {S_okRoot : BitVec 64 → Prop} {pes : List PinEntryTuple}
    {H : LkHeapMap} {mEnv m : Mem 64} {F : Mem 64 → Prop} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hpesLen : pes.length = 12)
    (hPinsDen : PinsDen lkDecodeModel (H, AllocMap.empty) pes
      ((kwPinBlob kissatWorkCap8K 20).pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩))
    (hAlg : LkAlgHeapInvLe M H R_tot)
    (hAllocCl : LkMpzAllocClosedOn H S_okRoot)
    (hEnvSub : ∀ q, 0 < R_env q → S_okRoot q)
    (hPinsSub : ∀ pe ∈ pes, S_okRoot pe.2.1)
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCache : lkEnvCovPinsCacheSound lkenv envP pins 12#64 pes
      ((kwPinBlob kissatWorkCap8K 20).pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩) mEnv)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv ⋆
           univPinArrayMem pins pes ⋆ F) m)
    (hOut : ∀ (ok : BitVec 32) (mEnv' m' : Mem 64),
      lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv' →
      lkEnvCovPinsCacheSound lkenv envP pins 12#64 pes
        ((kwPinBlob kissatWorkCap8K 20).pins.map fun p => ⟨p.name, p.expected, p.pinKind⟩) mEnv' →
      (∀ q, q ∈ mEnv → q ∈ mEnv') →
      (ok ≠ 0#32 → ok = 1#32 ∧ LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20) ∧
        lkSfEnvPassesPins lkenv (kwPinSpecs kissatWorkCap8K 20)) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot ⋆ Eq mEnv' ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      Q (ok, ()) m') :
    lkCps lkSfVerifyEnvPinnedRealSpec (rt, envP, pins, 12#64, ()) Q m :=
  v2Kissat_verifyEnvPinned_sound hrt0 (by decide) hpesLen hPinsDen
    (fun p hp => by
      rcases List.mem_map.mp hp with ⟨bp, hbp, rfl⟩
      exact ((kwPinSpecs_noMData_and_not_refl kissatWorkCap8K 20).2.2.2 bp hbp).1)
    hAlg hAllocCl hEnvSub hPinsSub hmEnv hCache hm
    fun ok mEnv' m' hCov' hC' hDom' hOk hm' =>
      hOut ok mEnv' m' hCov' hC' hDom' (fun hne => by
        obtain ⟨h1, hpm⟩ := hOk hne
        have hbm : LkEnvBlobPinsMatch lkenv (kwPinBlob kissatWorkCap8K 20) :=
          lkEnvPinsMatch_iff_blob.mp hpm
        exact ⟨h1, hbm, lkEnvBlobPinsMatch_kwPinBlob_to_passesPins hbm⟩) hm'

end

#assert_std3 v2Kissat_nb5RunBin_sound
#assert_std3 lkEnvCovPinsCacheSound
#assert_std3 v2Kissat_verifyEnvPinned_sound
#assert_std3 v2Kissat_verifyEnvPinned_kwPinBlob_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2KissatSoundCbExec
