/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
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
meta import LeanQbe.T.Examples.LeanKernel.Env.AddDecl
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2

/-!
# V2 Sound Step Leaf Close — Unconditional `hGdSound` & `hS3Sound` Compiled Gate Discharges
(`SingleFile/UnivV2SoundStepLeafCloseGates`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Exact-`live` `LkLiveHeapInvCoreAt` & Same-Memory Determinism:**
   - `LkLiveHeapInvCoreAt rt H live` splits into `MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
     Eq mObj` (`LkCoreObjsRo H mObj`), automatically preserving `SfScratchOwned (sfScratchOwn rt)`
     across every `MultiHeapInv`-only temporary allocation/free!
   - `lkEnvDataReflectsLkEnv_of_lkEnvLiveMem` & `lkDeclStd3GateOk_transfer_same_mem`: prove
     `LkEnvDataReflectsLkEnv` and transfer `LkDeclStd3GateOk` between `st.1` (`lkDecodeModel.inv`)
     and `H` (`LkLiveHeapInvCore`) on the same memory `m` with `0` extra hypotheses!
2. **Unconditional `hGdSound` Discharge (`sfV2Leaf_hGdSound_discharged`, `0` Extra Hyps!):**
   - Proves compiled C0 WPs for all 4 `lkSfV2GuardSrc_fns` directly on `LkLiveHeapInvCoreAt rt H
     live ⋆ R`, lifts `lkSfV2DeclDepthNoMDataCoreSpec` into `foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns`
     (`sfV2AdPre_has_decl_depth_core`), and discharges the EXACT `hGdSound` obligation of
     `UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed` for
     **arbitrary** `RoFrame` and `F0` (with `H1 = H0`, `F1 = F0`, `SfScratchOwned` preserved)!
3. **Unconditional `hS3Sound` Discharges (`sfV2Leaf_hS3Sound_nonQuot_discharged`,
   `sfV2Leaf_hS3Sound_all7_discharged`):**
   - Discharges `hS3Sound` unconditionally (`0` extra hyps!) for ALL 6 non-`.quotDecl` declaration
     kinds directly on `UnivV2CapstoneSoundStepTop`'s exact signature (`m2 = m1`, zero body re-walk
     via `v2PreDeclHooks_conj`!).
   - Discharges `hS3Sound` unconditionally (`0` extra hyps!) for ALL 7/7 declaration kinds
     (INCLUDING `.quotDecl`!) whenever `sfTcStateInitMem ⋆ RoFrame` is separated from
     `lkDecodeModel.inv ⋆ envD.mem` (the exact real driver-loop memory decomposition!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseGates

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.EngineWpFullCic
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeDec
open UnivAddDeclOwned UnivAddDeclIndWpBase
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5 sfLiveTree)
open UnivV2DriverBodyCloseChain
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivV2IndObsBase
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates UnivV2CapstoneSoundStepCore
open UnivV2SoundStepLeafCloseDet
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SoundStepLeafCloseGates leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

public section

/-! ## 2. `LkLiveHeapInvCoreAt`-Framed Guard WPs & Unconditional `hGdSound` Discharge (`0` Hyps!) -/

/-- Exact read-only WP contract for `lk_sf_v2_name_depth_ok` over `LkCoreObjsRo`. -/
@[expose] def lkSfV2NameDepthOkCoreSpec : Spec [i64, i64] [i32] :=
  fun (nm, maxDepth, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObj : Mem 64) (nmV : LkName) (R : Mem 64 → Prop),
      LkCoreObjsRo H mObj ∧ LiveNameIn H nm nmV ∧ (Eq mObj ⋆ R) m ∧
      Q (if lkNameDepth nmV ≤ maxDepth.toNat then 1#32 else 0#32, ()) m

/-- `LkLiveHeapInvCoreAt`-framed WP contract for `lk_sf_v2_expr_depth_no_mdata`: preserves exact
`(H, live)` AND arbitrary caller frame `R` (so `SfScratchOwned` is preserved automatically!). -/
@[expose] def lkSfV2ExprDepthNoMDataCoreSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, e, maxDepth, ()) m Q _ =>
    if rt = 0#64 then Q (0#32, ()) m
    else
      ∃ (H : LkHeapMap) (live : AllocMap) (eV : LkExpr) (R : Mem 64 → Prop),
        LiveExprIn H e eV ∧ (LkLiveHeapInvCoreAt rt H live ⋆ R) m ∧
        ∀ (rc : BitVec 32) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (rc = 1#32 → LkExprGuardOk maxDepth.toNat 0 eV) →
          (LkLiveHeapInvCoreAt rt H live ⋆ R) m' → Q (rc, ()) m'

/-- `LkLiveHeapInvCoreAt`-framed WP contract for `lk_sf_v2_cval_depth_no_mdata`. -/
@[expose] def lkSfV2CValDepthNoMDataCoreSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, cval, maxDepth, ()) m Q _ =>
    ∃ (H : LkHeapMap) (live : AllocMap) (cv : LkConstantVal) (R : Mem 64 → Prop),
      rt ≠ 0#64 ∧
      LkConstantVal.Realizes H LkPersistMap.empty cv cval ∧
      (LkLiveHeapInvCoreAt rt H live ⋆ R) m ∧
      ∀ (rc : BitVec 32) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
        (rc = 1#32 → LkCValGuardOk maxDepth.toNat cv) →
        (LkLiveHeapInvCoreAt rt H live ⋆ R) m' → Q (rc, ()) m'

/-- `LkLiveHeapInvCoreAt`-framed WP contract for `lk_sf_v2_decl_depth_no_mdata`: preserves exact
`(H, live)` AND arbitrary caller frame `R`, discharging `hGdSound` unconditionally! -/
@[expose] def lkSfV2DeclDepthNoMDataCoreSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, decl, maxDepth, ()) m Q _ =>
    if rt = 0#64 ∨ decl = 0#64 ∨ maxDepth = 0#64 then Q (0#32, ()) m
    else
      ∃ (H : LkHeapMap) (live : AllocMap) (d : LkDecl) (R : Mem 64 → Prop),
        LiveDeclIn H decl d ∧ (LkLiveHeapInvCoreAt rt H live ⋆ R) m ∧
        ∀ (rc : BitVec 32) (m' : Mem 64),
          (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
          (rc = 1#32 → LkDeclGuardOk maxDepth.toNat d) →
          (LkLiveHeapInvCoreAt rt H live ⋆ R) m' → Q (rc, ()) m'

end

private def cWlSize : List (LkExpr × Nat) → Nat
  | [] => 0
  | (e, _) :: tl => lkExprTreeSize e + cWlSize tl

private theorem cWlSize_append (a b : List (LkExpr × Nat)) :
    cWlSize (a ++ b) = cWlSize a + cWlSize b := by
  induction a with
  | nil => simp [cWlSize]
  | cons x xs ih => simp [cWlSize, ih, Nat.add_assoc]

private def cStkInv (H : LkHeapMap) (xs : List (BitVec 64)) (wl : List (LkExpr × Nat)) : Prop :=
  ∃ (hxs : xs.length = 512) (hwl : wl.length ≤ 256),
    ∀ i (hi : i < wl.length),
      LiveExprIn H (xs[2 * i]'(by omega)) (wl[i]'hi).1 ∧
      xs[2 * i + 1]'(by omega) = BitVec.ofNat 64 (wl[i]'hi).2 ∧
      (wl[i]'hi).2 < 2 ^ 64

private theorem cStkInv_pop {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {curV : LkExpr} {depN : Nat}
    (h : cStkInv H xs (wl0 ++ [(curV, depN)])) :
    cStkInv H xs wl0 ∧
    LiveExprIn H (xs[2 * wl0.length]'(by obtain ⟨hl, hw, _⟩ := h; simp at hw; omega)) curV ∧
    xs[2 * wl0.length + 1]'(by obtain ⟨hl, hw, _⟩ := h; simp at hw; omega) =
      BitVec.ofNat 64 depN ∧ depN < 2 ^ 64 := by
  obtain ⟨hl, hw, hall⟩ := h
  have hw0 : wl0.length < 256 := by simp at hw; omega
  have htop := hall wl0.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at htop
  refine ⟨⟨hl, by omega, fun i hi => ?_⟩, htop⟩
  have h1 := hall i (by simp; omega)
  rwa [List.getElem_append_left hi] at h1

private theorem cStkInv_push1 {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {p1 : BitVec 64} {e1 : LkExpr} {nd : Nat}
    (h : cStkInv H xs wl0) (hcap : wl0.length + 1 ≤ 256)
    (he1 : LiveExprIn H p1 e1) (hnd : nd < 2 ^ 64) :
    cStkInv H ((xs.set (2 * wl0.length) p1).set (2 * wl0.length + 1) (BitVec.ofNat 64 nd))
      (wl0 ++ [(e1, nd)]) := by
  obtain ⟨hl, hw, hall⟩ := h
  refine ⟨by simp [hl], by simp; omega, fun i hi => ?_⟩
  by_cases hilt : i < wl0.length
  · have h1 := hall i hilt
    simp only [List.getElem_append_left hilt,
      List.getElem_set_ne (by omega : 2 * wl0.length + 1 ≠ 2 * i),
      List.getElem_set_ne (by omega : 2 * wl0.length ≠ 2 * i),
      List.getElem_set_ne (by omega : 2 * wl0.length + 1 ≠ 2 * i + 1),
      List.getElem_set_ne (by omega : 2 * wl0.length ≠ 2 * i + 1)]
    exact h1
  · have hieq : i = wl0.length := by simp at hi; omega
    subst hieq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.getElem_set_ne (by omega : 2 * wl0.length + 1 ≠ 2 * wl0.length),
      List.getElem_set_self]
    exact ⟨he1, trivial, hnd⟩

private theorem cStkInv_push2 {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {p1 p2 : BitVec 64} {e1 e2 : LkExpr} {nd : Nat}
    (h : cStkInv H xs wl0) (hcap : wl0.length + 2 ≤ 256)
    (he1 : LiveExprIn H p1 e1) (he2 : LiveExprIn H p2 e2) (hnd : nd < 2 ^ 64) :
    cStkInv H
      ((((xs.set (2 * wl0.length) p1).set (2 * wl0.length + 1) (BitVec.ofNat 64 nd)).set
        (2 * (wl0.length + 1)) p2).set (2 * (wl0.length + 1) + 1) (BitVec.ofNat 64 nd))
      (wl0 ++ [(e1, nd), (e2, nd)]) := by
  simpa [List.append_assoc] using
    cStkInv_push1 (cStkInv_push1 h (by omega) he1 hnd) (by simp; omega) he2 hnd

private theorem cStkInv_push3 {H : LkHeapMap} {xs : List (BitVec 64)}
    {wl0 : List (LkExpr × Nat)} {p1 p2 p3 : BitVec 64} {e1 e2 e3 : LkExpr} {nd : Nat}
    (h : cStkInv H xs wl0) (hcap : wl0.length + 3 ≤ 256)
    (he1 : LiveExprIn H p1 e1) (he2 : LiveExprIn H p2 e2) (he3 : LiveExprIn H p3 e3)
    (hnd : nd < 2 ^ 64) :
    cStkInv H
      ((((((xs.set (2 * wl0.length) p1).set (2 * wl0.length + 1) (BitVec.ofNat 64 nd)).set
        (2 * (wl0.length + 1)) p2).set (2 * (wl0.length + 1) + 1) (BitVec.ofNat 64 nd)).set
        (2 * (wl0.length + 2)) p3).set (2 * (wl0.length + 2) + 1) (BitVec.ofNat 64 nd))
      (wl0 ++ [(e1, nd), (e2, nd), (e3, nd)]) := by
  simpa [List.append_assoc] using
    cStkInv_push1 (cStkInv_push2 h (by omega) he1 he2 hnd) (by simp; omega) he3 hnd

private theorem c_bv64_off_shl1 (k : Nat) (hk : k < 256) :
    ((BitVec.ofNat 64 k <<< 1) * 8) = BitVec.ofNat 64 (8 * (2 * k)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_off_shl1_p1 (k : Nat) (hk : k < 256) :
    (((BitVec.ofNat 64 k <<< 1) + 1) * 8) = BitVec.ofNat 64 (8 * (2 * k + 1)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_off_p1_shl1 (k : Nat) (hk : k + 1 < 256) :
    (((BitVec.ofNat 64 k + 1) <<< 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 1))) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_off_p1_shl1_p1 (k : Nat) (hk : k + 1 < 256) :
    ((((BitVec.ofNat 64 k + 1) <<< 1) + 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 1) + 1)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_off_p2_shl1 (k : Nat) (hk : k + 2 < 256) :
    (((BitVec.ofNat 64 k + 2) <<< 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 2))) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_off_p2_shl1_p1 (k : Nat) (hk : k + 2 < 256) :
    ((((BitVec.ofNat 64 k + 2) <<< 1) + 1) * 8) = BitVec.ofNat 64 (8 * (2 * (k + 2) + 1)) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_ofNat_add (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_bv64_ofNat_sub1 (k : Nat) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 (k + 1) - 1#64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; wnf; omega
private theorem c_allocMap_insert_erase (am : AllocMap) (p : BitVec 64) (c : Nat)
    (hnone : am p = none) : AllocMap.erase (AllocMap.insert am p c) p = am := by
  funext q; by_cases h : q = p
  · subst h; simp [AllocMap.erase, hnone]
  · rw [AllocMap.erase_ne _ h, AllocMap.insert_ne _ h]
private theorem c_maxD_sub1 (maxD : BitVec 64) (hpos : 0 < maxD.toNat) :
    (maxD - 1).toNat = maxD.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ maxD.toNat; omega)]; rfl

private theorem c_wp_stk_pair0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {raw val nd : BitVec 64} {xs : List (BitVec 64)} {FL : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k < 256) (hxs : xs.length = 512) {cont : Expr Val Cont rs}
    (hm : (array64 raw xs ⋆ FL) m)
    (hk2 : ∀ m', (array64 raw ((xs.set (2 * k) val).set (2 * k + 1) nd) ⋆ FL) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.store (t := i64) (Arg.var val) (Arg.var (raw + (BitVec.ofNat 64 k <<< 1) * 8))
        (.let_ (op2 (OpCode.shl i64) (Arg.var (BitVec.ofNat 64 k)) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var raw) (Arg.var p.1)) fun p =>
          .store (t := i64) (Arg.var nd) (Arg.var p.1) cont)) m := by
  refine wp_store_array64 (base := raw) (xs := xs) (i := 2 * k)
    (by dsimp only [Arg.val]; rw [c_bv64_off_shl1 k hk]) (by omega) hm fun m1 hm1 => ?_
  c0_hsteps_nogrp
  exact wp_store_array64 (base := raw) (xs := xs.set (2 * k) val) (i := 2 * k + 1)
    (by dsimp only [Arg.val]; rw [c_bv64_off_shl1_p1 k hk]) (by simp [hxs]; omega) hm1 hk2

private theorem c_wp_stk_pair1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {raw val nd : BitVec 64} {xs : List (BitVec 64)} {FL : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k + 1 < 256) (hxs : xs.length = 512) {cont : Expr Val Cont rs}
    (hm : (array64 raw xs ⋆ FL) m)
    (hk2 : ∀ m', (array64 raw ((xs.set (2 * (k + 1)) val).set (2 * (k + 1) + 1) nd) ⋆ FL) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.store (t := i64) (Arg.var val) (Arg.var (raw + ((BitVec.ofNat 64 k + 1) <<< 1) * 8))
        (.let_ (op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 k)) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var raw) (Arg.var p.1)) fun p =>
          .store (t := i64) (Arg.var nd) (Arg.var p.1) cont)) m := by
  refine wp_store_array64 (base := raw) (xs := xs) (i := 2 * (k + 1))
    (by dsimp only [Arg.val]; rw [c_bv64_off_p1_shl1 k hk]) (by omega) hm fun m1 hm1 => ?_
  c0_hsteps_nogrp
  exact wp_store_array64 (base := raw) (xs := xs.set (2 * (k + 1)) val) (i := 2 * (k + 1) + 1)
    (by dsimp only [Arg.val]; rw [c_bv64_off_p1_shl1_p1 k hk]) (by simp [hxs]; omega) hm1 hk2

private theorem c_wp_stk_pair2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {raw val nd : BitVec 64} {xs : List (BitVec 64)} {FL : Mem 64 → Prop} {m : Mem 64}
    {k : Nat} (hk : k + 2 < 256) (hxs : xs.length = 512) {cont : Expr Val Cont rs}
    (hm : (array64 raw xs ⋆ FL) m)
    (hk2 : ∀ m', (array64 raw ((xs.set (2 * (k + 2)) val).set (2 * (k + 2) + 1) nd) ⋆ FL) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (.store (t := i64) (Arg.var val) (Arg.var (raw + ((BitVec.ofNat 64 k + 2) <<< 1) * 8))
        (.let_ (op2 (OpCode.add i64) (Arg.var (BitVec.ofNat 64 k)) (Arg.imm 2)) fun p =>
          .let_ (op2 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1)) fun p =>
          .let_ (op2 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8)) fun p =>
          .let_ (op2 (OpCode.add i64) (Arg.var raw) (Arg.var p.1)) fun p =>
          .store (t := i64) (Arg.var nd) (Arg.var p.1) cont)) m := by
  refine wp_store_array64 (base := raw) (xs := xs) (i := 2 * (k + 2))
    (by dsimp only [Arg.val]; rw [c_bv64_off_p2_shl1 k hk]) (by omega) hm fun m1 hm1 => ?_
  c0_hsteps_nogrp
  exact wp_store_array64 (base := raw) (xs := xs.set (2 * (k + 2)) val) (i := 2 * (k + 2) + 1)
    (by dsimp only [Arg.val]; rw [c_bv64_off_p2_shl1_p1 k hk]) (by simp [hxs]; omega) hm1 hk2

private theorem c_expr_of_tag_nm {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e)
    (ht : lkExprTag e = 4#32 ∨ lkExprTag e = 1#32 ∨ lkExprTag e = 2#32) :
    ∃ (nmV : LkName) (nmp : BitVec 64) (tag : Nat) (rest : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag (nmp :: rest) sc ∧ LiveNameIn H nmp nmV ∧
      ∀ maxD dep, dep ≤ maxD → lkNameDepth nmV ≤ maxD → LkExprGuardOk maxD dep e := by
  cases e with
  | fvar nm | mvar nm =>
    rcases he with ⟨nmp, hC, hnm⟩; exact ⟨nm, nmp, _, _, _, hC, hnm, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
  | const nm _ =>
    rcases he with ⟨nmp, _, hC, hnm, _, _⟩
    exact ⟨nm, nmp, _, _, _, hC, hnm, fun _ _ h1 h2 => ⟨h1, h2⟩⟩
  | _ => simp [lkExprTag] at ht

private theorem c_expr_of_tag_binder {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) (ht : lkExprTag e = 6#32 ∨ lkExprTag e = 7#32) :
    ∃ (nmV : LkName) (tyV bV : LkExpr) (nmp typ bp : BitVec 64)
      (tag : Nat) (rest : List (BitVec 64)) (sc : List UInt8),
      LkTwoZoneCtor H LkPersistMap.empty p tag (nmp :: typ :: bp :: rest) sc ∧
      LiveNameIn H nmp nmV ∧ LiveExprIn H typ tyV ∧ LiveExprIn H bp bV ∧
      lkExprTreeSize tyV + lkExprTreeSize bV < lkExprTreeSize e ∧
      ∀ maxD dep, dep < maxD → lkNameDepth nmV ≤ maxD →
        LkExprGuardOk maxD (dep + 1) tyV → LkExprGuardOk maxD (dep + 1) bV →
        LkExprGuardOk maxD dep e := by
  cases e with
  | lam nm ty b _ | forallE nm ty b _ =>
    rcases he with ⟨nmp, typ, bp, hC, hnm, hty, hb⟩
    exact ⟨nm, ty, b, nmp, typ, bp, _, _, _, hC, hnm, hty, hb,
      by simp [lkExprTreeSize], fun _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩⟩
  | _ => simp [lkExprTag] at ht

private theorem lk_sf_v2_name_depth_ok_core_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkSfV2NameDepthOkCoreSpec xs m Q X →
      Func.wp Γ lk_sf_v2_name_depth_ok.body xs m Q X := by
  dsimp [lk_sf_v2_name_depth_ok]
  rintro ⟨nm0, maxD, ⟨⟩⟩ m Q X ⟨H, mObj, nmV0, R, hRo, hnm0, hm, hQ⟩
  unfold Func.wp lk_sf_v2_name_depth_ok_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64])
      (α := BitVec 64 × BitVec 64 × LkName)
      (fun s => (s.1, s.2.1, ())) (fun s => lkNameDepth s.2.2)
      (fun s => LiveNameIn H s.1 s.2.2 ∧ s.2.1.toNat ≤ maxD.toNat ∧
        (lkNameDepth s.2.2 + s.2.1.toNat ≤ maxD.toNat ↔ lkNameDepth nmV0 ≤ maxD.toNat))
      (fun _ => Eq m) emp
      (fun _L hL => hL (nm0, 0#64, nmV0) m ⟨hnm0, by simp, by simp⟩ (by rw [sep_emp]))
      fun _L ⟨cur, d, curV⟩ m1 ⟨hcur, hdle, hiff⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1
    dsimp only [Blocks.get] at hcur hdle hiff ⊢
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      cases curV with
      | anonymous =>
        rw [LiveNameIn, LkName.Realizes] at hcur; subst hcur; clear ih
        rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
        rw [ite_eq_left (hiff.mp (by simpa [lkNameDepth] using hdle))] at hQ
        sym => fsteps
      | str pre s =>
        rcases hcur with ⟨pp, sp, hC, hpre, _⟩
        obtain ⟨hne, hns⟩ := core_isScalar_of_liveCtor hC
        rw [ite_eq_right (by simp [hns])]
        by_cases hge : maxD.toNat ≤ d.toNat
        · clear ih
          have hnot : ¬ lkNameDepth nmV0 ≤ maxD.toNat := fun hle => by
            have := hiff.mpr hle; simp [lkNameDepth] at this; omega
          rw [ite_eq_right hnot] at hQ
          have hult : d.ult maxD = false := by simp [BitVec.ult]; omega
          sym => fsteps
        · have hlt : d.toNat < maxD.toNat := by omega
          have hult : d.ult maxD = true := by simp [BitVec.ult, hlt]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine core_ctor_tag hRo hC hm ?_
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine core_ctor_get0 hRo hC hm ?_
              have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
                have hmlt := maxD.isLt
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym => fsteps; ftactic =>
                refine ih (pp, d + 1#64, pre) m (by simp [lkNameDepth])
                  ⟨hpre, by rw [hd1]; omega,
                    by rw [hd1]; simp only [lkNameDepth] at hiff ⊢
                       rwa [show lkNameDepth pre + (d.toNat + 1) =
                         lkNameDepth pre + 1 + d.toNat by omega]⟩ (by rw [sep_emp])
      | num pre k =>
        rcases hcur with ⟨pp, kp, hC, hpre, _⟩
        obtain ⟨hne, hns⟩ := core_isScalar_of_liveCtor hC
        rw [ite_eq_right (by simp [hns])]
        by_cases hge : maxD.toNat ≤ d.toNat
        · clear ih
          have hnot : ¬ lkNameDepth nmV0 ≤ maxD.toNat := fun hle => by
            have := hiff.mpr hle; simp [lkNameDepth] at this; omega
          rw [ite_eq_right hnot] at hQ
          have hult : d.ult maxD = false := by simp [BitVec.ult]; omega
          sym => fsteps
        · have hlt : d.toNat < maxD.toNat := by omega
          have hult : d.ult maxD = true := by simp [BitVec.ult, hlt]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine core_ctor_tag hRo hC hm ?_
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine core_ctor_get0 hRo hC hm ?_
              have hd1 : (d + 1#64).toNat = d.toNat + 1 := by
                have hmlt := maxD.isLt
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym => fsteps; ftactic =>
                refine ih (pp, d + 1#64, pre) m (by simp [lkNameDepth])
                  ⟨hpre, by rw [hd1]; omega,
                    by rw [hd1]; simp only [lkNameDepth] at hiff ⊢
                       rwa [show lkNameDepth pre + (d.toNat + 1) =
                         lkNameDepth pre + 1 + d.toNat by omega]⟩ (by rw [sep_emp])

private theorem lk_sf_v2_expr_depth_no_mdata_core_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hMal : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkCoreSpec) :
    ∀ xs m Q X, lkSfV2ExprDepthNoMDataCoreSpec xs m Q X →
      Func.wp Γ lk_sf_v2_expr_depth_no_mdata.body xs m Q X := by
  dsimp [lk_sf_v2_expr_depth_no_mdata]
  rintro ⟨rt, e0, maxD, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_v2_expr_depth_no_mdata_body
  dsimp only [lkSfV2ExprDepthNoMDataCoreSpec] at hspec
  by_cases hrt : rt = 0#64
  · rw [ite_eq_left hrt] at hspec; subst hrt; c0_hsteps; exact hspec
  rw [ite_eq_right hrt] at hspec
  rcases hspec with ⟨H, live, eV0, R, he0, hm0, hQ⟩
  obtain ⟨he0Ne, he0Ev⟩ := ro_liveExpr_ne0_even he0
  have he0Ns : isTaggedScalar e0 = false := by unfold isTaggedScalar; simp [he0Ev]
  obtain ⟨regs, rm, mObj, hRo, hmSp, hRepack⟩ := lkLiveHeapInvCoreAt_split_mObj hm0
  let Frest : Mem 64 → Prop := lkRtMetaMem rt rm ⋆ Eq mObj ⋆ R
  c0_hsteps
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [he0Ns])]; c0_hsteps
  apply wp_call_of_spec; apply hMal; dsimp only [vals, Arg.val, c0MheapMallocSpec]
  refine ⟨regs, live, Frest, by dsimp only [Frest]; framecalc using hmSp, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
    ⟨regs1, cap, _, hrawNe, _, hszLe, _, _, _, hfit, hnone, hm1⟩
  · c0_hsteps
    exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h)
      (hRepack regs R m1 (by dsimp only [Frest] at hm1; framecalc using hm1))
  · have hcap4096 : 4096 ≤ cap :=
      Nat.le_trans (by decide : 4096 ≤ ((256 : BitVec 64) <<< 4).toNat) hszLe
    have hspReg : region raw cap =
        (region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096)) :=
      (region_merge_eq (by omega : 4096 + (cap - 4096) = cap) (by omega)).symm
    rw [hspReg] at hm1
    let Floop : Mem 64 → Prop :=
      MultiHeapInv rt regs1 (AllocMap.insert live raw cap) ⋆
      region (raw + 4096#64) (cap - 4096) ⋆ Frest
    have hmReg : (region raw 4096 ⋆ Floop) m1 := by dsimp only [Floop]; framecalc using hm1
    obtain ⟨mReg, mFl, hu1, hd1, hRegM, hFlM⟩ := sep_iff.mp hmReg
    obtain ⟨xs0, hxs0Len, hArr0⟩ := region_to_array64 512 (by decide) hRegM
    have hmArr0 : (array64 raw xs0 ⋆ Floop) m1 := sep_iff.mpr ⟨mReg, mFl, hu1, hd1, hArr0, hFlM⟩
    have hEqObj : ∀ xsF mF, (array64 raw xsF ⋆ Floop) mF →
        ∃ Robj, (Eq mObj ⋆ Robj) mF := fun xsF mF hmF =>
      ⟨array64 raw xsF ⋆ MultiHeapInv rt regs1 (AllocMap.insert live raw cap) ⋆
        region (raw + 4096#64) (cap - 4096) ⋆ lkRtMetaMem rt rm ⋆ R,
        by dsimp only [Floop, Frest] at hmF; framecalc using hmF⟩
    c0_hsteps
    refine wp_store_array64 (base := raw) (xs := xs0) (i := 0)
      (by dsimp only [Arg.val]; simp) (by omega) hmArr0 fun m2 hm2 => ?_
    c0_hsteps
    refine wp_store_array64 (base := raw) (xs := xs0.set 0 e0) (i := 1)
      (by dsimp only [Arg.val]; simp) (by simp [hxs0Len]) hm2 fun m3 hm3 => ?_
    rintro ⟨Jexit, ⟨⟩⟩ ⟨hJexit, _⟩; dsimp only [Blocks.get] at hJexit
    have hExit : ∀ (spV : BitVec 64) (okV : BitVec 32) (xsF : List (BitVec 64)) (mF : Mem 64),
        xsF.length = 512 → (okV = 0#32 ∨ okV = 1#32) →
        (okV = 1#32 → LkExprGuardOk maxD.toNat 0 eV0) →
        (array64 raw xsF ⋆ Floop) mF → Jexit (spV, okV, ()) mF := by
      intro spV okV xsF mF hlenF hokOr hokSound hmF; apply hJexit
      obtain ⟨mA, mB, huF, hdF, hArrF, hFlF⟩ := sep_iff.mp hmF
      have hRegF : region raw 4096 mA := by
        have h := array64_to_region (by omega : 8 * xsF.length ≤ 2 ^ 64) hArrF; rwa [hlenF] at h
      have hmF2 : (MultiHeapInv rt regs1 (AllocMap.insert live raw cap) ⋆
          region raw cap ⋆ Frest) mF := by
        have h0 : (region raw 4096 ⋆ Floop) mF := sep_iff.mpr ⟨mA, mB, huF, hdF, hRegF, hFlF⟩
        dsimp only [Floop] at h0; rw [hspReg]; framecalc using h0
      apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
      refine ⟨regs1, AllocMap.insert live raw cap, Frest, ?_⟩
      rw [ite_eq_right hrawNe]
      refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmF2, fun regs2 mF' _ hmF' => ?_⟩
      rw [c_allocMap_insert_erase live raw cap hnone] at hmF'
      exact hQ okV mF' (hokOr.imp id Or.inl) hokSound
        (hRepack regs2 R mF' (by dsimp only [Frest] at hmF'; framecalc using hmF'))
    clear hJexit hm0 hm1 hmReg hRegM hFlM hArr0 hmArr0 hspReg hcap4096 hszLe hfit hnone hrawNe
      hMal hFree hmSp hRepack
    have hPush0 : cStkInv H ((xs0.set 0 e0).set 1 0#64) [(eV0, 0)] :=
      cStkInv_push1 (wl0 := []) ⟨hxs0Len, by decide, fun _ h => by cases h⟩
        (by decide) he0 (by decide)
    clear hxs0Len hm2 m1 m2 mReg mFl hu1 hd1
    dsimp only [Arg.val] at hm3
    generalize ((xs0.set 0 e0).set 1 0#64) = xsInit at hm3 hPush0
    clear xs0; generalize Floop = FL at hm3 hExit hEqObj; clear Floop Frest
    refine wp_while_record (ts := [i64]) (α := List (BitVec 64) × List (LkExpr × Nat))
      (fun s => (BitVec.ofNat 64 s.2.length, ())) (fun s => cWlSize s.2)
      (fun s => cStkInv H s.1 s.2 ∧
        ((∀ p ∈ s.2, LkExprGuardOk maxD.toNat p.2 p.1) → LkExprGuardOk maxD.toNat 0 eV0))
      (fun s => array64 raw s.1 ⋆ FL) emp
      (fun _L hL => hL (xsInit, [(eV0, 0)]) m3
        ⟨hPush0, fun h => h (eV0, 0) List.mem_cons_self⟩ (by rw [sep_emp]; exact hm3))
      fun _L ⟨xs, wl⟩ mCur ⟨hStk, hCont⟩ hmCur ih => ?_
    clear xsInit hm3 hPush0 m3; rw [sep_emp] at hmCur
    cases hwl : wl.reverse with
    | nil =>
      have hnil : wl = [] := List.reverse_eq_nil_iff.mp hwl
      subst hnil; clear ih; dsimp only; simp only [List.length_nil]
      c0_hsteps
      exact hExit 0#64 1#32 xs mCur hStk.1 (Or.inr rfl)
        (fun _ => hCont fun _ h => by cases h) hmCur
    | cons top rev0 =>
      rcases top with ⟨curV, depN⟩
      have hwlEq : wl = rev0.reverse ++ [(curV, depN)] := by
        have h := congrArg List.reverse hwl; simpa [List.reverse_reverse] using h
      subst hwlEq; generalize rev0.reverse = wl0 at hStk hCont ih ⊢
      have hwl0Lt : wl0.length < 256 := by obtain ⟨_, hw, _⟩ := hStk; simp at hw; omega
      have hspGt0 : (0#64 : BitVec 64).ult
          (BitVec.ofNat 64 (wl0 ++ [(curV, depN)]).length) = true := by
        simp only [BitVec.ult, List.length_append, List.length_singleton,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wl0.length + 1 < 2 ^ 64)]
        exact decide_eq_true (by omega)
      obtain ⟨hStk0, hcurLive, hdepEq, hdepLt⟩ := cStkInv_pop hStk
      have hxsLen : xs.length = 512 := hStk0.1
      have hspSub : BitVec.ofNat 64 (wl0 ++ [(curV, depN)]).length - 1 =
          BitVec.ofNat 64 wl0.length := by
        simpa [List.length_append] using c_bv64_ofNat_sub1 wl0.length (by omega)
      obtain ⟨Robj, hmObj⟩ := hEqObj xs mCur hmCur
      have hFail0 : ∀ (spV : BitVec 64), Jexit (spV, 0#32, ()) mCur := fun spV =>
        hExit spV 0#32 xs mCur hxsLen (Or.inl rfl) (fun h => by cases h) hmCur
      have hUleF : depN < maxD.toNat → maxD.ule (BitVec.ofNat 64 depN) = false := fun hd => by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
        exact decide_eq_false (by omega)
      have hUleT : ¬ depN < maxD.toNat → maxD.ule (BitVec.ofNat 64 depN) = true := fun hd => by
        simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
        exact decide_eq_true (by omega)
      have hFailCond : ∀ k : Nat, k ≤ 3 → ¬ (depN < maxD.toNat ∧ wl0.length + k ≤ 256) →
          maxD.ule (BitVec.ofNat 64 depN) = true ∨
          (maxD.ule (BitVec.ofNat 64 depN) = false ∧
           (256#64 : BitVec 64).ult (BitVec.ofNat 64 wl0.length + BitVec.ofNat 64 k) = true) := by
        intro k hk hno; by_cases hd : depN < maxD.toNat
        · right; refine ⟨hUleF hd, ?_⟩
          rw [c_bv64_ofNat_add wl0.length k (by omega)]
          simp only [BitVec.ult, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : wl0.length + k < 2 ^ 64)]
          exact decide_eq_true (by omega)
        · left; exact hUleT hd
      have hOkCond : ∀ k : Nat, depN < maxD.toNat → wl0.length + k ≤ 256 →
          depN + 1 < 2 ^ 64 ∧
          BitVec.ofNat 64 depN + 1 = BitVec.ofNat 64 (depN + 1) ∧
          BitVec.ofNat 64 wl0.length + BitVec.ofNat 64 k = BitVec.ofNat 64 (wl0.length + k) ∧
          maxD.ule (BitVec.ofNat 64 depN) = false ∧
          (256#64 : BitVec 64).ult
            (BitVec.ofNat 64 wl0.length + BitVec.ofNat 64 k) = false := by
        intro k hd hk
        have hlt1 : depN + 1 < 2 ^ 64 := by have := maxD.isLt; omega
        have hadd := c_bv64_ofNat_add wl0.length k (by omega)
        refine ⟨hlt1, c_bv64_ofNat_add depN 1 hlt1, hadd, hUleF hd, ?_⟩
        rw [hadd]; simp only [BitVec.ult, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : wl0.length + k < 2 ^ 64)]
        exact decide_eq_false (by omega)
      dsimp only; c0_hsteps; dsimp only; rw [hspSub]
      refine wp_load_array64 (base := raw) (xs := xs) (i := 2 * wl0.length)
        (by dsimp only [Arg.val]; rw [c_bv64_off_shl1 wl0.length hwl0Lt]) (by omega) hmCur ?_
      c0_hsteps
      refine wp_load_array64 (base := raw) (xs := xs) (i := 2 * wl0.length + 1)
        (by dsimp only [Arg.val]; rw [c_bv64_off_shl1_p1 wl0.length hwl0Lt]) (by omega) hmCur ?_
      rw [hdepEq]
      obtain ⟨hcurNe, hcurEv⟩ := ro_liveExpr_ne0_even hcurLive
      have hcurNs : isTaggedScalar (xs[2 * wl0.length]'(by omega)) = false := by
        unfold isTaggedScalar; simp [hcurEv]
      c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hcurNs])]
      by_cases hdepGt : maxD.toNat < depN
      · clear ih
        have hult : maxD.ult (BitVec.ofNat 64 depN) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
          exact decide_eq_true hdepGt
        c0_hsteps; exact hFail0 _
      · have hdepLe : depN ≤ maxD.toNat := by omega
        have hult : maxD.ult (BitVec.ofNat 64 depN) = false := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdepLt]
          exact decide_eq_false (by omega)
        c0_hsteps
        apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
        refine core_liveExpr_tag_spec hRo hcurLive hmObj ?_
        have hOk0 : ∀ (wl' : List (LkExpr × Nat)) (xs' : List (BitVec 64)) (m' : Mem 64),
            cWlSize wl' < cWlSize (wl0 ++ [(curV, depN)]) → cStkInv H xs' wl' →
            ((∀ p ∈ wl', LkExprGuardOk maxD.toNat p.2 p.1) →
              LkExprGuardOk maxD.toNat depN curV ∧
              ∀ p ∈ wl0, LkExprGuardOk maxD.toNat p.2 p.1) →
            (array64 raw xs' ⋆ FL) m' → _L (BitVec.ofNat 64 wl'.length, ()) m' := by
          intro wl' xs' m' hlt' hstk' hstep hm'
          refine ih (xs', wl') m' hlt' ⟨hstk', fun hall => hCont fun p hp => ?_⟩
            (by rw [sep_emp]; exact hm')
          rcases List.mem_append.mp hp with h0 | h1
          · exact (hstep hall).2 p h0
          · simp only [List.mem_singleton] at h1; subst h1; exact (hstep hall).1
        have hlt11 : (11#32 : BitVec 32).ult (lkExprTag curV) = false := by cases curV <;> rfl
        by_cases hmd : lkExprTag curV = 10#32
        · clear ih; rw [hmd]; c0_hsteps_nogrp; exact hFail0 _
        c0_hsteps_nogrp
        rintro ⟨Jn1, ⟨⟩⟩ ⟨hJn1, _⟩; dsimp only [Blocks.get] at hJn1
        c0_hsteps_nogrp
        rintro ⟨Jor1, ⟨⟩⟩ ⟨hJor1, _⟩; dsimp only [Blocks.get] at hJor1
        by_cases hnmTag : lkExprTag curV = 4#32 ∨ lkExprTag curV = 1#32 ∨ lkExprTag curV = 2#32
        · obtain ⟨nmV, nmp, _, _, _, hC, hnm, hmk⟩ := c_expr_of_tag_nm hcurLive hnmTag
          have hJor1Ok : Jor1 () mCur := by
            apply hJor1
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine core_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk
            dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
            refine ⟨H, mObj, nmV, Robj, hRo, hnm, hmObj, ?_⟩
            by_cases hnd : lkNameDepth nmV ≤ maxD.toNat
            · rw [ite_eq_left hnd]; c0_hsteps_nogrp
              exact hOk0 wl0 xs mCur
                (by rw [cWlSize_append]; cases curV <;> simp [cWlSize, lkExprTreeSize] <;> omega)
                hStk0 (fun h => ⟨hmk maxD.toNat depN hdepLe hnd, h⟩) hmCur
            · rw [ite_eq_right hnd]; clear ih; c0_hsteps_nogrp; exact hFail0 _
          clear hJor1
          rcases hnmTag with h4 | h1 | h2
          · rw [h4]; c0_hsteps_nogrp; exact hJor1Ok
          · rw [h1]; c0_hsteps_nogrp; exact hJor1Ok
          · rw [h2]; c0_hsteps_nogrp; exact hJor1Ok
        have hne4 : lkExprTag curV ≠ 4#32 := fun h => hnmTag (Or.inl h)
        have hne1 : lkExprTag curV ≠ 1#32 := fun h => hnmTag (Or.inr (Or.inl h))
        have hne2 : lkExprTag curV ≠ 2#32 := fun h => hnmTag (Or.inr (Or.inr h))
        clear hJor1; c0_hsteps_nogrp
        rintro ⟨Jn2, ⟨⟩⟩ ⟨hJn2, _⟩; dsimp only [Blocks.get] at hJn2
        by_cases h5 : lkExprTag curV = 5#32
        · cases curV with
          | app fV aV =>
            dsimp only [lkExprTag] at *; rcases hcurLive with ⟨fp, ap, hC, hf, ha⟩
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 2 ≤ 256
            · obtain ⟨hndLt, hndEq, hsp2, huleF, hultS⟩ := hOkCond 2 hokPush.1 hokPush.2
              refine ⟨fun h => (by rw [huleF] at h; cases h),
                fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                    (BitVec.ofNat 64 wl0.length + 2) = false from hultS] at h; cases h),
                  fun _ => ?_⟩⟩
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine core_ctor_get0 hRo hC hmObj ?_
              refine c_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_; c0_hsteps_nogrp
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              obtain ⟨Robj5, hmObj5⟩ := hEqObj _ m5 hm5
              refine core_ctor_get1 hRo hC hmObj5 ?_
              refine c_wp_stk_pair1 (by omega) (by simp [hxsLen]) hm5 fun m7 hm7 => ?_
              wp_unfold; apply hJn2; wp_unfold; apply hJn1; wp_unfold; rw [hndEq] at hm7
              rw [show BitVec.ofNat 64 wl0.length + 2 =
                BitVec.ofNat 64 (wl0 ++ [(fV, depN + 1), (aV, depN + 1)]).length by
                simpa [List.length_append] using hsp2]
              exact hOk0 (wl0 ++ [(fV, depN + 1), (aV, depN + 1)]) _ m7
                (by rw [cWlSize_append, cWlSize_append]; simp [cWlSize, lkExprTreeSize])
                (cStkInv_push2 hStk0 hokPush.2 hf ha hndLt)
                (fun hall => ⟨⟨hokPush.1, hall (fV, depN + 1) (by simp),
                  hall (aV, depN + 1) (by simp)⟩,
                  fun p hp => hall p (List.mem_append_left _ hp)⟩) hm7
            · clear ih; rcases hFailCond 2 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
              · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
              · exact ⟨fun h => (by rw [hf1] at h; cases h),
                  fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                    (BitVec.ofNat 64 wl0.length + 2) = true from hf2] at h; cases h)⟩⟩
          | _ => simp [lkExprTag] at h5
        wp_unfold; refine ⟨fun h => absurd h h5, fun _ => ?_⟩
        rintro ⟨Jn3, ⟨⟩⟩ ⟨hJn3, _⟩; dsimp only [Blocks.get] at hJn3
        rintro ⟨Jor2, ⟨⟩⟩ ⟨hJor2, _⟩; dsimp only [Blocks.get] at hJor2
        by_cases h67 : lkExprTag curV = 6#32 ∨ lkExprTag curV = 7#32
        · obtain ⟨nmV, tyV, bV, nmp, typ, bp, _, _, _, hC, hnm, hty, hb, hsz, hmk⟩ :=
            c_expr_of_tag_binder hcurLive h67
          have hJor2Ok : Jor2 () mCur := by
            apply hJor2
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine core_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk
            dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
            refine ⟨H, mObj, nmV, Robj, hRo, hnm, hmObj, ?_⟩
            by_cases hndNm : lkNameDepth nmV ≤ maxD.toNat
            · rw [ite_eq_left hndNm]
              wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 2 ≤ 256
              · obtain ⟨hndLt, hndEq, hsp2, huleF, hultS⟩ := hOkCond 2 hokPush.1 hokPush.2
                refine ⟨fun h => (by rw [huleF] at h; cases h),
                  fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 2) = false from hultS] at h; cases h),
                    fun _ => ?_⟩⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine core_ctor_get1 hRo hC hmObj ?_
                refine c_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_; c0_hsteps_nogrp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                obtain ⟨Robj5, hmObj5⟩ := hEqObj _ m5 hm5
                refine core_ctor_get2 hRo hC hmObj5 ?_
                refine c_wp_stk_pair1 (by omega) (by simp [hxsLen]) hm5 fun m7 hm7 => ?_
                wp_unfold; apply hJn3; wp_unfold; apply hJn2; wp_unfold; apply hJn1; wp_unfold
                rw [hndEq] at hm7
                rw [show BitVec.ofNat 64 wl0.length + 2 =
                  BitVec.ofNat 64 (wl0 ++ [(tyV, depN + 1), (bV, depN + 1)]).length by
                  simpa [List.length_append] using hsp2]
                exact hOk0 (wl0 ++ [(tyV, depN + 1), (bV, depN + 1)]) _ m7
                  (by rw [cWlSize_append, cWlSize_append]; simp [cWlSize]; omega)
                  (cStkInv_push2 hStk0 hokPush.2 hty hb hndLt)
                  (fun hall => ⟨hmk maxD.toNat depN hokPush.1 hndNm
                    (hall (tyV, depN + 1) (by simp)) (hall (bV, depN + 1) (by simp)),
                    fun p hp => hall p (List.mem_append_left _ hp)⟩) hm7
              · clear ih; rcases hFailCond 2 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
                · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
                · exact ⟨fun h => (by rw [hf1] at h; cases h),
                    fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 2) = true from hf2] at h; cases h)⟩⟩
            · rw [ite_eq_right hndNm]; clear ih; wp_unfold
              exact ⟨fun _ => hFail0 _, fun h => absurd rfl h⟩
          clear hJor2
          rcases h67 with h6 | h7
          · rw [h6]; wp_unfold; exact ⟨fun _ => hJor2Ok, fun h => absurd rfl h⟩
          · rw [h7]; wp_unfold
            exact ⟨fun h => absurd h (by decide),
              fun _ => ⟨fun _ => hJor2Ok, fun h => absurd rfl h⟩⟩
        have hne6 : lkExprTag curV ≠ 6#32 := fun h => h67 (Or.inl h)
        have hne7 : lkExprTag curV ≠ 7#32 := fun h => h67 (Or.inr h)
        clear hJor2; wp_unfold
        refine ⟨fun h => absurd h hne6, fun _ => ⟨fun h => absurd h hne7, fun _ => ?_⟩⟩
        rintro ⟨Jn4, ⟨⟩⟩ ⟨hJn4, _⟩; dsimp only [Blocks.get] at hJn4
        by_cases h8 : lkExprTag curV = 8#32
        · cases curV with
          | letE nmV tyV valV bV _ =>
            dsimp only [lkExprTag] at *
            rcases hcurLive with ⟨nmp, typ, valp, bp, hC, hnm, hty, hval, hb⟩
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine core_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk
            dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
            refine ⟨H, mObj, nmV, Robj, hRo, hnm, hmObj, ?_⟩
            by_cases hndNm : lkNameDepth nmV ≤ maxD.toNat
            · rw [ite_eq_left hndNm]
              wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 3 ≤ 256
              · obtain ⟨hndLt, hndEq, hsp3, huleF, hultS⟩ := hOkCond 3 hokPush.1 hokPush.2
                refine ⟨fun h => (by rw [huleF] at h; cases h),
                  fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 3) = false from hultS] at h; cases h),
                    fun _ => ?_⟩⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine core_ctor_get1 hRo hC hmObj ?_
                refine c_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_; c0_hsteps_nogrp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                obtain ⟨Robj5, hmObj5⟩ := hEqObj _ m5 hm5
                refine core_ctor_get2 hRo hC hmObj5 ?_
                refine c_wp_stk_pair1 (by omega) (by simp [hxsLen]) hm5 fun m7 hm7 => ?_
                c0_hsteps_nogrp
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                obtain ⟨Robj7, hmObj7⟩ := hEqObj _ m7 hm7
                refine core_ctor_get3 hRo hC hmObj7 ?_
                refine c_wp_stk_pair2 (by omega) (by simp [hxsLen]) hm7 fun m9 hm9 => ?_
                wp_unfold; apply hJn4; wp_unfold; apply hJn3; wp_unfold
                apply hJn2; wp_unfold; apply hJn1; wp_unfold; rw [hndEq] at hm9
                rw [show BitVec.ofNat 64 wl0.length + 3 =
                  BitVec.ofNat 64
                    (wl0 ++ [(tyV, depN + 1), (valV, depN + 1), (bV, depN + 1)]).length by
                  simpa [List.length_append] using hsp3]
                exact hOk0 (wl0 ++ [(tyV, depN + 1), (valV, depN + 1), (bV, depN + 1)]) _ m9
                  (by rw [cWlSize_append, cWlSize_append]; simp [cWlSize, lkExprTreeSize]; omega)
                  (cStkInv_push3 hStk0 hokPush.2 hty hval hb hndLt)
                  (fun hall => ⟨⟨hokPush.1, hndNm, hall (tyV, depN + 1) (by simp),
                    hall (valV, depN + 1) (by simp), hall (bV, depN + 1) (by simp)⟩,
                    fun p hp => hall p (List.mem_append_left _ hp)⟩) hm9
              · clear ih; rcases hFailCond 3 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
                · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
                · exact ⟨fun h => (by rw [hf1] at h; cases h),
                    fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 3) = true from hf2] at h; cases h)⟩⟩
            · rw [ite_eq_right hndNm]; clear ih; wp_unfold
              exact ⟨fun _ => hFail0 _, fun h => absurd rfl h⟩
          | _ => simp [lkExprTag] at h8
        wp_unfold; refine ⟨fun h => absurd h h8, fun _ => ?_⟩
        rintro ⟨Jn5, ⟨⟩⟩ ⟨hJn5, _⟩; dsimp only [Blocks.get] at hJn5
        by_cases h11 : lkExprTag curV = 11#32
        · cases curV with
          | proj snV _ stV =>
            dsimp only [lkExprTag] at *; rcases hcurLive with ⟨snp, _, stp, hC, hsn, _, hst⟩
            wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine core_ctor_get0 hRo hC hmObj ?_
            apply wp_call_of_spec; apply hNmOk
            dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
            refine ⟨H, mObj, snV, Robj, hRo, hsn, hmObj, ?_⟩
            by_cases hndNm : lkNameDepth snV ≤ maxD.toNat
            · rw [ite_eq_left hndNm]
              wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              by_cases hokPush : depN < maxD.toNat ∧ wl0.length + 1 ≤ 256
              · obtain ⟨hndLt, hndEq, hsp1, huleF, hultS⟩ := hOkCond 1 hokPush.1 hokPush.2
                refine ⟨fun h => (by rw [huleF] at h; cases h),
                  fun _ => ⟨fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 1) = false from hultS] at h; cases h),
                    fun _ => ?_⟩⟩
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine core_ctor_get2 hRo hC hmObj ?_
                refine c_wp_stk_pair0 hwl0Lt hxsLen hmCur fun m5 hm5 => ?_
                wp_unfold; apply hJn5; wp_unfold; apply hJn4; wp_unfold; apply hJn3; wp_unfold
                apply hJn2; wp_unfold; apply hJn1; wp_unfold
                dsimp only [lift2, Arg.val] at hm5; rw [hndEq] at hm5
                rw [show BitVec.ofNat 64 wl0.length + 1 =
                  BitVec.ofNat 64 (wl0 ++ [(stV, depN + 1)]).length by
                  simpa [List.length_append] using hsp1]
                exact hOk0 (wl0 ++ [(stV, depN + 1)]) _ m5
                  (by rw [cWlSize_append, cWlSize_append]; simp [cWlSize, lkExprTreeSize])
                  (cStkInv_push1 hStk0 hokPush.2 hst hndLt)
                  (fun hall => ⟨⟨hokPush.1, hndNm, hall (stV, depN + 1) (by simp)⟩,
                    fun p hp => hall p (List.mem_append_left _ hp)⟩) hm5
              · clear ih; rcases hFailCond 1 (by decide) hokPush with hf1 | ⟨hf1, hf2⟩
                · exact ⟨fun _ => hFail0 _, fun h => (by rw [hf1] at h; cases h)⟩
                · exact ⟨fun h => (by rw [hf1] at h; cases h),
                    fun _ => ⟨fun _ => hFail0 _, fun h => (by rw [show (256 : BitVec 64).ult
                      (BitVec.ofNat 64 wl0.length + 1) = true from hf2] at h; cases h)⟩⟩
            · rw [ite_eq_right hndNm]; clear ih; wp_unfold
              exact ⟨fun _ => hFail0 _, fun h => absurd rfl h⟩
          | _ => simp [lkExprTag] at h11
        · wp_unfold; refine ⟨fun h => absurd h h11, fun _ => ?_⟩
          apply hJn5; wp_unfold; apply hJn4; wp_unfold; apply hJn3; wp_unfold
          apply hJn2; wp_unfold; apply hJn1; wp_unfold
          have hLeafOk : LkExprGuardOk maxD.toNat depN curV := by
            cases curV <;>
              simp [lkExprTag, LkExprGuardOk] at hmd hne4 hne1 hne2 h5 hne6 hne7 h8 h11 ⊢ <;>
              exact hdepLe
          exact hOk0 wl0 xs mCur
            (by rw [cWlSize_append]; cases curV <;> simp [cWlSize, lkExprTreeSize] <;> omega)
            hStk0 (fun h => ⟨hLeafOk, h⟩) hmCur

private theorem lk_sf_v2_cval_depth_no_mdata_core_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCvNm : Γ.Has "lk_cval_name" (lkFieldGetSpec 0))
    (hCvLps : Γ.Has "lk_cval_lparams" (lkFieldGetSpec 1))
    (hCvTy : Γ.Has "lk_cval_type" (lkFieldGetSpec 2))
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkCoreSpec)
    (hExprOk : Γ.Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataCoreSpec) :
    ∀ xs m Q X, lkSfV2CValDepthNoMDataCoreSpec xs m Q X →
      Func.wp Γ lk_sf_v2_cval_depth_no_mdata.body xs m Q X := by
  dsimp [lk_sf_v2_cval_depth_no_mdata]
  rintro ⟨rt, cvp, maxD, ⟨⟩⟩ m Q X ⟨H, live, ⟨nmV, lpsV, tyV⟩, R, hrt, hcv, hm, hQ⟩
  unfold Func.wp lk_sf_v2_cval_depth_no_mdata_body
  rcases hcv with ⟨nmp, lpsp, typ, hC, hnm, hlps, hty⟩
  obtain ⟨hcvNe, hcvNs⟩ := core_isScalar_of_liveCtor hC
  obtain ⟨regs, rm, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm
  have hmObj : (Eq mObj ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
    framecalc using hmSp
  c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hcvNs])]; c0_hsteps
  apply wp_call_of_spec; apply hCvNm; dsimp only [vals, Arg.val]
  refine core_fieldGet0 hRo hC hmObj ?_
  apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
  refine ⟨H, mObj, nmV, _, hRo, hnm, hmObj, ?_⟩
  by_cases hnmOk : lkNameDepth nmV ≤ maxD.toNat
  · rw [ite_eq_left hnmOk]; c0_hsteps
    apply wp_call_of_spec; apply hCvLps; dsimp only [vals, Arg.val]
    refine core_fieldGet1 hRo hC hmObj ?_; c0_hsteps
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes H LkPersistMap.empty
          (LkName.Realizes H LkPersistMap.empty) s.2 s.1 ∧
        ((∀ u ∈ s.2, lkNameDepth u ≤ maxD.toNat) →
          ∀ u ∈ lpsV, lkNameDepth u ≤ maxD.toNat))
      (fun _ => Eq m) emp
      (fun _L hL => hL (lpsp, lpsV) m ⟨hlps, fun h => h⟩ (by rw [sep_emp]))
      fun _L ⟨curP, curL⟩ m1 ⟨hcurL, hcontL⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases curL with
    | nil =>
      rw [LkListRealizes] at hcurL; subst hcurL; clear ih
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
      have hlpsOk : ∀ u ∈ lpsV, lkNameDepth u ≤ maxD.toNat := hcontL fun _ h => by cases h
      c0_hsteps; apply wp_call_of_spec; apply hCvTy; dsimp only [vals, Arg.val]
      refine core_fieldGet2 hRo hC hmObj ?_
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrt]
      exact ⟨H, live, tyV, R, hty, hm, fun rc m' hrc hok hm' =>
        hQ rc m' hrc (fun h1 => ⟨hnmOk, hlpsOk, hok h1⟩) hm'⟩
    | cons u us =>
      rcases hcurL with ⟨up, usp, hCL, hu, hus⟩
      obtain ⟨hLne, hLns⟩ := core_isScalar_of_liveCtor hCL
      rw [ite_eq_right (by simp [hLns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine core_ctor_get0 hRo hCL hmObj ?_
      apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
      refine ⟨H, mObj, u, _, hRo, hu, hmObj, ?_⟩
      by_cases huOk : lkNameDepth u ≤ maxD.toNat
      · rw [ite_eq_left huOk]; c0_hsteps
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine core_ctor_get1 hRo hCL hmObj ?_; c0_hsteps
        refine ih (usp, us) m (by simp)
          ⟨hus, fun husOk x hx => hcontL (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact huOk
            · exact husOk y hy') x hx⟩ (by rw [sep_emp])
      · rw [ite_eq_right huOk]; clear ih; c0_hsteps
        exact hQ 0#32 m (Or.inl rfl) (fun h => by cases h) hm
  · rw [ite_eq_right hnmOk]; c0_hsteps
    exact hQ 0#32 m (Or.inl rfl) (fun h => by cases h) hm

private theorem lk_sf_v2_decl_depth_induct_core_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hIndLp : Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0))
    (hIndTs : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItTy : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCdTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkCoreSpec)
    (hExprOk : Γ.Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataCoreSpec)
    {rt decl maxD : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    {H : LkHeapMap} {live : AllocMap} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool} {R : Mem 64 → Prop}
    (hrtNe : rt ≠ 0#64) (hdNe : decl ≠ 0#64) (hmdNe : maxD ≠ 0#64)
    (hdLive : LiveDeclIn H decl (.inductDecl lps np tys isU))
    (hm0 : (LkLiveHeapInvCoreAt rt H live ⋆ R) m)
    (hQ : ∀ (rc : BitVec 32) (m' : Mem 64),
      (rc = 0#32 ∨ rc = 1#32 ∨ rc = 2#32) →
      (rc = 1#32 → LkDeclGuardOk maxD.toNat (.inductDecl lps np tys isU)) →
      (LkLiveHeapInvCoreAt rt H live ⋆ R) m' → Q (rc, ()) m') :
    Func.wp Γ lk_sf_v2_decl_depth_no_mdata.body (rt, decl, maxD, ()) m Q X := by
  dsimp [lk_sf_v2_decl_depth_no_mdata]; unfold Func.wp lk_sf_v2_decl_depth_no_mdata_body
  have hmdPos : 0 < maxD.toNat :=
    Classical.byContradiction fun h => hmdNe (BitVec.eq_of_toNat_eq (by simp; omega))
  have hObjAt : ∀ m' : Mem 64, (LkLiveHeapInvCoreAt rt H live ⋆ R) m' →
      ∃ mObj Robj, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ Robj) m' := fun m' hm' => by
    obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm'
    exact ⟨mObj, _, hRo, by framecalc using hmSp⟩
  rcases hdLive with ⟨lpsp, _, tsp, hCd, hlpsR, _, htysR⟩
  obtain ⟨_, hdns⟩ := core_isScalar_of_liveCtor hCd
  have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
  obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
  c0_hsteps_nogrp; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  rw [ite_eq_right (by simp [hdns])]; c0_hsteps_nogrp
  apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
  refine core_ctor_tag hRo hCd hmObj ?_; c0_hsteps
  apply wp_call_of_spec; apply hIndLp; dsimp only [vals, Arg.val]
  refine core_fieldGet0 hRo hCd hmObj ?_; c0_hsteps_nogrp
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkName)
    (fun s => (s.1, ())) (fun s => s.2.length)
    (fun s => LkListRealizes H LkPersistMap.empty (LkName.Realizes H LkPersistMap.empty) s.2 s.1 ∧
      ((∀ u ∈ s.2, lkNameDepth u ≤ maxD.toNat) → ∀ u ∈ lps, lkNameDepth u ≤ maxD.toNat))
    (fun _ => Eq m) emp
    (fun _L hL => hL (lpsp, lps) m ⟨hlpsR, fun h => h⟩ (by rw [sep_emp]))
    fun _L ⟨curLp, curL⟩ m1 ⟨hcurL, hcontL⟩ hm1 ihL => ?_
  rw [sep_emp] at hm1; subst hm1; c0_hsteps_nogrp
  apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
  cases curL with
  | cons u us =>
    rcases hcurL with ⟨up, usp, hCL, hu, hus⟩
    obtain ⟨hLne, hLns⟩ := core_isScalar_of_liveCtor hCL
    rw [ite_eq_right (by simp [hLns])]; c0_hsteps_nogrp
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine core_ctor_get0 hRo hCL hmObj ?_
    apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
    refine ⟨H, mObj, u, Robj, hRo, hu, hmObj, ?_⟩
    by_cases huOk : lkNameDepth u ≤ maxD.toNat
    · rw [ite_eq_left huOk]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine core_ctor_get1 hRo hCL hmObj ?_; c0_hsteps_nogrp
      refine ihL (usp, us) m (by simp)
        ⟨hus, fun husOk x hx => hcontL (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact huOk
          · exact husOk y hy') x hx⟩ (by rw [sep_emp])
    · rw [ite_eq_right huOk]; clear ihL; c0_hsteps_nogrp
      exact hQ 0#32 m (Or.inl rfl) (fun h => by cases h) hm0
  | nil =>
    rw [LkListRealizes] at hcurL; subst hcurL; clear ihL hIndLp hlpsR
    rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
    have hlpsOk : ∀ u ∈ lps, lkNameDepth u ≤ maxD.toNat := hcontL fun _ h => by cases h
    c0_hsteps_nogrp; apply wp_call_of_spec; apply hIndTs; dsimp only [vals, Arg.val]
    refine core_fieldGet2 hRo hCd hmObj ?_; c0_hsteps_nogrp
    clear hIndTs hCd hDk hmObj mObj Robj hRo hdns hne9
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkInductiveType)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes H LkPersistMap.empty
          (LkInductiveType.Realizes H LkPersistMap.empty) s.2 s.1 ∧
        ((∀ it ∈ s.2, lkNameDepth it.name ≤ maxD.toNat - 1 ∧
            LkExprGuardOk maxD.toNat 0 it.type ∧
            ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxD.toNat ∧
              LkExprGuardOk maxD.toNat 0 c.type) →
          ∀ it ∈ tys, lkNameDepth it.name ≤ maxD.toNat - 1 ∧
            LkExprGuardOk maxD.toNat 0 it.type ∧
            ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxD.toNat ∧
              LkExprGuardOk maxD.toNat 0 c.type))
      (fun _ => LkLiveHeapInvCoreAt rt H live ⋆ R) emp
      (fun _L hL => hL (tsp, tys) m ⟨htysR, fun h => h⟩ (by rw [sep_emp]; exact hm0))
      fun _L ⟨curTs, curT⟩ mT ⟨hcurT, hcontT⟩ hmT ihT => ?_
    rw [sep_emp] at hmT; c0_hsteps_nogrp
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases curT with
    | nil =>
      rw [LkListRealizes] at hcurT; subst hcurT; clear ihT
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; c0_hsteps_nogrp
      exact hQ 1#32 mT (Or.inr (Or.inl rfl))
        (fun _ => ⟨hmdPos, hlpsOk, hcontT fun _ h => by cases h⟩) hmT
    | cons it its =>
      rcases hcurT with ⟨itp, itsp, hCT, hitR, hitsR⟩
      rcases hitR with ⟨inmp, ityp, icsp, hCit, hinm, hity, hics⟩
      obtain ⟨hTne, hTns⟩ := core_isScalar_of_liveCtor hCT
      obtain ⟨hitne, hitns⟩ := core_isScalar_of_liveCtor hCit
      obtain ⟨mObjT, RobjT, hRoT, hmObjT⟩ := hObjAt mT hmT
      rw [ite_eq_right (by simp [hTns])]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine core_ctor_get0 hRoT hCT hmObjT ?_; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hitns])]; c0_hsteps_nogrp
      apply wp_call_of_spec; apply hItNm; dsimp only [vals, Arg.val]
      refine core_fieldGet0 hRoT hCit hmObjT ?_
      apply wp_call_of_spec; apply hNmOk; dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
      refine ⟨H, mObjT, it.name, RobjT, hRoT, hinm, hmObjT, ?_⟩
      dsimp only [lift2]; simp only [c_maxD_sub1 maxD hmdPos]
      by_cases hitNmOk : lkNameDepth it.name ≤ maxD.toNat - 1
      · rw [ite_eq_left hitNmOk]; c0_hsteps_nogrp
        apply wp_call_of_spec; apply hItTy; dsimp only [vals, Arg.val]
        refine core_fieldGet1 hRoT hCit hmObjT ?_
        apply wp_call_of_spec; apply hExprOk
        dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrtNe]
        refine ⟨H, live, it.type, R, hity, hmT, fun rT mT1 hrT hokT hmT1 => ?_⟩
        rcases hrT with rfl | rfl | rfl
        · clear ihT; c0_hsteps_nogrp; exact hQ 0#32 mT1 (Or.inl rfl) (fun h => by cases h) hmT1
        · obtain ⟨mObjT1, RobjT1, hRoT1, hmObjT1⟩ := hObjAt mT1 hmT1
          c0_hsteps_nogrp; apply wp_call_of_spec; apply hItCs; dsimp only [vals, Arg.val]
          refine core_fieldGet2 hRoT1 hCit hmObjT1 ?_; c0_hsteps_nogrp
          clear mObjT RobjT hRoT hmObjT mObjT1 RobjT1 hRoT1 hmObjT1 hCit hinm hity hTne hTns
            hitne hitns hmT
          refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkConstructor)
            (fun s => (s.1, ())) (fun s => s.2.length)
            (fun s => LkListRealizes H LkPersistMap.empty
                (LkConstructor.Realizes H LkPersistMap.empty) s.2 s.1 ∧
              ((∀ c ∈ s.2, lkNameDepth c.name ≤ maxD.toNat ∧
                  LkExprGuardOk maxD.toNat 0 c.type) →
                ∀ c ∈ it.ctors, lkNameDepth c.name ≤ maxD.toNat ∧
                  LkExprGuardOk maxD.toNat 0 c.type))
            (fun _ => LkLiveHeapInvCoreAt rt H live ⋆ R) emp
            (fun _L hL => hL (icsp, it.ctors) mT1 ⟨hics, fun h => h⟩
              (by rw [sep_emp]; exact hmT1))
            fun _L ⟨curCs, curC⟩ mC ⟨hcurC, hcontC⟩ hmC ihC => ?_
          rw [sep_emp] at hmC; c0_hsteps_nogrp
          apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
          cases curC with
          | nil =>
            rw [LkListRealizes] at hcurC; subst hcurC; clear ihC
            rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]
            have hcsOk := hcontC fun _ h => by cases h
            obtain ⟨mObjC, RobjC, hRoC, hmObjC⟩ := hObjAt mC hmC
            c0_hsteps_nogrp; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine core_ctor_get1 hRoC hCT hmObjC ?_; c0_hsteps_nogrp
            refine ihT (itsp, its) mC (by simp)
              ⟨hitsR, fun htl x hx => hcontT (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact ⟨hitNmOk, hokT rfl, hcsOk⟩
                · exact htl y hy') x hx⟩ (by rw [sep_emp]; exact hmC)
          | cons c cs' =>
            rcases hcurC with ⟨cp, csp', hCC, hcR, hcsR'⟩
            rcases hcR with ⟨cnmp, ctyp, hCcd, hcnm, hcty⟩
            obtain ⟨hCne, hCns⟩ := core_isScalar_of_liveCtor hCC
            obtain ⟨hcdne, hcdns⟩ := core_isScalar_of_liveCtor hCcd
            obtain ⟨mObjC, RobjC, hRoC, hmObjC⟩ := hObjAt mC hmC
            rw [ite_eq_right (by simp [hCns])]; c0_hsteps_nogrp
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine core_ctor_get0 hRoC hCC hmObjC ?_; c0_hsteps_nogrp
            apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
            rw [ite_eq_right (by simp [hcdns])]; c0_hsteps_nogrp
            apply wp_call_of_spec; apply hCdNm; dsimp only [vals, Arg.val]
            refine core_fieldGet0 hRoC hCcd hmObjC ?_
            apply wp_call_of_spec; apply hNmOk
            dsimp only [vals, Arg.val, lkSfV2NameDepthOkCoreSpec]
            refine ⟨H, mObjC, c.name, RobjC, hRoC, hcnm, hmObjC, ?_⟩
            by_cases hcNmOk : lkNameDepth c.name ≤ maxD.toNat
            · rw [ite_eq_left hcNmOk]; c0_hsteps_nogrp
              apply wp_call_of_spec; apply hCdTy; dsimp only [vals, Arg.val]
              refine core_fieldGet1 hRoC hCcd hmObjC ?_
              apply wp_call_of_spec; apply hExprOk
              dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrtNe]
              refine ⟨H, live, c.type, R, hcty, hmC, fun rC mC1 hrC hokC hmC1 => ?_⟩
              rcases hrC with rfl | rfl | rfl
              · clear ihC ihT; c0_hsteps_nogrp
                exact hQ 0#32 mC1 (Or.inl rfl) (fun h => by cases h) hmC1
              · obtain ⟨mObjC1, RobjC1, hRoC1, hmObjC1⟩ := hObjAt mC1 hmC1
                c0_hsteps_nogrp; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine core_ctor_get1 hRoC1 hCC hmObjC1 ?_; c0_hsteps_nogrp
                refine ihC (csp', cs') mC1 (by simp)
                  ⟨hcsR', fun htl x hx => hcontC (fun y hy => by
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · exact ⟨hcNmOk, hokC rfl⟩
                    · exact htl y hy') x hx⟩ (by rw [sep_emp]; exact hmC1)
              · clear ihC ihT; c0_hsteps_nogrp
                exact hQ 2#32 mC1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hmC1
            · rw [ite_eq_right hcNmOk]; clear ihC ihT; c0_hsteps_nogrp
              exact hQ 0#32 mC (Or.inl rfl) (fun h => by cases h) hmC
        · clear ihT; c0_hsteps_nogrp
          exact hQ 2#32 mT1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hmT1
      · rw [ite_eq_right hitNmOk]; clear ihT; c0_hsteps_nogrp
        exact hQ 0#32 mT (Or.inl rfl) (fun h => by cases h) hmT

private theorem lk_sf_v2_decl_depth_no_mdata_core_wp (Γ : Env)
    (hSc : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDk : Γ.Has "lk_decl_kind" lkObjTagSpec)
    (hDv : Γ.Has "lk_decl_val" (lkFieldGetSpec 0))
    (hDefV : Γ.Has "lk_defn_val_value" (lkFieldGetSpec 1))
    (hThmV : Γ.Has "lk_thm_val_value" (lkFieldGetSpec 1))
    (hOpqV : Γ.Has "lk_opaque_val_value" (lkFieldGetSpec 1))
    (hIndLp : Γ.Has "lk_decl_induct_lparams" (lkFieldGetSpec 0))
    (hIndTs : Γ.Has "lk_decl_induct_types" (lkFieldGetSpec 2))
    (hItNm : Γ.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hItTy : Γ.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hItCs : Γ.Has "lk_indtype_ctors" (lkFieldGetSpec 2))
    (hCdNm : Γ.Has "lk_ctor_decl_name" (lkFieldGetSpec 0))
    (hCdTy : Γ.Has "lk_ctor_decl_type" (lkFieldGetSpec 1))
    (hNmOk : Γ.Has "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkCoreSpec)
    (hExprOk : Γ.Has "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataCoreSpec)
    (hCvOk : Γ.Has "lk_sf_v2_cval_depth_no_mdata" lkSfV2CValDepthNoMDataCoreSpec) :
    ∀ xs m Q X, lkSfV2DeclDepthNoMDataCoreSpec xs m Q X →
      Func.wp Γ lk_sf_v2_decl_depth_no_mdata.body xs m Q X := by
  dsimp [lk_sf_v2_decl_depth_no_mdata]
  rintro ⟨rt, decl, maxD, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_v2_decl_depth_no_mdata_body
  dsimp only [lkSfV2DeclDepthNoMDataCoreSpec] at hspec
  by_cases hbad : rt = 0#64 ∨ decl = 0#64 ∨ maxD = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl | rfl
    · c0_hsteps; exact hspec
    · by_cases hrt : rt = 0#64 <;> (try subst hrt) <;> (c0_hsteps; exact hspec)
    · by_cases hrt : rt = 0#64 <;> (try subst hrt)
      · c0_hsteps; exact hspec
      · by_cases hd0 : decl = 0#64 <;> (try subst hd0) <;> (c0_hsteps; exact hspec)
  rw [ite_eq_right hbad] at hspec
  have hrtNe : rt ≠ 0#64 := fun h => hbad (Or.inl h)
  have hdNe : decl ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
  have hmdNe : maxD ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
  have hmdPos : 0 < maxD.toNat :=
    Classical.byContradiction fun h => hmdNe (BitVec.eq_of_toNat_eq (by simp; omega))
  rcases hspec with ⟨H, live, dV, R, hdLive, hm0, hQ⟩
  have hObjAt : ∀ m' : Mem 64, (LkLiveHeapInvCoreAt rt H live ⋆ R) m' →
      ∃ mObj Robj, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ Robj) m' := fun m' hm' => by
    obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm'
    exact ⟨mObj, _, hRo, by framecalc using hmSp⟩
  cases dV with
  | quotDecl =>
    rw [LiveDeclIn, LkDecl.Realizes] at hdLive; subst hdLive; c0_hsteps
    exact hQ 1#32 m (Or.inr (Or.inl rfl)) (fun _ => hmdPos) hm0
  | axDecl av =>
    rcases hdLive with ⟨vp, hCd, cvp, hCv, hcvR⟩
    obtain ⟨_, hdns⟩ := core_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := core_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine core_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine core_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine core_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataCoreSpec]
    exact ⟨H, live, av.toConstantVal, R, hrtNe, hcvR, hm0, fun rc m' hrc hok hm' =>
      hQ rc m' hrc (fun h1 => ⟨hmdPos, hok h1⟩) hm'⟩
  | defnDecl dv =>
    rcases hdLive with ⟨vp, hCd, cvp, valp, _, _, hCv, hcvR, hvalR, _, _⟩
    obtain ⟨_, hdns⟩ := core_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := core_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine core_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine core_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine core_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataCoreSpec]
    refine ⟨H, live, dv.toConstantVal, R, hrtNe, hcvR, hm0, fun r1 m1 hr1 hok1 hm1 => ?_⟩
    rcases hr1 with rfl | rfl | rfl
    · c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
    · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
      c0_hsteps; apply wp_call_of_spec; apply hDefV; dsimp only [vals, Arg.val]
      refine core_fieldGet1 hRo1 hCv hmObj1 ?_; c0_hsteps
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrtNe]
      exact ⟨H, live, dv.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 =>
        hQ r2 m2 hr2 (fun h1 => ⟨hmdPos, hok1 rfl, hok2 h1⟩) hm2⟩
    · c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | thmDecl tv =>
    rcases hdLive with ⟨vp, hCd, cvp, valp, _, hCv, hcvR, hvalR, _⟩
    obtain ⟨_, hdns⟩ := core_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := core_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine core_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine core_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine core_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataCoreSpec]
    refine ⟨H, live, tv.toConstantVal, R, hrtNe, hcvR, hm0, fun r1 m1 hr1 hok1 hm1 => ?_⟩
    rcases hr1 with rfl | rfl | rfl
    · c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
    · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
      c0_hsteps; apply wp_call_of_spec; apply hThmV; dsimp only [vals, Arg.val]
      refine core_fieldGet1 hRo1 hCv hmObj1 ?_; c0_hsteps
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrtNe]
      exact ⟨H, live, tv.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 =>
        hQ r2 m2 hr2 (fun h1 => ⟨hmdPos, hok1 rfl, hok2 h1⟩) hm2⟩
    · c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | opaqueDecl ov =>
    rcases hdLive with ⟨vp, hCd, cvp, valp, _, hCv, hcvR, hvalR, _⟩
    obtain ⟨_, hdns⟩ := core_isScalar_of_liveCtor hCd
    obtain ⟨hvne, hvns⟩ := core_isScalar_of_liveCtor hCv
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine core_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine core_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hvns])]; c0_hsteps
    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
    refine core_ctor_get0 hRo hCv hmObj ?_
    apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataCoreSpec]
    refine ⟨H, live, ov.toConstantVal, R, hrtNe, hcvR, hm0, fun r1 m1 hr1 hok1 hm1 => ?_⟩
    rcases hr1 with rfl | rfl | rfl
    · c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
    · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
      c0_hsteps; apply wp_call_of_spec; apply hOpqV; dsimp only [vals, Arg.val]
      refine core_fieldGet1 hRo1 hCv hmObj1 ?_; c0_hsteps
      apply wp_call_of_spec; apply hExprOk
      dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrtNe]
      exact ⟨H, live, ov.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 =>
        hQ r2 m2 hr2 (fun h1 => ⟨hmdPos, hok1 rfl, hok2 h1⟩) hm2⟩
    · c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | mutualDefnDecl vs =>
    clear hThmV hOpqV hIndLp hIndTs hItNm hItTy hItCs hCdNm hCdTy hNmOk
    rcases hdLive with ⟨vsp, hCd, hvsR⟩
    obtain ⟨_, hdns⟩ := core_isScalar_of_liveCtor hCd
    have hne9 : decl ≠ 9#64 := fun h => by rw [h] at hdns; simp [isTaggedScalar] at hdns
    obtain ⟨mObj, Robj, hRo, hmObj⟩ := hObjAt m hm0
    c0_hsteps; apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    rw [ite_eq_right (by simp [hdns])]; c0_hsteps
    apply wp_call_of_spec; apply hDk; dsimp only [vals, Arg.val]
    refine core_ctor_tag hRo hCd hmObj ?_; c0_hsteps
    apply wp_call_of_spec; apply hDv; dsimp only [vals, Arg.val]
    refine core_fieldGet0 hRo hCd hmObj ?_; c0_hsteps
    refine wp_while_record (ts := [i64]) (α := BitVec 64 × List LkDefinitionVal)
      (fun s => (s.1, ())) (fun s => s.2.length)
      (fun s => LkListRealizes H LkPersistMap.empty
          (LkDefinitionVal.Realizes H LkPersistMap.empty) s.2 s.1 ∧
        ((∀ v ∈ s.2, LkCValGuardOk maxD.toNat v.toConstantVal ∧
            LkExprGuardOk maxD.toNat 0 v.value) →
          ∀ v ∈ vs, LkCValGuardOk maxD.toNat v.toConstantVal ∧
            LkExprGuardOk maxD.toNat 0 v.value))
      (fun _ => LkLiveHeapInvCoreAt rt H live ⋆ R) emp
      (fun _L hL => hL (vsp, vs) m ⟨hvsR, fun h => h⟩ (by rw [sep_emp]; exact hm0))
      fun _L ⟨curP, curVs⟩ mCur ⟨hcurL, hcontL⟩ hmCur ih => ?_
    rw [sep_emp] at hmCur; c0_hsteps
    apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
    cases curVs with
    | nil =>
      rw [LkListRealizes] at hcurL; subst hcurL; clear ih
      rw [ite_eq_left (by decide : isTaggedScalar 1#64 = true)]; c0_hsteps
      exact hQ 1#32 mCur (Or.inr (Or.inl rfl))
        (fun _ => ⟨hmdPos, hcontL fun _ h => by cases h⟩) hmCur
    | cons v vs' =>
      rcases hcurL with ⟨vp, vsp', hCL, hvR, hvsR'⟩
      rcases hvR with ⟨cvp, valp, _, _, hCv, hcvR, hvalR, _, _⟩
      obtain ⟨hLne, hLns⟩ := core_isScalar_of_liveCtor hCL
      obtain ⟨hvne, hvns⟩ := core_isScalar_of_liveCtor hCv
      obtain ⟨mObjC, RobjC, hRoC, hmObjC⟩ := hObjAt mCur hmCur
      rw [ite_eq_right (by simp [hLns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine core_ctor_get0 hRoC hCL hmObjC ?_; c0_hsteps
      apply wp_call_of_spec; apply hSc; dsimp only [vals, Arg.val, lkIsScalarSpec]
      rw [ite_eq_right (by simp [hvns])]; c0_hsteps
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine core_ctor_get0 hRoC hCv hmObjC ?_
      apply wp_call_of_spec; apply hCvOk; dsimp only [vals, Arg.val, lkSfV2CValDepthNoMDataCoreSpec]
      refine ⟨H, live, v.toConstantVal, R, hrtNe, hcvR, hmCur, fun r1 m1 hr1 hok1 hm1 => ?_⟩
      rcases hr1 with rfl | rfl | rfl
      · clear ih; c0_hsteps; exact hQ 0#32 m1 (Or.inl rfl) (fun h => by cases h) hm1
      · obtain ⟨mObj1, Robj1, hRo1, hmObj1⟩ := hObjAt m1 hm1
        c0_hsteps; apply wp_call_of_spec; apply hDefV; dsimp only [vals, Arg.val]
        refine core_fieldGet1 hRo1 hCv hmObj1 ?_
        apply wp_call_of_spec; apply hExprOk
        dsimp only [vals, Arg.val, lkSfV2ExprDepthNoMDataCoreSpec]; rw [ite_eq_right hrtNe]
        refine ⟨H, live, v.value, R, hvalR, hm1, fun r2 m2 hr2 hok2 hm2 => ?_⟩
        rcases hr2 with rfl | rfl | rfl
        · clear ih; c0_hsteps; exact hQ 0#32 m2 (Or.inl rfl) (fun h => by cases h) hm2
        · obtain ⟨mObj2, Robj2, hRo2, hmObj2⟩ := hObjAt m2 hm2
          c0_hsteps; apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine core_ctor_get1 hRo2 hCL hmObj2 ?_; c0_hsteps
          refine ih (vsp', vs') m2 (by simp)
            ⟨hvsR', fun htl x hx => hcontL (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨hok1 rfl, hok2 rfl⟩
              · exact htl y hy') x hx⟩ (by rw [sep_emp]; exact hm2)
        · clear ih; c0_hsteps; exact hQ 2#32 m2 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm2
      · clear ih; c0_hsteps; exact hQ 2#32 m1 (Or.inr (Or.inr rfl)) (fun h => by cases h) hm1
  | inductDecl lps np tys isU =>
    exact lk_sf_v2_decl_depth_induct_core_wp Γ hSc hGet hDk hIndLp hIndTs hItNm hItTy hItCs hCdNm
      hCdTy hNmOk hExprOk hrtNe hdNe hmdNe hdLive hm0 hQ

private theorem sfCanonΓL1_xFree_g (ro : RoState) : EnvXFree (sfCanonΓL1 lkSfRtLiveMod ro) := by
  unfold sfCanonΓL1; exact foldFnEnv_xFree _ _ _ _

private theorem g_lift_L1 {ro : RoState} {Ψ : CodeSpecEnv} {fs : List Fn}
    {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hg : (sfCanonΓL1 lkSfRtLiveMod ro).Has g S) (hnin : g ∉ fs.map Fn.name) :
    (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) fs).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnin]
  exact sfCanonΓL1_xFree_g ro _ _ _ _ _ _ X _ (hg xs m Q X hs)

private theorem g_foldFnEnv_mono {ro1 ro2 : RoState} {Ψ : CodeSpecEnv} {Γ1 Γ2 : Env}
    {fs : List Fn} (hro : RoState.CodeExtends ro1 ro2) (hΓ : Env.le Γ1 Γ2) :
    Env.le (foldFnEnv ro1 Ψ Γ1 fs) (foldFnEnv ro2 Ψ Γ2 fs) := by
  induction fs generalizing Γ1 Γ2 with
  | nil => intro g a b xs m Q _ h; exact hΓ g a b xs m Q (fun _ _ _ _ => False) h
  | cons f fs ih =>
    apply ih
    intro g a b xs m Q X h
    dsimp only [extendFnEnv] at h ⊢
    by_cases hg : g = f.name
    · rw [ite_eq_left hg] at h ⊢
      rcases h with ⟨has, hrs, hwp⟩
      exact ⟨has, hrs, wpRoInd_conseq hro hΓ (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
    · rw [ite_eq_right hg] at h ⊢; exact hΓ g a b xs m Q _ h

private theorem g_roExtends_empty (ro : RoState) : RoState.CodeExtends RoState.empty ro :=
  ⟨⟨fun _ _ h => by simp [RoState.empty] at h, fun _ _ h => by simp [RoState.empty] at h⟩,
   fun _ _ h => by simp [RoState.empty] at h⟩

private def leafPreDHNames : List Sym := by_elab
  let fns := Env.AddDecl.lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++
    lkSfV2NbRoAccessor_fns ++ lkSfV2Std3Src_fns ++ [lk_sf_v2_accel_cb]
  return Lean.toExpr (fns.map Fn.name)

private theorem leaf_preDHNames_eq : lkSfV2AdPostPreDeclHooks.map Fn.name = leafPreDHNames := by
  t_kernel_rfl

private def leafAdPreNames : List Sym := by_elab
  let fns := lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns
  return Lean.toExpr (fns.map Fn.name)

private theorem leaf_adPreNames_eq : lkSfV2AdPreFns.map Fn.name = leafAdPreNames := by
  t_kernel_rfl

public section

/-- Compiled `sfV2GuardEnv` (`lkSfV2GuardSrc_fns`) unconditionally realizes
`lkSfV2DeclDepthNoMDataCoreSpec` (`0` extra hypotheses!). -/
theorem sfV2GuardEnv_has_decl_depth_core (ro : RoState) (Ψ : CodeSpecEnv)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfV2GuardEnv ro Ψ).Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec := by
  have hL1 := sfCanonΓL1_xFree_g ro
  have hSc := sfCanonΓL1_has_is_scalar ro hnd
  have hTag := sfCanonΓL1_has_obj_tag ro hnd
  have hGet := sfCanonΓL1_has_ctor_get ro hnd
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFree := sfCanonΓL1_has_mheap_free ro hnd
  have hGeq : lkSfV2GuardSrc_fns = [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
      lk_sf_v2_cval_depth_no_mdata, lk_sf_v2_decl_depth_no_mdata] := rfl
  have hNm : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro) [lk_sf_v2_name_depth_ok]).Has
      "lk_sf_v2_name_depth_ok" lkSfV2NameDepthOkCoreSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := []) (f := lk_sf_v2_name_depth_ok) (post := [])
      hL1 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_v2_name_depth_ok_core_wp _
          (g_lift_L1 (fs := []) hSc (by decide))
          (g_lift_L1 (fs := []) hTag (by decide))
          (g_lift_L1 (fs := []) hGet (by decide)) xs m Q _ hs)) (fun _ _ _ _ _ h => h)
  have hEx : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro)
      [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata]).Has
      "lk_sf_v2_expr_depth_no_mdata" lkSfV2ExprDepthNoMDataCoreSpec :=
    foldFnEnv_has_of_wpRoInd_split (pre := [lk_sf_v2_name_depth_ok])
      (f := lk_sf_v2_expr_depth_no_mdata) (post := []) hL1 (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_expr_depth_no_mdata_core_wp _
        (g_lift_L1 hSc (by decide)) (g_lift_L1 hMal (by decide)) (g_lift_L1 hFree (by decide))
        (g_lift_L1 hTag (by decide)) (g_lift_L1 hGet (by decide)) hNm xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have hCv : (foldFnEnv ro Ψ (sfCanonΓL1 lkSfRtLiveMod ro)
      [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata, lk_sf_v2_cval_depth_no_mdata]).Has
      "lk_sf_v2_cval_depth_no_mdata" lkSfV2CValDepthNoMDataCoreSpec :=
    foldFnEnv_has_of_wpRoInd_split
      (pre := [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata])
      (f := lk_sf_v2_cval_depth_no_mdata) (post := []) hL1 (by decide)
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_cval_depth_no_mdata_core_wp _
        (g_lift_L1 hSc (by decide)) (g_lift_L1 hGet (by decide))
        (g_lift_L1 (sfCanonΓL1_has_cval_name ro hnd) (by decide))
        (g_lift_L1 (sfCanonΓL1_has_cval_lparams ro hnd) (by decide))
        (g_lift_L1 (sfCanonΓL1_has_cval_type ro hnd) (by decide))
        (fun xs' m' Q' X' hs' => by
          rw [show [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata] =
            [lk_sf_v2_name_depth_ok] ++ [lk_sf_v2_expr_depth_no_mdata] from rfl,
            foldFnEnv_append _ _ hL1, foldFnEnv_eq_of_not_mem (by decide)]
          exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ X' _ (hNm xs' m' Q' X' hs'))
        hEx xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  unfold sfV2GuardEnv; rw [hGeq]
  exact foldFnEnv_has_of_wpRoInd_split
    (pre := [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata, lk_sf_v2_cval_depth_no_mdata])
    (f := lk_sf_v2_decl_depth_no_mdata) (post := []) hL1 (by decide)
    (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_v2_decl_depth_no_mdata_core_wp _
      (g_lift_L1 hSc (by decide)) (g_lift_L1 hGet (by decide))
      (g_lift_L1 (sfCanonΓL1_has_decl_kind ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_decl_val ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_defn_val_value ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_thm_val_value ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_opaque_val_value ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_decl_induct_lparams ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_decl_induct_types ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_indtype_name ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_indtype_type ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_indtype_ctors ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_ctor_decl_name ro hnd) (by decide))
      (g_lift_L1 (sfCanonΓL1_has_ctor_decl_type ro hnd) (by decide))
      (fun xs' m' Q' X' hs' => by
        rw [show [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
            lk_sf_v2_cval_depth_no_mdata] =
          [lk_sf_v2_name_depth_ok] ++ [lk_sf_v2_expr_depth_no_mdata,
            lk_sf_v2_cval_depth_no_mdata] from rfl,
          foldFnEnv_append _ _ hL1, foldFnEnv_eq_of_not_mem (by decide)]
        exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ X' _ (hNm xs' m' Q' X' hs'))
      (fun xs' m' Q' X' hs' => by
        rw [show [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata,
            lk_sf_v2_cval_depth_no_mdata] =
          [lk_sf_v2_name_depth_ok, lk_sf_v2_expr_depth_no_mdata] ++
            [lk_sf_v2_cval_depth_no_mdata] from rfl,
          foldFnEnv_append _ _ hL1, foldFnEnv_eq_of_not_mem (by decide)]
        exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ X' _ (hEx xs' m' Q' X' hs'))
      hCv xs m Q _ hs)) (fun _ _ _ _ _ h => h)

/-- Lifts `lkSfV2DeclDepthNoMDataCoreSpec` directly into `foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns`
for ANY exit-free `Γ0` extending `sfCanonΓL1 lkSfRtLiveMod RoState.empty` (`0` extra hyps!). -/
theorem sfV2AdPre_has_decl_depth_core (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0) :
    (foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns).Has "lk_sf_v2_decl_depth_no_mdata"
      lkSfV2DeclDepthNoMDataCoreSpec := by
  have hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup :=
    UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup
  have hPreNd : (lkSfV2AdPreFns.map Fn.name).Nodup := by
    have hnd := lkSfV2AdLayer_names_nodup
    have hL : lkSfV2AdLayer_fns = lkSfV2AdPreFns ++ lkSfV2AdPostFns := by
      dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPreFns, lkSfV2AdPostFns]; simp [List.append_assoc]
    rw [hL, List.map_append, List.nodup_append] at hnd; exact hnd.1
  have hSplitG : lkSfV2AdPreFns =
      (lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := rfl
  have hGdNotCb : "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdCbSrc_fns.map Fn.name := by
    have hnd := hPreNd
    rw [hSplitG, List.map_append, List.map_append, List.nodup_append] at hnd
    intro hm
    exact hnd.2.2 _ (List.mem_append_right _
      (List.mem_map_of_mem (f := Fn.name) (a := lk_sf_v2_decl_depth_no_mdata)
        (by dsimp only [lkSfV2GuardSrc_fns]; simp))) _ hm rfl
  rw [hSplitG, foldFnEnv_append ro Ψ hxb, foldFnEnv_append ro Ψ hxb]
  let Γs := foldFnEnv ro Ψ Γ0 lkSfV2SimpleInd_fns
  have hLeS : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γs := by
    intro g a b xs m Q X hg
    have hDom : g ∈ lkSfRtLiveMod.fns.map Fn.name := by
      unfold sfCanonΓL1 at hg
      revert hg; generalize lkSfRtLiveMod.fns = fns; intro hg
      have hDS : EnvDomSub (foldFnEnv RoState.empty sfBotCodeSpec
          (fun _ _ _ _ _ _ _ => False) fns) (fns.map Fn.name) := by
        simpa only [List.append_nil] using
          envDomSub_foldFn (ro := RoState.empty) (Ψ := sfBotCodeSpec) (fns := fns) envDomSub_bot
      exact hDS g a b xs m Q X hg
    have hnin : g ∉ lkSfV2SimpleInd_fns.map Fn.name := fun hSI => by
      have hInPre : g ∈ leafAdPreNames := by
        rw [← leaf_adPreNames_eq]; dsimp only [lkSfV2AdPreFns]
        rw [List.map_append, List.map_append]
        exact List.mem_append_left _ (List.mem_append_left _ hSI)
      have hAllF : leafAdPreNames.all (fun s => !sfLiveTree.mem s) = true := by t_kernel_rfl
      have hns : sfLiveTree.mem g = false := by
        have := List.all_eq_true.mp hAllF g hInPre; simpa using this
      have hD := sfBudSccCovers_b.2
      simp only [sfCheckDisj5, Bool.and_eq_true] at hD
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hDom
      have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
        (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2)
      rw [hns] at h1; cases h1
    dsimp only [Γs]; rw [foldFnEnv_eq_of_not_mem hnin]
    exact hxb g a b xs m Q X _ (hL1 g a b xs m Q X hg)
  have hG0 := sfV2GuardEnv_has_decl_depth_core RoState.empty Ψ hndRt
  unfold sfV2GuardEnv at hG0
  have hLeG := g_foldFnEnv_mono (Ψ := Ψ) (fs := lkSfV2GuardSrc_fns) (g_roExtends_empty ro) hLeS
  intro xs m Q X hs
  rw [foldFnEnv_eq_of_not_mem hGdNotCb]
  exact foldFnEnv_xFree _ _ _ _ _ _ _ _ _ _ X _ (hLeG _ _ _ xs m Q X (hG0 xs m Q X hs))

/-- **UNCONDITIONAL `hGdSound` DISCHARGE (`sfV2Leaf_hGdSound_discharged`, `0` Extra Hyps!):**
directly discharges the EXACT `hGdSound` obligation of
`UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed` for **ANY**
`RoFrame`, `F0`, `decl`, and `Roots`, preserving `H0`, `F0`, and
`SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]` verbatim! -/
theorem sfV2Leaf_hGdSound_discharged (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H0 : LkHeapMap)
    (declPtr : BitVec 64) (decl : LkDecl) (Roots : BitVec 64 → Prop)
    (RoFrame F0 : Mem 64 → Prop) (m0 : Mem 64) (Q0 : Post [i32])
    (hDecl0 : LiveDeclIn H0 declPtr decl) (_hRoot0 : Roots declPtr)
    (hm0 : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m0)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m0)
    (hPre0 : lkCps lkSfV2DeclDepthNoMDataSpec (rt, declPtr, 64#64, ()) Q0 m0) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
      [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
      (fun (gd, ()) m1 =>
        Q0 (gd, ()) m1 ∧
        (gd ≠ 2#32 → gd ≠ 0#32 →
          ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
            LkDeclGuardOk 64 decl ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
            LiveDeclIn H1 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1))
      (fun _ _ _ _ => False) := by
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hHasGd := h5.1
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hNin : "lk_sf_v2_decl_depth_no_mdata" ∉ lkSfV2AdPostPreDeclHooks.map Fn.name := fun hm => by
    rw [leaf_preDHNames_eq] at hm
    have ht := List.contains_iff_mem.mpr hm
    have hf : leafPreDHNames.contains "lk_sf_v2_decl_depth_no_mdata" = false := by decide
    rw [ht] at hf; cases hf
  have hHasCore : (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks).Has
      "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec := fun xs mx Qx Xx hs => by
    rw [foldFnEnv_eq_of_not_mem hNin]
    exact hxb _ _ _ xs mx Qx Xx _ (hGdCore xs mx Qx Xx hs)
  have hCall1 := hHasGd (rt, declPtr, 64#64, ()) m0 Q0 (fun _ _ _ _ => False) hPre0
  have hFlat0 : (LkLiveHeapInvCore rt H0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
        RoFrame ⋆ F0)) m0 := by
    dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm0; fperm hm0
  obtain ⟨mC0, mR0, hu0, hd0, hCore0, hRest0⟩ := sep_iff.mp hFlat0
  obtain ⟨live0, hAt0⟩ := lkLiveHeapInvCore_iff_at.mp hCore0
  have hmAt0 : (LkLiveHeapInvCoreAt rt H0 live0 ⋆
      (lkEnvLiveMem H0 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
        RoFrame ⋆ F0)) m0 := sep_iff.mpr ⟨mC0, mR0, hu0, hd0, hAt0, hRest0⟩
  have hCall2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_decl_depth_no_mdata"
      [i64, i64, i64] [i32] (rt, declPtr, 64#64, ()) m0
      (fun (gd, ()) m1 =>
        gd ≠ 2#32 → gd ≠ 0#32 →
          ∃ (H1 : LkHeapMap) (F1 : Mem 64 → Prop),
            LkDeclGuardOk 64 decl ∧
            LkHeapLeOn (HeapReach H0 Roots) H0 H1 ∧
            LiveDeclIn H1 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1)
      (fun _ _ _ _ => False) := by
    apply hHasCore
    dsimp only [lkSfV2DeclDepthNoMDataCoreSpec]
    by_cases hbad : rt = 0#64 ∨ declPtr = 0#64 ∨ (64#64 : BitVec 64) = 0#64
    · rw [ite_eq_left hbad]; intro _ h0; exact absurd rfl h0
    · rw [ite_eq_right hbad]
      refine ⟨H0, live0, decl,
        lkEnvLiveMem H0 envPtr lkenv ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0,
        hDecl0, hmAt0, fun gd m1 hrc hok hmAt1 hne2 hne0 => ?_⟩
      have hgd1 : gd = 1#32 := by
        rcases hrc with rfl | rfl | rfl
        · exact absurd rfl hne0
        · rfl
        · exact absurd rfl hne2
      have hm1Core : (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv ⋆
          sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F0) m1 := by
        have h1 := sep_mono (P' := LkLiveHeapInvCore rt H0)
          (fun _ h => lkLiveHeapInvCore_iff_at.mpr ⟨live0, h⟩) hmAt1
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm h1
      exact ⟨H0, F0, hok hgd1, LkHeapLeOn.refl _ H0, hDecl0, hm1Core,
        lkLiveHeapInvCoreAt_preserves_scratch hmAt0 hmAt1 hOwn0⟩
  exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hCall1 hCall2)


end

#assert_std3 lkSfV2NameDepthOkCoreSpec
#assert_std3 lkSfV2ExprDepthNoMDataCoreSpec
#assert_std3 lkSfV2CValDepthNoMDataCoreSpec
#assert_std3 lkSfV2DeclDepthNoMDataCoreSpec
#assert_std3 sfV2GuardEnv_has_decl_depth_core
#assert_std3 sfV2AdPre_has_decl_depth_core
#assert_std3 sfV2Leaf_hGdSound_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseGates
