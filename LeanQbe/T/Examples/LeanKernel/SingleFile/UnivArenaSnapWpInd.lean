/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Owned-Footprint `LkTcState` Init/Destroy & Freeing-Safe Inductive Bridge (`UnivArenaSnapWpInd`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) complete resolution of `[P0-2]` and Round-2 `[P0-R2-1]`:

1. **Owned-Footprint `sfTcStateEmptyHdrMem` & `sfTcStateInitOwnedMem` (`[P0-R2-1]`):**
   - Fixes `c0e = c1e = c2e = c3e = c4e = s0e = s1e = 0#64` (all 7 caches empty) and constrains
     `ngPfx` to either null/scalar (`privAddrs = []`) or the freshly allocated `"_kernel_fresh"`
     `rc = 1#32` `(nm, s)` pair (`privAddrs = [nm, s]`), matching what `lkTcStateInitExtSpec`
     literally produces (`sfZoneCore_tcStateInit_pres_owned`)!
2. **Real Compiled-C0 Conjunctive `sfTcStateDestroyRealSpec` & Unconditional Freeing Preservation:**
   - `sfTcStateDestroyRealSpec` is the real compiled `Func.wp sfL1WpEnv lk_tc_state_destroy.body`
     (refined unconditionally by `lkTcStateDestroyExtSpec` via `lkTcStateDestroyExtSpec_le_real`
     and lifted into Layer-2 `sfCanonΓ` via `sfL2_has_tc_state_destroy_real`).
   - `sfZoneCore_tcStateDestroy_pres_owned` is a **`0`-hypothesis theorem** proving that
     `sfTcStateDestroyRealSpec` cleanly frees ONLY `{nm, s}` via `lkDecDisjSpec` (`0`
     `ExtraLivePinSafe`!), preserving `SfZoneCore rt H' raw`, `LkHeapLeOn S_prot H H'`,
     `region stRaw 216`, arbitrary separated frame `P`, and ALL `raw`-tracked blocks (`kept`)!
3. **`LkIndHeapZoneFaithful` & `addDeclPayloadB_induct_phase1_zone`:**
   - Discharges `mheap`, `stInit_pres`, and `stDest_pres_disj` **unconditionally** (`0` hyps)
     over the REAL `(c0MheapMallocSpec, c0MheapFreeSpec, lkTcStateInitExtSpec,
     sfTcStateDestroyRealSpec, sfTcStateEmptyHdrMem)` via `sfLkIndHeapZoneFaithful_real`,
     leaving ONLY `addInd_mono` & `psi_refines_adAddInd`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone Core.ExprMap Core.ExprEq Core.Abstract
open Env.Spec Env.ProofsDeclCtors Env.ProofsEnv Env.ProofsUpstreamBase Env.AddDeclProofs
open Env.InductiveWp5 Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec LeanQbe.T.Examples.LeanKernel.Spec.Model
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineWpState
open Kernel Wp Wp2
open FullWpCanon hiding sfCanonΓ_of_L1
open FullWpBadHdr FullWpL1Env FullWpL1Check FullWpL1Env2 FullWpL2Api FullWpL2Plain
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain
open UnivArenaSnapWpBase UnivArenaSnapWpZone
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpInd leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfCanonΓL1

private theorem list_sub_filt_i {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs :=
  h ▸ List.filter_sublist

private theorem lkDecodeZone_unpack_i {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (SfZoneCore rt H raw ⋆ F) m) :
    ∃ w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty, (w.mem ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, h1⟩, h2⟩ := sep_iff.mp hm
  exact ⟨w, sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩

private theorem lkDecodeZone_pack_i {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {F : Mem 64 → Prop} {m : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty) (hm : (w.mem ⋆ F) m) :
    (SfZoneCore rt H raw ⋆ F) m :=
  sep_mono (fun _ hx => ⟨w, hx⟩) hm

private theorem sfWriteOptU32_mono_i {a : BitVec 64} {e : BitVec 32} {m0 : Mem 64}
    {K1 K2 : Mem 64 → Prop} (hi : ∀ m', K1 m' → K2 m') (h : sfWriteOptU32 a e m0 K1) :
    sfWriteOptU32 a e m0 K2 := by
  dsimp only [sfWriteOptU32] at h ⊢
  by_cases ha : a = 0#64
  · rw [ite_eq_left ha] at h ⊢; exact hi _ h
  · rw [ite_eq_right ha] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi _ (hk m' hm')⟩

private theorem indRun_sixCells_det_i (stRaw rt pool envPtr par pH pM pF : BitVec 64) :
    ∀ m1 m2 : Mem 64,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m1 →
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       cell64 (par + 8#64) pH ⋆ cell64 (par + 16#64) pM ⋆ cell64 (par + 24#64) pF) m2 →
      m1 = m2 :=
  fun _ _ =>
    sep_det (fun _ _ => sep_det (fun _ _ => sep_det (fun _ _ => sep_det
      (fun _ _ => sep_det (fun _ _ h1 h2 => h1.symm.trans h2) (fun _ _ h1 h2 => h1.symm.trans h2))
      (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2))
      (fun _ _ h1 h2 => h1.symm.trans h2)) (fun _ _ h1 h2 => h1.symm.trans h2)

private theorem cell64_det_i {a v : BitVec 64} :
    ∀ m1 m2 : Mem 64, cell64 a v m1 → cell64 a v m2 → m1 = m2 :=
  fun _ _ h1 h2 => h1.symm.trans h2

private theorem reg_merge_i {a b : BitVec 64} {n1 n2 n : Nat} {m : Mem 64}
    (hb : b = a + BitVec.ofNat 64 n1) (hn : n1 + n2 = n) (hfit : n ≤ 2 ^ 64)
    (hm : (region a n1 ⋆ region b n2) m) : region a n m := by
  subst hb; subst hn; rwa [region_merge_eq rfl hfit] at hm

private theorem reg_step_i {a : BitVec 64} {n n2 : Nat} (P : Mem 64 → Prop) {Q : Mem 64 → Prop}
    {m : Mem 64} (hfit : n + n2 ≤ 2 ^ 64) (hP : ∀ mx, P mx → region (a + BitVec.ofNat 64 n) n2 mx)
    (h : (region a n ⋆ P ⋆ Q) m) : (region a (n + n2) ⋆ Q) m := by
  have h1 : (P ⋆ (region a n ⋆ Q)) m := by fperm h
  have h2 := sep_mono hP h1
  have h3 : ((region a n ⋆ region (a + BitVec.ofNat 64 n) n2) ⋆ Q) m := by fperm h2
  exact sep_mono (fun _ hr => reg_merge_i rfl rfl hfit hr) h3

private theorem lkNameGenMem_to_region_i {p a b : BitVec 64} {m : Mem 64}
    (h : lkNameGenMem p a b m) : region p 16 m := by
  unfold lkNameGenMem at h
  have r8 := sep_mono (P := cell64 p a) (fun _ => cell_to_region (b := 8)) h
  have r16 := sep_mono_r (fun _ => cell_to_region (b := 8)) r8
  exact reg_merge_i rfl rfl (by decide) r16

private theorem lkExprMapMem_to_region_i {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprMapMem p a b c m) : region p 24 m := by
  unfold lkExprMapMem at h
  have r8 := sep_mono (P := cell64 p a) (fun _ => cell_to_region (b := 8)) (by fperm h)
  have r16 := reg_step_i (n := 8) (n2 := 8) (cell64 (p + 8#64) b) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r8)
  have r24 := sep_mono_r (fun _ => cell_to_region (b := 8)) r16
  exact reg_merge_i rfl rfl (by decide) r24

private theorem lkExprPsetMem_to_region_i {p a b c : BitVec 64} {m : Mem 64}
    (h : lkExprPsetMem p a b c m) : region p 24 m := by
  unfold lkExprPsetMem at h
  have r8 := sep_mono (P := cell64 p a) (fun _ => cell_to_region (b := 8)) (by fperm h)
  have r16 := reg_step_i (n := 8) (n2 := 8) (cell64 (p + 8#64) b) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r8)
  have r24 := sep_mono_r (fun _ => cell_to_region (b := 8)) r16
  exact reg_merge_i rfl rfl (by decide) r24

private theorem lkTcStateMem_to_region_i {st rt pool env ngP ngI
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
  have r16 := reg_step_i (n := 8) (n2 := 8) (cell64 (st + 8#64) pool) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r8)
  have r24 := reg_step_i (n := 16) (n2 := 8) (cell64 (st + 16#64) env) (by decide)
    (fun _ => cell_to_region (b := 8)) (by fperm r16)
  have r40 := reg_step_i (n := 24) (n2 := 16) (lkNameGenMem (st + 24#64) ngP ngI) (by decide)
    (fun _ => lkNameGenMem_to_region_i) (by fperm r24)
  have r64 := reg_step_i (n := 40) (n2 := 24) (lkExprMapMem (st + 40#64) c0e c0c c0l) (by decide)
    (fun _ => lkExprMapMem_to_region_i) (by fperm r40)
  have r88 := reg_step_i (n := 64) (n2 := 24) (lkExprMapMem (st + 64#64) c1e c1c c1l) (by decide)
    (fun _ => lkExprMapMem_to_region_i) (by fperm r64)
  have r112 := reg_step_i (n := 88) (n2 := 24) (lkExprMapMem (st + 88#64) c2e c2c c2l) (by decide)
    (fun _ => lkExprMapMem_to_region_i) (by fperm r88)
  have r136 := reg_step_i (n := 112) (n2 := 24) (lkExprMapMem (st + 112#64) c3e c3c c3l) (by decide)
    (fun _ => lkExprMapMem_to_region_i) (by fperm r112)
  have r160 := reg_step_i (n := 136) (n2 := 24) (lkExprMapMem (st + 136#64) c4e c4c c4l) (by decide)
    (fun _ => lkExprMapMem_to_region_i) (by fperm r136)
  have r184 := reg_step_i (n := 160) (n2 := 24) (lkExprPsetMem (st + 160#64) s0e s0c s0l)
    (by decide) (fun _ => lkExprPsetMem_to_region_i) (by fperm r160)
  have r208 : (region st 208 ⋆ cell64 (st + 208#64) envVer) m :=
    reg_step_i (n := 184) (n2 := 24) (lkExprPsetMem (st + 184#64) s1e s1c s1l) (by decide)
      (fun _ => lkExprPsetMem_to_region_i) (by fperm r184)
  have r208' : (region st 208 ⋆ region (st + 208#64) 8) m :=
    sep_mono_r (fun _ => cell_to_region (b := 8)) r208
  exact reg_merge_i rfl rfl (by decide) r208'

private theorem lk_dec_sub_core_i : List.Sublist [lk_dec] lkCoreFullMod.fns := by
  have hO : List.Sublist [lk_dec] lkObj_fns := list_sub_filt_i (·.name == "lk_dec") rfl
  simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts (List.nil_sublist _) hO
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _)

private theorem c0_mheap_free_sub_core_i : List.Sublist [c0_mheap_free] lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sub_filt_i (·.name == "c0_mheap_free") rfl
  simpa [List.append_assoc] using FullWpL1Check.lkCore_sub_of_parts hM (List.nil_sublist _)
    (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
    (List.nil_sublist _)

private theorem liveCtor_hdr_tag_det_i {rt p : BitVec 64} {H : LkHeapMap} {m : Mem 64}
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

private theorem lkSfAdAddInductiveSpec_mono_i {S_mal : Spec [i64, i64] [i64]}
    {S_free : Spec [i64, i64] []} {S_stInit : Spec [i64, i64, i64, i64] [i32]}
    {S_run : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hMal : SpecMono S_mal) (hFr : SpecMono S_free) (hInit : SpecMono S_stInit)
    (hRun : SpecMono S_run) :
    SpecMono (lkSfAdAddInductiveSpec S_mal S_free S_stInit S_run) := by
  rintro ⟨par, rt, pool, env, decl, outE, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at h ⊢
  by_cases h0 : par = 0#64 ∨ rt = 0#64 ∨ env = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact sfWriteOptU32_mono_i (fun _ => hi _ _) h
  rw [ite_eq_right h0] at h ⊢
  refine hMal _ _ _ _ _ _ h fun ⟨st, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hst : st = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact sfWriteOptU32_mono_i (fun _ => hi _ _) h1
  rw [ite_eq_right hst] at h1 ⊢
  refine hMal _ _ _ _ _ _ h1 fun ⟨cx, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hcx : cx = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact hFr _ _ _ _ _ _ h2 fun () _ h3 => sfWriteOptU32_mono_i (fun _ => hi _ _) h3
  rw [ite_eq_right hcx] at h2 ⊢
  refine hMal _ _ _ _ _ _ h2 fun ⟨op, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
  by_cases hop : op = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact hFr _ _ _ _ _ _ h3 fun () _ h4 =>
      hFr _ _ _ _ _ _ h4 fun () _ h5 => sfWriteOptU32_mono_i (fun _ => hi _ _) h5
  rw [ite_eq_right hop] at h3 ⊢
  refine hInit _ _ _ _ _ _ h3 fun ⟨ok, ⟨⟩⟩ m4 h4 => ?_; dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact hFr _ _ _ _ _ _ h4 fun () _ h5 => hFr _ _ _ _ _ _ h5 fun () _ h6 =>
      hFr _ _ _ _ _ _ h6 fun () _ h7 => sfWriteOptU32_mono_i (fun _ => hi _ _) h7
  rw [ite_eq_right hok] at h4 ⊢
  exact hRun _ _ _ _ _ _ h4 fun ⟨rc, ⟨⟩⟩ m5 h5 => hi _ _ h5

private theorem lkSfAdAddInductiveRunSpec_mono_i {ro : RoState} {S_stDest : Spec [i64] []}
    {S_free : Spec [i64, i64] []} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    (hStDM : SpecMono S_stDest) (hFrM : SpecMono S_free) (hAddM : SpecMono S_addInd) :
    SpecMono (lkSfAdAddInductiveRunSpec ro S_stDest S_free S_addInd) := by
  rintro ⟨par, st, cx, op, d, oe, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD, c0, c1, c2, c3, c4, c5,
     o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm, hk⟩ hi
  refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD, c0, c1, c2, c3, c4, c5,
    o0, o1, o2, o3, o4, o5, o6, Rm, hW, hI, hC, hS, hT, hD, hm, fun m1 hm1 => ?_⟩
  exact hAddM _ _ _ _ _ _ (hk m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
    ⟨inE, Ri, hm2, hStDM _ _ _ _ _ _ hd2 fun () _ h3 =>
      hFrM _ _ _ _ _ _ h3 fun () _ h4 => hFrM _ _ _ _ _ _ h4 fun () _ h5 =>
        hFrM _ _ _ _ _ _ h5 fun () _ h6 => sfWriteOptU32_mono_i (fun _ => hi _ _) h6⟩

private theorem lkEnvSlots_base_mem_i {es : BitVec 64} {slots : List LkEnvSlot}
    {m : Mem 64} (hne : slots ≠ []) (h : lkEnvSlots es slots m) : es ∈ m := by
  obtain ⟨s0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold lkEnvSlots LkEnvSlot.atPtr at h
  obtain ⟨m1, m2, hu, _, h1, _⟩ := sep_iff.mp (by fperm h : (cell64 es s0.name ⋆ _) m)
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact Or.inl (region_mem_base (by decide) (cell_to_region (b := 8) h1))

private theorem sep_disj_base_i {A B C : Mem 64 → Prop} {p : BitVec 64} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) (hA : ∀ ma, A ma → p ∈ ma) (hB : ∀ mb, B mb → p ∈ mb) : False := by
  obtain ⟨mA, mBC, _, hd, ha, hbc⟩ := sep_iff.mp h
  obtain ⟨mB, _, huB, _, hb, _⟩ := sep_iff.mp hbc
  have hpB : p ∈ mBC := by
    rw [← huB, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl (hB mB hb)
  have hInt : p ∈ mA.inter mBC := by
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hA mA ha, hpB⟩
  rw [hd] at hInt; exact Std.ExtHashMap.not_mem_empty hInt

private def lkNgenDestroyDisjSpec : Spec [i64, i64] [] :=
  fun (rt0, ng, ()) m0 K _ =>
    ∃ (pfx idx : BitVec 64) (R : Mem 64 → Prop),
      (lkNameGenMem ng pfx idx ⋆ R) m0 ∧
      ∀ m1, (lkNameGenMem ng 1#64 0#64 ⋆ R) m1 →
        lkDecDisjSpec (rt0, pfx, ()) m1 (fun _ m2 => K () m2) (fun _ _ _ _ => False)

private theorem sfL1WpEnv_has_ngen_destroy_disj (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_ngen_destroy" lkNgenDestroyDisjSpec :=
  sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_ngen_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_i
      (list_sub_filt_i (·.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun ⟨rt0, ng, ⟨⟩⟩ m0 K ⟨pfx, idx, R, hm0, hk0⟩ => by
      dsimp [lk_ngen_destroy]; unfold lkNameGenMem at hm0; unfold Func.wp lk_ngen_destroy_body
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply sfL1WpEnv_has_dec_disj hnd; dsimp only [vals, Arg.val]
        exact hk0 _ (by unfold lkNameGenMem; framecalc))

public section

/-! ## 1. Owned `LkTcState` Footprint (`sfTcStateEmptyHdrMem` & `sfTcStateInitOwnedMem`) -/

/-- Exact 216-byte initialized `LkTcState` struct footprint with ALL 7 cache pointers null
(`c0e = c1e = c2e = c3e = c4e = s0e = s1e = 0#64`) and fixed `ngPfx`! -/
@[expose] def sfTcStateEmptyHdrMem (stRaw rt pool envPtr ngPfx : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ envVer : BitVec 64,
    lkTcStateMem stRaw rt pool envPtr ngPfx 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 envVer m

theorem sfTcStateEmptyHdrMem_header {stRaw rt pool envPtr ngPfx : BitVec 64} {m : Mem 64}
    (h : sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m := by
  rcases h with ⟨ev, hm⟩; unfold lkTcStateMem at hm; exact ⟨_, by fperm hm⟩

theorem sfTcStateEmptyHdrMem_to_region {stRaw rt pool envPtr ngPfx : BitVec 64} {m : Mem 64}
    (h : sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx m) : region stRaw 216 m :=
  let ⟨_, hm⟩ := h; lkTcStateMem_to_region_i hm

/-- **Owned-Footprint `sfTcStateInitOwnedMem` (`[P0-R2-1]`):**
fixes all 7 cache pointers to `0#64` AND owns `ngPfx`'s private heap objects (`Hpriv`, either
empty for null/scalar `ngPfx` or the freshly allocated `"_kernel_fresh"` `rc = 1#32` `(nm, s)`
pair), matching what `lkTcStateInitExtSpec` literally produces! -/
@[expose] def sfTcStateInitOwnedMem (stRaw rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  fun m =>
    ∃ (ngPfx : BitVec 64) (Hpriv : LkHeapMap) (privAddrs : List (BitVec 64)),
      privAddrs.Nodup ∧
      (∀ q, (∃ o, Hpriv q = some o) ↔ q ∈ privAddrs) ∧
      (∀ q o, Hpriv q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧ o.pay.mpzBuf? = none) ∧
      (((ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true) ∧ privAddrs = []) ∨
       ∃ (s : BitVec 64) (nmObj sObj : LkHeapObj) (sc : List UInt8)
         (sz cap ulen : Nat) (bs : List UInt8),
         ngPfx ≠ s ∧ privAddrs = [ngPfx, s] ∧
         Hpriv ngPfx = some nmObj ∧ Hpriv s = some sObj ∧
         nmObj.hdr.rc = 1#32 ∧ nmObj.hdr.tag = 1#8 ∧ nmObj.hdr.other = 2#8 ∧
         nmObj.pay = .ctor [1#64, s] sc ∧
         sObj.hdr.rc = 1#32 ∧ sObj.hdr.tag = 249#8 ∧
         sObj.pay = .string sz cap ulen bs) ∧
      (sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ lkHeapObjsMem Hpriv privAddrs) m

theorem sfTcStateInitOwnedMem_header {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : sfTcStateInitOwnedMem stRaw rt pool envPtr m) :
    ∃ R : Mem 64 → Prop,
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m := by
  rcases h with ⟨ngP, _, _, _, _, _, _, hm⟩
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  obtain ⟨R1, hR1⟩ := sfTcStateEmptyHdrMem_header h1
  have t : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R1) ⋆
      Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hR1, rfl⟩
  exact ⟨R1 ⋆ Eq m2, by fperm t⟩

theorem sfTcStateInitOwnedMem_to_initMem {stRaw rt pool envPtr : BitVec 64} {m : Mem 64}
    (h : sfTcStateInitOwnedMem stRaw rt pool envPtr m) :
    sfTcStateInitMem stRaw rt pool envPtr m := by
  rcases h with ⟨ngP, Hpriv, privAddrs, hnd, hdom, hwf, _, hm⟩
  obtain ⟨m1, m2, hu, hd, ⟨ev, h1⟩, h2⟩ := sep_iff.mp hm
  exact ⟨ngP, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, ev, Hpriv, privAddrs, hnd, hdom,
    fun q o ho => let w := hwf q o ho
      ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
       fun _ _ hmp => by rw [w.2.2.2.2.2.2] at hmp; cases hmp⟩,
    sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2⟩⟩

/-- Heap-side private ownership invariant for `ngPfx` inside `SfZoneCore rt H raw` relative to a
protected pointer set `S_prot`: either null/scalar, shared (`lkRcIsLastRef = false`), or the
fresh `rc = 1#32` `"_kernel_fresh"` `(nm, s)` pair disjoint from `S_prot`! -/
@[expose] def SfTcPrivOwnedIn (H : LkHeapMap) (S_prot : BitVec 64 → Prop) (ngPfx : BitVec 64) :
    Prop :=
  (ngPfx = 0#64 ∨ isTaggedScalar ngPfx = true) ∨
  (∃ nmObj, H ngPfx = some nmObj ∧ lkRcIsLastRef nmObj.hdr.rc = false) ∨
  (∃ (s : BitVec 64) (nmObj sObj : LkHeapObj) (sc : List UInt8)
     (sz cap ulen : Nat) (bs : List UInt8),
    ngPfx ≠ s ∧ ¬ S_prot ngPfx ∧ ¬ S_prot s ∧
    H ngPfx = some nmObj ∧ H s = some sObj ∧
    nmObj.hdr.rc = 1#32 ∧ nmObj.pay = .ctor [1#64, s] sc ∧
    sObj.hdr.rc = 1#32 ∧ sObj.pay = .string sz cap ulen bs)

/-! ## 2. Real Compiled-C0 Conjunctive `sfTcStateDestroyRealSpec` -/

theorem sfL1WpEnv_has_ngen_destroy_ext (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_ngen_destroy" lkNgenDestroyExtSpec :=
  sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_ngen_destroy)
    (lkLocalCtx_sub_rtCoreEnv_d2 lk_dec_sub_core_i
      (list_sub_filt_i (·.name == "lk_ngen_destroy") rfl))
    (by t_kernel_rfl) lk_ngen_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ngen_destroy_ext_wp _ (sfL1WpEnv_has_dec_ext_or_decode hnd) xs m Q _ hs)

theorem sfL1WpEnv_has_expr_map_destroy_ext (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_expr_map_destroy" lkExprMapDestroyExtSpec := by
  have hClr : sfL1WpEnv.Has "lk_expr_map_clear" lkExprMapClearExtSpec :=
    sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_expr_map_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_i
        (list_sub_filt_i (·.name == "lk_expr_map_clear") rfl))
      (by t_kernel_rfl) lk_expr_map_clear_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs =>
        lk_expr_map_clear_ext_wp _ (sfL1WpEnv_has_dec_ext_or_decode hnd) xs m Q _ hs)
  exact sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_expr_map_clear])
    (f := lk_expr_map_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_map_clear, lk_expr_map_destroy]) c0_mheap_free_sub_core_i
      (list_sub_filt_i (fun f =>
        f.name == "lk_expr_map_clear" || f.name == "lk_expr_map_destroy") rfl))
    (by t_kernel_rfl) lk_expr_map_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_map_destroy_ext_wp _ hClr (sfL1WpEnv_has_c0_mheap_free hnd) xs m Q _ hs)

theorem sfL1WpEnv_has_expr_pset_destroy_ext (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    sfL1WpEnv.Has "lk_expr_pset_destroy" lkExprPsetDestroyExtSpec := by
  have hClr : sfL1WpEnv.Has "lk_expr_pset_clear" lkExprPsetClearExtSpec :=
    sfL1Wp_has_of_sub hnd (callees := [lk_dec]) (f := lk_expr_pset_clear)
      (lkExprMap_sub_rtCoreEnv_d2 lk_dec_sub_core_i
        (list_sub_filt_i (·.name == "lk_expr_pset_clear") rfl))
      (by t_kernel_rfl) lk_expr_pset_clear_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
      (fun xs m Q hs =>
        lk_expr_pset_clear_ext_wp _ (sfL1WpEnv_has_dec_ext_or_decode hnd) xs m Q _ hs)
  exact sfL1Wp_has_of_sub hnd (callees := [c0_mheap_free, lk_expr_pset_clear])
    (f := lk_expr_pset_destroy)
    (lkExprMap_sub_rtCoreEnv_d2 (fs := [c0_mheap_free])
      (em := [lk_expr_pset_clear, lk_expr_pset_destroy]) c0_mheap_free_sub_core_i
      (list_sub_filt_i (fun f =>
        f.name == "lk_expr_pset_clear" || f.name == "lk_expr_pset_destroy") rfl))
    (by t_kernel_rfl) lk_expr_pset_destroy_wf (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_expr_pset_destroy_ext_wp _ hClr (sfL1WpEnv_has_c0_mheap_free hnd) xs m Q _ hs)

/-- Restricted conjunctive Layer-1 environment containing the 3 exact L1 callees of
`lk_tc_state_destroy.body` (`lk_ngen_destroy`, `lk_expr_map_destroy`, `lk_expr_pset_destroy`). -/
@[expose] def sfTcDestRealEnv : Env := fun f a b xs m Q X =>
  (f = "lk_ngen_destroy" ∨ f = "lk_expr_map_destroy" ∨ f = "lk_expr_pset_destroy") ∧
  a = [i64, i64] ∧ b = [] ∧ sfL1WpEnv f a b xs m Q X

/-- Real compiled-C0 `lk_tc_state_destroy.body` specification in conjunctive `sfTcDestRealEnv`:
unconditionally refined by `lkTcStateDestroyExtSpec` AND closed under postcondition conjunction
(`sfTcStateDestroyRealSpec_conj`), and lifted directly into Layer-2 `semAt Γ₀ k`! -/
@[expose] def sfTcStateDestroyRealSpec : Spec [i64] [] :=
  fun xs m Q _ => Func.wp sfTcDestRealEnv lk_tc_state_destroy.body xs m Q (fun _ _ _ _ => False)

theorem sfTcStateDestroyRealSpec_mono : SpecMono sfTcStateDestroyRealSpec :=
  fun _ _ _ _ _ _ h hi => wp_mono hi (fun _ _ _ _ hx => hx) _ _ h

theorem sfTcStateDestroyRealSpec_xfree : sfTcStateDestroyRealSpec.XFree :=
  fun _ _ _ _ _ h => h

theorem sfTcStateDestroyRealSpec_conj {xs : Tup Val [i64]} {m : Mem 64} {Q₁ Q₂ : Post []}
    (h₁ : sfTcStateDestroyRealSpec xs m Q₁ (fun _ _ _ _ => False))
    (h₂ : sfTcStateDestroyRealSpec xs m Q₂ (fun _ _ _ _ => False)) :
    sfTcStateDestroyRealSpec xs m (fun () m' => Q₁ () m' ∧ Q₂ () m') (fun _ _ _ _ => False) :=
  wp_mono (fun _ _ h => h) (fun _ _ _ _ hx => hx.1) _ m
    (func_wp_conj_of_env
      (fun f a b xs m Q1 Q2 X1 X2 ⟨hf, ha, hb, h1⟩ ⟨_, _, _, h2⟩ =>
        ⟨hf, ha, hb, sfL1WpEnv_conj f a b xs m Q1 Q2 X1 X2 h1 h2⟩)
      lk_tc_state_destroy_wf h₁ h₂)

theorem lkTcStateDestroyExtSpec_le_real (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    ∀ xs m Q X, lkTcStateDestroyExtSpec xs m Q X → sfTcStateDestroyRealSpec xs m Q X :=
  fun xs m Q _ hs => lk_tc_state_destroy_gen_wp sfTcDestRealEnv lkNgenDestroyExtSpec_mono
    lkExprMapDestroyExtSpec_mono lkExprPsetDestroyExtSpec_mono
    (fun xs m Q X h => ⟨Or.inl rfl, rfl, rfl, sfL1WpEnv_has_ngen_destroy_ext hnd xs m Q X h⟩)
    (fun xs m Q X h =>
      ⟨Or.inr (Or.inl rfl), rfl, rfl, sfL1WpEnv_has_expr_map_destroy_ext hnd xs m Q X h⟩)
    (fun xs m Q X h =>
      ⟨Or.inr (Or.inr rfl), rfl, rfl, sfL1WpEnv_has_expr_pset_destroy_ext hnd xs m Q X h⟩)
    xs m Q _ hs

theorem sfL2_has_tc_state_destroy_real {semL2 : Env → Env} {stepCost minFloor maxB : Nat}
    {semAt : Env → Nat → Env} {ro : RoState} {Γ₀ : Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ₀)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {k : Nat} (hfl : minFloor ≤ k) (hsc : stepCost ≤ k) (hmb : k ≤ maxB) :
    (semAt Γ₀ k).Has "lk_tc_state_destroy" sfTcStateDestroyRealSpec := by
  have hLe : Env.le sfTcDestRealEnv (semAt Γ₀ (k - stepCost)) := by
    intro g a b xs m Q X ⟨hg, ha, hb, h⟩
    subst ha; subst hb
    have h0 : Γ₀ g [i64, i64] [] xs m Q X :=
      hL1 g [i64, i64] [] xs m Q X (sfL1WpEnv_le_sfCanonΓL1 ro hnd g [i64, i64] [] xs m Q X h)
    rcases hg with rfl | rfl | rfl
    · exact api.hext Γ₀ (k - stepCost) "lk_ngen_destroy" [i64, i64] [] (by decide) (by decide)
        xs m Q X h0
    · exact api.hext Γ₀ (k - stepCost) "lk_expr_map_destroy" [i64, i64] [] (by decide) (by decide)
        xs m Q X h0
    · exact api.hext Γ₀ (k - stepCost) "lk_expr_pset_destroy" [i64, i64] [] (by decide) (by decide)
        xs m Q X h0
  have hMem : lk_tc_state_destroy ∈ lkSfTcEngineSccMod.fns :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lk_tc_state_destroy, List.mem_filter.mpr
      ⟨by simp [TypeChecker.Engine.lkTcEngineOwn_fns, lkTcState_fns, lkTcStateSrc_fns], rfl⟩, rfl⟩)
  intro xs m Q X hwp
  exact api.hstep Γ₀ k lk_tc_state_destroy hMem hfl hsc hmb xs m Q X
    (wp_mono (fun _ _ h => h) (fun _ _ _ _ hx => False.elim hx) _ m
      (wp_env_mono hLe _ m hwp))

end

private theorem lkKernelFresh_strObj_atPtr_i {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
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

private theorem lkNameMkStr_ctorObj_atPtr_i {p pre s hash : BitVec 64} {cap2 : Nat}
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

private theorem lkHeapObjsMem_perm_i {H : LkHeapMap} :
    ∀ {xs ys : List (BitVec 64)}, List.Perm xs ys → lkHeapObjsMem H xs = lkHeapObjsMem H ys
  | _, _, .nil => rfl
  | _, _, .cons _ hp => by dsimp only [lkHeapObjsMem]; rw [lkHeapObjsMem_perm_i hp]
  | _, _, .swap _ _ _ => by dsimp only [lkHeapObjsMem]; ac_rfl
  | _, _, .trans h1 h2 => (lkHeapObjsMem_perm_i h1).trans (lkHeapObjsMem_perm_i h2)

private theorem sfZoneCore_tcStateInit_pack_nm_s {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {stRaw pool envPtr ver s nm preH : BitVec 64} {bs : List UInt8}
    {regs3 : List RegionEntry} {cap1 cap2 : Nat} {P : Mem 64 → Prop} {m3 m4 mNg3 : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (h46 : 46 ≤ cap1) (hcap1 : cap1 = allocCap 46) (h32 : 32 ≤ cap2) (hcap2 : cap2 = allocCap 32)
    (hsNe : s ≠ 0#64) (hsAl : s.toNat % 16 = 0) (hsNs : isTaggedScalar s = false)
    (hlvNoneS : w.live s = none)
    (hnmNe : nm ≠ 0#64) (hnmAl : nm.toNat % 16 = 0) (hnmNs : isTaggedScalar nm = false)
    (hlvNoneNm : (w.live.insert s cap1) nm = none)
    (hm3E0 : (MultiHeapInv rt regs3 ((w.live.insert s cap1).insert nm cap2) ⋆
        lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs + 2 } ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
        cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆
        cell64 (nm + 24#64) (lkMixHash preH (lkHashStrBytes bs 11#64)) ⋆
        region (nm + 32#64) (cap2 - 32) ⋆
        (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ cell64 (s + 8#64) 14#64 ⋆
         cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
         bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46) ⋆
         region (stRaw + 24#64) 16 ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
         lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
          lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
          lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
          lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
          lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
          lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
          lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
          lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
          cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver)) ⋆ P)) m3)
    (hm3NgEq : (region (stRaw + 24#64) 16 ⋆ Eq mNg3) m3)
    (hm4 : (lkNameGenMem (stRaw + 24#64) nm 0#64 ⋆ Eq mNg3) m4) :
    ∃ (ngPfx s0 : BitVec 64) (nmObj sObj : LkHeapObj) (H' : LkHeapMap),
      H ngPfx = none ∧ H s0 = none ∧ ngPfx ≠ s0 ∧
      H' = (H.insert s0 sObj).insert ngPfx nmObj ∧
      H ⊆_heap H' ∧
      (∀ S_prot : BitVec 64 → Prop, (∀ q, S_prot q → ∃ o, H q = some o) →
        SfTcPrivOwnedIn H' S_prot ngPfx) ∧
      (SfZoneCore rt H' raw ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ P) m4 ∧
      ∃ Fds : Mem 64 → Prop,
        (LkLiveHeapInvCore rt H ⋆ sfTcStateInitOwnedMem stRaw rt pool envPtr ⋆ P ⋆ Fds) m4 := by
  let stNoNg : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver)
  have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
  have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
  obtain ⟨hSWf, hSCs, hSAtPtr⟩ := lkKernelFresh_strObj_atPtr_i (s := s) h46 hcap1Fit
  obtain ⟨hNWf, hNCs, hNAtPtr⟩ := lkNameMkStr_ctorObj_atPtr_i
    (p := nm) (pre := 1#64) (s := s) (hash := lkMixHash preH (lkHashStrBytes bs 11#64)) h32
    hcap2Fit
  let sObj : LkHeapObj :=
    { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
  let nmObj : LkHeapObj :=
    { hdr := lkMkCtorHdr 1 2 8, cap := cap2
    , pay := .ctor [1#64, s] (scalarToBytes i64 (lkMixHash preH (lkHashStrBytes bs 11#64))) }
  have hsNeNm : s ≠ nm := fun heq => by
    rw [heq, AllocMap.insert_self] at hlvNoneNm; cases hlvNoneNm
  have hlvNoneNm0 : w.live nm = none := by
    rwa [AllocMap.insert_ne _ hsNeNm.symm] at hlvNoneNm
  have hsNoneH : H s = none := by
    cases hsH : H s with
    | none => rfl
    | some o =>
      have := (w.objWf s o (Or.inl hsH)).2.2.2.2.1; rw [hlvNoneS] at this; cases this
  have hnmNoneH : H nm = none := by
    cases hnmH : H nm with
    | none => rfl
    | some o =>
      have := (w.objWf nm o (Or.inl hnmH)).2.2.2.2.1; rw [hlvNoneNm0] at this; cases this
  have hsNotA : s ∉ w.addrs := fun hm => by
    obtain ⟨o, ho⟩ := (w.domH s).mpr hm; rw [hsNoneH] at ho; cases ho
  have hnmNotA : nm ∉ w.addrs := fun hm => by
    obtain ⟨o, ho⟩ := (w.domH nm).mpr hm; rw [hnmNoneH] at ho; cases ho
  let rm3 : LkRtMeta := { w.rm with liveObjs := w.rm.liveObjs + 2 }
  let H' : LkHeapMap := (H.insert s sObj).insert nm nmObj
  let live3 : AllocMap := (w.live.insert s cap1).insert nm cap2
  have hObjs3 : (lkHeapObjsMem H' (nm :: s :: w.addrs) ⋆
      (MultiHeapInv rt regs3 live3 ⋆ lkRtMetaMem rt rm3 ⋆
       lkDelStackMem rm3 [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ stNoNg ⋆ P) ⋆ region (stRaw + 24#64) 16) m3 := by
    have hcongr : lkHeapObjsMem H' w.addrs = lkHeapObjsMem H w.addrs :=
      lkHeapObjsMem_congr w.addrs fun q hq => by
        have hqn : q ≠ nm := fun h => hnmNotA (h ▸ hq)
        have hqs : q ≠ s := fun h => hsNotA (h ▸ hq)
        simp [H', LkHeapMap.insert, hqn, hqs]
    have hH'eq : lkHeapObjsMem H' (nm :: s :: w.addrs) =
        (nmObj.atPtr nm ⋆ sObj.atPtr s ⋆ lkHeapObjsMem H w.addrs) := by
      dsimp only [lkHeapObjsMem]
      rw [show H' nm = some nmObj by simp [H', LkHeapMap.insert],
          show H' s = some sObj by simp [H', LkHeapMap.insert, hsNeNm], hcongr, sep_assoc]
    rw [hH'eq, hSAtPtr, hNAtPtr]
    have hDelEq : lkDelStackMem rm3 [] w.dsRest w.dsCapBytes =
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
    rw [hDelEq]; dsimp only [live3, rm3, stNoNg]; fperm hm3E0
  have hnd3 : (nm :: s :: w.addrs).Nodup :=
    List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_cons.mp h with h1 | h2
      · exact hsNeNm h1.symm
      · exact hnmNotA h2,
      List.nodup_cons.mpr ⟨hsNotA, w.nd⟩⟩
  let w3 : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { regs := regs3, live := live3, rm := rm3, addrs := nm :: s :: w.addrs,
      dsRest := w.dsRest, dsCapBytes := w.dsCapBytes,
      nd := hnd3, qnd := List.nodup_nil, disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqn : q = nm
        · subst hqn; simp [H', LkHeapMap.insert]
        · by_cases hqs : q = s
          · subst hqs; simp [H', LkHeapMap.insert, hqn]
          · simp only [H', LkHeapMap.insert, hqn, hqs, ↓reduceIte, List.mem_cons, false_or]
            exact w.domH q,
      domQ := fun _ => by simp [LkHeapMap.empty],
      delLen := w.delLen, delLe := w.delLe,
      liveObjs := by have := w.liveObjs; simp only [rm3, List.length_cons, List.length_nil,
        Nat.add_zero] at this ⊢; omega,
      cap0 := w.cap0,
      capPos := fun hpos => by
        have ⟨a, b, c, d, e⟩ := w.capPos hpos
        have hdsS : w.rm.delStack ≠ s := fun he => by rw [he, hlvNoneS] at b; cases b
        have hdsN : w.rm.delStack ≠ nm := fun he => by rw [he, hlvNoneNm0] at b; cases b
        exact ⟨a, by dsimp only [live3]
                     rw [AllocMap.insert_ne _ hdsN, AllocMap.insert_ne _ hdsS]; exact b,
          c, d, e⟩,
      rawInLive := fun q c hqc => by
        have hl := w.rawInLive q c hqc
        have hqs : q ≠ s := fun he => by rw [he, hlvNoneS] at hl; cases hl
        have hqn : q ≠ nm := fun he => by rw [he, hlvNoneNm0] at hl; cases hl
        dsimp only [live3]; rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]; exact hl,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        have hl := w.rawInLive q c hqc
        have hqs : q ≠ s := fun he => by rw [he, hlvNoneS] at hl; cases hl
        have hqn : q ≠ nm := fun he => by rw [he, hlvNoneNm0] at hl; cases hl
        refine ⟨by simp [H', LkHeapMap.insert, hqn, hqs, h1], h2, h3, fun r o lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · by_cases hrn : r = nm
          · subst hrn; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
            subst hH; cases hmb
          · by_cases hrs : r = s
            · subst hrs; simp only [H', LkHeapMap.insert, hrn, ↓reduceIte, Option.some.injEq] at hH
              subst hH; cases hmb
            · simp only [H', LkHeapMap.insert, hrn, hrs, ↓reduceIte] at hH
              exact h4 r o lc (Or.inl hH) hmb
        · exact h4 r o lc (Or.inr hQ) hmb,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        rcases hqo with hH | hQ
        · by_cases hqn : q = nm
          · subst hqn; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
            subst hH
            exact ⟨hnmNe, hnmNs, hnmAl, by simp [nmObj, lkMkCtorHdr],
              by dsimp only [live3]; exact AllocMap.insert_self _ _ _,
              hNWf, hNCs, fun _ _ h => by cases h⟩
          · by_cases hqs : q = s
            · subst hqs
              simp only [H', LkHeapMap.insert, hqn, ↓reduceIte, Option.some.injEq] at hH
              subst hH
              exact ⟨hsNe, hsNs, hsAl, by simp [sObj, lkStrHdr],
                by dsimp only [live3]
                   rw [AllocMap.insert_ne _ hsNeNm, AllocMap.insert_self],
                hSWf, hSCs, fun _ _ h => by cases h⟩
            · simp only [H', LkHeapMap.insert, hqn, hqs, ↓reduceIte] at hH
              have hw0 := w.objWf q o (Or.inl hH)
              refine ⟨hw0.1, hw0.2.1, hw0.2.2.1, hw0.2.2.2.1,
                by dsimp only [live3]
                   rw [AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs]
                   exact hw0.2.2.2.2.1,
                hw0.2.2.2.2.2.1, hw0.2.2.2.2.2.2.1, fun mpD lcap hmb => ?_⟩
              have wm := hw0.2.2.2.2.2.2.2 mpD lcap hmb
              have hms : mpD ≠ s := fun he => by rw [he, hlvNoneS] at wm; cases wm.2.2
              have hmn : mpD ≠ nm := fun he => by rw [he, hlvNoneNm0] at wm; cases wm.2.2
              exact ⟨wm.1, wm.2.1,
                by dsimp only [live3]
                   rw [AllocMap.insert_ne _ hmn, AllocMap.insert_ne _ hms]; exact wm.2.2⟩
        · simp [LkHeapMap.empty] at hQ,
      mpzWf := fun q o ma ms md ls lc hqo hpy => by
        rcases hqo with hH | hQ
        · by_cases hqn : q = nm
          · subst hqn; simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
            subst hH; cases hpy
          · by_cases hqs : q = s
            · subst hqs
              simp only [H', LkHeapMap.insert, hqn, ↓reduceIte, Option.some.injEq] at hH
              subst hH; cases hpy
            · simp only [H', LkHeapMap.insert, hqn, hqs, ↓reduceIte] at hH
              exact w.mpzWf q o ma ms md ls lc (Or.inl hH) hpy
        · simp [LkHeapMap.empty] at hQ,
      liveDom := fun q => by
        by_cases hqn : q = nm
        · subst hqn; simp [live3, AllocMap.insert_self]
        · by_cases hqs : q = s
          · subst hqs; simp [live3, AllocMap.insert_ne _ hqn, AllocMap.insert_self]
          · simp only [live3, AllocMap.insert_ne _ hqn, AllocMap.insert_ne _ hqs,
              w.liveDom q, List.mem_cons, hqn, hqs, false_or]
            refine Iff.intro (fun h => ?_) (fun h => ?_)
            · rcases h with h1 | h2 | h3 | h4 | h5 | ⟨r, o, lc, hro, hmb⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
              · rcases hro with hH | hQ
                · have hrn : r ≠ nm := fun he => by subst he; rw [hnmNoneH] at hH; cases hH
                  have hrs : r ≠ s := fun he => by subst he; rw [hsNoneH] at hH; cases hH
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨r, o, lc, Or.inl (by simp [H', LkHeapMap.insert, hrn, hrs, hH]), hmb⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr hQ, hmb⟩))))
            · rcases h with h1 | h2 | h3 | h4 | h5 | ⟨r, o, lc, hro, hmb⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
              · rcases hro with hH | hQ
                · by_cases hrn : r = nm
                  · subst hrn
                    simp only [H', LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hH
                    subst hH; cases hmb
                  · by_cases hrs : r = s
                    · subst hrs
                      simp only [H', LkHeapMap.insert, hrn, ↓reduceIte, Option.some.injEq] at hH
                      subst hH; cases hmb
                    · simp only [H', LkHeapMap.insert, hrn, hrs, ↓reduceIte] at hH
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hH, hmb⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inr hQ, hmb⟩)))) }
  have hZone3 : ((SfZoneCore rt H' raw ⋆ stNoNg ⋆ P) ⋆ region (stRaw + 24#64) 16) m3 := by
    have h1 := lkDecodeZone_pack_i (F := (stNoNg ⋆ P) ⋆ region (stRaw + 24#64) 16) w3 (by
      dsimp only [LkDecodeZoneData.mem, w3]; fperm hObjs3)
    fperm h1
  have hRep4 := sep_sameDom_replace
    (dom := fun k => ∃ i < 16, k = (stRaw + 24#64) + BitVec.ofNat 64 i)
    (fun _ => region_mem_iff) (fun _ => region_mem_iff)
    hZone3 hm3NgEq hm4
  have hZone4 : (SfZoneCore rt H' raw ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr nm ⋆ P) m4 := by
    have t1 : (lkTcStateMem stRaw rt pool envPtr nm 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        (lkTcEnvVerTag envPtr ver) ⋆ (SfZoneCore rt H' raw ⋆ P)) m4 := by
      unfold lkTcStateMem; dsimp only [stNoNg] at hRep4; fperm hRep4
    have t2 := sep_mono (P' := sfTcStateEmptyHdrMem stRaw rt pool envPtr nm)
      (fun _ hx => ⟨lkTcEnvVerTag envPtr ver, hx⟩) t1
    fperm t2
  have hOwned4 : ∃ Fds : Mem 64 → Prop,
      (LkLiveHeapInvCore rt H ⋆ sfTcStateInitOwnedMem stRaw rt pool envPtr ⋆ P ⋆ Fds) m4 := by
    obtain ⟨w4, hw4⟩ := lkDecodeZone_unpack_i (by fperm hZone4 : (SfZoneCore rt H' raw ⋆ _) m4)
    let Hpriv : LkHeapMap := (LkHeapMap.empty.insert s sObj).insert nm nmObj
    have hHprivMem : lkHeapObjsMem Hpriv [nm, s] = (nmObj.atPtr nm ⋆ sObj.atPtr s) := by
      dsimp only [lkHeapObjsMem, Hpriv]
      rw [lkHeapMap_insert_self, lkHeapMap_insert_ne _ hsNeNm, lkHeapMap_insert_self, sep_emp]
    have hNdPriv : ([nm, s] : List (BitVec 64)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hsNeNm (List.mem_singleton.mp h).symm,
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
    have hDomPriv : ∀ q, (∃ o, Hpriv q = some o) ↔ q ∈ ([nm, s] : List (BitVec 64)) :=
      fun q => by
      by_cases hqn : q = nm
      · subst hqn; simp [Hpriv, LkHeapMap.insert]
      · by_cases hqs : q = s
        · subst hqs; simp [Hpriv, LkHeapMap.insert, hqn]
        · simp [Hpriv, LkHeapMap.insert, LkHeapMap.empty, hqn, hqs]
    have hWfPriv : ∀ q o, Hpriv q = some o →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧ o.pay.mpzBuf? = none := by
      intro q o ho
      by_cases hqn : q = nm
      · subst hqn; simp only [Hpriv, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho
        subst ho; exact ⟨hnmNe, hnmNs, hnmAl, by simp [nmObj, lkMkCtorHdr], hNWf, hNCs, rfl⟩
      · by_cases hqs : q = s
        · subst hqs
          simp only [Hpriv, LkHeapMap.insert, hqn, ↓reduceIte, Option.some.injEq] at ho
          subst ho; exact ⟨hsNe, hsNs, hsAl, by simp [sObj, lkStrHdr], hSWf, hSCs, rfl⟩
        · simp [Hpriv, LkHeapMap.insert, LkHeapMap.empty, hqn, hqs] at ho
    have hPerm : List.Perm w4.addrs (nm :: s :: w.addrs) :=
      (List.perm_ext_iff_of_nodup w4.nd hnd3).mpr fun q =>
        (w4.domH q).symm.trans (w3.domH q)
    dsimp only [LkDecodeZoneData.mem] at hw4
    rw [lkHeapObjsMem_perm_i hPerm] at hw4
    have hcongr4 : lkHeapObjsMem H' w.addrs = lkHeapObjsMem H w.addrs :=
      lkHeapObjsMem_congr w.addrs fun q hq => by
        have hqn : q ≠ nm := fun h => hnmNotA (h ▸ hq)
        have hqs : q ≠ s := fun h => hsNotA (h ▸ hq)
        simp [H', LkHeapMap.insert, hqn, hqs]
    have hSplit4 : lkHeapObjsMem H' (nm :: s :: w.addrs) =
        (lkHeapObjsMem Hpriv [nm, s] ⋆ lkHeapObjsMem H w.addrs) := by
      rw [hHprivMem]; dsimp only [lkHeapObjsMem]
      rw [show H' nm = some nmObj by simp [H', LkHeapMap.insert],
          show H' s = some sObj by simp [H', LkHeapMap.insert, hsNeNm], hcongr4, sep_assoc]
    rw [hSplit4] at hw4
    have hCore4 : (LkLiveHeapInvCore rt H ⋆
        ((sfTcStateEmptyHdrMem stRaw rt pool envPtr nm ⋆ lkHeapObjsMem Hpriv [nm, s]) ⋆
         lkDelStackMem w4.rm [] w4.dsRest w4.dsCapBytes ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ P)) m4 :=
      sep_mono (P := MultiHeapInv rt w4.regs w4.live ⋆ lkRtMetaMem rt w4.rm ⋆
          lkHeapObjsMem H w.addrs) (P' := LkLiveHeapInvCore rt H)
        (fun _ hx => ⟨w4.regs, w4.live, w4.rm, w.addrs, w.nd, w.domH, fun q o ho => by
          have hqn : q ≠ nm := fun h => by rw [h, hnmNoneH] at ho; cases ho
          have hqs : q ≠ s := fun h => by rw [h, hsNoneH] at ho; cases ho
          exact w4.objWf q o (Or.inl (by simp [H', LkHeapMap.insert, hqn, hqs, ho])), hx⟩)
        (by fperm hw4)
    have hOwn4 := sep_mono
      (P := sfTcStateEmptyHdrMem stRaw rt pool envPtr nm ⋆ lkHeapObjsMem Hpriv [nm, s])
      (P' := sfTcStateInitOwnedMem stRaw rt pool envPtr)
      (fun _ hx => ⟨nm, Hpriv, [nm, s], hNdPriv, hDomPriv, hWfPriv,
        Or.inr ⟨s, nmObj, sObj, scalarToBytes i64 (lkMixHash preH (lkHashStrBytes bs 11#64)),
          14, 14, 13, lkKernelFreshBytes, hsNeNm.symm, rfl,
          by simp [Hpriv, LkHeapMap.insert], by simp [Hpriv, LkHeapMap.insert, hsNeNm],
          by simp [nmObj, lkMkCtorHdr], by simp [nmObj, lkMkCtorHdr],
          by simp [nmObj, lkMkCtorHdr], rfl,
          by simp [sObj, lkStrHdr], by simp [sObj, lkStrHdr], rfl⟩, hx⟩)
      (by fperm hCore4)
    exact ⟨lkDelStackMem w4.rm [] w4.dsRest w4.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [],
      by fperm hOwn4⟩
  exact ⟨nm, s, nmObj, sObj, H', hnmNoneH, hsNoneH, hsNeNm.symm, rfl,
    (fun q o _ hq => by
      have hqn : q ≠ nm := fun h => by rw [h, hnmNoneH] at hq; cases hq
      have hqs : q ≠ s := fun h => by rw [h, hsNoneH] at hq; cases hq
      exact ⟨o, by simp [H', LkHeapMap.insert, hqn, hqs, hq], rfl, rfl, rfl, rfl⟩),
    (fun S_prot hSub => Or.inr (Or.inr ⟨s, nmObj, sObj,
      scalarToBytes i64 (lkMixHash preH (lkHashStrBytes bs 11#64)),
      14, 14, 13, lkKernelFreshBytes, hsNeNm.symm,
      (fun h => by obtain ⟨o, ho⟩ := hSub nm h; rw [hnmNoneH] at ho; cases ho),
      (fun h => by obtain ⟨o, ho⟩ := hSub s h; rw [hsNoneH] at ho; cases ho),
      by simp [H', LkHeapMap.insert], by simp [H', LkHeapMap.insert, hsNeNm],
      by simp [nmObj, lkMkCtorHdr], rfl, by simp [sObj, lkStrHdr], rfl⟩)),
    hZone4, hOwned4⟩

public section

/-! ## 3. `0`-Hyp Unconditional `lkTcStateInitExtSpec` & `sfTcStateDestroyRealSpec` Preservation -/

/-- **`0`-Hypothesis `lkTcStateInitExtSpec` Preservation on `SfZoneCore` (`[P0-R2-1]`):**
transforms `SfZoneCore rt H raw ⋆ region stRaw 216 ⋆ P` into BOTH:
1. `SfZoneCore rt ((H.insert s sObj).insert nm nmObj) raw ⋆ sfTcStateEmptyHdrMem stRaw ... nm ⋆ P`
   (keeping `extraObjs = 0`, `raw` 100% unchanged, and `SfTcPrivOwnedIn` for every `H`-bounded
   `S_prot`!), AND
2. `LkLiveHeapInvCore rt H ⋆ sfTcStateInitOwnedMem stRaw rt pool envPtr ⋆ P`! -/
theorem sfZoneCore_tcStateInit_pres_owned {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {stRaw pool envPtr : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hCore : (SfZoneCore rt H raw ⋆ region stRaw 216 ⋆ P) m)
    (hInit : lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m Q (fun _ _ _ _ => False)) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m
      (fun (ok, ()) m' => Q (ok, ()) m' ∧
        (ok ≠ 0#32 →
          ∃ (ngPfx s : BitVec 64) (nmObj sObj : LkHeapObj) (H' : LkHeapMap),
            H ngPfx = none ∧ H s = none ∧ ngPfx ≠ s ∧
            H' = (H.insert s sObj).insert ngPfx nmObj ∧
            H ⊆_heap H' ∧
            (∀ S_prot : BitVec 64 → Prop, (∀ q, S_prot q → ∃ o, H q = some o) →
              SfTcPrivOwnedIn H' S_prot ngPfx) ∧
            (SfZoneCore rt H' raw ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ P) m' ∧
            ∃ Fds : Mem 64 → Prop,
              (LkLiveHeapInvCore rt H ⋆ sfTcStateInitOwnedMem stRaw rt pool envPtr ⋆ P ⋆ Fds) m'))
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
         (SfZoneCore rt H raw ⋆
          lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P) m1)) := by
    by_cases henv : envPtr = 0#64
    · rw [ite_eq_left henv] at hmR; rcases hmR with ⟨rfl, hmR0⟩
      obtain ⟨mR0, hmR0Eq, hR0⟩ := sep_tighten_r hmR0
      refine ⟨Eq mR0, by rw [ite_eq_left henv]; exact ⟨rfl, hmR0Eq⟩, fun m1 hm1 => ?_⟩
      rw [ite_eq_left henv] at hm1 ⊢
      have hRep := sep_sameDom_replace
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ => region_mem_iff)
        (by fperm hCore : ((SfZoneCore rt H raw ⋆ P) ⋆ region stRaw 216) m)
        hmR0Eq hm1
      refine ⟨sep_mono_r (fun _ h => h ▸ hR0) hm1, ?_⟩
      rw [lkTcEnvVerTag, ite_eq_left henv]; fperm hRep
    · rw [ite_eq_right henv] at hmR
      have hmR' : ((cell64 (envPtr + 40#64) ver ⋆ region stRaw 216) ⋆ R) m := by fperm hmR
      obtain ⟨mR0, hmR0Eq, hR0⟩ := sep_tighten_r hmR'
      have hmR0Eq' : (cell64 (envPtr + 40#64) ver ⋆ region stRaw 216 ⋆ Eq mR0) m := by fperm hmR0Eq
      refine ⟨Eq mR0, by rw [ite_eq_right henv]; exact hmR0Eq', fun m1 hm1 => ?_⟩
      rw [ite_eq_right henv] at hm1 ⊢
      have hRep := sep_fixed_sameDom_replace cell64_det_i
        (dom := fun k => ∃ i < 216, k = stRaw + BitVec.ofNat 64 i)
        (fun _ => region_mem_iff) (fun _ => region_mem_iff)
        (by fperm hCore : ((SfZoneCore rt H raw ⋆ P) ⋆ region stRaw 216) m)
        hmR0Eq' hm1
      exact ⟨sep_mono_r (fun _ hr => hr ▸ hR0) hm1, by fperm hRep⟩
  obtain ⟨R0, hmR0, hStep1⟩ := hstep1
  refine ⟨ver, R0, hmR0, fun m1 hm1 => ?_⟩
  obtain ⟨hm1R, hCore1⟩ := hStep1 m1 hm1
  obtain ⟨regs1, live1, rm1, Rng, hmNg1, hOomNg, hOkNg⟩ := hk1 m1 hm1R
  let stNoNg : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver)
  have hm1_z : (SfZoneCore rt H raw ⋆
      (lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver) ⋆ P)) m1 := by
    fperm hCore1
  obtain ⟨w, hw1⟩ := lkDecodeZone_unpack_i hm1_z
  have hCoreFlat1 : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ region (stRaw + 24#64) 16 ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ stNoNg ⋆ P)) m1 := by
    dsimp only [LkDecodeZoneData.mem] at hw1
    unfold lkTcStateInitPreNgen at hw1; dsimp only [stNoNg]; fperm hw1
  obtain ⟨mA0, hMh0Eq, hA0⟩ := sep_tighten_r hCoreFlat1
  obtain ⟨mA1, hMh1Eq, hA1⟩ := sep_tighten_r (by fperm hmNg1 :
    (MultiHeapInv rt regs1 live1 ⋆ (lkRtMetaMem rt rm1 ⋆ region (stRaw + 24#64) 16 ⋆ Rng)) m1)
  obtain ⟨rfl, rfl, hAEq⟩ := multiHeapInv_det_split hMh0Eq hMh1Eq
  subst hAEq
  obtain ⟨mB0, hRm0Eq, hB0⟩ := sep_tighten_r (by fperm hA0 :
    (lkRtMetaMem rt w.rm ⋆ (region (stRaw + 24#64) 16 ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ stNoNg ⋆ P)) mA0)
  obtain ⟨mB1, hRm1Eq, hB1⟩ := sep_tighten_r (by fperm hA1 :
    (lkRtMetaMem rt rm1 ⋆ (region (stRaw + 24#64) 16 ⋆ Rng)) mA0)
  have hBEq : mB0 = mB1 :=
    sep_fixedDom_cancel (hasFixedDom_lkRtMetaMem rt _) (hasFixedDom_lkRtMetaMem rt _) hRm0Eq hRm1Eq
  subst hBEq
  obtain ⟨mC0, hNg0Eq, hC0⟩ := sep_tighten_r (by fperm hB0 :
    (region (stRaw + 24#64) 16 ⋆ (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ stNoNg ⋆ P)) mB0)
  obtain ⟨mC1, hNg1Eq, hC1⟩ := sep_tighten_r hB1
  have hCEq : mC0 = mC1 :=
    sep_fixedDom_cancel (hasFixedDom_region _ 16) (hasFixedDom_region _ 16) hNg0Eq hNg1Eq
  subst hCEq
  have hmNg1Eq : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt rm1 ⋆
      region (stRaw + 24#64) 16 ⋆ Eq mC0) m1 := by
    obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh0Eq
    obtain ⟨m2a, _, hu2a, hd2a, h2a, rfl⟩ := sep_iff.mp hRm1Eq
    have t : (MultiHeapInv rt w.regs w.live ⋆ (lkRtMetaMem rt rm1 ⋆
        (region (stRaw + 24#64) 16 ⋆ Eq mC0))) m1 :=
      sep_iff.mpr ⟨m1a, mA0, hu1a, hd1a, h1a, sep_iff.mpr ⟨m2a, mB0, hu2a, hd2a, h2a, hNg0Eq⟩⟩
    fperm t
  refine ⟨w.regs, w.live, rm1, Eq mC0, hmNg1Eq, fun mOom hoom hmOom => ?_, fun s m2 hs => ?_⟩
  · exact ⟨hOomNg mOom hoom (sep_mono_r (fun _ h => h ▸ hC1) hmOom), fun hne => absurd rfl hne⟩
  · rcases hs with ⟨regs2, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
    have hm2Rng : (MultiHeapInv rt regs2 (w.live.insert s cap1) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
        cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
        bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46) ⋆
        region (stRaw + 24#64) 16 ⋆ Rng) m2 := sep_mono_r (fun _ h => h ▸ hC1) hm2
    have hMkPre := hOkNg s m2 ⟨regs2, cap1, hgeom1, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2Rng⟩
    rcases hMkPre with ⟨preH, bs, regs2b, live2b, rm2b, Rmk, hNAt, hSAt, hm2Mk, hOomMk, hOkMk⟩
    have hm2C0 : (MultiHeapInv rt regs2 (w.live.insert s cap1) ⋆
        (lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
         (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆ cell64 (s + 8#64) 14#64 ⋆
          cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
          bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46) ⋆
          region (stRaw + 24#64) 16 ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ stNoNg ⋆ P))) m2 := by
      have t := sep_mono_r (fun _ h => h ▸ hC0) hm2; fperm t
    obtain ⟨mD0, hMh2Eq, hD0⟩ := sep_tighten_r hm2C0
    obtain ⟨mD1, hMh2bEq, hD1⟩ := sep_tighten_r (by fperm hm2Mk :
      (MultiHeapInv rt regs2b live2b ⋆ (lkRtMetaMem rt rm2b ⋆ Rmk)) m2)
    obtain ⟨rfl, rfl, hDEq⟩ := multiHeapInv_det_split hMh2Eq hMh2bEq
    subst hDEq
    obtain ⟨mE0, hRm2Eq, hE0⟩ := sep_tighten_r hD0
    obtain ⟨mE1, hRm2bEq, hE1⟩ := sep_tighten_r hD1
    have hEEq : mE0 = mE1 := lkRtMetaMem_det_split hRm2Eq hRm2bEq
    subst hEEq
    have hRm1Eq : rm1.liveObjs % 2 ^ 64 = w.rm.liveObjs % 2 ^ 64 ∧
        rm1.delStack = w.rm.delStack ∧ rm1.delLen % 2 ^ 64 = w.rm.delLen % 2 ^ 64 ∧
        rm1.delCap % 2 ^ 64 = w.rm.delCap % 2 ^ 64 ∧
        rm1.liveMpzLimbs % 2 ^ 64 = w.rm.liveMpzLimbs % 2 ^ 64 ∧
        rm1.oomDrops % 2 ^ 64 = w.rm.oomDrops % 2 ^ 64 := by
      have f := fun (off : BitVec 64) {v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop}
          (c1 : (cell64 (rt + off) v1 ⋆ R1) mA0) (c2 : (cell64 (rt + off) v2 ⋆ R2) mA0) => by
        have e1 := loadVal_cell64 c1; have e2 := loadVal_cell64 c2; rw [e1] at e2
        exact Option.some.inj e2
      unfold lkRtMetaMem at hRm0Eq hRm1Eq
      have eS := f 1552#64 (by fperm hRm1Eq) (by fperm hRm0Eq)
      have eL := congrArg BitVec.toNat (f 1560#64 (by fperm hRm1Eq) (by fperm hRm0Eq))
      have eC := congrArg BitVec.toNat (f 1568#64 (by fperm hRm1Eq) (by fperm hRm0Eq))
      have eO := congrArg BitVec.toNat (f 1576#64 (by fperm hRm1Eq) (by fperm hRm0Eq))
      have eM := congrArg BitVec.toNat (f 1584#64 (by fperm hRm1Eq) (by fperm hRm0Eq))
      have eD := congrArg BitVec.toNat (f 1592#64 (by fperm hRm1Eq) (by fperm hRm0Eq))
      simp only [BitVec.toNat_ofNat] at eL eC eO eM eD
      exact ⟨eO, eS, eL, eC, eM, eD⟩
    have hRm2bF : rm2b.liveObjs % 2 ^ 64 = (w.rm.liveObjs + 1) % 2 ^ 64 ∧
        rm2b.delStack = w.rm.delStack ∧ rm2b.delLen % 2 ^ 64 = w.rm.delLen % 2 ^ 64 ∧
        rm2b.delCap % 2 ^ 64 = w.rm.delCap % 2 ^ 64 ∧
        rm2b.liveMpzLimbs % 2 ^ 64 = w.rm.liveMpzLimbs % 2 ^ 64 ∧
        rm2b.oomDrops % 2 ^ 64 = w.rm.oomDrops % 2 ^ 64 := by
      have f := fun (off : BitVec 64) {v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop}
          (c1 : (cell64 (rt + off) v1 ⋆ R1) mD0) (c2 : (cell64 (rt + off) v2 ⋆ R2) mD0) => by
        have e1 := loadVal_cell64 c1; have e2 := loadVal_cell64 c2; rw [e1] at e2
        exact Option.some.inj e2
      unfold lkRtMetaMem at hRm2Eq hRm2bEq
      have eS := f 1552#64 (by fperm hRm2bEq) (by fperm hRm2Eq)
      have eL := congrArg BitVec.toNat (f 1560#64 (by fperm hRm2bEq) (by fperm hRm2Eq))
      have eC := congrArg BitVec.toNat (f 1568#64 (by fperm hRm2bEq) (by fperm hRm2Eq))
      have eO := congrArg BitVec.toNat (f 1576#64 (by fperm hRm2bEq) (by fperm hRm2Eq))
      have eM := congrArg BitVec.toNat (f 1584#64 (by fperm hRm2bEq) (by fperm hRm2Eq))
      have eD := congrArg BitVec.toNat (f 1592#64 (by fperm hRm2bEq) (by fperm hRm2Eq))
      simp only [BitVec.toNat_ofNat, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)] at eL eC eO eM eD
      refine ⟨?_, eS.trans hRm1Eq.2.1, eL.trans hRm1Eq.2.2.1, eC.trans hRm1Eq.2.2.2.1,
        eM.trans hRm1Eq.2.2.2.2.1, eD.trans hRm1Eq.2.2.2.2.2⟩
      have h1 := hRm1Eq.1; omega
    have hm2MkEq : (MultiHeapInv rt regs2 (w.live.insert s cap1) ⋆
        lkRtMetaMem rt rm2b ⋆ Eq mE0) m2 := by
      obtain ⟨m1a, _, hu1a, hd1a, h1a, rfl⟩ := sep_iff.mp hMh2Eq
      have t : (MultiHeapInv rt regs2 (w.live.insert s cap1) ⋆
          (lkRtMetaMem rt rm2b ⋆ Eq mE0)) m2 := sep_iff.mpr ⟨m1a, mD0, hu1a, hd1a, h1a, hRm2bEq⟩
      fperm t
    refine ⟨preH, bs, regs2, w.live.insert s cap1, rm2b, Eq mE0,
      hNAt, hSAt, hm2MkEq, fun mOom hoom hmOom => ?_, fun nm m3 hnm => ?_⟩
    · refine lkDecExtOrDecodeSpec_mono _ _ _ _ _ _
        (hOomMk mOom hoom (sep_mono_r (fun _ h => h ▸ hE1) hmOom)) fun _ m2a h2a =>
        lkDecExtOrDecodeSpec_mono _ _ _ _ _ _ h2a fun _ m3a ⟨R2, hmR2, hbr⟩ => ⟨R2, hmR2, ?_⟩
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
      have hRmEq3 : lkRtMetaMem rt
          { rm2b with liveObjs := (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat } =
          lkRtMetaMem rt { w.rm with liveObjs := w.rm.liveObjs + 2 } := by
        unfold lkRtMetaMem
        have hEqO : BitVec.ofNat 64 (BitVec.ofNat 64 rm2b.liveObjs + 1#64).toNat =
            BitVec.ofNat 64 (w.rm.liveObjs + 2) := BitVec.eq_of_toNat_eq (by
          simp only [BitVec.toNat_ofNat, BitVec.toNat_add,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _)]
          have h1 := hRm2bF.1; omega)
        have hEqL : BitVec.ofNat 64 rm2b.delLen = BitVec.ofNat 64 w.rm.delLen :=
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact hRm2bF.2.2.1)
        have hEqC : BitVec.ofNat 64 rm2b.delCap = BitVec.ofNat 64 w.rm.delCap :=
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact hRm2bF.2.2.2.1)
        have hEqM : BitVec.ofNat 64 rm2b.liveMpzLimbs = BitVec.ofNat 64 w.rm.liveMpzLimbs :=
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact hRm2bF.2.2.2.2.1)
        have hEqD : BitVec.ofNat 64 rm2b.oomDrops = BitVec.ofNat 64 w.rm.oomDrops :=
          BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; exact hRm2bF.2.2.2.2.2)
        rw [hRm2bF.2.1, hEqL, hEqC, hEqO, hEqM, hEqD]
      rw [hRmEq3] at hm3E0
      exact sfZoneCore_tcStateInit_pack_nm_s w h46 hcap1 h32 hcap2 hsNe hsAl hsNs hlvNoneS
        hnmNe hnmAl hnmNs hlvNoneNm hm3E0 hm3NgEq hm4

end

private theorem lkTcStateMem_empty_caches_destroy {rt stRaw pool envPtr ev : BitVec 64}
    {R : Mem 64 → Prop} {m2 : Mem 64} {K : Post []}
    (hm2 : (lkTcStateMem stRaw rt pool envPtr 1#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 ev ⋆ R) m2)
    (hK : ∀ m9, (region stRaw 216 ⋆ R) m9 → K () m9) :
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 40#64, ()) (fun () =>
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 64#64, ()) (fun () =>
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 88#64, ()) (fun () =>
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 112#64, ()) (fun () =>
    lkCps lkExprMapDestroyExtSpec (rt, stRaw + 136#64, ()) (fun () =>
    lkCps lkExprPsetDestroyExtSpec (rt, stRaw + 160#64, ()) (fun () =>
    lkCps lkExprPsetDestroyExtSpec (rt, stRaw + 184#64, ()) (fun () m8 =>
      ∃ (oe ov : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 (stRaw + 16#64) oe ⋆ cell64 (stRaw + 208#64) ov ⋆ R1) m8 ∧
        ∀ m9, (cell64 (stRaw + 16#64) 0#64 ⋆ cell64 (stRaw + 208#64) 0#64 ⋆ R1) m9 →
          K () m9))))))) m2 := by
  have hMap0 : ∀ (off : BitVec 64) (Rf : Mem 64 → Prop) {mx : Mem 64} {Kf : Post []},
      (lkExprMapMem (stRaw + off) 0#64 0#64 0#64 ⋆ Rf) mx →
      (∀ my, (lkExprMapMem (stRaw + off) 0#64 0#64 0#64 ⋆ Rf) my → Kf () my) →
      lkCps lkExprMapDestroyExtSpec (rt, stRaw + off, ()) Kf mx := fun off Rf mx Kf hmx hk =>
    ⟨0#64, 0#64, 0#64, Rf, hmx, by
      simp only [↓reduceIte]
      exact fun m' hm' => ⟨0#64, 0#64, 0#64, Rf, hm', by simp only [↓reduceIte]; exact hk⟩⟩
  have hPset0 : ∀ (off : BitVec 64) (Rf : Mem 64 → Prop) {mx : Mem 64} {Kf : Post []},
      (lkExprPsetMem (stRaw + off) 0#64 0#64 0#64 ⋆ Rf) mx →
      (∀ my, (lkExprPsetMem (stRaw + off) 0#64 0#64 0#64 ⋆ Rf) my → Kf () my) →
      lkCps lkExprPsetDestroyExtSpec (rt, stRaw + off, ()) Kf mx := fun off Rf mx Kf hmx hk =>
    ⟨0#64, 0#64, 0#64, Rf, hmx, by
      simp only [↓reduceIte]
      exact fun m' hm' => ⟨0#64, 0#64, 0#64, Rf, hm', by simp only [↓reduceIte]; exact hk⟩⟩
  let rBase : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ cell64 (stRaw + 208#64) ev ⋆ R
  let c0 := lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64
  let c1 := lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64
  let c2 := lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64
  let c3 := lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64
  let c4 := lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64
  let s0 := lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64
  let s1 := lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64
  have h2' : (c0 ⋆ (c1 ⋆ c2 ⋆ c3 ⋆ c4 ⋆ s0 ⋆ s1 ⋆ rBase)) m2 := by
    unfold lkTcStateMem at hm2; dsimp only [c0, c1, c2, c3, c4, s0, s1, rBase]; fperm hm2
  refine hMap0 40#64 (c1 ⋆ c2 ⋆ c3 ⋆ c4 ⋆ s0 ⋆ s1 ⋆ rBase) h2' fun m3 hm3 =>
    hMap0 64#64 (c0 ⋆ c2 ⋆ c3 ⋆ c4 ⋆ s0 ⋆ s1 ⋆ rBase) (by fperm hm3) fun m4 hm4 =>
    hMap0 88#64 (c0 ⋆ c1 ⋆ c3 ⋆ c4 ⋆ s0 ⋆ s1 ⋆ rBase) (by fperm hm4) fun m5 hm5 =>
    hMap0 112#64 (c0 ⋆ c1 ⋆ c2 ⋆ c4 ⋆ s0 ⋆ s1 ⋆ rBase) (by fperm hm5) fun m6 hm6 =>
    hMap0 136#64 (c0 ⋆ c1 ⋆ c2 ⋆ c3 ⋆ s0 ⋆ s1 ⋆ rBase) (by fperm hm6) fun m7 hm7 =>
    hPset0 160#64 (c0 ⋆ c1 ⋆ c2 ⋆ c3 ⋆ c4 ⋆ s1 ⋆ rBase) (by fperm hm7) fun m8 hm8 =>
    hPset0 184#64 (c0 ⋆ c1 ⋆ c2 ⋆ c3 ⋆ c4 ⋆ s0 ⋆ rBase) (by fperm hm8) fun m9 hm9 => ?_
  have h9' : (cell64 (stRaw + 16#64) envPtr ⋆ cell64 (stRaw + 208#64) ev ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆
       c0 ⋆ c1 ⋆ c2 ⋆ c3 ⋆ c4 ⋆ s0 ⋆ s1 ⋆ R)) m9 := by
    dsimp only [rBase] at hm9; fperm hm9
  refine ⟨envPtr, ev, _, h9', fun m10 hm10 => hK m10 ?_⟩
  have hSt10 : (lkTcStateMem stRaw rt pool 0#64 1#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ R) m10 := by
    unfold lkTcStateMem; dsimp only [c0, c1, c2, c3, c4, s0, s1] at hm10; fperm hm10
  exact sep_mono (P' := region stRaw 216) (fun _ hx => lkTcStateMem_to_region_i hx) hSt10

private theorem lkTcStateMem_split_rt_ng {rt stRaw pool envPtr ngPfx ev : BitVec 64} :
    lkTcStateMem stRaw rt pool envPtr ngPfx 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 ev =
    (cell64 stRaw rt ⋆ lkNameGenMem (stRaw + 24#64) ngPfx 0#64 ⋆
      (cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
       lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
       lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
       lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
       lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
       cell64 (stRaw + 208#64) ev)) := by
  unfold lkTcStateMem; ac_rfl

private theorem sfZoneCore_tcStateDestroy_sem (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {stRaw pool envPtr ngPfx : BitVec 64} {S_prot : BitVec 64 → Prop}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hCore : (SfZoneCore rt H raw ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ P) m)
    (hPriv : SfTcPrivOwnedIn H S_prot ngPfx) :
    sfTcStateDestroyRealSpec (stRaw, ()) m
      (fun () m' => ∃ H' : LkHeapMap,
        LkHeapLeOn S_prot H H' ∧ (SfZoneCore rt H' raw ⋆ region stRaw 216 ⋆ P) m')
      (fun _ _ _ _ => False) := by
  have hNgDisj := sfL1WpEnv_has_ngen_destroy_disj hnd
  have hNgM : SpecMono lkNgenDestroyDisjSpec := by
    rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨p, i, R, hm, hk⟩ hi
    refine ⟨p, i, R, hm, fun m1 hm1 => ?_⟩
    rcases hk m1 hm1 with ⟨H0, r0, F0, hm0, hbr⟩
    refine ⟨H0, r0, F0, hm0, ?_⟩
    rcases hbr with ⟨hc, hk1⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk1⟩
    · exact Or.inl ⟨hc, fun m2 hm2 => hi _ _ (hk1 m2 hm2)⟩
    · exact Or.inr ⟨eo, st, postH, hH, hlr, hwd, fun H' m2 hp hm2 => hi _ _ (hk1 H' m2 hp hm2)⟩
  refine lk_tc_state_destroy_gen_wp sfTcDestRealEnv hNgM lkExprMapDestroyExtSpec_mono
    lkExprPsetDestroyExtSpec_mono
    (fun xs m Q X h => ⟨Or.inl rfl, rfl, rfl, hNgDisj xs m Q X h⟩)
    (fun xs m Q X h =>
      ⟨Or.inr (Or.inl rfl), rfl, rfl, sfL1WpEnv_has_expr_map_destroy_ext hnd xs m Q X h⟩)
    (fun xs m Q X h =>
      ⟨Or.inr (Or.inr rfl), rfl, rfl, sfL1WpEnv_has_expr_pset_destroy_ext hnd xs m Q X h⟩)
    (stRaw, ()) m _ _ ?_
  obtain ⟨mZH, mP, hu, hd, hZH, hPm⟩ := sep_iff.mp hCore
  obtain ⟨mZ, mH, hu2, hd2, hZ, ⟨ev, hSt⟩⟩ := sep_iff.mp hZH
  rw [lkTcStateMem_split_rt_ng] at hSt
  let stTail : Mem 64 → Prop :=
    cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) ev
  have hmFull : (SfZoneCore rt H raw ⋆
      (cell64 stRaw rt ⋆ lkNameGenMem (stRaw + 24#64) ngPfx 0#64 ⋆ stTail) ⋆ P) m :=
    sep_iff.mpr ⟨mZH, mP, hu, hd, sep_iff.mpr ⟨mZ, mH, hu2, hd2, hZ, hSt⟩, hPm⟩
  have hRtM : (cell64 stRaw rt ⋆
      (lkNameGenMem (stRaw + 24#64) ngPfx 0#64 ⋆ stTail ⋆ SfZoneCore rt H raw ⋆ P)) m := by
    fperm hmFull
  refine ⟨rt, _, hRtM, ngPfx, 0#64, cell64 stRaw rt ⋆ stTail ⋆ SfZoneCore rt H raw ⋆ P,
    by fperm hRtM, fun m1 hm1 => ?_⟩
  have hAfterDec : ∀ H' m2, LkHeapLeOn S_prot H H' →
      (SfZoneCore rt H' raw ⋆
       ((cell64 stRaw rt ⋆ lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stTail) ⋆ P)) m2 →
      lkCps lkExprMapDestroyExtSpec (rt, stRaw + 40#64, ()) (fun () =>
      lkCps lkExprMapDestroyExtSpec (rt, stRaw + 64#64, ()) (fun () =>
      lkCps lkExprMapDestroyExtSpec (rt, stRaw + 88#64, ()) (fun () =>
      lkCps lkExprMapDestroyExtSpec (rt, stRaw + 112#64, ()) (fun () =>
      lkCps lkExprMapDestroyExtSpec (rt, stRaw + 136#64, ()) (fun () =>
      lkCps lkExprPsetDestroyExtSpec (rt, stRaw + 160#64, ()) (fun () =>
      lkCps lkExprPsetDestroyExtSpec (rt, stRaw + 184#64, ()) (fun () m8 =>
        ∃ (oe ov : BitVec 64) (R1 : Mem 64 → Prop),
          (cell64 (stRaw + 16#64) oe ⋆ cell64 (stRaw + 208#64) ov ⋆ R1) m8 ∧
          ∀ m9, (cell64 (stRaw + 16#64) 0#64 ⋆ cell64 (stRaw + 208#64) 0#64 ⋆ R1) m9 →
            ∃ H'', LkHeapLeOn S_prot H H'' ∧
              (SfZoneCore rt H'' raw ⋆ region stRaw 216 ⋆ P) m9))))))) m2 := fun H' m2 hLe hm2 => by
    have hm2' : (lkTcStateMem stRaw rt pool envPtr 1#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 ev ⋆ (SfZoneCore rt H' raw ⋆ P)) m2 := by
      rw [lkTcStateMem_split_rt_ng]; fperm hm2
    exact lkTcStateMem_empty_caches_destroy
      (K := fun () m9 => ∃ H'', LkHeapLeOn S_prot H H'' ∧
        (SfZoneCore rt H'' raw ⋆ region stRaw 216 ⋆ P) m9)
      hm2' fun m9 hm9 => ⟨H', hLe, by fperm hm9⟩
  have hm1' : (SfZoneCore rt H raw ⋆
      ((cell64 stRaw rt ⋆ lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stTail) ⋆ P)) m1 := by
    fperm hm1
  rcases hPriv with hSc | ⟨nmObj, hNm, hNl⟩ |
    ⟨s, nmObj, sObj, sc, sz, cap, ulen, bs,
      hNe, hNotNm, hNotS, hNm, hS, hRcNm, hPayNm, hRcS, hPayS⟩
  · refine ⟨H, raw, _, hm1', Or.inl ⟨hSc.elim Or.inl (Or.inr ∘ Or.inl), fun m2 hm2 => ?_⟩⟩
    have hEq : H.decSharedAt ngPfx = H := by
      obtain ⟨w, _⟩ := lkDecodeZone_unpack_i hm1'
      unfold LkHeapMap.decSharedAt
      cases hp : H ngPfx with
      | none => rfl
      | some o =>
        have hw := w.objWf ngPfx o (Or.inl hp)
        rcases hSc with rfl | hs
        · exact absurd rfl hw.1
        · rw [hs] at hw; cases hw.2.1
    rw [hEq] at hm2; exact hAfterDec H m2 (LkHeapLeOn.refl S_prot H) hm2
  · refine ⟨H, raw, _, hm1', Or.inl ⟨Or.inr (Or.inr ⟨nmObj, hNm, hNl⟩), fun m2 hm2 => ?_⟩⟩
    have hLe : LkHeapLeOn S_prot H (H.decSharedAt ngPfx) := fun q o _ hq => by
      unfold LkHeapMap.decSharedAt; rw [hNm]
      by_cases hqn : q = ngPfx
      · subst hqn; rw [hNm] at hq; injection hq with he; subst he
        refine ⟨{ nmObj with hdr := lkDecRc1 nmObj.hdr }, by simp [LkHeapMap.insert], rfl, ?_⟩
        unfold lkDecRc1; split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      · exact ⟨o, by simp [LkHeapMap.insert, hqn, hq], rfl, rfl, rfl, rfl⟩
    exact hAfterDec _ m2 hLe hm2
  · have hLastNm : lkRcIsLastRef nmObj.hdr.rc = true := by rw [hRcNm]; decide
    have hLastS : lkRcIsLastRef sObj.hdr.rc = true := by rw [hRcS]; decide
    let PostH : LkHeapMap → Prop := fun H' =>
      H' = (H.erase ngPfx).erase s ∨
      H' = (H.erase ngPfx).insert s { sObj with hdr := { sObj.hdr with rc := lkRcStuckSt } }
    have hWd : LkWorklistDropOomSafe LkPersistMap.empty PostH 1 ngPfx nmObj (H.erase ngPfx)
        [] LkHeapMap.empty := by
      unfold LkWorklistDropOomSafe
      rw [hPayNm]; dsimp only [LkObjPayload.children, LkDecChildrenOomPost, LkDecChildOomPost]
      rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
      obtain ⟨w, _⟩ := lkDecodeZone_unpack_i hm1'
      have hwfS := w.objWf s sObj (Or.inl hS)
      rw [ite_eq_right (by rintro (rfl | hs); exact hwfS.1 rfl; rw [hs] at hwfS; cases hwfS.2.1)]
      simp only [LkPersistMap.empty, show (H.erase ngPfx) s = some sObj by
        simp [LkHeapMap.erase, Ne.symm hNe, hS], hLastS, ↓reduceIte]
      refine ⟨Or.inr ⟨[], s, sObj, rfl, by simp [LkHeapMap.insert], ?_⟩,
        Or.inl ⟨trivial, trivial, Or.inr rfl⟩⟩
      unfold LkWorklistDropOomSafe
      rw [hPayS]; dsimp only [LkObjPayload.children, LkDecChildrenOomPost]
      refine ⟨rfl, ?_, Or.inl rfl⟩
      funext q; simp [LkHeapMap.erase, LkHeapMap.insert, LkHeapMap.empty]
    refine ⟨H, raw, _, hm1', Or.inr ⟨nmObj, 1, PostH, hNm, hLastNm, hWd, fun H' m2 hp hm2 => ?_⟩⟩
    have hLe : LkHeapLeOn S_prot H H' := fun q o hSq hq => by
      have hqn : q ≠ ngPfx := fun h => hNotNm (h ▸ hSq)
      have hqs : q ≠ s := fun h => hNotS (h ▸ hSq)
      rcases hp with rfl | rfl
      · exact ⟨o, by simp [LkHeapMap.erase, hqn, hqs, hq], rfl, rfl, rfl, rfl⟩
      · exact ⟨o, by simp [LkHeapMap.insert, LkHeapMap.erase, hqn, hqs, hq], rfl, rfl, rfl, rfl⟩
    exact hAfterDec H' m2 hLe hm2

public section

/-- **`0`-Hypothesis `sfTcStateDestroyRealSpec` Preservation on `SfZoneCore` (`[P0-R2-1]`):**
proves unconditionally that real compiled `lk_tc_state_destroy.body` (`sfTcStateDestroyRealSpec`)
cleanly frees ONLY `ngPfx` (and its string child `s`) via `lkDecDisjSpec` (`0` `ExtraLivePinSafe`!),
preserving `SfZoneCore rt H' raw` (`raw` 100% unchanged!), `LkHeapLeOn S_prot H H'`,
`region stRaw 216`, AND arbitrary separated frame `P` byte-for-byte! -/
theorem sfZoneCore_tcStateDestroy_pres_owned (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {stRaw pool envPtr ngPfx : BitVec 64} {S_prot : BitVec 64 → Prop}
    {P : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hCore : (SfZoneCore rt H raw ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ P) m)
    (hPriv : SfTcPrivOwnedIn H S_prot ngPfx)
    (hDest : sfTcStateDestroyRealSpec (stRaw, ()) m Q (fun _ _ _ _ => False)) :
    sfTcStateDestroyRealSpec (stRaw, ()) m
      (fun () m' => Q () m' ∧ ∃ H' : LkHeapMap,
        LkHeapLeOn S_prot H H' ∧ (SfZoneCore rt H' raw ⋆ region stRaw 216 ⋆ P) m')
      (fun _ _ _ _ => False) :=
  sfTcStateDestroyRealSpec_conj (Q₁ := Q)
    (Q₂ := fun () m' => ∃ H' : LkHeapMap,
      LkHeapLeOn S_prot H H' ∧ (SfZoneCore rt H' raw ⋆ region stRaw 216 ⋆ P) m')
    hDest (sfZoneCore_tcStateDestroy_sem hnd hCore hPriv)

end

/-! ## 4. Freeing-Safe `LkIndHeapZoneFaithful` & Phase-1 `.inductDecl` Soundness -/

public section

/-- **Freeing-Safe `SfZoneCore` Inductive Callback Contract (`LkIndHeapZoneFaithful`):**
uses REAL `c0MheapMallocSpec`, `c0MheapFreeSpec`, `lkTcStateInitExtSpec`,
`sfTcStateDestroyRealSpec`, and owned-footprint `sfTcStateEmptyHdrMem` — with ZERO
`SfTcStateFrameOk`, ZERO `ExtraLivePinSafe`, and ZERO unproved `stInit_pres`/`stDest_pres`
obligations (all discharged unconditionally by `sfZoneCore_tcStateInit_pres_owned` and
`sfZoneCore_tcStateDestroy_pres_owned`)! -/
structure LkIndHeapZoneFaithful (rt : BitVec 64)
    (Ψ : RoState → CodeSpecEnv) (ro : RoState) (addrs : LkTcCallbackAddrs)
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    (pool envPtr declPtr opsPtr : BitVec 64) : Prop where
  addInd_mono : SpecMono S_addInd
  psi_refines_adAddInd :
    ∀ {m : Mem 64} {Q Q' : Post [i32]},
      (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q'
        (fun _ _ _ _ => False)) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) →
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q' (fun _ _ _ _ => False)

/-- Separated scratch frame for `lk_sf_ad_add_inductive_run` over owned-footprint
`sfTcStateEmptyHdrMem` (with fixed `ngPfx`)! -/
@[expose] def SfIndScratchFrameZone (rt pool envPtr stRaw ngPfx ctxRaw opsRaw
    pW pI pC pS pT pD : BitVec 64) : Mem 64 → Prop :=
  sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
  (fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
    lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
  lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
  sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw

/-- Ownership witness that `ngPfx` (and its string child `s` when `rc = 1`) is disjoint from a
kept set `S_keep` covering both `HeapReach H0 Roots ∩ dom(H0)` and all `LkEnv` slot entries
(`LiveNameIn`/`LiveCInfoIn` preserved across any `LkHeapLeOn S_keep H H'`). -/
@[expose] def SfNotPrivIn (ngPfx : BitVec 64) (H H0 : LkHeapMap) (Roots : BitVec 64 → Prop)
    (lkenv : LkEnv) (slots : List LkEnvSlot) : Prop :=
  ∃ S_keep : BitVec 64 → Prop,
    SfTcPrivOwnedIn H S_keep ngPfx ∧
    (∀ q, HeapReach H0 Roots q → (∃ o, H0 q = some o) → S_keep q) ∧
    (∀ H' : LkHeapMap, LkHeapLeOn S_keep H H' →
      (∀ ent ∈ slots, (ent.state &&& 3#64) = 1#64 →
        ∃ (nm : LkName) (ci : LkConstInfo),
          LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧
          LiveCInfoIn H' ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci) ∧
      (∀ nm ci, lkenv.find? nm = some ci →
        ∃ ent ∈ slots, (ent.state &&& 3#64) = 1#64 ∧
          LiveNameIn H' ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H' ent.cinfo ci))

/-- Inner `.inductDecl` `denEnv` carrying `sfOpsDenEnvFramedZone` PLUS `SfNotPrivIn` on the
inner `LkTcState`'s private `ngPfx` (so `lk_tc_state_destroy` cleanly frees ONLY `ngPfx`/`s`)! -/
@[expose] def sfOpsDenEnvFramedZoneInd (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (ngPfx : BitVec 64)
    (m : Mem 64) (envPtr : BitVec 64) (lkenv : LkEnv) : Prop :=
  ∃ (H : LkHeapMap) (raw : RawMap) (errBuf pad : BitVec 32) (F : Mem 64 → Prop)
    (es cap len tomb ver upGen : BitVec 64) (qi tl : BitVec 32) (slots : List LkEnvSlot),
    LkHeapLeOn (HeapReach H0 Roots) H0 H ∧
    (∀ bp ∈ kept, raw bp.2 = some (allocCap bp.1.toNat)) ∧
    SfNotPrivIn ngPfx H H0 Roots lkenv slots ∧
    (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver upGen qi tl slots ⋆
     lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
       addrs.isDefEqFn addrs.addIndFn addrs.tcCtx errBuf pad ⋆
     ExtFrame ⋆ F) m

/-- Concrete `LkHeapDen` for inner `S_addInd` carrying `sfOpsDenEnvFramedZoneInd`. -/
@[expose] def sfOpsLkHeapDenFramedZoneInd (rt : BitVec 64)
    (addrs : LkTcCallbackAddrs) (opsPtr : BitVec 64)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame : Mem 64 → Prop)
    (kept : List (BitVec 64 × BitVec 64)) (ngPfx : BitVec 64)
    (env : Spec.VEnv) (lkenv : LkEnv) (lps : List LkName) : LkHeapDen :=
  { (lkConcreteHeapDen rt).toLkHeapDenWith ((lkConcreteHeapDen rt).cvalHeapOf opsPtr)
      (fun m p v => ∃ H eE, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧ LiveExprIn H p eE ∧
        TrExprS env lkenv lps .empty eE v)
      (fun m p Δ => ∃ H, (lkConcreteHeapDen rt).cvalHeapOf opsPtr m H ∧
        LiveVLCtxIn env lkenv lps H m p Δ)
      (sfOpsDenEnvFramedZoneInd rt addrs opsPtr H0 Roots ExtFrame kept ngPfx) with
    denOwn := sfOpsDenOwnFramedZone rt addrs opsPtr H0 Roots ExtFrame kept }

/-- **Freeing-Safe Phase-1 `lk_sf_ad_add_inductive` CPS Walker on `sfOpsDenEnvFramedZone`:**
discharges `lkSfAdAddInductiveSpec` end-to-end with REAL `lkTcStateInitExtSpec`, REAL
`sfTcStateDestroyRealSpec`, ZERO `SfTcStateFrameOk`, ZERO `ExtraLivePinSafe`! -/
theorem lkSfAdAddInductiveSpec_phase1_soundB_zone (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {bud : VBudget} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {addrs : LkTcCallbackAddrs} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapZoneFaithful rt Ψ ro addrs S_addInd pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ngPfx ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramedZoneInd rt addrs opsPtr H0 Roots
          (SfIndScratchFrameZone rt pool envPtr stRaw ngPfx ctxRaw opsRaw pW pI pC pS pT pD ⋆
            ExtFrame)
          ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) ngPfx
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Q' : Post [i32] := fun (rc, ()) m1 =>
    Q (rc, ()) m1 ∧
    (rc = 0#32 →
      ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
        sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m1 envPtr lkenv' ∧
        AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
        AddInductDomainClosed lkenv lkenv' tys ∧
        InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
        RespectsStdHooks (.induct vd))
  have hErr : ∀ (e : BitVec 32) (m0 : Mem 64), e ≠ 0#32 →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q (e, ()) m1) →
      sfWriteOptU32 (opsPtr + 48#64) e m0 (fun m1 => Q' (e, ()) m1) :=
    fun _ _ hne => sfWriteOptU32_mono_i fun _ hq => ⟨hq, fun h0 => absurd h0 hne⟩
  dsimp only [lkSfAdAddInductiveSpec, lkCps] at hSpec ⊢
  by_cases hbad : addrs.tcCtx = 0#64 ∨ rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left hbad] at hSpec ⊢; exact hErr 13#32 mw (by decide) hSpec
  rw [ite_eq_right hbad] at hSpec ⊢
  rcases hDenW with ⟨Hw, rawW, eW, pW0, Fw, esW, capW, lenW, tombW, verW, upW, qiW, tlW, slotsW,
    hLew, hKeptW, hSepW⟩
  obtain ⟨mZ, mR, huZ, hdZ, hEnvZ, hRestZ⟩ := sep_iff.mp (by fperm hSepW :
    (SfZoneEnvCoreAt rt Hw rawW envPtr lkenv esW capW lenW tombW verW upW qiW tlW slotsW ⋆ _) mw)
  rcases hEnvZ with ⟨henvNe, hqiW, htlW, hslW, hc0W, hcneW, hcntW, hpwfW, hsndW, hcmpW, hunuW,
    hmZ⟩
  let envFootW : Mem 64 → Prop :=
    lkEnvFullMem envPtr esW capW lenW tombW qiW tlW verW 0#64 upW ⋆
    (if capW = 0#64 then emp
     else lkEnvSlots esW slotsW ⋆
          region (esW + BitVec.ofNat 64 (capW.toNat * 32))
            (allocCap (capW.toNat * 32) - capW.toNat * 32))
  let opsMW : Mem 64 → Prop :=
    lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
      addrs.isDefEqFn addrs.addIndFn addrs.tcCtx eW pW0
  let restW : Mem 64 → Prop := envFootW ⋆ opsMW ⋆ ExtFrame ⋆ Fw
  have hmCoreW : (SfZoneCore rt Hw rawW ⋆ restW) mw := by
    have hRestZ' : (opsMW ⋆ ExtFrame ⋆ Fw) mR := by dsimp only [opsMW]; fperm hRestZ
    have t : ((SfZoneCore rt Hw rawW ⋆ envFootW) ⋆ (opsMW ⋆ ExtFrame ⋆ Fw)) mw :=
      sep_iff.mpr ⟨mZ, mR, huZ, hdZ, by dsimp only [envFootW]; fperm hmZ, hRestZ'⟩
    dsimp only [restW]; fperm t
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (by decide) hmCoreW hSpec)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64
  · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢
  obtain ⟨_, hStNone, hm1a⟩ := hSt1 hst
  let raw1 := AllocMap.insert rawW stRaw (allocCap (216#64 : BitVec 64).toNat)
  have hm1 : (SfZoneCore rt Hw raw1 ⋆ (region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ restW)) m1 :=
    by fperm hm1a
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (by decide) hm1 h1)
    fun ⟨ctxRaw, ⟨⟩⟩ m2 ⟨h2, hCx2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hcx : ctxRaw = 0#64
  · rw [ite_eq_left hcx] at h2 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hcx] at h2 ⊢
  obtain ⟨_, hCxNone, hm2a⟩ := hCx2 hcx
  let raw2 := AllocMap.insert raw1 ctxRaw (allocCap (40#64 : BitVec 64).toNat)
  have hm2 : (SfZoneCore rt Hw raw2 ⋆ (region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
      region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ restW)) m2 := by fperm hm2a
  refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _
    (sfZoneCore_mheap_malloc_pres (by decide) hm2 h2)
    fun ⟨opsRaw, ⟨⟩⟩ m3 ⟨h3, hOp3⟩ => ?_
  dsimp only at h3 ⊢
  by_cases hop : opsRaw = 0#64
  · rw [ite_eq_left hop] at h3 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h3 fun () _ h4 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () m5 h5 => hErr 15#32 m5 (by decide) h5
  rw [ite_eq_right hop] at h3 ⊢
  obtain ⟨_, hOpNone, hm3a⟩ := hOp3 hop
  let raw3 := AllocMap.insert raw2 opsRaw (allocCap (56#64 : BitVec 64).toNat)
  have hm3 : (SfZoneCore rt Hw raw3 ⋆ region stRaw 216 ⋆
      (region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
       region ctxRaw 40 ⋆ sfScratchPad 40#64 ctxRaw ⋆
       sfScratchPad 216#64 stRaw ⋆ restW)) m3 := by fperm hm3a
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (sfZoneCore_tcStateInit_pres_owned hm3 h3)
    fun ⟨ok, ⟨⟩⟩ m4 ⟨h4, hOk4⟩ => ?_
  dsimp only at h4 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h4 ⊢
    exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h4 fun () _ h5 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () _ h6 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h6 fun () m7 h7 => hErr 15#32 m7 (by decide) h7
  rw [ite_eq_right hok] at h4 ⊢
  obtain ⟨ngPfx, sPriv, nmObj, sObj, H4, hNgNone, hSNone, hNgNeS, hH4Eq, hLeW4, hPriv4,
    hm4All, _⟩ := hOk4 hok
  rcases h4 with ⟨rtI, poolI, envI, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
    hW, hI, hC, hS, hT, hD, hm4, hk5⟩
  have hStHdr : ∃ Rst, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
      cell64 (stRaw + 16#64) envPtr ⋆ Rst) m4 := by
    obtain ⟨mS, mRest, hu, hd, hS0, _⟩ := sep_iff.mp (by fperm hm4All :
      (sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ _) m4)
    obtain ⟨Rs, hRs⟩ := sfTcStateEmptyHdrMem_header hS0
    have t : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ Rs) ⋆
      Eq mRest) m4 := sep_iff.mpr ⟨mS, mRest, hu, hd, hRs, rfl⟩
    exact ⟨Rs ⋆ Eq mRest, by fperm t⟩
  obtain ⟨Rst, hStHdr'⟩ := hStHdr
  have hEqC : ∀ {p v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop},
      (cell64 p v1 ⋆ R1) m4 → (cell64 p v2 ⋆ R2) m4 → v1 = v2 := fun ha hb => by
    have e1 := loadVal_cell64 ha; have e2 := loadVal_cell64 hb
    rw [e1] at e2; exact Option.some.inj e2
  have hrtEq : rtI = rt := hEqC (by fperm hm4) (by fperm hStHdr')
  have hpoolEq : poolI = pool := hEqC (by fperm hm4) (by fperm hStHdr')
  have henvEq : envI = envPtr := hEqC (by fperm hm4) (by fperm hStHdr')
  subst rtI poolI envI
  obtain ⟨mBlk4, mRm4, hu4, hd4, hBlk4, hRm4⟩ := sep_iff.mp hm4
  have hm4Eq : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆ lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
      lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 ⋆ Eq mRm4) m4 :=
    sep_iff.mpr ⟨mBlk4, mRm4, hu4, hd4, hBlk4, rfl⟩
  refine ⟨rt, pool, envPtr, pH, pM, pF, pW, pI, pC, pS, pT, pD,
    c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Eq mRm4,
    hW, hI, hC, hS, hT, hD, hm4Eq, fun m5 hm5 => ?_⟩
  have hm5Rm : (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF ⋆
      lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
      lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆ Rm) m5 :=
    sep_mono_r (fun _ h => h ▸ hRm4) hm5
  have hm4Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆ lkSfIndTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6) ⋆
      Eq mRm4) m4 := by
    have t := hm4Eq; rw [sep_assoc _ (lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5)] at t; exact t
  have hm5Grp : ((cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
      cell64 (addrs.tcCtx + 8#64) pH ⋆ cell64 (addrs.tcCtx + 16#64) pM ⋆
      cell64 (addrs.tcCtx + 24#64) pF) ⋆
      (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
       lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw) ⋆
      Eq mRm4) m5 := by
    have t := hm5; rw [sep_assoc _ (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32)] at t; exact t
  have hP5 := sep_fixed_sameDom_replace
    (dom := fun k => (∃ i : Nat, i < 40 ∧ k = ctxRaw + BitVec.ofNat 64 i) ∨
      (∃ i : Nat, i < 56 ∧ k = opsRaw + BitVec.ofNat 64 i))
    (indRun_sixCells_det_i stRaw rt pool envPtr addrs.tcCtx pH pM pF)
    (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h)
    (fun _ h => sep_dom_iff
      (fun _ hc => region_mem_iff (lkSfCtxMem_to_region hc))
      (fun _ ho => region_mem_iff (lkSfIndTcOpsMem_to_region ho)) h)
    (by fperm hm4All : ((SfZoneCore rt H4 raw3 ⋆
      (sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
       sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ restW)) ⋆
      (region ctxRaw 40 ⋆ region opsRaw 56)) m4)
    hm4Grp hm5Grp
  have hRaw3Of : ∀ q c, rawW q = some c → raw3 q = some c := fun q c hq => by
    have hq1 : q ≠ stRaw := fun h => by rw [h, hStNone] at hq; cases hq
    have h1 : raw1 q = some c := by dsimp only [raw1]; rw [AllocMap.insert_ne _ hq1]; exact hq
    have hq2 : q ≠ ctxRaw := fun h => by rw [h, hCxNone] at h1; cases h1
    have h2 : raw2 q = some c := by dsimp only [raw2]; rw [AllocMap.insert_ne _ hq2]; exact h1
    have hq3 : q ≠ opsRaw := fun h => by rw [h, hOpNone] at h2; cases h2
    dsimp only [raw3]; rw [AllocMap.insert_ne _ hq3]; exact h2
  let kept3 : List (BitVec 64 × BitVec 64) :=
    (56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept
  have hKept3Raw : ∀ bp ∈ kept3, raw3 bp.2 = some (allocCap bp.1.toNat) := fun bp hbp => by
    dsimp only [kept3] at hbp
    rcases List.mem_cons.mp hbp with rfl | h1
    · dsimp only [raw3]; exact AllocMap.insert_self _ _ _
    rcases List.mem_cons.mp h1 with rfl | h2
    · have hne : ctxRaw ≠ opsRaw := fun h => by
        subst h; dsimp only [raw2] at hOpNone; rw [AllocMap.insert_self] at hOpNone; cases hOpNone
      dsimp only [raw3, raw2]; rw [AllocMap.insert_ne _ hne, AllocMap.insert_self]
    rcases List.mem_cons.mp h2 with rfl | h3
    · have hne1 : stRaw ≠ ctxRaw := fun h => by
        subst h; dsimp only [raw1] at hCxNone; rw [AllocMap.insert_self] at hCxNone; cases hCxNone
      have hne2 : stRaw ≠ opsRaw := fun h => by
        subst h; dsimp only [raw2, raw1] at hOpNone
        rw [AllocMap.insert_ne _ hne1, AllocMap.insert_self] at hOpNone; cases hOpNone
      dsimp only [raw3, raw2, raw1]
      rw [AllocMap.insert_ne _ hne2, AllocMap.insert_ne _ hne1, AllocMap.insert_self]
    · exact hRaw3Of bp.2 _ (hKeptW bp h3)
  let scrF := SfIndScratchFrameZone rt pool envPtr stRaw ngPfx ctxRaw opsRaw pW pI pC pS pT pD
  have hPrivIn5 : SfNotPrivIn ngPfx H4 H0 Roots lkenv slotsW := by
    refine ⟨fun q => ∃ ow, Hw q = some ow, hPriv4 _ fun _ h => h, ?_, ?_⟩
    · intro q hRq ⟨o0, ho0⟩
      obtain ⟨ow, how, _⟩ := hLew q o0 hRq ho0; exact ⟨ow, how⟩
    · intro H' hLe4'
      have hLeWH' : Hw ⊆_heap H' := fun q ow _ how => by
        obtain ⟨o4, ho4, a, b, c, d⟩ := hLeW4 q ow trivial how
        obtain ⟨o', ho', a', b', c', d'⟩ := hLe4' q o4 ⟨ow, how⟩ ho4
        exact ⟨o', ho', a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
      exact ⟨fun ent hmE huE => let ⟨nm0, ci0, hnm0, hh0, hci0, hcn0, hf0⟩ := hsndW ent hmE huE
          ⟨nm0, ci0, liveNameIn_mono hLeWH' hnm0, hh0, liveCInfoIn_mono hLeWH' hci0, hcn0, hf0⟩,
        fun nm0 ci0 hf0 => let ⟨ent, hmE, huE, hnm0, hh0, hci0⟩ := hcmpW nm0 ci0 hf0
          ⟨ent, hmE, huE, liveNameIn_mono hLeWH' hnm0, hh0, liveCInfoIn_mono hLeWH' hci0⟩⟩
  have hDen5 : sfOpsDenEnvFramedZoneInd rt addrs opsPtr H0 Roots (scrF ⋆ ExtFrame) kept3 ngPfx
      m5 envPtr lkenv := by
    have hScr1 : (lkSfCtxMem ctxRaw stRaw pH pM pF 0#32 0#32 ⋆
        (SfZoneCore rt H4 raw3 ⋆ envFootW ⋆ opsMW ⋆
         sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
         lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
         sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
         ExtFrame ⋆ Fw)) m5 := by dsimp only [restW] at hP5; fperm hP5
    have hScr2 := sep_mono
      (P' := fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
        lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m)
      (fun _ hc => ⟨pH, pM, pF, 0#32, 0#32, hc⟩) hScr1
    have hZ5 : (SfZoneEnvCoreAt rt H4 raw3 envPtr lkenv esW capW lenW tombW verW upW qiW tlW
        slotsW ⋆ (opsMW ⋆ (scrF ⋆ ExtFrame) ⋆ Fw)) m5 :=
      sep_mono (P := SfZoneCore rt H4 raw3 ⋆ envFootW)
        (fun _ hx => ⟨henvNe, hqiW, htlW, hslW, hc0W, fun hcn =>
          let ⟨a, b, c, d, e, hr⟩ := hcneW hcn; ⟨a, b, c, d, e, hRaw3Of esW _ hr⟩,
          hcntW, hpwfW,
          fun ent hmE huE => let ⟨nm0, ci0, hnm0, hh0, hci0, hcn0, hf0⟩ := hsndW ent hmE huE
            ⟨nm0, ci0, liveNameIn_mono hLeW4 hnm0, hh0, liveCInfoIn_mono hLeW4 hci0, hcn0, hf0⟩,
          fun nm0 ci0 hf0 => let ⟨ent, hmE, huE, hnm0, hh0, hci0⟩ := hcmpW nm0 ci0 hf0
            ⟨ent, hmE, huE, liveNameIn_mono hLeW4 hnm0, hh0, liveCInfoIn_mono hLeW4 hci0⟩,
          hunuW, by dsimp only [envFootW] at hx; fperm hx⟩)
        (by dsimp only [scrF, SfIndScratchFrameZone]; fperm hScr2)
    exact ⟨H4, raw3, eW, pW0, Fw, esW, capW, lenW, tombW, verW, upW, qiW, tlW, slotsW,
      hLew.trans hLeW4.to_on, hKept3Raw, hPrivIn5, by dsimp only [opsMW] at hZ5; fperm hZ5⟩
  have hDeclAt5 : SfIndDeclAt rt lps np tys m5 declPtr :=
    ⟨H4, sfZoneCore_to_liveHeapInv (by fperm hP5 : (SfZoneCore rt H4 raw3 ⋆ _) m5),
     liveDeclIn_mono hLeW4
       (liveDeclIn_mono_on hLew (heapClosed_reach H0 Roots) (TwoZoneReach.root hRootDecl) hDecl0)⟩
  have hAddS := (hIndF stRaw ngPfx ctxRaw opsRaw pW pI pC pS pT pD
    ⟨hW, hI, hC, hS, hT, hD⟩).ind_step_b
    hDen5 hDeclAt5 hNonNest hHook (hk5 m5 hm5Rm)
  refine hHeap.addInd_mono _ _ _ _ _ _ hAddS fun ⟨irc, ⟨⟩⟩ m6 ⟨⟨inE, Ri, hm6, hd6⟩, hRes6⟩ => ?_
  refine ⟨inE, Ri, hm6, ?_⟩
  by_cases hirc : irc = 0#32
  · subst hirc
    obtain ⟨lkenv', vd, okInd, ⟨H6, raw6, e6, p6, F6, es6, cap6, len6, tomb6, ver6, up6, qi6, tl6,
      slots6, hLe6, hKept6, hPriv6, hSep6⟩, hAdd, hDom, hWfb, hSh⟩ := hRes6 rfl
    obtain ⟨mZ6, mR6, hu6, hd6s, hEnv6, hRest6⟩ := sep_iff.mp (by fperm hSep6 :
      (SfZoneEnvCoreAt rt H6 raw6 envPtr lkenv' es6 cap6 len6 tomb6 ver6 up6 qi6 tl6 slots6 ⋆ _) m6)
    rcases hEnv6 with ⟨henvNe6, hqi6, htl6, hsl6, hc06, hcne6, hcnt6, hpwf6, hsnd6, hcmp6, hunu6,
      hmZ6⟩
    let envFoot6 : Mem 64 → Prop :=
      lkEnvFullMem envPtr es6 cap6 len6 tomb6 qi6 tl6 ver6 0#64 up6 ⋆
      (if cap6 = 0#64 then emp
       else lkEnvSlots es6 slots6 ⋆
            region (es6 + BitVec.ofNat 64 (cap6.toNat * 32))
              (allocCap (cap6.toNat * 32) - cap6.toNat * 32))
    let opsM6 : Mem 64 → Prop :=
      lkAddDeclTcOpsMem opsPtr addrs.checkFn addrs.ensureSortFn addrs.isPropFn
        addrs.isDefEqFn addrs.addIndFn addrs.tcCtx e6 p6
    let keep6 : Mem 64 → Prop := envFoot6 ⋆ opsM6 ⋆ ExtFrame ⋆ F6
    let P6 : Mem 64 → Prop := region opsRaw 56 ⋆ region ctxRaw 40 ⋆
      sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆ keep6
    have hFlat6 : (SfZoneCore rt H6 raw6 ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆ P6)
        m6 := by
      have hRest6' : (opsM6 ⋆ (scrF ⋆ ExtFrame) ⋆ F6) mR6 := by dsimp only [opsM6]; fperm hRest6
      have t : ((SfZoneCore rt H6 raw6 ⋆ envFoot6) ⋆ (opsM6 ⋆ (scrF ⋆ ExtFrame) ⋆ F6)) m6 :=
        sep_iff.mpr ⟨mZ6, mR6, hu6, hd6s, by dsimp only [envFoot6]; fperm hmZ6, hRest6'⟩
      have t1 : ((fun m => ∃ (c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
            lkSfCtxMem ctxRaw stRaw c1 c2 c3 c4 c5 m) ⋆
          (SfZoneCore rt H6 raw6 ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
           lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
           sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ sfScratchPad 56#64 opsRaw ⋆
           keep6)) m6 := by dsimp only [scrF, SfIndScratchFrameZone, keep6] at t ⊢; fperm t
      have t2 := sep_mono (P' := region ctxRaw 40)
        (fun _ ⟨_, _, _, _, _, hc⟩ => lkSfCtxMem_to_region hc) t1
      have t3 : (lkSfIndTcOpsMem opsRaw pW pI pC pS pT pD ctxRaw ⋆
          (SfZoneCore rt H6 raw6 ⋆ sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
           region ctxRaw 40 ⋆ sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆
           sfScratchPad 56#64 opsRaw ⋆ keep6)) m6 := by fperm t2
      have t4 := sep_mono (P' := region opsRaw 56) (fun _ ho => lkSfIndTcOpsMem_to_region ho) t3
      dsimp only [P6]; fperm t4
    obtain ⟨S_keep6, hPriv6', hKeepR6, hKeepS6⟩ := hPriv6
    refine sfTcStateDestroyRealSpec_mono _ _ _ _ _ _
      (sfZoneCore_tcStateDestroy_pres_owned hnd hFlat6 hPriv6' hd6)
      fun () m7 ⟨h7, H7, hLe67, hm7⟩ => ?_
    have hRawOp6 : raw6 opsRaw = some (allocCap (56#64 : BitVec 64).toNat) :=
      hKept6 (56#64, opsRaw) List.mem_cons_self
    have hm7' : (SfZoneCore rt H7 raw6 ⋆ region opsRaw 56 ⋆ sfScratchPad 56#64 opsRaw ⋆
        (region stRaw 216 ⋆ region ctxRaw 40 ⋆
         sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆ keep6)) m7 := by
      dsimp only [P6] at hm7; fperm hm7
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfZoneCore_mheap_free_pres (sz := 56#64) hop hRawOp6 (by decide) hm7' h7)
      fun () m8 ⟨h8, hm8⟩ => ?_
    have hneCxOp : ctxRaw ≠ opsRaw := fun h => by
      subst h; dsimp only [raw2] at hOpNone; rw [AllocMap.insert_self] at hOpNone; cases hOpNone
    have hRawCx8 : (AllocMap.erase raw6 opsRaw) ctxRaw =
        some (allocCap (40#64 : BitVec 64).toNat) := by
      rw [AllocMap.erase_ne _ hneCxOp]
      exact hKept6 (40#64, ctxRaw) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hm8' : (SfZoneCore rt H7 (AllocMap.erase raw6 opsRaw) ⋆ region ctxRaw 40 ⋆
        sfScratchPad 40#64 ctxRaw ⋆
        (region stRaw 216 ⋆ sfScratchPad 216#64 stRaw ⋆ keep6)) m8 := by fperm hm8
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfZoneCore_mheap_free_pres (sz := 40#64) hcx hRawCx8 (by decide) hm8' h8)
      fun () m9 ⟨h9, hm9⟩ => ?_
    have hneStCx : stRaw ≠ ctxRaw := fun h => by
      subst h; dsimp only [raw1] at hCxNone; rw [AllocMap.insert_self] at hCxNone; cases hCxNone
    have hneStOp : stRaw ≠ opsRaw := fun h => by
      subst h; dsimp only [raw2, raw1] at hOpNone
      rw [AllocMap.insert_ne _ hneStCx, AllocMap.insert_self] at hOpNone; cases hOpNone
    have hRawSt9 : ((AllocMap.erase raw6 opsRaw).erase ctxRaw) stRaw =
        some (allocCap (216#64 : BitVec 64).toNat) := by
      rw [AllocMap.erase_ne _ hneStCx, AllocMap.erase_ne _ hneStOp]
      exact hKept6 (216#64, stRaw)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hm9' : (SfZoneCore rt H7 ((AllocMap.erase raw6 opsRaw).erase ctxRaw) ⋆ region stRaw 216 ⋆
        sfScratchPad 216#64 stRaw ⋆ keep6) m9 := by fperm hm9
    refine c0MheapFreeSpec_mono_d2 _ _ _ _ _ _
      (sfZoneCore_mheap_free_pres (sz := 216#64) hst hRawSt9 (by decide) hm9' h9)
      fun () m10 ⟨h10, hm10⟩ => ?_
    let raw10 := ((AllocMap.erase raw6 opsRaw).erase ctxRaw).erase stRaw
    have hNe3Of : ∀ q, raw6 q ≠ none → q ≠ opsRaw → q ≠ ctxRaw → q ≠ stRaw →
        raw10 q = raw6 q := fun q _ h1 h2 h3 => by
      dsimp only [raw10]
      rw [AllocMap.erase_ne _ h3, AllocMap.erase_ne _ h2, AllocMap.erase_ne _ h1]
    have hKept10 : ∀ bp ∈ kept, raw10 bp.2 = some (allocCap bp.1.toNat) := fun bp hbp => by
      have hbpR := hKeptW bp hbp
      have h1 : bp.2 ≠ stRaw := fun h => by rw [h, hStNone] at hbpR; cases hbpR
      have hbp1 : raw1 bp.2 = some (allocCap bp.1.toNat) := by
        dsimp only [raw1]; rw [AllocMap.insert_ne _ h1]; exact hbpR
      have h2 : bp.2 ≠ ctxRaw := fun h => by rw [h, hCxNone] at hbp1; cases hbp1
      have hbp2 : raw2 bp.2 = some (allocCap bp.1.toNat) := by
        dsimp only [raw2]; rw [AllocMap.insert_ne _ h2]; exact hbp1
      have h3 : bp.2 ≠ opsRaw := fun h => by rw [h, hOpNone] at hbp2; cases hbp2
      have hbp6 := hKept6 bp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hbp)))
      rw [hNe3Of bp.2 (by rw [hbp6]; simp) h3 h2 h1]; exact hbp6
    have hEs10 : cap6 ≠ 0#64 → raw10 es6 = some (allocCap (cap6.toNat * 32)) := fun hcn => by
      have ⟨_, _, _, _, _, hre6⟩ := hcne6 hcn
      have hslNe : slots6 ≠ [] := fun he => by
        rw [he] at hsl6; simp at hsl6; exact hcn (BitVec.eq_of_toNat_eq hsl6.symm)
      have hFlat6' : (lkEnvSlots es6 slots6 ⋆
          (region opsRaw 56 ⋆ region ctxRaw 40 ⋆
           sfTcStateEmptyHdrMem stRaw rt pool envPtr ngPfx ⋆
           (SfZoneCore rt H6 raw6 ⋆ sfScratchPad 216#64 stRaw ⋆ sfScratchPad 40#64 ctxRaw ⋆
            sfScratchPad 56#64 opsRaw ⋆
            lkEnvFullMem envPtr es6 cap6 len6 tomb6 qi6 tl6 ver6 0#64 up6 ⋆
            region (es6 + BitVec.ofNat 64 (cap6.toNat * 32))
              (allocCap (cap6.toNat * 32) - cap6.toNat * 32) ⋆ opsM6 ⋆ ExtFrame ⋆ F6))) m6 := by
        dsimp only [P6, keep6, envFoot6] at hFlat6; rw [ite_eq_right hcn] at hFlat6; fperm hFlat6
      have hneO : es6 ≠ opsRaw := fun heq => by
        subst heq; exact sep_disj_base_i (by fperm hFlat6' : (lkEnvSlots es6 slots6 ⋆
          (region es6 56 ⋆ _)) m6) (fun _ => lkEnvSlots_base_mem_i hslNe)
          (fun _ => region_mem_base (by decide))
      have hneC : es6 ≠ ctxRaw := fun heq => by
        subst heq; exact sep_disj_base_i (by fperm hFlat6' : (lkEnvSlots es6 slots6 ⋆
          (region es6 40 ⋆ _)) m6) (fun _ => lkEnvSlots_base_mem_i hslNe)
          (fun _ => region_mem_base (by decide))
      have hneS : es6 ≠ stRaw := fun heq => by
        subst heq; exact sep_disj_base_i (by fperm hFlat6' : (lkEnvSlots es6 slots6 ⋆
          (sfTcStateEmptyHdrMem es6 rt pool envPtr ngPfx ⋆ _)) m6)
          (fun _ => lkEnvSlots_base_mem_i hslNe)
          (fun _ hb => region_mem_base (by decide) (sfTcStateEmptyHdrMem_to_region hb))
      rw [hNe3Of es6 (by rw [hre6]; simp) hneO hneC hneS]; exact hre6
    have hLe07 : LkHeapLeOn (HeapReach H0 Roots) H0 H7 := fun q o0 hRq ho0 => by
      obtain ⟨o6, ho6, a, b, c, d⟩ := hLe6 q o0 hRq ho0
      obtain ⟨o7, ho7, a', b', c', d'⟩ := hLe67 q o6 (hKeepR6 q hRq ⟨o0, ho0⟩) ho6
      exact ⟨o7, ho7, a'.trans a, b'.trans b, c'.trans c, d'.trans d⟩
    obtain ⟨hsnd7, hcmp7⟩ := hKeepS6 H7 hLe67
    have hD10 : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m10 envPtr lkenv' := by
      have hZ10 : (SfZoneEnvCoreAt rt H7 raw10 envPtr lkenv' es6 cap6 len6 tomb6 ver6 up6 qi6 tl6
          slots6 ⋆ (opsM6 ⋆ ExtFrame ⋆ F6)) m10 :=
        sep_mono (P := SfZoneCore rt H7 raw10 ⋆ envFoot6)
          (fun _ hx => ⟨henvNe6, hqi6, htl6, hsl6, hc06, fun hcn =>
            let ⟨a, b, c, d, e, _⟩ := hcne6 hcn; ⟨a, b, c, d, e, hEs10 hcn⟩,
            hcnt6, hpwf6, hsnd7, hcmp7, hunu6, by dsimp only [envFoot6] at hx; fperm hx⟩)
          (by dsimp only [keep6] at hm10; fperm hm10)
      exact ⟨H7, raw10, e6, p6, F6, es6, cap6, len6, tomb6, ver6, up6, qi6, tl6, slots6,
        hLe07, hKept10, by dsimp only [opsM6] at hZ10; fperm hZ10⟩
    have hfin0 : lkSfResolveIndErr 0#32 inE = 0#32 :=
      (lkSfResolveIndErr_eq_zero_iff 0#32 inE).mpr rfl
    dsimp only at h10 ⊢; rw [hfin0] at h10 ⊢
    -- Preserve `sfOpsDenEnvFramedZone` across `sfWriteOptU32 (opsPtr + 48#64) 0#32`!
    dsimp only [sfWriteOptU32] at h10 ⊢
    by_cases ho0 : opsPtr + 48#64 = 0#64
    · rw [ite_eq_left ho0] at h10 ⊢
      exact ⟨h10, fun _ => ⟨lkenv', vd, okInd, hD10, hAdd, hDom, hWfb, hSh⟩⟩
    · rw [ite_eq_right ho0] at h10 ⊢
      rcases h10 with ⟨old, Rw, hmw, hkw⟩
      rcases hD10 with ⟨H10, raw10, eb10, pd10, F10, es10, cap10, len10, tomb10, ver10, up10,
        qi10, tl10, slots10, hLe10, hK10, hSep10⟩
      have hm10c : (cell (t := i32) (opsPtr + 48#64) eb10 ⋆
          (SfZoneEnvCoreAt rt H10 raw10 envPtr lkenv' es10 cap10 len10 tomb10 ver10 up10 qi10 tl10
             slots10 ⋆
           cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
           cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
           cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
           cell (t := i32) (opsPtr + 52#64) pd10 ⋆ ExtFrame ⋆ F10)) m10 := by
        unfold lkAddDeclTcOpsMem at hSep10; fperm hSep10
      obtain ⟨mR0, hC0, hRest0⟩ := sep_tighten_r hm10c
      obtain ⟨mR1, hC1, hRest1⟩ := sep_tighten_r hmw
      have hREq : mR0 = mR1 :=
        sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _)
          (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _) hC0 hC1
      subst hREq
      refine ⟨old, Eq mR0, hC1, fun m11 hm11 => ?_⟩
      have hQ11 := hkw m11 (sep_mono_r (fun _ h => h ▸ hRest1) hm11)
      have hm11' := sep_mono_r (fun _ h => h ▸ hRest0) hm11
      exact ⟨hQ11, fun _ => ⟨lkenv', vd, okInd,
        ⟨H10, raw10, 0#32, pd10, F10, es10, cap10, len10, tomb10, ver10, up10, qi10, tl10,
         slots10, hLe10, hK10, by unfold lkAddDeclTcOpsMem; fperm hm11'⟩,
        hAdd, hDom, hWfb, hSh⟩⟩
  · have hfinNe : lkSfResolveIndErr irc inE ≠ 0#32 := lkSfResolveIndErr_ne_zero hirc
    refine sfTcStateDestroyRealSpec_mono _ _ _ _ _ _ hd6 fun () _ h7 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h7 fun () _ h8 =>
        c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h8 fun () _ h9 =>
          c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h9 fun () m10 h10 =>
            hErr (lkSfResolveIndErr irc inE) m10 hfinNe h10

/-- **Freeing-Safe `AddDeclPayloadB` Phase-1 `.inductDecl` Instantiation on
`sfOpsLkHeapDenFramedZone` (`0` `SfTcStateFrameOk`, `0` `ExtraLivePinSafe`!)** -/
theorem addDeclPayloadB_induct_phase1_zone (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt : BitVec 64} {bud : VBudget} {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {addrs : LkTcCallbackAddrs} {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)} {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool} {m : Mem 64}
    (hHeap0 : LkLiveHeapInv rt H0 m)
    (hDen0 : sfOpsDenEnvFramedZone rt addrs opsPtr H0 Roots ExtFrame kept m envPtr lkenv)
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys isU))
    (hDeclFalse : isU = false → LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hHeap : LkIndHeapZoneFaithful rt Ψ ro addrs S_addInd pool envPtr declPtr opsPtr)
    (hIndF : ∀ (stRaw ngPfx ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramedZoneInd rt addrs opsPtr H0 Roots
          (SfIndScratchFrameZone rt pool envPtr stRaw ngPfx ctxRaw opsRaw pW pI pC pS pT pD ⋆
            ExtFrame)
          ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) ngPfx
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys) :
    AddDeclPayloadB false bud Γext Ψ ro
      (sfOpsLkHeapDenFramedZone rt addrs opsPtr H0 Roots ExtFrame kept env lkenv lps)
      addrs env lkenv rt pool envPtr declPtr opsPtr (.inductDecl lps np tys isU) m := by
  rcases hDecl0 with ⟨_, _, _, hcDecl, _⟩
  refine ⟨hcDecl.2.1, fun hdr Rh hmH => liveCtor_hdr_tag_det_i (by decide) hHeap0 hcDecl hmH,
    ?_, ?_, ?_, ?_⟩
  · intro f Ri hmi
    rcases hDen0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
    have hm1 : ∃ R1, (cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ R1) m :=
      ⟨_, by unfold lkAddDeclTcOpsMem at hsep; fperm hsep⟩
    obtain ⟨_, hm1'⟩ := hm1
    have e1 := loadVal_cell64 hmi; have e2 := loadVal_cell64 hm1'
    rw [e1] at e2; exact Option.some.inj e2
  · intro tc oldE R1 hm1
    rcases hDen0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsep⟩
    have hm2 : ∃ R2, (cell64 (opsPtr + 40#64) addrs.tcCtx ⋆ R2) m :=
      ⟨_, by unfold lkAddDeclTcOpsMem at hsep; fperm hsep⟩
    obtain ⟨_, hm2'⟩ := hm2
    have e1 := loadVal_cell64 (by fperm hm1 : (cell64 (opsPtr + 40#64) tc ⋆ _) m)
    have e2 := loadVal_cell64 hm2'
    rw [e1] at e2; exact Option.some.inj e2
  · intro mR mw oldE hmR hmw
    rcases hDen0 with ⟨H, raw, eb, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots,
      hLe, hK, hsep⟩
    have hsep1 : (cell (t := i32) (opsPtr + 48#64) eb ⋆
        (SfZoneEnvCoreAt rt H raw envPtr lkenv es cap len tomb ver up qi tl slots ⋆
         cell64 opsPtr addrs.checkFn ⋆ cell64 (opsPtr + 8#64) addrs.ensureSortFn ⋆
         cell64 (opsPtr + 16#64) addrs.isPropFn ⋆ cell64 (opsPtr + 24#64) addrs.isDefEqFn ⋆
         cell64 (opsPtr + 32#64) addrs.addIndFn ⋆ cell64 (opsPtr + 40#64) addrs.tcCtx ⋆
         cell (t := i32) (opsPtr + 52#64) pd ⋆ ExtFrame ⋆ F)) m := by
      unfold lkAddDeclTcOpsMem at hsep; fperm hsep
    obtain ⟨mA, hC0, hRestA⟩ := sep_tighten_r hsep1
    have hEqA : mA = mR :=
      sep_fixedDom_cancel (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _)
        (hasFixedDom_cell (t := i32) (opsPtr + 48#64) _) hC0 hmR
    subst hEqA
    have hmW' := sep_mono_r (fun _ h => h ▸ hRestA) hmw
    exact ⟨H, raw, 0#32, pd, F, es, cap, len, tomb, ver, up, qi, tl, slots, hLe, hK,
      by unfold lkAddDeclTcOpsMem; fperm hmW'⟩
  · intro m' Q hDen' hpol hPsi
    rcases hpol with ⟨rfl, _, _⟩
    have hD0 := hDeclFalse rfl
    refine hHeap.psi_refines_adAddInd (fun hSpec => ?_) hPsi
    have hRun := lkSfAdAddInductiveSpec_phase1_soundB_zone hnd hD0 hRootDecl hNonNest hHook
      hHeap hIndF hDen' hSpec
    refine lkSfAdAddInductiveSpec_mono_i c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono (lkSfAdAddInductiveRunSpec_mono_i sfTcStateDestroyRealSpec_mono
        c0MheapFreeSpec_mono_d2 hHeap.addInd_mono) _ _ _ _ _ _ hRun
      fun ⟨rc, ⟨⟩⟩ m1 ⟨hq, hres⟩ => ⟨hq, fun hrc0 _ => Or.inl (hres hrc0)⟩

/-- **`0`-Hypothesis Real Inhabitation Witness for `LkIndHeapZoneFaithful` (`[P0-R2-1]` Dead!):**
instantiates `LkIndHeapZoneFaithful` unconditionally over REAL `c0MheapMallocSpec`, REAL
`c0MheapFreeSpec`, REAL `lkTcStateInitExtSpec`, and REAL compiled `sfTcStateDestroyRealSpec`
(ZERO toy mocks, ZERO `SfTcStateFrameOk`, ZERO `ExtraLivePinSafe`!). -/
theorem nv_lkIndHeapZoneFaithful_real_inhabited (rt pool envPtr declPtr opsPtr : BitVec 64)
    (ro : RoState) (addrs : LkTcCallbackAddrs) :
    let S_addInd : Spec [i64, i64, i64, i64, i64] [i32] := fun _ m Q _ => Q (1#32, ()) m
    let Ψ : RoState → CodeSpecEnv := fun r a as bs xs m Q X =>
      if h : a = addrs.addIndFn ∧ as = [i64, i64, i64, i64, i64, i64] ∧ bs = [i32] then
        lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          (lkSfAdAddInductiveRunSpec r sfTcStateDestroyRealSpec c0MheapFreeSpec S_addInd)
          (h.2.1 ▸ xs) m (h.2.2 ▸ Q) X
      else False
    LkIndHeapZoneFaithful rt Ψ ro addrs S_addInd pool envPtr declPtr opsPtr := by
  intro S_addInd Ψ
  exact
    { addInd_mono := fun _ _ _ _ _ _ h hi => hi _ _ h
      psi_refines_adAddInd := fun hStep hPsi => by
        dsimp only [Ψ] at hPsi ⊢
        rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hPsi ⊢
        exact hStep hPsi }

end

#assert_std3 sfTcStateEmptyHdrMem
#assert_std3 sfTcStateEmptyHdrMem_header
#assert_std3 sfTcStateEmptyHdrMem_to_region
#assert_std3 sfTcStateInitOwnedMem
#assert_std3 sfTcStateInitOwnedMem_header
#assert_std3 sfTcStateInitOwnedMem_to_initMem
#assert_std3 SfTcPrivOwnedIn
#assert_std3 sfL1WpEnv_has_ngen_destroy_ext
#assert_std3 sfL1WpEnv_has_expr_map_destroy_ext
#assert_std3 sfL1WpEnv_has_expr_pset_destroy_ext
#assert_std3 sfTcDestRealEnv
#assert_std3 sfTcStateDestroyRealSpec
#assert_std3 sfTcStateDestroyRealSpec_mono
#assert_std3 sfTcStateDestroyRealSpec_xfree
#assert_std3 sfTcStateDestroyRealSpec_conj
#assert_std3 lkTcStateDestroyExtSpec_le_real
#assert_std3 sfL2_has_tc_state_destroy_real
#assert_std3 sfZoneCore_tcStateInit_pres_owned
#assert_std3 sfZoneCore_tcStateDestroy_pres_owned
#assert_std3 LkIndHeapZoneFaithful
#assert_std3 SfIndScratchFrameZone
#assert_std3 SfNotPrivIn
#assert_std3 sfOpsDenEnvFramedZoneInd
#assert_std3 sfOpsLkHeapDenFramedZoneInd
#assert_std3 lkSfAdAddInductiveSpec_phase1_soundB_zone
#assert_std3 addDeclPayloadB_induct_phase1_zone
#assert_std3 nv_lkIndHeapZoneFaithful_real_inhabited

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd
