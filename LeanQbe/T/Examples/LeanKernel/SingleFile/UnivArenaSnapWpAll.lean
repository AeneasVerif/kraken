/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpLift
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Snapped Wave-E SingleFile Soundness: Round-3 Zero-`sfTcStateInitMem` /
Zero-`ExtraLivePinSafe` / Zero-`SfDeclStepWfAt` Arena Bridges (`SingleFile/UnivArenaSnapWpAll`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`/`axiom`/`unsafe`/
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E Track `SF-E2a` Round-3 master
assembly:

1. **Direct Joint Decode↔Semantic Declaration Loop & Stage-3 (`sfDeclStep_joint_castB_zone`):**
   Wires `UnivArenaSnapWpZoneStep.sfDeclStep_joint_castB_zone` directly through
   `lkSfDeclLoopSpec`, `lkSfCheckDeclsHooksSpec`, `lkSfCheckFileFromEmptySpec`, and
   `lkSfCheckFileModeVSpec` over arbitrarily populated `LkTcState` caches
   (`SfTcStateOwnedZoneMem`) — **ZERO `sfTcStateInitMem`**, **ZERO `ExtraLivePinSafe`**,
   **ZERO `SfDeclStepWfAt`**, **ZERO `c0MheapFreeCap64Spec`**, **ZERO `sfSpecMonoClose`**!
2. **Reduced-Assumption Arch-Free Mode-V & Plain `hbodySpec` Bridges:**
   `SfSnapTcIndHyp` (`SF-E1`, from `UnivArenaSnapWpZoneStep`),
   `SfSnapModeVStepSafeHyp` / `SfSnapPlainStepSafeHyp` (`SF-E2b` on `UnivArenaSnapWpZoneOps`),
   `sfUnivModeV_reduced_hbodySpec_withNb`, `sfUnivModeV_reduced_hbodySpec_withNb_kissat`, and
   `sfUnivPlain_reduced_hbodySpec` directly proving `Func.wpRoInd ... lk_sf_check_arena_native`.
3. **Positive Concrete Finite-`Mem 64` Non-Vacuity Witnesses & `100%` `#assert_std3`.**
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Core.Spec
open Env.Decl Env.Environment Env.AddDecl Env.Spec Env.ProofsEnv Env.InductiveCicBridge
open Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.Consistency Spec.TcEnvMetaCastCore
open TypeChecker.Spec TypeChecker.State TypeChecker.AccelHook TypeChecker.Proofs
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness FullWpBadHdr FullWpPlain
open FullWpL1Check FullWpL2Api FullWpL3Plain FullWpDecode
open UnivDecodeSpec hiding sfIsBadLksfHeader sfStreamDefP0
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9 UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeBridgeWp
open FullWpCanon hiding sfCanonΓ_of_L1
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclCoreWpBase
open UnivAddDeclCoreWp UnivAddDeclCoreWpWitness
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileDeclLoop UnivSingleFileTopWp
open NativeBinCb NativeBinWpCore NativeBinWp UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaDriverWpPlain UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll UnivPolicyEnforceWpBase
open UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena UnivArenaSnapWpExprBase UnivArenaSnapWpExpr
open UnivArenaSnapWpCleanCore UnivArenaSnapWpInd UnivArenaSnapWpBase UnivArenaSnapWpLift
open UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpZoneLift UnivArenaSnapWpTcOwned
open UnivArenaSnapWpZoneStep
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpAll leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfCanonΓ1bWithNb sfCanonΓWithNb sfNativeBinPlainΓ
  sfQuotWpEnv

/-! ## 1. Low-Level Spatial, Exact-Cap Malloc & Empty-Env Zone Helpers -/

private theorem sep_tighten_l_a {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mA, (Eq mA ⋆ B) m ∧ A mA :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mA, sep_iff.mpr ⟨mA, mB, hu, hd, rfl, hB⟩, hA⟩

private theorem region64_to_env_a {env : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region env 64 ⋆ R) m) :
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64),
      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m := by
  have s1 := sf_region_split (a := env) (n₁ := 32) (n₂ := 32) (by decide) hm
  have s2 := sf_region_split (a := env + 32#64) (n₁ := 4) (n₂ := 28) (by decide) (by fperm s1)
  have s3 := sf_region_split (a := env + 36#64) (n₁ := 4) (n₂ := 24) (by decide)
    (by simp only [BitVec.add_assoc] at s2; fperm s2)
  obtain ⟨qi, hq⟩ := sep_ex_l.mp (sep_mono (P := region (env + 32#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by simp only [BitVec.add_assoc] at s3; fperm s3))
  obtain ⟨tl, ht⟩ := sep_ex_l.mp (sep_mono (P := region (env + 36#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm hq))
  obtain ⟨a, ha, ham⟩ := sf_region_split_u64s (base := env) (n := 4) (by decide) (by fperm ht)
  rcases a with _ | ⟨es, _ | ⟨cap, _ | ⟨len, _ | ⟨tombs, _ | _⟩⟩⟩⟩ <;> try (simp at ha)
  obtain ⟨b, hb, hbm⟩ := sf_region_split_u64s (base := env + 40#64) (n := 3) (by decide)
    (by fperm ham)
  rcases b with _ | ⟨ver, _ | ⟨upEnv, _ | ⟨upGen, _ | _⟩⟩⟩ <;> try (simp at hb)
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem; simp only [array64, sep_emp, BitVec.add_assoc] at hbm ⊢
  framecalc using hbm

private theorem region184_to_modeVBlkMid_a {blk : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (blk + 216#64) 184 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
      (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ R) m := by
  have s1 := sf_region_split (a := blk + 216#64) (n₁ := 32) (n₂ := 152) (by decide) hm
  simp only [BitVec.add_assoc, show (216#64 : BitVec 64) + 32#64 = 248#64 by decide] at s1
  have s2 := sf_region_split (a := blk + 248#64) (n₁ := 4) (n₂ := 148) (by decide) (m := m)
    (by framecalc using s1)
  simp only [BitVec.add_assoc, show (248#64 : BitVec 64) + 4#64 = 252#64 by decide] at s2
  have s3 := sf_region_split (a := blk + 252#64) (n₁ := 4) (n₂ := 144) (by decide) (m := m)
    (by framecalc using s2)
  simp only [BitVec.add_assoc, show (252#64 : BitVec 64) + 4#64 = 256#64 by decide] at s3
  obtain ⟨t0, h0⟩ := sep_ex_l.mp (sep_mono (P := region (blk + 248#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm s3))
  obtain ⟨t1, h1⟩ := sep_ex_l.mp (sep_mono (P := region (blk + 252#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm h0))
  obtain ⟨cs, hcl, hca⟩ := sf_region_split_u64s (base := blk + 216#64) (n := 4) (by decide)
    (by fperm h1)
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hcl)
  obtain ⟨us, hul, hua⟩ := sf_region_split_u64s (base := blk + 256#64) (n := 18) (by decide)
    (by fperm hca)
  rcases us with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ |
    ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ |
    ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | (simp at hul) | skip
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, ?_⟩
  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
  simp only [array64, sep_emp, BitVec.add_assoc] at hua ⊢; framecalc using hua

private theorem ab_off_ne_a {ab : BitVec 64} {abCap k : Nat}
    (hge : 88 ≤ abCap) (hnw : ab.toNat + abCap < 2 ^ 64) (hk1 : 1 ≤ k) (hk2 : k ≤ 16) :
    ab + BitVec.ofNat 64 k ≠ 0#64 := fun hz => by
  have h := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

private theorem optRawArray64_mem_base_a {st : DecodeSt} {declsPtr : BitVec 64}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {m : Mem 64}
    (hdpNe : declsPtr ≠ 0#64) (hOpt : optRawArray64 lkDecodeModel st declsPtr dPtrs tokD m) :
    declsPtr ∈ m := by
  unfold optRawArray64 at hOpt
  by_cases h0 : dPtrs.length = 0
  · rw [ite_eq_left h0] at hOpt; exact absurd hOpt.1 hdpNe
  · rw [ite_eq_right h0] at hOpt
    cases htk : tokD with
    | none => rw [htk] at hOpt; exact False.elim hOpt
    | some _ =>
      rw [htk] at hOpt
      exact sep_mem_of_left hOpt.2.2 fun _ ha => array64_mem_base (by omega) ha

private theorem cell64_mem_base_a {a v : BitVec 64} {m : Mem 64} (hc : cell64 a v m) :
    a ∈ m :=
  region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem univPinArrayMem_mem_base_a {pins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} (hpos : 1 ≤ pes.length) (hP : univPinArrayMem pins pes m) : pins ∈ m := by
  cases hpes : pes with
  | nil => rw [hpes] at hpos; simp at hpos
  | cons _ _ =>
    rw [hpes] at hP; unfold univPinArrayMem univPinEntryMem at hP
    exact sep_mem_of_left hP fun _ h0 => sep_mem_of_left h0 fun _ h1 =>
      sep_mem_of_left h1 fun _ h2 => sep_mem_of_left h2 fun _ h3 =>
        sep_mem_of_left h3 fun _ hc => cell64_mem_base_a hc

private theorem lkDecodeEnvData_es_mem_a {ed : LkDecodeEnvData} {st : DecodeSt}
    {envRaw : BitVec 64} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hE : ed.mem st envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hes] at hE
  cases htk : ed.tokEs with
  | none => rw [htk] at hE; exact False.elim hE
  | some aSz =>
    rw [htk] at hE; rcases hE with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆ lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs; rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem lkDecodeEnvData_env_mem_a {ed : LkDecodeEnvData} {st : DecodeSt}
    {envRaw : BitVec 64} {mE : Mem 64} (hE : ed.mem st envRaw mE) : envRaw ∈ mE := by
  unfold LkDecodeEnvData.mem at hE; by_cases hes : ed.es = 0#64
  · rw [ite_eq_left hes] at hE
    exact region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hE.2.2)
  · rw [ite_eq_right hes] at hE
    cases htk : ed.tokEs with
    | none => rw [htk] at hE; exact False.elim hE
    | some aSz =>
      rw [htk] at hE
      exact sep_mem_of_left (by fperm hE.2.2 :
        (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
         (lkEnvSlots ed.es ed.slots ⋆
          lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz)) mE)
        fun _ hf => region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hf)

private theorem sep_reg_ne_eq_a {a q : BitVec 64} {n : Nat} {mH m : Mem 64} {R : Mem 64 → Prop}
    (hn : 0 < n) (hq : q ∈ mH) (hsep : ((region a n ⋆ Eq mH) ⋆ R) m) : q ≠ a :=
  (sep_disjoint_mem_ne (by fperm hsep : (region a n ⋆ (Eq mH ⋆ R)) m)
    (fun _ hr => region_mem_base hn hr)
    (fun _ hR => sep_mem_of_left hR fun _ heq => heq ▸ hq)).symm

private theorem sep_reg_ne_opt_a {a declsPtr : BitVec 64} {n : Nat} {st : DecodeSt}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : 0 < n) (hdpNe : declsPtr ≠ 0#64)
    (hsep : ((region a n ⋆ optRawArray64 lkDecodeModel st declsPtr dPtrs tokD) ⋆ R) m) :
    declsPtr ≠ a :=
  (sep_disjoint_mem_ne (by fperm hsep :
      (region a n ⋆ (optRawArray64 lkDecodeModel st declsPtr dPtrs tokD ⋆ R)) m)
    (fun _ hr => region_mem_base hn hr)
    (fun _ hR => sep_mem_of_left hR fun _ hOpt => optRawArray64_mem_base_a hdpNe hOpt)).symm

private theorem sep_disj_pair_a {A B R : Mem 64 → Prop} {a b : BitVec 64} {m : Mem 64}
    (hA : ∀ x, A x → a ∈ x) (hB : ∀ x, B x → b ∈ x) (hsep : ((A ⋆ B) ⋆ R) m) : a ≠ b :=
  sep_disjoint_mem_ne (by fperm hsep : (A ⋆ (B ⋆ R)) m) hA (fun _ hR => sep_mem_of_left hR hB)

private theorem bv32_setWidth64_eq_zero {rc : BitVec 32} (h : rc.setWidth 64 = 0#64) :
    rc = 0#32 := BitVec.eq_of_toNat_eq <| by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : rc.toNat < 2 ^ 64)] at h1; exact h1

private theorem rc_ite_zero_imp {rc : BitVec 32} {leaked : BitVec 64}
    (h : (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64) = 0#64) :
    rc = 0#32 := by
  by_cases hc : rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
  · rw [ite_eq_left hc] at h; exact absurd h (by decide)
  · rw [ite_eq_right hc] at h; exact bv32_setWidth64_eq_zero h

private theorem freeAb_rtDestroy_a {slabPtr ab : BitVec 64} {abCap : Nat}
    {rc : BitVec 32} {d0 d1 m0v m1v m2v m3v m4v m5v m6v m7v : BitVec 64} {m8v m9v : BitVec 32}
    {stX : DecodeSt} {rtsX : Bag} {F_keep R_drop : Mem 64 → Prop} {mX : Mem 64}
    {Q : Post [i64]}
    (habLive : lkDecodeModel.rawLive stX ab 88 abCap)
    (hmX : (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep ⋆ R_drop) mX)
    (hQ : ∀ (leaked : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      (F_keep ⋆ Rh) m' →
      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m') :
    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mF =>
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mF ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mG =>
          Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ())
            mG) mF) mX := by
  have hreg := sep_mono (P' := region ab 88) (fun _ h => lkSfArenaBuf_to_region88 h)
    (by fperm hmX : ((cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0v m1v m2v m3v m4v m5v m6v m7v m8v m9v) ⋆
      (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
       F_keep ⋆ R_drop)) mX)
  refine lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, F_keep ⋆ R_drop, habLive, by fperm hreg,
    fun stF mF _ hmF => ?_⟩
  obtain ⟨leaked, Rl, hmL, hDest⟩ := lkDecodeInv_rt_destroy_frame (F := F_keep ⋆ R_drop) hmF
  exact ⟨leaked, Rl, hmL, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hDest fun () mG ⟨R5, hmG⟩ =>
    hQ leaked mG (R_drop ⋆ R5) (by fperm hmG)⟩

private theorem freeArr_freeAb_rtDestroy_a {slabPtr ab declsPtr : BitVec 64} {abCap : Nat}
    {rc : BitVec 32} {dPtrs : List (BitVec 64)} {declsM : List LkDecl} {tokD : Option Nat}
    {stX : DecodeSt} {exX ex5 : Bag} {F_keep R_drop : Mem 64 → Prop} {mX : Mem 64} {Q : Post [i64]}
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (hdLen : dPtrs.length = declsM.length)
    (hmax : declsM.length ≤ 65536) (habX : lkDecodeModel.rawLive stX ab 88 abCap)
    (hmX : (lkDecodeModel.inv slabPtr stX
        (bagAdd exX (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))) ⋆
      optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep ⋆ R_drop) mX)
    (hQ : ∀ (leaked : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop), (F_keep ⋆ Rh) m' →
      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m') :
    lkCps (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, declsPtr, BitVec.ofNat 64 declsM.length, ()) (fun () mC =>
      lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
        ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
            Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
               then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mX := by
  have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAbNeDecl : ab ≠ declsPtr := by
    by_cases hdp0 : declsPtr = 0#64
    · rw [hdp0]; exact habNe
    · exact sep_disjoint_mem_ne (by fperm hmX :
        (cell64 ab declsPtr ⋆ (optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆
          (lkDecodeModel.inv slabPtr stX _ ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
           FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
             0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep ⋆ R_drop))) mX)
        (fun _ hc => cell64_mem_base_a hc)
        (fun _ hR => sep_mem_of_left hR fun _ hOpt => optRawArray64_mem_base_a hdp0 hOpt)
  refine ⟨hslabNe, by rw [hLenTn]; omega, stX, dPtrs, tokD, bagAdd exX ex5,
    cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep ⋆ R_drop,
    by rw [hLenTn]; exact hdLen,
    by
      have hbag : bagAdd (bagOfNzList dPtrs) (bagAdd exX ex5) =
          bagAdd exX (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) := by
        funext q; dsimp only [bagAdd, bagEmpty]; omega
      rw [hbag]; fperm hmX,
    fun stY exY mY hpY _ hmY => ?_⟩
  exact freeAb_rtDestroy_a (rc := rc) (F_keep := F_keep) (R_drop := R_drop)
    (hpY.2 ab 88 abCap hAbNeDecl habX)
    (by unfold FullWpDecode.sfModeVSpecMem at hmY; unfold lkSfModeVSpecMem; fperm hmY) hQ

private theorem lkDecodeInv_emptyEnv_to_sfEnvLiveCore {rt envRaw : BitVec 64} {st : DecodeSt}
    {bag : Bag} {R : Mem 64 → Prop} {m : Mem 64} (henvNe : envRaw ≠ 0#64)
    (hm : (lkDecodeModel.inv rt st bag ⋆ LkDecodeEnvData.empty.mem st envRaw ⋆ R) m) :
    (SfEnvLiveCore rt st.1 envRaw {} ⋆ R) m := by
  have hE : (LkDecodeEnvData.empty.mem st envRaw ⋆ (lkDecodeModel.inv rt st bag ⋆ R)) m := by
    fperm hm
  have hE' := sep_mono
    (P' := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
    (fun _ he => by
      dsimp only [LkDecodeEnvData.empty, LkDecodeEnvData.mem] at he
      simp only [↓reduceIte] at he; exact he.2.2) hE
  have h1 : (SfZoneCore rt st.1 st.2 ⋆
      lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ R) m := by
    have hZ := sep_mono (P := lkDecodeModel.inv rt st bag) (P' := SfZoneCore rt st.1 st.2)
      (fun _ hi => lkDecodeInv_to_sfZoneCore hi)
      (by fperm hE' : (lkDecodeModel.inv rt st bag ⋆
        (lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64 ⋆ R)) m)
    fperm hZ
  exact sep_mono (fun _ hz => sfZoneEnvCore_to_sfEnvLiveCore hz)
    (sfZoneEnvCore_of_empty henvNe h1)

/-- Exact-capacity specialization of `lkDecodeInv_mheap_malloc`, exposing `tok = allocCap sz.toNat`
(and hence `st1.2 p = some (allocCap sz.toNat)`) directly from `c0MheapMallocSpec`! -/
private theorem lkDecodeInv_mheap_malloc_exact {rt sz : BitVec 64} {st0 : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hpos : 0 < sz.toNat) (hm : (lkDecodeModel.inv rt st0 roots ⋆ R) m)
    (hoom : ∀ st1 m', lkDecodeModel.PreservesRoots st0 st1 roots →
      (lkDecodeModel.inv rt st1 roots ⋆ R) m' → Q (0#64, ()) m')
    (hok : ∀ p st1 m', p ≠ 0#64 → lkDecodeModel.PreservesRoots st0 st1 roots →
      lkDecodeModel.rawLive st1 p sz.toNat (allocCap sz.toNat) →
      st1.2 p = some (allocCap sz.toNat) →
      (∀ q sz' tok', lkDecodeModel.rawLive st0 q sz' tok' → q ≠ p) →
      (lkDecodeModel.inv rt st1 roots ⋆ region p sz.toNat ⋆
        lkDecodeModel.rawSlack p sz.toNat (allocCap sz.toNat) ⋆ R) m' → Q (p, ()) m') :
    c0MheapMallocSpec (rt, sz, ()) m Q (fun _ _ _ _ => False) := by
  let Q1 : Post [i64] := fun (p, ()) m' =>
    (p = 0#64 ∧ Q (0#64, ()) m') ∨
    (p ≠ 0#64 ∧ ∃ st1 tok,
      lkDecodeModel.PreservesRoots st0 st1 roots ∧
      lkDecodeModel.rawLive st1 p sz.toNat tok ∧
      (∀ q sz' tok', lkDecodeModel.rawLive st0 q sz' tok' → q ≠ p) ∧
      (lkDecodeModel.inv rt st1 roots ⋆ region p sz.toNat ⋆
        lkDecodeModel.rawSlack p sz.toNat tok ⋆ R) m')
  have h1 : c0MheapMallocSpec (rt, sz, ()) m Q1 (fun _ _ _ _ => False) :=
    lkDecodeInv_mheap_malloc ⟨hpos, st0, roots, R, hm,
      fun st1 m' hp hm' => Or.inl ⟨rfl, hoom st1 m' hp hm'⟩,
      fun p st1 tok m' hne hp hlv hfr hm' => Or.inr ⟨hne, st1, tok, hp, hlv, hfr, hm'⟩⟩
  rcases h1 with ⟨regs, live, R1, hm1, hcont⟩
  refine ⟨regs, live, R1, hm1, fun p m' hres => ?_⟩
  have hq1 := hcont p m' hres
  rcases hres with ⟨rfl, _, _⟩ | ⟨regs', cap, _, hpNe, _, _, hcapEq, _, _, _, _, hm'⟩
  · rcases hq1 with ⟨_, hq⟩ | ⟨h0, _⟩; exact hq; exact absurd rfl h0
  · rcases hq1 with ⟨h0, _⟩ | ⟨_, st1, tok, hp1, hlv1, hfr1, hm1'⟩
    · exact absurd h0 hpNe
    · subst hcapEq
      obtain ⟨mI, mRest, hu, hd, ⟨w, _, _, _, hwMem⟩, _⟩ := sep_iff.mp
        (by fperm hm1' : (lkDecodeModel.inv rt st1 roots ⋆
          (region p sz.toNat ⋆ lkDecodeModel.rawSlack p sz.toNat tok ⋆ R)) m')
      have hMh1 : (MultiHeapInv rt w.regs w.live ⋆
          (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
           lkHeapObjsMem st1.1 w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ Eq mRest)) m' := by
        have t : (w.mem ⋆ Eq mRest) m' := sep_iff.mpr ⟨mI, mRest, hu, hd, hwMem, rfl⟩
        dsimp only [LkDecodeZoneData.mem] at t; fperm t
      obtain ⟨_, hT1, _⟩ := sep_tighten_r hMh1
      obtain ⟨_, hT2, _⟩ := sep_tighten_r (by fperm hm' :
        (MultiHeapInv rt regs' (live.insert p (allocCap sz.toNat)) ⋆ _) m')
      have hLvEq := (multiHeapInv_det_split hT1 hT2).2.1
      have hWLive : w.live p = some tok := w.rawInLive p tok hlv1.1
      rw [hLvEq, AllocMap.insert_self] at hWLive
      have hTokEq := Option.some.inj hWLive; subst tok
      exact hok p st1 m' hpNe hp1 hlv1 hlv1.1 hfr1 hm1'

/-- Direct `Func.wpRoInd` adapter from `lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_declOut`
(covering BOTH Plain `mvPtr = 0#64` and Mode-V `mvPtr ≠ 0#64`!) into compiled `sfCanonΓ`. -/
private theorem lkSfArenaNative_wp_of_modeVSpec {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    {args : Tup Val [i64, i64, i64, i64, i64, i64]} {m0 : Mem 64} {Q : Post [i64]}
    (hPre : lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      args m0 Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body args m0 Q (fun _ _ _ _ => False) := by
  let S_declOut := lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
    (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
  have hOutM : SpecMono S_declOut := lkSfCheckDeclHooksSpec_mono (ro := ro)
    c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
      (semL2Plain := semL2Plain) hS modeV ro)
  have hDeclOut := sf3bEnvAt_has_check_decl_hooks_real deps hS modeV ro hL1Le hndRt
  have hStI := sfL2_has_tc_state_init_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
    hfl hsc (Nat.le_refl _)
  have hStD := sfL2_has_tc_state_destroy_ext api (sfCanonΓ1b_of_L1 deps modeV ro hL1Le) hndRt
    hfl hsc (Nat.le_refl _)
  have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hOutM)
  have hMvM := lkSfCheckFileModeVSpec_mono ro lkTcStateInitExtSpec_mono
    lkTcStateDestroyExtSpec_mono hFileM
  have hModeV := sf3b_has_check_file_mode_v_gen deps api hL2Sub modeV ro hL1Le hndRt
    lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI
    lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h) hStD hOutM hDeclOut
  have hRunM := lkSfRunArenaDecodedSpec_mono_p hMvM hFileM
  refine wpRoInd_sf3bAdCode_to_sfAdCodeSpec deps modeV ro ?_
  exact lk_sf_check_arena_native_wp ro _ _
    lkRtInitSpec_mono_d2 lkRtAddRegionSpec_mono_d2 hRunM lkRtDestroySpec_mono_d2
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_init ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_add_region ro hndRt)
      (by decide) (by decide) (by decide) (by decide))
    (sfCanonΓ_has_run_arena_decoded_gen deps api hL2Sub modeV ro hL1Le hndRt
      lkTcStateInitExtSpec_mono (fun _ _ _ _ _ h => h) hStI
      lkTcStateDestroyExtSpec_mono (fun _ _ _ _ _ h => h) hStD hOutM hDeclOut hMvM hModeV)
    (sfCanonΓ_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_rt_destroy ro hndRt)
      (by decide) (by decide) (by decide) (by decide)) _ m0 _ _ hPre

/-! ## 2. Direct Round-3 Joint Decode↔Zone Declaration Loop & Stage-3 Soundness -/

section JointStage3
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
  (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
  {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
  {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
include deps hSP hS hL1Le hndRt hTc

/-- **Round-3 Joint Decode↔Zone Declaration Loop (`lkSfDeclLoopSpec_joint_castB_zone`):**
inducts directly over `ds : List LkDecl` calling `sfDeclStep_joint_castB_zone` at each step over
arbitrarily populated `tcData.mem` (`SfTcStateOwnedZoneMem`) — ZERO `sfTcStateInitMem`,
ZERO `ExtraLivePinSafe`, ZERO `SfDeclStepWfAt`, ZERO `c0MheapFreeCap64Spec`! -/
private theorem lkSfDeclLoopSpec_joint_castB_zone
    {needRoots : Bag} {rt envRaw stRaw declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64)
    (hSafeIn : SfDeclStepTotalSafe
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (fun _ => True) EnvInv TcInv needRoots rt hooks HookInv KeepRawHook)
    {fullPtrs : List (BitVec 64)} (hfit8 : fullPtrs.length * 8 < 2 ^ 64) :
    ∀ (idx : Nat) (remPtrs : List (BitVec 64)) (remDs : List LkDecl)
      (st0 : DecodeSt) (loopEx restRoots hBag : Bag)
      (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (F_rest P_sem : Mem 64 → Prop)
      (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv : LkEnv) (env : Spec.VEnv) (H_sem : LkHeapMap) (m : Mem 64) (K : Post [i32]),
      remPtrs = fullPtrs.drop idx → idx ≤ fullPtrs.length →
      (hlen : remPtrs.length = remDs.length) →
      lkDecodeModel.rawLive st0 stRaw 216 (allocCap 216) →
      (∀ d ∈ remDs, SfSupportedDecl d) →
      SfStreamPolicyOnCastB CanonAxOk budSub bud oc lkenv env remDs →
      WFStd3CastB (fun k => k ≤ 8) budSub bud env oc →
      TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv →
      EnvFreshAligned lkenv env →
      Spec.VEnv.empty.LE env →
      EnvInv st0 envRaw envData → TcInv st0 stRaw envRaw tcData →
      (∀ q, 0 < needRoots q → 0 < restRoots q) →
      (∀ (j : Nat) (hj : j < remDs.length),
        lkDecodeModel.denDecl st0 (remPtrs[j]'(hlen ▸ hj)) (remDs[j]'hj) ∧
        0 < restRoots (remPtrs[j]'(hlen ▸ hj))) →
      SfDeclsLiveIn remPtrs remDs H_sem →
      (lkDecodeModel.inv rt st0
          (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd loopEx restRoots)))) ⋆
        envData.mem st0 envRaw ⋆ tcData.mem st0 stRaw rt 0#64 envRaw ⋆
        HookInv st0 hBag ⋆ array64 declsPtr fullPtrs ⋆ F_rest) m →
      (SfEnvLiveCore rt H_sem envRaw lkenv ⋆ P_sem) m →
      (∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
        (envDataF : LkDecodeEnvData) (tcDataF : LkDecodeTcStateData) (mF : Mem 64),
        LkDecodePreservesOn st0 stF restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
            ∀ mA, (array64 declsPtr fullPtrs ⋆ F_rest) mA → q ∈ mA) →
        (rc = 0#32 → SfStreamSoundCastB8) →
        (lkDecodeModel.inv rt stF
            (bagAdd exF (bagAdd envDataF.bag (bagAdd tcDataF.bag (bagAdd hBagF restRoots)))) ⋆
          envDataF.mem stF envRaw ⋆ tcDataF.mem stF stRaw rt 0#64 envRaw ⋆
          HookInv stF hBagF ⋆ array64 declsPtr fullPtrs ⋆ F_rest) mF →
        K (rc, ()) mF) →
      lkSfDeclLoopSpec
        (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
          (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
        rt 0#64 stRaw declsPtr hooks idx remPtrs m K := by
  have hOutM : SpecMono (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
      (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)) :=
    lkSfCheckDeclHooksSpec_mono (ro := ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
        (semL2Plain := semL2Plain) hS modeV ro)
  intro idx remPtrs
  induction remPtrs generalizing idx with
  | nil =>
    intro remDs st0 loopEx restRoots hBag envData tcData F_rest P_sem budSub bud oc lkenv env
      H_sem m K _ _ _ _ _ _ hWf hTr hAl hLeE _ _ _ _ _ hm _ hK
    dsimp only [lkSfDeclLoopSpec]
    have hbagEq : bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd loopEx restRoots))) =
        bagAdd loopEx (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) := by
        funext q; dsimp only [bagAdd]; omega
    rw [hbagEq] at hm
    exact hK 0#32 st0 loopEx hBag envData tcData m (LkDecodePreservesOn.refl _ _ _)
      (fun _ => ⟨budSub, bud, oc, lkenv, env, hWf, hTr, hAl, hLeE,
        fun hF => wfStd3CastB_consistent_bounded hWf hF⟩) hm
  | cons p ps ih =>
    intro remDs st0 loopEx restRoots hBag envData tcData F_rest P_sem budSub bud oc lkenv env
      H_sem m K hdrop hle hlen hStRaw hAll hPol hWf hTr hAl hLeE hEnv0 hTc0 hNeed hDen
      hLive hm hSem hK
    cases remDs with
    | nil => simp at hlen
    | cons d ds =>
      have hilt : idx < fullPtrs.length := by
        cases Nat.lt_or_ge idx fullPtrs.length with
        | inl h => exact h
        | inr hge => rw [List.drop_eq_nil_of_le hge] at hdrop; cases hdrop
      have hcons := List.drop_eq_getElem_cons hilt
      rw [hcons] at hdrop
      have hpEq : p = fullPtrs[idx]'hilt := (List.cons.inj hdrop).1
      have hpsEq : ps = fullPtrs.drop (idx + 1) := (List.cons.inj hdrop).2
      have hcell := univ_array64_cell_at hilt (Nat.le_of_lt hfit8) (m := m)
        (R := lkDecodeModel.inv rt st0 _ ⋆ envData.mem st0 envRaw ⋆
          tcData.mem st0 stRaw rt 0#64 envRaw ⋆ HookInv st0 hBag ⋆ F_rest) (by fperm hm)
      rw [← hpEq] at hcell
      have hSupD : SfSupportedDecl d := hAll d List.mem_cons_self
      have ⟨hDenD, _⟩ := hDen 0 (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hDenD
      have hRootsAll : ∀ q ∈ p :: ps, 0 < bagAdd loopEx restRoots q := fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        exact bagAdd_pos_right (hDen j (by simpa [hlen] using hj)).2
      have hStep := sfDeclStep_joint_castB_zone deps hSP hS modeV ro hL1Le hndRt hTc
        (DeclPre := fun _ => True) (EnvInv := EnvInv) (TcInv := TcInv) (needRoots := needRoots)
        (HookInv := HookInv) (KeepRawHook := KeepRawHook)
        (F_frame := array64 declsPtr fullPtrs ⋆ F_rest)
        hSafeIn hrtNe henvNe hstNe hStRaw.1 hSupD trivial hEnv0 hTc0
        (fun q hq => bagAdd_pos_right (hNeed q hq)) hDenD hRootsAll hLive
        hWf hTr hAl (hPol.1 hWf hTr hAl) (by fperm hm) hSem
      refine ⟨⟨_, hcell⟩, lkCps_mono hOutM hStep fun ⟨rc, ⟨⟩⟩ m1 ⟨hDec1, hSem1⟩ => ?_⟩
      rcases hDec1 with ⟨st1, ex1, hBag1, envData1, tcData1, hp1, hEnv1, hTc1, hm1⟩
      have hp1R : LkDecodePreservesOn st0 st1 restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
            ∀ mA, (array64 declsPtr fullPtrs ⋆ F_rest) mA → q ∈ mA) :=
        hp1.mono (fun _ hq => bagAdd_pos_right hq) (fun _ h => h)
      have hbag1 : bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag
          (bagAdd hBag1 (bagAdd loopEx restRoots)))) =
          bagAdd (bagAdd ex1 loopEx) (bagAdd envData1.bag
            (bagAdd tcData1.bag (bagAdd hBag1 restRoots))) := by
        funext q; dsimp only [bagAdd]; omega
      dsimp only
      by_cases hrc : rc ≠ 0#32
      · rw [ite_eq_left hrc]
        rw [hbag1] at hm1
        exact hK rc st1 (bagAdd ex1 loopEx) hBag1 envData1 tcData1 m1 hp1R
          (fun h0 => absurd h0 hrc) (by fperm hm1)
      · rw [ite_eq_right hrc]
        have hrc0 : rc = 0#32 := Classical.not_not.mp hrc
        obtain ⟨budSub', bud', oc', lkenv', env', H4, F6, hOutC, hLive4, hSem4⟩ := hSem1 hrc0
        have hStRaw1 : lkDecodeModel.rawLive st1 stRaw 216 (allocCap 216) :=
          hp1R.2 stRaw 216 (allocCap 216) (Or.inr (Or.inl rfl)) hStRaw
        have hbag1b : bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag
            (bagAdd hBag1 (bagAdd loopEx restRoots)))) =
            bagAdd envData1.bag (bagAdd tcData1.bag
              (bagAdd hBag1 (bagAdd (bagAdd ex1 loopEx) restRoots))) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hbag1b] at hm1
        exact ih (idx + 1) ds st1 (bagAdd ex1 loopEx) restRoots hBag1 envData1 tcData1
          F_rest F6 budSub' bud' oc' lkenv' env' H4 m1 K
          hpsEq (by omega) (by simpa using hlen) hStRaw1
          (fun x hx => hAll x (List.mem_cons_of_mem _ hx))
          (hPol.2 budSub' bud' oc' lkenv' env' hOutC)
          hOutC.1 hOutC.2.1 hOutC.2.2.1 (Spec.VEnv.le_trans hLeE hOutC.2.2.2.1)
          hEnv1 hTc1 hNeed
          (fun j hj => by
            have ⟨hdj, hrj⟩ := hDen (j + 1) (Nat.succ_lt_succ hj)
            exact ⟨hp1R.1 _ _ hrj hdj, hrj⟩)
          hLive4 (by fperm hm1) hSem4
          (fun rcF stF exF hBagF envDataF tcDataF mF hpF hSndF hmF =>
            hK rcF stF exF hBagF envDataF tcDataF mF (hp1R.trans hpF) hSndF hmF)

/-- **Round-3 Joint `lkSfCheckDeclsHooksSpec` Soundness (Empty Initial `LkEnv`):**
allocates `stRaw` via `lkDecodeInv_mheap_malloc_exact` (`tok = allocCap 216`), initializes
`LkTcState`, builds initial `SfEnvLiveCore rt st2.1 envRaw {}` + `SfDeclsLiveIn dPtrs ds st2.1`,
runs `lkSfDeclLoopSpec_joint_castB_zone`, and tears down arbitrary mutated `tcData3`! -/
private theorem lkSfCheckDeclsHooksSpec_joint_castB_zone
    {needRoots : Bag} {rt envRaw declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots hBag : Bag}
    {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hEnvInit : ∀ st, EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw nm : BitVec 64), stRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hSafeIn : SfDeclStepTotalSafe
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (fun _ => True) EnvInv TcInv needRoots rt hooks HookInv KeepRawHook)
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0
        (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots)) ⋆
      LkDecodeEnvData.empty.mem st0 envRaw ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
      (envDataF : LkDecodeEnvData) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (rc = 0#32 → SfStreamSoundCastB8) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd envDataF.bag (bagAdd hBagF restRoots))) ⋆
        envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF →
      Q (rc, ()) mF) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      lkTcStateDestroyExtSpec
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (rt, 0#64, envRaw, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False) := by
  let envData := LkDecodeEnvData.empty
  have hdsToNat : (BitVec.ofNat 64 ds.length).toNat = ds.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfit8 : dPtrs.length * 8 < 2 ^ 64 := by omega
  have hNotNullDecl : ¬ (BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64) := by
    rintro ⟨hne, rfl⟩
    have hpos : 0 < dPtrs.length := by
      by_cases hz : ds.length = 0
      · rw [hz] at hne; exact absurd rfl hne
      · omega
    obtain ⟨_, _, hdpNe, _, _⟩ := optRawArray64_unpack_pos hpos (by fperm hm0 :
      (optRawArray64 lkDecodeModel st0 0#64 dPtrs tokD ⋆
        (lkDecodeModel.inv rt st0 (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
         envData.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ F_outer)) m0)
    exact hdpNe rfl
  obtain ⟨Popt, hmArr0, hPackOpt⟩ := optRawArray64_to_array64 (by fperm hm0 :
    (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
      (lkDecodeModel.inv rt st0 (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
       envData.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ F_outer)) m0)
  have hOptMem : ∀ mA, (array64 declsPtr dPtrs ⋆ (Popt ⋆ F_outer)) mA →
      ∀ q, ((declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) → q ∈ mA := by
    intro mA hmA q hq
    rcases hq with ⟨hdpNe, rfl⟩ | hqO
    · have hpos : 0 < dPtrs.length := by
        cases hdp : dPtrs with
        | nil =>
          exfalso
          have h0 : (optRawArray64 lkDecodeModel st0 q [] tokD ⋆
              (lkDecodeModel.inv rt st0 (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
               envData.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ F_outer)) m0 :=
            hdp ▸ (by fperm hm0)
          unfold optRawArray64 at h0; simp only [List.length_nil, ↓reduceIte] at h0
          obtain ⟨_, _, _, _, ⟨heq0, _⟩, _⟩ := sep_iff.mp h0
          exact hdpNe heq0
        | cons _ _ => simp
      exact sep_mem_of_left hmA fun _ ha => array64_mem_base hpos ha
    · exact sep_mem_of_left (by fperm hmA : (F_outer ⋆ (array64 declsPtr dPtrs ⋆ Popt)) mA) hqO
  have hRetOpt : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
      (envDataF : LkDecodeEnvData) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (rc = 0#32 → SfStreamSoundCastB8) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd envDataF.bag (bagAdd hBagF restRoots))) ⋆
        envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mF →
      Q (rc, ()) mF := by
    intro rc stF exF hBagF envDataF mF hpF hSndF hmF
    have hmOpt := hPackOpt stF dPtrs
      (lkDecodeModel.inv rt stF _ ⋆ envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆ F_outer) mF
      rfl (fun t hlv => hpF.2 declsPtr (dPtrs.length * 8) t
        (Or.inr (Or.inr (Or.inl ⟨hlv.2.1, rfl⟩))) hlv) (by fperm hmF)
    exact hQ rc stF exF hBagF envDataF mF hpF hSndF (by fperm hmOpt)
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, henvNe⟩)]
  obtain ⟨R0, hup0⟩ := envData.upEnv_zero (by fperm hm0 : (envData.mem st0 envRaw ⋆ _) m0)
  refine ⟨0#64, R0, hup0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64), ite_eq_right hNotNullDecl]
  let tokS : Nat := allocCap 216
  refine lkDecodeInv_mheap_malloc_exact (sz := 216#64) (by decide) (by fperm hmArr0)
    (fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mH, hmO1, hH0⟩ := sep_tighten_l_a (by fperm hmO : (HookInv st0 hBag ⋆ _) mO)
      have hH' := hHookLoc hH0 (LkDecodePreservesOn.of_preservesRoots
        (hpO.mono fun _ hq => bagAdd_pos_right hq))
      have hmOE := envData.preserve (fun sz tk _ hl => hpO.2 _ sz tk hl)
        (by fperm hmO1 : (envData.mem st0 envRaw ⋆ _) mO)
      have hmO2 : (lkDecodeModel.inv rt stO (bagAdd bagEmpty (bagAdd envData.bag (bagAdd hBag
          restRoots))) ⋆ envData.mem stO envRaw ⋆ HookInv stO hBag ⋆ array64 declsPtr dPtrs ⋆
          Popt ⋆ F_outer) mO := by
        rw [bagAdd_empty_left]
        have t := sep_mono (P := Eq mH) (P' := HookInv stO hBag) (fun _ h => h ▸ hH')
          (by fperm hmOE)
        fperm t
      exact hRetOpt 15#32 stO bagEmpty hBag envData mO
        (LkDecodePreservesOn.of_preservesRoots
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (fun h0 => absurd h0 (by decide)) hmO2)
    (fun stRaw st1 m1 hstNe hp1 hStLive hStRaw1 hStFresh hm1 => ?_)
  dsimp only; rw [ite_eq_right hstNe]
  rw [show (216#64 : BitVec 64).toNat = 216 from rfl] at hStLive hStRaw1 hm1
  have h1Env := envData.preserve (fun sz tk _ hl => hp1.2 _ sz tk hl)
    (by fperm hm1 : (envData.mem st0 envRaw ⋆ _) m1)
  obtain ⟨mH1, h1H, hH1⟩ := sep_tighten_l_a (by fperm h1Env : (HookInv st0 hBag ⋆ _) m1)
  have hH1' := hHookLoc hH1 (LkDecodePreservesOn.of_preservesRoots
    (hp1.mono fun _ hq => bagAdd_pos_right hq))
  have hm1' : (lkDecodeModel.inv rt st1 (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
      region stRaw 216 ⋆ (envData.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
        lkDecodeModel.rawSlack stRaw 216 tokS ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) m1 := by
    have t := sep_mono (P := Eq mH1) (P' := HookInv st1 hBag) (fun _ h => h ▸ hH1') (by fperm h1H)
    fperm t
  obtain ⟨Fver, hVerEq⟩ := envData.ver_eq (st := st1) (envRaw := envRaw)
  have hEnvVer : (envData.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
      lkDecodeModel.rawSlack stRaw 216 tokS ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) =
      (cell64 (envRaw + 40#64) envData.ver ⋆ (Fver ⋆ HookInv st1 hBag ⋆
        lkDecodeModel.rawSlack stRaw 216 tokS ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) := by
    rw [hVerEq]; funext x; apply propext; constructor <;> intro hx <;> fperm hx
  have hFreeSt : ∀ (rc : BitVec 32) (stT : DecodeSt) (exT hBagT : Bag)
      (envDataT : LkDecodeEnvData) (mT : Mem 64),
      LkDecodePreservesOn st1 stT restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (rc = 0#32 → SfStreamSoundCastB8) →
      (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
        region stRaw 216 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
        envDataT.mem stT envRaw ⋆ HookInv stT hBagT ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mT →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mF => Q (rc, ()) mF) mT := by
    intro rc stT exT hBagT envDataT mT hpT hSndT hmT
    have hStLiveT := hpT.2 stRaw 216 tokS (Or.inr (Or.inl rfl)) hStLive
    obtain ⟨mHT, hmTH, hHT⟩ := sep_tighten_l_a (by fperm hmT : (HookInv stT hBagT ⋆ _) mT)
    have hStNeEnv : envDataT.es ≠ 0#64 → envDataT.es ≠ stRaw := fun hes => by
      symm
      exact sep_disjoint_mem_ne (by fperm hmT :
          (region stRaw 216 ⋆ (envDataT.mem stT envRaw ⋆
            (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
             lkDecodeModel.rawSlack stRaw 216 tokS ⋆ HookInv stT hBagT ⋆
             array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer))) mT)
        (fun _ hr => region_mem_base (by decide) hr)
        (fun _ hR => sep_mem_of_left hR fun _ hE => lkDecodeEnvData_es_mem_a hes hE)
    have hStNeH : ∀ q, q ∈ mHT → q ≠ stRaw := fun q hq =>
      sep_reg_ne_eq_a (n := 216) (by decide) hq
        (by fperm hmTH : ((region stRaw 216 ⋆ Eq mHT) ⋆
          (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
           lkDecodeModel.rawSlack stRaw 216 tokS ⋆ envDataT.mem stT envRaw ⋆
           array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mT)
    refine lkDecodeInv_mheap_free ⟨stT, bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots)),
      216, tokS, envDataT.mem stT envRaw ⋆ Eq mHT ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer,
      hStLiveT, by fperm hmTH, fun stF mF hpF hmF => ?_⟩
    have hmFE := envDataT.preserve (fun sz tk hes hl => hpF.2 _ sz tk (hStNeEnv hes) hl)
      (by fperm hmF : (envDataT.mem stT envRaw ⋆ _) mF)
    have hHT' := hHookLoc hHT
      ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd,
       fun q sz tk hqm hl => hpF.2 q sz tk (hStNeH q hqm) hl⟩
    have hmF' : (lkDecodeModel.inv rt stF
          (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
        envDataT.mem stF envRaw ⋆ HookInv stF hBagT ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mF := by
      have t := sep_mono (P := Eq mHT) (P' := HookInv stF hBagT) (fun _ h => h ▸ hHT')
        (by fperm hmFE)
      fperm t
    have hp01 : LkDecodePreservesOn st0 st1 restRoots (fun _ => True) :=
      LkDecodePreservesOn.of_preservesRoots
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
    have hpAll : LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
      refine ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
          (hpT.1 q v hq (hp01.1 q v hq hd)), fun q sz tk hk hl => ?_⟩
      have hneSt : q ≠ stRaw := hStFresh q sz tk hl
      have hk' : q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO := by
        rcases hk with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      exact hpF.2 q sz tk hneSt (hpT.2 q sz tk hk' (hp1.2 q sz tk hl))
    exact hRetOpt rc stF exT hBagT envDataT mF hpAll hSndT hmF'
  refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := envData.ver)
    (roots := bagAdd envData.bag (bagAdd hBag restRoots)) (Or.inr ⟨_, hEnvVer⟩) hm1'
    (fun stO exO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mHO, hmOH, hHO⟩ := sep_tighten_l_a (by fperm hmO : (HookInv st1 hBag ⋆ _) mO)
      have hHO' := hHookLoc hHO (LkDecodePreservesOn.of_preservesRoots
        (hpO.mono fun _ hq => bagAdd_pos_right hq))
      have hmOE := envData.preserve (fun sz tk _ hl => hpO.2 _ sz tk hl)
        (by fperm hmOH : (envData.mem st1 envRaw ⋆ _) mO)
      have hmO2 : (lkDecodeModel.inv rt stO
            (bagAdd exO (bagAdd envData.bag (bagAdd hBag restRoots))) ⋆
          region stRaw 216 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
          envData.mem stO envRaw ⋆ HookInv stO hBag ⋆
          array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mO := by
        have t := sep_mono (P := Eq mHO) (P' := HookInv stO hBag) (fun _ h => h ▸ hHO')
          (by fperm hmOE)
        fperm t
      exact hFreeSt 15#32 stO exO hBag envData mO
        (LkDecodePreservesOn.of_preservesRoots
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)))
        (fun h0 => absurd h0 (by decide)) hmO2)
    (fun nm st2 m2 hp2 hNmDen hm2 => by
      dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      refine ⟨dPtrs, hdLen.trans hdsToNat.symm, by rw [hdsToNat]; omega, ?_⟩
      let tc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)
      have hTc0Bag : bagAdd (bagSingle nm) (bagAdd envData.bag (bagAdd hBag restRoots)) =
          bagAdd envData.bag (bagAdd tc0.bag (bagAdd hBag (bagAdd bagEmpty restRoots))) := by
        rw [LkDecodeTcStateData.init_bag, bagAdd_empty_left]
        funext q; dsimp only [bagAdd]; omega
      rw [hTc0Bag] at hm2
      have hm2Tc := sep_mono (P := lkTcStateMem stRaw rt 0#64 envRaw nm 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag envRaw envData.ver))
        (fun _ h => LkDecodeTcStateData.init_mem st2 h) (by fperm hm2)
      obtain ⟨mH2, hm2H, hH2⟩ := sep_tighten_l_a (by fperm hm2Tc : (HookInv st1 hBag ⋆ _) m2)
      have hH2' := hHookLoc hH2 (LkDecodePreservesOn.of_preservesRoots
        (hp2.mono fun _ hq => bagAdd_pos_right hq))
      have hm2E := envData.preserve (fun sz tk _ hl => hp2.2 _ sz tk hl)
        (by fperm hm2H : (envData.mem st1 envRaw ⋆ _) m2)
      have hmLoop0 : (lkDecodeModel.inv rt st2
            (bagAdd envData.bag (bagAdd tc0.bag (bagAdd hBag (bagAdd bagEmpty restRoots)))) ⋆
          envData.mem st2 envRaw ⋆ tc0.mem st2 stRaw rt 0#64 envRaw ⋆
          HookInv st2 hBag ⋆ array64 declsPtr dPtrs ⋆
          (lkDecodeModel.rawSlack stRaw 216 tokS ⋆ Popt ⋆ F_outer)) m2 := by
        have t := sep_mono (P := Eq mH2) (P' := HookInv st2 hBag) (fun _ h => h ▸ hH2')
          (by fperm hm2E)
        fperm t
      have hp02 : lkDecodeModel.PreservesRoots st0 st2 restRoots :=
        (hp1.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq)).trans
          (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hStRaw2 : lkDecodeModel.rawLive st2 stRaw 216 (allocCap 216) :=
        hp2.2 stRaw 216 tokS hStLive
      have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
      have hLive0 : SfDeclsLiveIn dPtrs ds st2.1 := by
        refine ⟨hdLen, fun j p d hpj hdj => ?_⟩
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hdj
        obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hpj
        have ⟨hd0, hr0⟩ := hDen j hj
        exact (hp02.1 _ _ hr0 hd0).2
      have hSem0 : (SfEnvLiveCore rt st2.1 envRaw {} ⋆
          (tc0.mem st2 stRaw rt 0#64 envRaw ⋆ HookInv st2 hBag ⋆ array64 declsPtr dPtrs ⋆
           (lkDecodeModel.rawSlack stRaw 216 tokS ⋆ Popt ⋆ F_outer))) m2 :=
        lkDecodeInv_emptyEnv_to_sfEnvLiveCore henvNe (by fperm hmLoop0)
      refine lkSfDeclLoopSpec_joint_castB_zone deps hSP hS modeV ro hL1Le hndRt hTc
        hrtNe henvNe hstNe hSafeIn hfit8
        0 dPtrs ds st2 bagEmpty restRoots hBag envData tc0
        (lkDecodeModel.rawSlack stRaw 216 tokS ⋆ Popt ⋆ F_outer) _
        VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty st2.1 m2 _
        (by simp) (Nat.zero_le _) hdLen hStRaw2 hAll hPol hTr0.wf_cast hTr0
        envFreshAligned_empty (Spec.VEnv.le_refl _) (hEnvInit st2)
        (hTcInit st2 stRaw nm hstNe hNmDen)
        hNeed (fun j hj => let ⟨hdj, hrj⟩ := hDen j hj; ⟨hp02.1 _ _ hrj hdj, hrj⟩)
        hLive0 hmLoop0 hSem0 fun rc st3 ex3 hBag3 envData3 tcData3 m3 hp3 hSnd3 hm3 => ?_
      obtain ⟨mH3, hm3H, hH3⟩ := sep_tighten_l_a (by fperm hm3 : (HookInv st3 hBag3 ⋆ _) m3)
      have hbag3 : bagAdd ex3 (bagAdd envData3.bag (bagAdd tcData3.bag (bagAdd hBag3 restRoots))) =
          bagAdd tcData3.bag (bagAdd ex3 (bagAdd envData3.bag (bagAdd hBag3 restRoots))) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag3] at hm3H
      let Ftc := envData3.mem st3 envRaw ⋆ Eq mH3 ⋆
        lkDecodeModel.rawSlack stRaw 216 tokS ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer
      refine lkTcStateDestroyExt_decode_any (st0 := st3)
        (rest := bagAdd ex3 (bagAdd envData3.bag (bagAdd hBag3 restRoots))) (F := Ftc)
        (by dsimp only [Ftc]; fperm hm3H) fun st4 ex4 m4 hp4 hm4 => ?_
      have hEnv3In : envData3.es ≠ 0#64 → ∀ mX, Ftc mX → envData3.es ∈ mX := fun hes mX hmX =>
        sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
          (envData3.mem st3 envRaw ⋆ (Eq mH3 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
            array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX)
          (fun _ hE => lkDecodeEnvData_es_mem_a hes hE)
      have hm4E := envData3.preserve (fun sz tk hes hl =>
          hp4.2 envData3.es sz tk (Or.inr (hEnv3In hes)) hl)
        (by dsimp only [Ftc] at hm4; fperm hm4 : (envData3.mem st3 envRaw ⋆ _) m4)
      have hH3' := hHookLoc hH3
        ⟨fun q v hq hd => hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd,
         fun q sz tk hqm hl =>
           hp4.2 q sz tk (Or.inr fun mX hmX =>
             sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
               (Eq mH3 ⋆ (envData3.mem st3 envRaw ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
                 array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX)
               fun _ heq => heq ▸ hqm) hl⟩
      have hm4' : (lkDecodeModel.inv rt st4 (bagAdd (bagAdd ex4 ex3)
            (bagAdd envData3.bag (bagAdd hBag3 restRoots))) ⋆
          region stRaw 216 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
          envData3.mem st4 envRaw ⋆ HookInv st4 hBag3 ⋆
          array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) m4 := by
        rw [← bagAdd_assoc] at hm4E
        have t := sep_mono (P := Eq mH3) (P' := HookInv st4 hBag3) (fun _ h => h ▸ hH3')
          (by fperm hm4E)
        fperm t
      have hp14 : LkDecodePreservesOn st1 st4 restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
            (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
        have hp12' : LkDecodePreservesOn st1 st2 restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
              (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) :=
          LkDecodePreservesOn.of_preservesRoots
            (hp2.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
        have hp23' : LkDecodePreservesOn st2 st3 restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
              (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) :=
          hp3.mono (fun _ h => h) fun q hq => by
            rcases hq with hE | hS | hH | hD | hO
            · exact Or.inl hE
            · exact Or.inr (Or.inl hS)
            · exact Or.inr (Or.inr (Or.inl hH))
            · exact Or.inr (Or.inr (Or.inr fun mA hmA =>
                sep_mem_of_left (by fperm hmA :
                  ((array64 declsPtr dPtrs ⋆ (Popt ⋆ F_outer)) ⋆
                    lkDecodeModel.rawSlack stRaw 216 tokS) mA)
                  (fun mY hmY => hOptMem mY hmY q (Or.inl hD))))
            · exact Or.inr (Or.inr (Or.inr fun mA hmA =>
                sep_mem_of_left (by fperm hmA :
                  ((array64 declsPtr dPtrs ⋆ (Popt ⋆ F_outer)) ⋆
                    lkDecodeModel.rawSlack stRaw 216 tokS) mA)
                  (fun mY hmY => hOptMem mY hmY q (Or.inr hO))))
        have hp34' : LkDecodePreservesOn st3 st4 restRoots
            (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
              (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) :=
          hp4.mono (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))
            fun q hq => by
              rcases hq with hEq | hSt | hH | hD | hO
              · subst hEq
                exact Or.inr fun mX hmX =>
                  sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                    (envData3.mem st3 q ⋆ (Eq mH3 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
                      array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX)
                    (fun _ hE => lkDecodeEnvData_env_mem_a hE)
              · exact Or.inl hSt
              · exact Or.inr fun mX hmX =>
                  sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                    (Eq mH3 ⋆ (envData3.mem st3 envRaw ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
                      array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX)
                    fun _ heq => heq ▸ hHookMem st3 hBag3 mH3 q hH3 hH
              · exact Or.inr fun mX hmX =>
                  sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                    ((array64 declsPtr dPtrs ⋆ (Popt ⋆ F_outer)) ⋆
                      (envData3.mem st3 envRaw ⋆ Eq mH3 ⋆
                        lkDecodeModel.rawSlack stRaw 216 tokS)) mX)
                    (fun mY hmY => hOptMem mY hmY q (Or.inl hD))
              · exact Or.inr fun mX hmX =>
                  sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                    ((array64 declsPtr dPtrs ⋆ (Popt ⋆ F_outer)) ⋆
                      (envData3.mem st3 envRaw ⋆ Eq mH3 ⋆
                        lkDecodeModel.rawSlack stRaw 216 tokS)) mX)
                    (fun mY hmY => hOptMem mY hmY q (Or.inr hO))
        exact hp12'.trans (hp23'.trans hp34')
      exact hFreeSt rc st4 (bagAdd ex4 ex3) hBag3 envData3 m4 hp14 hSnd3 hm4')

/-- **Round-3 Joint `lkSfCheckFileFromEmptySpec` Soundness.** -/
private theorem lkSfCheckFileFromEmptySpec_joint_castB_zone
    {needRoots : Bag} {rt declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots hBag : Bag}
    {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hSafeIn : SfDeclStepTotalSafe
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (fun _ => True) EnvInv TcInv needRoots rt hooks HookInv KeepRawHook)
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 (bagAdd hBag restRoots) ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, F_outer mO → q ∈ mO) →
      (rc = 0#32 → SfStreamSoundCastB8) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd hBagF restRoots)) ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF →
      Q (rc, ()) mF) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec
        (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
          (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)))
      (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps]
  rw [ite_eq_right hrtNe]
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, bagAdd hBag restRoots,
    HookInv st0 hBag ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer,
    by fperm hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mHO, hmOH, hHO⟩ := sep_tighten_l_a (by fperm hmO : (HookInv st0 hBag ⋆ _) mO)
      have hHO' := hHookLoc hHO (LkDecodePreservesOn.of_preservesRoots hpO)
      have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
        (by fperm hmOH : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) mO)
      have hmO2 : (lkDecodeModel.inv rt stO (bagAdd bagEmpty (bagAdd hBag restRoots)) ⋆
          HookInv stO hBag ⋆ optRawArray64 lkDecodeModel stO declsPtr dPtrs tokD ⋆ F_outer) mO := by
        rw [bagAdd_empty_left]
        have t := sep_mono (P := Eq mHO) (P' := HookInv stO hBag) (fun _ h => h ▸ hHO')
          (by fperm hmOOpt)
        fperm t
      exact hQ 15#32 stO bagEmpty hBag mO
        (LkDecodePreservesOn.of_preservesRoots (hpO.mono fun _ hq => bagAdd_pos_right hq))
        (fun h0 => absurd h0 (by decide)) hmO2,
    fun envRaw st1 tokE m1 henvNe hp1 hEnvLive hEnvFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right henvNe]
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hEnvLive hm1
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hm1E⟩ :=
    region64_to_env_a (env := envRaw) (m := m1) (by fperm hm1)
  refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, _, by fperm hm1E, fun m2 hm2 => ?_⟩
  have hm2Env := sep_mono
    (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
    (fun _ h => LkDecodeEnvData.empty_mem st1 h) hm2
  obtain ⟨mH1, hm2H, hH1⟩ := sep_tighten_l_a (by fperm hm2Env : (HookInv st0 hBag ⋆ _) m2)
  have hH1' := hHookLoc hH1 (LkDecodePreservesOn.of_preservesRoots hp1)
  have hm2Opt := optRawArray64_preserve (fun t hl => hp1.2 _ _ t hl)
    (by fperm hm2H : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) m2)
  have hm2' : (lkDecodeModel.inv rt st1 (bagAdd LkDecodeEnvData.empty.bag (bagAdd hBag restRoots))
      ⋆ LkDecodeEnvData.empty.mem st1 envRaw ⋆ HookInv st1 hBag ⋆
      optRawArray64 lkDecodeModel st1 declsPtr dPtrs tokD ⋆
      (lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) m2 := by
    have hbag0 : LkDecodeEnvData.empty.bag = bagEmpty := rfl
    rw [hbag0, bagAdd_empty_left]
    have t := sep_mono (P := Eq mH1) (P' := HookInv st1 hBag) (fun _ h => h ▸ hH1')
      (by fperm hm2Opt)
    fperm t
  refine lkSfCheckDeclsHooksSpec_joint_castB_zone deps hSP hS modeV ro hL1Le hndRt hTc
    (EnvInv := EnvInv) (TcInv := TcInv) (needRoots := needRoots)
    (HookInv := HookInv) (KeepRawHook := KeepRawHook)
    hHookLoc hHookMem hrtNe henvNe
    (fun st => hEnvInit st envRaw henvNe)
    (fun st stRaw nm hstNe hNmDen => hTcInit st stRaw envRaw nm hstNe henvNe hNmDen)
    hNeed hSafeIn hdLen hmax hAll hPol
    (fun i hi => let ⟨hdi, hri⟩ := hDen i hi; ⟨hp1.1 _ _ (bagAdd_pos_right hri) hdi, hri⟩)
    hm2' fun rc st2 ex2 hBag2 envData2 m3 hp2 hSnd2 hm3 => ?_
  obtain ⟨mH2, hm3H, hH2⟩ := sep_tighten_l_a (by fperm hm3 : (HookInv st2 hBag2 ⋆ _) m3)
  have hbag2 : bagAdd ex2 (bagAdd envData2.bag (bagAdd hBag2 restRoots)) =
      bagAdd envData2.bag (bagAdd ex2 (bagAdd hBag2 restRoots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag2] at hm3H
  let Fenv := Eq mH2 ⋆ optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
    lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer
  have hDeclInFenv : declsPtr ≠ 0#64 → ∀ mX, Fenv mX → declsPtr ∈ mX := fun hdpNe mX hmX =>
    sep_mem_of_left (by dsimp only [Fenv] at hmX; fperm hmX :
      (optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
        (Eq mH2 ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) mX)
      (fun _ hOpt => optRawArray64_mem_base_a hdpNe hOpt)
  refine lkEnvDestroyExt_decode_any (st0 := st2) (rest := bagAdd ex2 (bagAdd hBag2 restRoots))
    (F := Fenv) (by dsimp only [Fenv]; fperm hm3H) fun st3 ex3 m4 hp3 hm4 => ?_
  have hEnvLive3 : lkDecodeModel.rawLive st3 envRaw 64 tokE :=
    hp3.2 envRaw 64 tokE (Or.inl rfl) (hp2.2 envRaw 64 tokE (Or.inl rfl) hEnvLive)
  have hH2' := hHookLoc hH2
    ⟨fun q v hq hd => hp3.1 q v (bagAdd_pos_right hq) hd,
     fun q sz tk hqm hl =>
       hp3.2 q sz tk (Or.inr fun mX hmX =>
         sep_mem_of_left (by dsimp only [Fenv] at hmX; fperm hmX :
           (Eq mH2 ⋆ (optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
             lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) mX)
           fun _ heq => heq ▸ hqm) hl⟩
  have hm4Opt := optRawArray64_preserve
    (fun t hl => hp3.2 declsPtr (dPtrs.length * 8) t (Or.inr (hDeclInFenv hl.2.1)) hl)
    (by dsimp only [Fenv] at hm4; fperm hm4 :
      (optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆ _) m4)
  have hEnvNeH : ∀ q, q ∈ mH2 → q ≠ envRaw := fun q hq =>
    sep_reg_ne_eq_a (n := 64) (by decide) hq
      (by dsimp only [Fenv] at hm4; fperm hm4 : ((region envRaw 64 ⋆ Eq mH2) ⋆
        (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd ex2 (bagAdd hBag2 restRoots))) ⋆
         optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
         lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) m4)
  have hEnvNeDecl : declsPtr ≠ 0#64 → declsPtr ≠ envRaw := fun hdpNe =>
    sep_reg_ne_opt_a (n := 64) (by decide) hdpNe
      (by fperm hm4Opt : ((region envRaw 64 ⋆
        optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD) ⋆
        (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd ex2 (bagAdd hBag2 restRoots))) ⋆
         Eq mH2 ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) m4)
  refine lkDecodeInv_mheap_free ⟨st3, bagAdd (bagAdd ex3 ex2) (bagAdd hBag2 restRoots), 64, tokE,
    Eq mH2 ⋆ optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆ F_outer, hEnvLive3,
    by rw [← bagAdd_assoc] at hm4Opt; fperm hm4Opt, fun st4 m5 hp4 hm5 => ?_⟩
  have hH2'' := hHookLoc hH2'
    ⟨fun q v hq hd => hp4.1 q v (bagAdd_pos_right hq) hd,
     fun q sz tk hqm hl => hp4.2 q sz tk (hEnvNeH q hqm) hl⟩
  have hm5Opt := optRawArray64_preserve
    (fun t hl => hp4.2 declsPtr (dPtrs.length * 8) t (hEnvNeDecl hl.2.1) hl)
    (by fperm hm5 : (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆ _) m5)
  have hm5' : (lkDecodeModel.inv rt st4 (bagAdd (bagAdd ex3 ex2) (bagAdd hBag2 restRoots)) ⋆
      HookInv st4 hBag2 ⋆ optRawArray64 lkDecodeModel st4 declsPtr dPtrs tokD ⋆ F_outer) m5 := by
    have t := sep_mono (P := Eq mH2) (P' := HookInv st4 hBag2) (fun _ h => h ▸ hH2'')
      (by fperm hm5Opt)
    fperm t
  have hpAll : LkDecodePreservesOn st0 st4 restRoots
      (fun q => KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
    refine ⟨fun q v hq hd =>
      hp4.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
        (hp3.1 q v (bagAdd_pos_right (bagAdd_pos_right hq))
          (hp2.1 q v hq (hp1.1 q v (bagAdd_pos_right hq) hd))),
      fun q sz tk hk hl => ?_⟩
    have hneE : q ≠ envRaw := hEnvFresh q sz tk hl
    have hk2 : q = envRaw ∨ KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
        ∀ mO, (lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer) mO → q ∈ mO := by
      rcases hk with hH | hD | hO
      · exact Or.inr (Or.inl hH)
      · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inr (Or.inr (Or.inr fun _ hmO => sep_mem_of_left (by fperm hmO) hO))
    have hk3 : q = envRaw ∨ ∀ mX, Fenv mX → q ∈ mX := by
      rcases hk with hH | ⟨hdpNe, rfl⟩ | hO
      · exact Or.inr fun mX hmX =>
          sep_mem_of_left (by dsimp only [Fenv] at hmX; fperm hmX :
            (Eq mH2 ⋆ (optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
              lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) mX)
            fun _ heq => heq ▸ hHookMem st2 hBag2 mH2 q hH2 hH
      · exact Or.inr (hDeclInFenv hdpNe)
      · exact Or.inr fun mX hmX =>
          sep_mem_of_left (by dsimp only [Fenv] at hmX; fperm hmX :
            (F_outer ⋆ (Eq mH2 ⋆ optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
              lkDecodeModel.rawSlack envRaw 64 tokE)) mX) hO
    exact hp4.2 q sz tk hneE (hp3.2 q sz tk hk3 (hp2.2 q sz tk hk2 (hp1.2 q sz tk hl)))
  exact hQ rc st4 (bagAdd ex3 ex2) hBag2 m5 hpAll hSnd2 hm5'

/-- **Round-3 Joint `lkSfCheckFileModeVSpec` Soundness.** -/
private theorem lkSfCheckFileModeVSpec_joint_castB_zone
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt declsPtr mvPtr outHits pCb pExec rsl ev roH pm cw cs pins np : BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots : Bag} {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hrtNe : rt ≠ 0#64) (hmvNe : mvPtr ≠ 0#64)
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal rt blk MvTcInv)
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256) (hpinsNe : pins ≠ 0#64)
    (hpesLen : pes.length = np.toNat)
    (hMvDen : ModeVBlobDen lkDecodeModel st0 rsl ev roH pm cw cs pes mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots)
    (hSafeIn : ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfDeclStepTotalSafe
        (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
        (fun _ => True) EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
        rt (blk + 400#64)
        (lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
        (fun q => q = blk ∨ q = pins))
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty ds)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 restRoots ⋆
      FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
      univPinArrayMem pins pes ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (hits : BitVec 64) (stF : DecodeSt) (exF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (rc = 0#32 → SfStreamSoundCastB8) →
      (lkDecodeModel.inv rt stF (bagAdd exF restRoots) ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer) mF →
      Q (rc, ()) mF) :
    lkSfCheckFileModeVSpec ro c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          lkTcStateDestroyExtSpec
          (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
            (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileModeVSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hmvNe⟩)]
  refine ⟨1#32, _, by unfold FullWpDecode.sfModeVSpecMem at hm0; fperm hm0, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let Rmv := FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
    univPinArrayMem pins pes ⋆
    optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
    (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, restRoots, Rmv, by dsimp only [Rmv]; fperm hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
        (by dsimp only [Rmv] at hmO; fperm hmO :
          (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) mO)
      exact hQ 15#32 0#64 stO bagEmpty mO (LkDecodePreservesOn.of_preservesRoots hpO)
        (fun h0 => absurd h0 (by decide)) (by rw [bagAdd_empty_left]; fperm hmOOpt),
    fun blk st1 tokB m1 hblkNe hp1 hBlkLive hBlkFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hblkNe]
  rw [show (448#64 : BitVec 64).toNat = 448 from rfl] at hBlkLive hm1
  have hm1Opt := optRawArray64_preserve (fun t hl => hp1.2 _ _ t hl)
    (by dsimp only [Rmv] at hm1; fperm hm1 :
      (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) m1)
  have hm1sp : (lkDecodeModel.inv rt st1 restRoots ⋆ region blk 216 ⋆
      (region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
       lkDecodeModel.rawSlack blk 448 tokB ⋆
       FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
       univPinArrayMem pins pes ⋆
       optRawArray64 lkDecodeModel st1 declsPtr dPtrs tokD ⋆
       (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer)) m1 := by
    have s1 := sf_region_split (a := blk) (n₁ := 216) (n₂ := 232) (by decide)
      (by fperm hm1Opt : (region blk 448 ⋆ _) m1)
    have s2 := sf_region_split (a := blk + 216#64) (n₁ := 184) (n₂ := 48) (by decide)
      (by fperm s1)
    simp only [BitVec.add_assoc] at s2; fperm s2
  have hFreeBlk : ∀ (rc32 : BitVec 32) (hits0 : BitVec 64)
      (stT : DecodeSt) (exT : Bag) (mT : Mem 64),
      LkDecodePreservesOn st1 stT restRoots
        (fun q => q = blk ∨ q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, F_outer mO → q ∈ mO) →
      (rc32 = 0#32 → SfStreamSoundCastB8) →
      (lkDecodeModel.inv rt stT (bagAdd exT restRoots) ⋆ region blk 448 ⋆
        lkDecodeModel.rawSlack blk 448 tokB ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆
        optRawArray64 lkDecodeModel stT declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits0) ⋆ F_outer) mT →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mF => Q (rc32, ()) mF) mT := by
    intro rc32 hits0 stT exT mT hpT hSndT hmT
    have hBlkLiveT := hpT.2 blk 448 tokB (Or.inl rfl) hBlkLive
    have hBlkNeDecl : declsPtr ≠ 0#64 → declsPtr ≠ blk := fun hdpNe =>
      sep_reg_ne_opt_a (n := 448) (by decide) hdpNe
        (by fperm hmT : ((region blk 448 ⋆
          optRawArray64 lkDecodeModel stT declsPtr dPtrs tokD) ⋆
          (lkDecodeModel.inv rt stT (bagAdd exT restRoots) ⋆
           lkDecodeModel.rawSlack blk 448 tokB ⋆
           FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
           univPinArrayMem pins pes ⋆
           (if outHits = 0#64 then emp else cell64 outHits hits0) ⋆ F_outer)) mT)
    refine lkDecodeInv_mheap_free ⟨stT, bagAdd exT restRoots, 448, tokB,
      FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
      univPinArrayMem pins pes ⋆
      optRawArray64 lkDecodeModel stT declsPtr dPtrs tokD ⋆
      (if outHits = 0#64 then emp else cell64 outHits hits0) ⋆ F_outer,
      hBlkLiveT, by fperm hmT, fun stF mF hpF hmF => ?_⟩
    have hmFOpt := optRawArray64_preserve
      (fun t hl => hpF.2 declsPtr (dPtrs.length * 8) t (hBlkNeDecl hl.2.1) hl)
      (by fperm hmF : (optRawArray64 lkDecodeModel stT declsPtr dPtrs tokD ⋆ _) mF)
    have hpAll : LkDecodePreservesOn st0 stF restRoots
        (fun q => q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) :=
      ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq) (hpT.1 q v hq (hp1.1 q v hq hd)),
       fun q sz tk hk hl => hpF.2 q sz tk (hBlkFresh q sz tk hl)
         (hpT.2 q sz tk (Or.inr hk) (hp1.2 q sz tk hl))⟩
    exact hQ rc32 hits0 stF exT mF hpAll hSndT (by fperm hmFOpt)
  refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := 0#64) (roots := restRoots)
    (Or.inl ⟨rfl, rfl⟩) hm1sp
    (fun stO exO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
        (by fperm hmO : (optRawArray64 lkDecodeModel st1 declsPtr dPtrs tokD ⋆ _) mO)
      have h400 := sf_region_merge (a := blk) (n₁ := 216) (n₂ := 184) (by decide) (by fperm hmOOpt)
      have h448 := sf_region_merge (a := blk) (n₁ := 400) (n₂ := 48) (by decide) (by fperm h400)
      exact hFreeBlk 15#32 0#64 stO exO mO (LkDecodePreservesOn.of_preservesRoots hpO)
        (fun h0 => absurd h0 (by decide)) (by fperm h448))
    (fun nm st2 m2 hp2 hNmDen hm2 => by
      dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
        u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, hm2Mid⟩ :=
        region184_to_modeVBlkMid_a (blk := blk) (m := m2) (by fperm hm2)
      refine ⟨rsl, ev, roH, pm, cw, cs, pins, np, 1#32, padMv, pCb, pExec,
        c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
        u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, _, hCb, hEx,
        by unfold FullWpDecode.sfModeVSpecMem at hm2Mid; unfold lkSfModeVSpecMem; fperm hm2Mid,
        fun m3 hm3 => ?_⟩
      refine ⟨_, by fperm hm3, fun m4 hm4 => ?_⟩
      let mvTc0 := LkDecodeTcStateData.init nm 0#64
      have hTc0Bag : bagSingle nm = mvTc0.bag := (LkDecodeTcStateData.init_bag nm 0#64).symm
      have hm4Opt := optRawArray64_preserve (fun t hl => hp2.2 _ _ t hl)
        (by fperm hm4 : (optRawArray64 lkDecodeModel st1 declsPtr dPtrs tokD ⋆ _) m4)
      have hm4Tc := sep_mono (P := lkTcStateMem blk rt 0#64 0#64 nm 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag 0#64 0#64))
        (fun _ h => LkDecodeTcStateData.init_mem st2 h) (by fperm hm4Opt)
      have hp02 : lkDecodeModel.PreservesRoots st0 st2 restRoots := hp1.trans hp2
      have hMvDen2 : ModeVBlobDen lkDecodeModel st2 rsl ev roH pm cw cs pes mvM :=
        modeVBlobDen_preserve_of_den hMvDen hp02.1 hMvRoots
      have hMvInv0 : MvTcInv st2 blk 0#64 mvTc0 := hMvTcInit st2 blk nm hblkNe hNmDen
      have hm4Blk : (lkDecodeModel.inv rt st2 (bagAdd mvTc0.bag restRoots) ⋆
          lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
            st2 mvTc0.bag ⋆
          optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
          (lkDecodeModel.rawSlack blk 448 tokB ⋆
           FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
           (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer)) m4 := by
        rw [hTc0Bag] at hm4Tc
        have hMid : ((mvTc0.mem st2 blk rt 0#64 0#64 ⋆
            (lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
             lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
             lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
               roH pm cw cs pExec 0#64 0#64 0#64 0#64 0#64 ⋆
             lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 0#64 0#64 0#64) ⋆
            univPinArrayMem pins pes) ⋆
            (lkDecodeModel.inv rt st2 (bagAdd mvTc0.bag restRoots) ⋆
             optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
             lkDecodeModel.rawSlack blk 448 tokB ⋆
             FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
             (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer))
            m4 := by
          unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at hm4Tc
          rw [show lkTcEnvVerTag 0#64 0#64 = 0#64 from rfl] at hm4Tc; fperm hm4Tc
        have hBlk := sep_mono
          (P' := lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
            st2 mvTc0.bag)
          (fun _ hx => ⟨hnp1, hnpLe, hpinsNe, hpesLen, hMvDen2, mvTc0, 0#64, 0#64, rfl, hMvInv0, by
            have h1 := sep_mono (P' := lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb
                pExec 0#64)
              (fun _ hmid => ⟨0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64,
                0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, hmid⟩)
              (by fperm hx : ((lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
                lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
                lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                  roH pm cw cs pExec 0#64 0#64 0#64 0#64 0#64 ⋆
                lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 0#64 0#64 0#64) ⋆
                (mvTc0.mem st2 blk rt 0#64 0#64 ⋆ univPinArrayMem pins pes)) _)
            fperm h1⟩) hMid
        fperm hBlk
      refine lkSfCheckFileFromEmptySpec_joint_castB_zone deps hSP hS modeV ro hL1Le hndRt hTc
        (EnvInv := EnvInv) (TcInv := TcInv) (needRoots := sfModeVRootsBag rsl ev roH pm cw cs pes)
        (HookInv := lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
          pes mvM)
        (KeepRawHook := fun q => q = blk ∨ q = pins)
        (lkDecodeModeVBlkInv_local (hMvTcLoc blk hblkNe) hMvRoots)
        (fun stX hbX mH q hH hq => lkDecodeModeVBlkInv_mem_base hH hq)
        hrtNe hEnvInit hTcInit hMvRoots (hSafeIn blk hblkNe) hdLen hmax hAll hPol
        (fun i hi => let ⟨hdi, hri⟩ := hDen i hi; ⟨hp02.1 _ _ hri hdi, hri⟩)
        hm4Blk fun rc st3 ex3 hBag3 m5 hp3 hSnd3 hm5 => ?_
      obtain ⟨mH3, hm5H, ⟨_, _, _, _, _, mvTc3, mvEnv3, hits3, rfl, _, hBlk3⟩⟩ :=
        sep_tighten_l_a (by fperm hm5 :
          (lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
            st3 hBag3 ⋆ _) m5)
      have hm5U : (lkDecodeModel.inv rt st3 (bagAdd mvTc3.bag (bagAdd ex3 restRoots)) ⋆
          mvTc3.mem st3 blk rt 0#64 mvEnv3 ⋆
          lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
          univPinArrayMem pins pes ⋆
          optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
          lkDecodeModel.rawSlack blk 448 tokB ⋆
          FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
          (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer) m5 := by
        have hbag3 : bagAdd ex3 (bagAdd mvTc3.bag restRoots) =
            bagAdd mvTc3.bag (bagAdd ex3 restRoots) := by funext q; dsimp only [bagAdd]; omega
        rw [hbag3] at hm5H
        have t := sep_mono (P := Eq mH3) (fun _ h => h ▸ hBlk3) hm5H
        fperm t
      have hDestroyBlk : ∀ (hitsOut : BitVec 64) (m6 : Mem 64),
          (lkDecodeModel.inv rt st3 (bagAdd mvTc3.bag (bagAdd ex3 restRoots)) ⋆
            mvTc3.mem st3 blk rt 0#64 mvEnv3 ⋆
            lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
            univPinArrayMem pins pes ⋆
            optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
            lkDecodeModel.rawSlack blk 448 tokB ⋆
            FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
            (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_outer) m6 →
          lkCps lkTcStateDestroyExtSpec (blk, ()) (fun () m7 =>
            lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 := by
        intro hitsOut m6 hm6
        let Fblk := lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
          univPinArrayMem pins pes ⋆
          optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
          lkDecodeModel.rawSlack blk 448 tokB ⋆
          FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
          (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_outer
        have hDeclInFblk : declsPtr ≠ 0#64 → ∀ mX, Fblk mX → declsPtr ∈ mX := fun hdpNe mX hmX =>
          sep_mem_of_left (by dsimp only [Fblk] at hmX; fperm hmX :
            (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
              (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
               univPinArrayMem pins pes ⋆
               lkDecodeModel.rawSlack blk 448 tokB ⋆
               FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
               (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_outer)) mX)
            (fun _ hOpt => optRawArray64_mem_base_a hdpNe hOpt)
        have hPinsInFblk : ∀ mX, Fblk mX → pins ∈ mX := fun mX hmX =>
          sep_mem_of_left (by dsimp only [Fblk] at hmX; fperm hmX :
            (univPinArrayMem pins pes ⋆
              (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
               optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
               lkDecodeModel.rawSlack blk 448 tokB ⋆
               FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
               (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_outer)) mX)
            fun _ hP => univPinArrayMem_mem_base_a (by omega) hP
        refine lkTcStateDestroyExt_decode_any (st0 := st3) (rest := bagAdd ex3 restRoots)
          (F := Fblk) (by dsimp only [Fblk]; fperm hm6) fun st4 ex4 m7 hp4 hm7 => ?_
        have hm7Reg232 := lkDecodeModeVBlkMidMem_to_region232 (m := m7)
          (by dsimp only [Fblk] at hm7; fperm hm7)
        have hm7Reg448 := sf_region_merge (a := blk) (n₁ := 216) (n₂ := 232) (by decide)
          (by fperm hm7Reg232)
        have hm7Opt := optRawArray64_preserve
          (fun t hl => hp4.2 declsPtr (dPtrs.length * 8) t (Or.inr (hDeclInFblk hl.2.1)) hl)
          (by fperm hm7Reg448 : (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆ _) m7)
        rw [← bagAdd_assoc] at hm7Opt
        have hp14 : LkDecodePreservesOn st1 st4 restRoots
            (fun q => q = blk ∨ q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
              ∀ mO, F_outer mO → q ∈ mO) := by
          have hp12' : LkDecodePreservesOn st1 st2 restRoots
              (fun q => q = blk ∨ q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
                ∀ mO, F_outer mO → q ∈ mO) :=
            LkDecodePreservesOn.of_preservesRoots hp2
          have hp23' : LkDecodePreservesOn st2 st3 restRoots
              (fun q => q = blk ∨ q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
                ∀ mO, F_outer mO → q ∈ mO) :=
            hp3.mono (fun _ h => h) fun q hq => by
              rcases hq with rfl | rfl | hD | hO
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr (Or.inl hD)
              · exact Or.inr (Or.inr fun mX hmO =>
                  sep_mem_of_left (by fperm hmO :
                    (F_outer ⋆ (lkDecodeModel.rawSlack blk 448 tokB ⋆
                      FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
                      if outHits = 0#64 then emp else cell64 outHits 0#64)) mX) hO)
          have hp34' : LkDecodePreservesOn st3 st4 restRoots
              (fun q => q = blk ∨ q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
                ∀ mO, F_outer mO → q ∈ mO) :=
            hp4.mono (fun _ hq => bagAdd_pos_right hq) fun q hq => by
              rcases hq with rfl | rfl | ⟨hdpNe, rfl⟩ | hO
              · exact Or.inl rfl
              · exact Or.inr hPinsInFblk
              · exact Or.inr (hDeclInFblk hdpNe)
              · exact Or.inr fun mX hmX =>
                  sep_mem_of_left (by dsimp only [Fblk] at hmX; fperm hmX :
                    (F_outer ⋆
                      (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
                       univPinArrayMem pins pes ⋆
                       optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
                       lkDecodeModel.rawSlack blk 448 tokB ⋆
                       FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
                       if outHits = 0#64 then emp else cell64 outHits hitsOut)) mX) hO
          exact hp12'.trans (hp23'.trans hp34')
        exact hFreeBlk rc hitsOut st4 (bagAdd ex4 ex3) m7 hp14 hSnd3 (by fperm hm7Opt)
      by_cases hoh : outHits = 0#64
      · rw [ite_eq_left hoh]; exact hDestroyBlk 0#64 m5 hm5U
      · rw [ite_eq_right hoh]
        rw [ite_eq_right hoh] at hm5U
        obtain ⟨mMid, hm5M, ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms, rj,
          hmid⟩⟩ := sep_tighten_l_a (by fperm hm5U :
          (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆ _) m5)
        have hm5C := sep_mono (P := Eq mMid) (fun _ h => h ▸ hmid) hm5M
        have h424 : (blk + 400#64) + 24#64 = blk + 424#64 := by rw [BitVec.add_assoc]; rfl
        unfold lkAccelHooksMem at hm5C; rw [h424] at hm5C
        refine ⟨hits3, 0#64, _, by fperm hm5C, fun m6 hm6 => ?_⟩
        refine hDestroyBlk hits3 m6 ?_
        have hmid6 : (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
            (lkDecodeModel.inv rt st3 (bagAdd mvTc3.bag (bagAdd ex3 restRoots)) ⋆
             mvTc3.mem st3 blk rt 0#64 mvEnv3 ⋆
             univPinArrayMem pins pes ⋆
             optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
             lkDecodeModel.rawSlack blk 448 tokB ⋆
             FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
             cell64 outHits hits3 ⋆ F_outer)) m6 :=
          sep_mono (fun _ hx => ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12,
            ms, rj, by unfold lkAccelHooksMem; rw [h424]; fperm hx⟩)
            (by fperm hm6 : ((lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
              lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
              lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
              cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 400#64 + 8#64) (blk + 296#64) ⋆
              cell (t := i32) (blk + 400#64 + 16#64) 0#32 ⋆
              cell (t := i32) (blk + 400#64 + 20#64) 1#32 ⋆
              cell64 (blk + 424#64) hits3 ⋆ cell64 (blk + 400#64 + 32#64) ms ⋆
              cell64 (blk + 400#64 + 40#64) rj) ⋆ _) m6)
        rw [ite_eq_right hoh]; fperm hmid6)

end JointStage3

/-! ## 3. Shared Stage-1/2 + Joint Plain & Mode-V Arena Soundness -/

private theorem lkSfArena_stage12_joint
    {S_modeV S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    {slabPtr slabLen filePtr mvPtr outHits : BitVec 64} {bs : List UInt8}
    {F_init R_mv : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64)
    (hm0 : (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      rc64 ≠ 0#64 →
      ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m')
    (hCont : ∀ (ab : BitVec 64) (abCap : Nat) (st5 : DecodeSt) (ex5 : Bag)
        (declsPtr : BitVec 64) (dPtrs : List (BitVec 64)) (tokD : Option Nat)
        (declsM : List LkDecl) (m5 : Mem 64),
      slabPtr ≠ 0#64 → ab ≠ 0#64 → 88 ≤ abCap → ab.toNat + abCap < 2 ^ 64 →
      sfDecodeFilePure bs = some declsM →
      (hdLen : dPtrs.length = declsM.length) → declsM.length ≤ 65536 →
      (∀ (i : Nat) (hi : i < declsM.length),
        lkDecodeModel.denDecl st5 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi)) →
      lkDecodeModel.rawLive st5 ab 88 abCap →
      (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
        optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
        cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#32 0#32 ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m5 →
      let Ktail : BitVec 32 → Mem 64 → Prop := fun rc mA =>
        lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mB =>
          ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mB ∧
            lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mC =>
              lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
                  lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
                    Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                       then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mB) mA
      if mvPtr ≠ 0#64 then
        lkCps (univDecodeModeVBlobSpec lkDecodeModel) (slabPtr, mvPtr, ab + 16#64, ())
          (fun (mrc, ()) m3b =>
            ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3b ∧
              if mrc ≠ 0#32 then
                lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, decls, nDecls, ())
                  (fun () m4 =>
                    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () m5 =>
                      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m5 ∧
                        lkCps lkRtDestroySpec (slabPtr, ()) (fun () m6 =>
                          Q (if mrc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                             then 13#64 else mrc.setWidth 64, ()) m6) m5) m4) m3b
              else
                lkCps S_modeV (slabPtr, decls, nDecls, ab + 16#64, outHits, ())
                  (fun (rc, ()) m4 => Ktail rc m4) m3b) m5
      else
        ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m5 ∧
          lkCps S_plain (slabPtr, 0#64, decls, nDecls, 0#64, ())
            (fun (rc, ()) m4 => Ktail rc m4) m5) :
    lkSfCheckArenaNativeSpec lkRtInitSpec lkRtAddRegionSpec
      (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
        (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
        S_modeV S_plain
        (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
      lkRtDestroySpec
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckArenaNativeSpec, lkCps]
  have hAfterWrite : ∀ m0b,
      (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m0b →
      if slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true then Q (15#64, ()) m0b
      else
        lkCps lkRtInitSpec (slabPtr, ()) (fun () m1 =>
          lkCps lkRtAddRegionSpec (slabPtr, slabPtr + 1600#64, slabLen - 1600#64, ())
            (fun (ok, ()) m2 =>
              if ok = 0#64 then
                lkCps lkRtDestroySpec (slabPtr, ()) (fun () m3 => Q (15#64, ()) m3) m2
              else
                lkCps (lkSfRunArenaDecodedSpec c0MheapMallocSpec c0MheapFreeSpec
                  (univDecodeFileSpec lkDecodeModel) (univDecodeModeVBlobSpec lkDecodeModel)
                  S_modeV S_plain
                  (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
                  (slabPtr, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ())
                  (fun (rc64, ()) m4 =>
                    ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) m4 ∧
                      lkCps lkRtDestroySpec (slabPtr, ()) (fun () m5 =>
                        Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) m5) m4)
                  m2) m1) m0b := by
    intro m0b hm0b
    by_cases hBadSlab : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
    · rw [ite_eq_left hBadSlab]
      exact hQ 15#64 m0b (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat)
        (by decide) (by fperm hm0b)
    rw [ite_eq_right hBadSlab]
    have ⟨hslabNe, hultF⟩ := not_or.mp hBadSlab
    have hge4096 : 4096 ≤ slabLen.toNat := by
      have hf : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
      simp only [BitVec.ult, decide_eq_false_iff_not,
        show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf
      omega
    have hlt64 : slabLen.toNat < 2 ^ 64 := slabLen.isLt
    have hsubLen : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
      rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
    let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
    let Rbufs := bytes filePtr bs ⋆ R_mv ⋆ F_keep0
    have hSp0 : region slabPtr slabLen.toNat =
        (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (slabLen.toNat - 1600)) :=
      (region_merge_eq (by omega) (by omega)).symm
    have hmInit : (lkRtSlot slabPtr ⋆
        (region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rbufs)) m0b := by
      rw [hSp0] at hm0b
      exact sep_mono (fun _ hr => region_to_lkRtSlot hr)
        (by dsimp only [Rbufs, F_keep0]; fperm hm0b)
    refine ⟨_, hmInit, fun m1 hm1 => ?_⟩
    let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
    refine ⟨[], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
      by rw [hsubLen]; fperm hm1, fun ok m2 hres => ?_⟩
    rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
    · dsimp only; rw [ite_eq_left rfl]
      refine ⟨[], AllocMap.empty, rm0,
        region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 =>
        hQ 15#64 m3 (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
          region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ bytes filePtr bs ⋆ R_mv)
          (by decide) (by dsimp only [Rbufs, F_keep0] at hm3; fperm hm3)⟩
    · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
      dsimp only [lkSfRunArenaDecodedSpec, lkCps]
      refine ⟨_, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal => ?_⟩
      dsimp only at hmal ⊢
      rcases hmal with ⟨rfl, _, hm3⟩ |
        ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
      · rw [ite_eq_left rfl]
        refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
          [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
             base := slabPtr + 1600#64, cap := (slabLen - 1600#64).toNat,
             live := AllocMap.empty }],
          AllocMap.empty, rm0, Rbufs, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 =>
          hQ _ m4 (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
            bytes filePtr bs ⋆ R_mv)
            (by decide) (by dsimp only [Rbufs, F_keep0] at hm4; fperm hm4)⟩
      · rw [ite_eq_right habNe]
        have hge88' : 88 ≤ abCap := hge88
        have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
          (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
        obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
          region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
        refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1,
          region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
            (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
          by unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
             fperm hm3Ab,
          fun m4 hm4 => ?_⟩
        let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
        have habLive0 : lkDecodeModel.rawLive st0 ab 88 abCap :=
          ⟨AllocMap.insert_self _ _ _, habNe, hge88, hge16, hnwAb⟩
        let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#32 0#32
        have hInv4 : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ bytes filePtr bs ⋆
            cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
            (mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) m4 := by
          have t' : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆
              (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
               lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
               lkDecodeModel.rawSlack ab 88 abCap)) m4 :=
            sep_mono (fun _ h => lkDecodeInv_of_single_raw h)
              (by fperm hm4 : ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆
                lkRtMetaMem slabPtr rm0) ⋆
                (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
                 lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
                 region (ab + 88#64) (abCap - 88))) m4)
          dsimp only [Rbufs, mvZero] at t' ⊢
          unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at t'; fperm t'
        refine ⟨hslabNe, hFileNe, habNe,
          ab_off_ne_a hge88' hnwAb (by decide) (by decide), bs, st0, bagEmpty, 0#64, 0#64,
          mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0, hBsFit, rfl, hInv4,
          fun rcE stE exE m5 hrcNe hpE hm5 => ?_,
          fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen hmax hden5 hm5 => ?_⟩
        · dsimp only; rw [ite_eq_left hrcNe]
          exact freeAb_rtDestroy_a (rc := rcE) (F_keep := F_keep0)
            (R_drop := bytes filePtr bs ⋆ R_mv) (hpE.2 ab 88 abCap habLive0)
            (by dsimp only [mvZero] at hm5; unfold FullWpDecode.sfModeVSpecMem at hm5
                unfold lkSfModeVSpecMem; fperm hm5)
            (fun _ m' Rh hm' => hQ _ m' Rh (fun h0 => hrcNe (rc_ite_zero_imp h0))
              (by dsimp only [F_keep0] at hm'; fperm hm'))
        · dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
          have hPure : sfDecodeFilePure bs = some declsM :=
            (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec5
          exact hCont ab abCap st5 ex5 declsPtr dPtrs tokD declsM m5 hslabNe habNe hge88' hnwAb
            hPure hdLen hmax hden5 (hp5.2 ab 88 abCap habLive0)
            (by dsimp only [mvZero, F_keep0] at hm5; fperm hm5)
  dsimp only [sfWriteOptU64]
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at hm0 ⊢
    exact hAfterWrite m0 (by rw [ite_eq_left hoh]; exact hm0)
  · rw [ite_eq_right hoh] at hm0 ⊢
    obtain ⟨old, hm0'⟩ := sep_ex_l.mp (by fperm hm0 :
      ((fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
        (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆ F_init)) m0)
    refine ⟨old, bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆ F_init, hm0',
      fun m0b hm0b => hAfterWrite m0b (by rw [ite_eq_right hoh]; fperm hm0b)⟩

section JointArena
variable {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
  {semL2Plain semL2 : Env → Env}
  (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
  (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
  (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀)) (modeV : Bool) (ro : RoState)
  (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
  (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
  (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
  {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
  {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
include deps hSP hS hL1Le hndRt hTc

private theorem lkSfArena_plain_cont_joint
    {slabPtr ab filePtr outHits : BitVec 64} {abCap : Nat}
    {bs : List UInt8} {st5 : DecodeSt} {ex5 : Bag}
    {declsPtr : BitVec 64} {dPtrs : List (BitVec 64)} {tokD : Option Nat}
    {declsM : List LkDecl} {F_init R_mv : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]}
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64)
    (hge88 : 88 ≤ abCap) (hnwAb : ab.toNat + abCap < 2 ^ 64)
    (hPure : sfDecodeFilePure bs = some declsM)
    (hPol : SfStreamPolicyOnCastB CanonAxOk VBudget.empty VBudget.empty
      (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty declsM)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hden5 : ∀ (i : Nat) (hi : i < declsM.length),
      lkDecodeModel.denDecl st5 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi))
    (habLive5 : lkDecodeModel.rawLive st5 ab 88 abCap)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hSafeIn : SfDeclStepTotalSafe
      (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False))
    (hm5 : (lkDecodeModel.inv slabPtr st5 (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
        0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m5)
    (hQ : ∀ (rc64 : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      (rc64 = 0#64 → SfBytesSoundCastB8 bs) →
      ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m') :
    ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m5 ∧
      lkCps (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
          lkTcStateInitExtSpec lkTcStateDestroyExtSpec
          (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
            (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))))
        (slabPtr, 0#64, decls, nDecls, 0#64, ())
        (fun (rc, ()) mA =>
          lkCps (univFreeModeVSpecSpec lkDecodeModel) (slabPtr, ab + 16#64, ()) (fun () mB =>
            ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) mB ∧
              lkCps (univFreeObjArraySpec lkDecodeModel) (slabPtr, d5, n5, ()) (fun () mC =>
                lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                  ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
                    lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
                      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                         then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mB) mA) m5 := by
  let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32
  let F_outer5 := cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
    mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆ F_keep0
  have habInF5 : ∀ mO, F_outer5 mO → ab ∈ mO := fun mO hmO =>
    sep_mem_of_left (by dsimp only [F_outer5] at hmO; fperm hmO :
      (cell64 ab declsPtr ⋆ (cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆ F_keep0)) mO)
      (fun _ hc => cell64_mem_base_a hc)
  have hSup := (sfDecodeFilePure_supported hPure).2
  refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm5, ?_⟩
  refine lkSfCheckFileFromEmptySpec_joint_castB_zone deps hSP hS modeV ro hL1Le hndRt hTc
    (EnvInv := EnvInv) (TcInv := TcInv)
    (needRoots := bagEmpty) (HookInv := sfPlainHookInv) (KeepRawHook := fun _ => False)
    (sfPlainHookInv_local rts5) (fun _ _ _ _ _ h => False.elim h) hslabNe
    hEnvInit hTcInit (fun _ h => by cases h) hSafeIn hdLen hmax hSup hPol
    (fun i hi => ⟨hden5 i hi, bagAdd_pos_right (bagAdd_pos_left
      (bagOfNzList_pos_of_getElem (hdLen ▸ hi)
        (lkDecodeModel.den_ne_zero st5 _ _ (hden5 i hi))))⟩)
    (hBag := bagEmpty) (restRoots := rts5) (F_outer := F_outer5)
    (by
      have hmPlain : (sfPlainHookInv st5 bagEmpty ⋆
          (lkDecodeModel.inv slabPtr st5 (bagAdd bagEmpty rts5) ⋆
           optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ F_outer5)) m5 := by
        rw [bagAdd_empty_left]
        refine sep_mono (P := emp) (fun _ he => ⟨rfl, he⟩) ?_
        rw [emp_sep]; dsimp only [rts5, F_outer5, mvZero, F_keep0]; fperm hm5
      fperm hmPlain)
    fun rc st6 ex6 hBag6 m6 hp6 hSnd6 hm6 => ?_
  obtain ⟨hBagEq, hm6NoH⟩ : hBag6 = bagEmpty ∧
      (lkDecodeModel.inv slabPtr st6 (bagAdd ex6 rts5) ⋆
        optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ F_outer5) m6 := by
    obtain ⟨mH, mR, hu, hd, ⟨rfl, hEmp⟩, hR⟩ := sep_iff.mp (by fperm hm6 :
      (sfPlainHookInv st6 hBag6 ⋆
        (lkDecodeModel.inv slabPtr st6 (bagAdd ex6 (bagAdd hBag6 rts5)) ⋆
         optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ F_outer5)) m6)
    have hEq : mR = m6 := by have h := sep_iff.mpr ⟨mH, mR, hu, hd, hEmp, rfl⟩; rwa [emp_sep] at h
    rw [bagAdd_empty_left] at hR; exact ⟨rfl, hEq ▸ hR⟩
  have habLive6 : lkDecodeModel.rawLive st6 ab 88 abCap :=
    hp6.2 ab 88 abCap (Or.inr (Or.inr habInF5)) habLive5
  dsimp only [lkCps, univFreeModeVSpecSpec]
  rw [ite_eq_right (not_or.mpr ⟨hslabNe, ab_off_ne_a hge88 hnwAb (by decide) (by decide)⟩)]
  refine ⟨st6, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], none,
    bagAdd ex6 rts5,
    optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
      bytes filePtr bs ⋆ R_mv ⋆ F_keep0,
    by simp,
    by
      have hb : bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
          (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
            (bagAdd (bagOfPins []) (bagAdd ex6 rts5))))))) = bagAdd ex6 rts5 := by
        simp [bagOfOpt, bagOfPins, bagAdd_empty_left]
      dsimp only [List.map, Option.elim]; rw [hb]; dsimp only [F_outer5, mvZero] at hm6NoH
      unfold univPinArrayMem; fperm hm6NoH,
    fun st7 ex7 m7 hp7 hm7 => ?_⟩
  rw [ite_eq_left rfl] at hp7
  have hm7Opt := optRawArray64_preserve (fun t hl => hp7.2 _ _ t hl)
    (by fperm hm7 : (optRawArray64 lkDecodeModel st6 declsPtr dPtrs tokD ⋆ _) m7)
  have habLive7 : lkDecodeModel.rawLive st7 ab 88 abCap := hp7.2 ab 88 abCap habLive6
  refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm7Opt, ?_⟩
  exact freeArr_freeAb_rtDestroy_a (rc := rc) (exX := bagAdd ex7 ex6) (ex5 := ex5)
    (F_keep := F_keep0) (R_drop := bytes filePtr bs ⋆ R_mv)
    hslabNe habNe hdLen hmax habLive7
    (by
      have hbag : bagAdd (bagAdd ex7 ex6) rts5 = bagAdd ex7 (bagAdd ex6 rts5) := by
        funext q; dsimp only [bagAdd]; omega
      rw [hbag]; dsimp only [rts5, mvZero] at hm7Opt ⊢; fperm hm7Opt)
    (fun _ m' Rh hm' => hQ _ m' Rh (fun h0 => ⟨declsM, hPure, hSnd6 (rc_ite_zero_imp h0)⟩)
      (by dsimp only [F_keep0] at hm'; fperm hm'))

/-- **Round-3 Joint Mode-V/Plain Arena Soundness (`lkSfModeVArenaSpec_joint_castB_zone`):**
handles BOTH `mvPtr = 0#64` (Plain) and `mvPtr ≠ 0#64` (Mode-V), AND BOTH
`sfUnivStepStreamPolicyOk` and `¬ sfUnivStepStreamPolicyOk` — directly proving
`lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec S_declOut` with
`(rc64 = 0#64 → sfUnivStepStreamPolicyOk CanonAxOk bs → SfBytesSoundCastB8 bs)`! -/
private theorem lkSfModeVArenaSpec_joint_castB_zone
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {slabPtr slabLen filePtr mvPtr outHits pCb pExec : BitVec 64} {bs mvBs : List UInt8}
    {F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hFileNe : filePtr ≠ 0#64)
    (hBsFit : bs.length < 2 ^ 64) (hMvFit : mvBs.length < 2 ^ 64)
    (hMvSafe : mvPtr ≠ 0#64 → sfModeVBlobHeaderSafe mvBs = true)
    (hCb : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : mvPtr ≠ 0#64 → ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : mvPtr ≠ 0#64 → ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfMvTcInvLocal slabPtr blk MvTcInv)
    (hSafePlain : mvPtr = 0#64 →
      SfDeclStepTotalSafe
        (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
        (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMv : mvPtr ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mvBs = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (sfCheckDeclHooksInSpec ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
          (fun _ => True) EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
          slabPtr (blk + 400#64)
          (lkDecodeModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hm0 : (bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      (sfUnivStepStreamPolicyOk CanonAxOk bs → rc64 = 0#64 → SfBytesSoundCastB8 bs) →
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' →
      Q (rc64, ()) m') :
    lkSfModeVArenaSpec ro lkTcStateDestroyExtSpec
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (sfEnvAddDeclRealSpec L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro))
      (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  by_cases hPolBs : sfUnivStepStreamPolicyOk CanonAxOk bs
  · refine lkSfArena_stage12_joint (R_mv := bytes mvPtr mvBs) hFileNe hBsFit (by fperm hm0)
      (fun rc64 m' Rh hne hm' => hQ rc64 0#64 m' Rh (fun _ h0 => absurd h0 hne) hm')
      fun ab abCap st5 ex5 declsPtr dPtrs tokD declsM m5 hslabNe habNe hge88 hnwAb
        hPure hdLen hmax hden5 habLive5 hm5 => ?_
    dsimp only
    by_cases hmv0 : mvPtr = 0#64
    · rw [ite_eq_right (Classical.not_not.mpr hmv0)]
      exact lkSfArena_plain_cont_joint deps hSP hS modeV ro hL1Le hndRt hTc
        hslabNe habNe hge88 hnwAb hPure (hPolBs declsM hPure) hdLen hmax hden5 habLive5
        hEnvInit hTcInit (hSafePlain hmv0) hm5
        (fun rc64 m' Rh hSnd hm' => hQ rc64 0#64 m' Rh (fun _ h0 => hSnd h0) hm')
    rw [ite_eq_left hmv0]
    have ⟨hMv8, hMvTl⟩ := sfModeVBlobHeaderSafe_sound (hMvSafe hmv0)
    have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
    let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
    let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#32 0#32
    have hFreeArrAb : ∀ (rc : BitVec 32) (hitsOut : BitVec 64) (stX : DecodeSt) (exX : Bag)
        (mX : Mem 64),
        (rc = 0#32 → SfStreamSoundCastB8) →
        lkDecodeModel.rawLive stX ab 88 abCap →
        (lkDecodeModel.inv slabPtr stX (bagAdd exX rts5) ⋆
          optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆
          cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
          lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ bytes mvPtr mvBs ⋆
          (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init) mX →
        lkCps (univFreeObjArraySpec lkDecodeModel)
          (slabPtr, declsPtr, BitVec.ofNat 64 declsM.length, ()) (fun () mC =>
          lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
            ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
              lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
                Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
                   then 13#64 else rc.setWidth 64, ()) mE) mD) mC) mX := by
      intro rc hitsOut stX exX mX hSndX habX hmX
      exact freeArr_freeAb_rtDestroy_a (rc := rc) (exX := exX) (ex5 := ex5)
        (F_keep := (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init)
        (R_drop := bytes filePtr bs ⋆ bytes mvPtr mvBs)
        hslabNe habNe hdLen hmax habX (by dsimp only [rts5, mvZero] at hmX; fperm hmX)
        (fun _ m' Rh hm' => hQ _ hitsOut m' Rh
          (fun _ h0 => ⟨declsM, hPure, hSndX (rc_ite_zero_imp h0)⟩) (by fperm hm'))
    refine ⟨hslabNe, hmv0, ab_off_ne_a hge88 hnwAb (by decide) (by decide), mvBs, st5, rts5,
      0#32, optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
        cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ F_keep0,
      hMv8, hMvFit, hMvTl, by dsimp only [rts5, F_keep0]; fperm hm5,
      fun rcE stE exE m6 hrcNe hpE hm6 => ?_,
      fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM m6 hp6 hmvPure hMvProps hm6 => ?_⟩
    · dsimp only
      have hm6Opt := optRawArray64_preserve (fun t hl => hpE.2 _ _ t hl)
        (by fperm hm6 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m6)
      refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, ?_⟩
      rw [ite_eq_left hrcNe]
      exact hFreeArrAb rcE 0#64 stE exE m6 (fun h0 => absurd h0 hrcNe) (hpE.2 ab 88 abCap habLive5)
        (by dsimp only [mvZero, F_keep0] at hm6Opt ⊢; fperm hm6Opt)
    · dsimp only
      obtain ⟨hnp1, hnpLe, hpinsNe, hpesLen, hpinsLive, hMvDen⟩ := hMvProps
      have hm6Opt := optRawArray64_preserve (fun t hl => hp6.2 _ _ t hl)
        (by fperm hm6 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m6)
      refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, ?_⟩
      rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
      let mvRoots := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
        (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
          (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rts5))))))
      let rts6 := bagAdd ex6 mvRoots
      let F_outer6 := lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆
        bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
        F_init
      have habInF6 : ∀ mO, F_outer6 mO → ab ∈ mO := fun mO hmO =>
        sep_mem_of_left (by dsimp only [F_outer6] at hmO; fperm hmO :
          (cell64 ab declsPtr ⋆ (lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆
            bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆
            cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
            lkDecodeModel.rawSlack ab 88 abCap ⋆
            F_init)) mO)
          (fun _ hc => cell64_mem_base_a hc)
      have hMvRoots6 : SfModeVRootsIn rsl ev roH pm cw cs pes rts6 := fun q hq => by
        dsimp only [rts6, mvRoots, sfModeVRootsBag, bagAdd] at hq ⊢; omega
      have hSup := (sfDecodeFilePure_supported hPure).2
      have habLive6 : lkDecodeModel.rawLive st6 ab 88 abCap := hp6.2 ab 88 abCap habLive5
      refine lkSfCheckFileModeVSpec_joint_castB_zone deps hSP hS modeV ro hL1Le hndRt hTc
        (EnvInv := EnvInv) (TcInv := TcInv) (MvTcInv := MvTcInv) (pes := pes) (mvM := mvM)
        hslabNe (ab_off_ne_a hge88 hnwAb (by decide) (by decide)) (hCb hmv0) (hEx hmv0)
        hEnvInit hTcInit (hMvTcInit hmv0) (hMvTcLoc hmv0)
        hnp1 hnpLe hpinsNe hpesLen hMvDen hMvRoots6
        (fun blk hblk => hSafeMv hmv0 blk rsl ev roH pm cw cs pins np pes mvM hblk hmvPure
          hnp1 hnpLe hpinsNe hpesLen)
        hdLen hmax hSup (hPolBs declsM hPure)
        (fun i hi => by
          have hr5 : 0 < rts5 (dPtrs[i]'(hdLen ▸ hi)) :=
            bagAdd_pos_right (bagAdd_pos_left
              (bagOfNzList_pos_of_getElem (hdLen ▸ hi)
                (lkDecodeModel.den_ne_zero st5 _ _ (hden5 i hi))))
          have hr6 : 0 < rts6 (dPtrs[i]'(hdLen ▸ hi)) :=
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
              (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hr5)))))))
          exact ⟨hp6.1 _ _ hr5 (hden5 i hi), hr6⟩)
        (restRoots := rts6) (F_outer := F_outer6)
        (by dsimp only [rts6, mvRoots, F_outer6, F_keep0] at hm6Opt ⊢; fperm hm6Opt)
        fun rc hitsOut st7 ex7 m7 hp7 hSnd7 hm7 => ?_
      have habLive7 : lkDecodeModel.rawLive st7 ab 88 abCap :=
        hp7.2 ab 88 abCap (Or.inr (Or.inr habInF6)) habLive6
      have hpinsLive7 : lkDecodeModel.rawLive st7 pins (np.toNat * 32) tokP :=
        hp7.2 pins (np.toNat * 32) tokP (Or.inl rfl) hpinsLive
      have hAbNePins : ab ≠ pins :=
        sep_disj_pair_a (fun _ hc => cell64_mem_base_a hc)
          (fun _ hP => univPinArrayMem_mem_base_a (by omega) hP)
          (by dsimp only [F_outer6] at hm7; fperm hm7 :
            ((cell64 ab declsPtr ⋆ univPinArrayMem pins pes) ⋆
             (lkDecodeModel.inv slabPtr st7 (bagAdd ex7 rts6) ⋆
              FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
              optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆
              (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
              lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes mvPtr mvBs ⋆
              bytes filePtr bs ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init)) m7)
      have hDeclNePins : declsPtr ≠ 0#64 → declsPtr ≠ pins := fun hdpNe =>
        sep_disj_pair_a (fun _ hOpt => optRawArray64_mem_base_a hdpNe hOpt)
          (fun _ hP => univPinArrayMem_mem_base_a (by omega) hP)
          (by dsimp only [F_outer6] at hm7; fperm hm7 :
            ((optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆
              univPinArrayMem pins pes) ⋆
             (lkDecodeModel.inv slabPtr st7 (bagAdd ex7 rts6) ⋆
              FullWpDecode.sfModeVSpecMem (ab + 16#64) rsl ev roH pm cw cs pins np 1#32 0#32 ⋆
              (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
              lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ bytes mvPtr mvBs ⋆
              bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
              cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
              lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init)) m7)
      dsimp only [lkCps, univFreeModeVSpecSpec]
      rw [ite_eq_right (not_or.mpr ⟨hslabNe, ab_off_ne_a hge88 hnwAb (by decide) (by decide)⟩)]
      refine ⟨st7, rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pes, some tokP,
        bagAdd ex7 (bagAdd ex6 rts5),
        optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆
          (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆
          bytes mvPtr mvBs ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
          cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
          F_init,
        by rw [ite_eq_right hpinsNe]; exact ⟨hpesLen, by omega, tokP, rfl, hpinsLive7⟩,
        by
          have hbagEq : bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
              (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
                (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                  (bagAdd ex7 (bagAdd ex6 rts5)))))))) = bagAdd ex7 rts6 := by
            funext q; dsimp only [rts6, mvRoots, bagAdd]; omega
          rw [hbagEq]; dsimp only [F_outer6, Option.elim] at hm7 ⊢; fperm hm7,
        fun st8 ex8 m8 hp8 hm8 => ?_⟩
      rw [ite_eq_right hpinsNe] at hp8
      have hm8Opt := optRawArray64_preserve
        (fun t hl => hp8.2 declsPtr (dPtrs.length * 8) t (hDeclNePins hl.2.1) hl)
        (by fperm hm8 : (optRawArray64 lkDecodeModel st7 declsPtr dPtrs tokD ⋆ _) m8)
      refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm8Opt, ?_⟩
      exact hFreeArrAb rc hitsOut st8 (bagAdd ex8 (bagAdd ex7 ex6)) m8 hSnd7
        (hp8.2 ab 88 abCap hAbNePins habLive7)
        (by
          have hbag : bagAdd (bagAdd ex8 (bagAdd ex7 ex6)) rts5 =
              bagAdd ex8 (bagAdd ex7 (bagAdd ex6 rts5)) := by
            funext q; dsimp only [bagAdd]; omega
          rw [hbag]; dsimp only [mvZero] at hm8Opt ⊢; fperm hm8Opt)
  · have hOutM := lkSfCheckDeclHooksSpec_mono (ro := ro)
      c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      (sfEnvAddDeclRealSpec_mono (L1Mod := L1Mod) (L2PlainMod := L2PlainMod) (L2Mod := L2Mod)
        (semL2Plain := semL2Plain) hS modeV ro)
    have hLeOut := sfCheckDeclHooksInSpec_le_realOut deps hSP hS modeV ro hL1Le hndRt
    exact lkSfModeVArenaSpec_univ_total_safe hOutM hFileNe hBsFit hMvFit hMvSafe hCb hEx
      (fun _ _ _ _ => trivial) hEnvInit hTcInit hMvTcInit hMvTcLoc
      (fun h0 envRaw stRaw dp d st rr hb ed td F m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm =>
        hLeOut _ _ _ _ (hSafePlain h0 envRaw stRaw dp d st rr hb ed td F m
          h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hm))
      (fun hmv blk rsl ev roH pm cw cs pins np pes mvM h1 h2 h3 h4 h5 h6
          envRaw stRaw dp d st rr hb ed td F m g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hm =>
        hLeOut _ _ _ _ (hSafeMv hmv blk rsl ev roH pm cw cs pins np pes mvM h1 h2 h3 h4 h5 h6
          envRaw stRaw dp d st rr hb ed td F m g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hm))
      hm0 (fun rc64 hits m' Rh hm' => hQ rc64 hits m' Rh (fun hp => absurd hp hPolBs) hm')

end JointArena

private theorem arenaReadsOuts_hits_a {slabPtr hitsPtr hVal : BitVec 64} {m' : Mem 64}
    {Rh' : Mem 64 → Prop} (hmH : (cell64 hitsPtr hVal ⋆ Rh') m') :
    ArenaReadsOuts m' [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV sfSlabLen).outs #[Int.toBytes 8 hVal.toInt] := by
  have hmH' : (Eq ((Int.toBytes 8 hVal.toInt).At hitsPtr) ⋆ Rh') m' := hmH
  have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 hVal.toInt) := by
    have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 hVal.toInt)
      (by rw [Int.toBytes_length]; decide) hmH'
    rwa [Int.toBytes_length] at h0
  exact ArenaReadsOuts.singleton (j := 1) (len := 8) (bs := Int.toBytes 8 hVal.toInt)
    (by simpa using hld)

/-! ## 4. Reduced-Assumption Arch-Free Mode-V & Plain `hbodySpec` Bridges -/

public section

/-- **Per-Declaration `SF-E2b` Total-Safety Contract for Mode-V (`SfSnapModeVStepSafeHyp`):**
pure single-step `SfDeclStepTotalSafe` on Round-3 `UnivArenaSnapWpZoneOps.sfCheckDeclHooksInSpec`
— **ZERO `SfDeclStepWfAt`**, **ZERO `ExtraLivePinSafe`**, **ZERO `c0MheapFreeCap64Spec`**! -/
@[expose] def SfSnapModeVStepSafeHyp (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (ro : RoState) : Prop :=
  let S_in := sfCheckDeclHooksInSpec ro
    (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
  ∃ (pCb pExec : BitVec 64)
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop),
    ro.codeAddr "lk_sf_mode_v_cb" = some pCb ∧
    ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
    (∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty) ∧
    (∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw
        (LkDecodeTcStateData.init nm (TypeChecker.EngineWpState.lkTcEnvVerTag envRaw 0#64))) ∧
    (∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64)) ∧
    (∀ slabPtr blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal slabPtr blk MvTcInv) ∧
    (∀ slabPtr, SfDeclStepTotalSafe S_in (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
      sfPlainHookInv (fun _ => False)) ∧
    (∀ (slabPtr blk rsl ev roH pm cw cs pins np : BitVec 64)
       (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
      blk ≠ 0#64 → 1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
      SfDeclStepTotalSafe S_in (fun _ => True) EnvInv TcInv
        (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
        (lkDecodeModeVBlkInv MvTcInv slabPtr blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
        (fun q => q = blk ∨ q = pins))

/-- **Per-Declaration `SF-E2b` Total-Safety Contract for Plain Mode (`SfSnapPlainStepSafeHyp`):**
pure single-step `SfDeclStepTotalSafe` on Round-3 `UnivArenaSnapWpZoneOps.sfCheckDeclHooksInSpec`
— **ZERO `SfDeclStepWfAt`**, **ZERO `ExtraLivePinSafe`**, **ZERO `c0MheapFreeCap64Spec`**! -/
@[expose] def SfSnapPlainStepSafeHyp (L1Mod L2PlainMod L2Mod : Module)
    (semL2Plain semL2 : Env → Env) (modeV : Bool) (ro : RoState) : Prop :=
  let S_in := sfCheckDeclHooksInSpec ro
    (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
  ∃ (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop),
    (∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty) ∧
    (∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw
        (LkDecodeTcStateData.init nm (TypeChecker.EngineWpState.lkTcEnvVerTag envRaw 0#64))) ∧
    (∀ slabPtr, SfDeclStepTotalSafe S_in (fun _ => True) EnvInv TcInv bagEmpty slabPtr 0#64
      sfPlainHookInv (fun _ => False))

/-- **Master Reduced-Assumption Arch-Free Mode-V `hbodySpec` Bridge in `sfCanonΓWithNb`:**
directly proved via Round-3 `sfDeclStep_joint_castB_zone` over arbitrarily populated
`LkTcState` caches (`SfTcStateOwnedZoneMem`), **ZERO `sfTcStateInitMem`**,
**ZERO `ExtraLivePinSafe`**, **ZERO `SfDeclStepWfAt`**, **ZERO `c0MheapFreeCap64Spec`**,
**ZERO `hPre`**, taking ONLY `(hTc, hSafe)`! -/
theorem sfUnivModeV_reduced_hbodySpec_withNb {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
    (hSafe : SfSnapModeVStepSafeHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 ro) :
    ∀ (ins : NativeInputs), sfUnivModeVArenaDomChecked ins = true →
      ∀ (inBufs scrBufs : List (BitVec 64 × List UInt8)),
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m0 : Mem 64, (arenaMem inBufs ⋆ arenaMem scrBufs) m0 →
          Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
            (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
              (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
            lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
            (fun rets m' =>
              ∃ outs : NativeOutputs,
                ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
                sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m0 hm0
  have hDomSafe : sfUnivModeVArenaDomSafe ins = true :=
    congrFun sfUnivModeVArenaDomChecked_eq_safe ins ▸ hdom
  have ⟨hsz, hMvSafe⟩ := sfUnivModeVArenaDomSafe_mv_safe hDomSafe
  rcases hSafe with ⟨pCb, pExec, EnvInv, TcInv, MvTcInv, hCb, hEx, hEnvInit, hTcInit, hMvTcInit,
    hMvTcLoc, hSafePlainIn, hSafeMvIn⟩
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli2 : inBufs.length = 2 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | ⟨⟨mvPtr, mb⟩, _ | _⟩⟩ <;> try (cases hli2)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hmb : mb = ins[1]! := by rw [getElem!_pos ins 1 (by omega)]; exact hgi 1 (by omega)
  have hsb : sb = List.replicate sfSlabLen 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfArenaAbiModeV, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfArenaAbiModeV, NativeAbi.ofArgs])
  subst hfb; subst hmb; subst hsb; subst hhb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hMvFit : ins[1]!.length < 2 ^ 64 := by
    have h := hnwi (mvPtr, ins[1]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!), (mvPtr, ins[1]!)]
      [(slabPtr, List.replicate sfSlabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfArenaAbiModeV sfSlabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        mvPtr, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbiModeV, NativeAbi.ofArgs, List.length_replicate]
    rfl
  rw [hArgs]
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hBufs0 : (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
      region slabPtr (BitVec.ofNat 64 sfSlabLen).toNat ⋆
      (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
      (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
    rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide]
    dsimp only [arenaMem] at hm0; rw [sep_emp, sep_emp, hCell0] at hm0
    rcases sep_iff.mp hm0 with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have hReg : ((bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]!) ⋆
        (region slabPtr sfSlabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate sfSlabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    by_cases hh : hitsPtr = 0#64
    · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
    · rw [ite_eq_right hh, ite_eq_right hh]
      fperm (sep_mono (P := cell64 hitsPtr 0#64)
        (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
        (by fperm hReg : (cell64 hitsPtr 0#64 ⋆ (bytes filePtr ins[0]! ⋆ bytes mvPtr ins[1]! ⋆
          region slabPtr sfSlabLen ⋆ emp)) m0))
  refine wpRoInd_sfCanonΓ_to_withNb deps ro bins ?_
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0
    have hWp := lk_sf_check_arena_native_nullFile_wp deps true ro hL1Le hndRt
      (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := mvPtr) (by fperm hBufs0)
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, Rh, hm'⟩
    have ⟨Rh', hmH⟩ : ∃ Rh', (cell64 hitsPtr 0#64 ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨_, by fperm hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨_, by fperm hm'⟩
    refine ⟨#[Int.toBytes 8 (0#64 : BitVec 64).toInt], arenaReadsOuts_hits_a hmH, ?_⟩
    unfold sfUnivStepNativePostCastB; rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · refine lkSfArenaNative_wp_of_modeVSpec deps hS api hL2Sub true ro hL1Le hndRt hfl hsc ?_
    refine lkSfModeVArenaSpec_joint_castB_zone (CanonAxOk := CanonAxOk)
      deps hSP hS true ro hL1Le hndRt hTc hfp0 hBsFit hMvFit (fun _ => hMvSafe)
      (fun _ => hCb) (fun _ => hEx) hEnvInit hTcInit (fun _ => hMvTcInit)
      (fun _ => hMvTcLoc _) (fun _ => hSafePlainIn _)
      (fun _ blk rsl ev roH pm cw cs pins np pes mvM hblk _ h1 h2 hp hlen =>
        hSafeMvIn _ blk rsl ev roH pm cw cs pins np pes mvM hblk h1 h2 hp hlen)
      hBufs0 fun rc64 hits m' Rh hSnd hm' => ?_
    have ⟨hVal, Rh', hmH⟩ : ∃ (hVal : BitVec 64) (Rh' : Mem 64 → Prop),
        (cell64 hitsPtr hVal ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh, emp_sep] at hm'; exact ⟨0#64, Rh, hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh, sep_emp] at hm'; exact ⟨hits, Rh, hm'⟩
    refine ⟨#[Int.toBytes 8 hVal.toInt], arenaReadsOuts_hits_a hmH, ?_⟩
    unfold sfUnivStepNativePostCastB; rw [Array.getElem?_eq_getElem (by omega)]
    intro hPol h0
    obtain ⟨ds, hdec, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ :=
      hSnd (by rw [getElem!_pos ins 0 (by omega)]; exact hPol) h0
    exact ⟨ds, budSub', bud', oc', lkenv', env',
      by rwa [getElem!_pos ins 0 (by omega)] at hdec, h1, h2, h3, h4, h5⟩

/-- **Concrete `#[bs_kissat, mv_kissat]` Arch-Free Mode-V `hbodySpec` Bridge in `sfCanonΓWithNb`
(`0` Domain Hyps, `0` Policy Hyps, `0` `hPre`!):** direct corollary of
`sfUnivModeV_reduced_hbodySpec_withNb` + `sfUnivModeVArenaDomChecked_bs_mv_kissat` +
`sfUnivStepStreamPolicyOk_bs_kissat`! -/
theorem sfUnivModeV_reduced_hbodySpec_withNb_kissat
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro)
    (hSafe : SfSnapModeVStepSafeHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 ro)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (hm0 : (arenaMem inBufs ⋆ arenaMem scrBufs) m0) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB UnivCanonAxiomsWpBase.LkAxiomIsCanonStd3
            #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundCastB8 bs_kissat))
      (fun _ _ _ _ => False) := by
  have hWp := sfUnivModeV_reduced_hbodySpec_withNb
    (CanonAxOk := UnivCanonAxiomsWpBase.LkAxiomIsCanonStd3)
    deps hSP hS api hL2Sub bins ro hL1Le hndRt hfl hsc hTc hSafe
    #[bs_kissat, mv_kissat] sfUnivModeVArenaDomChecked_bs_mv_kissat
    inBufs scrBufs hin hscr hnwi hnws m0 hm0
  refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
  rintro ⟨rc64, ⟨⟩⟩ m' ⟨outs, hro, hpost⟩
  refine ⟨outs, hro, hpost, fun h0 => ?_⟩
  have h1 := hpost sfUnivStepStreamPolicyOk_bs_kissat h0
  rcases h1 with ⟨ds, budSub', bud', oc', lkenv', env', hdec, hwf, htr, hal, hle, hcon⟩
  exact ⟨ds, hdec, budSub', bud', oc', lkenv', env', hwf, htr, hal, hle, hcon⟩

/-- **Master Reduced-Assumption Arch-Free Plain `hbodySpec` Bridge in `sfCanonΓ`:**
directly proved via Round-3 `sfDeclStep_joint_castB_zone` over arbitrarily populated
`LkTcState` caches (`SfTcStateOwnedZoneMem`), **ZERO `sfTcStateInitMem`**,
**ZERO `ExtraLivePinSafe`**, **ZERO `SfDeclStepWfAt`**, **ZERO `c0MheapFreeCap64Spec`**,
**ZERO `hPre`**, taking ONLY `(hTc, hSafe)`! -/
theorem sfUnivPlain_reduced_hbodySpec {CanonAxOk : LkAxiomVal → Prop}
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hSP : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2Plain Γ₀))
    (hS : ∀ Γ₀, EnvPostMono Γ₀ → EnvPostMono (semL2 Γ₀))
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB)
    (hTc : SfSnapTcIndHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (hSafe : SfSnapPlainStepSafeHyp L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) :
    ∀ (ins : NativeInputs), sfUnivPlainArenaDom ins = true →
      ∀ (inBufs scrBufs : List (BitVec 64 × List UInt8)),
        ArenaMatchesInputs inBufs ins →
        ArenaMatchesScratch scrBufs (lkSfArenaAbi sfSlabLen).scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m0 : Mem 64, (arenaMem inBufs ⋆ arenaMem scrBufs) m0 →
          Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
            (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
              (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
            lk_sf_check_arena_native.body
            (nativeArgs inBufs scrBufs (lkSfArenaAbi sfSlabLen).args.toList) m0
            (fun rets m' =>
              ∃ outs : NativeOutputs,
                ArenaReadsOuts m' scrBufs (lkSfArenaAbi sfSlabLen).outs outs ∧
                sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False) := by
  intro ins hdom inBufs scrBufs hin hscr hnwi _ m0 hm0
  have hsz : ins.size = 1 := by
    unfold sfUnivPlainArenaDom lkSfArenaDom at hdom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom; exact hdom.2
  rcases hSafe with ⟨EnvInv, TcInv, hEnvInit, hTcInit, hSafeIn⟩
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | _⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate sfSlabLen 0 := by
    simpa [lkSfArenaAbi, NativeAbi.ofArgs] using hgs 0 (by simp [lkSfArenaAbi, NativeAbi.ofArgs])
  subst hfb; subst hsb
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    have h := hnwi (filePtr, ins[0]!) (by simp); dsimp only at h; omega
  have hArgs : nativeArgs [(filePtr, ins[0]!)] [(slabPtr, List.replicate sfSlabLen 0)]
      (lkSfArenaAbi sfSlabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 sfSlabLen, filePtr, BitVec.ofNat 64 ins[0]!.length,
        0#64, 0#64, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfArenaAbi, NativeAbi.ofArgs, List.length_replicate]; rfl
  rw [hArgs]
  have hmPlain : (bytes filePtr ins[0]! ⋆ bytes 0#64 [] ⋆
      region slabPtr (BitVec.ofNat 64 sfSlabLen).toNat ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆
      emp) m0 := by
    rw [show (BitVec.ofNat 64 sfSlabLen).toNat = sfSlabLen by decide, ite_eq_left rfl,
      show bytes 0#64 [] = emp from by unfold bytes; exact (eq_nil_At 0#64).symm]
    dsimp only [arenaMem] at hm0; rw [sep_emp, sep_emp] at hm0
    have hReg := sep_mono (P := Eq ((List.replicate sfSlabLen 0).At slabPtr))
      (P' := region slabPtr sfSlabLen)
      (fun _ hr => ⟨List.replicate sfSlabLen 0, List.length_replicate, hr.symm⟩)
      (by unfold bytes; fperm hm0 :
        (Eq ((List.replicate sfSlabLen 0).At slabPtr) ⋆ bytes filePtr ins[0]!) m0)
    fperm hReg
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0
    have hmNull : (region slabPtr (BitVec.ofNat 64 sfSlabLen).toNat ⋆
        (if (0#64 : BitVec 64) = 0#64 then emp
         else fun m => ∃ old : BitVec 64, cell64 0#64 old m) ⋆ bytes 0#64 ins[0]!) m0 := by
      rw [show bytes 0#64 [] = emp from by unfold bytes; exact (eq_nil_At 0#64).symm] at hmPlain
      fperm hmPlain
    have hWp := lk_sf_check_arena_native_nullFile_wp deps modeV ro hL1Le hndRt
      (inLen := BitVec.ofNat 64 ins[0]!.length) (mvPtr := 0#64) hmNull
    refine wpRoInd_mono ?_ (fun _ _ _ _ h => h) _ m0 hWp
    rintro ⟨rc64, ⟨⟩⟩ m' ⟨hrcNe, _⟩
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfUnivStepNativePostCastB
    rw [Array.getElem?_eq_getElem (by omega)]
    exact fun _ h0 => absurd h0 hrcNe
  · refine lkSfArenaNative_wp_of_modeVSpec deps hS api hL2Sub modeV ro hL1Le hndRt hfl hsc ?_
    refine lkSfModeVArenaSpec_joint_castB_zone (CanonAxOk := CanonAxOk)
      (MvTcInv := fun _ _ _ _ => True) (pCb := 0#64) (pExec := 0#64)
      deps hSP hS modeV ro hL1Le hndRt hTc hfp0 hBsFit (by decide)
      (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h)
      hEnvInit hTcInit (fun h => absurd rfl h) (fun h => absurd rfl h)
      (fun _ => hSafeIn _) (fun h => absurd rfl h) hmPlain
      fun rc64 _ m' _ hSnd _ => ?_
    refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
    unfold sfUnivStepNativePostCastB; rw [Array.getElem?_eq_getElem (by omega)]
    intro hPol h0
    obtain ⟨ds, hdec, budSub', bud', oc', lkenv', env', h1, h2, h3, h4, h5⟩ :=
      hSnd (by rw [getElem!_pos ins 0 (by omega)]; exact hPol) h0
    exact ⟨ds, budSub', bud', oc', lkenv', env',
      by rwa [getElem!_pos ins 0 (by omega)] at hdec, h1, h2, h3, h4, h5⟩

/-! ## 5. Concrete Positive Finite-`Mem 64` Non-Vacuity Witnesses & `100%` `#assert_std3` -/

/-- Positive concrete witness uniting general compiled-C0 `SF-3a`
(`sfRealC0AddDeclCoreExtEnvGen_compat`), Round-3 populated-cache `sfKeepMetaOnFrame_ctxSt`
(over `SfTcStateOwnedZoneMem`, ZERO `sfTcStateInitMem`!), and `SF-3a`'s non-empty ST-refcount
+ live-`opsPtr`/`envPtr`/`ctxPtr` + live-`.mpz` `sfOpsDenEnvFramedWf`! -/
theorem nv_sfSnap_realC0_and_stRefcount_witness (ro : RoState) (Ψ : RoState → CodeSpecEnv)
    (rt pool envPtr st hooks ctxRaw opsRaw : BitVec 64) (RoFrame : Mem 64 → Prop) :
    AddDeclCoreExtCompat sfRealC0AddDeclCoreExtEnvGen ∧
    KeepMetaOnFrame rt
      (SfDeclStepExtFrame SfTcStateOwnedZoneMem sfScratchPad rt pool envPtr st hooks ctxRaw opsRaw
        RoFrame)
      (SfScratchOwned (sfScratchOwn rt) [(40#64, ctxRaw), (216#64, st)]) ∧
    ∃ (rtW opsW envW : BitVec 64) (addrs : LkTcCallbackAddrs) (H : LkHeapMap)
      (ExtF : Mem 64 → Prop) (m3 : Mem 64),
      sfOpsDenEnvFramedWf rtW addrs opsW H (fun p => p = 9#64) ExtF (fun _ => True) true m3
        envW {} := by
  obtain ⟨rtW, opsW, envW, _, _, _, _, addrs, H, _, ExtF, m3,
    _, _, _, _, _, _, _, _, _, _, _, hEnvTrue, _, _, _⟩ :=
    nv_sfOpsDen_stRefcount_liveOpsEnv_mpz_witness Ψ ro 0#64
  exact ⟨sfRealC0AddDeclCoreExtEnvGen_compat, sfKeepMetaOnFrame_ctxSt,
    rtW, opsW, envW, addrs, H, ExtF, m3, hEnvTrue⟩

/-- Positive concrete `Func.wpRoInd` Mode-V witness directly in **`sfCanonΓWithNb`** on finite
`nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob` (discharging `0` extra hyps!). -/
theorem nv_sfCanonΓWithNb_modeV_concrete_mem {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    (hCb : ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec) :
    let m0 := nvModeVArenaMem nvEmptyLksfBytes nvValidLkmvBlob
    (region 0x100000#64 sfSlabLen ⋆ cell64 0x140000#64 0#64 ⋆
      bytes 0x140008#64 nvEmptyLksfBytes ⋆ bytes 0x14001C#64 nvValidLkmvBlob) m0 ∧
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (0x100000#64, BitVec.ofNat 64 sfSlabLen, 0x140008#64,
        BitVec.ofNat 64 nvEmptyLksfBytes.length, 0x14001C#64, 0x140000#64, ()) m0
      (fun (rc64, ()) m' =>
        (∃ Rh, (cell64 0x140000#64 0#64 ⋆ Rh) m') ∧
        (rc64 = 0#64 → SfBytesSoundCastB8 nvEmptyLksfBytes ∧
          ∃ mvM, univDecodeModeVBlobPure nvValidLkmvBlob = some mvM))
      (fun _ _ _ _ => False) :=
  let ⟨h1, h2⟩ := nv_modeV_driver_ext_castB_direct_concrete_mem deps api hL2Sub true ro hL1Le hndRt
    hfl hsc hCb hEx
  ⟨h1, wpRoInd_sfCanonΓ_to_withNb deps ro bins h2⟩

end

/-! ## Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 SfSnapModeVStepSafeHyp
#assert_std3 SfSnapPlainStepSafeHyp
#assert_std3 sfUnivModeV_reduced_hbodySpec_withNb
#assert_std3 sfUnivModeV_reduced_hbodySpec_withNb_kissat
#assert_std3 sfUnivPlain_reduced_hbodySpec
#assert_std3 nv_sfSnap_realC0_and_stRefcount_witness
#assert_std3 nv_sfCanonΓWithNb_modeV_concrete_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpAll
