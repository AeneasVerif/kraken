/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Declaration-Loop & Stage-3 Total Safety (`SingleFile/UnivArenaTotalSafetyWpLoop`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E Track `SF-E2b` Stage-3 shard:

1. **Isolated Per-Declaration Total-Safety Obligation (`SfDeclStepTotalSafe`):**
   - Cleanly isolates one `lk_sf_check_decl_hooks` step over `lkDecodeModel.inv` + arbitrary
     mutable `LkDecodeEnvData` + arbitrary mutable `LkDecodeTcStateData` + optional `HookInv`
     (Plain `sfPlainHookInv` or Mode-V `lkDecodeModeVBlkInv`), handling BOTH `rc = 0#32` AND
     `rc ≠ 0#32` error/OOM exits!
2. **General Inductive Declaration-Loop Total Safety (`lkSfDeclLoopSpec_univ_total_safe`):**
   - Induction over arbitrary `ds : List LkDecl` (`i = 0 .. ds.length`), terminating safely on
     either early `rc ≠ 0#32` rejection/OOM OR full `ds.length`-decl completion!
3. **Universal Stage-3 Total Safety (`lkSfCheckDeclsHooksSpec`, `lkSfCheckFileFromEmptySpec`,
   `lkSfCheckFileModeVSpec`):**
   - Discharges every allocation (`envRaw`, `stRaw`, `blk`), OOM fallback, `lk_env_init`,
     `lkTcStateInitExtSpec`, `lkCpp0AccelHooksInitSpec`, `lkSfDeclLoopSpec`, optional `outHits`
     store (for BOTH `outHits = 0#64` and `outHits ≠ 0#64`), `lkTcStateDestroyExt_decode_any`,
     `lkEnvDestroyExt_decode_any`, and `c0MheapFreeSpec`! -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ExprMap
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.LocalCtx TypeChecker.LocalCtxProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.EngineWpState
open Accel.Hook.DispatchWp
open Decode Kernel Wp Wp2
open FullWpBadHdr FullWpL1Check FullWpL1Env2 FullWpDecode
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWp
open UnivAddDeclIndWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaTotalSafetyWpLoop leaked arch imports: {arch.toList}"

private theorem sep_tighten_l_lp {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ mA, (Eq mA ⋆ B) m ∧ A mA :=
  let ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp h; ⟨mA, sep_iff.mpr ⟨mA, mB, hu, hd, rfl, hB⟩, hA⟩

private theorem region64_to_env_lp {env : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region env 64 ⋆ R) m) :
    ∃ (es cap len tombs : BitVec 64) (qi tl : BitVec 32) (ver upEnv upGen : BitVec 64),
      (lkEnvFullMem env es cap len tombs qi tl ver upEnv upGen ⋆ R) m := by
  have s1 := sf_region_split (a := env) (n₁ := 32) (n₂ := 32) (by decide) hm
  have s2 := sf_region_split (a := env + 32#64) (n₁ := 4) (n₂ := 28) (by decide) (m := m)
    (by fperm s1)
  have s3 := sf_region_split (a := env + 36#64) (n₁ := 4) (n₂ := 24) (by decide) (m := m)
    (by simp only [BitVec.add_assoc] at s2; fperm s2)
  obtain ⟨qi, hq⟩ := sep_ex_l.mp (sep_mono (P := region (env + 32#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by simp only [BitVec.add_assoc] at s3; fperm s3))
  obtain ⟨tl, ht⟩ := sep_ex_l.mp (sep_mono (P := region (env + 36#64) 4)
    (fun _ h => region_to_cell_bits (b := 4) h) (by fperm hq))
  obtain ⟨a, ha, ham⟩ := sf_region_split_u64s (base := env) (n := 4) (m := m) (by decide)
    (by fperm ht)
  rcases a with _ | ⟨es, _ | ⟨cap, _ | ⟨len, _ | ⟨tombs, _ | _⟩⟩⟩⟩ <;> try (simp at ha)
  obtain ⟨b, hb, hbm⟩ := sf_region_split_u64s (base := env + 40#64) (n := 3) (m := m) (by decide)
    (by fperm ham)
  rcases b with _ | ⟨ver, _ | ⟨upEnv, _ | ⟨upGen, _ | _⟩⟩⟩ <;> try (simp at hb)
  refine ⟨es, cap, len, tombs, qi, tl, ver, upEnv, upGen, ?_⟩
  unfold lkEnvFullMem lkEnvStructMem; simp only [array64, sep_emp, BitVec.add_assoc] at hbm ⊢
  framecalc using hbm

private theorem region184_to_modeVBlkMid_lp {blk : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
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
  obtain ⟨cs, hcl, hca⟩ := sf_region_split_u64s (base := blk + 216#64) (n := 4) (m := m)
    (by decide) (by fperm h1)
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> try (simp at hcl)
  obtain ⟨us, hul, hua⟩ := sf_region_split_u64s (base := blk + 256#64) (n := 18) (m := m)
    (by decide) (by fperm hca)
  rcases us with _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ |
    ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ |
    ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> first | (simp at hul) | skip
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, ?_⟩
  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
  simp only [array64, sep_emp, BitVec.add_assoc] at hua ⊢; framecalc using hua

private theorem lkDecodeTcStateData_preserve_on_mem {d : LkDecodeTcStateData}
    {stA stB : DecodeSt} {stPtr rt pool envPtr : BitVec 64} {m : Mem 64}
    (hm : d.mem stA stPtr rt pool envPtr m)
    (hraw : ∀ q sz tk, q ∈ m → lkDecodeModel.rawLive stA q sz tk →
      lkDecodeModel.rawLive stB q sz tk) :
    d.mem stB stPtr rt pool envPtr m := by
  have hMap : ∀ {dM : LkDecodeExprMapData} {mp : BitVec 64} {P : Mem 64 → Prop},
      (dM.mem stA mp ⋆ P) m → (dM.mem stB mp ⋆ P) m := fun {dM mp P} hX => by
    refine dM.preserve (fun sz tk hne hl => hraw dM.es sz tk ?_ hl) hX
    exact sep_mem_of_left hX fun mx hM => by
      unfold LkDecodeExprMapData.mem at hM; rw [ite_eq_right hne] at hM
      cases htok : dM.tokEs with
      | none => rw [htok] at hM; exact False.elim hM
      | some allocSz =>
        rw [htok] at hM; rcases hM with ⟨hslen, hfit24, hlv, hsp⟩
        have hS : ((lkExprMapSlotsMem dM.es dM.slots ⋆
            lkDecodeModel.rawSlack dM.es (dM.cap.toNat * 24) allocSz) ⋆
            lkExprMapMem mp dM.es dM.cap dM.len) mx := by fperm hsp
        refine sep_mem_of_left hS fun _ hArr => ?_
        have hreg := sep_mono (P := lkExprMapSlotsMem dM.es dM.slots) (fun _ hs => by
          have go : ∀ (base : BitVec 64) (xs : List LkExprMapSlot) {mx : Mem 64},
              xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs mx →
              region base (xs.length * 24) mx := by
            intro base xs; induction xs generalizing base with
            | nil => intro _ _ h; simpa [lkExprMapSlotsMem, region_zero] using h
            | cons x xs' ih =>
              intro mx hfit h0
              simp only [lkExprMapSlotsMem, List.length_cons] at h0 hfit ⊢
              have hx : ∀ m1, x.atPtr base m1 → region base 24 m1 := fun m1 hx0 => by
                unfold LkExprMapSlot.atPtr at hx0
                have a0 := sep_mono (P := cell64 base x.key)
                  (fun _ h => cell_to_region (b := 8) h) (by fperm hx0)
                have a1 := sep_mono (P := cell64 (base + 8#64) x.val)
                  (fun _ h => cell_to_region (b := 8) h) (by fperm a0)
                have a2 := sep_mono (P := cell (t := i32) (base + 16#64) x.kh)
                  (fun _ h => cell_to_region (b := 4) h) (by fperm a1)
                have a3 := sep_mono (P := cell (t := i32) (base + 20#64) x.st)
                  (fun _ h => cell_to_region (b := 4) h) (by fperm a2)
                have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide)
                  (by fperm a3)
                have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide)
                  (by fperm m16)
                have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide)
                  (by rw [← sep_emp (p := region (base + 20#64) 4)]; fperm m20)
                rwa [sep_emp] at m24
              have h1 := sep_mono hx h0
              have h2 := sep_mono_r (fun _ hxs => ih (base + 24#64) (by omega) hxs) h1
              have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs'.length * 24)
                (n := (xs'.length + 1) * 24) (by omega) hfit
              rwa [← hmg]
          have hr := go dM.es dM.slots (by omega) hs; rwa [hslen] at hr) hArr
        exact lkDecodeRawLive_region_mem_base hlv hreg
  have hSet : ∀ {dS : LkDecodeExprPsetData} {sp : BitVec 64} {P : Mem 64 → Prop},
      (dS.mem stA sp ⋆ P) m → (dS.mem stB sp ⋆ P) m := fun {dS sp P} hX => by
    refine dS.preserve (fun sz tk hne hl => hraw dS.es sz tk ?_ hl) hX
    exact sep_mem_of_left hX fun mx hS0 => by
      unfold LkDecodeExprPsetData.mem at hS0; rw [ite_eq_right hne] at hS0
      cases htok : dS.tokEs with
      | none => rw [htok] at hS0; exact False.elim hS0
      | some allocSz =>
        rw [htok] at hS0; rcases hS0 with ⟨hslen, hfit32, hlv, hsp⟩
        have hS : ((lkExprPsetSlotsMem dS.es dS.slots ⋆
            lkDecodeModel.rawSlack dS.es (dS.cap.toNat * 32) allocSz) ⋆
            lkExprPsetMem sp dS.es dS.cap dS.len) mx := by fperm hsp
        refine sep_mem_of_left hS fun _ hArr => ?_
        have hreg := sep_mono (P := lkExprPsetSlotsMem dS.es dS.slots) (fun _ hs => by
          have go : ∀ (base : BitVec 64) (xs : List LkExprPsetSlot) {mx : Mem 64},
              xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs mx →
              region base (xs.length * 32) mx := by
            intro base xs; induction xs generalizing base with
            | nil => intro _ _ h; simpa [lkExprPsetSlotsMem, region_zero] using h
            | cons x xs' ih =>
              intro mx hfit h0
              simp only [lkExprPsetSlotsMem, List.length_cons] at h0 hfit ⊢
              have hx : ∀ m1, x.atPtr base m1 → region base 32 m1 := fun m1 hx0 => by
                unfold LkExprPsetSlot.atPtr at hx0
                have a0 := sep_mono (P := cell64 base x.a)
                  (fun _ h => cell_to_region (b := 8) h) (by fperm hx0)
                have a1 := sep_mono (P := cell64 (base + 8#64) x.b)
                  (fun _ h => cell_to_region (b := 8) h) (by fperm a0)
                have a2 := sep_mono (P := cell (t := i32) (base + 16#64) x.ha)
                  (fun _ h => cell_to_region (b := 4) h) (by fperm a1)
                have a3 := sep_mono (P := cell (t := i32) (base + 20#64) x.hb)
                  (fun _ h => cell_to_region (b := 4) h) (by fperm a2)
                have a4 := sep_mono (P := cell64 (base + 24#64) x.st)
                  (fun _ h => cell_to_region (b := 8) h) (by fperm a3)
                have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide)
                  (by fperm a4)
                have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide)
                  (by fperm m16)
                have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide)
                  (by fperm m20)
                have m32 := sf_region_merge (a := base) (n₁ := 24) (n₂ := 8) (by decide)
                  (by rw [← sep_emp (p := region (base + 24#64) 8)]; fperm m24)
                rwa [sep_emp] at m32
              have h1 := sep_mono hx h0
              have h2 := sep_mono_r (fun _ hxs => ih (base + 32#64) (by omega) hxs) h1
              have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs'.length * 32)
                (n := (xs'.length + 1) * 32) (by omega) hfit
              rwa [← hmg]
          have hr := go dS.es dS.slots (by omega) hs; rwa [hslen] at hr) hArr
        exact lkDecodeRawLive_region_mem_base hlv hreg
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h0 := hMap (by fperm hm : (d.c0.mem stA (stPtr + 40#64) ⋆ _) m)
  have h1 := hMap (by fperm h0 : (d.c1.mem stA (stPtr + 64#64) ⋆ _) m)
  have h2 := hMap (by fperm h1 : (d.c2.mem stA (stPtr + 88#64) ⋆ _) m)
  have h3 := hMap (by fperm h2 : (d.c3.mem stA (stPtr + 112#64) ⋆ _) m)
  have h4 := hMap (by fperm h3 : (d.c4.mem stA (stPtr + 136#64) ⋆ _) m)
  have h5 := hSet (by fperm h4 : (d.s0.mem stA (stPtr + 160#64) ⋆ _) m)
  have h6 := hSet (by fperm h5 : (d.s1.mem stA (stPtr + 184#64) ⋆ _) m)
  fperm h6

private theorem univPinArrayMem_mem_base_lp {pins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} (hpos : 1 ≤ pes.length) (hP : univPinArrayMem pins pes m) :
    pins ∈ m := by
  cases hpes : pes with
  | nil => rw [hpes] at hpos; simp at hpos
  | cons e0 rest =>
    rw [hpes] at hP; unfold univPinArrayMem univPinEntryMem at hP
    exact sep_mem_of_left hP fun _ h0 =>
      sep_mem_of_left h0 fun _ h1 =>
        sep_mem_of_left h1 fun _ h2 =>
          sep_mem_of_left h2 fun _ h3 =>
            sep_mem_of_left h3 fun _ hc => region_mem_base (by decide) (cell_to_region (b := 8) hc)

public section

/-! ## 1. Per-Declaration Total-Safety Obligation & Plain/Mode-V Hook Invariants -/

/-- Root bag of all non-null Mode-V header & pin-entry heap objects (`rsl, ev, roH, pm, cw, cs`
plus every `(name, expected)` pin entry pair). -/
@[expose] def sfModeVRootsBag (rsl ev roH pm cw cs : BitVec 64)
    (pes : List PinEntryTuple) : Bag :=
  bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
    (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
      (bagOfPins (pes.map fun e => (e.1, e.2.1))))))))

/-- Root-bag membership of all Mode-V header & pin-entry heap pointers inside `roots`. -/
@[expose] def SfModeVRootsIn (rsl ev roH pm cw cs : BitVec 64)
    (pes : List PinEntryTuple) (roots : Bag) : Prop :=
  ∀ q, 0 < sfModeVRootsBag rsl ev roH pm cw cs pes q → 0 < roots q

theorem modeVBlobDen_preserve_of_den {stA stB : DecodeSt}
    {rsl ev roH pm cw cs : BitVec 64} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {roots : Bag} (h : ModeVBlobDen lkDecodeModel stA rsl ev roH pm cw cs pes mvM)
    (hden : ∀ q v, 0 < roots q → lkDecodeModel.den stA q v → lkDecodeModel.den stB q v)
    (hsub : SfModeVRootsIn rsl ev roH pm cw cs pes roots) :
    ModeVBlobDen lkDecodeModel stB rsl ev roH pm cw cs pes mvM :=
  ModeVBlobDen.preserve (M := lkDecodeModel) (st' := (stB.1, stA.2)) h
    ⟨hden, fun _ _ _ hl => hl⟩ hsub

/-- **Universal Per-Declaration Total-Safety Obligation (`SfDeclStepTotalSafe`)**:
the single per-declaration obligation parameterizing universal arena total safety:
parameterized by loop-carried well-formedness invariants `EnvInv` and `TcInv` plus required
outer heap roots `needRoots` (`bagEmpty` for Plain, `sfModeVRootsBag ...` for Mode-V)!
For any supported declaration `d` satisfying `DeclPre d` rooted in `restRoots`, one call to
`S_decl(rt, 0#64, stRaw, declPtr, 1#32, hooks)` terminates safely for BOTH `rc = 0#32` and
`rc ≠ 0#32` (error/OOM), updating `envData`, `tcData`, and `HookInv` while preserving `EnvInv`,
`TcInv`, `lkDecodeModel.inv`, all outer roots `restRoots`, outer frame `F_frame`, and every
outer raw allocation (`envRaw`, `stRaw`, `KeepRawHook`, and every block owned by `F_frame`)! -/
@[expose] def SfDeclStepTotalSafe
    (S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (DeclPre : LkDecl → Prop)
    (EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop)
    (TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (needRoots : Bag)
    (rt hooks : BitVec 64)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop)
    (KeepRawHook : BitVec 64 → Prop) : Prop :=
  ∀ (envRaw stRaw declPtr : BitVec 64) (d : LkDecl)
    (st : DecodeSt) (restRoots hBag : Bag)
    (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
    (F_frame : Mem 64 → Prop) (m : Mem 64),
    rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 →
    SfSupportedDecl d → DeclPre d →
    EnvInv st envRaw envData → TcInv st stRaw envRaw tcData →
    (∀ q, 0 < needRoots q → 0 < restRoots q) →
    lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
    (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      HookInv st hBag ⋆ F_frame) m →
    lkCps S_decl (rt, 0#64, stRaw, declPtr, 1#32, hooks, ()) (fun (_rc, ()) m' =>
      ∃ (st' : DecodeSt) (ex' hBag' : Bag)
        (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨ ∀ mF, F_frame mF → q ∈ mF) ∧
        EnvInv st' envRaw envData' ∧ TcInv st' stRaw envRaw tcData' ∧
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag' restRoots)))) ⋆
          envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
          HookInv st' hBag' ⋆ F_frame) m') m

theorem SfDeclStepTotalSafe.mono_pre
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {P1 P2 : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hImp : ∀ d, P1 d → P2 d)
    (h : SfDeclStepTotalSafe S_decl P2 EnvInv TcInv needRoots rt hooks HookInv KeepRawHook) :
    SfDeclStepTotalSafe S_decl P1 EnvInv TcInv needRoots rt hooks HookInv KeepRawHook :=
  fun envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m h1 h2 h3 h4 h5 =>
    h envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m h1 h2 h3 h4 (hImp d h5)

/-- Frame-locality preservation condition for an abstract `HookInv` across outer root-preserving
allocations and outer raw frees (preserving both `den` on `hb + restRoots` and `rawLive` on
`mH`). -/
@[expose] def SfHookInvLocal (restRoots : Bag)
    (HookInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∀ {stA stB : DecodeSt} {hb : Bag} {mH : Mem 64},
    HookInv stA hb mH →
    LkDecodePreservesOn stA stB (bagAdd hb restRoots) (fun q => q ∈ mH) →
    HookInv stB hb mH

/-- Locality preservation condition for the Mode-V embedded `LkTcState` invariant `MvTcInv` across
outer root-preserving allocations/frees that preserve `d.bag` and raw allocations in `mTc`. -/
@[expose] def SfMvTcInvLocal (rt blk : BitVec 64)
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop) : Prop :=
  ∀ {stA stB : DecodeSt} {mvEnv : BitVec 64} {d : LkDecodeTcStateData} {mTc : Mem 64},
    d.mem stA blk rt 0#64 mvEnv mTc →
    MvTcInv stA blk mvEnv d →
    LkDecodePreservesOn stA stB d.bag (fun q => q ∈ mTc) →
    MvTcInv stB blk mvEnv d

/-- Plain-mode (`hooks = 0#64`) trivial hook-block invariant. -/
@[expose] def sfPlainHookInv : DecodeSt → Bag → Mem 64 → Prop :=
  fun _ hb m => hb = bagEmpty ∧ emp m

theorem sfPlainHookInv_local (restRoots : Bag) : SfHookInvLocal restRoots sfPlainHookInv :=
  fun h _ => h

/-- Quiescent mutable mid+tail (`232` B at `blk + 216 .. blk + 448`) of the `448`-byte Mode-V
hook block: holds `LkSfHookCfg`, `LkSfWpTrigger`, `LkSfModeVCtx`, and quiescent `LkAccelHooks`
(`inHook = 0#32`, `wpMode = 1#32`) with arbitrary `hits`, `misses`, `rejected`, and scratch! -/
@[expose] def lkDecodeModeVBlkMidMem (blk rsl ev roH pm cw cs pins np pCb pExec hits : BitVec 64) :
    Mem 64 → Prop :=
  fun m =>
    ∃ (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
      (misses rejected : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rejected) m

theorem lkDecodeModeVBlkMidMem_to_region232 {blk rsl ev roH pm cw cs pins np pCb pExec hits :
    BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆ R) m) :
    (region (blk + 216#64) 232 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms, rj,
    hmid⟩, hR⟩ := sep_iff.mp hm
  have hm0 := sep_iff.mpr ⟨m1, m2, hu, hd, hmid, hR⟩
  have h184 := lkSfModeVBlockMid_to_region184 (blk := blk) (m := m) (by fperm hm0)
  have h48 := lkAccelHooksMem_to_region48 (p := blk + 400#64) (m := m) (by fperm h184)
  have h232 := sf_region_merge (a := blk + 216#64) (n₁ := 184) (n₂ := 48) (by decide)
    (by simp only [BitVec.add_assoc]; fperm h48)
  fperm h232

/-- Mode-V (`hooks = blk + 400#64`) hook-block invariant over `blk` (`448` B) + `pins[0..np-1]`:
owns the embedded mutable `LkTcState` (`mvTc` at `blk + 0..216` with existential `mvEnv : BitVec
64` synced by `lk_sf_sync_ctx_env` and well-formedness predicate `MvTcInv`), quiescent
`lkDecodeModeVBlkMidMem` (`inHook = 0#32 ∧ wpMode = 1#32`), and read-only `univPinArrayMem pins
pes` backed by `ModeVBlobDen`! -/
@[expose] def lkDecodeModeVBlkInv
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (st : DecodeSt) (hBag : Bag) (m : Mem 64) : Prop :=
  1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
  ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
  ∃ (mvTc : LkDecodeTcStateData) (mvEnv hits : BitVec 64),
    hBag = mvTc.bag ∧
    MvTcInv st blk mvEnv mvTc ∧
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
     univPinArrayMem pins pes) m

theorem lkDecodeModeVBlkInv_local
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {restRoots : Bag}
    (hMvLoc : SfMvTcInvLocal rt blk MvTcInv)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots) :
    SfHookInvLocal restRoots
      (lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM) := by
  intro stA stB hb mH ⟨h1, h2, h3, h4, hDen, mvTc, mvEnv, hits, hEq, hMvInv, hmH⟩ hp
  subst hEq
  obtain ⟨m1, m2, hu, hd, hTc, hRest⟩ := sep_iff.mp (by fperm hmH :
    (mvTc.mem stA blk rt 0#64 mvEnv ⋆
      (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits ⋆
       univPinArrayMem pins pes)) mH)
  have hSubM : ∀ q, q ∈ m1 → q ∈ mH := fun q hq => by
    rw [← hu, union_eq, mem_union_iff]; exact Or.inl hq
  have hTc' := lkDecodeTcStateData_preserve_on_mem hTc fun q sz tk hq1 hl =>
    hp.2 q sz tk (hSubM q hq1) hl
  have hMvInv' : MvTcInv stB blk mvEnv mvTc :=
    hMvLoc hTc hMvInv (hp.mono (fun _ hq => bagAdd_pos_left hq) hSubM)
  have hDen' : ModeVBlobDen lkDecodeModel stB rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDen
      (fun q v hq hd' => hp.1 q v (bagAdd_pos_right hq) hd') hMvRoots
  refine ⟨h1, h2, h3, h4, hDen', mvTc, mvEnv, hits, rfl, hMvInv', ?_⟩
  have t := sep_iff.mpr ⟨m1, m2, hu, hd, hTc', hRest⟩
  fperm t

theorem lkDecodeModeVBlkInv_mem_base
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {st : DecodeSt} {hb : Bag} {mH : Mem 64} {q : BitVec 64}
    (h : lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM st hb mH)
    (hq : q = blk ∨ q = pins) :
    q ∈ mH := by
  rcases h with ⟨hnp1, _, _, hpesLen, _, mvTc, _, _, _, _, hm⟩
  rcases hq with rfl | rfl
  · exact sep_mem_of_left (by fperm hm : (mvTc.mem st q rt 0#64 _ ⋆ _) mH)
      fun _ htc => mvTc.mem_base htc
  · exact sep_mem_of_left (by fperm hm : (univPinArrayMem q pes ⋆ _) mH)
      fun _ hp => univPinArrayMem_mem_base_lp (by omega) hp

/-! ## 2. General Inductive Declaration-Loop Total Safety (`lkSfDeclLoopSpec`) -/

/-- **General Inductive Declaration-Loop Total Safety (`lkSfDeclLoopSpec_univ_total_safe`)**:
for ANY decoded stream `ds : List LkDecl` (`dPtrs.length = ds.length`) with `dPtrs` stored in
`array64 declsPtr dPtrs` and rooted in `restRoots`, if `S_decl` satisfies `SfDeclStepTotalSafe`,
then the ENTIRE `ds.length`-iteration `lkSfDeclLoopSpec` terminates safely (on EITHER early
`rc ≠ 0#32` error/OOM OR full `rc = 0#32` completion!) preserving `lkDecodeModel.inv`,
`envData'`, `tcData'`, `HookInv`, `F_frame`, `restRoots`, and outer raw allocations! -/
theorem lkSfDeclLoopSpec_univ_total_safe
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt envRaw stRaw declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    (hDeclM : SpecMono S_decl)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64) (hstNe : stRaw ≠ 0#64)
    (hStep : SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv needRoots rt hooks
      HookInv KeepRawHook)
    {fullPtrs : List (BitVec 64)} (hfit8 : fullPtrs.length * 8 < 2 ^ 64) :
    ∀ (idx : Nat) (remPtrs : List (BitVec 64)) (remDs : List LkDecl)
      (st0 : DecodeSt) (loopEx restRoots hBag : Bag)
      (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (F_rest : Mem 64 → Prop) (m : Mem 64) (K : Post [i32]),
      remPtrs = fullPtrs.drop idx → idx ≤ fullPtrs.length →
      (hlen : remPtrs.length = remDs.length) →
      (∀ d ∈ remDs, SfSupportedDecl d ∧ DeclPre d) →
      EnvInv st0 envRaw envData → TcInv st0 stRaw envRaw tcData →
      (∀ q, 0 < needRoots q → 0 < restRoots q) →
      (∀ (j : Nat) (hj : j < remDs.length),
        lkDecodeModel.denDecl st0 (remPtrs[j]'(hlen ▸ hj)) (remDs[j]'hj) ∧
        0 < restRoots (remPtrs[j]'(hlen ▸ hj))) →
      (lkDecodeModel.inv rt st0
          (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd loopEx restRoots)))) ⋆
        envData.mem st0 envRaw ⋆ tcData.mem st0 stRaw rt 0#64 envRaw ⋆
        HookInv st0 hBag ⋆ array64 declsPtr fullPtrs ⋆ F_rest) m →
      (∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
        (envDataF : LkDecodeEnvData) (tcDataF : LkDecodeTcStateData) (mF : Mem 64),
        LkDecodePreservesOn st0 stF restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ KeepRawHook q ∨
            ∀ mA, (array64 declsPtr fullPtrs ⋆ F_rest) mA → q ∈ mA) →
        (lkDecodeModel.inv rt stF
            (bagAdd exF (bagAdd envDataF.bag (bagAdd tcDataF.bag (bagAdd hBagF restRoots)))) ⋆
          envDataF.mem stF envRaw ⋆ tcDataF.mem stF stRaw rt 0#64 envRaw ⋆
          HookInv stF hBagF ⋆ array64 declsPtr fullPtrs ⋆ F_rest) mF →
        K (rc, ()) mF) →
      lkSfDeclLoopSpec S_decl rt 0#64 stRaw declsPtr hooks idx remPtrs m K := by
  intro idx remPtrs
  induction remPtrs generalizing idx with
  | nil =>
    intro remDs st0 loopEx restRoots hBag envData tcData F_rest m K _ _ _ _ _ _ _ _ hm hK
    dsimp only [lkSfDeclLoopSpec]
    have hbagEq : bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag (bagAdd loopEx restRoots))) =
        bagAdd loopEx (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) := by
      funext q; dsimp only [bagAdd]; omega
    rw [hbagEq] at hm
    exact hK 0#32 st0 loopEx hBag envData tcData m (LkDecodePreservesOn.refl _ _ _) hm
  | cons p ps ih =>
    intro remDs st0 loopEx restRoots hBag envData tcData F_rest m K
      hdrop hle hlen hAll hEnv0 hTc0 hNeed hDen hm hK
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
      have ⟨hSupD, hPreD⟩ := hAll d List.mem_cons_self
      have ⟨hDenD, hRootD⟩ := hDen 0 (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hDenD hRootD
      have hStepPre := hStep envRaw stRaw p d st0 (bagAdd loopEx restRoots) hBag
        envData tcData (array64 declsPtr fullPtrs ⋆ F_rest) m hrtNe henvNe hstNe
        hSupD hPreD hEnv0 hTc0 (fun q hq => bagAdd_pos_right (hNeed q hq))
        hDenD (bagAdd_pos_right hRootD) (by fperm hm)
      refine ⟨⟨_, hcell⟩, lkCps_mono hDeclM hStepPre fun ⟨rc, ⟨⟩⟩ m1 h1 => ?_⟩
      rcases h1 with ⟨st1, ex1, hBag1, envData1, tcData1, hp1, hEnv1, hTc1, hm1⟩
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
        exact hK rc st1 (bagAdd ex1 loopEx) hBag1 envData1 tcData1 m1 hp1R (by fperm hm1)
      · rw [ite_eq_right hrc]
        have hbag1b : bagAdd ex1 (bagAdd envData1.bag (bagAdd tcData1.bag
            (bagAdd hBag1 (bagAdd loopEx restRoots)))) =
            bagAdd envData1.bag (bagAdd tcData1.bag
              (bagAdd hBag1 (bagAdd (bagAdd ex1 loopEx) restRoots))) := by
          funext q; dsimp only [bagAdd]; omega
        rw [hbag1b] at hm1
        exact ih (idx + 1) ds st1 (bagAdd ex1 loopEx) restRoots hBag1 envData1 tcData1 F_rest m1 K
          hpsEq (by omega) (by simpa using hlen)
          (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) hEnv1 hTc1 hNeed
          (fun j hj => by
            have ⟨hdj, hrj⟩ := hDen (j + 1) (Nat.succ_lt_succ hj)
            exact ⟨hp1R.1 _ _ hrj hdj, hrj⟩)
          (by fperm hm1)
          (fun rcF stF exF hBagF envDataF tcDataF mF hpF hmF =>
            hK rcF stF exF hBagF envDataF tcDataF mF (hp1R.trans hpF) hmF)

/-! ## 3. Universal Stage-3 File & Mode-V Check Total Safety -/

/-- **Universal `lkSfCheckDeclsHooksSpec` Total Safety**:
handles `c0_mheap_malloc(216)` OOM, `lkTcStateInitExtSpec` OOM, arbitrary-length
`lkSfDeclLoopSpec`, `lkTcStateDestroyExt_decode_any`, and `c0_mheap_free(stRaw)`! -/
theorem lkSfCheckDeclsHooksSpec_univ_total_safe
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt envRaw declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots hBag : Bag} {envData : LkDecodeEnvData}
    {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDeclM : SpecMono S_decl) (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64) (henvNe : envRaw ≠ 0#64)
    (hEnvPres : ∀ st, lkDecodeModel.PreservesRoots st0 st envData.bag → EnvInv st envRaw envData)
    (hTcInit : ∀ (st : DecodeSt) (stRaw nm : BitVec 64), stRaw ≠ 0#64 → EnvInv st envRaw envData →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)))
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hStep : SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv needRoots rt hooks
      HookInv KeepRawHook)
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d ∧ DeclPre d)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 (bagAdd envData.bag (bagAdd hBag restRoots)) ⋆
      envData.mem st0 envRaw ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag)
      (envDataF : LkDecodeEnvData) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = envRaw ∨ KeepRawHook q ∨
          (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd envDataF.bag (bagAdd hBagF restRoots))) ⋆
        envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF →
      Q (rc, ()) mF) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      lkTcStateDestroyExtSpec S_decl
      (rt, 0#64, envRaw, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False) := by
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
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd envDataF.bag (bagAdd hBagF restRoots))) ⋆
        envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mF →
      Q (rc, ()) mF := by
    intro rc stF exF hBagF envDataF mF hpF hmF
    have hmOpt := hPackOpt stF dPtrs
      (lkDecodeModel.inv rt stF _ ⋆ envDataF.mem stF envRaw ⋆ HookInv stF hBagF ⋆ F_outer) mF
      rfl (fun t hlv => hpF.2 declsPtr (dPtrs.length * 8) t
        (Or.inr (Or.inr (Or.inl ⟨hlv.2.1, rfl⟩))) hlv) (by fperm hmF)
    exact hQ rc stF exF hBagF envDataF mF hpF (by fperm hmOpt)
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, henvNe⟩)]
  obtain ⟨R0, hup0⟩ := envData.upEnv_zero (by fperm hm0 : (envData.mem st0 envRaw ⋆ _) m0)
  refine ⟨0#64, R0, hup0, ?_⟩
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64), ite_eq_right hNotNullDecl]
  -- Allocate 216 B `stRaw`
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, bagAdd envData.bag (bagAdd hBag restRoots),
    envData.mem st0 envRaw ⋆ HookInv st0 hBag ⋆ array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer,
    by fperm hmArr0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mH, hmO1, hH0⟩ := sep_tighten_l_lp (by fperm hmO : (HookInv st0 hBag ⋆ _) mO)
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
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))) hmO2,
    fun stRaw st1 tokS m1 hstNe hp1 hStLive hStFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hstNe]
  rw [show (216#64 : BitVec 64).toNat = 216 from rfl] at hStLive hm1
  have h1Env := envData.preserve (fun sz tk _ hl => hp1.2 _ sz tk hl)
    (by fperm hm1 : (envData.mem st0 envRaw ⋆ _) m1)
  obtain ⟨mH1, h1H, hH1⟩ := sep_tighten_l_lp (by fperm h1Env : (HookInv st0 hBag ⋆ _) m1)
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
      (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
        region stRaw 216 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
        envDataT.mem stT envRaw ⋆ HookInv stT hBagT ⋆
        array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer) mT →
      lkCps c0MheapFreeSpec (rt, stRaw, ()) (fun () mF => Q (rc, ()) mF) mT := by
    intro rc stT exT hBagT envDataT mT hpT hmT
    have hStLiveT := hpT.2 stRaw 216 tokS (Or.inr (Or.inl rfl)) hStLive
    obtain ⟨mHT, hmTH, hHT⟩ := sep_tighten_l_lp (by fperm hmT : (HookInv stT hBagT ⋆ _) mT)
    have hStNeEnv : envDataT.es ≠ 0#64 → envDataT.es ≠ stRaw := fun hes => by
      have hsep : (region stRaw 216 ⋆ (envDataT.mem stT envRaw ⋆
          (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
           lkDecodeModel.rawSlack stRaw 216 tokS ⋆ HookInv stT hBagT ⋆
           array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer))) mT := by fperm hmT
      symm
      refine sep_disjoint_mem_ne hsep (fun _ hr => region_mem_base (by decide) hr) fun _ hR =>
        sep_mem_of_left hR fun mE hE => ?_
      unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hes] at hE
      cases htk : envDataT.tokEs with
      | none => rw [htk] at hE; exact False.elim hE
      | some aSz =>
        rw [htk] at hE; rcases hE with ⟨hslen, hlv, hsp⟩
        have hS : ((lkEnvSlots envDataT.es envDataT.slots ⋆
            lkDecodeModel.rawSlack envDataT.es (envDataT.cap.toNat * 32) aSz) ⋆
            lkEnvFullMem envRaw envDataT.es envDataT.cap envDataT.len envDataT.tombs envDataT.qi
              envDataT.tl envDataT.ver 0#64 envDataT.upGen) mE := by fperm hsp
        refine sep_mem_of_left hS fun _ hA => ?_
        have hreg := sep_mono (P := lkEnvSlots envDataT.es envDataT.slots) (fun _ hs => by
          have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
          have hr := lkEnvSlots_to_region envDataT.es envDataT.slots (by omega) hs
          rwa [hslen] at hr) hA
        exact lkDecodeRawLive_region_mem_base hlv hreg
    have hStNeH : ∀ q, q ∈ mHT → q ≠ stRaw := fun q hq => by
      symm
      have hsep : (region stRaw 216 ⋆ (Eq mHT ⋆
          (lkDecodeModel.inv rt stT (bagAdd exT (bagAdd envDataT.bag (bagAdd hBagT restRoots))) ⋆
           lkDecodeModel.rawSlack stRaw 216 tokS ⋆ envDataT.mem stT envRaw ⋆
           array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer))) mT := by fperm hmTH
      exact sep_disjoint_mem_ne hsep (fun _ hr => region_mem_base (by decide) hr)
        (fun _ hR => sep_mem_of_left hR fun _ heq => heq ▸ hq)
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
    exact hRetOpt rc stF exT hBagT envDataT mF hpAll hmF'
  -- Initialize `LkTcState` at `stRaw`
  refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := envData.ver)
    (roots := bagAdd envData.bag (bagAdd hBag restRoots)) (Or.inr ⟨_, hEnvVer⟩) hm1'
    (fun stO exO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mHO, hmOH, hHO⟩ := sep_tighten_l_lp (by fperm hmO : (HookInv st1 hBag ⋆ _) mO)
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
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))) hmO2)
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
      obtain ⟨mH2, hm2H, hH2⟩ := sep_tighten_l_lp (by fperm hm2Tc : (HookInv st1 hBag ⋆ _) m2)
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
      have hEnv2 : EnvInv st2 envRaw envData :=
        hEnvPres st2 ((hp1.mono fun _ hq => bagAdd_pos_left hq).trans
          (hp2.mono fun _ hq => bagAdd_pos_left hq))
      have hTc2 : TcInv st2 stRaw envRaw tc0 := hTcInit st2 stRaw nm hstNe hEnv2 hNmDen
      -- Run the general inductive declaration loop!
      refine lkSfDeclLoopSpec_univ_total_safe hDeclM hrtNe henvNe hstNe hStep hfit8
        0 dPtrs ds st2 bagEmpty restRoots hBag envData tc0
        (lkDecodeModel.rawSlack stRaw 216 tokS ⋆ Popt ⋆ F_outer) m2 _
        (by simp) (Nat.zero_le _) hdLen hAll hEnv2 hTc2 hNeed
        (fun j hj => let ⟨hdj, hrj⟩ := hDen j hj; ⟨hp02.1 _ _ hrj hdj, hrj⟩)
        hmLoop0 fun rc st3 ex3 hBag3 envData3 tcData3 m3 hp3 hm3 => ?_
      -- Destroy arbitrary mutated `tcData3` at `stRaw`!
      obtain ⟨mH3, hm3H, hH3⟩ := sep_tighten_l_lp (by fperm hm3 : (HookInv st3 hBag3 ⋆ _) m3)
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
            array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX) fun mE hE => by
          unfold LkDecodeEnvData.mem at hE; rw [ite_eq_right hes] at hE
          cases htk : envData3.tokEs with
          | none => rw [htk] at hE; exact False.elim hE
          | some aSz =>
            rw [htk] at hE; rcases hE with ⟨hslen, hlv, hsp⟩
            have hS : ((lkEnvSlots envData3.es envData3.slots ⋆
                lkDecodeModel.rawSlack envData3.es (envData3.cap.toNat * 32) aSz) ⋆
                lkEnvFullMem envRaw envData3.es envData3.cap envData3.len envData3.tombs
                  envData3.qi envData3.tl envData3.ver 0#64 envData3.upGen) mE := by fperm hsp
            refine sep_mem_of_left hS fun _ hA => ?_
            have hreg := sep_mono (P := lkEnvSlots envData3.es envData3.slots) (fun _ hs => by
              have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
              have hr := lkEnvSlots_to_region envData3.es envData3.slots (by omega) hs
              rwa [hslen] at hr) hA
            exact lkDecodeRawLive_region_mem_base hlv hreg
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
                refine Or.inr fun mX hmX =>
                  sep_mem_of_left (by dsimp only [Ftc] at hmX; fperm hmX :
                    (envData3.mem st3 q ⋆ (Eq mH3 ⋆ lkDecodeModel.rawSlack stRaw 216 tokS ⋆
                      array64 declsPtr dPtrs ⋆ Popt ⋆ F_outer)) mX) fun mE hE => ?_
                unfold LkDecodeEnvData.mem at hE; by_cases hes : envData3.es = 0#64
                · rw [ite_eq_left hes] at hE
                  exact region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hE.2.2)
                · rw [ite_eq_right hes] at hE
                  cases htk : envData3.tokEs with
                  | none => rw [htk] at hE; exact False.elim hE
                  | some aSz =>
                    rw [htk] at hE
                    exact sep_mem_of_left (by fperm hE.2.2 :
                      (lkEnvFullMem q envData3.es envData3.cap envData3.len envData3.tombs
                        envData3.qi envData3.tl envData3.ver 0#64 envData3.upGen ⋆
                       (lkEnvSlots envData3.es envData3.slots ⋆
                        lkDecodeModel.rawSlack envData3.es (envData3.cap.toNat * 32) aSz)) mE)
                      fun _ hf => region_mem_base (by decide) (lkEnvFullMem_to_region64_d2 hf)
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
      exact hFreeSt rc st4 (bagAdd ex4 ex3) hBag3 envData3 m4 hp14 hm4')

/-- **Universal `lkSfCheckFileFromEmptySpec` Total Safety**:
allocates `envRaw` (handling OOM), initializes empty `LkEnv`, runs
`lkSfCheckDeclsHooksSpec_univ_total_safe`, destroys arbitrary final `LkEnv` via
`lkEnvDestroyExt_decode_any`, and frees `envRaw`! -/
theorem lkSfCheckFileFromEmptySpec_univ_total_safe
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {needRoots : Bag} {rt declsPtr hooks : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {KeepRawHook : BitVec 64 → Prop}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots hBag : Bag}
    {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDeclM : SpecMono S_decl) (hHookLoc : SfHookInvLocal restRoots HookInv)
    (hHookMem : ∀ st hb mH q, HookInv st hb mH → KeepRawHook q → q ∈ mH)
    (hrtNe : rt ≠ 0#64)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hNeed : ∀ q, 0 < needRoots q → 0 < restRoots q)
    (hStep : SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv needRoots rt hooks
      HookInv KeepRawHook)
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d ∧ DeclPre d)
    (hDen : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 (bagAdd hBag restRoots) ⋆ HookInv st0 hBag ⋆
      optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (stF : DecodeSt) (exF hBagF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => KeepRawHook q ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
          ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF (bagAdd hBagF restRoots)) ⋆ HookInv stF hBagF ⋆
        optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ F_outer) mF →
      Q (rc, ()) mF) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec lkEnvDestroyExtSpec
      (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        lkTcStateDestroyExtSpec S_decl)
      (rt, 0#64, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps]
  rw [ite_eq_right hrtNe]
  refine lkDecodeInv_mheap_malloc ⟨by decide, st0, bagAdd hBag restRoots,
    HookInv st0 hBag ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ F_outer,
    by fperm hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      obtain ⟨mHO, hmOH, hHO⟩ := sep_tighten_l_lp (by fperm hmO : (HookInv st0 hBag ⋆ _) mO)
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
        (LkDecodePreservesOn.of_preservesRoots (hpO.mono fun _ hq => bagAdd_pos_right hq)) hmO2,
    fun envRaw st1 tokE m1 henvNe hp1 hEnvLive hEnvFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right henvNe]
  rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hEnvLive hm1
  obtain ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, hm1E⟩ :=
    region64_to_env_lp (env := envRaw) (m := m1) (by fperm hm1)
  refine ⟨es0, c0, l0, t0, q0, tl0, v0, u0, g0, _, by fperm hm1E, fun m2 hm2 => ?_⟩
  have hm2Env := sep_mono
    (P := lkEnvFullMem envRaw 0#64 0#64 0#64 0#64 256#32 0#32 0#64 0#64 0#64)
    (fun _ h => LkDecodeEnvData.empty_mem st1 h) hm2
  obtain ⟨mH1, hm2H, hH1⟩ := sep_tighten_l_lp (by fperm hm2Env : (HookInv st0 hBag ⋆ _) m2)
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
  refine lkSfCheckDeclsHooksSpec_univ_total_safe (EnvInv := EnvInv) (TcInv := TcInv)
    (needRoots := needRoots) (HookInv := HookInv) (KeepRawHook := KeepRawHook)
    hDeclM hHookLoc hHookMem hrtNe henvNe
    (fun st _ => hEnvInit st envRaw henvNe)
    (fun st stRaw nm hstNe _ hNmDen => hTcInit st stRaw envRaw nm hstNe henvNe hNmDen)
    hNeed hStep hdLen hmax hAll
    (fun i hi => let ⟨hdi, hri⟩ := hDen i hi; ⟨hp1.1 _ _ (bagAdd_pos_right hri) hdi, hri⟩)
    hm2' fun rc st2 ex2 hBag2 envData2 m3 hp2 hm3 => ?_
  -- Destroy arbitrary mutated `envData2` at `envRaw`, then free `envRaw`!
  obtain ⟨mH2, hm3H, hH2⟩ := sep_tighten_l_lp (by fperm hm3 : (HookInv st2 hBag2 ⋆ _) m3)
  have hbag2 : bagAdd ex2 (bagAdd envData2.bag (bagAdd hBag2 restRoots)) =
      bagAdd envData2.bag (bagAdd ex2 (bagAdd hBag2 restRoots)) := by
    funext q; dsimp only [bagAdd]; omega
  rw [hbag2] at hm3H
  let Fenv := Eq mH2 ⋆ optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
    lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer
  have hDeclInFenv : declsPtr ≠ 0#64 → ∀ mX, Fenv mX → declsPtr ∈ mX := fun hdpNe mX hmX =>
    sep_mem_of_left (by dsimp only [Fenv] at hmX; fperm hmX :
      (optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
        (Eq mH2 ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer)) mX) fun _ hOpt => by
      unfold optRawArray64 at hOpt
      by_cases h0 : dPtrs.length = 0
      · rw [ite_eq_left h0] at hOpt; exact absurd hOpt.1 hdpNe
      · rw [ite_eq_right h0] at hOpt
        cases htk : tokD with
        | none => rw [htk] at hOpt; exact False.elim hOpt
        | some _ =>
          rw [htk] at hOpt
          exact sep_mem_of_left hOpt.2.2 fun _ ha => array64_mem_base (by omega) ha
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
  have hEnvNeH : ∀ q, q ∈ mH2 → q ≠ envRaw := fun q hq => by
    symm
    have hsep : (region envRaw 64 ⋆ (Eq mH2 ⋆
        (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd ex2 (bagAdd hBag2 restRoots))) ⋆
         optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆
         lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer))) m4 := by
      dsimp only [Fenv] at hm4; fperm hm4
    exact sep_disjoint_mem_ne hsep (fun _ hr => region_mem_base (by decide) hr)
      (fun _ hR => sep_mem_of_left hR fun _ heq => heq ▸ hq)
  have hEnvNeDecl : declsPtr ≠ 0#64 → declsPtr ≠ envRaw := fun hdpNe => by
    symm
    have hsep : (region envRaw 64 ⋆ (optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
        (lkDecodeModel.inv rt st3 (bagAdd ex3 (bagAdd ex2 (bagAdd hBag2 restRoots))) ⋆
         Eq mH2 ⋆ lkDecodeModel.rawSlack envRaw 64 tokE ⋆ F_outer))) m4 := by fperm hm4Opt
    exact sep_disjoint_mem_ne hsep (fun _ hr => region_mem_base (by decide) hr)
      (fun _ hR => sep_mem_of_left hR fun _ hOpt => by
        unfold optRawArray64 at hOpt
        by_cases h0 : dPtrs.length = 0
        · rw [ite_eq_left h0] at hOpt; exact absurd hOpt.1 hdpNe
        · rw [ite_eq_right h0] at hOpt
          cases htk : tokD with
          | none => rw [htk] at hOpt; exact False.elim hOpt
          | some _ =>
            rw [htk] at hOpt
            exact sep_mem_of_left hOpt.2.2 fun _ ha => array64_mem_base (by omega) ha)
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
  exact hQ rc st4 (bagAdd ex3 ex2) hBag2 m5 hpAll hm5'

/-- **Universal `lkSfCheckFileModeVSpec` Total Safety**:
allocates `blk` (`448` B, handling OOM), initializes Mode-V `LkTcState` at `blk` (handling OOM,
exposing `_kernel_fresh` denotation for `MvTcInv`), populates `LkSfHookCfg`/`LkSfWpTrigger`/
`LkSfModeVCtx`, calls `lk_cpp0_accel_hooks_init`, runs `lkSfCheckFileFromEmptySpec_univ_total_safe`
with `univPinArrayMem pins pes` + `ModeVBlobDen` + `SfModeVRootsIn` + existential `mvEnv` inside
Mode-V `HookInv`, stores final `hits` to `outHits`, destroys arbitrary final Mode-V `LkTcState`
at `blk` (for arbitrary `mvEnv`), and frees `blk` while preserving `pins` and `F_outer`! -/
theorem lkSfCheckFileModeVSpec_univ_total_safe {ro : RoState}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt declsPtr mvPtr outHits pCb pExec rsl ev roH pm cw cs pins np : BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots : Bag} {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDeclM : SpecMono S_decl) (hrtNe : rt ≠ 0#64) (hmvNe : mvPtr ≠ 0#64)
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
    (hStep : ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
        rt (blk + 400#64)
        (lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
        (fun q => q = blk ∨ q = pins))
    (hdLen : dPtrs.length = ds.length) (hmax : ds.length ≤ 65536)
    (hAll : ∀ d ∈ ds, SfSupportedDecl d ∧ DeclPre d)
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
          lkTcStateDestroyExtSpec S_decl))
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
        (by rw [bagAdd_empty_left]; fperm hmOOpt),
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
      (lkDecodeModel.inv rt stT (bagAdd exT restRoots) ⋆ region blk 448 ⋆
        lkDecodeModel.rawSlack blk 448 tokB ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆
        optRawArray64 lkDecodeModel stT declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits0) ⋆ F_outer) mT →
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () mF => Q (rc32, ()) mF) mT := by
    intro rc32 hits0 stT exT mT hpT hmT
    have hBlkLiveT := hpT.2 blk 448 tokB (Or.inl rfl) hBlkLive
    have hBlkNeDecl : declsPtr ≠ 0#64 → declsPtr ≠ blk := fun hdpNe => by
      symm
      have hsep : (region blk 448 ⋆ (optRawArray64 lkDecodeModel stT declsPtr dPtrs tokD ⋆
          (lkDecodeModel.inv rt stT (bagAdd exT restRoots) ⋆
           lkDecodeModel.rawSlack blk 448 tokB ⋆
           FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
           univPinArrayMem pins pes ⋆
           (if outHits = 0#64 then emp else cell64 outHits hits0) ⋆ F_outer))) mT :=
        by fperm hmT
      exact sep_disjoint_mem_ne hsep (fun _ hr => region_mem_base (by decide) hr)
        (fun _ hR => sep_mem_of_left hR fun _ hOpt => by
          unfold optRawArray64 at hOpt
          by_cases h0 : dPtrs.length = 0
          · rw [ite_eq_left h0] at hOpt; exact absurd hOpt.1 hdpNe
          · rw [ite_eq_right h0] at hOpt
            cases htk : tokD with
            | none => rw [htk] at hOpt; exact False.elim hOpt
            | some _ =>
              rw [htk] at hOpt
              exact sep_mem_of_left hOpt.2.2 fun _ ha => array64_mem_base (by omega) ha)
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
    exact hQ rc32 hits0 stF exT mF hpAll (by fperm hmFOpt)
  -- Initialize Mode-V `LkTcState` at `blk`
  refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := 0#64) (roots := restRoots)
    (Or.inl ⟨rfl, rfl⟩) hm1sp
    (fun stO exO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
        (by fperm hmO : (optRawArray64 lkDecodeModel st1 declsPtr dPtrs tokD ⋆ _) mO)
      have h400 := sf_region_merge (a := blk) (n₁ := 216) (n₂ := 184) (by decide) (by fperm hmOOpt)
      have h448 := sf_region_merge (a := blk) (n₁ := 400) (n₂ := 48) (by decide) (by fperm h400)
      exact hFreeBlk 15#32 0#64 stO exO mO
        (LkDecodePreservesOn.of_preservesRoots hpO) (by fperm h448))
    (fun nm st2 m2 hp2 hNmDen hm2 => by
      dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
        u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, hm2Mid⟩ :=
        region184_to_modeVBlkMid_lp (blk := blk) (m := m2) (by fperm hm2)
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
      -- Run `lkSfCheckFileFromEmptySpec_univ_total_safe` with Mode-V `HookInv`!
      refine lkSfCheckFileFromEmptySpec_univ_total_safe
        (EnvInv := EnvInv) (TcInv := TcInv) (needRoots := sfModeVRootsBag rsl ev roH pm cw cs pes)
        (HookInv := lkDecodeModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
          pes mvM)
        (KeepRawHook := fun q => q = blk ∨ q = pins) hDeclM
        (lkDecodeModeVBlkInv_local (hMvTcLoc blk hblkNe) hMvRoots)
        (fun stX hbX mH q hH hq => lkDecodeModeVBlkInv_mem_base hH hq)
        hrtNe hEnvInit hTcInit hMvRoots (hStep blk hblkNe) hdLen hmax hAll
        (fun i hi => let ⟨hdi, hri⟩ := hDen i hi; ⟨hp02.1 _ _ hri hdi, hri⟩)
        hm4Blk fun rc st3 ex3 hBag3 m5 hp3 hm5 => ?_
      -- Unpack Mode-V hook block & optionally store `hits` to `outHits`, then destroy `blk`!
      obtain ⟨mH3, hm5H, ⟨_, _, _, _, _, mvTc3, mvEnv3, hits3, rfl, _, hBlk3⟩⟩ :=
        sep_tighten_l_lp (by fperm hm5 :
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
            fun _ hOpt => by
            unfold optRawArray64 at hOpt
            by_cases h0 : dPtrs.length = 0
            · rw [ite_eq_left h0] at hOpt; exact absurd hOpt.1 hdpNe
            · rw [ite_eq_right h0] at hOpt
              cases htk : tokD with
              | none => rw [htk] at hOpt; exact False.elim hOpt
              | some _ =>
                rw [htk] at hOpt
                exact sep_mem_of_left hOpt.2.2 fun _ ha => array64_mem_base (by omega) ha
        have hPinsInFblk : ∀ mX, Fblk mX → pins ∈ mX := fun mX hmX =>
          sep_mem_of_left (by dsimp only [Fblk] at hmX; fperm hmX :
            (univPinArrayMem pins pes ⋆
              (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits3 ⋆
               optRawArray64 lkDecodeModel st3 declsPtr dPtrs tokD ⋆
               lkDecodeModel.rawSlack blk 448 tokB ⋆
               FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
               (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_outer)) mX)
            fun _ hP => univPinArrayMem_mem_base_lp (by omega) hP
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
        exact hFreeBlk rc hitsOut st4 (bagAdd ex4 ex3) m7 hp14 (by fperm hm7Opt)
      by_cases hoh : outHits = 0#64
      · rw [ite_eq_left hoh]; exact hDestroyBlk 0#64 m5 hm5U
      · rw [ite_eq_right hoh]
        rw [ite_eq_right hoh] at hm5U
        obtain ⟨mMid, hm5M, ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms, rj,
          hmid⟩⟩ := sep_tighten_l_lp (by fperm hm5U :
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

end

/-! ## 4. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfModeVRootsBag
#assert_std3 SfModeVRootsIn
#assert_std3 modeVBlobDen_preserve_of_den
#assert_std3 SfDeclStepTotalSafe
#assert_std3 SfDeclStepTotalSafe.mono_pre
#assert_std3 SfHookInvLocal
#assert_std3 SfMvTcInvLocal
#assert_std3 sfPlainHookInv
#assert_std3 sfPlainHookInv_local
#assert_std3 lkDecodeModeVBlkMidMem
#assert_std3 lkDecodeModeVBlkMidMem_to_region232
#assert_std3 lkDecodeModeVBlkInv
#assert_std3 lkDecodeModeVBlkInv_local
#assert_std3 lkDecodeModeVBlkInv_mem_base
#assert_std3 lkSfDeclLoopSpec_univ_total_safe
#assert_std3 lkSfCheckDeclsHooksSpec_univ_total_safe
#assert_std3 lkSfCheckFileFromEmptySpec_univ_total_safe
#assert_std3 lkSfCheckFileModeVSpec_univ_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
