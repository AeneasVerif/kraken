/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpLoop
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.StepSimp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Single-File Driver — `lk_sf_v2_check_file_mode_v_with_jit` Total Safety & Soundness
(`SingleFile/UnivV2DriverWpModeV`)

`0` ISA imports, `framecalc.check true`, `autoImplicit false`, `XPost := False`, `#assert_std3`,
`0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`:
1. Spatial invariant `lkSfV2ModeVBlkBodyInv` / `lkSfV2ModeVBlkInv` and `lkSfV2ModeVBlkInv_local`
   for the `(624 + tblCnt * 8)`-byte Mode-V+NativeBin block with explicit `jitExecFn` slot.
2. Total memory safety (`lkSfV2CheckFileModeVWithJitSpec_total_safe`, `XPost := False`, `0` leaks,
   arbitrary `jitExecFn`, arbitrary `.data.rel.ro` `tblCnt ≤ 1024`, writing `hits` to `outHits`).
3. Policy-free universal `WFStd3CastB` soundness (`lkSfV2CheckFileModeVWithJitSpec_castB_sound`).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpModeV

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.ProofsLeanObj Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs
open Env.QuotProofs
open TypeChecker.Spec
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Spec Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpDecode FullWpL1Check NativeBinWpCore
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclOwned
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileTcBase
open UnivSingleFileDeclLoop UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop
open scoped LeanQbe.T.FC

set_option framecalc.check true
set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DriverWpModeV leaked arch imports: {arch.toList}"

private theorem bv64_mul8_m (i : BitVec 64) (h : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem region_to_cell64_m {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem region_to_cell32_m {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ R) m) : ∃ v : BitVec 32, (cell (t := i32) p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 4) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem region_to_array64_m (p : BitVec 64) :
    ∀ (n : Nat) (_ : n * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64},
      (region p (n * 8) ⋆ R) m →
      ∃ xs : List (BitVec 64), xs.length = n ∧ (array64 p xs ⋆ R) m
  | 0, _, _, _, hm => ⟨[], rfl, by simpa [region_zero, array64_nil] using hm⟩
  | n + 1, hfit, R, m, hm => by
    have h8 : (n + 1) * 8 = 8 + n * 8 := by omega
    rw [h8, region_split (by omega : 8 + n * 8 ≤ 2 ^ 64)] at hm
    have h1 : (region p 8 ⋆ (region (p + 8#64) (n * 8) ⋆ R)) m := by fperm hm
    obtain ⟨v, h2⟩ := region_to_cell64_m h1
    obtain ⟨xs, hlen, h3⟩ := region_to_array64_m (p + 8#64) n (by omega)
      (R := cell64 p v ⋆ R) (by fperm h2)
    refine ⟨v :: xs, by simp [hlen], ?_⟩
    rw [array64_cons]; fperm h3

private theorem array64_to_region_m (p : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (_ : xs.length * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64},
      (array64 p xs ⋆ R) m → (region p (xs.length * 8) ⋆ R) m
  | [], _, _, _, hm => by simpa [region_zero, array64_nil] using hm
  | v :: xs, hfit, R, m, hm => by
    rw [array64_cons] at hm
    have h1 := sep_mono (P := cell64 p v) (fun _ hc => cell_to_region (b := 8) hc) (by fperm hm)
    have h2 := array64_to_region_m (p + 8#64) xs (by simp at hfit; omega)
      (R := region p 8 ⋆ R) (by fperm h1)
    have hlen : (v :: xs).length * 8 = 8 + xs.length * 8 := by simp [Nat.add_mul]; omega
    rw [hlen, region_split (by omega : 8 + xs.length * 8 ≤ 2 ^ 64)]; fperm h2

private theorem region16_to_actx_m (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ a0 a1 : BitVec 64, (lkSfV2AccelCtxMem p a0 a1 ⋆ R) m := by
  obtain ⟨xs, hlen, ha⟩ := region_to_array64_m p 2 (by decide) hm
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  refine ⟨a0, a1, ?_⟩
  unfold lkSfV2AccelCtxMem; simp only [array64_cons, array64_nil, sep_emp] at ha; fperm ha

private theorem region56_to_nbTrig_m (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 56 ⋆ R) m) :
    ∃ t0 t1 t2 t3 t4 t5 t6 : BitVec 64,
      (lkSfNativeBinTrigMem p t0 t1 t2 t3 t4 t5 t6 ⋆ R) m := by
  obtain ⟨xs, hlen, ha⟩ := region_to_array64_m p 7 (by decide) hm
  rcases xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  refine ⟨t0, t1, t2, t3, t4, t5, t6, ?_⟩
  unfold lkSfNativeBinTrigMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at ha
  fperm ha

private theorem region104_to_nbCtx_m (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 104 ⋆ R) m) :
    ∃ n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : BitVec 64,
      (lkSfNativeBinCtxMem p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 ⋆ R) m := by
  obtain ⟨xs, hlen, ha⟩ := region_to_array64_m p 13 (by decide) hm
  rcases xs with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ |
    ⟨n6, _ | ⟨n7, _ | ⟨n8, _ | ⟨n9, _ | ⟨n10, _ | ⟨n11, _ | ⟨n12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  refine ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, ?_⟩
  unfold lkSfNativeBinCtxMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at ha
  fperm ha

private theorem nbTrig_to_region56_m {p t0 t1 t2 t3 t4 t5 t6 : BitVec 64} {m : Mem 64}
    (hm : lkSfNativeBinTrigMem p t0 t1 t2 t3 t4 t5 t6 m) : region p 56 m := by
  have h1 : array64 p [t0, t1, t2, t3, t4, t5, t6] m := by
    unfold lkSfNativeBinTrigMem at hm
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    fperm hm
  have h2 := array64_to_region_m p [t0, t1, t2, t3, t4, t5, t6] (by simp) (R := emp)
    (by rwa [sep_emp])
  simpa [sep_emp] using h2

private theorem nbCtx_to_region104_m {p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : BitVec 64}
    {m : Mem 64} (hm : lkSfNativeBinCtxMem p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 m) :
    region p 104 m := by
  have h1 : array64 p [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] m := by
    unfold lkSfNativeBinCtxMem at hm
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]
    fperm hm
  have h2 := array64_to_region_m p [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
    (by simp) (R := emp) (by rwa [sep_emp])
  simpa [sep_emp] using h2

private theorem actx_to_region16_m {p a0 a1 : BitVec 64} {m : Mem 64}
    (hm : lkSfV2AccelCtxMem p a0 a1 m) : region p 16 m := by
  have h1 : array64 p [a0, a1] m := by
    unfold lkSfV2AccelCtxMem at hm; simp only [array64_cons, array64_nil, sep_emp]; exact hm
  have h2 := array64_to_region_m p [a0, a1] (by simp) (R := emp) (by rwa [sep_emp])
  simpa [sep_emp] using h2

private theorem region_624_split_m (blk : BitVec 64) (n : Nat) (hn : n ≤ 1024) :
    region blk (624 + n * 8) =
      (region blk 216 ⋆ region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
       region (blk + 448#64) 56 ⋆ region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
       region (blk + 624#64) (n * 8)) := by
  rw [region_split (by omega : 624 + n * 8 ≤ 2 ^ 64),
    show (624 : Nat) = 608 + 16 from rfl, region_split (by decide : 608 + 16 ≤ 2 ^ 64),
    show (608 : Nat) = 504 + 104 from rfl, region_split (by decide : 504 + 104 ≤ 2 ^ 64),
    show (504 : Nat) = 448 + 56 from rfl, region_split (by decide : 448 + 56 ≤ 2 ^ 64),
    show (448 : Nat) = 400 + 48 from rfl, region_split (by decide : 400 + 48 ≤ 2 ^ 64),
    show (400 : Nat) = 216 + 184 from rfl, region_split (by decide : 216 + 184 ≤ 2 ^ 64)]

private theorem region184_to_v2ModeV_init_m (blk : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region (blk + 216#64) 184 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
      (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64),
      (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆ R) m := by
  have hsp : (region (blk + 216#64) 32 ⋆ region (blk + 248#64) 48 ⋆
      region (blk + 296#64) 104 ⋆ R) m := by
    have h1 : region (blk + 216#64) 184 =
        (region (blk + 216#64) 32 ⋆ region (blk + 248#64) 48 ⋆ region (blk + 296#64) 104) := by
      rw [show (184 : Nat) = 80 + 104 from rfl, region_split (by decide : 80 + 104 ≤ 2 ^ 64),
        show (80 : Nat) = 32 + 48 from rfl, region_split (by decide : 32 + 48 ≤ 2 ^ 64),
        BitVec.add_assoc, BitVec.add_assoc,
        show (216#64 + 80#64 : BitVec 64) = 296#64 from rfl,
        show (216#64 + 32#64 : BitVec 64) = 248#64 from rfl]
    rw [h1] at hm; fperm hm
  obtain ⟨xsC, hlC, haC⟩ := region_to_array64_m (blk + 216#64) 4 (by decide) (by fperm hsp)
  rcases xsC with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> simp at hlC
  obtain ⟨xsT, hlT, haT⟩ := region_to_array64_m (blk + 248#64) 6 (by decide) (by fperm haC)
  rcases xsT with _ | ⟨tw0, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlT
  have htw0 : (region (blk + 248#64) 8 ⋆ (array64 (blk + 248#64 + 8#64) [t2, t3, t4, t5, t6] ⋆
      array64 (blk + 216#64) [c0, c1, c2, c3] ⋆ region (blk + 296#64) 104 ⋆ R)) m := by
    rw [array64_cons] at haT
    exact sep_mono (P := cell64 (blk + 248#64) tw0)
      (fun _ hc => cell_to_region (b := 8) hc) (by fperm haT)
  have h8 : region (blk + 248#64) 8 =
      (region (blk + 248#64) 4 ⋆ region (blk + 248#64 + 4#64) 4) :=
    region_split (by decide : 4 + 4 ≤ 2 ^ 64)
  rw [h8] at htw0
  obtain ⟨t0, ht0⟩ := region_to_cell32_m (p := blk + 248#64) (by fperm htw0)
  obtain ⟨t1, ht1⟩ := region_to_cell32_m (p := blk + 248#64 + 4#64) (by fperm ht0)
  obtain ⟨xsU, hlU, haU⟩ := region_to_array64_m (blk + 296#64) 13 (by decide) (by fperm ht1)
  rcases xsU with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ |
    ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlU
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, ?_⟩
  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at haU ⊢
  fperm haU

private theorem optRawArray64_mem_base_mv {st : DecodeSt} {declsPtr : BitVec 64}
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

private theorem sep_eq_det_mv {x : Mem 64} {B : Mem 64 → Prop}
    (hB : ∀ m1 m2, B m1 → B m2 → m1 = m2) {m1 m2 : Mem 64}
    (h1 : (Eq x ⋆ B) m1) (h2 : (Eq x ⋆ B) m2) : m1 = m2 :=
  sep_det (fun _ _ a b => a.symm.trans b) hB h1 h2

private theorem univPinArrayMem_mem_base_mv {pins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} (hpos : 1 ≤ pes.length) (hP : univPinArrayMem pins pes m) :
    pins ∈ m := by
  cases pes with
  | nil => simp at hpos
  | cons pe rest =>
    unfold univPinArrayMem univPinEntryMem at hP
    exact sep_mem_of_left (by fperm hP : (cell64 pins pe.1 ⋆ _) m) fun _ hc =>
      region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem lkSfModeVSpecMem_det_mv {p rsl ev roH pm cw cs pins np : BitVec 64}
    {en pad : BitVec 32} {m1 m2 : Mem 64}
    (h1 : lkSfModeVSpecMem p rsl ev roH pm cw cs pins np en pad m1)
    (h2 : lkSfModeVSpecMem p rsl ev roH pm cw cs pins np en pad m2) : m1 = m2 := by
  unfold lkSfModeVSpecMem cell64 cell at h1 h2
  repeat (
    obtain ⟨_, _, hu1, _, h1, ha1⟩ := sep_iff.mp h1
    obtain ⟨_, _, hu2, _, h2, ha2⟩ := sep_iff.mp h2
    rw [← hu1, ← hu2, ← ha1, ← ha2]; congr 1)
  exact h1.symm.trans h2

public section

/-! ## 1. Spatial Invariant for V2 Mode-V+JIT+NativeBin Block -/

/-- Exact spatial body invariant of the `(624 + tblCnt * 8)`-byte Mode-V + NativeBin block
allocated by `lk_sf_v2_check_file_mode_v_with_jit` (keeping explicit `jitExecFn`, `nbTbl`,
`tblCnt`, `sing_heads`, and `mvTc`). -/
@[expose] def lkSfV2ModeVBlkBodyInv
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (st : DecodeSt) (hBag : Bag) (m : Mem 64) : Prop :=
  ∃ (mvEnv : BitVec 64) (mvTc : LkDecodeTcStateData)
    (t0 t1 : BitVec 32) (t2 t3 t4 t5 t6 : BitVec 64)
    (orc obuf mrd fl rsv : BitVec 64)
    (nt0 nt1 nt2 nt3 nt4 nt5 nt6 : BitVec 64)
    (nmrd nfl nrsv : BitVec 64) (shs : List (BitVec 64)),
    hBag = mvTc.bag ∧
    MvTcInv st blk mvEnv mvTc ∧
    ModeVBlobDen lkDecodeModel st rsl ev roH pm cw cs pes mvM ∧
    shs.length = tblCnt.toNat ∧
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
     lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
     lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
     lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
       roH pm cw cs jitExecFn orc obuf mrd fl rsv ⋆
     lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
     lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
       (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
       roH pm cw nmrd nfl nrsv ⋆
     lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
     array64 (blk + 624#64) shs) m

/-- Full Mode-V+NativeBin hook invariant (body + `lkAccelHooksMem` at `blk + 400`). -/
@[expose] def lkSfV2ModeVBlkInv
    (MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop)
    (rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb jitExecFn : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (st : DecodeSt) (hBag : Bag) : Mem 64 → Prop :=
  lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
      pes mvM st hBag ⋆
   fun mH => ∃ hits misses rej : BitVec 64,
     lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH

theorem lkSfV2ModeVBlkInv_local
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb jitExecFn : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob} {restRoots : Bag}
    (hLoc : SfMvTcInvLocal rt blk MvTcInv)
    (hRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots) :
    SfHookInvLocal restRoots
      (lkSfV2ModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb jitExecFn
        pes mvM) := by
  intro stA stB hBag mH hH hp
  obtain ⟨mB, mA, hu, hd, hBody, hAcc⟩ := sep_iff.mp hH
  rcases hBody with ⟨mvEnv, mvTc, t0, t1, t2, t3, t4, t5, t6, orc, obuf, mrd, fl, rsv,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6, nmrd, nfl, nrsv, shs, rfl, hTcA, hDenA, hshL, hmB⟩
  obtain ⟨m1, m2, hu1, hd1, hTc, hRest⟩ := sep_iff.mp (by fperm hmB :
    (mvTc.mem stA blk rt 0#64 mvEnv ⋆
      (lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs jitExecFn orc obuf mrd fl rsv ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
       lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
         (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
         roH pm cw nmrd nfl nrsv ⋆
       lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
       array64 (blk + 624#64) shs)) mB)
  have hSubM : ∀ q, q ∈ m1 → q ∈ mH := fun q hq => by
    rw [← hu, union_eq, mem_union_iff]
    exact Or.inl (by rw [← hu1, union_eq, mem_union_iff]; exact Or.inl hq)
  have hTc' := lkDecodeTcStateData_preserve_on hTc fun q sz tk hq1 hl =>
    hp.2 q sz tk (hSubM q hq1) hl
  have hTcB : MvTcInv stB blk mvEnv mvTc :=
    hLoc hTc hTcA (hp.mono (fun _ hq => bagAdd_pos_left hq) hSubM)
  have hpDen : ModeVBlobDen lkDecodeModel stB rsl ev roH pm cw cs pes mvM :=
    modeVBlobDen_preserve_of_den hDenA
      (fun q v hq hv => hp.1 q v (bagAdd_pos_right hq) hv) hRoots
  have hmB' : (mvTc.mem stB blk rt 0#64 mvEnv ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        roH pm cw cs jitExecFn orc obuf mrd fl rsv ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
        (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
        roH pm cw nmrd nfl nrsv ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) shs) mB := by
    have t := sep_iff.mpr ⟨m1, m2, hu1, hd1, hTc', hRest⟩; fperm t
  exact sep_iff.mpr ⟨mB, mA, hu, hd,
    ⟨mvEnv, mvTc, t0, t1, t2, t3, t4, t5, t6, orc, obuf, mrd, fl, rsv,
     nt0, nt1, nt2, nt3, nt4, nt5, nt6, nmrd, nfl, nrsv, shs,
     rfl, hTcB, hpDen, hshL, hmB'⟩, hAcc⟩

/-! ## 2. Total Memory Safety (`XPost := False`, `0` Leaks) of `mode_v_with_jit` -/

private theorem mv_extract_hits_cont
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt blk mvPtr declsPtr outHits pCb nbTbl tblCnt jitExecFn rsl ev roH pm cw cs pins np :
      BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {bCap : Nat}
    {st5 : DecodeSt} {ex5 hBag5 restRoots : Bag} {F_outer : Mem 64 → Prop} {m5 : Mem 64}
    {K : Mem 64 → Prop}
    (hm5 : (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
      (lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
        pes mvM st5 hBag5 ⋆
       fun mH => ∃ hits misses rej : BitVec 64,
         lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
      (FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
       univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
       (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer)) m5)
    (hFinish : ∀ (hits : BitVec 64) (mF : Mem 64),
      (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
        lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
          pes mvM st5 hBag5 ⋆
        (fun mH => ∃ misses rej : BitVec 64,
          lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
        optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer) mF → K mF) :
    (if outHits = 0#64 then K m5
     else ∃ hits oldO Rh, (cell64 (blk + 424#64) hits ⋆ cell64 outHits oldO ⋆ Rh) m5 ∧
       ∀ m6, (cell64 (blk + 424#64) hits ⋆ cell64 outHits hits ⋆ Rh) m6 → K m6) := by
  let F_in : Mem 64 → Prop :=
    FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
    univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
    (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer
  obtain ⟨mH, mR5, hu5, hd5, ⟨hits, misses, rej, hAcc5⟩, hR5⟩ := sep_iff.mp (by fperm hm5 :
    ((fun mH => ∃ hits misses rej : BitVec 64,
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
     (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
      lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
        pes mvM st5 hBag5 ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ F_in)) m5)
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh]
    have hm5b : (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
        lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
          pes mvM st5 hBag5 ⋆
        (fun mH => ∃ misses rej : BitVec 64,
          lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
        optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer) m5 := by
      rw [ite_eq_left hoh]; dsimp only [F_in] at hR5; rw [ite_eq_left hoh] at hR5
      have h1 : ((fun mH => ∃ misses rej : BitVec 64,
          lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
          (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
           lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
             jitExecFn pes mvM st5 hBag5 ⋆
           optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
           FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
           univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
           emp ⋆ F_outer)) m5 :=
        sep_iff.mpr ⟨mH, mR5, hu5, hd5, ⟨misses, rej, hAcc5⟩, by fperm hR5⟩
      fperm h1
    exact hFinish hits m5 hm5b
  · rw [ite_eq_right hoh]
    have hAccUnf : (cell64 (blk + 424#64) hits ⋆
        (cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 408#64) (blk + 608#64) ⋆
         cell (t := i32) (blk + 416#64) 0#32 ⋆ cell (t := i32) (blk + 420#64) 1#32 ⋆
         cell64 (blk + 432#64) misses ⋆ cell64 (blk + 440#64) rej)) mH := by
      unfold lkAccelHooksMem at hAcc5
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hAcc5; fperm hAcc5
    dsimp only [F_in] at hR5; rw [ite_eq_right hoh] at hR5
    refine ⟨hits, 0#64,
      (cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 408#64) (blk + 608#64) ⋆
       cell (t := i32) (blk + 416#64) 0#32 ⋆ cell (t := i32) (blk + 420#64) 1#32 ⋆
       cell64 (blk + 432#64) misses ⋆ cell64 (blk + 440#64) rej) ⋆
      lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
      lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
        pes mvM st5 hBag5 ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
      FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
      univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
      F_outer,
      by have h1 := sep_iff.mpr ⟨mH, mR5, hu5, hd5, hAccUnf, hR5⟩; fperm h1,
      fun m6 hm6 => ?_⟩
    refine hFinish hits m6 ?_
    rw [ite_eq_right hoh]
    have h1 : (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
         lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
           jitExecFn pes mvM st5 hBag5 ⋆
         optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
         FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
         univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
         cell64 outHits hits ⋆ F_outer)) m6 := by
      unfold lkAccelHooksMem
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; fperm hm6
    have h2 := sep_mono
      (P := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej)
      (P' := fun mH => ∃ misses rej : BitVec 64,
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH)
      (fun _ h => ⟨misses, rej, h⟩) h1
    fperm h2

/-- Total memory safety (`XPost := False`, `0` leaks) of `lk_sf_v2_check_file_mode_v_with_jit`
over arbitrary `jitExecFn`, arbitrary `.data.rel.ro` table size `tblCnt ≤ 1024`, writing `hits`
to `outHits` and freeing the `624 + tblCnt * 8`-byte block with zero leaks! -/
theorem lkSfV2CheckFileModeVWithJitSpec_total_safe {ro : RoState}
    {S_decl : Spec [i64, i64, i64, i64, i32, i64] [i32]} {DeclPre : LkDecl → Prop}
    {EnvInv : DecodeSt → BitVec 64 → LkDecodeEnvData → Prop}
    {TcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {MvTcInv : DecodeSt → BitVec 64 → BitVec 64 → LkDecodeTcStateData → Prop}
    {rt declsPtr mvPtr jitExecFn outHits pCb nbTbl tblCnt rsl ev roH pm cw cs pins np : BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots : Bag} {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDeclM : SpecMono S_decl) (hrtNe : rt ≠ 0#64) (hmvNe : mvPtr ≠ 0#64)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntRo : ∃ pCnt : BitVec 64, ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      loadVal (roLoadMem ro.mem m0) i64 pCnt = some tblCnt)
    (hCntLe : tblCnt.toNat ≤ 1024)
    (hEnvInit : ∀ st envRaw, envRaw ≠ 0#64 → EnvInv st envRaw LkDecodeEnvData.empty)
    (hTcInit : ∀ (st : DecodeSt) (stRaw envRaw nm : BitVec 64),
      stRaw ≠ 0#64 → envRaw ≠ 0#64 →
      lkDecodeModel.denName st nm lkKernelFreshName →
      TcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)))
    (hMvTcInit : ∀ (st : DecodeSt) (blk nm : BitVec 64),
      blk ≠ 0#64 → lkDecodeModel.denName st nm lkKernelFreshName →
      MvTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64))
    (hMvTcLoc : ∀ blk : BitVec 64, blk ≠ 0#64 → SfMvTcInvLocal rt blk MvTcInv)
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256)
    (hpesLen : pes.length = np.toNat)
    (hMvDen : ModeVBlobDen lkDecodeModel st0 rsl ev roH pm cw cs pes mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots)
    (hStep : ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfDeclStepTotalSafe S_decl DeclPre EnvInv TcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
        rt (blk + 400#64)
        (lkSfV2ModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt pCb jitExecFn
          pes mvM)
        (fun q => q = blk))
    (hSupAll : ∀ d ∈ ds, SfSupportedDecl d) (hPreAll : ∀ d ∈ ds, DeclPre d)
    (hmax : ds.length ≤ 65536) (hdLen : dPtrs.length = ds.length)
    (hdAll : ∀ (i : Nat) (hi : i < ds.length),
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
    lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec
        (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          lkTcStateDestroyExtSpec S_decl))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, jitExecFn, outHits, ()) m0 Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkSfV2CheckFileModeVWithJitSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hmvNe⟩)]
  refine ⟨1#32, _, by unfold FullWpDecode.sfModeVSpecMem at hm0; fperm hm0, ?_⟩
  rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine ⟨nbTbl, hTblAddr, ?_⟩
  rcases hCntRo with ⟨pCnt, hCntAddr, hCntLd⟩
  refine ⟨pCnt, tblCnt, hCntAddr, hCntLd, ?_⟩
  have hNotGt : (1024#64).ult tblCnt = false := by simp [BitVec.ult]; omega
  dsimp only; rw [ite_eq_right (by simp [hNotGt])]
  have hSzNat : (624#64 + tblCnt * 8#64 : BitVec 64).toNat = 624 + tblCnt.toNat * 8 := by
    have hm8 : tblCnt * 8#64 = BitVec.ofNat 64 (tblCnt.toNat * 8) := bv64_mul8_m tblCnt (by omega)
    rw [hm8, BitVec.toNat_add, show (624#64 : BitVec 64).toNat = 624 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSzPos : 0 < (624#64 + tblCnt * 8#64 : BitVec 64).toNat := by rw [hSzNat]; omega
  let Rmv := FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
    univPinArrayMem pins pes ⋆
    optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
    (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer
  refine lkDecodeInv_mheap_malloc ⟨hSzPos, st0, restRoots, Rmv,
    by dsimp only [Rmv]; fperm hm0,
    fun stO mO hpO hmO => ?_,
    fun blk st1 bCap m1 hblkNe hp1 hblkLive hblkFresh hm1 => ?_⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
      (by dsimp only [Rmv] at hmO; fperm hmO :
        (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) mO)
    exact hQ 15#32 0#64 stO bagEmpty mO (LkDecodePreservesOn.of_preservesRoots hpO)
      (by rw [bagAdd_empty_left]; fperm hmOOpt)
  · dsimp only; rw [ite_eq_right hblkNe]
    rw [hSzNat] at hblkLive hm1
    rw [region_624_split_m blk tblCnt.toNat hCntLe] at hm1
    let RblkTail := region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
      region (blk + 448#64) 56 ⋆ region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
      region (blk + 624#64) (tblCnt.toNat * 8) ⋆
      lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆ Rmv
    refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := 0#64) (roots := restRoots)
      (Or.inl ⟨rfl, rfl⟩)
      (by dsimp only [RblkTail]; fperm hm1 :
        (lkDecodeModel.inv rt st1 restRoots ⋆ region blk 216 ⋆ RblkTail) m1)
      (fun stO exO mO hpO hmO => ?_)
      (fun nm st2 m2 hp2 hnm2 hm2 => ?_)
    · dsimp only; rw [ite_eq_left rfl]
      have hregO : (lkDecodeModel.inv rt stO (bagAdd exO restRoots) ⋆
          region blk (624 + tblCnt.toNat * 8) ⋆
          lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆ Rmv) mO := by
        rw [region_624_split_m blk tblCnt.toNat hCntLe]; dsimp only [RblkTail] at hmO; fperm hmO
      refine lkDecodeInv_mheap_free ⟨stO, bagAdd exO restRoots, 624 + tblCnt.toNat * 8, bCap, Rmv,
        hpO.2 blk (624 + tblCnt.toNat * 8) bCap hblkLive, hregO, fun stF mF hpF hmF => ?_⟩
      have hp0F : lkDecodeModel.PreservesRoots st0 stF restRoots :=
        ⟨fun q v hq hd => hpF.1 q v (bagAdd_pos_right hq) (hpO.1 q v hq (hp1.1 q v hq hd)),
         fun q sz tk hl => hpF.2 q sz tk (hblkFresh q sz tk hl)
           (hpO.2 q sz tk (hp1.2 q sz tk hl))⟩
      have hmFOpt := optRawArray64_preserve (fun t hl => hp0F.2 _ _ t hl)
        (by dsimp only [Rmv] at hmF; fperm hmF :
          (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) mF)
      exact hQ 15#32 0#64 stF exO mF (LkDecodePreservesOn.of_preservesRoots hp0F)
        (by fperm hmFOpt)
    · dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
      let td0 := LkDecodeTcStateData.init nm 0#64
      have hTc0Bag : bagSingle nm = td0.bag := (LkDecodeTcStateData.init_bag nm 0#64).symm
      rw [hTc0Bag] at hm2
      have hm2Tc := sep_mono (P := lkTcStateMem blk rt 0#64 0#64 nm 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag 0#64 0#64))
        (fun _ h => LkDecodeTcStateData.init_mem st2 h) (by fperm hm2)
      have hVer0 : lkTcEnvVerTag 0#64 0#64 = 0#64 := rfl
      rw [hVer0] at hm2Tc
      have hMvTc0 : MvTcInv st2 blk 0#64 td0 := hMvTcInit st2 blk nm hblkNe hnm2
      obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
        u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, hm2a⟩ :=
        region184_to_v2ModeV_init_m blk (by fperm hm2Tc)
      obtain ⟨nt0, nt1, nt2, nt3, nt4, nt5, nt6, hm2b⟩ :=
        region56_to_nbTrig_m (blk + 448#64) (by fperm hm2a)
      obtain ⟨nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12, hm2c⟩ :=
        region104_to_nbCtx_m (blk + 504#64) (by fperm hm2b)
      obtain ⟨a0, a1, hm2d⟩ := region16_to_actx_m (blk + 608#64) (by fperm hm2c)
      obtain ⟨shInit, hshLen, hm2e⟩ :=
        region_to_array64_m (blk + 624#64) tblCnt.toNat (by omega) (by fperm hm2d)
      refine ⟨rsl, ev, roH, pm, cw, cs, pins, np, 1#32, padMv, pCb,
        c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
        u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
        nt0, nt1, nt2, nt3, nt4, nt5, nt6,
        nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
        a0, a1, shInit,
        lkDecodeModel.inv rt st2 (bagAdd td0.bag restRoots) ⋆ td0.mem st2 blk rt 0#64 0#64 ⋆
        region (blk + 400#64) 48 ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
        univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer,
        hCb, hshLen,
        by
          have hMvEq : FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv =
              lkSfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv := rfl
          rw [← hMvEq]; fperm hm2e,
        fun m3 hm3 => ?_⟩
      refine ⟨_, by fperm hm3, fun m4 hm4 => ?_⟩
      have hp02 : lkDecodeModel.PreservesRoots st0 st2 restRoots := hp1.trans hp2
      have hMvDen2 : ModeVBlobDen lkDecodeModel st2 rsl ev roH pm cw cs pes mvM :=
        modeVBlobDen_preserve_of_den hMvDen hp02.1 hMvRoots
      have hBlkLive2 : lkDecodeModel.rawLive st2 blk (624 + tblCnt.toNat * 8) bCap :=
        hp2.2 blk (624 + tblCnt.toNat * 8) bCap hblkLive
      let F_in := FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer
      have hHkInv4 : (lkSfV2ModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
          pCb jitExecFn pes mvM st2 td0.bag ⋆
          (lkDecodeModel.inv rt st2 (bagAdd td0.bag restRoots) ⋆
           optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆ F_in)) m4 := by
        have hm4' := optRawArray64_preserve (fun t hl => hp02.2 _ _ t hl)
          (by fperm hm4 : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) m4)
        have hBody4 : (lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl
            tblCnt jitExecFn pes mvM st2 td0.bag ⋆
            (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
             lkDecodeModel.inv rt st2 (bagAdd td0.bag restRoots) ⋆
             optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆ F_in)) m4 := by
          have h1 : ((td0.mem st2 blk rt 0#64 0#64 ⋆
              lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
              lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
              lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                roH pm cw cs jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
              lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
              lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
                (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
                roH pm cw 64#64 128#64 0#64 ⋆
              lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
              array64 (blk + 624#64) (List.replicate tblCnt.toNat cs)) ⋆
              (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64 ⋆
               lkDecodeModel.inv rt st2 (bagAdd td0.bag restRoots) ⋆
               optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆ F_in)) m4 := by
            have hMvEq : FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv =
                lkSfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv := rfl
            dsimp only [F_in]; rw [hMvEq]; fperm hm4'
          exact sep_mono (fun _ hb =>
            ⟨0#64, td0, 0#32, 0#32, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 64#64, 128#64, 0#64,
             0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 64#64, 128#64, 0#64,
             List.replicate tblCnt.toNat cs, rfl, hMvTc0, hMvDen2, List.length_replicate, hb⟩) h1
        have h2 := sep_mono
          (P := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64)
          (P' := fun mH => ∃ hits misses rej : BitVec 64,
            lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH)
          (fun _ ha => ⟨0#64, 0#64, 0#64, ha⟩) (by fperm hBody4)
        unfold lkSfV2ModeVBlkInv; fperm h2
      have hHookMem : ∀ st hb mH q,
          lkSfV2ModeVBlkInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
            pCb jitExecFn pes mvM st hb mH → q = blk → q ∈ mH := by
        intro st hb mH q hH hq; subst hq
        obtain ⟨mB, mA, hu, hd, ⟨_, mvTc, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmB⟩, _⟩ := sep_iff.mp hH
        rw [← hu, union_eq, mem_union_iff]
        exact Or.inl (sep_mem_of_left (by fperm hmB : (mvTc.mem st q rt 0#64 _ ⋆ _) mB)
          fun _ htc => mvTc.mem_base htc)
      refine lkSfCheckFileFromEmptySpec_univ_total_safe hDeclM
        (lkSfV2ModeVBlkInv_local (hMvTcLoc blk hblkNe) hMvRoots) hHookMem hrtNe hEnvInit hTcInit
        hMvRoots (hStep blk hblkNe) hdLen hmax (fun d hd => ⟨hSupAll d hd, hPreAll d hd⟩)
        (fun i hi => ⟨hp02.1 _ _ (hdAll i hi).2 (hdAll i hi).1, (hdAll i hi).2⟩)
        (by fperm hHkInv4) fun rc st5 ex5 hBag5 m5 hp25 hm5 => ?_
      have hFinish : ∀ (hits : BitVec 64) (m6 : Mem 64),
          (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
           lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
             pes mvM st5 hBag5 ⋆
           (fun mH => ∃ misses rej : BitVec 64,
             lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
           optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
           FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
           univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
           (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer) m6 →
          lkCps lkTcStateDestroyExtSpec (blk, ()) (fun () m7 =>
          lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 := by
        intro hits m6 hm6
        obtain ⟨mBody, mRest6, hu6, hd6, hBody6, hRest6⟩ := sep_iff.mp (by fperm hm6 :
          (lkSfV2ModeVBlkBodyInv MvTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
            pes mvM st5 hBag5 ⋆
           (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
            (fun mH => ∃ misses rej : BitVec 64,
              lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
            optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
            FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
            univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
            (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer)) m6)
        rcases hBody6 with ⟨mvEnv', mvTc', t0', t1', t2', t3', t4', t5', t6',
          orc', obuf', mrd', fl', rsv', nt0', nt1', nt2', nt3', nt4', nt5', nt6',
          nmrd', nfl', nrsv', shs', rfl, _, _, hshL', hmBody6⟩
        have hm6Reg : (lkDecodeModel.inv rt st5 (bagAdd mvTc'.bag (bagAdd ex5 restRoots)) ⋆
            mvTc'.mem st5 blk rt 0#64 mvEnv' ⋆
            (region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆ region (blk + 448#64) 56 ⋆
             region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
             region (blk + 624#64) (tblCnt.toNat * 8) ⋆
             lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
             FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
             univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
             (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer)) m6 := by
          have hBagEq : bagAdd ex5 (bagAdd mvTc'.bag restRoots) =
              bagAdd mvTc'.bag (bagAdd ex5 restRoots) := by
            funext q; simp only [bagAdd]; omega
          have h1 : (mvTc'.mem st5 blk rt 0#64 mvEnv' ⋆
              lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
              lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
              lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                roH pm cw cs jitExecFn orc' obuf' mrd' fl' rsv' ⋆
              lkSfNativeBinTrigMem (blk + 448#64) nt0' nt1' nt2' nt3' nt4' nt5' nt6' ⋆
              lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
                (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
                roH pm cw nmrd' nfl' nrsv' ⋆
              lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
              array64 (blk + 624#64) shs' ⋆
              (lkDecodeModel.inv rt st5 (bagAdd mvTc'.bag (bagAdd ex5 restRoots)) ⋆
               (fun mH => ∃ misses rej : BitVec 64,
                 lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
               optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
               FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
               univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
               (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer)) m6 := by
            rw [← hBagEq]; exact sep_iff.mpr ⟨mBody, mRest6, hu6, hd6, hmBody6, hRest6⟩
          have hMid := sep_mono
            (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
              lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
              lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
                roH pm cw cs jitExecFn orc' obuf' mrd' fl' rsv')
            (fun _ hmid => by
              simpa [sep_emp] using UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184
                (R := emp) (by rwa [sep_emp])) (by fperm h1)
          have h2 := sep_mono
            (P := lkSfNativeBinTrigMem (blk + 448#64) nt0' nt1' nt2' nt3' nt4' nt5' nt6')
            (fun _ h => nbTrig_to_region56_m h) (by fperm hMid)
          have h3 := sep_mono
            (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
              (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
              roH pm cw nmrd' nfl' nrsv')
            (fun _ h => nbCtx_to_region104_m h) (by fperm h2)
          have h4 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
            (fun _ h => actx_to_region16_m h) (by fperm h3)
          have h5 := sep_mono (P := fun mH => ∃ misses rej : BitVec 64,
              lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH)
            (fun _ ⟨_, _, h⟩ => by
              simpa [sep_emp] using UnivArenaDriverWpModeV.lkAccelHooksMem_to_region48
                (R := emp) (by rwa [sep_emp]))
            (by fperm h4)
          have h6 := array64_to_region_m (blk + 624#64) shs' (by rw [hshL']; omega) (by fperm h5)
          rw [hshL'] at h6; fperm h6
        have hBlkLive5 : lkDecodeModel.rawLive st5 blk (624 + tblCnt.toNat * 8) bCap :=
          hp25.2 blk (624 + tblCnt.toNat * 8) bCap (Or.inl rfl) hBlkLive2
        let Fblk := region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
          region (blk + 448#64) 56 ⋆ region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
          region (blk + 624#64) (tblCnt.toNat * 8) ⋆
          optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
          FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
          univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
          (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer
        refine lkTcStateDestroyExt_decode_any (st0 := st5) (rest := bagAdd ex5 restRoots)
          (F := Fblk) (by dsimp only [Fblk]; fperm hm6Reg)
          fun st7 ex7 m7 hp57 hm7 => ?_
        have hBlkLive7 : lkDecodeModel.rawLive st7 blk (624 + tblCnt.toNat * 8) bCap :=
          hp57.2 blk (624 + tblCnt.toNat * 8) bCap (Or.inl rfl) hBlkLive5
        have hReg7 : (lkDecodeModel.inv rt st7 (bagAdd (bagAdd ex7 ex5) restRoots) ⋆
            region blk (624 + tblCnt.toNat * 8) ⋆
            lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
            (FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
             univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
             (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer)) m7 := by
          rw [region_624_split_m blk tblCnt.toNat hCntLe, bagAdd_assoc]
          dsimp only [Fblk] at hm7; fperm hm7
        refine lkDecodeInv_mheap_free ⟨st7, bagAdd (bagAdd ex7 ex5) restRoots,
          624 + tblCnt.toNat * 8, bCap,
          FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
          univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
          (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer,
          hBlkLive7, hReg7, fun st8 m8 hp78 hm8 => ?_⟩
        have hInFblk : ∀ q, (q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
            ∀ mO, F_outer mO → q ∈ mO) → ∀ mF, Fblk mF → q ∈ mF := by
          intro q hq mF hmF
          rcases hq with hqp | ⟨hne, hqd⟩ | hO
          · rw [hqp]
            exact sep_mem_of_left (by dsimp only [Fblk] at hmF; fperm hmF :
              (univPinArrayMem pins pes ⋆ _) mF) fun _ hpa =>
              univPinArrayMem_mem_base_mv (by omega) hpa
          · rw [hqd]
            exact sep_mem_of_left (by dsimp only [Fblk] at hmF; fperm hmF :
              (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) mF) fun _ hd =>
              optRawArray64_mem_base_mv hne hd
          · exact sep_mem_of_left (by dsimp only [Fblk] at hmF; fperm hmF :
              (F_outer ⋆ _) mF) hO
        have hp08 : LkDecodePreservesOn st0 st8 restRoots
            (fun q => q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
          refine ⟨fun q v hq hd => ?_, fun q sz tk hk hl => ?_⟩
          · have h2 := hp02.1 q v hq hd
            have h5 := hp25.1 q v hq h2
            have h7 := hp57.1 q v (bagAdd_pos_right hq) h5
            exact hp78.1 q v (bagAdd_pos_right hq) h7
          · have hneB : q ≠ blk := hblkFresh q sz tk hl
            have hl2 := hp02.2 q sz tk hl
            have hk25 : q = blk ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mF, F_in mF → q ∈ mF := by
              rcases hk with hqp | hd | hO
              · refine Or.inr (Or.inr fun mF hmF => ?_)
                rw [hqp]
                have hP : (univPinArrayMem pins pes ⋆
                    (FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
                     lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
                     (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer)) mF := by
                  dsimp only [F_in] at hmF; fperm hmF
                exact sep_mem_of_left hP fun _ hpa =>
                  univPinArrayMem_mem_base_mv (by omega) hpa
              · exact Or.inr (Or.inl hd)
              · refine Or.inr (Or.inr fun mF hmF => ?_)
                exact sep_mem_of_left (by dsimp only [F_in] at hmF; fperm hmF :
                  (F_outer ⋆ _) mF) hO
            have hl5 := hp25.2 q sz tk hk25 hl2
            exact hp78.2 q sz tk hneB (hp57.2 q sz tk (Or.inr (hInFblk q hk)) hl5)
        have hDeclNotBlk : declsPtr ≠ 0#64 → declsPtr ≠ blk := fun hne heq => by
          obtain ⟨mA, mB, _, hdAB, hA, hB⟩ := sep_iff.mp (by fperm hReg7 :
            (region blk (624 + tblCnt.toNat * 8) ⋆
              (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
               (lkDecodeModel.inv rt st7 (bagAdd (bagAdd ex7 ex5) restRoots) ⋆
                lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
                FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
                univPinArrayMem pins pes ⋆
                (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer))) m7)
          have h1m : blk ∈ mA := region_mem_base (by omega) hA
          have h2m : blk ∈ mB :=
            sep_mem_of_left hB fun _ hd => heq ▸ optRawArray64_mem_base_mv hne hd
          have := mem_inter_iff.mpr ⟨h1m, h2m⟩
          rw [← inter_eq, hdAB] at this; exact Std.ExtHashMap.not_mem_empty this
        have hm8' := optRawArray64_preserve
          (fun t hl => hp78.2 declsPtr (dPtrs.length * 8) t (hDeclNotBlk hl.2.1)
            (hp57.2 declsPtr (dPtrs.length * 8) t
              (Or.inr (hInFblk declsPtr (Or.inr (Or.inl ⟨hl.2.1, rfl⟩)))) hl))
          (by fperm hm8 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m8)
        exact hQ rc hits st8 (bagAdd ex7 ex5) m8 hp08 (by fperm hm8')
      exact mv_extract_hits_cont hm5 hFinish

/-! ## 3. Policy-Free Universal `WFStd3CastB` Soundness of `mode_v_with_jit` -/

/-- **Policy-Free Universal `lk_sf_v2_check_file_mode_v_with_jit` Soundness:**
for **ANY** decoded `ds : List LkDecl` (`ds.length < 2 ^ 64`) and **ANY** `jitExecFn`,
walks `.data.rel.ro` `S_tblPtr`/`S_tblCnt`, the `(624 + tblCnt * 8)`-byte Mode-V+NativeBin block,
`lk_sf_v2_check_file_from_empty`, `outHits` write, and teardown, concluding `rc = 0#32 →
WFStd3CastB (fun k => k ≤ 8) ∧ ¬ ∃ t, HasTypeCastB ... False`! -/
theorem lkSfV2CheckFileModeVWithJitSpec_castB_sound {ro : RoState}
    {S_tblPtr : Spec [] [i64]} {S_tblCnt : Spec [] [i64]}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_envInit : Spec [i64, i32] []} {S_envDest : Spec [i64, i64] []}
    {S_stInit : Spec [i64, i64, i64, i64] [i32]} {S_stDest : Spec [i64] []}
    {S_hkInit : Spec [i64, i64, i64, i32] []}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {rt declsPtr mvPtr jitExecFn outHits : BitVec 64}
    {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64)
    (hTp : SpecMono S_tblPtr) (hTc : SpecMono S_tblCnt)
    (hHkM : SpecMono S_hkInit) (hOutM : SpecMono S_declOut)
    (hFileHeap : SfCheckFileEmptyHeapOk rt S_mal S_free S_envInit S_envDest ScratchPad ScratchOwn)
    (hTcSt : SfTcStateFrameOk rt S_stInit S_stDest StInitMem ScratchOwn)
    (hRoPres : ∀ (P : Mem 64 → Prop) (m : Mem 64) (K1 : Post [i64]),
      P m → S_tblPtr () m K1 (fun _ _ _ _ => False) →
      S_tblPtr () m (fun r m' => K1 r m' ∧ P m') (fun _ _ _ _ => False))
    (hCntPres : ∀ (P : Mem 64 → Prop) (m : Mem 64) (K2 : Post [i64]),
      P m → S_tblCnt () m K2 (fun _ _ _ _ => False) →
      S_tblCnt () m (fun r m' => K2 r m' ∧ P m') (fun _ _ _ _ => False))
    (hModeVSetup : ∀ (blk tblCnt : BitVec 64) {m : Mem 64} {K : Post [i32]},
      blk ≠ 0#64 → tblCnt.toNat ≤ 1024 →
      (∃ F1, (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        region blk (624 + tblCnt.toNat * 8) ⋆ F1) m) →
      S_stInit (blk, rt, 0#64, 0#64, ()) m K (fun _ _ _ _ => False) →
      S_stInit (blk, rt, 0#64, 0#64, ()) m
        (fun (ok, ()) m2 => K (ok, ()) m2 ∧
          (ok ≠ 0#32 → ∃ F2, (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
            region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
            region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
            region (blk + 624#64) (tblCnt.toNat * 8) ⋆ F2) m2))
        (fun _ _ _ _ => False))
    (hHkPres : ∀ (blk pCb : BitVec 64) {m : Mem 64} {K : Post []},
      (∃ F3, (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F3) m) →
      S_hkInit (blk + 400#64, pCb, blk + 608#64, 1#32, ()) m K (fun _ _ _ _ => False) →
      S_hkInit (blk + 400#64, pCb, blk + 608#64, 1#32, ()) m
        (fun () m4 => K () m4 ∧
          ∃ F4, (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F4) m4)
        (fun _ _ _ _ => False))
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      lkSfV2LoopStepSoundCastB StInitMem (ScratchPad 216#64 stRaw)
        (SfScratchOwned ScratchOwn [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfV2CheckFileModeVWithJitSpec ro S_tblPtr S_tblCnt S_mal S_free S_stInit S_stDest
      S_hkInit
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, jitExecFn, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfV2CheckFileModeVWithJitSpec ro S_tblPtr S_tblCnt S_mal S_free S_stInit S_stDest
      S_hkInit
      (lkSfCheckFileFromEmptySpec S_mal S_free S_envInit S_envDest
        (lkSfCheckDeclsHooksSpec S_mal S_free S_stInit S_stDest S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, jitExecFn, outHits, ()) m0
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
            (lkenv' : LkEnv) (env' : Spec.VEnv),
            WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
            TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
            EnvFreshAligned lkenv' env' ∧
            Spec.VEnv.empty.LE env' ∧
            (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
              ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                (.const stdFalseName []))))
      (fun _ _ _ _ => False) := by
  have hMaM := hFileHeap.mheap.mal_mono
  have hFrM := hFileHeap.mheap.free_mono
  let Q' : Post [i32] := fun (rc, ()) m' =>
    Q (rc, ()) m' ∧
    (rc = 0#32 →
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧
        Spec.VEnv.empty.LE env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
            (.const stdFalseName [])))
  have hErr : ∀ (e : BitVec 32) (m' : Mem 64), e ≠ 0#32 → Q (e, ()) m' → Q' (e, ()) m' :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfV2CheckFileModeVWithJitSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ mvPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨en, Re, hme, hbr⟩
  refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32
  · rw [ite_eq_left hen] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hen] at hbr ⊢
  refine lkCps_mono hTp (hRoPres _ m0 _ hArr0 hbr) fun ⟨nbTbl, ⟨⟩⟩ m0a ⟨h0a, hArr0a⟩ => ?_
  refine lkCps_mono hTc (hCntPres _ m0a _ hArr0a h0a) fun ⟨tblCnt, ⟨⟩⟩ m0b ⟨h0b, hArr0b⟩ => ?_
  by_cases hgt : (1024#64).ult tblCnt = true
  · rw [ite_eq_left hgt] at h0b ⊢; exact hErr 13#32 m0b (by decide) h0b
  rw [ite_eq_right hgt] at h0b ⊢
  have hCntLe : tblCnt.toNat ≤ 1024 := by
    have hlt : ¬ (1024 : Nat) < tblCnt.toNat := by simpa [BitVec.ult] using hgt
    omega
  have hSzNat : (624#64 + tblCnt * 8#64 : BitVec 64).toNat = 624 + tblCnt.toNat * 8 := by
    have hm8 : tblCnt * 8#64 = BitVec.ofNat 64 (tblCnt.toNat * 8) := bv64_mul8_m tblCnt (by omega)
    rw [hm8, BitVec.toNat_add, show (624#64 : BitVec 64).toNat = 624 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSzPos : 0 < (624#64 + tblCnt * 8#64 : BitVec 64).toNat := by rw [hSzNat]; omega
  have hmCore0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0b := by
    fperm hArr0b
  refine hMaM _ _ _ _ _ _
    (hFileHeap.mheap.mal_pres (kept := []) hSzPos hmCore0 (fun _ h => nomatch h) h0b)
    fun ⟨blk, ⟨⟩⟩ m1 ⟨h1, hBlk1⟩ => ?_
  dsimp only at h1 ⊢
  by_cases hblk : blk = 0#64
  · rw [ite_eq_left hblk] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hblk] at h1 ⊢
  obtain ⟨hm1, _, _, _⟩ := hBlk1 hblk
  rw [hSzNat] at hm1
  refine hTcSt.stInit_mono _ _ _ _ _ _
    (hModeVSetup blk tblCnt hblk hCntLe
      ⟨ScratchPad (624#64 + tblCnt * 8#64) blk ⋆ F0, by fperm hm1⟩ h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hFrM _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢
  obtain ⟨F2, hF2⟩ := hOk2 hok
  rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, shInit, Rm, hCb, hshLen, hm2, hk3⟩
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp (by fperm hm2 :
    ((lkSfModeVSpecMem mvPtr rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
      lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64)
        nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) shInit) ⋆ Rm) m2)
  have hm2Eq : (lkSfModeVSpecMem mvPtr rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
      lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64)
        nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) shInit ⋆ Eq mRm2) m2 := by
    have t := sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩; fperm t
  refine ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, shInit, Eq mRm2, hCb, hshLen, hm2Eq, fun m3 hm3 => ?_⟩
  have hm3Rm : (lkSfModeVSpecMem mvPtr rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
      lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
      lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
        resOk prodMk csW cs jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
      lkSfNativeBinCtxMem (blk + 504#64) blk pins numPins nbTbl tblCnt
        (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
        resOk prodMk csW 64#64 128#64 0#64 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
      array64 (blk + 624#64) (List.replicate tblCnt.toNat cs) ⋆ Rm) m3 :=
    sep_mono_r (fun _ h => h ▸ hRm2) hm3
  have hDom : ∀ {mX : Mem 64} {c0' c1' c2' c3' : BitVec 64} {t0' t1' : BitVec 32}
      {t2' t3' t4' t5' t6' u0' u1' u2' u3' u4' u5' u6' u7' u8' u9' u10' u11' u12' : BitVec 64}
      {nt0' nt1' nt2' nt3' nt4' nt5' nt6' : BitVec 64}
      {nc0' nc1' nc2' nc3' nc4' nc5' nc6' nc7' nc8' nc9' nc10' nc11' nc12' : BitVec 64}
      {a0' a1' : BitVec 64} {sh' : List (BitVec 64)},
      sh'.length = tblCnt.toNat →
      (lkSfHookCfgMem (blk + 216#64) c0' c1' c2' c3' ⋆
       lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
       lkSfModeVCtxMem (blk + 296#64) u0' u1' u2' u3' u4' u5' u6' u7' u8' u9' u10' u11' u12' ⋆
       lkSfNativeBinTrigMem (blk + 448#64) nt0' nt1' nt2' nt3' nt4' nt5' nt6' ⋆
       lkSfNativeBinCtxMem (blk + 504#64)
         nc0' nc1' nc2' nc3' nc4' nc5' nc6' nc7' nc8' nc9' nc10' nc11' nc12' ⋆
       lkSfV2AccelCtxMem (blk + 608#64) a0' a1' ⋆ array64 (blk + 624#64) sh') mX →
      (region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
       region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
       region (blk + 624#64) (tblCnt.toNat * 8)) mX := by
    intro mX c0' c1' c2' c3' t0' t1' t2' t3' t4' t5' t6'
      u0' u1' u2' u3' u4' u5' u6' u7' u8' u9' u10' u11' u12'
      nt0' nt1' nt2' nt3' nt4' nt5' nt6'
      nc0' nc1' nc2' nc3' nc4' nc5' nc6' nc7' nc8' nc9' nc10' nc11' nc12' a0' a1' sh' hlen' hX
    have h1 := sep_mono
      (P := lkSfHookCfgMem (blk + 216#64) c0' c1' c2' c3' ⋆
        lkSfWpTriggerMem (blk + 248#64) t0' t1' t2' t3' t4' t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) u0' u1' u2' u3' u4' u5' u6' u7' u8' u9' u10' u11' u12')
      (fun _ h => by
        simpa [sep_emp] using
          UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184 (R := emp) (by rwa [sep_emp]))
      (by fperm hX)
    have h2 := sep_mono
      (P := lkSfNativeBinTrigMem (blk + 448#64) nt0' nt1' nt2' nt3' nt4' nt5' nt6')
      (fun _ h => nbTrig_to_region56_m h) (by fperm h1)
    have h3 := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64)
        nc0' nc1' nc2' nc3' nc4' nc5' nc6' nc7' nc8' nc9' nc10' nc11' nc12')
      (fun _ h => nbCtx_to_region104_m h) (by fperm h2)
    have h4 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) a0' a1')
      (fun _ h => actx_to_region16_m h) (by fperm h3)
    have h5 := array64_to_region_m (blk + 624#64) sh' (by rw [hlen']; omega) (by fperm h4)
    rw [hlen'] at h5; fperm h5
  have hDomPred : ∀ (mX : Mem 64),
      (region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
       region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
       region (blk + 624#64) (tblCnt.toNat * 8)) mX →
      ∀ k, k ∈ mX ↔
        ((∃ i : Nat, i < 184 ∧ k = blk + 216#64 + BitVec.ofNat 64 i) ∨
         (∃ i : Nat, i < 56 ∧ k = blk + 448#64 + BitVec.ofNat 64 i) ∨
         (∃ i : Nat, i < 104 ∧ k = blk + 504#64 + BitVec.ofNat 64 i) ∨
         (∃ i : Nat, i < 16 ∧ k = blk + 608#64 + BitVec.ofNat 64 i) ∨
         (∃ i : Nat, i < tblCnt.toNat * 8 ∧ k = blk + 624#64 + BitVec.ofNat 64 i)) := fun _ hX =>
    sep_dom_iff (fun _ => region_mem_iff)
      (fun _ h => sep_dom_iff (fun _ => region_mem_iff)
        (fun _ h => sep_dom_iff (fun _ => region_mem_iff)
          (fun _ h => sep_dom_iff (fun _ => region_mem_iff) (fun _ => region_mem_iff) h) h) h)
      (by fperm hX)
  have hF3 : ∃ F3, (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F3) m3 := by
    obtain ⟨mMv2, mBlkOnly2, hu2b, hd2b, hMv2, hBlkOnly2⟩ := sep_iff.mp (by fperm hBlk2 :
      (lkSfModeVSpecMem mvPtr rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
        (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
         lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
         lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
         lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
         lkSfNativeBinCtxMem (blk + 504#64)
           nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
         lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) shInit)) mBlk2)
    have hm2Rest : ((lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
        lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
        lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
        lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
        lkSfNativeBinCtxMem (blk + 504#64)
          nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
        lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) shInit) ⋆
        Eq (mMv2.union mRm2)) m2 := by
      have hm2' : ((lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
          lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
          lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
          lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
          lkSfNativeBinCtxMem (blk + 504#64)
            nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
          lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) shInit) ⋆
          (Eq mMv2 ⋆ Eq mRm2)) m2 := by
        have h1 := sep_iff.mpr ⟨mMv2, mBlkOnly2, hu2b, hd2b, rfl, hBlkOnly2⟩
        have h2 := sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, h1, rfl⟩
        fperm h2
      exact sep_mono_r (fun _ hs => by
        obtain ⟨x1, x2, hux, _, rfl, rfl⟩ := sep_iff.mp hs; exact hux) hm2'
    have hm3Rest : ((region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
        region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
        region (blk + 624#64) (tblCnt.toNat * 8)) ⋆ Eq (mMv2.union mRm2)) m3 := by
      have t : ((lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
          lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
          lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
            resOk prodMk csW cs jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
          lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
          lkSfNativeBinCtxMem (blk + 504#64) blk pins numPins nbTbl tblCnt
            (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
            resOk prodMk csW 64#64 128#64 0#64 ⋆
          lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
          array64 (blk + 624#64) (List.replicate tblCnt.toNat cs)) ⋆
          (lkSfModeVSpecMem mvPtr rslNm evNm resOk prodMk csW cs pins numPins en2 pad2 ⋆
           Eq mRm2)) m3 := by fperm hm3
      have t1 := sep_mono (fun _ h => hDom List.length_replicate h) t
      exact sep_mono_r (fun _ hs => by
        obtain ⟨mMv3, x2, hux, _, hMv3, rfl⟩ := sep_iff.mp hs
        rw [lkSfModeVSpecMem_det_mv hMv3 hMv2] at hux; exact hux) t1
    have hRep := sep_sameDom_replace
      (P := LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F2)
      (mR := mMv2.union mRm2)
      (fun _ h => hDomPred _ h) (fun _ h => hDomPred _ (hDom hshLen h))
      (by fperm hF2) hm2Rest hm3Rest
    exact ⟨F2 ⋆ (region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
      region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
      region (blk + 624#64) (tblCnt.toNat * 8)), by fperm hRep⟩
  refine hHkM _ _ _ _ _ _ (hHkPres blk pCb hF3 (hk3 m3 hm3Rm)) fun () m4 ⟨h4, ⟨F4, hm4⟩⟩ => ?_
  have hFile := lkSfV2CheckFileFromEmptySpec_castB_sound hDsLt hOutM hFileHeap hTcSt
    (hStep blk) hLive0 hm4 h4
  refine lkSfCheckFileFromEmptySpec_mono hMaM hFrM hFileHeap.envInit_mono hFileHeap.envDest_mono
    (lkSfCheckDeclsHooksSpec_mono hMaM hFrM hTcSt.stInit_mono hTcSt.stDest_mono hOutM)
    _ _ _ _ _ _ hFile fun ⟨rc, ⟨⟩⟩ m5 ⟨h5, hRes5⟩ => ?_
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at h5 ⊢
    exact hTcSt.stDest_mono _ _ _ _ _ _ h5 fun () m7 h7 =>
      hFrM _ _ _ _ _ _ h7 fun () m8 hq8 => ⟨hq8, hRes5⟩
  · rw [ite_eq_right hoh] at h5 ⊢
    rcases h5 with ⟨hits, oldO, Rh, hm5, hk6⟩
    exact ⟨hits, oldO, Rh, hm5, fun m6 hm6 =>
      hTcSt.stDest_mono _ _ _ _ _ _ (hk6 m6 hm6) fun () m7 h7 =>
      hFrM _ _ _ _ _ _ h7 fun () m8 hq8 => ⟨hq8, hRes5⟩⟩

end

#assert_std3 lkSfV2ModeVBlkBodyInv
#assert_std3 lkSfV2ModeVBlkInv
#assert_std3 lkSfV2ModeVBlkInv_local
#assert_std3 lkSfV2CheckFileModeVWithJitSpec_total_safe
#assert_std3 lkSfV2CheckFileModeVWithJitSpec_castB_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpModeV
