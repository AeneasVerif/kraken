/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuot
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Unconditional `hS3QuotSound`-Free Top-Level `ArenaSpecLiftNoWrap` Closures
(`SingleFile/UnivV2QuotAndNonIndSoundQuotArena`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed`**: takes the **EXACT** hypotheses of
   `UnivV2SoundStepLeafCloseTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed` **MINUS**
   `hS3QuotSound` (**ONLY `hAdSound` remaining, `0` extra hyps!**), discharging `.quotDecl`
   `hS3Sound` unconditionally across ALL `7/7` declaration kinds in both Plain & Mode-V!
2. **`v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed_declContains`**: strengthened top-level
   `ArenaSpecLiftNoWrap` closure proving `lkSfV2SingleFileStd3DeclContainsPost`
   (`SfStreamSoundDeclContainsCastB8 ds` — every decoded declaration `d ∈ ds` is recorded in both
   `lkenv'` and `env'`)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuotArena

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.InductiveCicBridge Env.AddDeclProofs
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.Spec TypeChecker.EngineProofs
open TypeChecker.EngineWpState (lkTcEnvVerTag lkTcStateMem)
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness NativeBinCb NativeBinWpCore NativeBinMulti
open FullWpCanon FullWpDecode FullWpBadHdr FullWpL1Check FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeAddDeclBase
open UnivAddDeclLeafTotalSafeStructBase UnivLeafUpdQuotSafeUpd UnivLeafQuotSafeCore
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileDeclLoop
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
open UnivV2DriverWpTopBase UnivV2DriverWpTop
open UnivV2DriverBodyCloseChain UnivV2DriverBodyCloseSound
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpTop
open UnivV2CapstoneWireGates
open UnivV2IndObsBase
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates
open UnivV2CapstoneSoundStepCore UnivV2CapstoneSoundStepTop
open UnivV2SoundStepLeafCloseDet UnivV2SoundStepLeafCloseGates
open UnivV2SoundStepLeafCloseAddDeclBase UnivV2SoundStepLeafCloseAddDecl
open UnivV2SoundStepLeafCloseTop
open UnivV2QuotAndNonIndSoundDeclContains
open UnivV2QuotAndNonIndSoundQuot
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2QuotAndNonIndSoundQuotArena leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1
  lkSfV2AdPostFns lkSfV2AdPostPreDeclHooks lkSfV2AdPreFns

/-! ## 1. Compact Region & Mode-V Block Helpers -/

private theorem qa_bv64_mul8 (i : BitVec 64) (h : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem qa_ab_off_ne {ab : BitVec 64} {abCap off : Nat}
    (hge : 88 ≤ abCap) (hnw : ab.toNat + abCap < 2 ^ 64) (hpos : 0 < off) (hlt : off < 88) :
    ab + BitVec.ofNat 64 off ≠ 0#64 := fun h0 => by
  have h1 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h1; change ab.toNat + off = 0 at h1; omega

private theorem qa_bagOfNzList_pos {xs : List (BitVec 64)} {q : BitVec 64}
    (hm : q ∈ xs) (hne : q ≠ 0#64) : 0 < bagOfNzList xs q := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · simp only [bagOfNzList, bagAdd, ite_eq_right hne, bagSingle, ite_true]; omega
    · by_cases hx : x = 0#64
      · simp only [bagOfNzList, hx, ite_true]; exact ih htl
      · simp only [bagOfNzList, hx, ite_false, bagAdd]; have := ih htl; omega

private theorem qa_region_to_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 8) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem qa_region_to_cell32 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 4 ⋆ R) m) : ∃ v : BitVec 32, (cell (t := i32) p v ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨v, hv⟩ := region_to_cell_bits (b := 4) h1
  exact ⟨v, sep_iff.mpr ⟨m1, m2, hu, hd, hv, h2⟩⟩

private theorem qa_region_to_array64 (p : BitVec 64) :
    ∀ (n : Nat) (_ : n * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64},
      (region p (n * 8) ⋆ R) m →
      ∃ xs : List (BitVec 64), xs.length = n ∧ (array64 p xs ⋆ R) m
  | 0, _, _, _, hm => ⟨[], rfl, by simpa [region_zero, array64_nil] using hm⟩
  | n + 1, hfit, R, m, hm => by
    have h8 : (n + 1) * 8 = 8 + n * 8 := by omega
    rw [h8, region_split (by omega : 8 + n * 8 ≤ 2 ^ 64)] at hm
    obtain ⟨v, h2⟩ := qa_region_to_cell64 (by fperm hm : (region p 8 ⋆ _) m)
    obtain ⟨xs, hlen, h3⟩ := qa_region_to_array64 (p + 8#64) n (by omega)
      (R := cell64 p v ⋆ R) (by fperm h2)
    refine ⟨v :: xs, by simp [hlen], ?_⟩; rw [array64_cons]; fperm h3

private theorem qa_array64_to_region (p : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (_ : xs.length * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64},
      (array64 p xs ⋆ R) m → (region p (xs.length * 8) ⋆ R) m
  | [], _, _, _, hm => by simpa [region_zero, array64_nil] using hm
  | v :: xs, hfit, R, m, hm => by
    rw [array64_cons] at hm
    have h1 := sep_mono (P := cell64 p v) (fun _ hc => cell_to_region (b := 8) hc) (by fperm hm)
    have h2 := qa_array64_to_region (p + 8#64) xs (by simp at hfit; omega)
      (R := region p 8 ⋆ R) (by fperm h1)
    have hlen : (v :: xs).length * 8 = 8 + xs.length * 8 := by simp [Nat.add_mul]; omega
    rw [hlen, region_split (by omega : 8 + xs.length * 8 ≤ 2 ^ 64)]; fperm h2

private theorem qa_region_624_split (blk : BitVec 64) (n : Nat) (hn : n ≤ 1024) :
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

private theorem qa_region184_to_v2ModeV_init (blk : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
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
  obtain ⟨xsC, hlC, haC⟩ := qa_region_to_array64 (blk + 216#64) 4 (by decide) (by fperm hsp)
  rcases xsC with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩⟩ <;> simp at hlC
  obtain ⟨xsT, hlT, haT⟩ := qa_region_to_array64 (blk + 248#64) 6 (by decide) (by fperm haC)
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
  obtain ⟨t0, ht0⟩ := qa_region_to_cell32 (p := blk + 248#64) (by fperm htw0)
  obtain ⟨t1, ht1⟩ := qa_region_to_cell32 (p := blk + 248#64 + 4#64) (by fperm ht0)
  obtain ⟨xsU, hlU, haU⟩ := qa_region_to_array64 (blk + 296#64) 13 (by decide) (by fperm ht1)
  rcases xsU with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ |
    ⟨u6, _ | ⟨u7, _ | ⟨u8, _ | ⟨u9, _ | ⟨u10, _ | ⟨u11, _ | ⟨u12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlU
  refine ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, ?_⟩
  unfold lkSfHookCfgMem lkSfWpTriggerMem lkSfModeVCtxMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at haU ⊢
  fperm haU

private theorem qa_region56_to_nbTrig (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 56 ⋆ R) m) :
    ∃ t0 t1 t2 t3 t4 t5 t6 : BitVec 64,
      (lkSfNativeBinTrigMem p t0 t1 t2 t3 t4 t5 t6 ⋆ R) m := by
  obtain ⟨xs, hlen, ha⟩ := qa_region_to_array64 p 7 (by decide) hm
  rcases xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  refine ⟨t0, t1, t2, t3, t4, t5, t6, ?_⟩
  unfold lkSfNativeBinTrigMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at ha
  fperm ha

private theorem qa_region104_to_nbCtx (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 104 ⋆ R) m) :
    ∃ n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : BitVec 64,
      (lkSfNativeBinCtxMem p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 ⋆ R) m := by
  obtain ⟨xs, hlen, ha⟩ := qa_region_to_array64 p 13 (by decide) hm
  rcases xs with _ | ⟨n0, _ | ⟨n1, _ | ⟨n2, _ | ⟨n3, _ | ⟨n4, _ | ⟨n5, _ |
    ⟨n6, _ | ⟨n7, _ | ⟨n8, _ | ⟨n9, _ | ⟨n10, _ | ⟨n11, _ | ⟨n12, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  refine ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, ?_⟩
  unfold lkSfNativeBinCtxMem
  simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at ha
  fperm ha

private theorem qa_region16_to_actx (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ a0 a1 : BitVec 64, (lkSfV2AccelCtxMem p a0 a1 ⋆ R) m := by
  obtain ⟨xs, hlen, ha⟩ := qa_region_to_array64 p 2 (by decide) hm
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlen
  refine ⟨a0, a1, ?_⟩
  unfold lkSfV2AccelCtxMem; simp only [array64_cons, array64_nil, sep_emp] at ha; fperm ha

private theorem qa_nbTrig_to_region56 {p t0 t1 t2 t3 t4 t5 t6 : BitVec 64} {m : Mem 64}
    (hm : lkSfNativeBinTrigMem p t0 t1 t2 t3 t4 t5 t6 m) : region p 56 m := by
  have h1 : array64 p [t0, t1, t2, t3, t4, t5, t6] m := by
    unfold lkSfNativeBinTrigMem at hm
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]; fperm hm
  simpa [sep_emp] using qa_array64_to_region p [t0, t1, t2, t3, t4, t5, t6] (by simp)
    (R := emp) (by rwa [sep_emp])

private theorem qa_nbCtx_to_region104 {p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 : BitVec 64}
    {m : Mem 64} (hm : lkSfNativeBinCtxMem p n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 m) :
    region p 104 m := by
  have h1 : array64 p [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] m := by
    unfold lkSfNativeBinCtxMem at hm
    simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd]; fperm hm
  simpa [sep_emp] using qa_array64_to_region p
    [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] (by simp) (R := emp) (by rwa [sep_emp])

private theorem qa_actx_to_region16 {p a0 a1 : BitVec 64} {m : Mem 64}
    (hm : lkSfV2AccelCtxMem p a0 a1 m) : region p 16 m := by
  have h1 : array64 p [a0, a1] m := by
    unfold lkSfV2AccelCtxMem at hm; simp only [array64_cons, array64_nil, sep_emp]; exact hm
  simpa [sep_emp] using qa_array64_to_region p [a0, a1] (by simp) (R := emp) (by rwa [sep_emp])

private theorem qa_univPinArrayMem_mem_base {pins : BitVec 64} {pes : List PinEntryTuple}
    {m : Mem 64} (hpos : 1 ≤ pes.length) (hP : univPinArrayMem pins pes m) : pins ∈ m := by
  cases pes with
  | nil => simp at hpos
  | cons pe rest =>
    unfold univPinArrayMem univPinEntryMem at hP
    exact sep_mem_of_left (by fperm hP : (cell64 pins pe.1 ⋆ _) m) fun _ hc =>
      region_mem_base (by decide) (cell_to_region (b := 8) hc)

private theorem qa_mv_extract_hits_cont
    {rt blk mvPtr declsPtr outHits pCb nbTbl tblCnt jitExecFn rsl ev roH pm cw cs pins np :
      BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {bCap : Nat}
    {st5 : DecodeSt} {ex5 hBag5 restRoots : Bag} {F_outer : Mem 64 → Prop} {m5 : Mem 64}
    {K : Mem 64 → Prop}
    (hm5 : (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
      (lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
        jitExecFn pes mvM st5 hBag5 ⋆
       fun mH => ∃ hits misses rej : BitVec 64,
         lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
      (FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
       univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
       (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer)) m5)
    (hFinish : ∀ (hits : BitVec 64) (mF : Mem 64),
      (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
        lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
          jitExecFn pes mvM st5 hBag5 ⋆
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
      lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
        jitExecFn pes mvM st5 hBag5 ⋆
      optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ F_in)) m5)
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh]
    refine hFinish hits m5 ?_
    rw [ite_eq_left hoh]; dsimp only [F_in] at hR5; rw [ite_eq_left hoh] at hR5
    have h1 : ((fun mH => ∃ misses rej : BitVec 64,
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH) ⋆
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
         lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
           jitExecFn pes mvM st5 hBag5 ⋆
         optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
         FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
         univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
         emp ⋆ F_outer)) m5 :=
      sep_iff.mpr ⟨mH, mR5, hu5, hd5, ⟨misses, rej, hAcc5⟩, by fperm hR5⟩
    fperm h1
  · rw [ite_eq_right hoh]
    have hAccUnf : (cell64 (blk + 424#64) hits ⋆
        (cell64 (blk + 400#64) pCb ⋆ cell64 (blk + 408#64) (blk + 608#64) ⋆
         cell (t := i32) (blk + 416#64) 0#32 ⋆ cell (t := i32) (blk + 420#64) 1#32 ⋆
         cell64 (blk + 432#64) misses ⋆ cell64 (blk + 440#64) rej)) mH := by
      unfold lkAccelHooksMem at hAcc5
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hAcc5; fperm hAcc5
    dsimp only [F_in] at hR5; rw [ite_eq_right hoh] at hR5
    refine ⟨hits, 0#64, _, by have h1 := sep_iff.mpr ⟨mH, mR5, hu5, hd5, hAccUnf, hR5⟩; fperm h1,
      fun m6 hm6 => ?_⟩
    refine hFinish hits m6 ?_
    rw [ite_eq_right hoh]
    have h1 : (lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej ⋆
        (lkDecodeModel.inv rt st5 (bagAdd ex5 (bagAdd hBag5 restRoots)) ⋆
         lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
           jitExecFn pes mvM st5 hBag5 ⋆
         optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
         FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
         univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
         cell64 outHits hits ⋆ F_outer)) m6 := by
      unfold lkAccelHooksMem; simp only [BitVec.add_assoc, BitVec.reduceAdd]; fperm hm6
    have h2 := sep_mono
      (P := lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej)
      (P' := fun mH => ∃ misses rej : BitVec 64,
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH)
      (fun _ h => ⟨misses, rej, h⟩) h1
    fperm h2

/-! ## 2. Joint Mode-V & Arena Closures (ZERO `hS3QuotSound`, Polymorphic `DeclPost`) -/

private theorem qa_checkFileModeV_joint (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {rt declsPtr mvPtr jitExecFn outHits pCb nbTbl tblCnt rsl ev roH pm cw cs pins np : BitVec 64}
    {padMv : BitVec 32} {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {dPtrs : List (BitVec 64)} {ds : List LkDecl} {tokD : Option Nat}
    {st0 : DecodeSt} {restRoots : Bag} {F_outer : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPostMono : ∀ d lke1 lke2 e1 e2, e1.LE e2 → EnvFreshAligned lke2 e2 →
      DeclPost d lke1 e1 → DeclPost d lke2 e2)
    (hrtNe : rt ≠ 0#64) (hmvNe : mvPtr ≠ 0#64)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hTblAddr : ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntRo : ∃ pCnt : BitVec 64, ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      loadVal (roLoadMem ro.mem m0) i64 pCnt = some tblCnt)
    (hCntLe : tblCnt.toNat ≤ 1024)
    (hnp1 : 1 ≤ np.toNat) (hnpLe : np.toNat ≤ 256) (hpesLen : pes.length = np.toNat)
    (hMvDen : ModeVBlobDen lkDecodeModel st0 rsl ev roH pm cw cs pes mvM)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes restRoots)
    (hStepSafe : ∀ blk : BitVec 64, blk ≠ 0#64 →
      SfDeclStepTotalSafe
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (fun _ => True) sfSafeEnvInv sfSafeTcInv (sfModeVRootsBag rsl ev roH pm cw cs pes)
        rt (blk + 400#64)
        (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
          pCb jitExecFn pes mvM)
        (fun q => q = blk))
    (hAdSound : ∀ (envRaw stRaw hooks : BitVec 64) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envRaw stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envRaw lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envRaw lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hSupAll : ∀ d ∈ ds, SfSupportedDecl d) (hmax : ds.length ≤ 65536)
    (hdLen : dPtrs.length = ds.length)
    (hdAll : ∀ (i : Nat) (hi : i < ds.length),
      lkDecodeModel.denDecl st0 (dPtrs[i]'(hdLen ▸ hi)) (ds[i]'hi) ∧
      0 < restRoots (dPtrs[i]'(hdLen ▸ hi)))
    (hm0 : (lkDecodeModel.inv rt st0 restRoots ⋆
      FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
      univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
      (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer) m0)
    (hQ : ∀ (rc : BitVec 32) (hits : BitVec 64) (stF : DecodeSt) (exF : Bag) (mF : Mem 64),
      LkDecodePreservesOn st0 stF restRoots
        (fun q => q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) →
      (lkDecodeModel.inv rt stF (bagAdd exF restRoots) ⋆
        FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
        univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
        (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer) mF →
      (rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
          (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
            ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
              (.const stdFalseName [])) ∧
          (∀ d ∈ ds, DeclPost d lkenv' env')) →
      Q (rc, ()) mF) :
    lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
      lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
          lkTcStateInitExtSpec lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0)))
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
    have hm8 := qa_bv64_mul8 tblCnt (by omega)
    rw [hm8, BitVec.toNat_add, show (624#64 : BitVec 64).toNat = 624 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSzPos : 0 < (624#64 + tblCnt * 8#64 : BitVec 64).toNat := by rw [hSzNat]; omega
  let Rmv := FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
    univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
    (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer
  refine lkDecodeInv_mheap_malloc ⟨hSzPos, st0, restRoots, Rmv, by dsimp only [Rmv]; fperm hm0,
    fun stO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hmOOpt := optRawArray64_preserve (fun t hl => hpO.2 _ _ t hl)
        (by dsimp only [Rmv] at hmO; fperm hmO :
          (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) mO)
      exact hQ 15#32 0#64 stO bagEmpty mO (LkDecodePreservesOn.of_preservesRoots hpO)
        (by rw [bagAdd_empty_left]; fperm hmOOpt) (fun h => absurd h (by decide)),
    fun blk st1 bCap m1 hblkNe hp1 hblkLive hblkFresh hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hblkNe]; rw [hSzNat] at hblkLive hm1
  rw [qa_region_624_split blk tblCnt.toNat hCntLe] at hm1
  let RblkTail := region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
    region (blk + 448#64) 56 ⋆ region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
    region (blk + 624#64) (tblCnt.toNat * 8) ⋆
    lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆ Rmv
  refine lkTcStateInitExt_decode_witness_rich (st0 := st1) (ver0 := 0#64) (roots := restRoots)
    (Or.inl ⟨rfl, rfl⟩)
    (by dsimp only [RblkTail]; fperm hm1 :
      (lkDecodeModel.inv rt st1 restRoots ⋆ region blk 216 ⋆ RblkTail) m1)
    (fun stO exO mO hpO hmO => by
      dsimp only; rw [ite_eq_left rfl]
      have hregO : (lkDecodeModel.inv rt stO (bagAdd exO restRoots) ⋆
          region blk (624 + tblCnt.toNat * 8) ⋆
          lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆ Rmv) mO := by
        rw [qa_region_624_split blk tblCnt.toNat hCntLe]; dsimp only [RblkTail] at hmO; fperm hmO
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
        (by fperm hmFOpt) (fun h => absurd h (by decide)))
    (fun nm st2 m2 hp2 hnm2 hm2 => ?_)
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let td0 := LkDecodeTcStateData.init nm 0#64
  have hTc0Bag : bagSingle nm = td0.bag := (LkDecodeTcStateData.init_bag nm 0#64).symm
  rw [hTc0Bag] at hm2
  have hm2Tc := sep_mono (P := lkTcStateMem blk rt 0#64 0#64 nm 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag 0#64 0#64))
    (fun _ h => LkDecodeTcStateData.init_mem st2 h) (by fperm hm2)
  have hVer0 : lkTcEnvVerTag 0#64 0#64 = 0#64 := rfl; rw [hVer0] at hm2Tc
  have hMvTc0 : sfSafeTcInv st2 blk 0#64 td0 := sfSafeTcInv_mvInit st2 blk nm hblkNe hnm2
  obtain ⟨c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, hm2a⟩ :=
    qa_region184_to_v2ModeV_init blk (by fperm hm2Tc)
  obtain ⟨nt0, nt1, nt2, nt3, nt4, nt5, nt6, hm2b⟩ :=
    qa_region56_to_nbTrig (blk + 448#64) (by fperm hm2a)
  obtain ⟨nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12, hm2c⟩ :=
    qa_region104_to_nbCtx (blk + 504#64) (by fperm hm2b)
  obtain ⟨a0, a1, hm2d⟩ := qa_region16_to_actx (blk + 608#64) (by fperm hm2c)
  obtain ⟨shInit, hshLen, hm2e⟩ :=
    qa_region_to_array64 (blk + 624#64) tblCnt.toNat (by omega) (by fperm hm2d)
  refine ⟨rsl, ev, roH, pm, cw, cs, pins, np, 1#32, padMv, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12,
    nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12, a0, a1, shInit,
    lkDecodeModel.inv rt st2 (bagAdd td0.bag restRoots) ⋆ td0.mem st2 blk rt 0#64 0#64 ⋆
    region (blk + 400#64) 48 ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
    univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆
    (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_outer,
    hCb, hshLen,
    by have hMvEq : FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv =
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
  have hHkInv4 : (lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
      pCb jitExecFn pes mvM st2 td0.bag ⋆
      (lkDecodeModel.inv rt st2 (bagAdd td0.bag restRoots) ⋆
       optRawArray64 lkDecodeModel st2 declsPtr dPtrs tokD ⋆ F_in)) m4 := by
    have hm4' := optRawArray64_preserve (fun t hl => hp02.2 _ _ t hl)
      (by fperm hm4 : (optRawArray64 lkDecodeModel st0 declsPtr dPtrs tokD ⋆ _) m4)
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
    have hBody4 := sep_mono
      (P' := lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
        jitExecFn pes mvM st2 td0.bag)
      (fun _ hb =>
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
      lkSfV2ModeVBlkInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt
        pCb jitExecFn pes mvM st hb mH → q = blk → q ∈ mH := by
    intro st hb mH q hH hq; subst hq
    obtain ⟨mB, _, hu, _, ⟨_, mvTc, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmB⟩, _⟩ := sep_iff.mp hH
    rw [← hu, union_eq, mem_union_iff]
    exact Or.inl (sep_mem_of_left (by fperm hmB : (mvTc.mem st q rt 0#64 _ ⋆ _) mB)
      fun _ htc => mvTc.mem_base htc)
  refine sfV2Leaf_checkFileFromEmpty_joint (DeclPost := DeclPost)
    (needRoots := sfModeVRootsBag rsl ev roH pm cw cs pes) ro Ψ
    hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hPostMono
    (lkSfV2ModeVBlkInv_local (sfSafeTcInv_mvLocal rt blk) hMvRoots) hHookMem hrtNe hMvRoots
    (hStepSafe blk hblkNe) (fun eR sR => hAdSound eR sR (blk + 400#64)) hdLen hmax hSupAll
    (fun i hi => ⟨hp02.1 _ _ (hdAll i hi).2 (hdAll i hi).1, (hdAll i hi).2⟩)
    (by fperm hHkInv4) fun rc st5 ex5 hBag5 m5 hp25 hm5 hSnd5 => ?_
  refine qa_mv_extract_hits_cont hm5 fun hits m6 hm6 => ?_
  obtain ⟨mBody, mRest6, hu6, hd6, hBody6, hRest6⟩ := sep_iff.mp (by fperm hm6 :
    (lkSfV2ModeVBlkBodyInv sfSafeTcInv rt blk rsl ev roH pm cw cs pins np nbTbl tblCnt jitExecFn
      pes mvM st5 hBag5 ⋆ _) m6)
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
        bagAdd mvTc'.bag (bagAdd ex5 restRoots) := by funext q; simp only [bagAdd]; omega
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
      rw [← hBagEq]; exact sep_iff.mpr ⟨mBody, mRest6, hu6, hd6, hmBody6, by fperm hRest6⟩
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
      (fun _ h => qa_nbTrig_to_region56 h) (by fperm hMid)
    have h3 := sep_mono
      (P := lkSfNativeBinCtxMem (blk + 504#64) blk pins np nbTbl tblCnt
        (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
        roH pm cw nmrd' nfl' nrsv')
      (fun _ h => qa_nbCtx_to_region104 h) (by fperm h2)
    have h4 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64))
      (fun _ h => qa_actx_to_region16 h) (by fperm h3)
    have h5 := sep_mono (P := fun mH => ∃ misses rej : BitVec 64,
        lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 hits misses rej mH)
      (fun _ ⟨_, _, h⟩ => by
        simpa [sep_emp] using UnivArenaDriverWpModeV.lkAccelHooksMem_to_region48
          (R := emp) (by rwa [sep_emp])) (by fperm h4)
    have h6 := qa_array64_to_region (blk + 624#64) shs' (by rw [hshL']; omega) (by fperm h5)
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
    (F := Fblk) (by dsimp only [Fblk]; fperm hm6Reg) fun st7 ex7 m7 hp57 hm7 => ?_
  have hBlkLive7 := hp57.2 blk (624 + tblCnt.toNat * 8) bCap (Or.inl rfl) hBlkLive5
  have hReg7 : (lkDecodeModel.inv rt st7 (bagAdd (bagAdd ex7 ex5) restRoots) ⋆
      region blk (624 + tblCnt.toNat * 8) ⋆
      lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
      (FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
       univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
       (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer)) m7 := by
    rw [qa_region_624_split blk tblCnt.toNat hCntLe, bagAdd_assoc]
    dsimp only [Fblk] at hm7; fperm hm7
  refine lkDecodeInv_mheap_free ⟨st7, bagAdd (bagAdd ex7 ex5) restRoots,
    624 + tblCnt.toNat * 8, bCap,
    FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
    univPinArrayMem pins pes ⋆ optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
    (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_outer,
    hBlkLive7, hReg7, fun st8 m8 hp78 hm8 => ?_⟩
  have hInFblk : ∀ q, (q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨
      ∀ mO, F_outer mO → q ∈ mO) → ∀ mF, Fblk mF → q ∈ mF := by
    intro q hq mF hmF; rcases hq with hqp | ⟨hne, hqd⟩ | hO
    · rw [hqp]; exact sep_mem_of_left (by dsimp only [Fblk] at hmF; fperm hmF :
        (univPinArrayMem pins pes ⋆ _) mF) fun _ hpa => qa_univPinArrayMem_mem_base (by omega) hpa
    · rw [hqd]; exact sep_mem_of_left (by dsimp only [Fblk] at hmF; fperm hmF :
        (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) mF)
        fun _ hd => lkSfV2OptRawArray64MemBase hne hd
    · exact sep_mem_of_left (by dsimp only [Fblk] at hmF; fperm hmF : (F_outer ⋆ _) mF) hO
  have hp08 : LkDecodePreservesOn st0 st8 restRoots
      (fun q => q = pins ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mO, F_outer mO → q ∈ mO) := by
    refine ⟨fun q v hq hd => hp78.1 q v (bagAdd_pos_right hq)
        (hp57.1 q v (bagAdd_pos_right hq) (hp25.1 q v hq (hp02.1 q v hq hd))),
      fun q sz tk hk hl => ?_⟩
    have hneB : q ≠ blk := hblkFresh q sz tk hl
    have hk25 : q = blk ∨ (declsPtr ≠ 0#64 ∧ q = declsPtr) ∨ ∀ mF, F_in mF → q ∈ mF := by
      rcases hk with hqp | hd | hO
      · exact Or.inr (Or.inr fun mF hmF => by
          rw [hqp]; exact sep_mem_of_left (by dsimp only [F_in] at hmF; fperm hmF :
            (univPinArrayMem pins pes ⋆ _) mF) fun _ hpa =>
            qa_univPinArrayMem_mem_base (by omega) hpa)
      · exact Or.inr (Or.inl hd)
      · exact Or.inr (Or.inr fun mF hmF =>
          sep_mem_of_left (by dsimp only [F_in] at hmF; fperm hmF :
            (F_outer ⋆ (FullWpDecode.sfModeVSpecMem mvPtr rsl ev roH pm cw cs pins np 1#32 padMv ⋆
              univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack blk (624 + tblCnt.toNat * 8) bCap ⋆
              (if outHits = 0#64 then emp else cell64 outHits 0#64))) mF) hO)
    exact hp78.2 q sz tk hneB
      (hp57.2 q sz tk (Or.inr (hInFblk q hk)) (hp25.2 q sz tk hk25 (hp02.2 q sz tk hl)))
  have hDeclNotBlk : declsPtr ≠ 0#64 → declsPtr ≠ blk := fun hne heq => by
    obtain ⟨mA, mB, _, hdAB, hA, hB⟩ := sep_iff.mp (by fperm hReg7 :
      (region blk (624 + tblCnt.toNat * 8) ⋆
        (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _)) m7)
    have := mem_inter_iff.mpr ⟨region_mem_base (by omega) hA,
      sep_mem_of_left hB fun _ hd => heq ▸ lkSfV2OptRawArray64MemBase hne hd⟩
    rw [← inter_eq, hdAB] at this; exact Std.ExtHashMap.not_mem_empty this
  have hm8' := optRawArray64_preserve
    (fun t hl => hp78.2 declsPtr (dPtrs.length * 8) t (hDeclNotBlk hl.2.1)
      (hp57.2 declsPtr (dPtrs.length * 8) t
        (Or.inr (hInFblk declsPtr (Or.inr (Or.inl ⟨hl.2.1, rfl⟩)))) hl))
    (by fperm hm8 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m8)
  exact hQ rc hits st8 (bagAdd ex7 ex5) m8 hp08 (by fperm hm8') hSnd5

private theorem qa_freeArrAb_post {StreamProp : List LkDecl → Prop}
    {slabPtr filePtr ab declsPtr outHits : BitVec 64}
    {abCap : Nat} {bs : List UInt8} {declsM : List LkDecl} {dPtrs : List (BitVec 64)}
    {tokD : Option Nat} {ex5 : Bag} {R_mv F_init : Mem 64 → Prop} {Q : Post [i64]}
    {rc : BitVec 32} {hitsOut : BitVec 64} {stX : DecodeSt} {exX : Bag} {mX : Mem 64}
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (hPure : sfDecodeFilePure bs = some declsM)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hSndRc : rc = 0#32 → StreamProp declsM) (habX : lkDecodeModel.rawLive stX ab 88 abCap)
    (hmX : (lkDecodeModel.inv slabPtr stX
        (bagAdd exX (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty))) ⋆
      optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆ cell64 ab declsPtr ⋆
      cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆
      (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init) mX)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    lkCps (univFreeObjArraySpec lkDecodeModel)
      (slabPtr, declsPtr, BitVec.ofNat 64 declsM.length, ()) (fun () mC =>
      lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
        ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
          lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
            (Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) mE) ∧
            ((if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64) = 0#64 →
              ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ StreamProp ds)) mD) mC)
      mX := by
  have hLenTn : (BitVec.ofNat 64 declsM.length).toNat = declsM.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAbNeD : ab ≠ declsPtr := by
    by_cases hdp0 : declsPtr = 0#64; · rw [hdp0]; exact habNe
    exact sep_disjoint_mem_ne (by fperm hmX :
      (cell64 ab declsPtr ⋆ (optRawArray64 lkDecodeModel stX declsPtr dPtrs tokD ⋆ _)) mX)
      (fun _ hc => cell64_mem_base hc)
      (fun _ hR => sep_mem_of_left hR fun _ hO => lkSfV2OptRawArray64MemBase hdp0 hO)
  refine ⟨hslabNe, by rw [hLenTn]; omega, stX, dPtrs, tokD, bagAdd exX ex5,
    cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ bytes filePtr bs ⋆ R_mv ⋆
      (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init,
    by rw [hLenTn]; exact hdLen,
    by have hb : bagAdd (bagOfNzList dPtrs) (bagAdd exX ex5) =
           bagAdd exX (bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)) := by
         funext q; simp only [bagAdd, bagEmpty]; omega
       rw [hb]; fperm hmX,
    fun stY exY mY hpY _ hmY => lkSfV2FreeAbRtDestroy (rc := rc)
      (d0 := declsPtr) (d1 := BitVec.ofNat 64 declsM.length) (rtsX := bagAdd exY (bagAdd exX ex5))
      (Q := fun (rc64, ()) mE => Q (rc64, ()) mE ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ StreamProp ds))
      (F_keep := (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init)
      (R_drop := bytes filePtr bs ⋆ R_mv) (hpY.2 ab 88 abCap hAbNeD habX)
      (by unfold FullWpDecode.sfModeVSpecMem at hmY; unfold lkSfModeVSpecMem; fperm hmY)
      (fun lk m' Rh hm' => ⟨hQ _ hitsOut m' Rh (by fperm hm'), fun h0 => by
        by_cases hlk : rc.setWidth 64 = 0#64 ∧ lk ≠ 0#64
        · rw [ite_eq_left hlk] at h0; exact absurd h0 (by decide)
        · rw [ite_eq_right hlk] at h0
          exact ⟨declsM, hPure, hSndRc ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp h0)⟩⟩)⟩

private theorem qa_checkArenaNative_joint (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {slabPtr slabLen filePtr mvPtr outHits pCb pExec nbTbl pCnt tblCnt : BitVec 64}
    {bs mvBs : List UInt8} {R_mv F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPostMono : ∀ d lke1 lke2 e1 e2, e1.LE e2 → EnvFreshAligned lke2 e2 →
      DeclPost d lke1 e1 → DeclPost d lke2 e2)
    (hFileNe : filePtr ≠ 0#64) (hBsFit : bs.length < 2 ^ 64) (hdisj0 : m0.inter ro.mem = ∅)
    (hMvFit : mvPtr ≠ 0#64 → mvBs.length < 2 ^ 64)
    (hMvSafe : mvPtr ≠ 0#64 → sfModeVBlobHeaderSafe mvBs = true)
    (hMvLoc : mvPtr ≠ 0#64 → ∃ Rro, (bytes mvPtr mvBs ⋆ Rro) ro.mem)
    (hCb : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : mvPtr ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hTblAddr : mvPtr ≠ 0#64 → ro.addr "lk_sf_native_bin_table" = some nbTbl)
    (hCntAddr : mvPtr ≠ 0#64 → ro.addr "lk_sf_native_bin_count" = some pCnt ∧
      ∀ m : Mem 64, m.inter ro.mem = ∅ → loadVal (roLoadMem ro.mem m) i64 pCnt = some tblCnt)
    (hCntLe : mvPtr ≠ 0#64 → tblCnt.toNat ≤ 1024)
    (hStepPlainSafe : mvPtr = 0#64 →
      SfDeclStepTotalSafe
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMvSafe : mvPtr ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mvBs = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec
            (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
              lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
          (fun _ => True) sfSafeEnvInv sfSafeTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl tblCnt
            pCb pExec pes mvM) (fun q => q = blk))
    (hAdSound : ∀ (envRaw stRaw hooks : BitVec 64) (budSub bud : VBudget)
        (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad slabPtr 0#64 envRaw stRaw
        hooks ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB slabPtr envRaw budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn slabPtr)
        [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore slabPtr H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envRaw lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (slabPtr, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (slabPtr, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn slabPtr)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen slabPtr) H4 envRaw lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False))
    (hm0 : (bytes filePtr bs ⋆ R_mv ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQ : ∀ (rc64 hits : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop),
      ((if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m') :
    let StreamProp (ds : List LkDecl) : Prop :=
      ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv' : LkEnv) (env' : Spec.VEnv),
        WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
        TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
        EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
        (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
            (.const stdFalseName [])) ∧
        (∀ d ∈ ds, DeclPost d lkenv' env')
    lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      (lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
        (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
        (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
        (lkSfV2CheckFileModeVWithJitSpec ro
          (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
          c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
          lkCpp0AccelHooksInitSpec (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec
            sfEnvInitSpec lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec
              c0MheapFreeSpec lkTcStateInitExtSpec lkTcStateDestroyExtSpec
              (sfV2CapstoneDeclOutSpec ro Ψ Γ0))))
        (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
          lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
            lkTcStateInitExtSpec lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0)))
        (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
      lkRtDestroySpec (slabPtr, slabLen, filePtr, BitVec.ofNat 64 bs.length, mvPtr, outHits, ()) m0
      (fun (rc64, ()) m' => Q (rc64, ()) m' ∧
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ StreamProp ds))
      (fun _ _ _ _ => False) := by
  intro StreamProp
  refine lkSfV2ArenaStage1RoDisj (R_buf := bytes filePtr bs ⋆ R_mv) hdisj0 (by fperm hm0)
    (fun rc64 m' Rh hne hm' => ⟨hQ rc64 0#64 m' Rh hm', fun h => absurd h hne⟩)
    fun ab abCap st0 m4 hslabNe habNe hge88 hnwAb hdisj4 habLive0 hm4 => ?_
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let mvZero := FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#32 0#32
  refine ⟨hdisj4, hslabNe, hFileNe, habNe, qa_ab_off_ne hge88 hnwAb (by decide) (by decide),
    bs, st0, bagEmpty, 0#64, 0#64, mvZero ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0,
    hBsFit, rfl, by dsimp only [mvZero, F_keep0]; fperm hm4,
    fun rcE stE exE m5 hrcNe hpE hm5 _ => by
      dsimp only; rw [ite_eq_left hrcNe]
      exact lkSfV2FreeAbRtDestroy (rc := rcE)
        (Q := fun (rc64, ()) mE => Q (rc64, ()) mE ∧
          (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ StreamProp ds))
        (F_keep := F_keep0) (R_drop := bytes filePtr bs ⋆ R_mv) (hpE.2 ab 88 abCap habLive0)
        (by dsimp only [mvZero] at hm5; unfold FullWpDecode.sfModeVSpecMem at hm5
            unfold lkSfModeVSpecMem; fperm hm5)
        (fun lk m' Rh hm' => ⟨hQ _ 0#64 m' Rh (by dsimp only [F_keep0] at hm'; fperm hm'),
          fun h0 => by
            by_cases h1 : rcE.setWidth 64 = 0#64 ∧ lk ≠ 0#64
            · rw [ite_eq_left h1] at h0; exact absurd h0 (by decide)
            · rw [ite_eq_right h1] at h0
              exact absurd ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rcE).mp h0) hrcNe⟩),
    fun st5 ex5 declsPtr dPtrs tokD declsM m5 hp5 hdec5 hdLen hmax hden5 hm5 hdisj5 => ?_⟩
  dsimp only; rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
  have hPure : sfDecodeFilePure bs = some declsM :=
    (univDecodeFilePure_eq_sfDecodeFilePure bs).symm.trans hdec5
  have habLive5 : lkDecodeModel.rawLive st5 ab 88 abCap := hp5.2 ab 88 abCap habLive0
  let rts5 := bagAdd ex5 (bagAdd (bagOfNzList dPtrs) bagEmpty)
  by_cases hmv0 : mvPtr = 0#64
  · rw [ite_eq_right (Classical.not_not.mpr hmv0)]
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm5, ?_⟩
    refine sfV2Leaf_checkFileFromEmpty_joint (DeclPost := DeclPost) (needRoots := bagEmpty)
      (HookInv := sfPlainHookInv) (KeepRawHook := fun _ => False) (hBag := bagEmpty)
      (dPtrs := dPtrs) (tokD := tokD)
      (F_outer := bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)
      ro Ψ hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hPostMono
      (sfPlainHookInv_local rts5) (fun _ _ _ _ _ h => False.elim h) hslabNe
      (fun _ h => by simp [bagEmpty] at h) (hStepPlainSafe hmv0)
      (fun eR sR => hAdSound eR sR 0#64) hdLen hmax (sfDecodeFilePure_supported hPure).2
      (fun i hi => ⟨hden5 i hi, by
        dsimp only [rts5, bagAdd]
        have := qa_bagOfNzList_pos (List.getElem_mem (hdLen ▸ hi)) (hden5 i hi).1; omega⟩)
      (by have hb : bagAdd bagEmpty rts5 = rts5 := bagAdd_empty_left rts5
          rw [hb]
          have hm5' : (emp ⋆ (lkDecodeModel.inv slabPtr st5 rts5 ⋆
              optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
              (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
               cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
               lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0))) m5 := by
            dsimp only [rts5, mvZero, F_keep0] at hm5 ⊢; fperm hm5
          have hm5'' := sep_mono (P' := sfPlainHookInv st5 bagEmpty) (fun _ he => ⟨rfl, he⟩) hm5'
          fperm hm5'')
      fun rc stF exF hBagF mF hpF hmF hSndF => ?_
    obtain ⟨hHbEq, hmF2⟩ := sep_pure_l.mp (by fperm hmF : (sfPlainHookInv stF hBagF ⋆ _) mF)
    rw [emp_sep] at hmF2; subst hHbEq
    have habInF : ∀ mO, (bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0) mO → ab ∈ mO :=
      fun _ hmO => sep_mem_of_left (by fperm hmO : (cell64 ab declsPtr ⋆
        (bytes filePtr bs ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ mvZero ⋆
         lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0)) _)
        (fun _ hc => cell64_mem_base hc)
    have hb : bagAdd bagEmpty rts5 = rts5 := by funext q; simp [bagAdd, bagEmpty]
    rw [hb] at hmF2
    have habF := hpF.2 ab 88 abCap (Or.inr (Or.inr habInF)) habLive5
    dsimp only [lkCps, univFreeModeVSpecSpec]
    rw [ite_eq_right (not_or.mpr ⟨hslabNe, qa_ab_off_ne hge88 hnwAb (by decide) (by decide)⟩)]
    refine ⟨stF, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#32, 0#32, [], none,
      bagAdd exF rts5, optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆
        cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0,
      by rw [ite_eq_left rfl]; exact ⟨rfl, rfl⟩, ?_, fun stG exG mG hpG hmG => ?_⟩
    · have hb0 : bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
          (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64) (bagAdd (bagOfOpt 0#64)
            (bagAdd (bagOfPins ([] : List (BitVec 64 × BitVec 64))) (bagAdd exF rts5))))))) =
          bagAdd exF rts5 := by funext q; simp [bagAdd, bagOfOpt, bagOfPins, bagEmpty]
      simp only [List.map_nil]; rw [hb0]
      dsimp only [mvZero, univPinArrayMem, Option.elim] at hmF2 ⊢
      fperm hmF2
    · rw [ite_eq_left rfl] at hpG
      have hmGOpt := optRawArray64_preserve (fun t hl => hpG.2 _ _ t hl)
        (by fperm hmG : (optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ _) mG)
      refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmGOpt, ?_⟩
      have hbG : bagAdd exG (bagAdd exF rts5) = bagAdd (bagAdd exG exF) rts5 := by
        funext q; simp [bagAdd]; omega
      rw [hbG] at hmGOpt
      exact qa_freeArrAb_post (StreamProp := StreamProp) (tokD := tokD) (R_mv := R_mv)
        hslabNe habNe hPure hdLen hmax hSndF (hpG.2 ab 88 abCap habF)
        (by dsimp only [rts5, mvZero, F_keep0] at hmGOpt ⊢; fperm hmGOpt) hQ
  · rw [ite_eq_left hmv0]
    have ⟨hMv8, hMvTl⟩ := sfModeVBlobHeaderSafe_sound (hMvSafe hmv0)
    obtain ⟨Rro, hRro⟩ := hMvLoc hmv0
    refine ⟨hdisj5, Or.inr ⟨hslabNe, hmv0, qa_ab_off_ne hge88 hnwAb (by decide) (by decide),
      hdisj5, mvBs, st5, rts5, 0#32, optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆
        bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
        lkDecodeModel.rawSlack ab 88 abCap ⋆ R_mv ⋆ F_keep0,
      Rro, hMv8, hMvFit hmv0, hMvTl, hRro,
      by dsimp only [rts5, mvZero, F_keep0] at hm5 ⊢; fperm hm5,
      fun rcE stE exE m6 hrcNe hpE hm6 _ => by
        have hm6Opt := optRawArray64_preserve (fun t hl => hpE.2 _ _ t hl)
          (by fperm hm6 : (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m6)
        exact ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, by
          rw [ite_eq_left hrcNe]
          exact qa_freeArrAb_post (StreamProp := StreamProp) (tokD := tokD) (R_mv := R_mv)
            hslabNe habNe hPure hdLen hmax (fun h => absurd h hrcNe) (hpE.2 ab 88 abCap habLive5)
            (by dsimp only [rts5, mvZero, F_keep0] at hm6Opt ⊢; fperm hm6Opt) hQ⟩,
      fun st6 ex6 rsl ev roH pm cw cs pins np pes tokP mvM m6 hp6 hmvP hPr hm6 hd6 => ?_⟩⟩
    obtain ⟨hnp1, hnpLe, hpinsNe, hpesLen, hpinsLive, hMvDen⟩ := hPr
    let mvRoots := bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
      (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
        (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1))) rts5))))))
    let rts6 := bagAdd ex6 mvRoots
    let F_outer6 := lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ R_mv ⋆ bytes filePtr bs ⋆
      cell64 ab declsPtr ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init
    have hm6Opt := optRawArray64_preserve (fun t hl => hp6.2 _ _ t hl)
      (by dsimp only [rts6, mvRoots, rts5, F_keep0] at hm6 ⊢; fperm hm6 :
        (optRawArray64 lkDecodeModel st5 declsPtr dPtrs tokD ⋆ _) m6)
    refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hm6Opt, ?_⟩
    rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32)]
    refine ⟨pExec, hEx hmv0, ?_⟩
    have habInF6 : ∀ mO, F_outer6 mO → ab ∈ mO := fun _ hmO =>
      sep_mem_of_left (by dsimp only [F_outer6] at hmO; fperm hmO :
        (cell64 ab declsPtr ⋆ (lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ R_mv ⋆
          bytes filePtr bs ⋆ cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆
          lkDecodeModel.rawSlack ab 88 abCap ⋆ F_init)) _)
        (fun _ hc => cell64_mem_base hc)
    have hMvRoots6 : SfModeVRootsIn rsl ev roH pm cw cs pes rts6 := fun q hq => by
      dsimp only [rts6, mvRoots, sfModeVRootsBag, bagAdd] at hq ⊢; omega
    have hDen6 : ∀ (i : Nat) (hi : i < declsM.length),
        lkDecodeModel.denDecl st6 (dPtrs[i]'(hdLen ▸ hi)) (declsM[i]'hi) ∧
        0 < rts6 (dPtrs[i]'(hdLen ▸ hi)) := fun i hi => by
      have hpos5 : 0 < rts5 (dPtrs[i]'(hdLen ▸ hi)) := by
        dsimp only [rts5, bagAdd]
        have := qa_bagOfNzList_pos (List.getElem_mem (hdLen ▸ hi)) (hden5 i hi).1; omega
      exact ⟨hp6.1 _ _ hpos5 (hden5 i hi), by dsimp only [rts6, mvRoots, bagAdd]; omega⟩
    refine qa_checkFileModeV_joint (DeclPost := DeclPost) (dPtrs := dPtrs) (tokD := tokD)
      (F_outer := F_outer6) ro Ψ
      hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hPostMono hslabNe
      (qa_ab_off_ne hge88 hnwAb (by decide) (by decide)) (hCb hmv0) (hTblAddr hmv0)
      ⟨pCnt, (hCntAddr hmv0).1, (hCntAddr hmv0).2 m6 hd6⟩ (hCntLe hmv0) hnp1 hnpLe hpesLen
      hMvDen hMvRoots6
      (fun blk hblk => hStepMvSafe hmv0 blk rsl ev roH pm cw cs pins np pes mvM hblk hmvP
        hnp1 hnpLe hpinsNe hpesLen)
      hAdSound (sfDecodeFilePure_supported hPure).2 hmax hdLen hDen6
      (by dsimp only [rts6, mvRoots, rts5, F_outer6, F_keep0] at hm6Opt ⊢; fperm hm6Opt)
      fun rc hits stF exF m7 hpF hm7 hSndF => ?_
    have habF := hpF.2 ab 88 abCap (Or.inr (Or.inr habInF6)) (hp6.2 ab 88 abCap habLive5)
    have hpinsF := hpF.2 pins (np.toNat * 32) tokP (Or.inl rfl) hpinsLive
    dsimp only [lkCps, univFreeModeVSpecSpec]
    rw [ite_eq_right (not_or.mpr ⟨hslabNe, qa_ab_off_ne hge88 hnwAb (by decide) (by decide)⟩)]
    refine ⟨stF, rsl, ev, roH, pm, cw, cs, pins, np, 1#32, 0#32, pes, some tokP,
      bagAdd (bagAdd exF ex6) rts5,
      optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ bytes filePtr bs ⋆ cell64 ab declsPtr ⋆
        cell64 (ab + 8#64) (BitVec.ofNat 64 declsM.length) ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
        R_mv ⋆ (if outHits = 0#64 then emp else cell64 outHits hits) ⋆ F_init,
      by rw [ite_eq_right hpinsNe]; exact ⟨hpesLen, by omega, tokP, rfl, hpinsF⟩, ?_, ?_⟩
    · have hbEq : bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev) (bagAdd (bagOfOpt roH)
          (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw) (bagAdd (bagOfOpt cs)
            (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
              (bagAdd (bagAdd exF ex6) rts5))))))) =
          bagAdd exF rts6 := by funext q; dsimp only [rts6, mvRoots, bagAdd]; omega
      rw [hbEq]; dsimp only [F_outer6, Option.elim] at hm7 ⊢; fperm hm7
    · intro stG exG mG hpG hmG; rw [ite_eq_right hpinsNe] at hpG
      have hPinBase : ∀ m, univPinArrayMem pins pes m → pins ∈ m := fun _ hp =>
        region_mem_base (n := pes.length * 32) (by omega)
          (by simpa [sep_emp] using univPinArrayMem_to_region (base := pins) (xs := pes)
                (R := emp) (by omega) (by rw [sep_emp]; exact hp))
      have habNePins : ab ≠ pins := sep_disjoint_mem_ne
        (by dsimp only [F_outer6] at hm7; fperm hm7 :
          (cell64 ab declsPtr ⋆ (univPinArrayMem pins pes ⋆ _)) m7)
        (fun _ hc => cell64_mem_base hc) (fun _ hR => sep_mem_of_left hR hPinBase)
      have hDeclsNePins : declsPtr ≠ pins := by
        by_cases hdp0 : declsPtr = 0#64; · rw [hdp0]; exact hpinsNe.symm
        exact sep_disjoint_mem_ne
          (by dsimp only [F_outer6] at hm7; fperm hm7 :
            (optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆
              (univPinArrayMem pins pes ⋆ _)) m7)
          (fun _ hO => lkSfV2OptRawArray64MemBase hdp0 hO)
          (fun _ hR => sep_mem_of_left hR hPinBase)
      have hmGOpt := optRawArray64_preserve (fun t hl => hpG.2 _ _ t hDeclsNePins hl)
        (by fperm hmG : (optRawArray64 lkDecodeModel stF declsPtr dPtrs tokD ⋆ _) mG)
      refine ⟨declsPtr, BitVec.ofNat 64 declsM.length, _, by fperm hmGOpt, ?_⟩
      have hbG : bagAdd exG (bagAdd (bagAdd exF ex6) rts5) =
          bagAdd (bagAdd exG (bagAdd exF ex6)) rts5 := by funext q; simp [bagAdd]; omega
      rw [hbG] at hmGOpt
      exact qa_freeArrAb_post (StreamProp := StreamProp) (tokD := tokD) (R_mv := R_mv)
        hslabNe habNe hPure hdLen hmax hSndF (hpG.2 ab 88 abCap habNePins habF)
        (by dsimp only [rts5] at hmGOpt ⊢; fperm hmGOpt) hQ

private theorem qa_arenaSpecLiftNoWrap_core (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    {DeclPost : LkDecl → LkEnv → Spec.VEnv → Prop}
    {NPost : NativePost}
    {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64} {slabLen maxArena : Nat}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hPostMono : ∀ d lke1 lke2 e1 e2, e1.LE e2 → EnvFreshAligned lke2 e2 →
      DeclPost d lke1 e1 → DeclPost d lke2 e2)
    (hNPostMk : ∀ (ins : NativeInputs) (obs : NativeObs),
      obs.outs.size = 1 → obs.outs[0]!.length = 8 →
      (match ins[0]? with
        | none => True
        | some bs =>
          obs.rc = 0#64 →
          ∃ (ds : List LkDecl), sfDecodeFilePure bs = some ds ∧
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧ Spec.VEnv.empty.LE env' ∧
              (env'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
                ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
                  (.const stdFalseName [])) ∧
              (∀ d ∈ ds, DeclPost d lkenv' env')) →
      NPost ins obs)
    (hMal : Γ0.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ0.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvInit : Γ0.Has "lk_env_init" sfEnvInitSpec)
    (hEnvDest : Γ0.Has "lk_env_destroy" lkEnvDestroyExtSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hRtInit : Γ0.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
    (hAddReg : Γ0.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
    (hRtDest : Γ0.Has "lk_rt_destroy" lkRtDestroySpec)
    (hMalRo : Γ0.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
    (hDecFile : Γ0.Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
    (hDecShort : Γ0.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
    (hDecMv : Γ0.Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    (hFreeMv : Γ0.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
    (hFreeArr : Γ0.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel))
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64)
    (hStepPlainSafe : ∀ slabPtr,
      SfDeclStepTotalSafe
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec
            (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
              lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
          (fun _ => True) sfSafeEnvInv sfSafeTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
    (hAdSound : ∀ (rt envPtr stRaw hooks : BitVec 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              DeclPost decl lkenv' env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) NPost
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  have ⟨hStdFull, hStdShort⟩ := v2AdPost_has_all_driver_wrappers ro Ψ hxb
    (sfV2CapstoneDeclOutSpec_mono ro Ψ hxb) (sfV2CapstoneDeclOutSpec_has ro Ψ Γ0)
    hMal hFree hEnvInit hEnvDest hStInit hStDest hHkInit hRtInit hAddReg hRtDest hMalRo
    hDecFile hDecShort hDecMv hFreeMv hFreeArr
  intro ins hdom inBufs scrBufs hin hscr _ _ m0 hm hdisjRo
  obtain ⟨hA, _, hsz⟩ := lkSfV2SingleFileStd3Dom_implies_arenaDom hdom
  have hBsFit : ins[0]!.length < 2 ^ 64 := by
    unfold nativeArenaDom NativeAbi.guardDom lkSfV2SingleFileStd3Abi NativeAbi.ofArgs at hA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
    have hTot := hA.2
    cases ins with
    | mk l =>
      rcases l with _ | ⟨bs, _ | _⟩ <;> try (cases hsz)
      simp only [List.map, List.sum_cons, List.sum_nil] at hTot
      change bs.length < 2 ^ 64; omega
  rcases hin with ⟨hli, hgi⟩; rcases hscr with ⟨hls, hgs⟩
  have hli1 : inBufs.length = 1 := hli.trans hsz
  rcases inBufs with _ | ⟨⟨filePtr, fb⟩, _ | _⟩ <;> try (cases hli1)
  rcases scrBufs with _ | ⟨⟨slabPtr, sb⟩, _ | ⟨⟨hitsPtr, hb⟩, _ | _⟩⟩ <;> try (cases hls)
  have hfb : fb = ins[0]! := by rw [getElem!_pos ins 0 (by omega)]; exact hgi 0 (by omega)
  have hsb : sb = List.replicate slabLen 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 0 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  have hhb : hb = List.replicate 8 0 := by
    simpa [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs] using
      hgs 1 (by simp [lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs])
  subst hfb; subst hsb; subst hhb
  have hArgs : nativeArgs [(filePtr, ins[0]!)]
      [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
      (lkSfV2SingleFileStd3Abi slabLen).args.toList =
      (slabPtr, BitVec.ofNat 64 slabLen, filePtr, BitVec.ofNat 64 ins[0]!.length, hitsPtr, ()) := by
    simp [nativeArgs, evalNativeArg, lkSfV2SingleFileStd3Abi, NativeAbi.ofArgs,
      List.length_replicate]; rfl
  rw [hArgs]
  have hdisj0 : m0.inter ro.mem = ∅ := by
    apply ext_getElem?; intro k
    have hk : (ro.mem.inter m0)[k]? = none := by rw [hdisjRo]; exact getElem?_empty
    rw [inter_eq, getElem?_inter] at hk; rw [inter_eq, getElem?_inter, getElem?_empty]
    by_cases hr : k ∈ ro.mem
    · rw [ite_eq_left hr]; cases hm0k : m0[k]? with
      | none => rfl
      | some _ =>
        rw [ite_eq_left (mem_iff_isSome_getElem?.mpr (by simp [hm0k]))] at hk
        obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hr)
        rw [hb] at hk; cases hk
    · rw [ite_eq_right hr]
  have hCell0 : Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) = cell64 hitsPtr 0#64 := by
    change Eq ((List.replicate 8 (0 : UInt8)).At hitsPtr) =
      Eq ((Int.toBytes 8 (0#64 : BitVec 64).toInt).At hitsPtr)
    rw [show List.replicate 8 (0 : UInt8) = Int.toBytes 8 (0#64 : BitVec 64).toInt by decide]
  have hReg : (bytes filePtr ins[0]! ⋆ region slabPtr slabLen ⋆ cell64 hitsPtr 0#64) m0 := by
    dsimp only [arenaMem] at hm; rw [sep_emp, sep_emp, hCell0] at hm
    rcases sep_iff.mp hm with ⟨mA, mB, hu1, hd1, hmA, hmB⟩
    rcases sep_iff.mp hmB with ⟨mB1, mB2, hu2, hd2, hmB1, hmB2⟩
    have h1 : (bytes filePtr ins[0]! ⋆ (region slabPtr slabLen ⋆ cell64 hitsPtr 0#64)) m0 :=
      sep_iff.mpr ⟨mA, mB, hu1, hd1, hmA, sep_iff.mpr ⟨mB1, mB2, hu2, hd2,
        ⟨List.replicate slabLen 0, List.length_replicate, hmB1.symm⟩, hmB2⟩⟩
    fperm h1
  have hMkOut : ∀ (m' : Mem 64) (hits : BitVec 64) (Rh : Mem 64 → Prop),
      ((if hitsPtr = 0#64 then emp else cell64 hitsPtr hits) ⋆
       (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp) ⋆ Rh) m' →
      ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8 := by
    intro m' hits Rh hm'
    have hCell : ∃ v Rh', (cell64 hitsPtr v ⋆ Rh') m' := by
      by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh] at hm'; exact ⟨0#64, _, by fperm hm'⟩
      · rw [ite_eq_right hh, ite_eq_right hh] at hm'; exact ⟨hits, _, by fperm hm'⟩
    obtain ⟨v, Rh', hmV⟩ := hCell
    have hld : m'.loadBytes hitsPtr 8 = some (Int.toBytes 8 v.toInt) := by
      have h0 := loadBytes_sep_At (a := hitsPtr) (bs := Int.toBytes 8 v.toInt)
        (by rw [Int.toBytes_length]; decide) hmV
      rwa [Int.toBytes_length] at h0
    exact ⟨#[Int.toBytes 8 v.toInt], ArenaReadsOuts.singleton (j := 1) (len := 8)
      (bs := Int.toBytes 8 v.toInt) (by simpa using hld), rfl, by simp [Int.toBytes_length]⟩
  have hSlabTn : (BitVec.ofNat 64 slabLen).toNat = slabLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSlabFit]
  obtain ⟨pTbl, pCnt, pMv, pLen, _, Rmv, _, haTbl, haCnt, haMv, haLen, _, hmMv, _, hld⟩ :=
    rodataMemAt_extract_v2_count hconf
  have hLenNe : BitVec.ofNat 64 mv_kissat.length ≠ 0#64 := by rw [mv_kissat_length_eq]; decide
  by_cases hfp0 : filePtr = 0#64
  · subst hfp0; apply hStdShort
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec]
    refine ⟨pLen, BitVec.ofNat 64 mv_kissat.length, haLen, (hld m0 hdisj0).2, ?_⟩
    rw [ite_eq_left hLenNe]
    dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨pMv, haMv, ?_⟩
    have hmNull : (region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [hSlabTn]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    refine lkSfV2ArenaStage1RoDisj (R_buf := emp) hdisj0 (by rw [emp_sep]; exact hmNull)
      (fun rc64 m' Rh hne hm' => by
        obtain ⟨outs, hRO, hSzO, hLenO⟩ := hMkOut m' 0#64 (bytes 0#64 ins[0]! ⋆ Rh) (by fperm hm')
        refine ⟨outs, hRO, hNPostMk ins ⟨rc64, outs⟩ hSzO hLenO ?_⟩
        rw [Array.getElem?_eq_getElem (by omega)]; exact fun h0 => absurd h0 hne)
      fun ab abCap st0 m4 _ habNe hge88 hnwAb _ habLive0 hm4 => ?_
    refine ⟨habNe, qa_ab_off_ne hge88 hnwAb (by decide) (by decide), Or.inl rfl, 0#64, 0#64,
      lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64
        0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
        (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
        (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp),
      by rw [sep_emp] at hm4; fperm hm4, fun m5 hm5 => ?_⟩
    dsimp only; rw [ite_eq_left (by decide : (13#32 : BitVec 32) ≠ 0#32)]
    exact lkSfV2FreeAbRtDestroy (rc := 13#32)
      (Q := fun (rc64, ()) m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ NPost ins ⟨rc64, outs⟩)
      (F_keep := (if hitsPtr = 0#64 then emp else cell64 hitsPtr 0#64) ⋆
        (bytes 0#64 ins[0]! ⋆ if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp))
      (R_drop := emp) habLive0
      (by unfold FullWpDecode.sfModeVSpecMem at hm5; unfold lkSfModeVSpecMem; rw [sep_emp];
          fperm hm5)
      fun lk m' Rh hm' => by
        have hne : (if (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ lk ≠ 0#64 then 13#64
            else (13#32 : BitVec 32).setWidth 64) ≠ 0#64 := by
          by_cases h1 : (13#32 : BitVec 32).setWidth 64 = 0#64 ∧ lk ≠ 0#64
          · rw [ite_eq_left h1]; decide
          · rw [ite_eq_right h1]; decide
        obtain ⟨outs, hRO, hSzO, hLenO⟩ :=
          hMkOut m' 0#64 (bytes 0#64 ins[0]! ⋆ Rh) (by fperm hm')
        refine ⟨outs, hRO, hNPostMk ins _ hSzO hLenO ?_⟩
        rw [Array.getElem?_eq_getElem (by omega)]; exact fun h0 => absurd h0 hne
  · apply hStdFull
    dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps, TypeChecker.EngineWpState.lkCps,
      lkSfV2BuiltinMvLenRoSpec]
    refine ⟨pLen, BitVec.ofNat 64 mv_kissat.length, haLen, (hld m0 hdisj0).2, ?_⟩
    rw [ite_eq_left hLenNe]
    dsimp only [lkCps, TypeChecker.EngineWpState.lkCps, lkSfV2BuiltinMvPtrRoSpec]
    refine ⟨pMv, haMv, ?_⟩
    have hmFull : (bytes filePtr ins[0]! ⋆ emp ⋆
        region slabPtr (BitVec.ofNat 64 slabLen).toNat ⋆
        (if hitsPtr = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) ⋆
        (if hitsPtr = 0#64 then cell64 hitsPtr 0#64 else emp)) m0 := by
      rw [hSlabTn, sep_emp]; by_cases hh : hitsPtr = 0#64
      · rw [ite_eq_left hh, ite_eq_left hh]; fperm hReg
      · rw [ite_eq_right hh, ite_eq_right hh]
        have h1 := sep_mono (P := cell64 hitsPtr 0#64)
          (P' := fun m => ∃ old : BitVec 64, cell64 hitsPtr old m) (fun _ hc => ⟨0#64, hc⟩)
          (by fperm hReg)
        fperm h1
    have hSpec := qa_checkArenaNative_joint (DeclPost := DeclPost) (R_mv := emp) (mvBs := mv_kissat)
      ro Ψ hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0 hPostMono hfp0 hBsFit hdisj0
      (fun _ => by rw [mv_kissat_length_eq]; decide)
      (fun _ => sfModeVBlobHeaderSafe_mv_kissat)
      (fun _ => ⟨Rmv, hmMv⟩)
      (fun _ => hCb) (fun _ => hEx) (fun _ => haTbl)
      (fun _ => ⟨haCnt, fun m hd => (hld m hd).1⟩)
      (fun _ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hEntLe)
      (fun _ => hStepPlainSafe slabPtr)
      (fun _ blk rsl ev roH pm cw cs pins np pes mvM =>
        hStepMvSafe slabPtr pTbl blk rsl ev roH pm cw cs pins np pes mvM haTbl)
      (hAdSound slabPtr) hmFull
      (Q := fun (_, ()) m' => ∃ outs : NativeOutputs,
        ArenaReadsOuts m' [(slabPtr, List.replicate slabLen 0), (hitsPtr, List.replicate 8 0)]
          (lkSfV2SingleFileStd3Abi slabLen).outs outs ∧ outs.size = 1 ∧ outs[0]!.length = 8)
      (fun _ hits m' Rh hm' => hMkOut m' hits Rh hm')
    have hArM : SpecMono (lkSfCheckArenaNativeSpec
        (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
        (lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
          (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
          (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
          (lkSfV2CheckFileModeVWithJitSpec ro (lkSfV2NativeBinTablePtrRoSpec ro)
            (lkSfV2NativeBinTableCountRoSpec ro) c0MheapMallocSpec c0MheapFreeSpec
            lkTcStateInitExtSpec lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
            (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
              lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
                lkTcStateInitExtSpec lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0))))
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0)))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel))
        lkRtDestroySpec) := by
      have hOutM := sfV2CapstoneDeclOutSpec_mono ro Ψ hxb
      have hDeclsM := lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono lkTcStateDestroyExtSpec_mono hOutM
      have hFileM := lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2
        c0MheapFreeSpec_mono_d2 sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono hDeclsM
      have hTpM : SpecMono (lkSfV2NativeBinTablePtrRoSpec ro) := by
        rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, hp, hq⟩ hi; exact ⟨p, hp, hi _ _ hq⟩
      have hTcM : SpecMono (lkSfV2NativeBinTableCountRoSpec ro) := by
        rintro ⟨⟩ m Q1 Q2 _ _ ⟨p, n, hp, hl, hq⟩ hi; exact ⟨p, n, hp, hl, hi _ _ hq⟩
      have hMvM := @lkSfV2CheckFileModeVWithJitSpec_mono ro _ _ _ _ _ _ _ _ hTpM hTcM
        c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono
        lkTcStateDestroyExtSpec_mono lkCpp0AccelHooksInitSpec_mono_m hFileM
      have hDecFM : SpecMono (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) :=
        lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hi =>
          univDecodeFileSpec_mono _ _ _ _ _ _ _ h hi
      have hDecMvM : SpecMono (lkSfV2RoDisjSpec ro.mem
          (univDecodeModeVBlobRoSpec ro lkDecodeModel)) :=
        lkSfV2RoDisjSpec_mono ro.mem fun _ _ _ _ _ _ h hi =>
          univDecodeModeVBlobRoSpec_mono _ _ _ _ _ _ _ _ h hi
      have hFmM : SpecMono (univFreeModeVSpecSpec lkDecodeModel) :=
        fun _ _ _ _ _ _ h hi => univFreeModeVSpecSpec_mono _ _ _ _ _ _ _ h hi
      have hFaM : SpecMono (univFreeObjArraySpec lkDecodeModel) :=
        fun _ _ _ _ _ _ h hi => univFreeObjArraySpec_mono _ _ _ _ _ _ _ h hi
      have hRunM := lkSfV2RunArenaDecodedSpec_mono (ro := ro)
        (lkSfV2RoDisjSpec_mono ro.mem c0MheapMallocSpec_mono_d2) c0MheapFreeSpec_mono_d2
        hDecFM hDecMvM hMvM hFileM hFmM hFaM
      let S_run : Spec [i64, i64, i64, i64, i64] [i64] :=
        lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
          (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel))
          (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))
          (lkSfV2CheckFileModeVWithJitSpec ro (lkSfV2NativeBinTablePtrRoSpec ro)
            (lkSfV2NativeBinTableCountRoSpec ro) c0MheapMallocSpec c0MheapFreeSpec
            lkTcStateInitExtSpec lkTcStateDestroyExtSpec lkCpp0AccelHooksInitSpec
            (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
              lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
                lkTcStateInitExtSpec lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0))))
          (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
            lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
              lkTcStateInitExtSpec lkTcStateDestroyExtSpec (sfV2CapstoneDeclOutSpec ro Ψ Γ0)))
          (univFreeModeVSpecSpec lkDecodeModel) (univFreeObjArraySpec lkDecodeModel)
      rintro ⟨sp, sl, ip, il, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hi
      have hStep : ∀ m0,
          (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q1 (15#64, ()) m0
           else lkCps (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (sp, ()) (fun () m1 =>
             lkCps (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
               (sp, sp + 1600#64, sl - 1600#64, ()) (fun r2 m2 =>
               if r2.1 = 0#64 then lkCps lkRtDestroySpec (sp, ()) (fun () m3 => Q1 (15#64, ()) m3)
                 m2
               else lkCps S_run (sp, ip, il, mv, oh, ()) (fun r3 m3 =>
                 ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
                   (cell64 (sp + 1576#64) leaked ⋆ Rl) m3 ∧
                   lkCps lkRtDestroySpec (sp, ()) (fun () m4 =>
                     Q1 (if r3.1 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else r3.1, ()) m4) m3) m2) m1)
               m0) →
          (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q2 (15#64, ()) m0
           else lkCps (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (sp, ()) (fun () m1 =>
             lkCps (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
               (sp, sp + 1600#64, sl - 1600#64, ()) (fun r2 m2 =>
               if r2.1 = 0#64 then lkCps lkRtDestroySpec (sp, ()) (fun () m3 => Q2 (15#64, ()) m3)
                 m2
               else lkCps S_run (sp, ip, il, mv, oh, ()) (fun r3 m3 =>
                 ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
                   (cell64 (sp + 1576#64) leaked ⋆ Rl) m3 ∧
                   lkCps lkRtDestroySpec (sp, ()) (fun () m4 =>
                     Q2 (if r3.1 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else r3.1, ()) m4) m3) m2) m1)
               m0) := fun m0 h0 => by
        by_cases hb : sp = 0#64 ∨ sl.ult 4096#64 = true
        · rw [ite_eq_left hb] at h0 ⊢; exact hi _ _ h0
        · rw [ite_eq_right hb] at h0 ⊢
          refine lkCps_mono (lkSfV2RoDisjSpec_mono ro.mem lkRtInitSpec_mono_d2) h0 fun () m1 h1 =>
            lkCps_mono (lkSfV2RoDisjSpec_mono ro.mem lkRtAddRegionSpec_mono_d2) h1 fun r2 m2 h2 =>
              ?_
          by_cases hr2 : r2.1 = 0#64
          · rw [ite_eq_left hr2] at h2 ⊢
            exact lkCps_mono lkRtDestroySpec_mono_d2 h2 fun () m3 => hi _ _
          · rw [ite_eq_right hr2] at h2 ⊢
            refine lkCps_mono hRunM h2 fun r3 m3 ⟨lk, Rl, hm3, h3⟩ =>
              ⟨lk, Rl, hm3, lkCps_mono lkRtDestroySpec_mono_d2 h3 fun () m4 => hi _ _⟩
      dsimp only [lkSfCheckArenaNativeSpec, sfWriteOptU64] at h ⊢
      by_cases hoh : oh = 0#64
      · rw [ite_eq_left hoh] at h ⊢; exact hStep m h
      · rw [ite_eq_right hoh] at h ⊢
        rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m0 hm0 => hStep m0 (hk m0 hm0)⟩
    exact hArM _ _ _ _ _ _ hSpec fun ⟨rc64, ⟨⟩⟩ m' ⟨⟨outs, hRO, hSzO, hLenO⟩, hSnd⟩ => by
      refine ⟨outs, hRO, hNPostMk ins ⟨rc64, outs⟩ hSzO hLenO ?_⟩
      rw [Array.getElem?_eq_getElem (by omega)]
      rw [getElem!_pos ins 0 (by omega)] at hSnd; exact hSnd

public section

/-! ## 3. Top-Level `hS3QuotSound`-Free `ArenaSpecLiftNoWrap` Closures (`0` Extra Hyps!) -/

/-- **Top-Level Arch-Free `lk_sf_v2_check_single_file_std3` Closure Eliminating `hS3QuotSound`
Completely (`v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed`, ONLY `hAdSound` Remaining!):**
takes the **EXACT** hypotheses of
`UnivV2SoundStepLeafCloseTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_leafClosed` **MINUS**
`hS3QuotSound` (`0` extra hypotheses!), discharging `lk_sf_v2_check_std3_decl` across ALL `7/7`
declaration kinds (including `.quotDecl`!) unconditionally! -/
theorem v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed (ro : RoState) (Ψ : CodeSpecEnv)
    {Γ0 : Env} {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64}
    {slabLen maxArena : Nat}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hMal : Γ0.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ0.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvInit : Γ0.Has "lk_env_init" sfEnvInitSpec)
    (hEnvDest : Γ0.Has "lk_env_destroy" lkEnvDestroyExtSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hRtInit : Γ0.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
    (hAddReg : Γ0.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
    (hRtDest : Γ0.Has "lk_rt_destroy" lkRtDestroySpec)
    (hMalRo : Γ0.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
    (hDecFile : Γ0.Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
    (hDecShort : Γ0.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
    (hDecMv : Γ0.Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    (hFreeMv : Γ0.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
    (hFreeArr : Γ0.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel))
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64)
    (hStepPlainSafe : ∀ slabPtr,
      SfDeclStepTotalSafe
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec
            (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
              lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
          (fun _ => True) sfSafeEnvInv sfSafeTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
    (hAdSound : ∀ (rt envPtr stRaw hooks : BitVec 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3Post
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  have hMonoDH := (sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA
    hM0 hA0).2.2.2.2.2.1
  refine qa_arenaSpecLiftNoWrap_core (DeclPost := fun _ _ _ => True)
    (NPost := lkSfV2SingleFileStd3Post) ro Ψ hxb hL1 hShortNm hGd hGdCore hΨM hΨA hM0 hA0
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun ins obs hSz hLen hS => ⟨hSz, hLen, by
      cases h0 : ins[0]? with
      | none => trivial
      | some bs =>
        rw [h0] at hS; intro hrc
        obtain ⟨ds, hdec, bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons, _⟩ := hS hrc
        exact ⟨ds, hdec, bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons⟩⟩)
    hMal hFree hEnvInit hEnvDest hStInit hStDest hHkInit hRtInit hAddReg hRtDest hMalRo
    hDecFile hDecShort hDecMv hFreeMv hFreeArr hconf hEntLe hCb hEx hSlabFit hArenaFit
    hStepPlainSafe hStepMvSafe ?_
  intro rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw opsRaw
    pChk pES pIP pDE pAI decl Roots RoFrame F2 m3 Q3 ExtFrame hR hG hGt hRf hS hD hRt hI hO hm3
    hP3
  exact hMonoDH _ _ _ _ _ _ _ _
    (fun ⟨rc, ⟨⟩⟩ m4 ⟨hq, hok⟩ => ⟨hq, fun hrc0 =>
      let ⟨bs', b', oc', lke', e', H4, F4, hwf', htr', hal', hle', hL24, hO4, hC4⟩ := hok hrc0
      ⟨bs', b', oc', lke', e', H4, F4, hwf', htr', hal', hle', trivial, hL24, hO4, hC4⟩⟩)
    (hAdSound rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw opsRaw
      pChk pES pIP pDE pAI decl Roots RoFrame F2 m3 Q3 hR hG hGt hRf hS hD hRt hI hO hm3 hP3)

/-- **Strengthened `hS3QuotSound`-Free `ArenaSpecLiftNoWrap` Closure with Explicit Declaration
Containment (`v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed_declContains`):**
certifies `lkSfV2SingleFileStd3DeclContainsPost` (`SfStreamSoundDeclContainsCastB8 ds`: EVERY
decoded declaration `d ∈ ds` is recorded in `lkenv'` and reflected in `env'`) with ZERO
`hS3QuotSound`! -/
theorem v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed_declContains (ro : RoState)
    (Ψ : CodeSpecEnv) {Γ0 : Env} {entries : List NativeBinTableEntry} {pCb pExec : BitVec 64}
    {slabLen maxArena : Nat}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hGdCore : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataCoreSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (hMal : Γ0.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ0.Has "c0_mheap_free" c0MheapFreeSpec)
    (hEnvInit : Γ0.Has "lk_env_init" sfEnvInitSpec)
    (hEnvDest : Γ0.Has "lk_env_destroy" lkEnvDestroyExtSpec)
    (hStInit : Γ0.Has "lk_tc_state_init" lkTcStateInitExtSpec)
    (hStDest : Γ0.Has "lk_tc_state_destroy" lkTcStateDestroyExtSpec)
    (hHkInit : Γ0.Has "lk_cpp0_accel_hooks_init" lkCpp0AccelHooksInitSpec)
    (hRtInit : Γ0.Has "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec))
    (hAddReg : Γ0.Has "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec))
    (hRtDest : Γ0.Has "lk_rt_destroy" lkRtDestroySpec)
    (hMalRo : Γ0.Has "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec))
    (hDecFile : Γ0.Has "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)))
    (hDecShort : Γ0.Has "lk_sf_decode_file" sfDecodeFileShortSpec)
    (hDecMv : Γ0.Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)))
    (hFreeMv : Γ0.Has "lk_sf_free_mode_v_spec" (univFreeModeVSpecSpec lkDecodeModel))
    (hFreeArr : Γ0.Has "lk_sf_free_obj_array" (univFreeObjArraySpec lkDecodeModel))
    (hconf : RoConformsAt (lkSfV2FullModWithRodata "lk_sf_native_bin_table" entries) ro)
    (hEntLe : entries.length ≤ 1024)
    (hCb : ro.codeAddr "lk_sf_v2_accel_cb" = some pCb)
    (hEx : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hSlabFit : slabLen < 2 ^ 64) (hArenaFit : maxArena < 2 ^ 64)
    (hStepPlainSafe : ∀ slabPtr,
      SfDeclStepTotalSafe
        (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
          c0MheapMallocSpec c0MheapFreeSpec
          (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
            lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
        (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty slabPtr 0#64
        sfPlainHookInv (fun _ => False))
    (hStepMvSafe : ∀ (slabPtr nbTbl blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        ro.addr "lk_sf_native_bin_table" = some nbTbl →
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe
          (lkSfV2CheckDeclHooksSpec ro lkSfV2DeclDepthNoMDataSpec lkSfV2CheckStd3DeclSpec
            c0MheapMallocSpec c0MheapFreeSpec
            (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
              lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec))
          (fun _ => True) sfSafeEnvInv sfSafeTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) slabPtr (blk + 400#64)
          (lkSfV2ModeVBlkInv sfSafeTcInv slabPtr blk rsl ev roH pm cw cs pins np nbTbl
            (BitVec.ofNat 64 entries.length) pCb pExec pes mvM) (fun q => q = blk))
    (hAdSound : ∀ (rt envPtr stRaw hooks : BitVec 64)
        (budSub bud : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (lkenv : LkEnv) (env : Spec.VEnv) (H2 : LkHeapMap) (envD : LkDecodeEnvData)
        (declPtr ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64) (decl : LkDecl)
        (Roots : BitVec 64 → Prop) (RoFrame F2 : Mem 64 → Prop)
        (m3 : Mem 64) (Q3 : Post [i32]),
      let ExtFrame := SfDeclStepExtFrame sfTcStateInitMem sfScratchPad rt 0#64 envPtr stRaw hooks
        ctxRaw opsRaw RoFrame
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclGuardOk 64 decl → LkDeclStd3GateOk H2 envD decl →
      LkEnvDataReflectsLkEnv H2 envD lkenv → SfSupportedDecl decl →
      LiveDeclIn H2 declPtr decl → Roots declPtr →
      SfDeclLoopInvCastB rt envPtr budSub bud oc lkenv env H2 m3 →
      SfScratchOwned (sfScratchOwn rt) [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m3 →
      (LkLiveHeapInvCore rt H2 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       lkEnvLiveMem H2 envPtr lkenv ⋆ ExtFrame ⋆ F2) m3 →
      lkCps (lkEnvAddDeclExtSpec Ψ lkExprCheckStructuralSafeSpec
          lkEnvUpdateCleanSingleSafeSpec lkEnvAddQuotSafeSpec)
        (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) Q3 m3 →
      foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
        [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envPtr, declPtr, 1#32, opsRaw, ()) m3
        (fun (rc, ()) m4 =>
          Q3 (rc, ()) m4 ∧
          (rc = 0#32 →
            ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
              (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
              WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
              TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
              EnvFreshAligned lkenv' env' ∧
              env.LE env' ∧
              LkEnvContainsDecl lkenv' decl ∧
              VEnvContainsDecl env' decl ∧
              LkHeapLeOn (HeapReach H2 Roots) H2 H4 ∧
              SfScratchOwned (sfScratchOwn rt)
                [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] m4 ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H4 envPtr lkenv' ⋆
                region opsRaw 56 ⋆ ExtFrame ⋆ F4) m4))
        (fun _ _ _ _ => False)) :
    ArenaSpecLiftNoWrap ro.mem (lkSfV2SingleFileStd3Abi slabLen)
      (lkSfV2SingleFileStd3Dom slabLen maxArena) lkSfV2SingleFileStd3DeclContainsPost
      (foldFnEnv ro Ψ Γ0 lkSfV2AdPostFns "lk_sf_v2_check_single_file_std3"
        [i64, i64, i64, i64, i64] [i64]) := by
  have hMonoDH := (sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA
    hM0 hA0).2.2.2.2.2.1
  refine qa_arenaSpecLiftNoWrap_core
    (DeclPost := fun d lke e => LkEnvContainsDecl lke d ∧ VEnvContainsDecl e d)
    (NPost := lkSfV2SingleFileStd3DeclContainsPost) ro Ψ hxb hL1 hShortNm hGd hGdCore
    hΨM hΨA hM0 hA0
    (fun d _ _ _ _ hle hal ⟨_, hV⟩ =>
      let hV' := vEnvContainsDecl_mono_le hle hV
      ⟨vEnvContainsDecl_to_lkEnv hal hV', hV'⟩)
    (fun ins obs hSz hLen hS => ⟨hSz, hLen, by
      cases h0 : ins[0]? with
      | none => trivial
      | some bs =>
        rw [h0] at hS; intro hrc
        obtain ⟨ds, hdec, bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons, hcont⟩ := hS hrc
        exact ⟨ds, hdec, bs', b', oc', lke', env', hwf, htr, hfr, hle, hcons, hcont⟩⟩)
    hMal hFree hEnvInit hEnvDest hStInit hStDest hHkInit hRtInit hAddReg hRtDest hMalRo
    hDecFile hDecShort hDecMv hFreeMv hFreeArr hconf hEntLe hCb hEx hSlabFit hArenaFit
    hStepPlainSafe hStepMvSafe ?_
  intro rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw opsRaw
    pChk pES pIP pDE pAI decl Roots RoFrame F2 m3 Q3 ExtFrame hR hG hGt hRf hS hD hRt hI hO hm3
    hP3
  exact hMonoDH _ _ _ _ _ _ _ _
    (fun ⟨rc, ⟨⟩⟩ m4 ⟨hq, hok⟩ => ⟨hq, fun hrc0 =>
      let ⟨bs', b', oc', lke', e', H4, F4, hwf', htr', hal', hle', hCL, hCV, hL24, hO4, hC4⟩ :=
        hok hrc0
      ⟨bs', b', oc', lke', e', H4, F4, hwf', htr', hal', hle', ⟨hCL, hCV⟩, hL24, hO4, hC4⟩⟩)
    (hAdSound rt envPtr stRaw hooks budSub bud oc lkenv env H2 envD declPtr ctxRaw opsRaw
      pChk pES pIP pDE pAI decl Roots RoFrame F2 m3 Q3 hR hG hGt hRf hS hD hRt hI hO hm3 hP3)

end

#assert_std3 v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed
#assert_std3 v2AdPost_std3_arenaSpecLiftNoWrap_dom_quotClosed_declContains

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2QuotAndNonIndSoundQuotArena
