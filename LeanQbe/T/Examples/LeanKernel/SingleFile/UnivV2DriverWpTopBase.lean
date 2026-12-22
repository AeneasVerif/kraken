/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpModeV
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.StepSimp
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Single-File Driver — Top-Level Base: RO-Disjoint WPs, CastB Soundness & Arena Stage Helpers
(`SingleFile/UnivV2DriverWpTopBase`)

`0` ISA imports, `framecalc.check true`, `autoImplicit false`, `XPost := False`, `#assert_std3`,
`0` `sorry`/`axiom`/`unsafe`/`maxHeartbeats`, `0` new `structure`/`inductive`/`class`/`abbrev`:
1. Framed-RO disjointness specs (`lkSfV2RoDisjSpec`) + `T.FnSpec` → `T.FnSpecRo` lifters.
2. Compiled QBE WPs (`Func.wpRoInd`) for `lk_sf_v2_run_arena_decoded`,
   `lk_sf_v2_check_arena_native`, and `lk_sf_v2_check_single_file_std3`.
3. Full-freeing (`ZERO SfTcStateFrameOk`, policy-free) total memory safety + universal `CastB`
   soundness for `lk_sf_v2_check_file_from_empty`, `lk_sf_v2_check_file_mode_v_with_jit` (keeping
   explicit `jit_exec_fn` slot), `lk_sf_v2_check_arena_native`, and TRUE 1-input
   `lk_sf_v2_check_single_file_std3` reading baked-in `.rodata` `mv_kissat`.
4. Exact 5-arg 1-input `NativeAbi` (`lkSfV2SingleFileStd3Abi`) and `ArenaSpecLiftNoWrap` matching
   `byteSemRoRel8M`'s `x64_spec_byteSemRoRel8M_of_roBuild` (`[i64, i64, i64, i64, i64] → [i64]`,
   writing `hits` to `out_hits_ptr`).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.StepSimp
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Core.Spec Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.DeclCicBridge Env.AddDeclProofs Env.QuotProofs
open TypeChecker.Spec
open TypeChecker.EngineWpState hiding SpecMono lkCps lkCps_mono wp_call_m
open Spec Spec.Model Spec.TcEnvMetaCastCore Spec.TcEnvMetaSound
open Kernel KernelV2 Wp Wp2 FullWpBadHdr FullWpPlain FullWpDecode FullWpL1Check
open KissatWitness NativeBinCb NativeBinSpec NativeBinWpCore NativeBinMulti
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp2 UnivDecodeHelpersWp6
open UnivDecodeHelpersWp7 UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivAddIndTotalSafeBase UnivAddDeclIndWpBase UnivAddDeclIndWp UnivAddDeclOwned
open UnivTcFullCicBase UnivTcFullCicCastEnv UnivSingleFileTcBase UnivSingleFileDeclLoop
open UnivV2DriverWpRo UnivV2DriverWpDeclStep UnivV2DriverWpLoop UnivV2DriverWpModeV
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
    throwError "SingleFile.UnivV2DriverWpTopBase leaked arch imports: {arch.toList}"


/-! ## 0. Compact Private Helpers -/

private theorem bv64_mul8_v2t (i : BitVec 64) (h : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem v2t_array64_to_region (p : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (_ : xs.length * 8 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64},
      (array64 p xs ⋆ R) m → (region p (xs.length * 8) ⋆ R) m
  | [], _, _, _, hm => by simpa [region_zero, array64_nil] using hm
  | x :: xs, hfit, R, m, hm => by
      rw [array64_cons] at hm
      have h1 := sep_mono (P := cell64 p x) (fun _ hc => cell_to_region (b := 8) hc) (by fperm hm)
      have h2 := v2t_array64_to_region (p + 8#64) xs (by simp at hfit; omega) (by fperm h1)
      have h3 : ((region p 8 ⋆ region (p + 8#64) (xs.length * 8)) ⋆ R) m := by fperm h2
      rwa [region_merge_eq (by simp; omega : 8 + xs.length * 8 = (x :: xs).length * 8) hfit] at h3

private theorem v2t_arenaBuf_to_region88 {ab d0 d1 m0 m1 m2 m3 m4 m5 m6 m7 : BitVec 64}
    {m8 m9 : BitVec 32} {m : Mem 64}
    (h : (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9) m) : region ab 88 m := by
  have ha : (array64 ab [d0, d1, m0, m1, m2, m3, m4, m5, m6, m7] ⋆
      (cell (t := i32) (ab + 80#64) m8 ⋆ cell (t := i32) (ab + 84#64) m9)) m := by
    unfold lkSfModeVSpecMem at h
    simp only [array64_cons, array64_nil, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢; fperm h
  have h80 := v2t_array64_to_region ab _ (by simp) ha
  have h4a := sep_mono (P := cell (t := i32) (ab + 80#64) m8)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h80)
  have h4b := sep_mono (P := cell (t := i32) (ab + 84#64) m9)
    (fun _ hc => cell_to_region (b := 4) hc) (by fperm h4a)
  have h84 : (region ab 84 ⋆ region (ab + 84#64) 4) m := by
    have t : ((region ab 80 ⋆ region (ab + 80#64) 4) ⋆ region (ab + 84#64) 4) m := by fperm h4b
    rwa [region_merge_eq (by decide : 80 + 4 = 84) (by decide : 84 ≤ 2 ^ 64)] at t
  rwa [region_merge_eq (by decide : 84 + 4 = 88) (by decide : 88 ≤ 2 ^ 64)] at h84

private theorem v2t_modeV_blk_to_regions {blk tblCnt : BitVec 64}
    {c0 c1 c2 c3 : BitVec 64} {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 : BitVec 64}
    {u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : BitVec 64}
    {nt0 nt1 nt2 nt3 nt4 nt5 nt6 : BitVec 64}
    {nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 : BitVec 64}
    {a0 a1 : BitVec 64} {sh : List (BitVec 64)} {mX : Mem 64}
    (hCntLe : tblCnt.toNat ≤ 1024) (hlen : sh.length = tblCnt.toNat)
    (hX : (lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
      lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
      lkSfNativeBinCtxMem (blk + 504#64)
        nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
      lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) sh) mX) :
    (region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
      region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
      region (blk + 624#64) (tblCnt.toNat * 8)) mX := by
  have h1 := sep_mono
    (P := lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12)
    (fun _ h => by
      simpa [sep_emp] using
        UnivArenaDriverWpModeV.lkSfModeVBlockMid_to_region184 (R := emp) (by rwa [sep_emp]))
    (by fperm hX)
  have h2 := sep_mono (P := lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6)
    (fun m h => by
      have ha : (array64 (blk + 448#64) [nt0, nt1, nt2, nt3, nt4, nt5, nt6] ⋆ emp) m := by
        unfold lkSfNativeBinTrigMem at h
        simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
        fperm h
      simpa [sep_emp] using v2t_array64_to_region (blk + 448#64) _ (by simp) ha) (by fperm h1)
  have h3 := sep_mono (P := lkSfNativeBinCtxMem (blk + 504#64)
      nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12)
    (fun m h => by
      have ha : (array64 (blk + 504#64)
          [nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12] ⋆ emp) m := by
        unfold lkSfNativeBinCtxMem at h
        simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
        fperm h
      simpa [sep_emp] using v2t_array64_to_region (blk + 504#64) _ (by simp) ha) (by fperm h2)
  have h4 := sep_mono (P := lkSfV2AccelCtxMem (blk + 608#64) a0 a1)
    (fun m h => by
      have ha : (array64 (blk + 608#64) [a0, a1] ⋆ emp) m := by
        unfold lkSfV2AccelCtxMem at h
        simp only [array64_cons, array64_nil, sep_emp, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
        fperm h
      simpa [sep_emp] using v2t_array64_to_region (blk + 608#64) _ (by simp) ha) (by fperm h3)
  have h5 := v2t_array64_to_region (blk + 624#64) sh (by rw [hlen]; omega) (by fperm h4)
  rw [hlen] at h5; fperm h5

private theorem v2t_region_624_split (blk : BitVec 64) (n : Nat) (hn : n ≤ 1024)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region blk (624 + n * 8) ⋆ R) m) :
    (region blk 216 ⋆ region (blk + 216#64) 184 ⋆ region (blk + 400#64) 48 ⋆
     region (blk + 448#64) 56 ⋆ region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆
     region (blk + 624#64) (n * 8) ⋆ R) m := by
  have s1 := sf_region_split (a := blk) (n₁ := 216) (n₂ := 408 + n * 8) (by omega)
    (by rw [show 216 + (408 + n * 8) = 624 + n * 8 by omega]; exact hm)
  have s2 := sf_region_split (a := blk + 216#64) (n₁ := 184) (n₂ := 224 + n * 8) (by omega)
    (by rw [show 184 + (224 + n * 8) = 408 + n * 8 by omega]; fperm s1)
  rw [show blk + 216#64 + 184#64 = blk + 400#64 by bv_omega] at s2
  have s3 := sf_region_split (a := blk + 400#64) (n₁ := 48) (n₂ := 176 + n * 8) (by omega)
    (by rw [show 48 + (176 + n * 8) = 224 + n * 8 by omega]; fperm s2)
  rw [show blk + 400#64 + 48#64 = blk + 448#64 by bv_omega] at s3
  have s4 := sf_region_split (a := blk + 448#64) (n₁ := 56) (n₂ := 120 + n * 8) (by omega)
    (by rw [show 56 + (120 + n * 8) = 176 + n * 8 by omega]; fperm s3)
  rw [show blk + 448#64 + 56#64 = blk + 504#64 by bv_omega] at s4
  have s5 := sf_region_split (a := blk + 504#64) (n₁ := 104) (n₂ := 16 + n * 8) (by omega)
    (by rw [show 104 + (16 + n * 8) = 120 + n * 8 by omega]; fperm s4)
  rw [show blk + 504#64 + 104#64 = blk + 608#64 by bv_omega] at s5
  have s6 := sf_region_split (a := blk + 608#64) (n₁ := 16) (n₂ := n * 8) (by omega) (by fperm s5)
  rw [show blk + 608#64 + 16#64 = blk + 624#64 by bv_omega] at s6; fperm s6

private theorem v2t_modeVSpecMem_det {p rsl ev roH pm cw cs pins np : BitVec 64}
    {en pad : BitVec 32} {m1 m2 : Mem 64}
    (h1 : lkSfModeVSpecMem p rsl ev roH pm cw cs pins np en pad m1)
    (h2 : lkSfModeVSpecMem p rsl ev roH pm cw cs pins np en pad m2) : m1 = m2 := by
  unfold lkSfModeVSpecMem cell64 cell at h1 h2
  repeat (obtain ⟨_, _, hu1, _, h1, ha1⟩ := sep_iff.mp h1
          obtain ⟨_, _, hu2, _, h2, ha2⟩ := sep_iff.mp h2
          rw [← hu1, ← hu2, ← ha1, ← ha2]; congr 1)
  exact h1.symm.trans h2


private theorem v2t_sameDom_inter_empty {roMem m1 m2 : Mem 64}
    (h1 : m1.inter roMem = ∅) (hsd : ∀ k, k ∈ m2 ↔ k ∈ m1) : m2.inter roMem = ∅ := by
  apply ext_getElem?; intro k
  have h1k : (m1.inter roMem)[k]? = none := by rw [h1]; exact getElem?_empty
  rw [inter_eq, getElem?_inter] at h1k; rw [inter_eq, getElem?_inter, getElem?_empty]
  by_cases hr : k ∈ roMem
  · rw [ite_eq_left hr] at h1k ⊢
    cases hmk : m2[k]? with
    | none => rfl
    | some b =>
      have hmem1 : k ∈ m1 := (hsd k).mp (mem_iff_isSome_getElem?.mpr (by simp [hmk]))
      obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp (mem_iff_isSome_getElem?.mp hmem1)
      rw [hb1] at h1k; cases h1k
  · rw [ite_eq_right hr]


private theorem v2t_writeOptU64_disj {roMem : Mem 64} {outHits : BitVec 64}
    {R : Mem 64 → Prop} {m0 : Mem 64} {K : Mem 64 → Prop} (hdisj0 : m0.inter roMem = ∅)
    (hm0 : (R ⋆ if outHits = 0#64 then emp
      else fun m => ∃ old : BitVec 64, cell64 outHits old m) m0)
    (hK : ∀ m0b, m0b.inter roMem = ∅ →
      (R ⋆ if outHits = 0#64 then emp else cell64 outHits 0#64) m0b → K m0b) :
    sfWriteOptU64 outHits 0#64 m0 K := by
  dsimp only [sfWriteOptU64]
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at hm0 ⊢; exact hK m0 hdisj0 (by rw [ite_eq_left hoh]; exact hm0)
  · rw [ite_eq_right hoh] at hm0 ⊢
    obtain ⟨mCell, mRest, hu, hd, ⟨old, hOld⟩, hRest⟩ := sep_iff.mp (by fperm hm0 :
      ((fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆ R) m0)
    refine ⟨old, Eq mRest, sep_iff.mpr ⟨mCell, mRest, hu, hd, hOld, rfl⟩, fun m0b hm0b => ?_⟩
    have hdisj0b : m0b.inter roMem = ∅ := v2t_sameDom_inter_empty hdisj0 fun k => by
      rcases sep_iff.mp hm0b with ⟨mC', _, rfl, _, hC', rfl⟩
      have h1 := region_mem_iff (cell_to_region (b := 8) (cell64_eq_cell _ _ ▸ hC')) k
      have h2 := region_mem_iff (cell_to_region (b := 8) (cell64_eq_cell _ _ ▸ hOld)) k
      rw [← hu, union_eq, union_eq, mem_union_iff, mem_union_iff, h1, h2]
    have hm0b' : (R ⋆ cell64 outHits 0#64) m0b := by
      have t := sep_mono_r (fun _ h => h ▸ hRest) hm0b; fperm t
    exact hK m0b hdisj0b (by rw [ite_eq_right hoh]; exact hm0b')


public section

theorem lkSfV2OptRawArray64MemBase {st : DecodeSt} {dp : BitVec 64}
    {dPtrs : List (BitVec 64)} {tokD : Option Nat} {m : Mem 64}
    (hdp : dp ≠ 0#64) (hm : optRawArray64 lkDecodeModel st dp dPtrs tokD m) : dp ∈ m := by
  rcases dPtrs with _ | ⟨x, xs⟩
  · exact absurd hm.1 hdp
  · rcases tokD with _ | cap
    · exact False.elim hm
    · rcases hm with ⟨_, _, hArr⟩
      exact sep_mem_of_left (by rw [array64_cons] at hArr; fperm hArr : (cell64 dp x ⋆ _) m)
        (fun _ hc => cell64_mem_base hc)


theorem lkSfV2FreeAbRtDestroy {slabPtr ab d0 d1 : BitVec 64} {abCap : Nat}
    {rc : BitVec 32} {stX : DecodeSt} {rtsX : Bag} {F_keep R_drop : Mem 64 → Prop}
    {mX : Mem 64} {Q : Post [i64]} (habLive : lkDecodeModel.rawLive stX ab 88 abCap)
    (hmX : (lkDecodeModel.inv slabPtr stX rtsX ⋆ cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ab 88 abCap ⋆ R_drop ⋆ F_keep) mX)
    (hQ : ∀ (leaked : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop), (F_keep ⋆ Rh) m' →
      Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc.setWidth 64, ()) m') :
    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
      ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
        lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
          Q (if rc.setWidth 64 = 0#64 ∧ leaked ≠ 0#64
             then 13#64 else rc.setWidth 64, ()) mE) mD) mX := by
  have hreg := sep_mono (P' := region ab 88) (fun _ h => v2t_arenaBuf_to_region88 h)
    (by fperm hmX : ((cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
      lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
      (lkDecodeModel.inv slabPtr stX rtsX ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆
       F_keep ⋆ R_drop)) mX)
  refine lkDecodeInv_mheap_free ⟨stX, rtsX, 88, abCap, F_keep ⋆ R_drop, habLive, by fperm hreg,
    fun _ _ _ hmF => ?_⟩
  obtain ⟨leaked, Rl, hmL, hDest⟩ := lkDecodeInv_rt_destroy_frame (F := F_keep ⋆ R_drop) hmF
  exact ⟨leaked, Rl, hmL, lkRtDestroySpec_mono_d2 _ _ _ _ _ _ hDest fun () mG ⟨R5, hmG⟩ =>
    hQ leaked mG (R_drop ⋆ R5) (by fperm hmG)⟩



/-! ## 1. Framed-RO Disjointness Specs (`lkSfV2RoDisjSpec`) & `T.FnSpec` → `T.FnSpecRo` Lifters -/

/-- Wrap any `Spec` with mutable-vs-`.rodata` disjointness (`m.inter roMem = ∅`) on entry and
return, enabling clean `.rodata` reads after runtime init/decode calls. -/
@[expose] def lkSfV2RoDisjSpec {as bs : List Ty} (roMem : Mem 64) (S : Spec as bs) :
    Spec as bs :=
  fun args m Q X => m.inter roMem = ∅ ∧ S args m (fun rets m' => m'.inter roMem = ∅ → Q rets m') X

theorem lkSfV2RoDisjSpec_mono {as bs : List Ty} (roMem : Mem 64) {S : Spec as bs}
    (hS : SpecMono S) : SpecMono (lkSfV2RoDisjSpec roMem S) :=
  fun args m _ _ X1 X2 h hQ => ⟨h.1, hS args m _ _ X1 X2 h.2 fun r m' hk hd => hQ r m' (hk hd)⟩

/-- Lift any framed `S` into `S_full` on `m_mut.union ro.mem` preserving `Eq ro.mem`,
automatically discharging `m'.inter ro.mem = ∅` from separation disjointness! -/
theorem lkSfV2RoDisjSpec_to_framed {ro : RoState} {as bs : List Ty} {S S_full : Spec as bs}
    (hF : SpecMono S_full)
    (hTo : ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ → S args m_mut Q X →
      S_full args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False)) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ → lkSfV2RoDisjSpec ro.mem S args m_mut Q X →
      S_full args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) := by
  intro args m_mut Q X hdisj ⟨_, hS⟩
  refine hF _ _ _ _ _ _ (hTo args m_mut _ X hdisj hS) fun rets m' hm' => ?_
  rcases sep_iff.mp hm' with ⟨m1, _, hu, hd, h1, rfl⟩
  exact sep_iff.mpr ⟨m1, ro.mem, hu, hd, h1 hd, rfl⟩

theorem lkRtInitSpec_roDisj_to_framed (ro : RoState) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      lkSfV2RoDisjSpec ro.mem lkRtInitSpec args m_mut Q X →
      lkRtInitSpec args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) := by
  refine lkSfV2RoDisjSpec_to_framed lkRtInitSpec_mono_d2 ?_
  rintro ⟨rt, ⟨⟩⟩ m_mut Q _ hdisj ⟨R, hm, hk⟩
  refine ⟨R ⋆ Eq ro.mem, by
    have hu := sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, rfl⟩; fperm hu, fun m' hm' => ?_⟩
  rcases sep_iff.mp (by fperm hm' : ((MultiHeapInv rt [] AllocMap.empty ⋆
    lkRtMetaMem rt ⟨0#64, 0, 0, 0, 0, 0⟩ ⋆ R) ⋆ Eq ro.mem) m') with ⟨m1, _, hu, hd, h1, rfl⟩
  exact sep_iff.mpr ⟨m1, ro.mem, hu, hd, hk m1 h1, rfl⟩

theorem lkRtAddRegionSpec_roDisj_to_framed (ro : RoState) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec args m_mut Q X →
      lkRtAddRegionSpec args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) := by
  refine lkSfV2RoDisjSpec_to_framed lkRtAddRegionSpec_mono_d2 ?_
  rintro ⟨rt, base, len, ⟨⟩⟩ m_mut Q _ hdisj ⟨regs, live, R, hm, hk⟩
  refine ⟨regs, live, R ⋆ Eq ro.mem, by
    have hu := sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, rfl⟩; fperm hu, fun ok m' hres => ?_⟩
  rcases hres with ⟨rfl, h1, hm'⟩ | ⟨rfl, h1, h2, h3, h4, h5, hm'⟩
  · rcases sep_iff.mp (by fperm hm' : ((MultiHeapInv rt regs live ⋆ region base len.toNat ⋆ R) ⋆
      Eq ro.mem) m') with ⟨m1, _, hu, hd, hm1, rfl⟩
    exact sep_iff.mpr ⟨m1, ro.mem, hu, hd, hk 0#64 m1 (Or.inl ⟨rfl, h1, hm1⟩), rfl⟩
  · rcases sep_iff.mp (by fperm hm' : ((MultiHeapInv rt _ live ⋆ R) ⋆ Eq ro.mem) m')
      with ⟨m1, _, hu, hd, hm1, rfl⟩
    exact sep_iff.mpr ⟨m1, ro.mem, hu, hd, hk 1#64 m1 (Or.inr ⟨rfl, h1, h2, h3, h4, h5, hm1⟩), rfl⟩

theorem c0MheapMallocSpec_roDisj_to_framed (ro : RoState) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec args m_mut Q X →
      c0MheapMallocSpec args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) := by
  refine lkSfV2RoDisjSpec_to_framed c0MheapMallocSpec_mono_d2 ?_
  rintro ⟨mh, sz, ⟨⟩⟩ m_mut Q _ hdisj ⟨regs, live, R, hm, hk⟩
  refine ⟨regs, live, R ⋆ Eq ro.mem, by
    have hu := sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, rfl⟩; fperm hu, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm'⟩ |
    ⟨regs', cap, hg, hne, hal, hle, hcap, h16, ha16, hnw, hnone, hm'⟩
  · rcases sep_iff.mp (by fperm hm' : ((MultiHeapInv mh regs live ⋆ R) ⋆ Eq ro.mem) m')
      with ⟨m1, _, hu, hd, hm1, rfl⟩
    exact sep_iff.mpr ⟨m1, ro.mem, hu, hd, hk 0#64 m1 (Or.inl ⟨rfl, hoom, hm1⟩), rfl⟩
  · rcases sep_iff.mp (by fperm hm' : ((MultiHeapInv mh regs' (live.insert p cap) ⋆
      region p cap ⋆ R) ⋆ Eq ro.mem) m') with ⟨m1, _, hu, hd, hm1, rfl⟩
    exact sep_iff.mpr ⟨m1, ro.mem, hu, hd,
      hk p m1 (Or.inr ⟨regs', cap, hg, hne, hal, hle, hcap, h16, ha16, hnw, hnone, hm1⟩), rfl⟩

theorem univDecodeFileSpec_roDisj_to_framed (ro : RoState) (M : DecodeModel) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec M) args m_mut Q X →
      univDecodeFileSpec M args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) := by
  refine lkSfV2RoDisjSpec_to_framed
    (fun xs m Q1 Q2 X1 X2 h hQ => univDecodeFileSpec_mono M xs m Q1 Q2 X1 X2 h hQ) ?_
  rintro ⟨rt, ip, il, od, on, ⟨⟩⟩ m_mut Q _ hdisj
    ⟨h1, h2, h3, h4, bs, st, roots, oldD, oldN, R, hfit, hlen, hm, herr, hok⟩
  refine ⟨h1, h2, h3, h4, bs, st, roots, oldD, oldN, R ⋆ Eq ro.mem, hfit, hlen,
    by have hu := sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, hm, rfl⟩; fperm hu,
    fun rc st' ex m' hrc hpr hm' => by
      rcases sep_iff.mp (by fperm hm' : ((M.inv rt st' (bagAdd ex roots) ⋆ bytes ip bs ⋆
        cell64 od 0#64 ⋆ cell64 on 0#64 ⋆ R) ⋆ Eq ro.mem) m') with ⟨m1, _, hu, hd, hm1, rfl⟩
      exact sep_iff.mpr ⟨m1, ro.mem, hu, hd, herr rc st' ex m1 hrc hpr hm1, rfl⟩,
    fun st' ex dp dPtrs tokD dm m' hpr hdec hdLen hmax hden hm' => by
      rcases sep_iff.mp (by fperm hm' : ((M.inv rt st' (bagAdd ex (bagAdd (bagOfNzList dPtrs)
        roots)) ⋆ optRawArray64 M st' dp dPtrs tokD ⋆ bytes ip bs ⋆ cell64 od dp ⋆
        cell64 on (BitVec.ofNat 64 dm.length) ⋆ R) ⋆ Eq ro.mem) m') with ⟨m1, _, hu, hd, hm1, rfl⟩
      exact sep_iff.mpr ⟨m1, ro.mem, hu, hd,
        hok st' ex dp dPtrs tokD dm m1 hpr hdec hdLen hmax hden hm1, rfl⟩⟩

theorem univDecodeModeVBlobRoSpec_roDisj_to_framed (ro : RoState) (M : DecodeModel) :
    ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ →
      lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro M) args m_mut Q X →
      univDecodeModeVBlobSpec M args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False) :=
  lkSfV2RoDisjSpec_to_framed
    (fun xs m Q1 Q2 X1 X2 h hQ => univDecodeModeVBlobSpec_mono M xs m Q1 Q2 X1 X2 h hQ)
    (univDecodeModeVBlobRoSpec_to_framed ro M)

theorem fnSpecRo_v2_roDisj_of_fnSpec {T : Target} {h : T.mach.Host} {ro : RoState} {n : Nat}
    (hRtInit : T.FnSpec h "lk_rt_init" lkRtInitSpec n 0)
    (hAddReg : T.FnSpec h "lk_rt_add_region" lkRtAddRegionSpec n 0)
    (hMal : T.FnSpec h "c0_mheap_malloc" c0MheapMallocSpec n 0)
    (hDecFile : T.FnSpec h "lk_sf_decode_file" (univDecodeFileSpec lkDecodeModel) n 0)
    (hDecMv : T.FnSpec h "lk_sf_decode_mode_v_blob" (univDecodeModeVBlobSpec lkDecodeModel) n 0) :
    T.FnSpecRo h ro "lk_rt_init" (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) n 0 ∧
    T.FnSpecRo h ro "lk_rt_add_region" (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec) n 0 ∧
    T.FnSpecRo h ro "c0_mheap_malloc" (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) n 0 ∧
    T.FnSpecRo h ro "lk_sf_decode_file"
      (lkSfV2RoDisjSpec ro.mem (univDecodeFileSpec lkDecodeModel)) n 0 ∧
    T.FnSpecRo h ro "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) n 0 :=
  ⟨fnSpecRo_of_fnSpec_framed hRtInit (lkRtInitSpec_roDisj_to_framed ro),
   fnSpecRo_of_fnSpec_framed hAddReg (lkRtAddRegionSpec_roDisj_to_framed ro),
   fnSpecRo_of_fnSpec_framed hMal (c0MheapMallocSpec_roDisj_to_framed ro),
   fnSpecRo_of_fnSpec_framed hDecFile (univDecodeFileSpec_roDisj_to_framed ro lkDecodeModel),
   fnSpecRo_of_fnSpec_framed hDecMv (univDecodeModeVBlobRoSpec_roDisj_to_framed ro lkDecodeModel)⟩

/-! ## 2. Compiled QBE WPs (`Func.wpRoInd`) for V2 Top-Level Drivers -/

/-- Exact compiled QBE spec for `lk_sf_v2_run_arena_decoded`, passing `ro.codeAddr
"lk_sf_corevm_exec_cb"` into 6-arg `lk_sf_v2_check_file_mode_v_with_jit`. -/
@[expose] def lkSfV2RunArenaDecodedSpec (ro : RoState)
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_decFile : Spec [i64, i64, i64, i64, i64] [i32]) (S_decMv : Spec [i64, i64, i64] [i32])
    (S_modeV : Spec [i64, i64, i64, i64, i64, i64] [i32])
    (S_plain : Spec [i64, i64, i64, i64, i64] [i32])
    (S_freeMv : Spec [i64, i64] []) (S_freeArr : Spec [i64, i64, i64] []) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, filePtr, fileLen, trustedMvPtr, outHits, ()) m Q _ =>
    lkCps S_mal (rt, 88#64, ()) (fun (ab, ()) m1 =>
      if ab = 0#64 then Q (15#64, ()) m1
      else ∃ (d0 d1 m0 m1v m2 m3 m4 m5 m6 m7 : BitVec 64) (m8 m9 : BitVec 32)
          (Rab : Mem 64 → Prop),
        (cell64 ab d0 ⋆ cell64 (ab + 8#64) d1 ⋆
         lkSfModeVSpecMem (ab + 16#64) m0 m1v m2 m3 m4 m5 m6 m7 m8 m9 ⋆ Rab) m1 ∧
        ∀ m2,
          (cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
           lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
           Rab) m2 →
          lkCps S_decFile (rt, filePtr, fileLen, ab, ab + 8#64, ()) (fun (drc, ()) m3 =>
            if drc ≠ 0#32 then
              lkCps S_free (rt, ab, ()) (fun () m4 => Q (drc.setWidth 64, ()) m4) m3
            else
              let kClean : Post [i32] := fun (rc, ()) m4 =>
                lkCps S_freeMv (rt, ab + 16#64, ()) (fun () m5 =>
                ∃ (decls5 nDecls5 : BitVec 64) (Rd5 : Mem 64 → Prop),
                  (cell64 ab decls5 ⋆ cell64 (ab + 8#64) nDecls5 ⋆ Rd5) m5 ∧
                  lkCps S_freeArr (rt, decls5, nDecls5, ()) (fun () m6 =>
                  lkCps S_free (rt, ab, ()) (fun () m7 => Q (rc.setWidth 64, ()) m7) m6) m5) m4
              if trustedMvPtr ≠ 0#64 then
                lkCps S_decMv (rt, trustedMvPtr, ab + 16#64, ()) (fun (mrc, ()) m3b =>
                  ∃ (decls nDecls : BitVec 64) (Rd : Mem 64 → Prop),
                    (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3b ∧
                    if mrc ≠ 0#32 then
                      lkCps S_freeArr (rt, decls, nDecls, ()) (fun () m4 =>
                      lkCps S_free (rt, ab, ()) (fun () m5 => Q (mrc.setWidth 64, ()) m5) m4) m3b
                    else ∃ pExec : BitVec 64, ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
                      lkCps S_modeV (rt, decls, nDecls, ab + 16#64, pExec, outHits, ())
                        kClean m3b) m3
              else ∃ (decls nDecls : BitVec 64) (Rd : Mem 64 → Prop),
                (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3 ∧
                lkCps S_plain (rt, 0#64, decls, nDecls, 0#64, ()) kClean m3) m2) m

theorem lkSfV2RunArenaDecodedSpec_mono {ro : RoState}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]} {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hDf : SpecMono S_decFile)
    (hDm : SpecMono S_decMv) (hMv : SpecMono S_modeV) (hPl : SpecMono S_plain)
    (hFm : SpecMono S_freeMv) (hFa : SpecMono S_freeArr) :
    SpecMono (lkSfV2RunArenaDecodedSpec ro S_mal S_free S_decFile S_decMv S_modeV S_plain
      S_freeMv S_freeArr) := by
  rintro ⟨rt, fp, fl, mv, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hQ
  dsimp only [lkSfV2RunArenaDecodedSpec, lkCps] at h ⊢
  refine hMa _ _ _ _ _ _ h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢; by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1 ⊢; exact hQ _ _ h1
  rw [ite_eq_right hab] at h1 ⊢
  rcases h1 with ⟨d0, d1, m0, m1v, m2, m3, m4, m5, m6, m7, m8, m9, Rab, hm1, hk2⟩
  refine ⟨d0, d1, m0, m1v, m2, m3, m4, m5, m6, m7, m8, m9, Rab, hm1, fun m2 hm2 =>
    hDf _ _ _ _ _ _ (hk2 m2 hm2) fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_⟩
  dsimp only at h3 ⊢; by_cases hdrc : drc ≠ 0#32
  · rw [ite_eq_left hdrc] at h3 ⊢; exact hFr _ _ _ _ _ _ h3 fun () _ => hQ _ _
  rw [ite_eq_right hdrc] at h3 ⊢
  have hkC : ∀ (rc : BitVec 32) m4,
      lkCps S_freeMv (rt, ab + 16#64, ()) (fun () m5 =>
        ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
          lkCps S_freeArr (rt, d5, n5, ()) (fun () m6 =>
            lkCps S_free (rt, ab, ()) (fun () m7 => Q1 (rc.setWidth 64, ()) m7) m6) m5) m4 →
      lkCps S_freeMv (rt, ab + 16#64, ()) (fun () m5 =>
        ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
          lkCps S_freeArr (rt, d5, n5, ()) (fun () m6 =>
            lkCps S_free (rt, ab, ()) (fun () m7 => Q2 (rc.setWidth 64, ()) m7) m6) m5) m4 :=
    fun _ _ h4 => hFm _ _ _ _ _ _ h4 fun () _ ⟨d5, n5, Rd5, hm5, h5⟩ =>
      ⟨d5, n5, Rd5, hm5, hFa _ _ _ _ _ _ h5 fun () _ h6 => hFr _ _ _ _ _ _ h6 fun () _ => hQ _ _⟩
  by_cases hmv : mv ≠ 0#64
  · rw [ite_eq_left hmv] at h3 ⊢
    refine hDm _ _ _ _ _ _ h3 fun ⟨mrc, ⟨⟩⟩ m3b ⟨d, nd, Rd, hm3b, h3b⟩ => ⟨d, nd, Rd, hm3b, ?_⟩
    dsimp only at h3b ⊢; by_cases hmrc : mrc ≠ 0#32
    · rw [ite_eq_left hmrc] at h3b ⊢
      exact hFa _ _ _ _ _ _ h3b fun () _ h4 => hFr _ _ _ _ _ _ h4 fun () _ => hQ _ _
    · rw [ite_eq_right hmrc] at h3b ⊢; rcases h3b with ⟨pEx, hpEx, h3c⟩
      exact ⟨pEx, hpEx, hMv _ _ _ _ _ _ h3c fun ⟨rc, ⟨⟩⟩ m4 => hkC rc m4⟩
  · rw [ite_eq_right hmv] at h3 ⊢; rcases h3 with ⟨d, nd, Rd, hm3, h3p⟩
    exact ⟨d, nd, Rd, hm3, hPl _ _ _ _ _ _ h3p fun ⟨rc, ⟨⟩⟩ m4 => hkC rc m4⟩

theorem lk_sf_v2_run_arena_decoded_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]} {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    (hMa : SpecMono S_mal) (hFr : SpecMono S_free) (hDf : SpecMono S_decFile)
    (hDm : SpecMono S_decMv) (hMv : SpecMono S_modeV) (hPl : SpecMono S_plain)
    (hFm : SpecMono S_freeMv) (hFa : SpecMono S_freeArr)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hDecFile : Γ.Has "lk_sf_decode_file" S_decFile)
    (hDecMv : Γ.Has "lk_sf_decode_mode_v_blob" S_decMv)
    (hModeV : Γ.Has "lk_sf_v2_check_file_mode_v_with_jit" S_modeV)
    (hPlain : Γ.Has "lk_sf_v2_check_file_from_empty" S_plain)
    (hFreeMv : Γ.Has "lk_sf_free_mode_v_spec" S_freeMv)
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" S_freeArr) :
    ∀ xs m Q X, lkSfV2RunArenaDecodedSpec ro S_mal S_free S_decFile S_decMv S_modeV S_plain
      S_freeMv S_freeArr xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_run_arena_decoded.body xs m Q X := by
  dsimp [lk_sf_v2_run_arena_decoded]; rintro ⟨rt, filePtr, fileLen, trustedMv, outHits, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_run_arena_decoded_body; dsimp only [lkSfV2RunArenaDecodedSpec] at h
  refine wpRoInd_call_m hMal hMa h fun ⟨ab, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hab : ab = 0#64
  · rw [ite_eq_left hab] at h1; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at h1
    rcases h1 with ⟨d0, d1, m0, m1v, m2, m3, m4, m5, m6, m7, m8, m9, Rab, hm1, hk2⟩
    unfold lkSfModeVSpecMem at hm1
    sym => fsteps; ftactic =>
      rename_i m2' hm2'
      have h2 := hk2 m2' (by unfold lkSfModeVSpecMem; framecalc using hm2')
      refine wpRoInd_call_m hDecFile hDf h2 fun ⟨drc, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
      by_cases hdrc : drc ≠ 0#32
      · rw [ite_eq_left hdrc] at h3; sym => fsteps; ftactic =>
          exact wpRoInd_call_m hFree hFr h3 fun () _ hq => by sym => fsteps
      · rw [ite_eq_right hdrc] at h3
        have hd0 : drc = 0#32 := Classical.not_not.mp hdrc; subst hd0
        by_cases hmv : trustedMv ≠ 0#64
        · rw [ite_eq_left hmv] at h3; sym => fsteps; ftactic =>
            rename_i J hJ
            refine wpRoInd_call_m hDecMv hDm h3 fun ⟨mrc, ⟨⟩⟩ m3b ⟨d, nd, Rd, hm3b, h3b⟩ => ?_
            dsimp only at h3b ⊢
            by_cases hmrc : mrc ≠ 0#32
            · rw [ite_eq_left hmrc] at h3b; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hFreeArr hFa h3b fun () m4 h4 => ?_
                sym => fsteps; ftactic =>
                  exact wpRoInd_call_m hFree hFr h4 fun () _ hq => by sym => fsteps
            · rw [ite_eq_right hmrc] at h3b
              have hm0 : mrc = 0#32 := Classical.not_not.mp hmrc; subst hm0
              rcases h3b with ⟨pEx, hpEx, h3c⟩
              sym => fsteps_nogrp; ftactic =>
                refine wpRoInd_call_m hModeV hMv h3c fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
                apply hJ; sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hFreeMv hFm h4 fun () m5 ⟨d5, n5, Rd5, hm5, h5⟩ => ?_
                  sym => fsteps; ftactic =>
                    refine wpRoInd_call_m hFreeArr hFa h5 fun () m6 h6 => ?_
                    sym => fsteps; ftactic =>
                      exact wpRoInd_call_m hFree hFr h6 fun () _ hq => by sym => fsteps
        · rw [ite_eq_right hmv] at h3
          have hmv0 : trustedMv = 0#64 := Classical.not_not.mp hmv; subst hmv0
          rcases h3 with ⟨d, nd, Rd, hm3, h3p⟩
          sym => fsteps; ftactic =>
            rename_i J hJ
            refine wpRoInd_call_m hPlain hPl h3p fun ⟨rc, ⟨⟩⟩ m4 h4 => ?_
            apply hJ; sym => fsteps; ftactic =>
              refine wpRoInd_call_m hFreeMv hFm h4 fun () m5 ⟨d5, n5, Rd5, hm5, h5⟩ => ?_
              sym => fsteps; ftactic =>
                refine wpRoInd_call_m hFreeArr hFa h5 fun () m6 h6 => ?_
                sym => fsteps; ftactic =>
                  exact wpRoInd_call_m hFree hFr h6 fun () _ hq => by sym => fsteps

theorem lk_sf_v2_check_arena_native_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_rtInit : Spec [i64] []} {S_addReg : Spec [i64, i64, i64] [i64]}
    {S_run : Spec [i64, i64, i64, i64, i64] [i64]} {S_rtDest : Spec [i64] []}
    (hRi : SpecMono S_rtInit) (hAr : SpecMono S_addReg)
    (hRn : SpecMono S_run) (hRd : SpecMono S_rtDest)
    (hRtInit : Γ.Has "lk_rt_init" S_rtInit) (hAddReg : Γ.Has "lk_rt_add_region" S_addReg)
    (hRun : Γ.Has "lk_sf_v2_run_arena_decoded" S_run)
    (hRtDest : Γ.Has "lk_rt_destroy" S_rtDest) :
    ∀ xs m Q X, lkSfCheckArenaNativeSpec S_rtInit S_addReg S_run S_rtDest xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_arena_native.body xs m Q X := by
  dsimp [lk_sf_v2_check_arena_native]; rintro ⟨sp, sl, ip, il, mv, oh, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_arena_native_body
  dsimp only [lkSfCheckArenaNativeSpec, sfWriteOptU64] at h
  rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
  have hAfter : ∀ m0,
      (if sp = 0#64 ∨ sl.ult 4096#64 = true then Q (15#64, ()) m0
       else lkCps S_rtInit (sp, ()) (fun () m1 =>
         lkCps S_addReg (sp, sp + 1600#64, sl - 1600#64, ()) (fun r2 m2 =>
           if r2.1 = 0#64 then lkCps S_rtDest (sp, ()) (fun () m3 => Q (15#64, ()) m3) m2
           else lkCps S_run (sp, ip, il, mv, oh, ()) (fun r3 m3 =>
             ∃ (leaked : BitVec 64) (Rl : Mem 64 → Prop),
               (cell64 (sp + 1576#64) leaked ⋆ Rl) m3 ∧
               lkCps S_rtDest (sp, ()) (fun () m4 =>
                 Q (if r3.1 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else r3.1, ()) m4) m3) m2) m1) m0) →
      _J0 () m0 := by
    intro m0 h0; apply hJ0
    by_cases hb : sp = 0#64 ∨ sl.ult 4096#64 = true
    · rw [ite_eq_left hb] at h0
      rcases hb with rfl | hlt
      · sym => fsteps
      · by_cases hsp : sp = 0#64; · subst hsp; sym => fsteps
        sym => fsteps
    · rw [ite_eq_right hb] at h0; have ⟨hsp, hlt⟩ := not_or.mp hb
      have hltf : sl.ult 4096#64 = false := Bool.eq_false_iff.mpr hlt
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hRtInit hRi h0 fun () m1 h1 => ?_
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hAddReg hAr h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
          by_cases hok : ok = 0#64
          · rw [ite_eq_left hok] at h2; subst hok; sym => fsteps; ftactic =>
              exact wpRoInd_call_m hRtDest hRd h2 fun () _ hq => by sym => fsteps
          · rw [ite_eq_right hok] at h2; sym => fsteps; ftactic =>
              refine wpRoInd_call_m hRun hRn h2 fun ⟨rc, ⟨⟩⟩ m3 ⟨leaked, Rl, hm3, h3⟩ => ?_
              sym => fsteps; ftactic =>
                refine wpRoInd_call_m hRtDest hRd h3 fun () m4 h4 => ?_
                by_cases hrc : rc = 0#64
                · subst hrc; by_cases hlk : leaked = 0#64
                  · subst hlk; simp only [not_true_eq_false, and_false, ↓reduceIte] at h4
                    sym => fsteps
                  · simp only [hlk, not_false_eq_true, and_self, ↓reduceIte] at h4; sym => fsteps
                · simp only [hrc, false_and, ↓reduceIte] at h4; sym => fsteps
  clear hJ0
  by_cases hoh : oh = 0#64
  · rw [ite_eq_left hoh] at h; subst hoh; sym => fsteps_nogrp; ftactic => exact h
  · rw [ite_eq_right hoh] at h; rcases h with ⟨old, R, hm, hk⟩
    sym => fsteps_nogrp; ftactic => rename_i m0' hm0'; exact hk m0' (by framecalc using hm0')

/-- Exact compiled QBE spec for TRUE 1-input `lk_sf_v2_check_single_file_std3`. -/
@[expose] def lkSfV2CheckSingleFileStd3Spec
    (S_mvLen : Spec [] [i64]) (S_mvPtr : Spec [] [i64])
    (S_arena : Spec [i64, i64, i64, i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (slabPtr, slabLen, filePtr, fileLen, outHits, ()) m Q _ =>
    lkCps S_mvLen () (fun (mvLen, ()) m1 =>
      if mvLen ≠ 0#64 then
        lkCps S_mvPtr () (fun (mvPtr, ()) m2 =>
          lkCps S_arena (slabPtr, slabLen, filePtr, fileLen, mvPtr, outHits, ()) Q m2) m1
      else lkCps S_arena (slabPtr, slabLen, filePtr, fileLen, 0#64, outHits, ()) Q m1) m

theorem lkSfV2CheckSingleFileStd3Spec_mono
    {S_mvLen : Spec [] [i64]} {S_mvPtr : Spec [] [i64]}
    {S_arena : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hLen : SpecMono S_mvLen) (hPtr : SpecMono S_mvPtr) (hAr : SpecMono S_arena) :
    SpecMono (lkSfV2CheckSingleFileStd3Spec S_mvLen S_mvPtr S_arena) := by
  rintro ⟨sp, sl, fp, fl, oh, ⟨⟩⟩ m Q1 Q2 _ _ h hQ
  dsimp only [lkSfV2CheckSingleFileStd3Spec, lkCps] at h ⊢
  refine hLen _ _ _ _ _ _ h fun ⟨ml, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hml : ml ≠ 0#64
  · rw [ite_eq_left hml] at h1 ⊢
    exact hPtr _ _ _ _ _ _ h1 fun ⟨mp, ⟨⟩⟩ m2 h2 => hAr _ _ _ _ _ _ h2 fun r m3 => hQ r m3
  · rw [ite_eq_right hml] at h1 ⊢; exact hAr _ _ _ _ _ _ h1 fun r m2 => hQ r m2

theorem lk_sf_v2_check_single_file_std3_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mvLen : Spec [] [i64]} {S_mvPtr : Spec [] [i64]}
    {S_arena : Spec [i64, i64, i64, i64, i64, i64] [i64]}
    (hLenM : SpecMono S_mvLen) (hPtrM : SpecMono S_mvPtr) (hArM : SpecMono S_arena)
    (hMvLen : Γ.Has "lk_sf_v2_builtin_mv_len" S_mvLen)
    (hMvPtr : Γ.Has "lk_sf_v2_builtin_mv_ptr" S_mvPtr)
    (hArena : Γ.Has "lk_sf_v2_check_arena_native" S_arena) :
    ∀ xs m Q X, lkSfV2CheckSingleFileStd3Spec S_mvLen S_mvPtr S_arena xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_v2_check_single_file_std3.body xs m Q X := by
  dsimp [lk_sf_v2_check_single_file_std3]; rintro ⟨sp, sl, fp, fl, oh, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_v2_check_single_file_std3_body
  dsimp only [lkSfV2CheckSingleFileStd3Spec] at h
  refine wpRoInd_call_m hMvLen hLenM h fun ⟨mvLen, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
  have hJoin : ∀ mvPtr m2, lkCps S_arena (sp, sl, fp, fl, mvPtr, oh, ()) Q m2 → _J (mvPtr, ()) m2 :=
    fun mvPtr m2 h2 => hJ (mvPtr, ()) m2
      (wpRoInd_call_m hArena hArM h2 fun ⟨rc, ⟨⟩⟩ _ hq => by sym => fsteps)
  clear hJ
  by_cases hml : mvLen ≠ 0#64
  · rw [ite_eq_left hml] at h1; sym => fsteps_nogrp; ftactic =>
      exact wpRoInd_call_m hMvPtr hPtrM h1 fun ⟨mvPtr, ⟨⟩⟩ m2 h2 => hJoin mvPtr m2 h2
  · rw [ite_eq_right hml] at h1; have h0 : mvLen = 0#64 := Classical.not_not.mp hml; subst h0
    sym => fsteps_nogrp; ftactic => exact h1

/-! ## 3. Full-Freeing Policy-Free Soundness (`ZERO SfTcStateFrameOk`) -/

private theorem lkSfV2DeclLoopSpec_castB_ext
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hOutM : SpecMono S_declOut) {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hStep : lkSfV2LoopStepSoundCastB StInitMem KeepFrame KeepMeta S_declIn S_declOut
      rt pool st envPtr declsPtr hooks) :
    ∀ (idx : Nat) (dsP ptrs : List (BitVec 64)) (ds : List LkDecl)
      (budSub0 bud0 : VBudget) (oc0 : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (lkenv0 : LkEnv) (env0 : Spec.VEnv) (H0 : LkHeapMap) (F_used : Mem 64 → Prop)
      (m : Mem 64) (Q : Post [i32]), dsP.length = ds.length →
      SfDeclLoopInvCastB rt envPtr budSub0 bud0 oc0 lkenv0 env0 H0 m →
      SfDeclsLiveIn ptrs ds H0 → KeepMeta m →
      (SfLiveEnvCore (lkConcreteHeapDen rt) H0 envPtr lkenv0 ⋆ StInitMem st rt pool envPtr ⋆
       SfDeclsArrayMem declsPtr idx ptrs ⋆ KeepFrame ⋆ F_used) m →
      lkSfDeclLoopSpec S_declIn rt pool st declsPtr hooks idx dsP m Q →
      lkSfDeclLoopSpec S_declOut rt pool st declsPtr hooks idx dsP m
        (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
  | _, [], _, ds, budSub0, bud0, oc0, lkenv0, env0, _, _, _, _, hLen, hInv, _, _, _, hPre => by
      cases ds with
      | nil => exact ⟨hPre, fun _ => ⟨budSub0, bud0, oc0, lkenv0, env0, hInv.1, hInv.2.1,
          hInv.2.2.1, hInv.2.2.2.1, fun hF => sfDeclLoopInvCastB_consistent_bounded hInv hF⟩⟩
      | cons _ _ => cases hLen
  | idx, p' :: dsP, ptrs, ds, budSub0, bud0, oc0, lkenv0, env0, H0, F_used, m, Q,
      hLen, hInv, hLive, hKm, hMem, hPre => by
      cases ds with
      | nil => cases hLen
      | cons d ds' =>
        cases ptrs with
        | nil => cases hLive.1
        | cons p ps =>
          rcases hPre with ⟨⟨Rd, hCell⟩, hCall⟩
          have hpEq : p' = p := by
            have t2 := sep_mono (P := SfDeclsArrayMem declsPtr idx (p :: ps))
              (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
                SfDeclsArrayMem declsPtr (idx + 1) ps)
              (fun _ ha => sfDeclsArrayMem_cons_split ha) (by fperm hMem)
            have h1 := loadVal_cell64 hCell
            have h2 := loadVal_cell64 (by fperm t2 :
              (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ _) m)
            rw [h1] at h2; exact Option.some.inj h2
          subst p'
          refine ⟨⟨Rd, hCell⟩, lkCps_mono hOutM (hStep idx p ps d ds' budSub0 bud0 oc0 lkenv0 env0
            H0 F_used m _ hInv hLive hKm hMem hCall) fun ⟨rc, ⟨⟩⟩ m1 ⟨h1, hrc⟩ => ?_⟩
          dsimp only at h1 ⊢; by_cases hrcNe : rc ≠ 0#32
          · rw [ite_eq_left hrcNe] at h1 ⊢; exact ⟨h1, fun h => absurd h hrcNe⟩
          · rw [ite_eq_right hrcNe] at h1 ⊢
            obtain ⟨bs1, b1, oc1, lke1, env1, H1, F1, hInv1, hKm1, _, hLive1, hMem1⟩ :=
              hrc (Classical.not_not.mp hrcNe)
            exact lkSfV2DeclLoopSpec_castB_ext hOutM hStep (idx + 1) dsP ps ds' bs1 b1 oc1 lke1
              env1 H1 F1 m1 Q (by simpa using hLen) hInv1 hLive1 hKm1 hMem1 h1

/-- Full-freeing policy-free `lk_sf_v2_check_decls_hooks` soundness over `lkTcStateInitExtSpec`
and ANY `SpecMono S_stDest` (`ZERO SfTcStateFrameOk`). -/
theorem lkSfV2CheckDeclsHooksSpec_castB_sound_ext
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool envPtr declsPtr hooks : BitVec 64} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64) (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ stRaw : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envPtr declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hEmptyMem : (LkLiveHeapInvCore rt H0 ⋆ lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declIn (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest
      S_declOut (rt, pool, envPtr, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) m', e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckDeclsHooksSpec, lkCps, TypeChecker.EngineWpState.lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ envPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢
  rcases hPre with ⟨upEnv, R0, hm0, hbr⟩; refine ⟨upEnv, R0, hm0, ?_⟩
  by_cases hu : upEnv ≠ 0#64; · rw [ite_eq_left hu] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hu] at hbr ⊢
  by_cases hnd : BitVec.ofNat 64 ds.length ≠ 0#64 ∧ declsPtr = 0#64
  · rw [ite_eq_left hnd] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hnd] at hbr ⊢
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (kept := []) (by decide) (by fperm hEmptyMem :
    (LkLiveHeapInvCore rt H0 ⋆ (lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0) (fun _ h => nomatch h) hbr)
    fun ⟨stRaw, ⟨⟩⟩ m1 ⟨h1, hSt1⟩ => ?_; dsimp only at h1 ⊢
  by_cases hst : stRaw = 0#64; · rw [ite_eq_left hst] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hst] at h1 ⊢; obtain ⟨hm1, hOwn1, _, _⟩ := hSt1 hst
  have hOwnL1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1 :=
    fun _ hbp => (List.mem_singleton.mp hbp) ▸ hOwn1
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (lkTcStateInitExtSpec_pres (by fperm hm1 :
    (LkLiveHeapInvCore rt H0 ⋆ region stRaw 216 ⋆ (lkEnvLiveMem H0 envPtr {} ⋆
      SfDeclsArrayMem declsPtr 0 ptrs ⋆ sfScratchPad 216#64 stRaw ⋆ F0)) m1) hOwnL1 h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2, hOwn2⟩ := hOk2 hok
  rcases h2 with ⟨dsP, hlenP, hfitP, hlp2⟩
  have hInv2 := sfDeclLoopInvCastB_empty (rt := rt) (envPtr := envPtr) (H := H0)
    (F := sfTcStateInitMem stRaw rt pool envPtr ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      sfScratchPad 216#64 stRaw ⋆ F0) (by fperm hm2)
  have hLoop := lkSfV2DeclLoopSpec_castB_ext hOutM (hStep stRaw) 0 dsP ptrs ds
    VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 F0 m2 _
    (by rw [hlenP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDsLt]) hInv2 hLive0 hOwn2
    (by dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm hm2) hlp2
  refine ⟨dsP, hlenP, hfitP, lkSfDeclLoopSpec_mono hOutM hLoop fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ =>
    hStDM _ _ _ _ _ _ h3 fun () _ h4 => hMh.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩⟩

/-- Full-freeing policy-free `lk_sf_v2_check_file_from_empty` soundness
(`ZERO SfTcStateFrameOk`). -/
theorem lkSfV2CheckFileFromEmptySpec_castB_sound_ext
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool declsPtr hooks : BitVec 64} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64) (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ envRaw stRaw : BitVec 64,
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt pool stRaw envRaw declsPtr hooks)
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
        lkTcStateInitExtSpec S_stDest S_declIn)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0 Q (fun _ _ _ _ => False)) :
    lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
      lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
        lkTcStateInitExtSpec S_stDest S_declOut)
      (rt, pool, declsPtr, BitVec.ofNat 64 ds.length, hooks, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hFH := sfCheckFileEmptyHeapOk_real rt
  have hErr : ∀ (e : BitVec 32) m', e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfCheckFileFromEmptySpec, lkCps] at hPre ⊢
  by_cases hr : rt = 0#64; · rw [ite_eq_left hr] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right hr] at hPre ⊢
  refine hFH.mheap.mal_mono _ _ _ _ _ _ (hFH.mheap.mal_pres (kept := []) (by decide)
    (by fperm hArr0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
    (fun _ h => nomatch h) hPre) fun ⟨envRaw, ⟨⟩⟩ m1 ⟨h1, hE1⟩ => ?_; dsimp only at h1 ⊢
  by_cases he : envRaw = 0#64; · rw [ite_eq_left he] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right he] at h1 ⊢; obtain ⟨hm1, _, _, _⟩ := hE1 he
  refine hFH.envInit_mono _ _ _ _ _ _ (hFH.envInit_empty he (by fperm hm1 :
    (LkLiveHeapInvCore rt H0 ⋆ region envRaw 64 ⋆
      (SfDeclsArrayMem declsPtr 0 ptrs ⋆ sfScratchPad 64#64 envRaw ⋆ F0)) m1) h1)
    fun () m2 ⟨h2, hm2⟩ => ?_
  refine lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hStDM hOutM _ _ _ _ _ _
    (lkSfV2CheckDeclsHooksSpec_castB_sound_ext hDsLt hStDM hOutM (hStep envRaw) hLive0
      (F0 := sfScratchPad 64#64 envRaw ⋆ F0) (by fperm hm2) h2)
    fun ⟨rc, ⟨⟩⟩ m3 ⟨h3, hRes3⟩ => hFH.envDest_mono _ _ _ _ _ _ h3 fun () _ h4 =>
      hFH.mheap.free_mono _ _ _ _ _ _ h4 fun () m5 hq5 => ⟨hq5, hRes3⟩

/-- Full-freeing policy-free `lk_sf_v2_check_file_mode_v_with_jit` soundness (`ZERO
SfTcStateFrameOk`, keeping explicit `jitExecFn` slot, ANY `SpecMono S_stDest`). -/
theorem lkSfV2CheckFileModeVWithJitSpec_castB_sound_ext {ro : RoState}
    {S_stDest : Spec [i64] []} {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt declsPtr mvPtr jitExecFn outHits : BitVec 64} {ds : List LkDecl} {ptrs : List (BitVec 64)}
    {H0 : LkHeapMap} {F0 : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (hDsLt : ds.length < 2 ^ 64) (hStDM : SpecMono S_stDest) (hOutM : SpecMono S_declOut)
    (hStep : ∀ (blk envRaw stRaw : BitVec 64),
      lkSfV2LoopStepSoundCastB sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]) S_declIn S_declOut
        rt 0#64 stRaw envRaw declsPtr (blk + 400#64))
    (hLive0 : SfDeclsLiveIn ptrs ds H0)
    (hArr0 : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0) m0)
    (hPre : lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
          lkTcStateInitExtSpec S_stDest S_declIn))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, jitExecFn, outHits, ()) m0 Q
      (fun _ _ _ _ => False)) :
    lkSfV2CheckFileModeVWithJitSpec ro
      (lkSfV2NativeBinTablePtrRoSpec ro) (lkSfV2NativeBinTableCountRoSpec ro)
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec S_stDest lkCpp0AccelHooksInitSpec
      (lkSfCheckFileFromEmptySpec c0MheapMallocSpec c0MheapFreeSpec sfEnvInitSpec
        lkEnvDestroyExtSpec (lkSfCheckDeclsHooksSpec c0MheapMallocSpec c0MheapFreeSpec
          lkTcStateInitExtSpec S_stDest S_declOut))
      (rt, declsPtr, BitVec.ofNat 64 ds.length, mvPtr, jitExecFn, outHits, ()) m0
      (fun (rc, ()) m' => Q (rc, ()) m' ∧ (rc = 0#32 → SfStreamSoundCastB8))
      (fun _ _ _ _ => False) := by
  have hMh := sfMHeapFrameOk_real rt
  have hErr : ∀ (e : BitVec 32) m', e ≠ 0#32 → Q (e, ()) m' →
      Q (e, ()) m' ∧ (e = 0#32 → SfStreamSoundCastB8) :=
    fun _ _ hne hq => ⟨hq, fun h => absurd h hne⟩
  dsimp only [lkSfV2CheckFileModeVWithJitSpec, lkCps] at hPre ⊢
  by_cases h0 : rt = 0#64 ∨ mvPtr = 0#64
  · rw [ite_eq_left h0] at hPre ⊢; exact hErr 13#32 m0 (by decide) hPre
  rw [ite_eq_right h0] at hPre ⊢; rcases hPre with ⟨en, Re, hme, hbr⟩; refine ⟨en, Re, hme, ?_⟩
  by_cases hen : en = 0#32; · rw [ite_eq_left hen] at hbr ⊢; exact hErr 13#32 m0 (by decide) hbr
  rw [ite_eq_right hen] at hbr ⊢
  rcases hbr with ⟨nbTbl, hTblA, pCnt, tblCnt, hCntA, hCntLd, hbr2⟩
  refine ⟨nbTbl, hTblA, pCnt, tblCnt, hCntA, hCntLd, ?_⟩
  by_cases hgt : (1024#64).ult tblCnt = true
  · rw [ite_eq_left hgt] at hbr2 ⊢; exact hErr 13#32 m0 (by decide) hbr2
  rw [ite_eq_right hgt] at hbr2 ⊢
  have hCntLe : tblCnt.toNat ≤ 1024 := by
    have hf : (1024#64).ult tblCnt = false := Bool.eq_false_iff.mpr hgt
    simp only [BitVec.ult, decide_eq_false_iff_not,
      show (1024#64 : BitVec 64).toNat = 1024 from rfl] at hf; omega
  have hSzNat : (624#64 + tblCnt * 8#64 : BitVec 64).toNat = 624 + tblCnt.toNat * 8 := by
    rw [bv64_mul8_v2t tblCnt (by omega), BitVec.toNat_add,
      show (624#64 : BitVec 64).toNat = 624 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine hMh.mal_mono _ _ _ _ _ _ (hMh.mal_pres (kept := []) (by rw [hSzNat]; omega)
    (by fperm hArr0 : (LkLiveHeapInvCore rt H0 ⋆ (SfDeclsArrayMem declsPtr 0 ptrs ⋆ F0)) m0)
    (fun _ h => nomatch h) hbr2) fun ⟨blk, ⟨⟩⟩ m1 ⟨h1, hBlk1⟩ => ?_; dsimp only at h1 ⊢
  by_cases hblk : blk = 0#64; · rw [ite_eq_left hblk] at h1 ⊢; exact hErr 15#32 m1 (by decide) h1
  rw [ite_eq_right hblk] at h1 ⊢; obtain ⟨hm1, _, _, _⟩ := hBlk1 hblk; rw [hSzNat] at hm1
  let Rregs := region (blk + 216#64) 184 ⋆ region (blk + 448#64) 56 ⋆
    region (blk + 504#64) 104 ⋆ region (blk + 608#64) 16 ⋆ region (blk + 624#64) (tblCnt.toNat * 8)
  have hm1Sp := v2t_region_624_split blk tblCnt.toNat hCntLe (by fperm hm1)
  refine lkTcStateInitExtSpec_mono _ _ _ _ _ _ (lkTcStateInitExtSpec_pres (kept := [])
    (by dsimp only [Rregs]; fperm hm1Sp : (LkLiveHeapInvCore rt H0 ⋆ region blk 216 ⋆
      (SfDeclsArrayMem declsPtr 0 ptrs ⋆ region (blk + 400#64) 48 ⋆ Rregs ⋆
       sfScratchPad (624#64 + tblCnt * 8#64) blk ⋆ F0)) m1) (fun _ h => nomatch h) h1)
    fun ⟨ok, ⟨⟩⟩ m2 ⟨h2, hOk2⟩ => ?_; dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact hMh.free_mono _ _ _ _ _ _ h2 fun () m3 h3 => hErr 15#32 m3 (by decide) h3
  rw [ite_eq_right hok] at h2 ⊢; obtain ⟨hm2Core, _⟩ := hOk2 hok
  rcases h2 with ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, shInit, Rm, hCb, hshLen, hm2, hk3⟩
  let mvM := lkSfModeVSpecMem mvPtr rslNm evNm resOk prodMk csW cs pins numPins en2 pad2
  let blkIn := lkSfHookCfgMem (blk + 216#64) c0 c1 c2 c3 ⋆
    lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
    lkSfModeVCtxMem (blk + 296#64) u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) nt0 nt1 nt2 nt3 nt4 nt5 nt6 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) nc0 nc1 nc2 nc3 nc4 nc5 nc6 nc7 nc8 nc9 nc10 nc11 nc12 ⋆
    lkSfV2AccelCtxMem (blk + 608#64) a0 a1 ⋆ array64 (blk + 624#64) shInit
  obtain ⟨mBlk2, mRm2, hu2, hd2, hBlk2, hRm2⟩ := sep_iff.mp (by dsimp only [mvM, blkIn]; fperm hm2 :
    ((mvM ⋆ blkIn) ⋆ Rm) m2)
  have hm2Eq : (mvM ⋆ blkIn ⋆ Eq mRm2) m2 := by
    have t := sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, hBlk2, rfl⟩; fperm t
  refine ⟨rslNm, evNm, resOk, prodMk, csW, cs, pins, numPins, en2, pad2, pCb,
    c0, c1, c2, c3, t0, t1, t2, t3, t4, t5, t6,
    u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, nt0, nt1, nt2, nt3, nt4, nt5, nt6,
    nc0, nc1, nc2, nc3, nc4, nc5, nc6, nc7, nc8, nc9, nc10, nc11, nc12,
    a0, a1, shInit, Eq mRm2, hCb, hshLen, by dsimp only [mvM, blkIn] at hm2Eq; fperm hm2Eq,
    fun m3 hm3 => ?_⟩
  let blkOut := lkSfHookCfgMem (blk + 216#64) rslNm evNm pins numPins ⋆
    lkSfWpTriggerMem (blk + 248#64) 0#32 0#32 0#64 0#64 0#64 0#64 0#64 ⋆
    lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      resOk prodMk csW cs jitExecFn 0#64 0#64 64#64 128#64 0#64 ⋆
    lkSfNativeBinTrigMem (blk + 448#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ⋆
    lkSfNativeBinCtxMem (blk + 504#64) blk pins numPins nbTbl tblCnt
      (blk + 448#64) (if tblCnt = 0#64 then 0#64 else blk + 624#64)
      resOk prodMk csW 64#64 128#64 0#64 ⋆
    lkSfV2AccelCtxMem (blk + 608#64) (blk + 296#64) (blk + 504#64) ⋆
    array64 (blk + 624#64) (List.replicate tblCnt.toNat cs)
  have hm3Rm : (mvM ⋆ blkOut ⋆ Rm) m3 := by
    have t := sep_mono_r (fun _ h => h ▸ hRm2) hm3; dsimp only [mvM, blkOut]; fperm t
  have hm3Core : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      region (blk + 400#64) 48 ⋆ (sfTcStateInitMem blk rt 0#64 0#64 ⋆
        sfScratchPad (624#64 + tblCnt * 8#64) blk ⋆ F0 ⋆ Rregs)) m3 := by
    have hDomPred : ∀ {mX : Mem 64}, Rregs mX → ∀ k, k ∈ mX ↔
        (∃ i < 184, k = blk + 216#64 + BitVec.ofNat 64 i) ∨
        (∃ i < 56, k = blk + 448#64 + BitVec.ofNat 64 i) ∨
        (∃ i < 104, k = blk + 504#64 + BitVec.ofNat 64 i) ∨
        (∃ i < 16, k = blk + 608#64 + BitVec.ofNat 64 i) ∨
        (∃ i < tblCnt.toNat * 8, k = blk + 624#64 + BitVec.ofNat 64 i) := by
      intro mX hX k
      rcases sep_iff.mp (by dsimp only [Rregs] at hX; fperm hX : (region (blk + 216#64) 184 ⋆
        (region (blk + 448#64) 56 ⋆ (region (blk + 504#64) 104 ⋆
          (region (blk + 608#64) 16 ⋆ region (blk + 624#64) (tblCnt.toNat * 8))))) mX)
        with ⟨_, m2x, rfl, _, h1x, h2x⟩
      rcases sep_iff.mp h2x with ⟨_, m2b, rfl, _, h2a, h2b⟩
      rcases sep_iff.mp h2b with ⟨_, m3b, rfl, _, h3a, h3b⟩
      rcases sep_iff.mp h3b with ⟨_, _, rfl, _, h4a, h4b⟩
      simp only [union_eq, mem_union_iff, region_mem_iff h1x, region_mem_iff h2a,
        region_mem_iff h3a, region_mem_iff h4a, region_mem_iff h4b]
    obtain ⟨mMv2, mBlkOnly2, hu2b, hd2b, hMv2, hBlkOnly2⟩ := sep_iff.mp hBlk2
    have hm2Rest : (Rregs ⋆ Eq (mMv2.union mRm2)) m2 := by
      have h1 := sep_iff.mpr ⟨mMv2, mBlkOnly2, hu2b, hd2b, rfl, hBlkOnly2⟩
      have h2 := sep_iff.mpr ⟨mBlk2, mRm2, hu2, hd2, h1, rfl⟩
      have h2a := sep_mono (P := blkIn) (fun _ h => v2t_modeV_blk_to_regions hCntLe hshLen h)
        (by fperm h2 : (blkIn ⋆ (Eq mMv2 ⋆ Eq mRm2)) m2)
      exact sep_mono_r (fun _ hs => by obtain ⟨_, _, hux, _, rfl, rfl⟩ := sep_iff.mp hs; exact hux)
        h2a
    have hm3Rest : (Rregs ⋆ Eq (mMv2.union mRm2)) m3 := by
      have t1 := sep_mono (P := blkOut) (fun _ h =>
        v2t_modeV_blk_to_regions hCntLe (sh := List.replicate tblCnt.toNat cs)
          List.length_replicate h)
        (by dsimp only [blkOut, mvM]; fperm hm3 : (blkOut ⋆ (mvM ⋆ Eq mRm2)) m3)
      exact sep_mono_r (fun _ hs => by
        obtain ⟨mMv3, _, hux, _, hMv3, rfl⟩ := sep_iff.mp hs
        rw [v2t_modeVSpecMem_det hMv3 hMv2] at hux; exact hux) t1
    have hRep := sep_sameDom_replace (fun _ h => hDomPred h) (fun _ h => hDomPred h)
      (by fperm hm2Core : ((LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        region (blk + 400#64) 48 ⋆ sfTcStateInitMem blk rt 0#64 0#64 ⋆
        sfScratchPad (624#64 + tblCnt * 8#64) blk ⋆ F0) ⋆ Rregs) m2) hm2Rest hm3Rest
    fperm hRep
  rcases hk3 m3 (by dsimp only [mvM, blkOut] at hm3Rm; fperm hm3Rm) with ⟨Rhk, hm3Hk, hk4⟩
  obtain ⟨mHk3, mRhk3, huHk, hdHk, hHk3, hRhk3⟩ := sep_iff.mp hm3Hk
  have hm3HkEq : (region (blk + 400#64) 48 ⋆ Eq mRhk3) m3 :=
    sep_iff.mpr ⟨mHk3, mRhk3, huHk, hdHk, hHk3, rfl⟩
  refine ⟨Eq mRhk3, hm3HkEq, fun m4 hm4 => ?_⟩
  have hm4Core : (LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
      (sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad (624#64 + tblCnt * 8#64) blk ⋆ F0 ⋆
       Rregs ⋆ lkAccelHooksMem (blk + 400#64) pCb (blk + 608#64) 0#32 1#32 0#64 0#64 0#64)) m4 := by
    have hRep := sep_sameDom_replace
      (dom := fun k => ∃ i : Nat, i < 48 ∧ k = (blk + 400#64) + BitVec.ofNat 64 i)
      (fun _ => region_mem_iff) (fun _ => region_mem_iff)
      (by fperm hm3Core : ((LkLiveHeapInvCore rt H0 ⋆ SfDeclsArrayMem declsPtr 0 ptrs ⋆
        sfTcStateInitMem blk rt 0#64 0#64 ⋆ sfScratchPad (624#64 + tblCnt * 8#64) blk ⋆ F0 ⋆
        Rregs) ⋆ region (blk + 400#64) 48) m3) hm3HkEq hm4
    fperm hRep
  have hFile := lkSfV2CheckFileFromEmptySpec_castB_sound_ext hDsLt hStDM hOutM (hStep blk)
    hLive0 hm4Core (hk4 m4 (sep_mono_r (fun _ h => h ▸ hRhk3) hm4))
  refine lkSfCheckFileFromEmptySpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    sfEnvInitSpec_mono_d2 lkEnvDestroyExtSpec_mono
    (lkSfCheckDeclsHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
      lkTcStateInitExtSpec_mono hStDM hOutM) _ _ _ _ _ _ hFile fun ⟨rc, ⟨⟩⟩ m5 ⟨h5, hRes5⟩ => ?_
  have hDone : ∀ m6, lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 => Q (rc, ()) m8) m7) m6 →
      lkCps S_stDest (blk, ()) (fun () m7 =>
      lkCps c0MheapFreeSpec (rt, blk, ()) (fun () m8 =>
        Q (rc, ()) m8 ∧ (rc = 0#32 → SfStreamSoundCastB8)) m7) m6 := fun _ hm6 =>
    hStDM _ _ _ _ _ _ hm6 fun () _ hm7 =>
      c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hm7 fun () m8 hq8 => ⟨hq8, hRes5⟩
  by_cases hoh : outHits = 0#64
  · rw [ite_eq_left hoh] at h5 ⊢; exact hDone m5 h5
  · rw [ite_eq_right hoh] at h5 ⊢; rcases h5 with ⟨hits, oldO, Rh, hm5, hk6⟩
    exact ⟨hits, oldO, Rh, hm5, fun m6 hm6 => hDone m6 (hk6 m6 hm6)⟩

/-! ## 4. Single-Pass Total Safety + Universal `∀ bs` Soundness for Arena & 1-Input `std3` -/

theorem lkSfV2ArenaStage1RoDisj {ro : RoState}
    {S_decFile : Spec [i64, i64, i64, i64, i64] [i32]} {S_decMv : Spec [i64, i64, i64] [i32]}
    {S_modeV : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {S_plain : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_freeMv : Spec [i64, i64] []} {S_freeArr : Spec [i64, i64, i64] []}
    {slabPtr slabLen filePtr fileLen mvPtr outHits : BitVec 64}
    {R_buf F_init : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]}
    (hdisj0 : m0.inter ro.mem = ∅)
    (hm0 : (R_buf ⋆ region slabPtr slabLen.toNat ⋆
      (if outHits = 0#64 then emp else fun m => ∃ old : BitVec 64, cell64 outHits old m) ⋆
      F_init) m0)
    (hQErr : ∀ (rc64 : BitVec 64) (m' : Mem 64) (Rh : Mem 64 → Prop), rc64 ≠ 0#64 →
      ((if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init ⋆ Rh) m' → Q (rc64, ()) m')
    (hAfterAb : ∀ (ab : BitVec 64) (abCap : Nat) (st0 : DecodeSt) (m4 : Mem 64),
      slabPtr ≠ 0#64 → ab ≠ 0#64 → 88 ≤ abCap → ab.toNat + abCap < 2 ^ 64 →
      m4.inter ro.mem = ∅ → lkDecodeModel.rawLive st0 ab 88 abCap →
      (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
        FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_buf ⋆
        (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init) m4 →
      lkCps S_decFile (slabPtr, filePtr, fileLen, ab, ab + 8#64, ()) (fun (drc, ()) m3 =>
        let kDest (rc64 : BitVec 64) (mD : Mem 64) : Prop :=
          ∃ leaked Rl, (cell64 (slabPtr + 1576#64) leaked ⋆ Rl) mD ∧
            lkCps lkRtDestroySpec (slabPtr, ()) (fun () mE =>
              Q (if rc64 = 0#64 ∧ leaked ≠ 0#64 then 13#64 else rc64, ()) mE) mD
        if drc ≠ 0#32 then lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
          kDest (drc.setWidth 64) mD) m3
        else
          let kClean : Post [i32] := fun (rc, ()) m4 =>
            lkCps S_freeMv (slabPtr, ab + 16#64, ()) (fun () m5 =>
              ∃ d5 n5 Rd5, (cell64 ab d5 ⋆ cell64 (ab + 8#64) n5 ⋆ Rd5) m5 ∧
                lkCps S_freeArr (slabPtr, d5, n5, ()) (fun () m6 =>
                  lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                    kDest (rc.setWidth 64) mD) m6) m5) m4
          if mvPtr ≠ 0#64 then
            lkCps S_decMv (slabPtr, mvPtr, ab + 16#64, ()) (fun (mrc, ()) m3b =>
              ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3b ∧
                if mrc ≠ 0#32 then
                  lkCps S_freeArr (slabPtr, decls, nDecls, ()) (fun () m4 =>
                    lkCps c0MheapFreeSpec (slabPtr, ab, ()) (fun () mD =>
                      kDest (mrc.setWidth 64) mD) m4) m3b
                else ∃ pExec : BitVec 64, ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec ∧
                  lkCps S_modeV (slabPtr, decls, nDecls, ab + 16#64, pExec, outHits, ())
                    kClean m3b) m3
          else ∃ decls nDecls Rd, (cell64 ab decls ⋆ cell64 (ab + 8#64) nDecls ⋆ Rd) m3 ∧
            lkCps S_plain (slabPtr, 0#64, decls, nDecls, 0#64, ()) kClean m3) m4) :
    lkSfCheckArenaNativeSpec
      (lkSfV2RoDisjSpec ro.mem lkRtInitSpec) (lkSfV2RoDisjSpec ro.mem lkRtAddRegionSpec)
      (lkSfV2RunArenaDecodedSpec ro (lkSfV2RoDisjSpec ro.mem c0MheapMallocSpec) c0MheapFreeSpec
        S_decFile S_decMv S_modeV S_plain S_freeMv S_freeArr) lkRtDestroySpec
      (slabPtr, slabLen, filePtr, fileLen, mvPtr, outHits, ()) m0 Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfCheckArenaNativeSpec]
  refine v2t_writeOptU64_disj hdisj0 (by fperm hm0 : ((R_buf ⋆ region slabPtr slabLen.toNat ⋆
    F_init) ⋆ _) m0) fun m0b hdisj0b hm0b => ?_
  by_cases hBad : slabPtr = 0#64 ∨ slabLen.ult 4096#64 = true
  · rw [ite_eq_left hBad]
    exact hQErr 15#64 m0b (R_buf ⋆ region slabPtr slabLen.toNat) (by decide) (by fperm hm0b)
  rw [ite_eq_right hBad]; have ⟨hslabNe, hultF⟩ := not_or.mp hBad
  have hge4096 : 4096 ≤ slabLen.toNat := by
    have hf : slabLen.ult 4096#64 = false := Bool.eq_false_iff.mpr hultF
    simp only [BitVec.ult, decide_eq_false_iff_not,
      show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hf; omega
  have hsubLen : (slabLen - 1600#64).toNat = slabLen.toNat - 1600 := by
    rw [BitVec.toNat_sub_of_le (by change 1600 ≤ slabLen.toNat; omega)]; rfl
  let F_keep0 := (if outHits = 0#64 then emp else cell64 outHits 0#64) ⋆ F_init
  let Rbufs := R_buf ⋆ F_keep0
  have hSp0 : region slabPtr slabLen.toNat =
      (region slabPtr 1600 ⋆ region (slabPtr + 1600#64) (slabLen.toNat - 1600)) :=
    (region_merge_eq (by omega) (by have := slabLen.isLt; omega)).symm
  have hmInit : (lkRtSlot slabPtr ⋆
      (region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rbufs)) m0b := by
    rw [hSp0] at hm0b
    exact sep_mono (fun _ hr => region_to_lkRtSlot hr) (by dsimp only [Rbufs, F_keep0]; fperm hm0b)
  refine ⟨hdisj0b, _, hmInit, fun m1 hm1 hdisj1 => ?_⟩
  let rm0 : LkRtMeta := ⟨0#64, 0, 0, 0, 0, 0⟩
  refine ⟨hdisj1, [], AllocMap.empty, lkRtMetaMem slabPtr rm0 ⋆ Rbufs,
    by rw [hsubLen]; fperm hm1, fun ok m2 hres hdisj2 => ?_⟩
  rcases hres with ⟨rfl, _, hm2⟩ | ⟨rfl, _, _, _, _, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    refine ⟨[], AllocMap.empty, rm0, region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ Rbufs, ?_⟩
    rw [ite_eq_left rfl]
    exact ⟨by rw [hsubLen] at hm2; fperm hm2, fun m3 hm3 =>
      hQErr 15#64 m3 (MultiHeapInv slabPtr [] AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆
        region (slabPtr + 1600#64) (slabLen.toNat - 1600) ⋆ R_buf)
        (by decide) (by dsimp only [Rbufs, F_keep0] at hm3; fperm hm3)⟩
  · dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
    refine ⟨hdisj2, _, AllocMap.empty, _, by fperm hm2, fun ab m3 hmal hdisj3 => ?_⟩
    dsimp only at hmal ⊢
    rcases hmal with ⟨rfl, _, hm3⟩ |
      ⟨regs3, abCap, _, habNe, _, hge88, _, hge16, _, hnwAb, _, hm3⟩
    · rw [ite_eq_left rfl]
      refine ⟨0#64, _, by unfold lkRtMetaMem at hm3; fperm hm3,
        [{ h := slabPtr + 1600#64 + BitVec.ofNat 64 (initPad (slabPtr + 1600#64)),
           base := slabPtr + 1600#64, cap := (slabLen - 1600#64).toNat,
           live := AllocMap.empty }], AllocMap.empty, rm0, Rbufs, ?_⟩
      rw [ite_eq_left rfl]
      exact ⟨by simp only [List.nil_append] at hm3; fperm hm3, fun m4 hm4 =>
        hQErr _ m4 (MultiHeapInv slabPtr _ AllocMap.empty ⋆ lkRtMetaMem slabPtr rm0 ⋆ R_buf)
          (by decide) (by dsimp only [Rbufs, F_keep0] at hm4; fperm hm4)⟩
    · rw [ite_eq_right habNe]; have hge88' : 88 ≤ abCap := hge88
      have hSpAb := sf_region_split (a := ab) (n₁ := 88) (n₂ := abCap - 88) (by omega) (m := m3)
        (by rw [show 88 + (abCap - 88) = abCap by omega]; framecalc using hm3)
      obtain ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, hm3Ab⟩ :=
        region_to_sfArenaBuf (ab := ab) (m := m3) (by framecalc using hSpAb)
      obtain ⟨mAb3, mRest3, hu3, hd3, hAb3, hRest3⟩ := sep_iff.mp (by
        unfold sfArenaBufMem FullWpDecode.sfModeVSpecMem at hm3Ab; unfold lkSfModeVSpecMem
        fperm hm3Ab : ((cell64 ab a0 ⋆ cell64 (ab + 8#64) a1 ⋆
          lkSfModeVSpecMem (ab + 16#64) b0 b1 b2 b3 b4 b5 b6 b7 e0 e1) ⋆
          (region (ab + 88#64) (abCap - 88) ⋆ MultiHeapInv slabPtr regs3
            (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0 ⋆ Rbufs)) m3)
      refine ⟨a0, a1, b0, b1, b2, b3, b4, b5, b6, b7, e0, e1, Eq mRest3,
        by have t := sep_iff.mpr ⟨mAb3, mRest3, hu3, hd3, hAb3, rfl⟩; fperm t, fun m4 hm4 => ?_⟩
      have hdisj4 : m4.inter ro.mem = ∅ := v2t_sameDom_inter_empty hdisj3 fun k => by
        rcases sep_iff.mp (by fperm hm4 : ((cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
          lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32) ⋆
          Eq mRest3) m4) with ⟨mAb4, _, rfl, _, hAb4, rfl⟩
        rw [← hu3, union_eq, union_eq, mem_union_iff, mem_union_iff,
          region_mem_iff (v2t_arenaBuf_to_region88 hAb4),
          region_mem_iff (v2t_arenaBuf_to_region88 hAb3)]
      have hm4Full := sep_mono_r (fun _ h => h ▸ hRest3) (by fperm hm4 : ((cell64 ab 0#64 ⋆
        cell64 (ab + 8#64) 0#64 ⋆ lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#32 0#32) ⋆ Eq mRest3) m4)
      let st0 : DecodeSt := (LkHeapMap.empty, AllocMap.empty.insert ab abCap)
      have hInv4 : (lkDecodeModel.inv slabPtr st0 bagEmpty ⋆ cell64 ab 0#64 ⋆
          cell64 (ab + 8#64) 0#64 ⋆ FullWpDecode.sfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64
            0#64 0#64 0#64 0#64 0#32 0#32 ⋆ lkDecodeModel.rawSlack ab 88 abCap ⋆ R_buf ⋆
          F_keep0) m4 := by
        have t' := sep_mono (fun _ h => lkDecodeInv_of_single_raw h) (by fperm hm4Full :
          ((MultiHeapInv slabPtr regs3 (AllocMap.empty.insert ab abCap) ⋆ lkRtMetaMem slabPtr rm0) ⋆
            (Rbufs ⋆ cell64 ab 0#64 ⋆ cell64 (ab + 8#64) 0#64 ⋆
             lkSfModeVSpecMem (ab + 16#64) 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 0#32 ⋆
             region (ab + 88#64) (abCap - 88))) m4)
        have hSl : region (ab + 88#64) (abCap - 88) = lkDecodeModel.rawSlack ab 88 abCap := rfl
        rw [hSl] at t'; dsimp only [Rbufs] at t'
        unfold FullWpDecode.sfModeVSpecMem; unfold lkSfModeVSpecMem at t'; fperm t'
      exact hAfterAb ab abCap st0 m4 hslabNe habNe hge88' hnwAb hdisj4
        ⟨AllocMap.insert_self _ _ _, habNe, hge88', hge16, hnwAb⟩
        (by dsimp only [F_keep0] at hInv4; fperm hInv4)

theorem lkSfV2FreeArrAb {slabPtr filePtr ab declsPtr outHits : BitVec 64}
    {abCap : Nat} {bs : List UInt8} {declsM : List LkDecl} {dPtrs : List (BitVec 64)}
    {tokD : Option Nat} {ex5 : Bag} {R_mv F_init : Mem 64 → Prop} {Q : Post [i64]}
    {rc : BitVec 32} {hitsOut : BitVec 64} {stX : DecodeSt} {exX : Bag} {mX : Mem 64}
    (hslabNe : slabPtr ≠ 0#64) (habNe : ab ≠ 0#64) (hPure : sfDecodeFilePure bs = some declsM)
    (hdLen : dPtrs.length = declsM.length) (hmax : declsM.length ≤ 65536)
    (hSndRc : rc = 0#32 → SfStreamSoundCastB8) (habX : lkDecodeModel.rawLive stX ab 88 abCap)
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
              ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8)) mD) mC)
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
        (rc64 = 0#64 → ∃ ds : List LkDecl, sfDecodeFilePure bs = some ds ∧ SfStreamSoundCastB8))
      (F_keep := (if outHits = 0#64 then emp else cell64 outHits hitsOut) ⋆ F_init)
      (R_drop := bytes filePtr bs ⋆ R_mv) (hpY.2 ab 88 abCap hAbNeD habX)
      (by unfold FullWpDecode.sfModeVSpecMem at hmY; unfold lkSfModeVSpecMem; fperm hmY)
      (fun lk m' Rh hm' => ⟨hQ _ hitsOut m' Rh (by fperm hm'), fun h0 => by
        by_cases hlk : rc.setWidth 64 = 0#64 ∧ lk ≠ 0#64
        · rw [ite_eq_left hlk] at h0; exact absurd h0 (by decide)
        · rw [ite_eq_right hlk] at h0
          exact ⟨declsM, hPure, hSndRc ((UnivAddDeclIndWp.bv32_setWidth64_eq_zero_iff rc).mp h0)⟩⟩)⟩


end

#assert_std3 lkSfV2OptRawArray64MemBase
#assert_std3 lkSfV2FreeAbRtDestroy
#assert_std3 lkSfV2RoDisjSpec
#assert_std3 lkSfV2RoDisjSpec_mono
#assert_std3 lkSfV2RoDisjSpec_to_framed
#assert_std3 lkRtInitSpec_roDisj_to_framed
#assert_std3 lkRtAddRegionSpec_roDisj_to_framed
#assert_std3 c0MheapMallocSpec_roDisj_to_framed
#assert_std3 univDecodeFileSpec_roDisj_to_framed
#assert_std3 univDecodeModeVBlobRoSpec_roDisj_to_framed
#assert_std3 fnSpecRo_v2_roDisj_of_fnSpec
#assert_std3 lkSfV2RunArenaDecodedSpec
#assert_std3 lkSfV2RunArenaDecodedSpec_mono
#assert_std3 lk_sf_v2_run_arena_decoded_wp
#assert_std3 lk_sf_v2_check_arena_native_wp
#assert_std3 lkSfV2CheckSingleFileStd3Spec
#assert_std3 lkSfV2CheckSingleFileStd3Spec_mono
#assert_std3 lk_sf_v2_check_single_file_std3_wp
#assert_std3 lkSfV2CheckDeclsHooksSpec_castB_sound_ext
#assert_std3 lkSfV2CheckFileFromEmptySpec_castB_sound_ext
#assert_std3 lkSfV2CheckFileModeVWithJitSpec_castB_sound_ext
#assert_std3 lkSfV2ArenaStage1RoDisj
#assert_std3 lkSfV2FreeArrAb

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
