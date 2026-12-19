/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAriscaCheck
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
public import LeanQbe.T.Examples.Native.AriscaCheck
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Driver.arisca_check_bytes
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Universal Zero-Slack 8B-Aligned `NativeBinAlignedSlabIndep` for `ariscaVerifiedBin`
(`SingleFile/UnivNativeBinSlabIndepArisca`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`):
- 4-region placement `zsArPlacement` (`aig`, `art`, `776`-byte `ArCtx`, carved `data` arena)
  and validity bridge from 3-buffer `qbe3` / custom placements.
- Exact zero-slack `ZSMemRel ariscaZSCfg` construction for the initialized `ArCtx` state
  (with `w = workBase`, `wlen = workCap`, `top = 776`, and all `43` arena/rule pointers = `0#64`),
  plus mid-placement transfer into `arCheckMainSpec` (`ariscaModule_ok`).
- End-to-end stepping of `arisca_check_bytes` (`workCap < 776` returning `0#64`, `776 ≤ workCap`
  delegating through `zs_arCheckMain_lockstep.to_validPair_mid_ret`) yielding Binary #4's
  universal theorem `arisca_universal_alignedSlabIndep`.
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepArisca leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepArisca

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open FC.Head
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Full
open LeanQbe.T.Examples.Arisca.Proofs.Driver
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAriscaCheck

/-! ## 1. 4-Region ARiSCA Placement & Initial `ArCtx` Bytes -/

private def zsArPlacement (p0 p1 p2 : BitVec 64) (s0 s1 workCap : Nat) : Placement where
  base
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | 3 => p2 + 776#64
    | _ => 0#64
  size
    | 0 => s0
    | 1 => s1
    | 2 => 776
    | 3 => workCap - 776
    | _ => 0

private def zsArInitState (workPtr : BitVec 64) (workCap : Nat) : ArCtxState :=
  { zeroArCtxState with w := workPtr, wlen := BitVec.ofNat 64 workCap, top := 776#64 }

private def zsArInitCtxBytes (workPtr : BitVec 64) (workCap : Nat) : List UInt8 :=
  Int.toBytes 8 workPtr.toInt ++
  Int.toBytes 8 (BitVec.ofNat 64 workCap).toInt ++
  Int.toBytes 8 (776#64 : BitVec 64).toInt ++
  List.replicate 752 0

private theorem zsArInitCtxBytes_length (w : BitVec 64) (wc : Nat) :
    (zsArInitCtxBytes w wc).length = 776 := by
  unfold zsArInitCtxBytes
  simp only [List.length_append, Int.toBytes_length, List.length_replicate]

private theorem zs_rep_u8_add (a b : Nat) :
    List.replicate a (0 : UInt8) ++ List.replicate b (0 : UInt8) = List.replicate (a + b) 0 := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, Nat.succ_add, ih]

private theorem zs_rep_u8_add_r (a b : Nat) (xs : List UInt8) :
    List.replicate a (0 : UInt8) ++ (List.replicate b (0 : UInt8) ++ xs) =
      List.replicate (a + b) 0 ++ xs := by
  rw [← List.append_assoc, zs_rep_u8_add]

private theorem zs_c0Arr64_zero_bytes :
    ∀ n, FC.c0ArrToBytes (FC.c0ScalarToBytes 8 64)
      (mkC0Arr n 0#64 (List.replicate n (0#64 : BitVec 64))) = List.replicate (8 * n) (0 : UInt8)
  | 0 => rfl
  | n + 1 => by
    unfold FC.c0ArrToBytes
    rw [mkC0Arr_toList (n + 1) 0#64 _ List.length_replicate]
    simp only [List.replicate_succ, List.flatMap_cons]
    have h0 : FC.c0ScalarToBytes 8 64 0#64 = List.replicate 8 (0 : UInt8) := rfl
    have ih := zs_c0Arr64_zero_bytes n
    unfold FC.c0ArrToBytes at ih
    rw [mkC0Arr_toList n 0#64 _ List.length_replicate] at ih
    rw [h0, ih, zs_rep_u8_add]; congr 1; omega

private theorem zs_c0Arr32_zero_bytes :
    ∀ n, FC.c0ArrToBytes (FC.c0ScalarToBytes 4 32)
      (mkC0Arr n 0#32 (List.replicate n (0#32 : BitVec 32))) = List.replicate (4 * n) (0 : UInt8)
  | 0 => rfl
  | n + 1 => by
    unfold FC.c0ArrToBytes
    rw [mkC0Arr_toList (n + 1) 0#32 _ List.length_replicate]
    simp only [List.replicate_succ, List.flatMap_cons]
    have h0 : FC.c0ScalarToBytes 4 32 0#32 = List.replicate 4 (0 : UInt8) := rfl
    have ih := zs_c0Arr32_zero_bytes n
    unfold FC.c0ArrToBytes at ih
    rw [mkC0Arr_toList n 0#32 _ List.length_replicate] at ih
    rw [h0, ih, zs_rep_u8_add]; congr 1; omega

private theorem zsArInitState_toBytes (w : BitVec 64) (wc : Nat) :
    (zsArInitState w wc).toArCtx.toBytes = zsArInitCtxBytes w wc := by
  have h8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := rfl
  have h4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) := rfl
  unfold zsArInitCtxBytes
  simp only [ArCtx.toBytes, ArCtxState.toArCtx, zsArInitState, zeroArCtxState,
    h8, h4, zs_c0Arr64_zero_bytes, zs_c0Arr32_zero_bytes,
    List.append_assoc, zs_rep_u8_add]

private theorem zsArInitState_lengths (w : BitVec 64) (wc : Nat) :
    ArCtxLengthsOk (zsArInitState w wc) := by
  simp [arCtxLengthsOk_iff, zsArInitState, zeroArCtxState]

private theorem zsValidPlacement_arisca {p0 p1 p2 : BitVec 64} {s0 s1 workCap : Nat}
    (hV3 : ZSValidPlacement zsScalar3Cfg (zsCustom3Placement p0 p1 p2 s0 s1 workCap))
    (h776 : 776 ≤ workCap) :
    ZSValidPlacement ariscaZSCfg (zsArPlacement p0 p1 p2 s0 s1 workCap) := by
  have hnn0 : p0 ≠ 0#64 := hV3.nonnull 0 (by decide)
  have hnn1 : p1 ≠ 0#64 := hV3.nonnull 1 (by decide)
  have hnn2 : p2 ≠ 0#64 := hV3.nonnull 2 (by decide)
  have hal2 : p2.toNat % 8 = 0 := hV3.aligned 2 (by decide) rfl
  have hf0 : p0.toNat + s0 < 2 ^ 64 := hV3.fits 0 (by decide)
  have hf1 : p1.toNat + s1 < 2 ^ 64 := hV3.fits 1 (by decide)
  have hf2 : p2.toNat + workCap < 2 ^ 64 := hV3.fits 2 (by decide)
  have htot3 := hV3.totalSize
  unfold zsTotalSize at htot3
  simp only [zsScalar3Cfg, ZSCfg.numRegions, List.length_cons, List.length_nil,
    List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    zsCustom3Placement] at htot3
  have hp3_tn : (p2 + 776#64).toNat = p2.toNat + 776 := by
    rw [BitVec.toNat_add, show (776#64 : BitVec 64).toNat = 776 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hadd_tn : ∀ (b : BitVec 64) (sz o : Nat), b.toNat + sz < 2 ^ 64 → o < sz →
      (b + BitVec.ofNat 64 o).toNat = b.toNat + o := fun b sz o hlt ho => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => exact hnn0
    | 1 => exact hnn1
    | 2 => exact hnn2
    | 3 =>
      change p2 + 776#64 ≠ 0#64
      intro h0; have := congrArg BitVec.toNat h0; rw [hp3_tn] at this; change _ = 0 at this; omega
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr hal
    match r with
    | 0 | 1 => cases hal
    | 2 => exact hal2
    | 3 => change (p2 + 776#64).toNat % 8 = 0; rw [hp3_tn]; omega
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 => cases hsd
    | 2 => cases hsd; exact Nat.le_refl 776
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr
    match r with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => change p2.toNat + 776 < 2 ^ 64; omega
    | 3 => change (p2 + 776#64).toNat + (workCap - 776) < 2 ^ 64; rw [hp3_tn]; omega
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · unfold zsTotalSize
    simp only [ariscaZSCfg, ZSCfg.numRegions, List.length_cons, List.length_nil,
      List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      zsArPlacement]
    omega
  · intro r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    have hdisj := hV3.disjoint
    have hin2_of_3 : ∀ o < workCap - 776, p = (p2 + 776#64) + BitVec.ofNat 64 o →
        inRegion (zsCustom3Placement p0 p1 p2 s0 s1 workCap) 2 p := fun o ho hp =>
      ⟨776 + o, by change 776 + o < workCap; omega, by
        rw [hp, show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]; rfl⟩
    have hin2_of_2 : ∀ o < 776, p = p2 + BitVec.ofNat 64 o →
        inRegion (zsCustom3Placement p0 p1 p2 s0 s1 workCap) 2 p := fun o ho hp =>
      ⟨o, by change o < workCap; omega, hp⟩
    match r₁, r₂ with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact hne rfl
    | 0, 1 => exact hdisj 0 (by decide) 1 (by decide) (by decide) p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    | 1, 0 => exact hdisj 1 (by decide) 0 (by decide) (by decide) p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    | 0, 2 =>
      exact hdisj 0 (by decide) 2 (by decide) (by decide) p ⟨o₁, ho₁, h1⟩ (hin2_of_2 o₂ ho₂ h2)
    | 2, 0 =>
      exact hdisj 2 (by decide) 0 (by decide) (by decide) p (hin2_of_2 o₁ ho₁ h1) ⟨o₂, ho₂, h2⟩
    | 0, 3 =>
      exact hdisj 0 (by decide) 2 (by decide) (by decide) p ⟨o₁, ho₁, h1⟩ (hin2_of_3 o₂ ho₂ h2)
    | 3, 0 =>
      exact hdisj 2 (by decide) 0 (by decide) (by decide) p (hin2_of_3 o₁ ho₁ h1) ⟨o₂, ho₂, h2⟩
    | 1, 2 =>
      exact hdisj 1 (by decide) 2 (by decide) (by decide) p ⟨o₁, ho₁, h1⟩ (hin2_of_2 o₂ ho₂ h2)
    | 2, 1 =>
      exact hdisj 2 (by decide) 1 (by decide) (by decide) p (hin2_of_2 o₁ ho₁ h1) ⟨o₂, ho₂, h2⟩
    | 1, 3 =>
      exact hdisj 1 (by decide) 2 (by decide) (by decide) p ⟨o₁, ho₁, h1⟩ (hin2_of_3 o₂ ho₂ h2)
    | 3, 1 =>
      exact hdisj 2 (by decide) 1 (by decide) (by decide) p (hin2_of_3 o₁ ho₁ h1) ⟨o₂, ho₂, h2⟩
    | 2, 3 =>
      have heq := congrArg BitVec.toNat (h1.symm.trans h2)
      change o₁ < 776 at ho₁; change o₂ < workCap - 776 at ho₂
      change (p2 + BitVec.ofNat 64 o₁).toNat = ((p2 + 776#64) + BitVec.ofNat 64 o₂).toNat at heq
      rw [hadd_tn p2 776 o₁ (by omega) ho₁,
        hadd_tn (p2 + 776#64) (workCap - 776) o₂ (by rw [hp3_tn]; omega) ho₂, hp3_tn] at heq
      omega
    | 3, 2 =>
      have heq := congrArg BitVec.toNat (h1.symm.trans h2)
      change o₁ < workCap - 776 at ho₁; change o₂ < 776 at ho₂
      change ((p2 + 776#64) + BitVec.ofNat 64 o₁).toNat = (p2 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hadd_tn (p2 + 776#64) (workCap - 776) o₁ (by rw [hp3_tn]; omega) ho₁,
        hadd_tn p2 776 o₂ (by omega) ho₂, hp3_tn] at heq
      omega
    | n + 4, _ => simp [ariscaZSCfg, ZSCfg.numRegions] at hr₁; omega
    | _, n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr₂; omega

private theorem zs_arCtx_shMem :
    ∀ r < ariscaZSCfg.numRegions, ∀ sd, ariscaZSCfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40 := by
  intro r hr sd hsd q hh r' hsk
  match r with
  | 0 | 1 | 3 => cases hsd
  | 2 =>
    cases hsd
    by_cases hq0 : q = 0
    · subst hq0
      have h0 : zsArCtxDesc.slotKind 0 = .shiftedBase 3 776 := by t_kernel_rfl
      rw [h0] at hsk; cases hsk; decide
    · exfalso
      by_cases hq97 : q < 97
      · have hall : (List.range 97).all (fun i => i == 0 || match zsArCtxDesc.slotKind i with
            | .shiftedBase _ _ => false | _ => true) = true := by t_kernel_rfl
        have h1 := List.all_eq_true.mp hall q (List.mem_range.mpr hq97)
        simp only [Bool.or_eq_true, beq_iff_eq, hq0, false_or, hsk] at h1
        cases h1
      · unfold ZSStructDesc.slotKind at hsk
        simp only [zsArCtxDesc, show ¬ 8 * q + 8 ≤ 776 by omega, ↓reduceIte] at hsk
        cases hsk
  | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega

private theorem zs_getElem_congr {α : Type _} {l : List α} {i j : Nat}
    {hi : i < l.length} {hj : j < l.length} (h : i = j) : l[i] = l[j] := by
  subst h; rfl

private theorem zs_arInitCtx_loadVal {w : BitVec 64} {wc : Nat} {m : Mem 64}
    (hg : ∀ i (hi : i < 776), m.get? (w + BitVec.ofNat 64 i) =
      some ((zsArInitCtxBytes w wc)[i]'(by rw [zsArInitCtxBytes_length]; exact hi)))
    {q : Nat} (hq : q < 97) :
    loadVal m i64 (w + BitVec.ofNat 64 (8 * q)) =
      some (if q = 0 then w else if q = 1 then BitVec.ofNat 64 wc else if q =
        2 then 776#64 else 0#64) := by
  let target : BitVec 64 :=
    if q = 0 then w else if q = 1 then BitVec.ofNat 64 wc else if q = 2 then 776#64 else 0#64
  have hbyte : ∀ j (hj : j < 8),
      (zsArInitCtxBytes w wc)[8 * q + j]'(by rw [zsArInitCtxBytes_length]; omega) =
        (Int.toBytes 8 target.toInt)[j]'(by rw [Int.toBytes_length]; exact hj) := by
    intro j hj
    unfold zsArInitCtxBytes
    by_cases h0 : q = 0
    · subst h0; dsimp only [target]
      simp only [Nat.mul_zero, Nat.zero_add, List.append_assoc, ↓reduceIte]
      rw [List.getElem_append_left (by rw [Int.toBytes_length]; omega)]
    · by_cases h1 : q = 1
      · subst h1; dsimp only [target]; simp only [h0, ↓reduceIte, List.append_assoc]
        rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
        congr 1; simp only [Int.toBytes_length]; omega
      · by_cases h2 : q = 2
        · subst h2; dsimp only [target]; simp only [h0, h1, ↓reduceIte, List.append_assoc]
          rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
            List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
            List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
          congr 1; simp only [Int.toBytes_length]; omega
        · dsimp only [target]; simp only [h0, h1, h2, ↓reduceIte]
          rw [List.getElem_append_right (by
              simp only [List.length_append, Int.toBytes_length]; omega),
            List.getElem_replicate]
          have h0b : (Int.toBytes 8 (0#64 : BitVec 64).toInt)[j]'(by
              rw [Int.toBytes_length]; exact hj) = 0 := by
            rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _
            all_goals first | rfl | omega
          exact h0b.symm
  have hlb : m.loadBytes (w + BitVec.ofNat 64 (8 * q)) 8 = some (Int.toBytes 8 target.toInt) := by
    rw [mem_loadBytes_def]
    have hrec : ∀ k (hk : k ≤ 8),
        ((List.range k).map fun j => m.get? (w + BitVec.ofNat 64 (8 * q) +
          BitVec.ofNat 64 j)).mapM id =
        some ((Int.toBytes 8 target.toInt).take k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.mapM_append, ih (by omega)]
        simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, id_eq,
          BitVec.add_assoc, ← BitVec.ofNat_add, hg (8 * q + k) (by omega), hbyte k (by omega),
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        congr 1
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega)]; simp
    have h8 := hrec 8 (Nat.le_refl 8)
    rw [List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl 8)] at h8
    exact h8
  unfold loadVal; dsimp only [Ty.bytes, Ty.size]
  rw [mem_loadInt_def, hlb]; simp only [Option.map_some, ofBits]
  exact congrArg some (BitVec.ofInt_ofBytes_toBytes 64 8 rfl target)

private theorem zs_ar_init_memRel {b0 b1 : ByteArray} {workCap : Nat}
    {p0₁ p1₁ p2₁ p0₂ p1₂ p2₂ : BitVec 64} {m₁ m₂ : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (h776 : 776 ≤ workCap)
    (hV₁ : ZSValidPlacement ariscaZSCfg (zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap))
    (hV₂ : ZSValidPlacement ariscaZSCfg (zsArPlacement p0₂ p1₂ p2₂ b0.size b1.size workCap))
    (hm₁ : (bytes p0₁ b0.data.toList ⋆ bytes p1₁ b1.data.toList ⋆
      bytes p2₁ (zsArInitCtxBytes p2₁ workCap ++ List.replicate (workCap - 776) 0)) m₁)
    (hm₂ : (bytes p0₂ b0.data.toList ⋆ bytes p1₂ b1.data.toList ⋆
      bytes p2₂ (zsArInitCtxBytes p2₂ workCap ++ List.replicate (workCap - 776) 0)) m₂) :
    let ρ₁ := zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap
    let ρ₂ := zsArPlacement p0₂ p1₂ p2₂ b0.size b1.size workCap
    ZSMemRel ariscaZSCfg ρ₁ ρ₂ m₁ m₂ ∧
    (∀ r < ariscaZSCfg.numRegions, ∀ sd, ariscaZSCfg.struct? r = some sd → ∀ q r',
      sd.slotKind q = .optPtrOff r' →
      loadVal m₁ i64 (ρ₁.base r + BitVec.ofNat 64 (8 * q)) = some 0#64 ∧
      loadVal m₂ i64 (ρ₂.base r + BitVec.ofNat 64 (8 * q)) = some 0#64) := by
  intro ρ₁ ρ₂
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen_w : ∀ w : BitVec 64,
      (zsArInitCtxBytes w workCap ++ List.replicate (workCap - 776) 0).length = workCap :=
        fun w => by
    rw [List.length_append, zsArInitCtxBytes_length, List.length_replicate]; omega
  have hf1_0 : p0₁.toNat + b0.size < 2 ^ 64 := hV₁.fits 0 (by decide)
  have hf1_1 : p1₁.toNat + b1.size < 2 ^ 64 := hV₁.fits 1 (by decide)
  have hf1_2 : p2₁.toNat + 776 < 2 ^ 64 := hV₁.fits 2 (by decide)
  have hf1_3 : (p2₁ + 776#64).toNat + (workCap - 776) < 2 ^ 64 := hV₁.fits 3 (by decide)
  have hf2_0 : p0₂.toNat + b0.size < 2 ^ 64 := hV₂.fits 0 (by decide)
  have hf2_1 : p1₂.toNat + b1.size < 2 ^ 64 := hV₂.fits 1 (by decide)
  have hf2_2 : p2₂.toNat + 776 < 2 ^ 64 := hV₂.fits 2 (by decide)
  have hf2_3 : (p2₂ + 776#64).toNat + (workCap - 776) < 2 ^ 64 := hV₂.fits 3 (by decide)
  have hp3_1 : (p2₁ + 776#64).toNat = p2₁.toNat + 776 := by
    rw [BitVec.toNat_add, show (776#64 : BitVec 64).toNat = 776 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hp3_2 : (p2₂ + 776#64).toNat = p2₂.toNat + 776 := by
    rw [BitVec.toNat_add, show (776#64 : BitVec 64).toNat = 776 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hdom1, hg1_0, hg1_1, hg1_w⟩ := zs_sep3_get?_iff (by omega) (by omega)
    (by rw [hlen_w]; change p2₁.toNat + workCap < 2 ^ 64; omega) hm₁
  obtain ⟨hdom2, hg2_0, hg2_1, hg2_w⟩ := zs_sep3_get?_iff (by omega) (by omega)
    (by rw [hlen_w]; change p2₂.toNat + workCap < 2 ^ 64; omega) hm₂
  have hg1_2 : ∀ i (hi : i < 776), m₁.get? (p2₁ + BitVec.ofNat 64 i) =
      some ((zsArInitCtxBytes p2₁ workCap)[i]'(by rw [zsArInitCtxBytes_length]; exact hi)) := by
    intro i hi
    have h := hg1_w i (by rw [hlen_w]; omega)
    rw [List.getElem_append_left (by rw [zsArInitCtxBytes_length]; exact hi)] at h; exact h
  have hg2_2 : ∀ i (hi : i < 776), m₂.get? (p2₂ + BitVec.ofNat 64 i) =
      some ((zsArInitCtxBytes p2₂ workCap)[i]'(by rw [zsArInitCtxBytes_length]; exact hi)) := by
    intro i hi
    have h := hg2_w i (by rw [hlen_w]; omega)
    rw [List.getElem_append_left (by rw [zsArInitCtxBytes_length]; exact hi)] at h; exact h
  have hg1_3 : ∀ i (hi : i < workCap - 776),
      m₁.get? ((p2₁ + 776#64) + BitVec.ofNat 64 i) = some 0 := by
    intro i hi
    rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := hg1_w (776 + i) (by rw [hlen_w]; omega)
    rw [List.getElem_append_right (by rw [zsArInitCtxBytes_length]; omega),
      List.getElem_replicate] at h; exact h
  have hg2_3 : ∀ i (hi : i < workCap - 776),
      m₂.get? ((p2₂ + 776#64) + BitVec.ofNat 64 i) = some 0 := by
    intro i hi
    rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := hg2_w (776 + i) (by rw [hlen_w]; omega)
    rw [List.getElem_append_right (by rw [zsArInitCtxBytes_length]; omega),
      List.getElem_replicate] at h; exact h
  have hfr_ok : ∀ (w : BitVec 64) (m : Mem 64), w.toNat + 776 < 2 ^ 64 →
      (∀ i (hi : i < 776), m.get? (w + BitVec.ofNat 64 i) =
        some ((zsArInitCtxBytes w workCap)[i]'(by rw [zsArInitCtxBytes_length]; exact hi))) →
      ZSFieldRangeOk (zsArPlacement p0₁ p1₁ w b0.size b1.size workCap) 2 zsArCtxDesc m := by
    intro w m hwf hg fr hfr _ bs hbs
    have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
    simp only [zsArCtxDesc, List.mem_cons, List.not_mem_nil, or_false] at hfr
    rcases hfr with rfl | rfl | rfl
    · have hbs_eq : bs = Int.toBytes 8 (776#64 : BitVec 64).toInt := by
        obtain ⟨hbl, hgb⟩ := zs_loadBytes_eq_some_iff.mp hbs
        apply List.ext_getElem (by rw [hbl, Int.toBytes_length])
        intro j hj _
        have hj8 : j < 8 := by rw [hbl] at hj; exact hj
        have hg_j := hgb j hj8
        rw [List.getElem?_eq_getElem hj] at hg_j
        change m.get? (w + BitVec.ofNat 64 16 + BitVec.ofNat 64 j) = _ at hg_j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hg (16 + j) (by omega)] at hg_j
        have h1 := Option.some.inj hg_j.symm
        rw [h1]; unfold zsArInitCtxBytes; simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
        exact zs_getElem_congr (by simp only [Int.toBytes_length]; omega)
      subst hbs_eq
      change 776 ≤ Nat.ofBytes (Int.toBytes 8 (776#64 : BitVec 64).toInt) ∧
        Nat.ofBytes (Int.toBytes 8 (776#64 : BitVec 64).toInt) ≤ 776 + qbe3MaxBytes
      rw [hqbe]; decide
    · have h0b : bs = List.replicate 4 0 := by
        obtain ⟨hbl, hgb⟩ := zs_loadBytes_eq_some_iff.mp hbs
        apply List.ext_getElem (by rw [hbl, List.length_replicate])
        intro j hj _
        have hj4 : j < 4 := by rw [hbl] at hj; exact hj
        have hg_j := hgb j hj4
        rw [List.getElem?_eq_getElem hj] at hg_j
        change m.get? (w + BitVec.ofNat 64 668 + BitVec.ofNat 64 j) = _ at hg_j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hg (668 + j) (by omega)] at hg_j
        have h1 := Option.some.inj hg_j.symm
        rw [h1, List.getElem_replicate]; unfold zsArInitCtxBytes
        rw [List.getElem_append_right (by
            simp only [List.length_append, Int.toBytes_length]; omega),
          List.getElem_replicate]
      subst h0b; decide
    · have h0b : bs = List.replicate 4 0 := by
        obtain ⟨hbl, hgb⟩ := zs_loadBytes_eq_some_iff.mp hbs
        apply List.ext_getElem (by rw [hbl, List.length_replicate])
        intro j hj _
        have hj4 : j < 4 := by rw [hbl] at hj; exact hj
        have hg_j := hgb j hj4
        rw [List.getElem?_eq_getElem hj] at hg_j
        change m.get? (w + BitVec.ofNat 64 680 + BitVec.ofNat 64 j) = _ at hg_j
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hg (680 + j) (by omega)] at hg_j
        have h1 := Option.some.inj hg_j.symm
        rw [h1, List.getElem_replicate]; unfold zsArInitCtxBytes
        rw [List.getElem_append_right (by
            simp only [List.length_append, Int.toBytes_length]; omega),
          List.getElem_replicate]
      subst h0b; decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases hdom1 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, by decide, i, by change i < b0.size; omega, rfl⟩
    · exact ⟨1, by decide, i, by change i < b1.size; omega, rfl⟩
    · by_cases hi776 : i < 776
      · exact ⟨2, by decide, i, hi776, rfl⟩
      · refine ⟨3, by decide, i - 776, by
          rw [hlen_w] at hi; change i - 776 < workCap - 776; omega, ?_⟩
        change p2₁ + BitVec.ofNat 64 i = (p2₁ + 776#64) + BitVec.ofNat 64 (i - 776)
        rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, show 776 + (i - 776) = i by omega]
  · intro p hp
    rcases hdom2 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, by decide, i, by change i < b0.size; omega, rfl⟩
    · exact ⟨1, by decide, i, by change i < b1.size; omega, rfl⟩
    · by_cases hi776 : i < 776
      · exact ⟨2, by decide, i, hi776, rfl⟩
      · refine ⟨3, by decide, i - 776, by
          rw [hlen_w] at hi; change i - 776 < workCap - 776; omega, ?_⟩
        change p2₂ + BitVec.ofNat 64 i = (p2₂ + 776#64) + BitVec.ofNat 64 (i - 776)
        rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, show 776 + (i - 776) = i by omega]
  · intro r hr off hoff
    match r with
    | 0 =>
      change off < b0.size at hoff
      change (m₁.get? (p0₁ + BitVec.ofNat 64 off)).isSome = true ↔
        (m₂.get? (p0₂ + BitVec.ofNat 64 off)).isSome = true
      rw [hg1_0 off (by omega), hg2_0 off (by omega)]
    | 1 =>
      change off < b1.size at hoff
      change (m₁.get? (p1₁ + BitVec.ofNat 64 off)).isSome = true ↔
        (m₂.get? (p1₂ + BitVec.ofNat 64 off)).isSome = true
      rw [hg1_1 off (by omega), hg2_1 off (by omega)]
    | 2 =>
      change off < 776 at hoff
      change (m₁.get? (p2₁ + BitVec.ofNat 64 off)).isSome = true ↔
        (m₂.get? (p2₂ + BitVec.ofNat 64 off)).isSome = true
      rw [hg1_2 off hoff, hg2_2 off hoff]; simp only [Option.isSome_some]
    | 3 =>
      change off < workCap - 776 at hoff
      change (m₁.get? ((p2₁ + 776#64) + BitVec.ofNat 64 off)).isSome = true ↔
        (m₂.get? ((p2₂ + 776#64) + BitVec.ofNat 64 off)).isSome = true
      rw [hg1_3 off hoff, hg2_3 off hoff]
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr off hoff hsc
    match r with
    | 0 =>
      change off < b0.size at hoff
      change m₁.get? (p0₁ + BitVec.ofNat 64 off) = m₂.get? (p0₂ + BitVec.ofNat 64 off)
      rw [hg1_0 off (by omega), hg2_0 off (by omega)]
    | 1 =>
      change off < b1.size at hoff
      change m₁.get? (p1₁ + BitVec.ofNat 64 off) = m₂.get? (p1₂ + BitVec.ofNat 64 off)
      rw [hg1_1 off (by omega), hg2_1 off (by omega)]
    | 2 =>
      change off < 776 at hoff
      change m₁.get? (p2₁ + BitVec.ofNat 64 off) = m₂.get? (p2₂ + BitVec.ofNat 64 off)
      have hge8 : 8 ≤ off := by
        by_cases h8 : 8 ≤ off
        · exact h8
        · exfalso
          change zsArCtxDesc.isScalarByte off = true at hsc
          unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot at hsc
          simp only [show off < zsArCtxDesc.size from hoff, ↓reduceIte,
            show off / 8 = 0 by omega] at hsc
          have h0 : zsArCtxDesc.slotKind 0 = .shiftedBase 3 776 := by t_kernel_rfl
          rw [h0] at hsc; cases hsc
      rw [hg1_2 off hoff, hg2_2 off hoff]
      unfold zsArInitCtxBytes
      simp only [List.append_assoc]
      conv => lhs; rw [List.getElem_append_right (by simp only [Int.toBytes_length]; exact hge8)]
      conv => rhs; rw [List.getElem_append_right (by simp only [Int.toBytes_length]; exact hge8)]
      exact congrArg some (zs_getElem_congr (by simp only [Int.toBytes_length]))
    | 3 =>
      change off < workCap - 776 at hoff
      change m₁.get? ((p2₁ + 776#64) + BitVec.ofNat 64 off) =
        m₂.get? ((p2₂ + 776#64) + BitVec.ofNat 64 off)
      rw [hg1_3 off hoff, hg2_3 off hoff]
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd q hqne v₁ v₂ hl₁ hl₂
    match r with
    | 0 | 1 | 3 => cases hsd
    | 2 =>
      cases hsd
      have hq97 : q < 97 := by
        by_cases h : q < 97
        · exact h
        · exfalso; apply hqne; unfold ZSStructDesc.slotKind
          simp [zsArCtxDesc, show ¬ 8 * q + 8 ≤ 776 by omega]
      have h1 := Option.some.inj (hl₁.symm.trans (zs_arInitCtx_loadVal hg1_2 hq97))
      have h2 := Option.some.inj (hl₂.symm.trans (zs_arInitCtx_loadVal hg2_2 hq97))
      subst h1; subst h2
      by_cases hq0 : q = 0
      · subst hq0
        have hk0 : zsArCtxDesc.slotKind 0 = .shiftedBase 3 776 := by t_kernel_rfl
        rw [hk0]; simp only [↓reduceIte]
        have hnn1 : p2₁ ≠ 0#64 := hV₁.nonnull 2 (by decide)
        have hnn2 : p2₂ ≠ 0#64 := hV₂.nonnull 2 (by decide)
        have hpos1 : 0 < p2₁.toNat := Nat.pos_of_ne_zero fun h => hnn1 (BitVec.eq_of_toNat_eq h)
        have hpos2 : 0 < p2₂.toNat := Nat.pos_of_ne_zero fun h => hnn2 (BitVec.eq_of_toNat_eq h)
        refine ⟨by decide, by change 776 < (p2₁ + 776#64).toNat; rw [hp3_1]; omega,
          by change 776 < (p2₂ + 776#64).toNat; rw [hp3_2]; omega, ?_, ?_⟩
        · change p2₁ = (p2₁ + 776#64) - 776#64; rw [BitVec.add_sub_cancel]
        · change p2₂ = (p2₂ + 776#64) - 776#64; rw [BitVec.add_sub_cancel]
      · by_cases hq1 : q = 1
        · subst hq1
          have hk1 : zsArCtxDesc.slotKind 1 = .shiftedCap 3 776 := by t_kernel_rfl
          rw [hk1]; simp only [hq0, ↓reduceIte]
          have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
          refine ⟨rfl, by decide, ?_, ?_⟩
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : workCap < 2 ^ 64)]; exact h776
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : workCap < 2 ^ 64)]
            change workCap ≤ 776 + (workCap - 776); omega
        · by_cases hq2 : q = 2
          · subst hq2; exfalso; apply hqne; t_kernel_rfl
          · simp only [hq0, hq1, hq2, ↓reduceIte]
            have hall_opt : (List.range 97).all (fun i => i == 0 || i == 1 ||
                match zsArCtxDesc.slotKind i with
                | .scal | .optPtr 1 | .optPtr 3 | .optPtrOff 3 => true
                | _ => false) = true := by t_kernel_rfl
            have hck_ok := List.all_eq_true.mp hall_opt q (List.mem_range.mpr hq97)
            simp only [Bool.or_eq_true, beq_iff_eq, hq0, hq1, false_or] at hck_ok
            cases hck : zsArCtxDesc.slotKind q with
            | scal => exact absurd hck hqne
            | optPtr r' =>
              rw [hck] at hck_ok
              have hr' : r' = 1 ∨ r' = 3 := by
                match r' with
                | 1 => exact Or.inl rfl
                | 3 => exact Or.inr rfl
                | 0 | 2 | _ + 4 => cases hck_ok
              rcases hr' with rfl | rfl <;> exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
            | optPtrOff r' =>
              rw [hck] at hck_ok
              have hr' : r' = 3 := by
                match r' with | 3 => rfl | 0 | 1 | 2 | _ + 4 => cases hck_ok
              subst hr'; exact ⟨by decide, Or.inl rfl⟩
            | ptr _ _ | shiftedBase _ _ | shiftedCap _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
              rw [hck] at hck_ok; cases hck_ok
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 => cases hsd
    | 2 => cases hsd; exact hfr_ok p2₁ m₁ hf1_2 hg1_2
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 3 => cases hsd
    | 2 => cases hsd; exact hfr_ok p2₂ m₂ hf2_2 hg2_2
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd q r' hck
    match r with
    | 0 | 1 | 3 => cases hsd
    | 2 =>
      cases hsd
      have hq97 : q < 97 := by
        by_cases h : q < 97
        · exact h
        · exfalso; unfold ZSStructDesc.slotKind at hck
          simp [zsArCtxDesc, show ¬ 8 * q + 8 ≤ 776 by omega] at hck
      have hne012 : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ 2 := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · subst h; have h0 : zsArCtxDesc.slotKind 0 = .shiftedBase 3 776 := by t_kernel_rfl
          rw [h0] at hck; cases hck
        · subst h; have h1 : zsArCtxDesc.slotKind 1 = .shiftedCap 3 776 := by t_kernel_rfl
          rw [h1] at hck; cases hck
        · subst h; have h2 : zsArCtxDesc.slotKind 2 = .scal := by t_kernel_rfl
          rw [h2] at hck; cases hck
      have hl1 := zs_arInitCtx_loadVal hg1_2 hq97
      have hl2 := zs_arInitCtx_loadVal hg2_2 hq97
      simp only [hne012.1, hne012.2.1, hne012.2.2, ↓reduceIte] at hl1 hl2
      exact ⟨hl1, hl2⟩
    | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega

/-! ## 2. Mid-Placement Transfer into `arCheckMainSpec` & Stepping `arisca_check_bytes` -/

private def zsArMidState (w : BitVec 64) (wc : Nat) (v73 v74 v75 : BitVec 64) : ArCtxState :=
  { zsArInitState w wc with cur_rm := v73, cur_rl := v74, cur_rh := v75 }

private def zsArMidCtxBytes (w : BitVec 64) (wc : Nat) (v73 v74 v75 : BitVec 64) : List UInt8 :=
  Int.toBytes 8 w.toInt ++
  Int.toBytes 8 (BitVec.ofNat 64 wc).toInt ++
  Int.toBytes 8 (776#64 : BitVec 64).toInt ++
  List.replicate 560 0 ++
  Int.toBytes 8 v73.toInt ++
  Int.toBytes 8 v74.toInt ++
  Int.toBytes 8 v75.toInt ++
  List.replicate 168 0

private theorem zsArMidCtxBytes_length (w : BitVec 64) (wc : Nat) (v73 v74 v75 : BitVec 64) :
    (zsArMidCtxBytes w wc v73 v74 v75).length = 776 := by
  unfold zsArMidCtxBytes
  simp only [List.length_append, Int.toBytes_length, List.length_replicate]

private theorem zsArMidState_toBytes (w : BitVec 64) (wc : Nat) (v73 v74 v75 : BitVec 64) :
    (zsArMidState w wc v73 v74 v75).toArCtx.toBytes = zsArMidCtxBytes w wc v73 v74 v75 := by
  have h8 : Int.toBytes 8 (0#64 : BitVec 64).toInt = List.replicate 8 (0 : UInt8) := rfl
  have h4 : Int.toBytes 4 (0#32 : BitVec 32).toInt = List.replicate 4 (0 : UInt8) := rfl
  unfold zsArMidCtxBytes
  simp only [ArCtx.toBytes, ArCtxState.toArCtx, zsArMidState, zsArInitState, zeroArCtxState,
    h8, h4, zs_c0Arr64_zero_bytes, zs_c0Arr32_zero_bytes,
    List.append_assoc, zs_rep_u8_add, zs_rep_u8_add_r]

private theorem zsArMidState_lengths (w : BitVec 64) (wc : Nat) (v73 v74 v75 : BitVec 64) :
    ArCtxLengthsOk (zsArMidState w wc v73 v74 v75) := by
  simp [arCtxLengthsOk_iff, zsArMidState, zsArInitState, zeroArCtxState]

private theorem zs_ar_loadVal_transfer {ρ₁ ρ₂ : Placement} {m₁ m₂ : Mem 64}
    (hm : ZSMemRel ariscaZSCfg ρ₁ ρ₂ m₁ m₂) {q : Nat} (hq : q < 97)
    (hsz2 : 776 ≤ ρ₁.size 2) {v₁ : BitVec 64}
    (hl₁ : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁) :
    ∃ v₂ : BitVec 64, loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
  unfold loadVal at hl₁ ⊢; dsimp only [Ty.bytes, Ty.size] at hl₁ ⊢
  rw [mem_loadInt_def] at hl₁ ⊢
  cases hbs : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) 8 with
  | none => rw [hbs] at hl₁; cases hl₁
  | some bs₁ =>
    have his1 : (m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) 8).isSome := by rw [hbs]; rfl
    have his2 : (m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) 8).isSome := by
      rw [zs_loadBytes_isSome_iff]; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have h1j := zs_loadBytes_isSome_iff.mp his1 j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1j
      exact (hm.mappedEq 2 (by decide) (8 * q + j) (by omega)).mp h1j
    obtain ⟨bs₂, hbs₂⟩ := Option.isSome_iff_exists.mp his2
    rw [hbs₂]; exact ⟨_, rfl⟩

private theorem zs_loadVal_byte_eq {m : Mem 64} {a v : BitVec 64}
    (hl : loadVal m i64 a = some v) (j : Nat) (hj : j < 8) :
    m.get? (a + BitVec.ofNat 64 j) =
      some ((Int.toBytes 8 v.toInt)[j]'(by rw [Int.toBytes_length]; exact hj)) := by
  unfold loadVal at hl; dsimp only [Ty.bytes, Ty.size] at hl
  rw [mem_loadInt_def] at hl
  cases hbs : m.loadBytes a 8 with
  | none => rw [hbs] at hl; cases hl
  | some bs =>
    rw [hbs] at hl; simp only [Option.map_some, Option.bind_some, ofBits, Option.some.injEq] at hl
    obtain ⟨hbl, hget⟩ := zs_loadBytes_eq_some_iff.mp hbs
    have hbs_eq : Int.toBytes 8 v.toInt = bs := by
      rw [← hl, ← Int.toBytes_emod]
      have htake : (BitVec.ofInt 64 (Int.ofBytes bs)).toInt.take (8 * 8) =
          (Int.ofBytes bs).take (8 * 8) := by
        simp only [Int.take, BitVec.toInt_eq_msb_cond]
        have hpos : (0 : Int) < 2 ^ (8 * 8) := by decide
        have hx : ((BitVec.ofInt 64 (Int.ofBytes bs)).toNat : Int) =
            (Int.ofBytes bs) % (2 ^ (8 * 8) : Int) := by
          rw [BitVec.toNat_ofInt]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
        rw [hx]
        cases (BitVec.ofInt 64 (Int.ofBytes bs)).msb
        · simp
        · simp only [↓reduceIte]
          rw [show ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ (8 * 8) by decide,
            Int.sub_emod_right, Int.emod_emod]
      rw [htake, Int.toBytes_emod, ← hbl, Int.toBytes_ofBytes_all]
    have hg := hget j hj
    rw [List.getElem?_eq_getElem (by omega)] at hg
    rw [hg]; congr 1; simp [hbs_eq]

private theorem zs_ar_mid_mem_to_spec {b0 b1 : ByteArray} {workCap : Nat}
    {p0₁ p1₁ p2₁ : BitVec 64} {m₁ : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (h776 : 776 ≤ workCap)
    (hV₁ : ZSValidPlacement ariscaZSCfg (zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap))
    (hm₁ : (bytes p0₁ b0.data.toList ⋆ bytes p1₁ b1.data.toList ⋆
      bytes p2₁ (zsArInitCtxBytes p2₁ workCap ++ List.replicate (workCap - 776) 0)) m₁)
    {ρ : Placement} {m : Mem 64} (hV : ZSValidPlacement ariscaZSCfg ρ)
    (hsz : ∀ r < ariscaZSCfg.numRegions,
      (zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap).size r = ρ.size r)
    (hm : ZSMemRel ariscaZSCfg (zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap) ρ m₁ m) :
    ariscaEnv "ar_check_main" [i64, i64, i64, i64, i64] [.bool]
      (ρ.base 2, ρ.base 0, BitVec.ofNat 64 b0.size, ρ.base 1, BitVec.ofNat 64 b1.size, ()) m
      (fun _ _ => True) (fun _ _ _ _ => False) := by
  let ρ₁ := zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap
  have hsz0 : ρ.size 0 = b0.size := (hsz 0 (by decide)).symm
  have hsz1 : ρ.size 1 = b1.size := (hsz 1 (by decide)).symm
  have hsz2 : ρ.size 2 = 776 := (hsz 2 (by decide)).symm
  have hsz3 : ρ.size 3 = workCap - 776 := (hsz 3 (by decide)).symm
  have hf1_0 : p0₁.toNat + b0.size < 2 ^ 64 := hV₁.fits 0 (by decide)
  have hf1_1 : p1₁.toNat + b1.size < 2 ^ 64 := hV₁.fits 1 (by decide)
  have hf1_2 : p2₁.toNat + 776 < 2 ^ 64 := hV₁.fits 2 (by decide)
  have hf1_3 : (p2₁ + 776#64).toNat + (workCap - 776) < 2 ^ 64 := hV₁.fits 3 (by decide)
  have hf_0 := hV.fits 0 (by decide); have hf_1 := hV.fits 1 (by decide)
  have hf_2 := hV.fits 2 (by decide); have hf_3 := hV.fits 3 (by decide)
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen_w : (zsArInitCtxBytes p2₁ workCap ++ List.replicate (workCap - 776) 0).length =
      workCap := by rw [List.length_append, zsArInitCtxBytes_length, List.length_replicate]; omega
  have hp3_1 : (p2₁ + 776#64).toNat = p2₁.toNat + 776 := by
    rw [BitVec.toNat_add, show (776#64 : BitVec 64).toNat = 776 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨_, hg1_0, hg1_1, hg1_w⟩ := zs_sep3_get?_iff (by omega) (by omega)
    (by rw [hlen_w]; change p2₁.toNat + workCap < 2 ^ 64; omega) hm₁
  have hg1_2 : ∀ i (hi : i < 776), m₁.get? (p2₁ + BitVec.ofNat 64 i) =
      some ((zsArInitCtxBytes p2₁ workCap)[i]'(by rw [zsArInitCtxBytes_length]; exact hi)) :=
        fun i hi => by
    have h := hg1_w i (by rw [hlen_w]; omega)
    rw [List.getElem_append_left (by rw [zsArInitCtxBytes_length]; exact hi)] at h; exact h
  have hg1_3 : ∀ i (hi : i < workCap - 776),
      m₁.get? ((p2₁ + 776#64) + BitVec.ofNat 64 i) = some 0 := fun i hi => by
    rw [show (776#64 : BitVec 64) = BitVec.ofNat 64 776 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := hg1_w (776 + i) (by rw [hlen_w]; omega)
    rw [List.getElem_append_right (by rw [zsArInitCtxBytes_length]; omega),
      List.getElem_replicate] at h; exact h
  have hl0_1 : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * 0)) = some p2₁ := by
    have h := zs_arInitCtx_loadVal hg1_2 (q := 0) (by decide)
    simp only [↓reduceIte] at h; exact h
  have hld_w : loadVal m i64 (ρ.base 2) = some (ρ.base 3 - 776#64) := by
    obtain ⟨v2, hl2⟩ := zs_ar_loadVal_transfer hm (q := 0) (by decide) (Nat.le_refl 776) hl0_1
    have hk0 : zsArCtxDesc.slotKind 0 = .shiftedBase 3 776 := by t_kernel_rfl
    have hr := hm.ptrSlots 2 (by decide) zsArCtxDesc rfl 0 (by rw [hk0]; intro h; cases h)
      p2₁ v2 hl0_1 hl2
    rw [hk0] at hr; rcases hr with ⟨_, _, _, _, rfl⟩
    simpa only [Nat.mul_zero, BitVec.add_zero] using hl2
  let w_m := ρ.base 3 - 776#64
  have hw_m_add : w_m + 776#64 = ρ.base 3 := BitVec.sub_add_cancel (ρ.base 3) 776#64
  have hld_w_pos : 776 < (ρ.base 3).toNat := by
    have hk0 : zsArCtxDesc.slotKind 0 = .shiftedBase 3 776 := by t_kernel_rfl
    have hr := hm.ptrSlots 2 (by decide) zsArCtxDesc rfl 0 (by rw [hk0]; intro h; cases h)
      p2₁ w_m hl0_1 (by simpa only [Nat.mul_zero, BitVec.add_zero] using hld_w)
    rw [hk0] at hr; exact hr.2.2.1
  have hw_m_tn : w_m.toNat = (ρ.base 3).toNat - 776 := by
    dsimp only [w_m]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      rw [show (776#64 : BitVec 64).toNat = 776 from rfl]; omega))]; rfl
  obtain ⟨v73, hl73⟩ := zs_ar_loadVal_transfer hm (q := 73) (by decide) (Nat.le_refl 776)
    (zs_arInitCtx_loadVal hg1_2 (q := 73) (by decide))
  obtain ⟨v74, hl74⟩ := zs_ar_loadVal_transfer hm (q := 74) (by decide) (Nat.le_refl 776)
    (zs_arInitCtx_loadVal hg1_2 (q := 74) (by decide))
  obtain ⟨v75, hl75⟩ := zs_ar_loadVal_transfer hm (q := 75) (by decide) (Nat.le_refl 776)
    (zs_arInitCtx_loadVal hg1_2 (q := 75) (by decide))
  let ctxBs := zsArMidCtxBytes w_m workCap v73 v74 v75
  have hget_2 : ∀ i (hi : i < 776), m.get? (ρ.base 2 + BitVec.ofNat 64 i) =
      some (ctxBs[i]'(by rw [zsArMidCtxBytes_length]; exact hi)) := by
    intro i hi
    have hdiv : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
    have hrem : i % 8 < 8 := Nat.mod_lt i (by decide)
    have hq97 : i / 8 < 97 := by omega
    by_cases hq0 : i / 8 = 0
    · have hi8 : i < 8 := by omega
      have hg := zs_loadVal_byte_eq hld_w i hi8
      rw [hg]; dsimp only [ctxBs, zsArMidCtxBytes]; simp only [List.append_assoc]
      rw [List.getElem_append_left (by rw [Int.toBytes_length]; exact hi8)]
    · by_cases hq73 : i / 8 = 73
      · have hg := zs_loadVal_byte_eq hl73 (i % 8) hrem
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 73 + i % 8 = i by omega] at hg
        rw [hg]; dsimp only [ctxBs, zsArMidCtxBytes]; simp only [List.append_assoc]
        rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_right (by
            simp only [List.length_replicate, Int.toBytes_length]; omega),
          List.getElem_append_left (by
            simp only [List.length_replicate, Int.toBytes_length]; omega)]
        exact congrArg some (zs_getElem_congr (by
          simp only [List.length_replicate, Int.toBytes_length]; omega))
      · by_cases hq74 : i / 8 = 74
        · have hg := zs_loadVal_byte_eq hl74 (i % 8) hrem
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 74 + i % 8 = i by omega] at hg
          rw [hg]; dsimp only [ctxBs, zsArMidCtxBytes]; simp only [List.append_assoc]
          rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
            List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
            List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
            List.getElem_append_right (by
              simp only [List.length_replicate, Int.toBytes_length]; omega),
            List.getElem_append_right (by
              simp only [List.length_replicate, Int.toBytes_length]; omega),
            List.getElem_append_left (by
              simp only [List.length_replicate, Int.toBytes_length]; omega)]
          exact congrArg some (zs_getElem_congr (by
            simp only [List.length_replicate, Int.toBytes_length]; omega))
        · by_cases hq75 : i / 8 = 75
          · have hg := zs_loadVal_byte_eq hl75 (i % 8) hrem
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * 75 + i % 8 = i by omega] at hg
            rw [hg]; dsimp only [ctxBs, zsArMidCtxBytes]; simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
              List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
              List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
              List.getElem_append_right (by
                simp only [List.length_replicate, Int.toBytes_length]; omega),
              List.getElem_append_right (by
                simp only [List.length_replicate, Int.toBytes_length]; omega),
              List.getElem_append_right (by
                simp only [List.length_replicate, Int.toBytes_length]; omega),
              List.getElem_append_left (by
                simp only [List.length_replicate, Int.toBytes_length]; omega)]
            exact congrArg some (zs_getElem_congr (by
              simp only [List.length_replicate, Int.toBytes_length]; omega))
          · have hslot_eq : m.get? (ρ.base 2 + BitVec.ofNat 64 i) =
                m₁.get? (p2₁ + BitVec.ofNat 64 i) := by
              cases hck : zsArCtxDesc.slotKind (i / 8) with
              | scal | shiftedCap _ _ =>
                have hsc : ariscaZSCfg.isScalarByte 2 i = true := by
                  change zsArCtxDesc.isScalarByte i = true
                  unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
                  simp only [show i < zsArCtxDesc.size from hi, ↓reduceIte, hck]
                exact (hm.scalarBytes 2 (by decide) i hi hsc).symm
              | optPtr r' =>
                have hne012 : i / 8 ≠ 0 ∧ i / 8 ≠ 1 ∧ i / 8 ≠ 2 := by
                  refine ⟨hq0, fun h => ?_, fun h => ?_⟩
                  · rw [h, (by t_kernel_rfl : zsArCtxDesc.slotKind 1 = .shiftedCap 3 776)] at hck
                    cases hck
                  · rw [h, (by t_kernel_rfl : zsArCtxDesc.slotKind 2 = .scal)] at hck
                    cases hck
                have hl1 := zs_arInitCtx_loadVal hg1_2 hq97
                simp only [hne012.1, hne012.2.1, hne012.2.2, ↓reduceIte] at hl1
                obtain ⟨v2, hl2⟩ := zs_ar_loadVal_transfer hm hq97 (Nat.le_refl 776) hl1
                have hvr := hm.ptrSlots 2 (by decide) zsArCtxDesc rfl (i / 8)
                  (by rw [hck]; intro h; cases h) 0#64 v2 hl1 hl2
                rw [hck] at hvr
                have hv2_0 : v2 = 0#64 := by
                  rcases hvr with ⟨hr', ⟨_, rfl⟩ | ⟨off, hoff, h0, _⟩⟩
                  · rfl
                  · exfalso; have hn := congrArg BitVec.toNat h0.symm
                    rw [hV₁.add_ofNat_toNat hr' hoff] at hn
                    have hnn := hV₁.nonnull r' hr'
                    have hpos : 0 < ((zsArPlacement p0₁ p1₁ p2₁ b0.size b1.size workCap).base
                        r').toNat :=
                      Nat.pos_of_ne_zero fun hz => hnn (BitVec.eq_of_toNat_eq hz)
                    have h0_tn : (0#64 : BitVec 64).toNat = 0 := rfl
                    rw [h0_tn] at hn; omega
                subst hv2_0
                have hb1 := zs_loadVal_byte_eq hl1 (i % 8) hrem
                have hb2 := zs_loadVal_byte_eq hl2 (i % 8) hrem
                rw [BitVec.add_assoc, ← BitVec.ofNat_add, hdiv] at hb1 hb2
                rw [hb1, hb2]
              | optPtrOff _ =>
                exfalso
                have hall : (List.range 97).all (fun q => q == 73 || q == 74 || q == 75 ||
                    match zsArCtxDesc.slotKind q with | .optPtrOff _ => false | _ => true) = true :=
                      by
                  t_kernel_rfl
                have h1 := List.all_eq_true.mp hall (i / 8) (List.mem_range.mpr hq97)
                simp only [Bool.or_eq_true, beq_iff_eq, hq73, hq74, hq75, false_or, hck] at h1
                cases h1
              | ptr _ _ | shiftedBase _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
                exfalso
                have hall : (List.range 97).all (fun q => q == 0 ||
                    match zsArCtxDesc.slotKind q with
                    | .scal | .shiftedCap _ _ | .optPtr _ | .optPtrOff _ => true
                    | _ => false) = true := by t_kernel_rfl
                have h1 := List.all_eq_true.mp hall (i / 8) (List.mem_range.mpr hq97)
                simp only [Bool.or_eq_true, beq_iff_eq, hq0, false_or, hck] at h1
                cases h1
            rw [hslot_eq, hg1_2 i hi]; apply congrArg some
            dsimp only [ctxBs, zsArMidCtxBytes, zsArInitCtxBytes]
            simp only [List.append_assoc]
            by_cases h16 : i < 16
            · conv => lhs; rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
              conv => rhs; rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
              exact zs_getElem_congr (by simp only [Int.toBytes_length])
            · by_cases h24 : i < 24
              · conv =>
                  lhs
                  rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                    List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                    List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
                conv =>
                  rhs
                  rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                    List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                    List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
                exact zs_getElem_congr (by simp only [Int.toBytes_length])
              · by_cases h584 : i < 584
                · conv =>
                    lhs
                    rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_replicate]
                  conv =>
                    rhs
                    rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_left (by
                        simp only [List.length_replicate, Int.toBytes_length]; omega),
                      List.getElem_replicate]
                · have hge608 : 608 ≤ i := by omega
                  conv =>
                    lhs
                    rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_replicate]
                  conv =>
                    rhs
                    rw [List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
                      List.getElem_append_right (by
                        simp only [List.length_replicate, Int.toBytes_length]; omega),
                      List.getElem_append_right (by
                        simp only [List.length_replicate, Int.toBytes_length]; omega),
                      List.getElem_append_right (by
                        simp only [List.length_replicate, Int.toBytes_length]; omega),
                      List.getElem_append_right (by
                        simp only [List.length_replicate, Int.toBytes_length]; omega),
                      List.getElem_replicate]
  let m0 := b0.data.toList.At (ρ.base 0)
  let m1 := b1.data.toList.At (ρ.base 1)
  let m2 := ctxBs.At (ρ.base 2)
  let m3 := (List.replicate (workCap - 776) 0).At (ρ.base 3)
  have hin : ∀ (r : Nat) (hr : r < 4) (bs : List UInt8) (hl : bs.length = ρ.size r) (a : BitVec 64),
      a ∈ bs.At (ρ.base r) → inRegion ρ r a := fun r _ bs hl a ha => by
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs (ρ.base r) a).mp ha
    exact ⟨i, hl ▸ hi, rfl⟩
  have hdj_pair : ∀ (r₁ r₂ : Nat) (hr₁ : r₁ < 4) (hr₂ : r₂ < 4) (hne : r₁ ≠ r₂)
      (bs₁ bs₂ : List UInt8) (hl₁ : bs₁.length = ρ.size r₁) (hl₂ : bs₂.length = ρ.size r₂),
      (bs₁.At (ρ.base r₁)).inter (bs₂.At (ρ.base r₂)) = ∅ := by
    intro r₁ r₂ hr₁ hr₂ hne bs₁ bs₂ hl₁ hl₂
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
    exact hV.disjoint r₁ hr₁ r₂ hr₂ hne p (hin r₁ hr₁ bs₁ hl₁ p hp.1) (hin r₂ hr₂ bs₂ hl₂ p hp.2)
  have hu_all : m = ((m2.union m3).union (m0.union m1)) := by
    apply ExtHashMap.ext_getElem?; intro p
    rw [← ExtHashMap.get?_eq_getElem?]
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases hmp : (m.get? p).isSome = true
    · obtain ⟨r, hr, o, ho, rfl⟩ := hm.dom₂ p hmp
      have hnone_other : ∀ (r' : Nat) (hr' : r' < 4) (hne : r ≠ r') (bs : List UInt8)
          (hl : bs.length = ρ.size r'), (bs.At (ρ.base r'))[ρ.base r + BitVec.ofNat 64 o]? = none :=
            by
        intro r' hr' hne bs hl; apply ExtHashMap.getElem?_eq_none; intro hmem
        exact hV.disjoint r hr r' hr' hne _ ⟨o, ho, rfl⟩ (hin r' hr' bs hl _ hmem)
      dsimp only [m0, m1, m2, m3]
      match r with
      | 0 =>
        rw [hnone_other 1 (by decide) (by decide) _ (by omega),
          Option.none_or, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx _ _ o (by omega) (by omega), List.getElem?_eq_getElem (by omega),
          Option.some_or, ← hm.scalarBytes 0 (by decide) o (by change o < b0.size; omega) rfl]
        change m₁.get? (p0₁ + BitVec.ofNat 64 o) = _
        rw [hg1_0 o (by omega)]
      | 1 =>
        rw [← ExtHashMap.get?_eq_getElem?,
          get?_At_idx _ _ o (by omega) (by omega), List.getElem?_eq_getElem (by omega),
          Option.some_or, Option.some_or,
          ← hm.scalarBytes 1 (by decide) o (by change o < b1.size; omega) rfl]
        change m₁.get? (p1₁ + BitVec.ofNat 64 o) = _
        rw [hg1_1 o (by omega)]
      | 2 =>
        rw [hnone_other 1 (by decide) (by decide) _ (by omega),
          hnone_other 0 (by decide) (by decide) _ (by omega),
          hnone_other 3 (by decide) (by decide) _ (by rw [List.length_replicate, hsz3]),
          Option.none_or, Option.none_or, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx _ _ o (by omega) (by rw [zsArMidCtxBytes_length]; omega),
          List.getElem?_eq_getElem (by rw [zsArMidCtxBytes_length]; omega), hget_2 o (by omega)]
      | 3 =>
        rw [hnone_other 1 (by decide) (by decide) _ (by omega),
          hnone_other 0 (by decide) (by decide) _ (by omega),
          Option.none_or, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
          get?_At_idx _ _ o (by omega) (by rw [List.length_replicate]; omega),
          List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
          List.getElem_replicate, Option.some_or,
          ← hm.scalarBytes 3 (by decide) o (by change o < workCap - 776; omega) rfl]
        change m₁.get? ((p2₁ + 776#64) + BitVec.ofNat 64 o) = _
        rw [hg1_3 o (by omega)]
      | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega
    · have hm_none : m.get? p = none := by
        cases h : m.get? p with | none => rfl | some _ => rw [h] at hmp; exact False.elim (hmp rfl)
      rw [hm_none]; dsimp only [m0, m1, m2, m3]
      have hnot_in : ∀ (r : Nat) (hr : r < 4) (bs : List UInt8) (hl : bs.length = ρ.size r),
          (bs.At (ρ.base r))[p]? = none := by
        intro r hr bs hl; apply ExtHashMap.getElem?_eq_none; intro hmem
        obtain ⟨o, ho, rfl⟩ := hin r hr bs hl p hmem
        have h1sm : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = true := by
          match r with
          | 0 =>
            change (m₁.get? (p0₁ + BitVec.ofNat 64 o)).isSome = true; rw [hg1_0 o (by omega)]; rfl
          | 1 =>
            change (m₁.get? (p1₁ + BitVec.ofNat 64 o)).isSome = true; rw [hg1_1 o (by omega)]; rfl
          | 2 =>
            change (m₁.get? (p2₁ + BitVec.ofNat 64 o)).isSome = true; rw [hg1_2 o (by omega)]; rfl
          | 3 =>
            change (m₁.get? ((p2₁ + 776#64) + BitVec.ofNat 64 o)).isSome = true
            rw [hg1_3 o (by omega)]; rfl
        have h2sm := (hm.mappedEq r hr o (by rw [hsz r hr]; exact ho)).mp h1sm
        rw [hm_none] at h2sm; cases h2sm
      rw [hnot_in 2 (by decide) ctxBs (by rw [zsArMidCtxBytes_length, hsz2]),
        hnot_in 3 (by decide) _ (by rw [List.length_replicate, hsz3]),
        hnot_in 0 (by decide) _ (by omega), hnot_in 1 (by decide) _ (by omega)]
      rfl
  have hm_sep4 : (bytes (ρ.base 2) ctxBs ⋆ bytes (ρ.base 3) (List.replicate (workCap - 776) 0) ⋆
      bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList) m := by
    have hdj23 : m2.inter m3 = ∅ := hdj_pair 2 3 (by decide) (by decide) (by decide) _ _
      (by rw [zsArMidCtxBytes_length, hsz2]) (by rw [List.length_replicate, hsz3])
    have hdj01 : m0.inter m1 = ∅ := hdj_pair 0 1 (by decide) (by decide) (by decide) _ _
      (by omega) (by omega)
    have hdj23_01 : (m2.union m3).inter (m0.union m1) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
        ExtHashMap.mem_union_iff, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      rcases hp with ⟨h2 | h3, h0 | h1⟩
      · exact hV.disjoint 2 (by decide) 0 (by decide) (by decide) p
          (hin 2 (by decide) _ (by rw [zsArMidCtxBytes_length,
            hsz2]) p h2) (hin 0 (by decide) _ (by omega) p h0)
      · exact hV.disjoint 2 (by decide) 1 (by decide) (by decide) p
          (hin 2 (by decide) _ (by rw [zsArMidCtxBytes_length,
            hsz2]) p h2) (hin 1 (by decide) _ (by omega) p h1)
      · exact hV.disjoint 3 (by decide) 0 (by decide) (by decide) p
          (hin 3 (by decide) _ (by rw [List.length_replicate,
            hsz3]) p h3) (hin 0 (by decide) _ (by omega) p h0)
      · exact hV.disjoint 3 (by decide) 1 (by decide) (by decide) p
          (hin 3 (by decide) _ (by rw [List.length_replicate,
            hsz3]) p h3) (hin 1 (by decide) _ (by omega) p h1)
    have h1 : ((bytes (ρ.base 2) ctxBs ⋆ bytes (ρ.base 3) (List.replicate (workCap - 776) 0)) ⋆
        (bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList)) m :=
      sep_iff.mpr ⟨m2.union m3, m0.union m1, hu_all.symm, hdj23_01,
        sep_iff.mpr ⟨m2, m3, rfl, hdj23, rfl, rfl⟩,
        sep_iff.mpr ⟨m0, m1, rfl, hdj01, rfl, rfl⟩⟩
    fperm h1
  have hMain : ∀ xs m Q X, arCheckMainSpec xs m Q X →
      ariscaEnv "ar_check_main" [i64, i64, i64, i64, i64] [.bool] xs m Q X :=
    ariscaEnv_row_at 43
      ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainSpec, true⟩
      (by rfl) (by intro _ _ _ _ h; exact h)
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  rw [hsz0] at hf_0; rw [hsz1] at hf_1; rw [hsz2] at hf_2; rw [hsz3] at hf_3
  refine hMain _ _ _ _ ⟨zsArMidState w_m workCap v73 v74 v75, b0.data.toList, b1.data.toList, emp,
    by dsimp only [zsArMidState, zsArInitState]; omega, rfl,
    by dsimp only [zsArMidState, zsArInitState]
       rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h776,
    by dsimp only [zsArMidState, zsArInitState]
       rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen0],
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen1],
    by rw [hlen1]; omega,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ _ _ _ => trivial⟩
  have hctx : (arCtxMem (ρ.base 2) (zsArMidState w_m workCap v73 v74 v75) ⋆
      (bytes (ρ.base 3) (List.replicate (workCap - 776) 0) ⋆
        bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList)) m := by
    have h0 : (bytes (ρ.base 2) (zsArMidState w_m workCap v73 v74 v75).toArCtx.toBytes ⋆
        (bytes (ρ.base 3) (List.replicate (workCap - 776) 0) ⋆
          bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList)) m := by
      rw [zsArMidState_toBytes]; fperm hm_sep4
    exact bytes_to_arCtxMem_of_eq h0 rfl (zsArMidState_lengths w_m workCap v73 v74 v75)
  have hreg : (arCtxMem (ρ.base 2) (zsArMidState w_m workCap v73 v74 v75) ⋆
      region (w_m + 776#64) ((BitVec.ofNat 64 workCap).toNat - 776) ⋆
      bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList ⋆ emp) m := by
    rw [hw_m_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : workCap < 2 ^ 64), sep_emp]
    have h1 : (bytes (ρ.base 3) (List.replicate (workCap - 776) 0) ⋆
        (arCtxMem (ρ.base 2) (zsArMidState w_m workCap v73 v74 v75) ⋆
          bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList)) m := by fperm hctx
    have h2 := sep_mono (P' := region (ρ.base 3) (workCap - 776))
      (fun _ h => ⟨List.replicate (workCap - 776) 0, List.length_replicate, h.symm⟩) h1
    fperm h2
  exact hreg

private theorem zs_envTerminates_arisca : EnvTerminates ariscaModule (runEnv ariscaModule) :=
  fun _ _ _ _ _ _ _ ⟨fnBody, fuel, res, hl, hr, hn, ho⟩ => ⟨fnBody, hl, fuel, res, hr, hn, ho⟩

private theorem zs_arisca_check_bytes_of_wp {args : Tup Val qbe3Sig} {m : Mem 64}
    {rOut : BitVec 64}
    (hwp : Func.wp (runEnv ariscaModule) arisca_check_bytes_body args m
      (fun r _ => r = (rOut, ())) (fun _ _ _ _ => False)) :
    ∃ fuel m', interpFn ariscaModule fuel
      ⟨"arisca_check_bytes", qbe3Sig, [i64], arisca_check_bytes_body⟩ args m =
        .ok (rOut, ()) m' := by
  have hren := Func.renorm_spec (ariscaModule_ok.wf_mem ariscaCheckBytesFn_mem_unit) hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨f, res, hrun, hne, hok⟩ :=
    wp_terminates_flat zs_envTerminates_arisca (fun r _ => r = (rOut, ())) (fun _ _ _ _ => False)
      (reifyFunc arisca_check_bytes_body) (by t_kernel_rfl) [] [] (pushTup args []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit _ _ _ => exact False.elim hok
  | ok r m' => subst hok; exact ⟨f, m', hrun⟩

private theorem zs_arisca_lt776 {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray} {workCap : Nat}
    {m : Mem 64}
    (hal2 : p2.toNat % 8 = 0) (hlt : workCap < 776) :
    ∃ fuel m', interpFn ariscaModule fuel
      ⟨"arisca_check_bytes", qbe3Sig, [i64], arisca_check_bytes_body⟩
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m = .ok (0#64, ()) m' := by
  refine zs_arisca_check_bytes_of_wp ?_
  have hpad : ((8 - (p2 &&& 7)) &&& 7 : BitVec 64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h7 : (p2 &&& 7).toNat = p2.toNat % 8 := by
      rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (8 : BitVec 64).toNat = 8 from rfl, h7, hal2]; omega)),
      show (8 : BitVec 64).toNat = 8 from rfl, h7, hal2]
    rfl
  have hult : (BitVec.ofNat 64 workCap).ult (0#64 + 776) = true := by
    simp only [BitVec.zero_add, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      show (776 : BitVec 64).toNat = 776 from rfl, Nat.mod_eq_of_lt (by omega : workCap < 2 ^ 64)]
    exact hlt
  simp only [Func.wp, arisca_check_bytes_body, wp_let_cmp_eq, wp_let_sub_eq, wp_let_add_eq,
    wp_let_and_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
    CmpOp.evalBits, liftCmp, lift2, cast_eq]
  refine ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ =>
    ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => ?_⟩⟩⟩⟩⟩⟩
  rw [hpad, hult]
  exact ⟨fun _ => rfl, fun h => by cases h⟩

private theorem zs_arisca_ge776 {p0 p1 p2 : BitVec 64} {b0 b1 : ByteArray} {workCap : Nat}
    {m m_init : Mem 64} {ok : Bool}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) (h776 : 776 ≤ workCap)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw0 : p0.toNat + b0.size < 2 ^ 64) (hnw1 : p1.toNat + b1.size < 2 ^ 64)
    (hnw2 : p2.toNat + workCap < 2 ^ 64)
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray workCap).data.toList) m)
    (hm_init : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zsArInitCtxBytes p2 workCap ++ List.replicate (workCap - 776) 0)) m_init)
    (hcall : ∃ f_m m', interpFn ariscaModule f_m
      ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], ar_check_main_body⟩
      (p2, p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size, ()) m_init =
        .ok (ok, ()) m') :
    ∃ fuel m', interpFn ariscaModule fuel
      ⟨"arisca_check_bytes", qbe3Sig, [i64], arisca_check_bytes_body⟩
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m =
        .ok (if ok then 20#64 else 0#64, ()) m' := by
  have hqbe : qbe3MaxBytes = 2 ^ 36 := rfl
  refine zs_arisca_check_bytes_of_wp ?_
  have hpad : ((8 - (p2 &&& 7)) &&& 7 : BitVec 64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have h7 : (p2 &&& 7).toNat = p2.toNat % 8 := by
      rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (8 : BitVec 64).toNat = 8 from rfl, h7, hal2]; omega)),
      show (8 : BitVec 64).toNat = 8 from rfl, h7, hal2]
    rfl
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen_z : (zeroByteArray workCap).data.toList.length = workCap := by
    rw [zeroByteArray_data_toList, List.length_replicate]
  have hlen_i : (zsArInitCtxBytes p2 workCap ++ List.replicate (workCap - 776) 0).length =
      workCap := by
    rw [List.length_append, zsArInitCtxBytes_length, List.length_replicate]; omega
  obtain ⟨hdom_m, hgm0, hgm1, hgm2⟩ := zs_sep3_get?_iff (by omega) (by omega) (by omega) hm
  obtain ⟨hdom_i, hgi0, hgi1, hgi2⟩ := zs_sep3_get?_iff (by omega) (by omega) (by omega) hm_init
  have hgm_zero : ∀ i (hi : i < workCap), m.get? (p2 + BitVec.ofNat 64 i) = some 0 := fun i hi => by
    have h := hgm2 i (by rw [hlen_z]; exact hi)
    rw [h]; congr 1
    have hrep := zeroByteArray_data_toList workCap
    have : ((zeroByteArray workCap).data.toList)[i]'(by rw [hlen_z]; exact hi) =
        (List.replicate workCap (0 : UInt8))[i]'(by rw [List.length_replicate]; exact hi) := by
      simp only [hrep]
    rw [this, List.getElem_replicate]
  have hstOk_of_get : ∀ {mA : Mem 64} {a : BitVec 64},
      (∀ j < 8, (mA.get? (a + BitVec.ofNat 64 j)).isSome = true) → storeOk mA i64 a := by
    intro mA a hall
    have his : (mA.loadBytes a 8).isSome := zs_loadBytes_isSome_iff.mpr hall
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp his
    exact ⟨Int.ofBytes bs, by dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs]; rfl⟩
  let m_s1 := storeMem m i64 p2 p2
  let m_s2 := storeMem m_s1 i64 (p2 + 8#64) (BitVec.ofNat 64 workCap)
  let m_s3 := storeMem m_s2 i64 (p2 + 16#64) 776#64
  have hst_pres : ∀ {mA : Mem 64} {a v q : BitVec 64},
      (mA.get? q).isSome = true → ((storeMem mA i64 a v).get? q).isSome = true := by
    intro mA a v q hq
    rw [zs_storeMem_get? (by decide)]
    dsimp only [Ty.bytes, Ty.size, toBits]
    cases h : (Int.toBytes 8 (BitVec.setWidth (8 * 8) v).toInt)[(q - a).toNat]? with
    | none => rw [Option.none_or]; exact hq
    | some _ => rfl
  have hm_store3 : storeOk m i64 p2 ∧ storeOk m_s1 i64 (p2 + 8#64) ∧
      storeOk m_s2 i64 (p2 + 16#64) ∧ m_s3 = m_init := by
    have hs1 : storeOk m i64 p2 := hstOk_of_get fun j hj => by
      rw [hgm_zero j (by omega)]; rfl
    have hs2 : storeOk m_s1 i64 (p2 + 8#64) := hstOk_of_get fun j hj => hst_pres (by
      rw [show (8#64 : BitVec 64) =
        BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        hgm_zero (8 + j) (by omega)]; rfl)
    have hs3 : storeOk m_s2 i64 (p2 + 16#64) := hstOk_of_get fun j hj => hst_pres (hst_pres (by
      rw [show (16#64 : BitVec 64) =
        BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        hgm_zero (16 + j) (by omega)]; rfl))
    refine ⟨hs1, hs2, hs3, ?_⟩
    apply ExtHashMap.ext_getElem?; intro q
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
    have hsub_off : ∀ (k : Nat) (hk : k < 24) (off : Nat) (hoff : off ≤ 16),
        ((p2 + BitVec.ofNat 64 k) - (p2 + BitVec.ofNat 64 off)).toNat =
          if off ≤ k then k - off else 2 ^ 64 - (off - k) := by
      intro k hk off hoff
      have h1 : (p2 + BitVec.ofNat 64 k) - (p2 + BitVec.ofNat 64 off) =
          BitVec.ofNat 64 k - BitVec.ofNat 64 off := by bv_omega
      rw [h1]
      split
      · next hle =>
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; exact hle)),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      · next hgt =>
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hq_not24 : ∀ (off : Nat) (hoff : off ≤ 16),
        (∀ i < 24, q ≠ p2 + BitVec.ofNat 64 i) →
        8 ≤ (q - (p2 + BitVec.ofNat 64 off)).toNat := by
      intro off hoff hne
      by_cases hlt8 : (q - (p2 + BitVec.ofNat 64 off)).toNat < 8
      · exfalso; apply hne (off + (q - (p2 + BitVec.ofNat 64 off)).toNat) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        have heq : BitVec.ofNat 64 (q - (p2 + BitVec.ofNat 64 off)).toNat =
            q - (p2 + BitVec.ofNat 64 off) := BitVec.eq_of_toNat_eq (by simp)
        rw [heq]; bv_omega
      · omega
    dsimp only [m_s3, m_s2, m_s1]
    rw [zs_storeMem_get? (by decide), zs_storeMem_get? (by decide), zs_storeMem_get? (by decide)]
    dsimp only [Ty.bytes, Ty.size, toBits, BitVec.setWidth_eq]
    by_cases h24 : ∃ k < 24, q = p2 + BitVec.ofNat 64 k
    · obtain ⟨k, hk, rfl⟩ := h24
      rw [hgi2 k (by rw [hlen_i]; omega),
        List.getElem_append_left (by rw [zsArInitCtxBytes_length]; omega)]
      unfold zsArInitCtxBytes; simp only [List.append_assoc]
      have h16 := hsub_off k hk 16 (by decide)
      have h8 := hsub_off k hk 8 (by decide)
      have h0 := hsub_off k hk 0 (by decide)
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
      by_cases hk16 : 16 ≤ k
      · simp only [hk16, ↓reduceIte] at h16
        rw [h16, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega), Option.some_or,
          List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
          List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
        exact congrArg some (zs_getElem_congr (by simp only [Int.toBytes_length]; omega))
      · by_cases hk8 : 8 ≤ k
        · simp only [hk16, ↓reduceIte] at h16; simp only [hk8, ↓reduceIte] at h8
          rw [h16, List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or,
            h8, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega), Option.some_or,
            List.getElem_append_right (by simp only [Int.toBytes_length]; omega),
            List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
          exact congrArg some (zs_getElem_congr (by simp only [Int.toBytes_length]))
        · simp only [hk16, ↓reduceIte] at h16; simp only [hk8, ↓reduceIte] at h8
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
          rw [h16, List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or,
            h8, List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or,
            show (p2 + BitVec.ofNat 64 k) - p2 =
              (p2 + BitVec.ofNat 64 k) - (p2 + BitVec.ofNat 64 0) from by simp,
            h0, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; omega), Option.some_or,
            List.getElem_append_left (by simp only [Int.toBytes_length]; omega)]
          rfl
    · have hne24 : ∀ i < 24, q ≠ p2 + BitVec.ofNat 64 i := fun i hi heq => h24 ⟨i, hi, heq⟩
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact hq_not24 16 (by decide) hne24),
        Option.none_or,
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact hq_not24 8 (by decide) hne24),
        Option.none_or,
        show q - p2 = q - (p2 + BitVec.ofNat 64 0) from by simp,
        List.getElem?_eq_none (by rw [Int.toBytes_length]; exact hq_not24 0 (by decide) hne24),
        Option.none_or]
      by_cases hm_q : (m.get? q).isSome = true
      · rcases hdom_m q hm_q with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
        · rw [hgm0 i hi, hgi0 i hi]
        · rw [hgm1 i hi, hgi1 i hi]
        · have hi_ge24 : 24 ≤ i := by
            by_cases h : i < 24; · exact absurd rfl (hne24 i h)
            · omega
          rw [hgm_zero i (by rw [hlen_z] at hi; exact hi),
            hgi2 i (by rw [hlen_i, hlen_z] at *; exact hi)]
          by_cases hi776 : i < 776
          · rw [List.getElem_append_left (by rw [zsArInitCtxBytes_length]; exact hi776)]
            unfold zsArInitCtxBytes
            rw [List.getElem_append_right (by
                simp only [List.length_append, Int.toBytes_length]; omega),
              List.getElem_replicate]
          · rw [List.getElem_append_right (by rw [zsArInitCtxBytes_length]; omega),
              List.getElem_replicate]
      · have hmn : m.get? q = none := by
          cases h : m.get? q with
          | none => rfl
          | some _ => rw [h] at hm_q; exact False.elim (hm_q rfl)
        have hin : m_init.get? q = none := by
          cases h : m_init.get? q with
          | none => rfl
          | some _ =>
            exfalso
            rcases hdom_i q (by rw [h]; rfl) with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
            · rw [hgm0 i hi] at hmn; cases hmn
            · rw [hgm1 i hi] at hmn; cases hmn
            · rw [hgm2 i (by rw [hlen_i] at hi; rw [hlen_z]; exact hi)] at hmn; cases hmn
        rw [hmn, hin]
  have hfit_ult : ∀ (x : BitVec 64) (n : Nat), x.toNat + n < 2 ^ 64 →
      ((18446744073709551615 : BitVec 64) - x).ult (BitVec.ofNat 64 n) = false := fun x n hlt => by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    have hx := x.isLt
    have hsub : ((18446744073709551615 : BitVec 64) - x).toNat = 2 ^ 64 - 1 - x.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]; omega)),
        show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
    rw [hsub]; omega
  have hult776 : (BitVec.ofNat 64 workCap).ult (0#64 + 776) = false := by
    simp only [BitVec.zero_add, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
      show (776 : BitVec 64).toNat = 776 from rfl, Nat.mod_eq_of_lt (by omega : workCap < 2 ^ 64)]
    omega
  simp only [Func.wp, arisca_check_bytes_body, wp_let_cmp_eq, wp_let_sub_eq, wp_let_add_eq,
    wp_let_and_eq, wp_jnz, wp_ret, vals_nil, vals_cons, Arg.val_var, Arg.val_imm,
    CmpOp.evalBits, liftCmp, lift2, cast_eq,
    hfit_ult p0 b0.size hnw0, hfit_ult p1 b1.size hnw1, hfit_ult p2 workCap hnw2,
    hpad, hult776, Bool.false_eq_true, false_implies, true_implies, true_and,
    BitVec.add_zero, BitVec.sub_zero]
  refine ⟨fun h => absurd (of_decide_eq_true h) hp0, fun _ =>
    ⟨fun h => absurd (of_decide_eq_true h) hp1, fun _ =>
      ⟨fun h => absurd (of_decide_eq_true h) hp2, fun _ => ?_⟩⟩⟩
  dsimp only [wp]
  intro ⟨J, ⟨⟩⟩ ⟨hJ, _⟩
  have hloop : ∀ (rem : Nat) (zi : BitVec 64), zi.toNat ≤ 776 → rem = 776 - zi.toNat →
      J (zi, ()) m := by
    intro rem
    induction rem with
    | zero =>
      intro zi hle hrem
      have hzi_eq : zi.toNat = 776 := by omega
      have hult_f : zi.ult 776 = false := by
        simp only [BitVec.ult, decide_eq_false_iff_not, show (776 : BitVec 64).toNat = 776 from rfl]
        omega
      apply hJ (zi, ()) m
      simp only [wp_let_cmp_eq, wp_let_add_eq, wp_jnz, wp_store,
        Arg.val_var, Arg.val_imm, CmpOp.evalBits, liftCmp, lift2, cast_eq,
        hult_f, Bool.false_eq_true, false_implies, true_implies, true_and]
      refine ⟨hm_store3.1, hm_store3.2.1, hm_store3.2.2.1, ?_⟩
      have hm_s3_eq : storeMem (storeMem (storeMem m i64 p2 p2) i64 (p2 + 8)
          (BitVec.ofNat 64 workCap)) i64 (p2 + 16) 776 = m_init := hm_store3.2.2.2
      rw [hm_s3_eq]
      dsimp only [wp, vals, Arg.val]
      obtain ⟨f_m, m_post, hr_m⟩ := hcall
      have hmem_main :
          (⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], ar_check_main_body⟩ : Fn) ∈
            ariscaModule.fns :=
        List.mem_append_right _ (List.mem_of_getElem? (i := 12) rfl)
      have hlk := lookupFn_of_mem ariscaModule_ok.nodup hmem_main
      refine ⟨fun r _ => r = (ok, ()), fun _ _ _ _ => False,
        ⟨ar_check_main_body, f_m, .ok (ok, ()) m_post, hlk, hr_m, (by intro h; cases h), rfl⟩,
        fun r _ hr => ?_, fun _ _ _ _ hx => hx⟩
      subst hr
      cases ok <;> simp
    | succ r ih =>
      intro zi hle hrem
      have hlt : zi.toNat < 776 := by omega
      have hult_t : zi.ult 776 = true := by
        simp only [BitVec.ult, decide_eq_true_eq, show (776 : BitVec 64).toNat = 776 from rfl]
        exact hlt
      have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hst_noop : storeOk m i8 (p2 + zi) ∧ storeMem m i8 (p2 + zi) 0#8 = m := by
        have hidx : (p2 + zi) = p2 + BitVec.ofNat 64 zi.toNat := by
          congr 1; exact (BitVec.eq_of_toNat_eq (by simp)).symm
        rw [hidx]
        have hget0 : m.get? (p2 + BitVec.ofNat 64 zi.toNat) = some 0 := hgm_zero zi.toNat (by omega)
        refine ⟨?_, ?_⟩
        · refine ⟨0, ?_⟩
          dsimp only [Ty.bytes, Ty.size]
          rw [mem_loadInt_def, mem_loadBytes_def]
          simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
            List.mapM_cons, List.mapM_nil, id_eq, BitVec.add_zero, hget0,
            Option.pure_def, Option.bind_eq_bind, Option.bind_some]
          rfl
        · apply ExtHashMap.ext_getElem?; intro q
          rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
            zs_storeMem_get? (by decide)]
          dsimp only [Ty.bytes, Ty.size, toBits, BitVec.setWidth_eq]
          by_cases hq : q = p2 + BitVec.ofNat 64 zi.toNat
          · subst hq; rw [BitVec.sub_self, hget0]; rfl
          · have hne : (q - (p2 + BitVec.ofNat 64 zi.toNat)).toNat ≠ 0 := fun hz =>
              hq (by have h0 : q - (p2 + BitVec.ofNat 64 zi.toNat) = 0#64 :=
                        BitVec.eq_of_toNat_eq hz
                     bv_omega)
            have hgt : 1 ≤ (q - (p2 + BitVec.ofNat 64 zi.toNat)).toNat := by omega
            rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; exact hgt), Option.none_or]
      apply hJ (zi, ()) m
      simp only [wp_let_cmp_eq, wp_let_add_eq, wp_let_trunc_eq, wp_jnz, wp_store,
        wp_jump, vals_nil, vals_cons, Arg.val_var, Arg.val_imm, CmpOp.evalBits, liftCmp,
        lift2, cast_eq, hult_t, Bool.true_eq_false, false_implies, true_implies, and_true]
      refine ⟨hst_noop.1, ?_⟩
      rw [show BitVec.setWidth 8 (0 : BitVec 32) = 0#8 from rfl, hst_noop.2]
      exact ih (zi + 1#64) (by omega) (by omega)
  exact hloop 776 0#64 (by decide) rfl

public section

/-- **Binary #4 (`ariscaVerifiedBin`):** Universal zero-slack 8B-aligned
`NativeBinAlignedSlabIndep` for `ariscaUnit` (`arisca_check_bytes`, 45 functions)! -/
theorem arisca_universal_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton ariscaVerifiedBin.unit.mod ariscaVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep ariscaVerifiedBin b0 b1 workCap rc := by
  obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn ariscaCheckBytesFn_mem_unit hwp
  refine nativeBinAlignedSlabIndep_of_interp_reloc ariscaCheckBytesFn_mem_unit hwp ?_
  intro p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm fuel₁ rc m₁' hrun₁
  simp only [qbe3Args, zeroByteArray_size] at hrun₁
  have hV3_1 := zsValidPlacement_qbe3 hfit
  have hV3_2 := zsValidPlacement_custom3 hfit hp0 hp1 hp2 hal2 hnw hm
  have hm1_sep := zs_qbe3InitMem_sep hfit
  by_cases hlt : workCap < 776
  · obtain ⟨f1, m1_0, hr1_0⟩ := zs_arisca_lt776
      (hV3_1.aligned 2 (by decide) rfl) hlt (m := qbe3InitMem b0 b1 (zeroByteArray workCap))
    obtain ⟨f2, m2_0, hr2_0⟩ := zs_arisca_lt776 hal2 hlt (m := m)
    have hrc0 : rc = 0#64 := congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1_0).1
    subst hrc0; exact ⟨f2, m2_0, hr2_0⟩
  · have h776 : 776 ≤ workCap := by omega
    have hV₁ := zsValidPlacement_arisca hV3_1 h776
    have hV₂ := zsValidPlacement_arisca hV3_2 h776
    let ρ₁ := zsArPlacement qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) b0.size b1.size workCap
    let ρ₂ := zsArPlacement p0 p1 p2 b0.size b1.size workCap
    have hvp : ZSValidPair ariscaZSCfg ρ₁ ρ₂ := ⟨hV₁, hV₂, fun r hr => by
      match r with
      | 0 | 1 | 2 | 3 => rfl
      | n + 4 => simp [ariscaZSCfg, ZSCfg.numRegions] at hr; omega⟩
    let mk_init_mem : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 := fun q0 q1 q2 =>
      ((b0.data.toList.At q0).union (b1.data.toList.At q1)).union
        ((zsArInitCtxBytes q2 workCap ++ List.replicate (workCap - 776) 0).At q2)
    have hmk_sep : ∀ (q0 q1 q2 : BitVec 64),
        ZSValidPlacement zsScalar3Cfg (zsCustom3Placement q0 q1 q2 b0.size b1.size workCap) →
        (bytes q0 b0.data.toList ⋆ bytes q1 b1.data.toList ⋆
          bytes q2 (zsArInitCtxBytes q2 workCap ++ List.replicate (workCap - 776) 0))
          (mk_init_mem q0 q1 q2) := by
      intro q0 q1 q2 hV3
      have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
      have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
      have hlen2 : (zsArInitCtxBytes q2 workCap ++ List.replicate (workCap - 776) 0).length =
          workCap := by
        rw [List.length_append, zsArInitCtxBytes_length, List.length_replicate]; omega
      have hdj : ∀ {r₁ r₂ : Nat} (hr₁ : r₁ < 3) (hr₂ : r₂ < 3) (hne : r₁ ≠ r₂)
          {a b : BitVec 64} {l₁ l₂ : List UInt8},
          a = (zsCustom3Placement q0 q1 q2 b0.size b1.size workCap).base r₁ →
          b = (zsCustom3Placement q0 q1 q2 b0.size b1.size workCap).base r₂ →
          l₁.length = (zsCustom3Placement q0 q1 q2 b0.size b1.size workCap).size r₁ →
          l₂.length = (zsCustom3Placement q0 q1 q2 b0.size b1.size workCap).size r₂ →
          (l₁.At a).inter (l₂.At b) = ∅ := by
        intro r₁ r₂ hr₁ hr₂ hne a b l₁ l₂ ha hb hl₁ hl₂
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro x hx
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hx
        obtain ⟨⟨i, hi, hxi⟩, ⟨j, hj, hxj⟩⟩ := hx
        exact hV3.disjoint r₁ hr₁ r₂ hr₂ hne x ⟨i, hl₁ ▸ hi, ha ▸ hxi⟩ ⟨j, hl₂ ▸ hj, hb ▸ hxj⟩
      have hd01 := hdj (r₁ := 0) (r₂ := 1) (by decide) (by decide) (by decide) rfl rfl hlen0 hlen1
      have hd02 := hdj (r₁ := 0) (r₂ := 2) (by decide) (by decide) (by decide) rfl rfl hlen0 hlen2
      have hd12 := hdj (r₁ := 1) (r₂ := 2) (by decide) (by decide) (by decide) rfl rfl hlen1 hlen2
      have hd01_2 : ((b0.data.toList.At q0).union (b1.data.toList.At q1)).inter
          ((zsArInitCtxBytes q2 workCap ++ List.replicate (workCap - 776) 0).At q2) = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro x hx
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
          ExtHashMap.mem_union_iff] at hx
        rcases hx with ⟨h0 | h1, h2⟩
        · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hd02 x
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, h2⟩)
        · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hd12 x
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩)
      exact sep_iff.mpr ⟨_, _, rfl, hd01_2, sep_iff.mpr ⟨_, _, rfl, hd01, rfl, rfl⟩, rfl⟩
    let m_init₁ := mk_init_mem qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1)
    let m_init₂ := mk_init_mem p0 p1 p2
    have hm_init₁ := hmk_sep qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) hV3_1
    have hm_init₂ := hmk_sep p0 p1 p2 hV3_2
    obtain ⟨hm_rel, hInitOpt⟩ := zs_ar_init_memRel hfit h776 hV₁ hV₂ hm_init₁ hm_init₂
    have hmem_main :
        (⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], ar_check_main_body⟩ : Fn) ∈
          ariscaModule.fns :=
      List.mem_append_right _ (List.mem_of_getElem? (i := 12) rfl)
    have hspec1 := zs_ar_mid_mem_to_spec hfit h776 hV₁ hm_init₁ hV₁ (fun _ _ => rfl)
      (zs_ar_init_memRel hfit h776 hV₁ hV₁ hm_init₁ hm_init₁).1
    have hwp1 := ariscaModule_ok.ofModule.wp_mem hmem_main
      ⟨List.mem_append_left _ (List.mem_map_of_mem hmem_main), hspec1⟩
    haveI : ModuleNoStackAlloc ariscaModule := ⟨by t_kernel_rfl⟩
    obtain ⟨f_m, ⟨ok, ⟨⟩⟩, m_m1', hr_m1, _⟩ :=
      interpFn_terminates_of_wp ariscaModule_ok rfl hmem_main hwp1
    have hargs : ZSTupValRel ariscaZSCfg ρ₁ ρ₂
        [zsArCtxPtr, zsArAigPtr, zsArScal, zsArArtPtr, zsArScal] [i64, i64, i64, i64, i64]
        (qbe3P2 b0 b1, qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size, ())
        (p2, p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size, ()) :=
      ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _,
          by change qbe3P2 b0 b1 = qbe3P2 b0 b1 + BitVec.ofNat 64 0; simp,
          by change p2 = p2 + BitVec.ofNat 64 0; simp⟩,
       ⟨by decide, 0, Nat.zero_le _, Nat.zero_le _,
          by change qbe3P0 = qbe3P0 + BitVec.ofNat 64 0; simp,
          by change p0 = p0 + BitVec.ofNat 64 0; simp⟩,
       ⟨rfl, trivial⟩,
       ⟨by decide, 0, Nat.zero_le _, Nat.zero_le _,
          by change qbe3P1 b0 = qbe3P1 b0 + BitVec.ofNat 64 0; simp,
          by change p1 = p1 + BitVec.ofNat 64 0; simp⟩,
       ⟨rfl, trivial⟩, trivial⟩
    obtain ⟨f_m2, ⟨ok₂, ⟨⟩⟩, m_m2', hr_m2, ⟨⟨hok_eq, _⟩, _⟩⟩ :=
      zs_arCheckMain_lockstep.to_validPair_mid_ret (by decide) (by t_kernel_rfl)
        zs_arCtx_shMem
        (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl <;> trivial)
        (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl <;> trivial)
        (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl)
        (by intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl; rfl)
        hvp hargs hm_rel hInitOpt hr_m1
        (fun ρ args m_ρ hVρ hszρ haρ hmρ f_ub => by
          rcases args with ⟨q2, q0, l0, q1, l1, ⟨⟩⟩
          rcases haρ with ⟨hq2, hq0, ⟨rfl, _⟩, hq1, ⟨rfl, _⟩, _⟩
          have eq2 : q2 = ρ.base 2 := by
            rcases hq2 with ⟨_, o, _, ho, _, _, _, rfl⟩
            have ho0 : o = 0 := by omega
            subst ho0; exact BitVec.add_zero _
          have eq0 : q0 = ρ.base 0 := by
            rcases hq0 with ⟨_, o, _, _, h0, rfl⟩
            have ho : o = 0 := by
              have hn := congrArg BitVec.toNat h0
              change qbe3P0.toNat = (ρ₁.base 0 + BitVec.ofNat 64 o).toNat at hn
              rw [hV₁.add_ofNat_toNat (by decide) (by omega)] at hn
              change qbe3P0.toNat = qbe3P0.toNat + o at hn; omega
            subst ho; exact BitVec.add_zero _
          have eq1 : q1 = ρ.base 1 := by
            rcases hq1 with ⟨_, o, _, _, h1, rfl⟩
            have ho : o = 0 := by
              have hn := congrArg BitVec.toNat h1
              change (qbe3P1 b0).toNat = (ρ₁.base 1 + BitVec.ofNat 64 o).toNat at hn
              rw [hV₁.add_ofNat_toNat (by decide) (by omega)] at hn
              change (qbe3P1 b0).toNat = (qbe3P1 b0).toNat + o at hn; omega
            subst ho; exact BitVec.add_zero _
          subst eq2; subst eq0; subst eq1
          exact zs_moduleOk_interpFn_not_ub ariscaModule_ok rfl hmem_main
            (zs_ar_mid_mem_to_spec hfit h776 hV₁ hm_init₁ hVρ hszρ hmρ) f_ub)
    subst hok_eq
    obtain ⟨f1, m1_fin, hr1_fin⟩ := zs_arisca_ge776 hfit h776
      (hV3_1.nonnull 0 (by decide)) (hV3_1.nonnull 1 (by decide)) (hV3_1.nonnull 2 (by decide))
      (hV3_1.aligned 2 (by decide) rfl) (hV3_1.fits 0 (by decide)) (hV3_1.fits 1 (by decide))
      (hV3_1.fits 2 (by decide)) hm1_sep hm_init₁ ⟨f_m, m_m1', hr_m1⟩
    obtain ⟨f2, m2_fin, hr2_fin⟩ := zs_arisca_ge776 hfit h776 hp0 hp1 hp2 hal2
      (hV3_2.fits 0 (by decide)) (hV3_2.fits 1 (by decide)) (hV3_2.fits 2 (by decide))
      hm hm_init₂ ⟨f_m2, m_m2', hr_m2⟩
    have hrc_eq : rc = if ok then 20#64 else 0#64 :=
        congrArg Prod.fst (interpFn_ok_eq hrun₁ hr1_fin).1
    subst hrc_eq; exact ⟨f2, m2_fin, hr2_fin⟩

end

private theorem univNativeBinSlabIndepArisca_std3_bundle : True := by
  let _ := @arisca_universal_alignedSlabIndep
  trivial

#assert_std3 univNativeBinSlabIndepArisca_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepArisca
