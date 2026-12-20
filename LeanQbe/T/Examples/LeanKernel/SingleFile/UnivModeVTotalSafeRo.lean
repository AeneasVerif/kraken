/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpAll
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Read-Only Object Projection & `RoName`-Native `lk_sf_check_expr_std3` Lifter
(`SingleFile/UnivModeVTotalSafeRo`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
Wave-E5 (`hSafe-B` Round-2 `[P1-1]`) read-only heap projection & `RoName`-native env/std3 shard:

1. **Read-Only Object Heap Projection (`LkDecodeObjsRo`):**
   - Splits `lkDecodeModel.inv rt st roots` cleanly into `MultiHeapInv ⋆ meta ⋆ delStack` and
     the read-only object subheap `mObj` (`lkHeapObjsMem st.1 w.addrs mObj`) preserved across raw
     `c0_mheap_{malloc,free}`.
   - Projects `LiveStrIn`, `LiveNatIn`, `LiveNameIn`, `LiveLevelIn`, `LiveLpsIn`, `LiveLitIn`,
     `LiveExprIn`, `LkConstantVal`, `LkReducibilityHints`, `LkRecursorRule`, and ALL `8`
     `LkConstInfo` constructors into `RoString`..`RoConstInfo` (+ `RoThmValAt` & `lkExprObjDataAt`)
     directly on `mObj`.
2. **Zero-Mock `RoName`-Native `sfCanonΓL1` Lifter for `lk_sf_check_expr_std3`:**
   - Proves total-safe `RoName` WPs for compiled `lk_string_eq`, `lk_name_eq`,
     `lk_sf_env_find_local`, `lk_env_find_entry_state`, and `lk_env_is_entry_clean`, lifting
     compiled `lk_sf_check_expr_std3` into `sfCanonΓL1` (`lkSfCheckExprStd3RoSpec`) with `0` mocks!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.RbMap Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsMpzBridge
open Core.Spec Core.Expr Core.ExprMap Core.Name Core.Abstract Core.ProofsNameLevelCtors
open Env.Spec Env.Decl Env.ProofsEnv Env.ProofsUpstreamBase Env.WhnfCore Env.C0pp1Prelude
open Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.EngineWpState
open TypeChecker.LiveAccelWp
open Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.ProofGate Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Decode Kernel Wp Wp2 WpDecode FullWpEmbed FullWpCanon FullWpBadHdr FullWpL1Check FullWpL1Env
open FullWpPlain
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivHeapDen UnivCanonAxiomsWpBase UnivCanonAxiomsWp
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll
open UnivModeVTotalSafeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeRo leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

private theorem gt_sublist_filter {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : xs.filter p = ys) : List.Sublist ys xs := by
  subst h; exact List.filter_sublist

private theorem gt_hdrTag_toWord (h : LeanObjHdr) : hdrTag h.toWord = h.tag.setWidth 32 := by
  have h255 : ∀ i (hi : i < 32), (255#64 : BitVec 64).getLsbD i = decide (i < 8) := fun i hi =>
    (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
  unfold hdrTag LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.ushiftRight_eq']
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show (56 : BitVec 64).toNat = 56 from rfl,
    h255 i hi]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega, show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega,
      show ¬ (56 + i < 48) by omega, show ¬ (56 + i < 56) by omega,
      BitVec.getLsbD_of_ge h.rc (56 + i) (by omega),
      BitVec.getLsbD_of_ge h.csSz (56 + i - 32) (by omega),
      BitVec.getLsbD_of_ge h.other (56 + i - 48) (by omega), show 56 + i - 56 = i by omega]
  · simp [h8, BitVec.getLsbD_of_ge h.tag i (by omega)]

private theorem gt_hdrNumObjs_toWord (h : LeanObjHdr) :
    hdrNumObjs h.toWord = h.other.setWidth 32 := by
  have h255 : ∀ i (hi : i < 32), (255#64 : BitVec 64).getLsbD i = decide (i < 8) := fun i hi =>
    (by decide : ∀ k : Fin 32, (255#64 : BitVec 64).getLsbD k.val = decide (k.val < 8)) ⟨i, hi⟩
  unfold hdrNumObjs LeanObjHdr.toWord; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.ushiftRight_eq']
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show (48 : BitVec 64).toNat = 48 from rfl,
    h255 i hi]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega, show 48 + i < 64 by omega, show ¬ (48 + i < 32) by omega,
      show ¬ (48 + i < 48) by omega, show 48 + i < 56 by omega,
      BitVec.getLsbD_of_ge h.rc (48 + i) (by omega),
      BitVec.getLsbD_of_ge h.csSz (48 + i - 32) (by omega), show 48 + i - 48 = i by omega]
  · simp [h8, BitVec.getLsbD_of_ge h.other i (by omega)]

private theorem gt_bv8_sw32 {b : BitVec 8} {n : Nat} (h : b.toNat = n) :
    b.setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; have hb := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h,
    Nat.mod_eq_of_lt (by omega)]

private theorem gt_u8_toBitVec_eq (b : BitVec 8) : b.toNat.toUInt8.toBitVec = b := by
  apply BitVec.eq_of_toNat_eq; rw [UInt8.toNat_toBitVec]
  show b.toNat % 256 = b.toNat; exact Nat.mod_eq_of_lt b.isLt

private theorem gt_and1_zero_of_isTaggedScalar_false {p : BitVec 64}
    (h : isTaggedScalar p = false) : (p &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h; simpa using h

private theorem gt_roArr0 {m : Mem 64} {p x0 : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: xs)) : RoCell64 m (p + 8#64) x0 := by
  rcases h with ⟨R, hm⟩; simp only [array64] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_roArr1 {m : Mem 64} {p x0 x1 : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: x1 :: xs)) : RoCell64 m (p + 16#64) x1 := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_roArr2 {m : Mem 64} {p x0 x1 x2 : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: x1 :: x2 :: xs)) : RoCell64 m (p + 24#64) x2 := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_roArr3 {m : Mem 64} {p x0 x1 x2 x3 : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: x1 :: x2 :: x3 :: xs)) : RoCell64 m (p + 32#64) x3 := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_roArr4 {m : Mem 64} {p x0 x1 x2 x3 x4 : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: x1 :: x2 :: x3 :: x4 :: xs)) :
    RoCell64 m (p + 40#64) x4 := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_roArr5 {m : Mem 64} {p x0 x1 x2 x3 x4 x5 : BitVec 64} {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: xs)) :
    RoCell64 m (p + 48#64) x5 := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_roArr6 {m : Mem 64} {p x0 x1 x2 x3 x4 x5 x6 : BitVec 64}
    {xs : List (BitVec 64)}
    (h : RoArray64 m (p + 8#64) (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: xs)) :
    RoCell64 m (p + 56#64) x6 := by
  rcases h with ⟨R, hm⟩; simp only [array64, BitVec.add_assoc] at hm; exact ⟨_, by fperm hm⟩

private theorem gt_singleton_bytes_eq_cell8 (a : BitVec 64) (b : UInt8) :
    bytes a [b] = cell (t := i8) a b.toBitVec := by
  show Eq ([b].At a) = Eq ((Int.toBytes 1 b.toBitVec.toInt).At a)
  congr 1; congr 1
  have hlt : b.toBitVec.toNat < 256 := b.toBitVec.isLt
  have hti := b.toBitVec.toInt_eq_toNat_cond
  have hm : (b.toBitVec.toInt % (2 : Int) ^ 8) = (b.toBitVec.toNat : Int) := by
    split at hti <;> omega
  simp only [Int.toBytes, Int.take, hm, Int.toNat_natCast]
  congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec]
  show b.toNat = b.toBitVec.toNat % 256
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem gt_roBytes_to_cell64 {m : Mem 64} {a v : BitVec 64}
    (h : RoBytes m a (scalarToBytes i64 v)) : RoCell64 m a v := by
  rcases h with ⟨R, hm⟩
  have hm' : (bytes a (scalarToBytes i64 v) ⋆ R) m := hm
  have heq : bytes a (scalarToBytes i64 v) = cell64 a v := by
    show bytes a (Int.toBytes 8 (BitVec.setWidth 64 v).toInt) = bytes a (Int.toBytes 8 v.toInt)
    rw [BitVec.setWidth_eq]
  rw [heq] at hm'; exact ⟨R, hm'⟩

private theorem gt_roBytes_cons {m : Mem 64} {a : BitVec 64} {b : UInt8} {bs : List UInt8}
    (hlen : (b :: bs).length ≤ 2 ^ 64) (h : RoBytes m a (b :: bs)) :
    RoCell8 m a b.toBitVec ∧ RoBytes m (a + 1#64) bs := by
  rcases h with ⟨R, hm⟩
  have hm' : (bytes a ([b] ++ bs) ⋆ R) m := hm
  have hsp : bytes a ([b] ++ bs) = (bytes a [b] ⋆ bytes (a + BitVec.ofNat 64 1) bs) :=
    bytes_append_split a [b] bs 1 rfl (by simpa using hlen)
  have h1 := gt_singleton_bytes_eq_cell8 a b
  have h1bv : BitVec.ofNat 64 1 = 1#64 := rfl
  rw [hsp, h1, h1bv] at hm'
  exact ⟨⟨bytes (a + 1#64) bs ⋆ R, by fperm hm'⟩,
    ⟨cell (t := i8) a b.toBitVec ⋆ R, show (bytes (a + 1#64) bs ⋆ _) m by fperm hm'⟩⟩

private theorem gt_roBytes_split_i64_u8 {m : Mem 64} {a d : BitVec 64} {b : UInt8}
    (h : RoBytes m a (scalarToBytes i64 d ++ [b])) :
    RoCell64 m a d ∧ RoCell8 m (a + 8#64) b.toBitVec := by
  rcases h with ⟨R, hm⟩
  have hm' : (bytes a (scalarToBytes i64 d ++ [b]) ⋆ R) m := hm
  have h8 : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have hlen : (scalarToBytes i64 d ++ [b]).length ≤ 2 ^ 64 := by
    rw [List.length_append, h8]; simp
  rw [bytes_append_split a (scalarToBytes i64 d) [b] 8 h8 hlen] at hm'
  have h64 : bytes a (scalarToBytes i64 d) = cell64 a d := by
    show bytes a (Int.toBytes 8 (BitVec.setWidth 64 d).toInt) = bytes a (Int.toBytes 8 d.toInt)
    rw [BitVec.setWidth_eq]
  have h1 : bytes (a + BitVec.ofNat 64 8) [b] = cell (t := i8) (a + 8#64) b.toBitVec := by
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
    exact gt_singleton_bytes_eq_cell8 (a + 8#64) b
  rw [h64, h1] at hm'
  exact ⟨⟨_, by fperm hm'⟩, ⟨_, by fperm hm'⟩⟩

private theorem gt_roCell64_lift {m_ro m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (hc : RoCell64 m_ro p v) (hm : (Eq m_ro ⋆ R) m) :
    ∃ R', (cell64 p v ⋆ R') m := by
  rcases hc with ⟨Rc, hmc⟩
  have h1 := sep_mono (P := Eq m_ro) (fun _ heq => heq ▸ hmc) hm
  exact ⟨Rc ⋆ R, by fperm h1⟩

private theorem gt_roCell8_lift {m_ro m : Mem 64} {p : BitVec 64} {v : BitVec 8} {R : Mem 64 → Prop}
    (hc : RoCell8 m_ro p v) (hm : (Eq m_ro ⋆ R) m) :
    ∃ R', (cell (t := i8) p v ⋆ R') m := by
  rcases hc with ⟨Rc, hmc⟩
  have h1 := sep_mono (P := Eq m_ro) (fun _ heq => heq ▸ hmc) hm
  exact ⟨Rc ⋆ R, by fperm h1⟩

private theorem gt_roBytes_lift {m_ro m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} (hc : RoBytes m_ro p bs) (hm : (Eq m_ro ⋆ R) m) :
    ∃ R', (bytes p bs ⋆ R') m := by
  rcases hc with ⟨Rc, hmc⟩
  have hmc' : (bytes p bs ⋆ Rc) m_ro := hmc
  have h1 := sep_mono (P := Eq m_ro) (fun _ heq => heq ▸ hmc') hm
  exact ⟨Rc ⋆ R, by fperm h1⟩

public section

/-! ## 1. `LkDecodeObjsRo` — Exact Decode-to-`Ro*` Projections on `mObj` -/

/-- Read-only view of the `lkHeapObjsMem H addrs` subheap extracted from `lkDecodeModel.inv`:
strictly disjoint from `MultiHeapInv`, so raw `c0_mheap_{malloc,free}` preserves `Eq mObj`! -/
@[expose] def LkDecodeObjsRo (H : LkHeapMap) (mObj : Mem 64) : Prop :=
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧
    (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o) ∧
    (∀ p o mpAlloc mpSize mpD limbs lcap,
      H p = some o → o.pay = .mpz mpAlloc mpSize mpD limbs lcap →
      limbs.length < 2 ^ 31 ∧ mpAlloc.toNat < 2 ^ 31 ∧
      (mpD ≠ 0#64 → mpSize.toNat = limbs.length ∧ 0 < limbs.length)) ∧
    lkHeapObjsMem H addrs mObj

/-- Split `lkDecodeModel.inv rt st roots` into `MultiHeapInv ⋆ meta ⋆ delStack` plus read-only
`Eq mObj` (`LkDecodeObjsRo st.1 mObj`), with one-step repacking for any updated `regs'`. -/
theorem lkDecodeInv_split_mObj {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    ∃ (w : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty) (mObj : Mem 64),
      LkDecodeObjsRo st.1 mObj ∧
      (∀ q, 0 < roots q → LkDecodeLiveAt st.1 q) ∧
      LkDecodeNoDangling st.1 ∧
      LkDecodeRcCons st.1 w.addrs roots ∧
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       Eq mObj ⋆ F) m ∧
      (∀ (regs' : List RegionEntry) (F' : Mem 64 → Prop) (m' : Mem 64),
        (MultiHeapInv rt regs' w.live ⋆ lkRtMetaMem rt w.rm ⋆
         lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         Eq mObj ⋆ F') m' →
        (lkDecodeModel.inv rt st roots ⋆ F') m') := by
  obtain ⟨mInv, mF, hu0, hd0, ⟨w, hrl, hnd, hrc, hwmem⟩, hF⟩ := sep_iff.mp hm
  dsimp only [LkDecodeZoneData.mem] at hwmem
  obtain ⟨mObj, mRest, hu1, hd1, hObj, hRest⟩ := sep_iff.mp (by fperm hwmem :
    (lkHeapObjsMem st.1 w.addrs ⋆ (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [])) mInv)
  have hRo : LkDecodeObjsRo st.1 mObj :=
    ⟨w.addrs, w.nd, w.domH, fun p o ho =>
      let hw := w.objWf p o (Or.inl ho)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩,
     fun p o a s d l c ho hp => w.mpzWf p o a s d l c (Or.inl ho) hp, hObj⟩
  have hmSp : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      Eq mObj ⋆ F) m := by
    have h0 := sep_iff.mpr ⟨mInv, mF, hu0, hd0, sep_iff.mpr ⟨mObj, mRest, hu1, hd1, rfl, hRest⟩, hF⟩
    framecalc using h0
  refine ⟨w, mObj, hRo, hrl, hnd, hrc, hmSp, fun regs' F' m' hm' => ?_⟩
  let w' : LkDecodeZoneData rt st.1 LkHeapMap.empty [] st.2 0 AllocMap.empty :=
    { w with regs := regs' }
  have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hObj) (by fperm hm' : (Eq mObj ⋆ _) m')
  have h2 : (w'.mem ⋆ F') m' := by dsimp only [w', LkDecodeZoneData.mem]; framecalc using h1
  exact sep_mono (fun _ h => ⟨w', hrl, hnd, hrc, h⟩) h2

theorem lkDecodeObjsRo_open {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    (hRo : LkDecodeObjsRo H mObj) (hH : H p = some o) :
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ o.pay.Wf o.hdr o.cap ∧
    ∃ R, (cell64 p o.hdr.toWord ⋆ o.pay.atPtr p o.cap ⋆ R) mObj := by
  rcases hRo with ⟨addrs, nd, domH, objWf, _, hm⟩
  have hmem : p ∈ addrs := (domH p).mp ⟨o, hH⟩
  have hwf := objWf p o hH
  rw [lkHeapObjsMem_split_mem H nd hmem hH] at hm
  unfold LkHeapObj.atPtr at hm; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm
  exact ⟨hwf.1, hwf.2.1, hwf.2.2.2.2.1, lkHeapObjsMem H (addrs.erase p), by framecalc using hm⟩

theorem lkDecodeObjsRo_ctor_ro {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {scalars : List UInt8}
    (hRo : LkDecodeObjsRo H mObj)
    (hct : LkTwoZoneCtor H LkPersistMap.empty p tag objs scalars) :
    ∃ hdr : BitVec 64,
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      hdrTag hdr = BitVec.ofNat 32 tag ∧ hdrNumObjs hdr = BitVec.ofNat 32 objs.length ∧
      RoCell64 mObj p hdr ∧ RoArray64 mObj (p + 8#64) objs ∧
      RoBytes mObj (p + 8#64 + BitVec.ofNat 64 (objs.length * 8)) scalars ∧
      scalars.length ≤ 2 ^ 64 := by
  rcases hct with ⟨hne, hns, ⟨e, hHe, htag, hoth, hpay⟩ | ⟨_, hP, _⟩⟩
  · obtain ⟨_, _, hwf, R, hm⟩ := lkDecodeObjsRo_open hRo hHe
    rw [hpay] at hwf hm; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hwf hm
    have haddr : p + BitVec.ofNat 64 (8 + objs.length * 8) =
        p + 8#64 + BitVec.ofNat 64 (objs.length * 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      show (8 + objs.length * 8) % 2 ^ 64 = (8 % 2 ^ 64 + (objs.length * 8) % 2 ^ 64) % 2 ^ 64
      rw [Nat.add_mod]
    rw [haddr] at hm
    exact ⟨e.hdr.toWord, hne, gt_and1_zero_of_isTaggedScalar_false hns,
      by rw [gt_hdrTag_toWord, gt_bv8_sw32 htag],
      by rw [gt_hdrNumObjs_toWord, gt_bv8_sw32 hoth],
      ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, ⟨_, by framecalc using hm⟩, by omega⟩
  · cases hP

theorem lkDecodeObjsRo_roString {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hRo : LkDecodeObjsRo H mObj) (hs : LiveStrIn H p bs) :
    RoString mObj p (bs ++ [0]) := by
  rcases hs with ⟨hne, hns, hlt, ⟨e, sz, arrCap, ulen, hHe, htag, hpay, hsz⟩ |
      ⟨po, arrCap, ulen, pad, hP, _⟩⟩
  · obtain ⟨_, _, _, R, hm⟩ := lkDecodeObjsRo_open hRo hHe
    rw [hpay, hsz] at hm; dsimp only [LkObjPayload.atPtr] at hm
    exact ⟨e.hdr.toWord, hne, gt_and1_zero_of_isTaggedScalar_false hns,
      by rw [gt_hdrTag_toWord, gt_bv8_sw32 htag]; rfl, by simpa using hlt,
      ⟨_, by framecalc using hm⟩,
      ⟨_, by simpa using (show (cell64 (p + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ _) mObj by
        framecalc using hm)⟩, ⟨_, by framecalc using hm⟩⟩
  · cases hP

theorem lkDecodeObjsRo_roNat {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {n : Nat}
    (hRo : LkDecodeObjsRo H mObj) (hn : LiveNatIn H p n) : RoNat mObj p n := by
  rcases hn with (⟨hle, rfl⟩ | ⟨hgt, eo, mpA, mpS, mpD, limbs, lcap, hHe, htag, hpay,
      hdne, hsz, hpos, hlast, hval⟩) | ⟨_, _, _, _, hP, _⟩
  · refine Or.inl ⟨by unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i _; cases i <;> simp, ?_⟩
    unfold lkBox; unfold lkMaxSmallNat at hle
    have hbv : (((BitVec.ofNat 64 n <<< 1) ||| 1#64) >>> (1 : BitVec 64)) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
        show (1 : BitVec 64).toNat = 1 from rfl]
      by_cases h63 : i < 63
      · have h1i : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
          rw [BitVec.getLsbD_ofNat]
          simp only [show 1 + i < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (by have := Nat.le_self_pow (by omega : 1 + i ≠ 0) 2; omega)
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 1 + i < 64 by omega,
          decide_true, Bool.true_and, show ¬ (1 + i < 1) by omega, decide_false, Bool.not_false,
          h1i, Bool.or_false, show 1 + i - 1 = i by omega]
      · have hi63 : i = 63 := by omega
        have hmsb : (BitVec.ofNat 64 n).getLsbD 63 = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [show (63 : Nat) < 64 by decide, decide_true,
            Bool.true_and]; exact Nat.testBit_lt_two_pow (by omega)
        rw [hi63, show 1 + 63 = 64 from rfl, BitVec.getLsbD_of_ge _ 64 (by decide), hmsb]
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨hne, hns, hpwf, R, hm⟩ := lkDecodeObjsRo_open hRo hHe
    have hmpz : limbs.length < 2 ^ 31 ∧ mpA.toNat < 2 ^ 31 ∧
        (mpD ≠ 0#64 → mpS.toNat = limbs.length ∧ 0 < limbs.length) := by
      rcases hRo with ⟨_, _, _, _, mpzWf, _⟩; exact mpzWf p eo mpA mpS mpD limbs lcap hHe hpay
    rw [hpay] at hpwf hm; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hpwf hm
    rw [ite_eq_right hdne] at hm
    have hszLt : mpS.toNat < 2 ^ 31 := by have := hmpz.2.2 hdne; omega
    have hallLt : mpA.toNat < 2 ^ 31 := hmpz.2.1
    have hleA : mpS.toNat ≤ mpA.toNat := by have := (hpwf.2.2.2.2 hdne).2.1; omega
    have hSle0 : mpS.sle 0#32 = false := by
      unfold BitVec.sle; simp only [decide_eq_false_iff_not, Int.not_le]
      have hti := mpS.toInt_eq_toNat_cond
      rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at hti
      have : (0#32 : BitVec 32).toInt = 0 := rfl; omega
    have hSltA : mpA.slt mpS = false := by
      unfold BitVec.slt; simp only [decide_eq_false_iff_not, Int.not_lt]
      have hta := mpA.toInt_eq_toNat_cond; have htb := mpS.toInt_eq_toNat_cond
      rw [ite_eq_left (by omega : 2 * mpA.toNat < 2 ^ 32)] at hta
      rw [ite_eq_left (by omega : 2 * mpS.toNat < 2 ^ 32)] at htb; omega
    have hLastNz : limbs.getLast? ≠ some 0#64 := by
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      intro heq; apply hlast
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      simpa using Option.some.inj heq
    have hLen1 : limbs.length = 1 →
        (limbs[0]?.getD 0#64).ule 0x7FFFFFFFFFFFFFFF#64 = false := by
      intro hl1; rcases limbs with _ | ⟨x, _ | _⟩ <;> simp at hl1
      simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at hval
      unfold lkMaxSmallNat at hgt
      simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule, decide_eq_false_iff_not]
      rw [show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 0x7FFFFFFFFFFFFFFF from rfl]; omega
    have hTagEq : hdrTag eo.hdr.toWord = 250#32 := by
      rw [gt_hdrTag_toWord, gt_bv8_sw32 htag]; rfl
    refine Or.inr ⟨eo.hdr.toWord, mpA, mpS, mpD, limbs, hne,
      gt_and1_zero_of_isTaggedScalar_false hns, hTagEq, hSle0, hSltA, hdne, hsz.symm,
      by omega, hLastNz, hLen1, ⟨_, by unfold lkMpzCell; framecalc using hm⟩,
      ⟨_, by framecalc using hm⟩, hval.symm⟩
  · cases hP

theorem lkDecodeObjsRo_roName {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {nm : LkName} {p : BitVec 64}, LiveNameIn H p nm → RoName mObj p (lkNameToRo nm)
  | .anonymous, _, hr => hr
  | .str pre s, p, ⟨pp, sp, hct, hpre, hs⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    have hcHsh := gt_roBytes_to_cell64 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8) = p + 24#64 by
      simp [List.length_cons]; bv_omega] at hcHsh
    exact ⟨hdr, pp, sp, hn, hv, ht, hcH, gt_roArr0 harr, gt_roArr1 harr, hcHsh,
      lkDecodeObjsRo_roName hRo hpre, lkDecodeObjsRo_roString hRo hs⟩
  | .num pre n, p, ⟨pp, np, hct, hpre, hn⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    have hcHsh := gt_roBytes_to_cell64 hsc
    rw [show p + 8#64 + BitVec.ofNat 64 ([pp, np].length * 8) = p + 24#64 by
      simp [List.length_cons]; bv_omega] at hcHsh
    exact ⟨hdr, pp, np, h0, hv, ht, hcH, gt_roArr0 harr, gt_roArr1 harr, hcHsh,
      lkDecodeObjsRo_roName hRo hpre, lkDecodeObjsRo_roNat hRo hn⟩

theorem lkDecodeObjsRo_roLevel {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {lv : LkLevel} {p : BitVec 64}, LiveLevelIn H p lv → RoLevel mObj p (lkLevelToRo lv)
  | .zero, _, hr => hr
  | .succ _, _, ⟨up, hct, hu⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, up, hn, hv, ht, hcH, gt_roArr0 harr, lkDecodeObjsRo_roLevel hRo hu⟩
  | .max _ _, _, ⟨up, vp, hct, hu, hv⟩ | .imax _ _, _, ⟨up, vp, hct, hu, hv⟩ => by
    obtain ⟨hdr, hn, hv', ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, up, vp, hn, hv', ht, hcH, gt_roArr0 harr, gt_roArr1 harr,
      lkDecodeObjsRo_roLevel hRo hu, lkDecodeObjsRo_roLevel hRo hv⟩
  | .param _, _, ⟨np, hct, hn⟩ | .mvar _, _, ⟨np, hct, hn⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, np, h0, hv, ht, hcH, gt_roArr0 harr, lkDecodeObjsRo_roName hRo hn⟩

theorem lkDecodeObjsRo_roListName {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {xs : List LkName} {p : BitVec 64}, LiveLpsIn H p xs → RoListName mObj p (xs.map lkNameToRo)
  | [], _, hr => hr
  | _ :: _, _, ⟨hp, tp, hct, hx, hxs⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, hp, tp, hn, hv, ht, hcH, gt_roArr0 harr, gt_roArr1 harr,
      lkDecodeObjsRo_roName hRo hx, lkDecodeObjsRo_roListName hRo hxs⟩

theorem lkDecodeObjsRo_roListLevel {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {xs : List LkLevel} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) xs p →
      RoListLevel mObj p (xs.map lkLevelToRo)
  | [], _, hr => hr
  | _ :: _, _, ⟨hp, tp, hct, hx, hxs⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, hp, tp, hn, hv, ht, hcH, gt_roArr0 harr, gt_roArr1 harr,
      lkDecodeObjsRo_roLevel hRo hx, lkDecodeObjsRo_roListLevel hRo hxs⟩

theorem lkDecodeObjsRo_roLit {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {l : LkLiteral} {p : BitVec 64}, LiveLitIn H p l → RoLit mObj p (lkLitToRo l)
  | .natVal _, _, ⟨np, hct, hn⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, np, h0, hv, ht, hcH, gt_roArr0 harr, lkDecodeObjsRo_roNat hRo hn⟩
  | .strVal _, _, ⟨sp, hct, hs⟩ => by
    obtain ⟨hdr, h0, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨hdr, sp, h0, hv, ht, hcH, gt_roArr0 harr, lkDecodeObjsRo_roString hRo hs⟩

private theorem gt_ctor_roExprHdr {m : Mem 64} {p hdr d : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} (hne : p ≠ 0#64) (hev : (p &&& 1#64) = 0#64)
    (htag : hdrTag hdr = BitVec.ofNat 32 tag) (hno : hdrNumObjs hdr = BitVec.ofNat 32 objs.length)
    (hcH : RoCell64 m p hdr) (hcD : RoCell64 m (p + 8#64 + BitVec.ofNat 64 (objs.length * 8)) d)
    (hnoLt : objs.length < 2 ^ 32) :
    RoExprHdr m p (BitVec.ofNat 32 tag) (BitVec.ofNat 32 objs.length) d := by
  refine ⟨hdr, hne, hev, htag, hno, hcH, ?_⟩
  have hsh : ((BitVec.ofNat 32 objs.length).setWidth 64 <<< (3 : BitVec 64)) =
      BitVec.ofNat 64 (objs.length * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt hnoLt,
      Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rwa [hsh]

theorem lkDecodeObjsRo_roExpr {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {e : LkExpr} {p : BitVec 64}, LiveExprIn H p e → RoExpr mObj p (lkExprToRo e)
  | .bvar _, _, ⟨ip, hct, hi, _⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨ip, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, lkDecodeObjsRo_roNat hRo hi⟩
  | .fvar _, _, ⟨np, hct, hid⟩ | .mvar _, _, ⟨np, hct, hid⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨np, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, lkDecodeObjsRo_roName hRo hid⟩
  | .sort _, _, ⟨up, hct, hu, _⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨up, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, lkDecodeObjsRo_roLevel hRo hu⟩
  | .const _ _, _, ⟨np, usp, hct, hnm, hus, _⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨np, usp, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, gt_roArr1 harr, lkDecodeObjsRo_roName hRo hnm,
      lkDecodeObjsRo_roListLevel hRo hus⟩
  | .app _ _, _, ⟨fp, ap, hct, hf, ha⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨fp, ap, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, gt_roArr1 harr, lkDecodeObjsRo_roExpr hRo hf, lkDecodeObjsRo_roExpr hRo ha⟩
  | .lam _ _ _ _, p, ⟨np, tp, bp, hct, hnm, hty, hbd⟩
  | .forallE _ _ _ _, p, ⟨np, tp, bp, hct, hnm, hty, hbd⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    obtain ⟨hcD, hcBi⟩ := gt_roBytes_split_i64_u8 hsc
    rw [gt_u8_toBitVec_eq, show p + 8#64 + BitVec.ofNat 64 ([np, tp, bp].length * 8) + 8#64 =
      p + 40#64 by simp [List.length_cons]; bv_omega] at hcBi
    exact ⟨np, tp, bp, gt_ctor_roExprHdr hn hv ht ho hcH hcD (by simp), gt_roArr0 harr,
      gt_roArr1 harr, gt_roArr2 harr, hcBi, lkDecodeObjsRo_roName hRo hnm,
      lkDecodeObjsRo_roExpr hRo hty, lkDecodeObjsRo_roExpr hRo hbd⟩
  | .letE _ _ _ _ nd, p, ⟨np, tp, vp, bp, hct, hnm, hty, hval, hbd⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    obtain ⟨hcD, hcNd⟩ := gt_roBytes_split_i64_u8 hsc
    have hndEq : (if nd then (1 : UInt8) else 0).toBitVec = (if nd then 1#8 else 0#8) := by
      cases nd <;> rfl
    rw [hndEq, show p + 8#64 + BitVec.ofNat 64 ([np, tp, vp, bp].length * 8) + 8#64 =
      p + 48#64 by simp [List.length_cons]; bv_omega] at hcNd
    exact ⟨np, tp, vp, bp, gt_ctor_roExprHdr hn hv ht ho hcH hcD (by simp), gt_roArr0 harr,
      gt_roArr1 harr, gt_roArr2 harr, gt_roArr3 harr, hcNd, lkDecodeObjsRo_roName hRo hnm,
      lkDecodeObjsRo_roExpr hRo hty, lkDecodeObjsRo_roExpr hRo hval, lkDecodeObjsRo_roExpr hRo hbd⟩
  | .lit _, _, ⟨lp, hct, hl⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨lp, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, lkDecodeObjsRo_roLit hRo hl⟩
  | .mdata _ _, _, ⟨mp, ep, hct, _, hin⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨ep, mp, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, gt_roArr1 harr, lkDecodeObjsRo_roExpr hRo hin⟩
  | .proj _ _ _, _, ⟨sp, ip, ep, hct, hsn, hidx, hst⟩ => by
    obtain ⟨hdr, hn, hv, ht, ho, hcH, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    exact ⟨sp, ip, ep, gt_ctor_roExprHdr hn hv ht ho hcH (gt_roBytes_to_cell64 hsc) (by simp),
      gt_roArr0 harr, gt_roArr1 harr, gt_roArr2 harr, lkDecodeObjsRo_roName hRo hsn,
      lkDecodeObjsRo_roNat hRo hidx, lkDecodeObjsRo_roExpr hRo hst⟩

theorem lkDecodeObjsRo_roConstValRep {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj)
    {cv : LkConstantVal} {p : BitVec 64} (hr : cv.Realizes H LkPersistMap.empty p) :
    RoConstValRep mObj p (lkConstValToRo cv) := by
  rcases cv with ⟨nm, lps, ty⟩; rcases hr with ⟨np, lp, tp, hct, hnm, hlps, hty⟩
  obtain ⟨_, hne, hev, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
  exact ⟨np, lp, tp, hne, hev, gt_roArr0 harr, gt_roArr1 harr, gt_roArr2 harr,
    lkDecodeObjsRo_roName hRo hnm, lkDecodeObjsRo_roListName hRo hlps,
    lkDecodeObjsRo_roExpr hRo hty⟩

theorem lkDecodeObjsRo_roHints {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj)
    {h : LkReducibilityHints} {p : BitVec 64} (hr : h.Realizes H LkPersistMap.empty p) :
    RoHints mObj p (lkHintsToRo h) := by
  cases h with
  | opaqueHint => exact hr
  | abbrevHint => exact hr
  | regularHint x =>
    obtain ⟨hdr, hne, hev, ht, _, hcH, _, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hr
    have h4 : scalarToBytes i32 x = [x.toNat.toUInt8, (x.toNat / 256).toUInt8,
        (x.toNat / 65536).toUInt8, (x.toNat / 16777216).toUInt8] := by
      show Int.toBytes 4 (BitVec.setWidth 32 x).toInt = _
      rw [BitVec.setWidth_eq]
      have hx := x.isLt
      have hti : x.toInt = if 2 * x.toNat < 2 ^ 32 then (x.toNat : Int)
          else (x.toNat : Int) - 2 ^ 32 := x.toInt_eq_toNat_cond
      have hstep : ∀ (n m : Nat), ((n : Int) - (m * 256 : Nat)) / 256 = (n / 256 : Nat) - m ∧
          ((n : Int) - (m * 256 : Nat)) % 256 = (n % 256 : Nat) := fun n m => by omega
      simp only [Int.toBytes, Int.take]
      have hto : ∀ a : Nat, ((a % 256 : Nat) : Int).toNat.toUInt8 = a.toUInt8 := fun a => by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec, Int.toNat_natCast]
        show (a % 256) % 256 = a % 256; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      by_cases hlt : 2 * x.toNat < 2 ^ 32
      · rw [hti, ite_eq_left hlt]
        have hd0 : ((x.toNat : Int) % (2 : Int) ^ 8).toNat.toUInt8 = x.toNat.toUInt8 := by
          have : (x.toNat : Int) % (2 : Int) ^ 8 = ((x.toNat % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        have hd1 : (((x.toNat : Int) / 256) % (2 : Int) ^ 8).toNat.toUInt8 =
            (x.toNat / 256).toUInt8 := by
          have : ((x.toNat : Int) / 256) % (2 : Int) ^ 8 =
            (((x.toNat / 256) % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        have hd2 : ((((x.toNat : Int) / 256) / 256) % (2 : Int) ^ 8).toNat.toUInt8 =
            (x.toNat / 65536).toUInt8 := by
          have : (((x.toNat : Int) / 256) / 256) % (2 : Int) ^ 8 =
            (((x.toNat / 65536) % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        have hd3 : (((((x.toNat : Int) / 256) / 256) / 256) % (2 : Int) ^ 8).toNat.toUInt8 =
            (x.toNat / 16777216).toUInt8 := by
          have : ((((x.toNat : Int) / 256) / 256) / 256) % (2 : Int) ^ 8 =
            (((x.toNat / 16777216) % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        rw [hd0, hd1, hd2, hd3]
      · rw [hti, ite_eq_right hlt]
        have hd0 :
            (((x.toNat : Int) - 2 ^ 32) % (2 : Int) ^ 8).toNat.toUInt8 = x.toNat.toUInt8 := by
          have : ((x.toNat : Int) - 2 ^ 32) % (2 : Int) ^ 8 = ((x.toNat % 256 : Nat) : Int) := by
            omega
          rw [this]; exact hto _
        have hd1 : ((((x.toNat : Int) - 2 ^ 32) / 256) % (2 : Int) ^ 8).toNat.toUInt8 =
            (x.toNat / 256).toUInt8 := by
          have : (((x.toNat : Int) - 2 ^ 32) / 256) % (2 : Int) ^ 8 =
            (((x.toNat / 256) % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        have hd2 : (((((x.toNat : Int) - 2 ^ 32) / 256) / 256) % (2 : Int) ^ 8).toNat.toUInt8 =
            (x.toNat / 65536).toUInt8 := by
          have : ((((x.toNat : Int) - 2 ^ 32) / 256) / 256) % (2 : Int) ^ 8 =
            (((x.toNat / 65536) % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        have hd3 : ((((((x.toNat : Int) - 2 ^ 32) / 256) / 256) / 256) %
            (2 : Int) ^ 8).toNat.toUInt8 = (x.toNat / 16777216).toUInt8 := by
          have : (((((x.toNat : Int) - 2 ^ 32) / 256) / 256) / 256) % (2 : Int) ^ 8 =
            (((x.toNat / 16777216) % 256 : Nat) : Int) := by omega
          rw [this]; exact hto _
        rw [hd0, hd1, hd2, hd3]
    rw [show p + 8#64 + BitVec.ofNat 64 ([].length * 8) = p + 8#64 by simp, h4] at hsc
    obtain ⟨hb0, hs1⟩ := gt_roBytes_cons (by simp) hsc
    obtain ⟨hb1, hs2⟩ := gt_roBytes_cons (by simp) hs1
    obtain ⟨hb2, hs3⟩ := gt_roBytes_cons (by simp) hs2
    obtain ⟨hb3, _⟩ := gt_roBytes_cons (by simp) hs3
    rw [show p + 8#64 + 1#64 = p + 9#64 by bv_omega] at hb1
    rw [show p + 8#64 + 1#64 + 1#64 = p + 10#64 by bv_omega] at hb2
    rw [show p + 8#64 + 1#64 + 1#64 + 1#64 = p + 11#64 by bv_omega] at hb3
    exact ⟨hdr, hne, hev, ht, hcH, hb0, hb1, hb2, hb3⟩

theorem lkDecodeObjsRo_roRecRules {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj) :
    ∀ {rs : List LkRecursorRule} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty (LkRecursorRule.Realizes H LkPersistMap.empty) rs p →
      RoRecRulesRep mObj p (rs.map lkRecRuleToRo)
  | [], _, hr => hr
  | ⟨ct, nf, rhs⟩ :: rest, _, ⟨hp, tp, hct, ⟨cp, nfp, rp, hrc, hcn, hnf, hrhs⟩, hrest⟩ => by
    obtain ⟨hdr, hn, hv, ht, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    obtain ⟨_, hneR, hevR, _, _, _, harrR, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hrc
    exact ⟨hdr, hp, tp, hn, hv, ht, hcH, gt_roArr0 harr, gt_roArr1 harr,
      ⟨cp, nfp, rp, hneR, hevR, gt_roArr0 harrR, gt_roArr1 harrR, gt_roArr2 harrR,
       lkDecodeObjsRo_roName hRo hcn, lkDecodeObjsRo_roNat hRo hnf, lkDecodeObjsRo_roExpr hRo hrhs⟩,
      lkDecodeObjsRo_roRecRules hRo hrest⟩

private theorem gt_bool_u8 (b : Bool) : (if b then (1 : UInt8) else 0).toBitVec =
    (if b then 1#8 else 0#8) := by cases b <;> rfl

private theorem gt_inductFlags5_bits (imp ik hp he hle : Bool) :
    let fl := lkInductFlags5 imp ik hp he hle
    (fl &&& 0xe0#8) = 0#8 ∧
    (fl &&& 1#8) = (if imp then 1#8 else 0#8) ∧
    ((fl >>> 1#8) &&& 1#8) = (if ik then 1#8 else 0#8) ∧
    ((fl >>> 2#8) &&& 1#8) = (if hp then 1#8 else 0#8) ∧
    ((fl >>> 3#8) &&& 1#8) = (if he then 1#8 else 0#8) ∧
    ((fl >>> 4#8) &&& 1#8) = (if hle then 1#8 else 0#8) := by
  cases imp <;> cases ik <;> cases hp <;> cases he <;> cases hle <;> decide

/-- Project ALL `8` constructors of `LkConstInfo` (`0..7`) into `RoConstInfo mObj`. -/
theorem lkDecodeObjsRo_roConstInfo {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj)
    {ci : LkConstInfo} {p : BitVec 64} (hr : LiveCInfoIn H p ci) :
    RoConstInfo mObj p (lkConstInfoToRo ci) := by
  cases ci with
  | axInfo v =>
    rcases v with ⟨cv, isU⟩; rcases hr with ⟨vp, hct0, ⟨cvp, hctV, hcv⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    rw [show vp + 8#64 + BitVec.ofNat 64 ([cvp].length * 8) = vp + 16#64 by simp; bv_omega] at hscV
    obtain ⟨hb0, _⟩ := gt_roBytes_cons (by simp) hscV
    rw [gt_bool_u8] at hb0
    exact ⟨hdr, vp, cvp, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0, gt_roArr0 harrV, hb0,
      lkDecodeObjsRo_roConstValRep hRo hcv⟩
  | defnInfo v =>
    rcases v with ⟨cv, val, hints, saf, all⟩
    rcases hr with ⟨vp, hct0, ⟨cvp, valp, hp, ap, hctV, hcv, hval, hh, hall⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    rw [show vp + 8#64 + BitVec.ofNat 64 ([cvp, valp, hp, ap].length * 8) = vp + 40#64 by
      simp [List.length_cons]; bv_omega] at hscV
    obtain ⟨hb0, _⟩ := gt_roBytes_cons (by simp) hscV
    rw [gt_u8_toBitVec_eq] at hb0
    exact ⟨hdr, vp, cvp, valp, hp, ap, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0,
      gt_roArr0 harrV, gt_roArr1 harrV, gt_roArr2 harrV, gt_roArr3 harrV, hb0,
      lkDecodeObjsRo_roConstValRep hRo hcv, lkDecodeObjsRo_roExpr hRo hval,
      lkDecodeObjsRo_roHints hRo hh, lkDecodeObjsRo_roListName hRo hall⟩
  | thmInfo v =>
    rcases v with ⟨cv, val, all⟩
    rcases hr with ⟨vp, hct0, ⟨cvp, valp, ap, hctV, hcv, _, _⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    exact ⟨hdr, vp, cvp, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0, gt_roArr0 harrV,
      lkDecodeObjsRo_roConstValRep hRo hcv⟩
  | opaqueInfo v =>
    rcases v with ⟨cv, val, isU, all⟩
    rcases hr with ⟨vp, hct0, ⟨cvp, valp, ap, hctV, hcv, _, _⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    exact ⟨hdr, vp, cvp, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0, gt_roArr0 harrV,
      lkDecodeObjsRo_roConstValRep hRo hcv⟩
  | quotInfo v =>
    rcases v with ⟨cv, qk⟩; rcases hr with ⟨vp, hct0, ⟨cvp, hctV, hcv⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    rw [show vp + 8#64 + BitVec.ofNat 64 ([cvp].length * 8) = vp + 16#64 by simp; bv_omega] at hscV
    obtain ⟨hb0, _⟩ := gt_roBytes_cons (by simp) hscV
    rw [gt_u8_toBitVec_eq] at hb0
    exact ⟨hdr, vp, cvp, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0, gt_roArr0 harrV, hb0,
      lkDecodeObjsRo_roConstValRep hRo hcv⟩
  | inductInfo v =>
    rcases v with ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩
    rcases hr with ⟨vp, hct0, ⟨_, cvp, npp, nip, ap, cp, nnp, hctV, hcv, hnp, hni, hall, hct, hnn⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    rw [show vp + 8#64 + BitVec.ofNat 64 ([cvp, npp, nip, ap, cp, nnp].length * 8) = vp + 56#64 by
      simp [List.length_cons]; bv_omega] at hscV
    obtain ⟨hb0, hs1⟩ := gt_roBytes_cons (by simp) hscV
    obtain ⟨hb1, hs2⟩ := gt_roBytes_cons (by simp) hs1
    obtain ⟨hb2, hs3⟩ := gt_roBytes_cons (by simp) hs2
    obtain ⟨hb3, hs4⟩ := gt_roBytes_cons (by simp) hs3
    obtain ⟨hb4, hs5⟩ := gt_roBytes_cons (by simp) hs4
    obtain ⟨hb5, hs6⟩ := gt_roBytes_cons (by simp) hs5
    obtain ⟨hb6, _⟩ := gt_roBytes_cons (by simp) hs6
    rw [show vp + 56#64 + 1#64 = vp + 57#64 by bv_omega] at hb1
    rw [show vp + 56#64 + 1#64 + 1#64 = vp + 58#64 by bv_omega] at hb2
    rw [show vp + 56#64 + 1#64 + 1#64 + 1#64 = vp + 59#64 by bv_omega] at hb3
    rw [show vp + 56#64 + 1#64 + 1#64 + 1#64 + 1#64 = vp + 60#64 by bv_omega] at hb4
    rw [show vp + 56#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = vp + 61#64 by bv_omega] at hb5
    rw [show vp + 56#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = vp + 62#64 by bv_omega] at hb6
    rw [gt_bool_u8] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := gt_inductFlags5_bits imp ik hp he hle
    exact ⟨hdr, vp, cvp, npp, nip, ap, cp, nnp, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0,
      gt_roArr0 harrV, gt_roArr1 harrV, gt_roArr2 harrV, gt_roArr3 harrV, gt_roArr4 harrV,
      gt_roArr5 harrV, hb0, hb1,
      ⟨hf0, by rw [hf1]; exact hb2, by rw [hf2]; exact hb3, by rw [hf3]; exact hb4,
       by rw [hf4]; exact hb5, by rw [hf5]; exact hb6⟩,
      lkDecodeObjsRo_roConstValRep hRo hcv, lkDecodeObjsRo_roNat hRo hnp,
      lkDecodeObjsRo_roNat hRo hni, lkDecodeObjsRo_roListName hRo hall,
      lkDecodeObjsRo_roListName hRo hct, lkDecodeObjsRo_roNat hRo hnn⟩
  | ctorInfo v =>
    rcases v with ⟨cv, ind, cidx, np, nf, iu⟩
    rcases hr with ⟨vp, hct0, ⟨cvp, ip, cip, npp, nfp, hctV, hcv, hind, hcidx, hnp, hnf⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    rw [show vp + 8#64 + BitVec.ofNat 64 ([cvp, ip, cip, npp, nfp].length * 8) = vp + 48#64 by
      simp [List.length_cons]; bv_omega] at hscV
    obtain ⟨hb0, _⟩ := gt_roBytes_cons (by simp) hscV
    rw [gt_bool_u8] at hb0
    exact ⟨hdr, vp, cvp, ip, cip, npp, nfp, hne, hev, ht, hneV, hevV, hcH, gt_roArr0 harr0,
      gt_roArr0 harrV, gt_roArr1 harrV, gt_roArr2 harrV, gt_roArr3 harrV, gt_roArr4 harrV, hb0,
      lkDecodeObjsRo_roConstValRep hRo hcv, lkDecodeObjsRo_roName hRo hind,
      lkDecodeObjsRo_roNat hRo hcidx, lkDecodeObjsRo_roNat hRo hnp, lkDecodeObjsRo_roNat hRo hnf⟩
  | recInfo v =>
    rcases v with ⟨cv, all, np, ni, nmo, nmi, rules, k, iu⟩
    rcases hr with ⟨vp, hct0, ⟨cvp, ap, npp, nip, nmp, nminp, rp, hctV, hcv, hall, hnp, hni, hnm,
      hnmin, hrules⟩⟩
    obtain ⟨hdr, hne, hev, ht, _, hcH, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
    obtain ⟨_, hneV, hevV, _, _, _, harrV, hscV, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
    rw [show vp + 8#64 + BitVec.ofNat 64 ([cvp, ap, npp, nip, nmp, nminp, rp].length * 8) =
      vp + 64#64 by simp [List.length_cons]; bv_omega] at hscV
    obtain ⟨hb0, hs1⟩ := gt_roBytes_cons (by simp) hscV
    obtain ⟨hb1, _⟩ := gt_roBytes_cons (by simp) hs1
    rw [show vp + 64#64 + 1#64 = vp + 65#64 by bv_omega] at hb1
    rw [gt_bool_u8] at hb0 hb1
    exact ⟨hdr, vp, cvp, ap, npp, nip, nmp, nminp, rp, hne, hev, ht, hneV, hevV, hcH,
      gt_roArr0 harr0, gt_roArr0 harrV, gt_roArr1 harrV, gt_roArr2 harrV, gt_roArr3 harrV,
      gt_roArr4 harrV, gt_roArr5 harrV, gt_roArr6 harrV, hb0, hb1,
      lkDecodeObjsRo_roConstValRep hRo hcv, lkDecodeObjsRo_roListName hRo hall,
      lkDecodeObjsRo_roNat hRo hnp, lkDecodeObjsRo_roNat hRo hni, lkDecodeObjsRo_roNat hRo hnm,
      lkDecodeObjsRo_roNat hRo hnmin, lkDecodeObjsRo_roRecRules hRo hrules⟩

theorem lkDecodeObjsRo_roThmValAt {H : LkHeapMap} {mObj : Mem 64} (hRo : LkDecodeObjsRo H mObj)
    {v : LkTheoremVal} {p : BitVec 64} (hr : LiveCInfoIn H p (.thmInfo v)) :
    RoThmValAt mObj p (lkExprToRo v.value) := by
  rcases v with ⟨cv, val, all⟩; rcases hr with ⟨vp, hct0, ⟨cvp, valp, ap, hctV, _, hval, _⟩⟩
  obtain ⟨_, _, _, _, _, _, harr0, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct0
  obtain ⟨_, _, _, _, _, _, harrV, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hctV
  exact ⟨vp, valp, gt_roArr0 harr0, gt_roArr1 harrV, lkDecodeObjsRo_roExpr hRo hval⟩

/-- Direct `lkExprObjDataAt` extraction from `lkDecodeModel.inv` and `LiveExprIn`. -/
theorem lkDecodeInv_exprObjDataAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {e : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (he : lkDecodeModel.den st p (.expr e)) :
    ∃ hdr : LeanObjHdr,
      hdr.tag = BitVec.ofNat 8 (match e with
        | .bvar _ => 0 | .fvar _ => 1 | .mvar _ => 2 | .sort _ => 3 | .const _ _ => 4
        | .app _ _ => 5 | .lam _ _ _ _ => 6 | .forallE _ _ _ _ => 7 | .letE _ _ _ _ _ => 8
        | .lit _ => 9 | .mdata _ _ => 10 | .proj _ _ _ => 11) ∧
      lkExprObjDataAt p hdr e.data m := by
  obtain ⟨_, mObj, hRo, _, _, _, hmSp, _⟩ := lkDecodeInv_split_mObj hm
  have hFromCtor : ∀ {tag : Nat} {objs : List (BitVec 64)} {tail : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) →
      ∃ hdr : LeanObjHdr, hdr.tag = BitVec.ofNat 8 tag ∧ lkExprObjDataAt p hdr e.data m := by
    intro tag objs tail hct
    rcases hct with ⟨_, _, ⟨o, hHo, htag, hoth, hpay⟩ | ⟨_, hP, _⟩⟩
    · obtain ⟨_, _, hwf, R, hmo⟩ := lkDecodeObjsRo_open hRo hHo
      rw [hpay] at hwf hmo; dsimp only [LkObjPayload.atPtr, LkObjPayload.Wf] at hwf hmo
      have h8 : (scalarToBytes i64 e.data).length = 8 := scalarToBytes_length i64 e.data
      have hlen : (scalarToBytes i64 e.data ++ tail).length ≤ 2 ^ 64 := by omega
      rw [bytes_append_split _ (scalarToBytes i64 e.data) tail 8 h8 hlen] at hmo
      have h64 : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 e.data) =
          cell64 (p + 8#64 + (o.hdr.other.setWidth 64 <<< 3)) e.data := by
        have hEq1 : bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) (scalarToBytes i64 e.data) =
            cell64 (p + BitVec.ofNat 64 (8 + objs.length * 8)) e.data := by
          show bytes _ (Int.toBytes 8 (BitVec.setWidth 64 e.data).toInt) =
            bytes _ (Int.toBytes 8 e.data.toInt)
          rw [BitVec.setWidth_eq]
        rw [hEq1]; congr 1
        have hsh : (o.hdr.other.setWidth 64 <<< 3) = BitVec.ofNat 64 (objs.length * 8) := by
          apply BitVec.eq_of_toNat_eq; have ho := o.hdr.other.isLt
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : o.hdr.other.toNat < 2 ^ 64), hoth, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by omega)]
        rw [hsh, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        show (8 + objs.length * 8) % 2 ^ 64 = (8 % 2 ^ 64 + (objs.length * 8) % 2 ^ 64) % 2 ^ 64
        rw [Nat.add_mod]
      rw [h64, ← LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmo
      have hLift :=
        sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmo) (by fperm hmSp : (Eq mObj ⋆ _) m)
      have hTagEq : o.hdr.tag = BitVec.ofNat 8 tag := by
        apply BitVec.eq_of_toNat_eq; have ht := o.hdr.tag.isLt
        rw [htag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨o.hdr, hTagEq, _, by framecalc using hLift⟩
    · cases hP
  cases e with
  | bvar _ => rcases he.2 with ⟨_, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | fvar _ => rcases he.2 with ⟨_, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | mvar _ => rcases he.2 with ⟨_, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | sort _ => rcases he.2 with ⟨_, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | const _ _ => rcases he.2 with ⟨_, _, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | app _ _ => rcases he.2 with ⟨_, _, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | lam _ _ _ _ => rcases he.2 with ⟨_, _, _, h, _⟩; exact hFromCtor h
  | forallE _ _ _ _ => rcases he.2 with ⟨_, _, _, h, _⟩; exact hFromCtor h
  | letE _ _ _ _ _ => rcases he.2 with ⟨_, _, _, _, h, _⟩; exact hFromCtor h
  | lit _ => rcases he.2 with ⟨_, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | mdata _ _ => rcases he.2 with ⟨_, _, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)
  | proj _ _ _ => rcases he.2 with ⟨_, _, _, h, _⟩; exact hFromCtor (tail := []) (by simpa using h)

/-! ## 2. Zero-Mock `RoName`-Native `sfCanonΓL1` Lifter for `lk_sf_check_expr_std3` -/

/-- Read-only total-safety spec for `lk_string_eq` over arbitrary `RoString`. -/
@[expose] def lkStringEqRoSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    if a = b then Q (1#32, ()) m
    else ∃ (m_ro : Mem 64) (bsA bsB : List UInt8) (R : Mem 64 → Prop),
      RoString m_ro a bsA ∧ RoString m_ro b bsB ∧ (Eq m_ro ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lk_string_eq_ro_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hAt : Γ.Has "lk_string_byte_at" lkStringByteAtSpec) :
    ∀ xs m Q X, lkStringEqRoSpec xs m Q X → Func.wp Γ lk_string_eq.body xs m Q X := by
  dsimp [lk_string_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_string_eq_body; dsimp only [lkStringEqRoSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  rw [ite_eq_right hab] at hspec
  rcases hspec with ⟨m_ro, bsA, bsB, R, hA, hB, hm, hQ⟩
  obtain ⟨_, _, _, _, hltA, _, hszA, hbyA⟩ := hA
  obtain ⟨_, _, _, _, hltB, _, hszB, hbyB⟩ := hB
  obtain ⟨RaSz, hmSzA⟩ := gt_roCell64_lift hszA hm
  obtain ⟨RbSz, hmSzB⟩ := gt_roCell64_lift hszB hm
  obtain ⟨RaBy, hmByA⟩ := gt_roBytes_lift hbyA hm
  obtain ⟨RbBy, hmByB⟩ := gt_roBytes_lift hbyB hm
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
    refine ⟨BitVec.ofNat 64 bsA.length, RaSz, hmSzA, ?_⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
      refine ⟨BitVec.ofNat 64 bsB.length, RbSz, hmSzB, ?_⟩
      by_cases hlen : bsA.length = bsB.length
      · have hszEq : BitVec.ofNat 64 bsA.length = BitVec.ofNat 64 bsB.length := by rw [hlen]
        let blen : Nat := if 0 < bsA.length then bsA.length - 1 else 0
        have hblLe : blen ≤ bsA.length := by dsimp only [blen]; split <;> omega
        have hblTn : (BitVec.ofNat 64 blen).toNat = blen := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
            (fun v m1 => v = BitVec.ofNat 64 blen ∧ m = m1) ?_ ?_
          · rintro _J v _ ⟨hv, rfl⟩; subst hv
            sym => fsteps_nogrp; ftactic =>
              refine wp_while_record (ts := [i64]) (α := BitVec 64)
                (fun i => (i, ())) (fun i => blen - i.toNat)
                (fun i => i.toNat ≤ blen) (fun _ => Eq m) emp
                (fun _L hL => hL 0#64 m (Nat.zero_le _) (by rw [sep_emp]))
                fun _L i m2 hi_le hm2 ih => ?_
              rw [sep_emp] at hm2; subst hm2; dsimp only [Blocks.get] at hi_le ⊢
              by_cases hilt : i.toNat < blen
              · have hult : i.ult (BitVec.ofNat 64 blen) = true := by
                  unfold BitVec.ult; rw [hblTn]; simp [hilt]
                have hiBv : BitVec.ofNat 64 i.toNat = i := BitVec.eq_of_toNat_eq
                  (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt i.isLt])
                obtain ⟨Ra, hca⟩ := bytes_get_cell (by omega : i.toNat < bsA.length)
                  (by omega) hmByA
                obtain ⟨Rb, hcb⟩ := bytes_get_cell (by omega : i.toNat < bsB.length)
                  (by omega) hmByB
                rw [hiBv] at hca hcb
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                  refine ⟨bsA[i.toNat].toBitVec, Ra, hca, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hAt; dsimp only [vals, Arg.val, lkStringByteAtSpec]
                    refine ⟨bsB[i.toNat].toBitVec, Rb, hcb, ?_⟩
                    by_cases hbeq : bsA[i.toNat].toBitVec.setWidth 32 =
                        bsB[i.toNat].toBitVec.setWidth 32
                    · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      have hih : _L (i + 1#64, ()) m :=
                        ih (i + 1#64) m (by rw [hi1]; omega) (by rw [hi1]; omega) (by rw [sep_emp])
                      clear ih; sym => fsteps
                    · have hq0 := hQ 0#32 (Or.inl rfl); clear ih
                      sym => fsteps; ftactic => exact hq0
              · have hult : i.ult (BitVec.ofNat 64 blen) = false := by
                  unfold BitVec.ult; rw [hblTn]; simp [hilt]
                have hq1 := hQ 1#32 (Or.inr rfl); clear ih; sym => fsteps; ftactic => exact hq1
          · intro J hJ
            by_cases hpos : 0 < bsA.length
            · have hgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bsA.length) = true := by
                simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA, hpos]
              have hsub : BitVec.ofNat 64 bsA.length - 1#64 = BitVec.ofNat 64 blen := by
                apply BitVec.eq_of_toNat_eq
                have htn : (BitVec.ofNat 64 bsA.length).toNat = bsA.length := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA]
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; change 1 ≤ _; omega), htn,
                  hblTn]
                dsimp only [blen]; rw [ite_eq_left hpos]; rfl
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun _ => FC.Head.head_wp_sub rfl rfl (hJ _ m ⟨hsub, rfl⟩),
                 fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
            · have h0 : bsA.length = 0 := by omega
              have hbl0 : blen = 0 := by dsimp only [blen]; rw [ite_eq_right hpos]
              have hgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bsA.length) = false := by
                rw [h0]; decide
              exact FC.Head.head_wp_cmp_ugt rfl rfl
                ⟨fun ht => absurd (hgt.symm.trans ht) (by decide),
                 fun _ => hJ _ m ⟨by rw [hbl0]; rfl, rfl⟩⟩
      · have hszNe : BitVec.ofNat 64 bsA.length ≠ BitVec.ofNat 64 bsB.length := fun he => by
          have := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA,
            Nat.mod_eq_of_lt hltB] at this
          exact hlen this
        have hq0 := hQ 0#32 (Or.inl rfl); sym => fsteps; ftactic => exact hq0

private theorem gt_roNat_to_upNatAt {m_ro m : Mem 64} {o : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} (hn : RoNat m_ro o n) (hm : (Eq m_ro ⋆ R) m) :
    UpNatAt m o n := by
  unfold UpNatAt
  rcases hn with ⟨hsc, rfl⟩ | ⟨hdr, mpA, mpS, mpD, limbs, hne, hev, htag, hsle, _, hdne, hlen,
      hfit, hlast, hlen1, hmpz, harr, rfl⟩
  · have hle : (o >>> (1 : BitVec 64)).toNat ≤ lkMaxSmallNat := by
      unfold lkMaxSmallNat; rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      have := o.isLt; change o.toNat / 2 ^ 1 ≤ _; omega
    rw [ite_eq_left hle]
    unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 : o.getLsbD 0 = true := by
      have hb := congrArg (fun x : BitVec 64 => x.getLsbD 0) hsc
      simpa using hb
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
    cases i with
    | zero => simp [h0]
    | succ j =>
      have hj : (1#64 : BitVec 64).getLsbD (j + 1) = false := by simp [BitVec.getLsbD_one]
      have hlt : j + 1 < 64 := hi
      simp only [hj, Bool.or_false, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
        show (1 : BitVec 64).toNat = 1 from rfl,
        show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Bool.true_and,
        show j + 1 - 1 = j by omega, show j < 64 by omega, decide_true,
        show j + 1 < 64 from hi, Nat.testBit_shiftRight, show 1 + j = j + 1 by omega]
      rfl
  · have hpos : 0 < limbs.length := by
      have hlt32 := mpS.isLt; rw [hlen]; have hti := mpS.toInt_eq_toNat_cond
      unfold BitVec.sle at hsle; simp only [decide_eq_false_iff_not, Int.not_le] at hsle
      have : (0#32 : BitVec 32).toInt = 0 := rfl
      split at hti <;> omega
    have hlt31 : limbs.length < 2 ^ 31 := by
      have hlt32 := mpS.isLt; rw [hlen]; have hti := mpS.toInt_eq_toNat_cond
      unfold BitVec.sle at hsle; simp only [decide_eq_false_iff_not, Int.not_le] at hsle
      have : (0#32 : BitVec 32).toInt = 0 := rfl
      split at hti <;> omega
    have htopNz : limbs[limbs.length - 1]! ≠ 0#64 := by
      intro hz; apply hlast
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)]
      rw [List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : limbs.length - 1 < limbs.length)] at hz
      simpa using hz
    have hgt : lkMaxSmallNat < limbsVal limbs := by
      unfold lkMaxSmallNat
      by_cases hl1 : limbs.length = 1
      · rcases limbs with _ | ⟨x, _ | _⟩ <;> simp at hl1
        have hx := hlen1 rfl
        simp only [List.getElem?_cons_zero, Option.getD_some, BitVec.ule,
          decide_eq_false_iff_not] at hx
        rw [show (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 0x7FFFFFFFFFFFFFFF from rfl] at hx
        simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]; omega
      · have hl2 : 2 ≤ limbs.length := by omega
        have hlv : ∀ (xs : List (BitVec 64)), 2 ≤ xs.length → xs[xs.length - 1]! ≠ 0#64 →
            2 ^ 64 ≤ limbsVal xs := by
          intro xs; induction xs with
          | nil => intro h; simp at h
          | cons a tl ih =>
            intro hl hnz
            rcases tl with _ | ⟨b, tl'⟩
            · simp at hl
            · rcases tl' with _ | ⟨c, tl''⟩
              · have hnzB : b ≠ 0#64 := by simpa using hnz
                have hbpos : 0 < b.toNat :=
                  Classical.byContradiction fun h0 =>
                    hnzB (BitVec.eq_of_toNat_eq (by simp; omega))
                simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
                have := Nat.mul_le_mul_left (2 ^ 64) hbpos; omega
              · have hnz' : (b :: c :: tl'')[((b :: c :: tl'').length - 1)]! ≠ 0#64 := by
                  have hidx : (a :: b :: c :: tl'').length - 1 =
                      ((b :: c :: tl'').length - 1) + 1 := by simp
                  rw [hidx, List.getElem!_cons_succ] at hnz; exact hnz
                have hrec := ih (by simp) hnz'
                have hlvEq : limbsVal (a :: b :: c :: tl'') =
                    a.toNat + 2 ^ 64 * limbsVal (b :: c :: tl'') := rfl
                rw [hlvEq]; omega
        have := hlv limbs hl2 htopNz; omega
    rw [ite_eq_right (by omega : ¬ limbsVal limbs ≤ lkMaxSmallNat)]
    have hns : isTaggedScalar o = false := by unfold isTaggedScalar; simp [hev]
    rcases hmpz with ⟨Rm, hmMpz⟩; unfold lkMpzCell at hmMpz
    have hmMpzL := sep_mono (P := Eq m_ro) (fun _ heq => heq ▸ hmMpz) hm
    rcases harr with ⟨Ra, hmArr⟩
    have hmArrL := sep_mono (P := Eq m_ro) (fun _ heq => heq ▸ hmArr) hm
    have hmpSEq : BitVec.ofNat 32 limbs.length = mpS := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]
    refine ⟨hne, hns, limbs, mpD, hpos, hlt31, htopNz, rfl,
      ⟨_, by rw [hmpSEq]; framecalc using hmMpzL⟩, ⟨_, by framecalc using hmMpzL⟩, fun i hi => ?_⟩
    have hget : ∀ (a : BitVec 64) (vs : List (BitVec 64)) (k : Nat) (hk : k < vs.length)
        (F0 : Mem 64 → Prop), (array64 a vs ⋆ F0) m →
        ∃ Rk, (cell64 (a + BitVec.ofNat 64 (k * 8)) (vs[k]'hk) ⋆ Rk) m := by
      intro a vs; induction vs generalizing a with
      | nil => intro k hk; simp at hk
      | cons v vt ih =>
        intro k hk F0 hma
        cases k with
        | zero =>
          unfold array64 at hma
          rw [show BitVec.ofNat 64 (0 * 8) = 0#64 from rfl, BitVec.add_zero]
          exact ⟨_, by fperm hma⟩
        | succ j =>
          unfold array64 at hma
          obtain ⟨Rk, hmk⟩ := ih (a + 8#64) j (by simpa using hk) (cell64 a v ⋆ F0)
            (by fperm hma)
          have haddr : a + 8#64 + BitVec.ofNat 64 (j * 8) = a + BitVec.ofNat 64 ((j + 1) * 8) := by
            rw [BitVec.add_assoc]; congr 1
            rw [show (j + 1) * 8 = 8 + j * 8 by omega, BitVec.ofNat_add]
          rw [haddr] at hmk; exact ⟨Rk, hmk⟩
    exact hget mpD limbs i hi (Ra ⋆ R) (by fperm hmArrL)

/-- Read-only total-safety spec for `lk_name_eq` over arbitrary `RoName`. -/
@[expose] def lkNameEqRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (m_ro : Mem 64) (ra rb : RoNameVal) (R : Mem 64 → Prop),
      RoName m_ro a ra ∧ RoName m_ro b rb ∧ (Eq m_ro ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private theorem gt_hdr_of_roCell64 {m_ro m : Mem 64} {p hdrW : BitVec 64} {R : Mem 64 → Prop}
    (hc : RoCell64 m_ro p hdrW) (hm : (Eq m_ro ⋆ R) m) :
    ∃ (hdr : LeanObjHdr) (R' : Mem 64 → Prop),
      hdr.tag.setWidth 32 = hdrTag hdrW ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ R') m := by
  let hdr : LeanObjHdr :=
    { rc := hdrW.setWidth 32
    , csSz := (hdrW >>> (32 : BitVec 64)).setWidth 16
    , other := (hdrW >>> (48 : BitVec 64)).setWidth 8
    , tag := (hdrW >>> (56 : BitVec 64)).setWidth 8 }
  have htw : hdr.toWord = hdrW := by
    dsimp only [hdr, LeanObjHdr.toWord]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      show (32 : BitVec 64).toNat = 32 from rfl, show (48 : BitVec 64).toNat = 48 from rfl,
      show (56 : BitVec 64).toNat = 56 from rfl]
    by_cases h32 : i < 32
    · simp [h32, hi, show i < 48 by omega, show i < 56 by omega]
    · by_cases h48 : i < 48
      · simp [h32, h48, hi, show i - 32 < 64 by omega, show i - 32 < 16 by omega,
          show 32 + (i - 32) = i by omega, show i < 56 by omega]
      · by_cases h56 : i < 56
        · simp [h32, h48, h56, hi, show ¬ (i - 32 < 16) by omega, show i - 48 < 64 by omega,
            show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
        · simp [h32, h48, h56, hi, show ¬ (i - 32 < 16) by omega, show ¬ (i - 48 < 8) by omega,
            show i - 56 < 64 by omega, show i - 56 < 8 by omega,
            show 56 + (i - 56) = i by omega]
  obtain ⟨R', hm'⟩ := gt_roCell64_lift hc hm
  rw [← htw, ← LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm'
  exact ⟨hdr, R', by rw [← gt_hdrTag_toWord, htw], hm'⟩

private theorem gt_lkNameHash_of_roName {m_ro m : Mem 64} {p : BitVec 64} {rn : RoNameVal}
    {R : Mem 64 → Prop} (h : RoName m_ro p rn) (hm : (Eq m_ro ⋆ R) m) {Q : Post [i64]} {X : XPost}
    (hQ : ∀ hv : BitVec 64, Q (hv, ()) m) : lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  cases rn with
  | anon => rw [h]; rw [ite_eq_left (by decide)]; exact hQ _
  | str _ _ hv =>
    rcases h with ⟨_, _, _, _, hev, _, _, _, _, hch, _, _⟩
    obtain ⟨Rh, hmh⟩ := gt_roCell64_lift hch hm
    rw [ite_eq_right (by unfold isTaggedScalar; simp [hev])]; exact ⟨hv, Rh, hmh, hQ hv⟩
  | num _ _ hv =>
    rcases h with ⟨_, _, _, _, hev, _, _, _, _, hch, _, _⟩
    obtain ⟨Rh, hmh⟩ := gt_roCell64_lift hch hm
    rw [ite_eq_right (by unfold isTaggedScalar; simp [hev])]; exact ⟨hv, Rh, hmh, hQ hv⟩

private theorem gt_lkObjTag_of_roName {m_ro m : Mem 64} {p : BitVec 64} {rn : RoNameVal}
    {R : Mem 64 → Prop} (h : RoName m_ro p rn) (hm : (Eq m_ro ⋆ R) m) {Q : Post [i32]} {X : XPost}
    (hQ : Q (match rn with | .anon => 0#32 | .str _ _ _ => 1#32 | .num _ _ _ => 2#32, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  dsimp only [lkObjTagSpec]
  cases rn with
  | anon => rw [h]; rw [ite_eq_left (by decide)]; exact hQ
  | str _ _ _ =>
    rcases h with ⟨hdrW, _, _, _, hev, ht, hcH, _⟩
    obtain ⟨hdr, R', hte, hmh⟩ := gt_hdr_of_roCell64 hcH hm
    rw [ite_eq_right (by unfold isTaggedScalar; simp [hev])]
    refine ⟨hdr, R', hmh, ?_⟩; rw [hte, ht]; exact hQ
  | num _ _ _ =>
    rcases h with ⟨hdrW, _, _, _, hev, ht, hcH, _⟩
    obtain ⟨hdr, R', hte, hmh⟩ := gt_hdr_of_roCell64 hcH hm
    rw [ite_eq_right (by unfold isTaggedScalar; simp [hev])]
    refine ⟨hdr, R', hmh, ?_⟩; rw [hte, ht]; exact hQ

theorem lk_name_eq_ro_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqRoSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqRoSpec) :
    ∀ xs m Q X, lkNameEqRoSpec xs m Q X → Func.wp Γ lk_name_eq.body xs m Q X := by
  dsimp [lk_name_eq]; rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨m_ro, ra0, rb0, R, ha0, hb0, hm, hQ⟩
  unfold Func.wp lk_name_eq_body
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × RoNameVal × RoNameVal)
      (fun s => (s.1, s.2.1, ())) (fun s => s.2.2.1.depth)
      (fun s => RoName m_ro s.1 s.2.2.1 ∧ RoName m_ro s.2.1 s.2.2.2)
      (fun _ => Eq m) emp
      (fun _L hL => hL (a0, b0, ra0, rb0) m ⟨ha0, hb0⟩ (by rw [sep_emp]))
      fun _L ⟨a, b, ra, rb⟩ m1 ⟨ha, hb⟩ hm1 ih => ?_
    rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at ha hb ⊢
    by_cases hab : a = b
    · subst hab; have hq1 := hQ 1#32 (Or.inr rfl); clear ih; sym => fsteps; ftactic => exact hq1
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
      refine gt_lkNameHash_of_roName ha hm fun hA => ?_
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine gt_lkNameHash_of_roName hb hm fun hB => ?_
        by_cases hheq : hA = hB
        · subst hheq; sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine gt_lkObjTag_of_roName ha hm ?_
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
              refine gt_lkObjTag_of_roName hb hm ?_
              cases ra with
              | anon =>
                cases rb with
                | anon =>
                  have hq1 := hQ 1#32 (Or.inr rfl); clear ih; sym => fsteps; ftactic => exact hq1
                | str _ _ _ | num _ _ _ =>
                  have hq0 := hQ 0#32 (Or.inl rfl); clear ih; sym => fsteps; ftactic => exact hq0
              | str pa sa _ =>
                cases rb with
                | anon | num _ _ _ =>
                  have hq0 := hQ 0#32 (Or.inl rfl); clear ih; sym => fsteps; ftactic => exact hq0
                | str pb sb _ =>
                  rcases ha with ⟨_, ppa, spa, _, _, _, _, hpa, hsa, _, hppa, hssa⟩
                  rcases hb with ⟨_, ppb, spb, _, _, _, _, hpb, hsb, _, hppb, hssb⟩
                  obtain ⟨Fpa, hcpa⟩ := gt_roCell64_lift hpa hm
                  obtain ⟨Fsa, hcsa⟩ := gt_roCell64_lift hsa hm
                  obtain ⟨Fpb, hcpb⟩ := gt_roCell64_lift hpb hm
                  obtain ⟨Fsb, hcsb⟩ := gt_roCell64_lift hsb hm
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨spa, Fsa,
                      by simpa [show a + 8#64 + 8#64 = a + 16#64 by bv_omega] using hcsa, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨spb, Fsb,
                        by simpa [show b + 8#64 + 8#64 = b + 16#64 by bv_omega] using hcsb, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hStrEq
                        dsimp only [vals, Arg.val, lkStringEqRoSpec]
                        by_cases hsp : spa = spb
                        · rw [ite_eq_left hsp]; sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨ppa, Fpa, by simpa using hcpa, ?_⟩
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet
                              dsimp only [vals, Arg.val, lkCtorGetSpec]
                              refine ⟨ppb, Fpb, by simpa using hcpb, ?_⟩
                              exact ih (ppa, ppb, pa, pb) m (by dsimp only [RoNameVal.depth]; omega)
                                ⟨hppa, hppb⟩ (by rw [sep_emp])
                        · rw [ite_eq_right hsp]
                          refine ⟨m_ro, sa, sb, R, hssa, hssb, hm, fun r hr => ?_⟩
                          rcases hr with rfl | rfl
                          · have hq0 := hQ 0#32 (Or.inl rfl); clear ih
                            sym => fsteps; ftactic => exact hq0
                          · sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet
                              dsimp only [vals, Arg.val, lkCtorGetSpec]
                              refine ⟨ppa, Fpa, by simpa using hcpa, ?_⟩
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                refine ⟨ppb, Fpb, by simpa using hcpb, ?_⟩
                                exact ih (ppa, ppb, pa, pb) m
                                  (by dsimp only [RoNameVal.depth]; omega)
                                  ⟨hppa, hppb⟩ (by rw [sep_emp])
              | num pa na _ =>
                cases rb with
                | anon | str _ _ _ =>
                  have hq0 := hQ 0#32 (Or.inl rfl); clear ih; sym => fsteps; ftactic => exact hq0
                | num pb nb _ =>
                  rcases ha with ⟨_, ppa, npa, _, _, _, _, hpa, hna, _, hppa, hnaRo⟩
                  rcases hb with ⟨_, ppb, npb, _, _, _, _, hpb, hnb, _, hppb, hnbRo⟩
                  obtain ⟨Fpa, hcpa⟩ := gt_roCell64_lift hpa hm
                  obtain ⟨Fna, hcna⟩ := gt_roCell64_lift hna hm
                  obtain ⟨Fpb, hcpb⟩ := gt_roCell64_lift hpb hm
                  obtain ⟨Fnb, hcnb⟩ := gt_roCell64_lift hnb hm
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨npa, Fna,
                      by simpa [show a + 8#64 + 8#64 = a + 16#64 by bv_omega] using hcna, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                      refine ⟨npb, Fnb,
                        by simpa [show b + 8#64 + 8#64 = b + 16#64 by bv_omega] using hcnb, ?_⟩
                      sym => fsteps_nogrp; ftactic =>
                        apply wp_call_of_spec; apply hNatBeq
                        dsimp only [vals, Arg.val, lkNatBeqRoSpec]
                        by_cases hnp : npa = npb
                        · rw [ite_eq_left hnp]; sym => fsteps_nogrp; ftactic =>
                            apply wp_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            refine ⟨ppa, Fpa, by simpa using hcpa, ?_⟩
                            sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet
                              dsimp only [vals, Arg.val, lkCtorGetSpec]
                              refine ⟨ppb, Fpb, by simpa using hcpb, ?_⟩
                              exact ih (ppa, ppb, pa, pb) m (by dsimp only [RoNameVal.depth]; omega)
                                ⟨hppa, hppb⟩ (by rw [sep_emp])
                        · rw [ite_eq_right hnp]
                          refine ⟨na, nb, gt_roNat_to_upNatAt hnaRo hm,
                            gt_roNat_to_upNatAt hnbRo hm, ?_⟩
                          by_cases heqN : na = nb
                          · rw [ite_eq_left heqN]; sym => fsteps_nogrp; ftactic =>
                              apply wp_call_of_spec; apply hGet
                              dsimp only [vals, Arg.val, lkCtorGetSpec]
                              refine ⟨ppa, Fpa, by simpa using hcpa, ?_⟩
                              sym => fsteps_nogrp; ftactic =>
                                apply wp_call_of_spec; apply hGet
                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                refine ⟨ppb, Fpb, by simpa using hcpb, ?_⟩
                                exact ih (ppa, ppb, pa, pb) m
                                  (by dsimp only [RoNameVal.depth]; omega)
                                  ⟨hppa, hppb⟩ (by rw [sep_emp])
                          · rw [ite_eq_right heqN]
                            have hq0 := hQ 0#32 (Or.inl rfl); clear ih
                            sym => fsteps; ftactic => exact hq0
        · have hq0 := hQ 0#32 (Or.inl rfl); clear ih; sym => fsteps; ftactic => exact hq0

/-- `RoName`-generalized local env lookup contract for `lk_sf_env_find_local`. -/
@[expose] def lkSfEnvFindLocalRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#64, ()) m
    else ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
      (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1) m ∧
      if cap ≠ 0#64 ∧ es ≠ 0#64 then
        ∃ (m_ro : Mem 64) (slots : List LkEnvSlot) (rnm : RoNameVal) (Rs Rro : Mem 64 → Prop),
          (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
          slots.length = cap.toNat ∧
          (lkEnvSlots es slots ⋆ Rs) m ∧ (Eq m_ro ⋆ Rro) m ∧
          RoName m_ro name rnm ∧
          (∀ s ∈ slots, (s.state &&& 3#64) = 1#64 → ∃ snm : RoNameVal, RoName m_ro s.name snm) ∧
          Q (0#64, ()) m ∧
          (∀ s ∈ slots, (s.state &&& 3#64) = 1#64 → Q (s.cinfo, ()) m)
      else Q (0#64, ()) m

theorem lkSfEnvFindLocalRoSpec_mono : SpecMono lkSfEnvFindLocalRoSpec := by
  rintro ⟨_, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkSfEnvFindLocalRoSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ name = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨es, cap, R1, hm1, hbr⟩; refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr ⊢
    rcases hbr with ⟨m_ro, slots, rnm, Rs, Rro, h1, h2, h3, h4, h5, h6, h7, hq0, hqs⟩
    exact ⟨m_ro, slots, rnm, Rs, Rro, h1, h2, h3, h4, h5, h6, h7, hi _ _ hq0,
      fun s hs hst => hi _ _ (hqs s hs hst)⟩
  · rw [ite_eq_right hloc] at hbr ⊢; exact hi _ _ hbr

private theorem gt_bv64_and_mask_lt {cap : BitVec 64} (hcap0 : cap ≠ 0#64)
    (_hpow : (cap &&& (cap - 1#64)) = 0#64) (x : BitVec 64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat :=
    Classical.byContradiction fun h0 => hcap0 (BitVec.eq_of_toNat_eq (by simp; omega))
  have hle : (x &&& (cap - 1#64)).toNat ≤ (cap - 1#64).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
  omega

private theorem gt_bv64_mul32_eq (idx : BitVec 64) (hlt : idx.toNat < 2 ^ 59) :
    idx * 32#64 = BitVec.ofNat 64 (idx.toNat * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32#64 : BitVec 64).toNat = 32 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem lk_sf_env_find_local_ro_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkSfEnvFindLocalRoSpec xs m Q X →
      Func.wp Γ lk_sf_env_find_local.body xs m Q X := by
  dsimp [lk_sf_env_find_local]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_sf_env_find_local_body; dsimp only [lkSfEnvFindLocalRoSpec] at hspec
  by_cases hbad : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases he0 : env = 0#64; · subst he0; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hbad] at hspec; have ⟨he0, hn0⟩ := not_or.mp hbad
  rcases hspec with ⟨es, cap, R1, hm1, hbr⟩
  by_cases hloc : cap ≠ 0#64 ∧ es ≠ 0#64
  · rw [ite_eq_left hloc] at hbr
    rcases hbr with ⟨m_ro, slots, rnm, Rs, Rro, hpow, hclt, hslen, hms, hmRo, hQnm, hSro, hq0, hqs⟩
    have hcap0 := hloc.1; have hes0 := hloc.2
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_J, ⟨⟩⟩ ⟨hJ, _⟩; dsimp only [Blocks.get] at hJ
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
        refine gt_lkNameHash_of_roName hQnm hmRo fun h0 => ?_
        let mask := cap - 1#64
        have hFall : Q (0#64, ()) m → _J () m := fun hF => by
          apply hJ; sym => fsteps; ftactic => exact hF
        sym => fsteps_nogrp; ftactic =>
          rintro ⟨_Jbr, ⟨⟩⟩ ⟨hJbr, _⟩; dsimp only [Blocks.get] at hJbr
          have hBreak : ∀ a b, Q (0#64, ()) m → _Jbr (a, b, ()) m :=
            fun a b hF => hJbr (a, b, ()) m (hFall hF)
          refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
            (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
            (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat)
            (fun _ => Eq m) emp
            (fun _L hL => hL (h0 &&& mask, 0#64) m
              ⟨gt_bv64_and_mask_lt hcap0 hpow h0, Nat.zero_le _⟩ (by rw [sep_emp]))
            fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
          rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
          by_cases hslt : step.toNat < cap.toNat
          · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
            have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hm32 := gt_bv64_mul32_eq idx (by omega)
            have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
            have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
                (lkEnvSlots es (slots.take idx.toNat) ⋆
                 lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
                   (slots.drop (idx.toNat + 1)) ⋆ Rs)) m := by
              rw [hm32]; rw [hsp] at hms; framecalc using hms
            unfold LkEnvSlot.atPtr at hmSlot
            have hNext : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m :=
              ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; rw [hs1]; omega)
                ⟨gt_bv64_and_mask_lt hcap0 hpow _, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
            by_cases hst0 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
            · have hgo := hBreak idx step hq0; clear ih hBreak hFall hJ hJbr hNext; sym => fsteps
            · by_cases hst1 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
                  (slots[idx.toNat]'(by omega)).hash = h0
              · rcases hst1 with ⟨hs1eq, hheq⟩
                have hmemS : slots[idx.toNat]'(by omega) ∈ slots := List.getElem_mem _
                obtain ⟨snm, hSnm⟩ := hSro _ hmemS hs1eq
                have hqCur := hqs _ hmemS hs1eq
                by_cases hptrEq : (slots[idx.toNat]'(by omega)).name = name
                · clear ih hBreak hFall hJ hJbr hNext; sym => fsteps; ftactic => exact hqCur
                · clear ih hBreak hFall hJ hJbr
                  sym => fsteps; ftactic =>
                    apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqRoSpec]
                    refine ⟨m_ro, snm, rnm, Rro, hSnm, hQnm, hmRo, fun r hr => ?_⟩
                    rcases hr with rfl | rfl
                    · sym => fsteps
                    · sym => fsteps; ftactic => exact hqCur
              · clear ih hBreak hFall hJ hJbr
                by_cases hs1eq : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
                · have hneH : (slots[idx.toNat]'(by omega)).hash ≠ h0 :=
                    fun hh => hst1 ⟨hs1eq, hh⟩
                  sym => fsteps
                · sym => fsteps
          · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
            have hgo := hBreak idx step hq0; clear ih hBreak hFall hJ hJbr; sym => fsteps
  · rw [ite_eq_right hloc] at hbr
    by_cases hc : cap = 0#64
    · subst hc; sym => fsteps
    · have hes : es = 0#64 := Classical.byContradiction fun hne => hloc ⟨hc, hne⟩
      subst hes; sym => fsteps

/-- `RoName`-generalized entry-state lookup contract for `lk_env_find_entry_state`. -/
@[expose] def lkEnvFindEntryStateRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, env, name, ()) m Q _ =>
    if env = 0#64 ∨ name = 0#64 then Q (0#64, ()) m
    else ∃ (upEnv : BitVec 64) (Ru : Mem 64 → Prop),
      (cell64 (env + 48#64) upEnv ⋆ Ru) m ∧
      if upEnv ≠ 0#64 then Q (0#64, ()) m
      else ∃ (es cap : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 env es ⋆ cell64 (env + 8#64) cap ⋆ R1) m ∧
        if cap = 0#64 ∨ es = 0#64 then Q (0#64, ()) m
        else ∃ (m_ro : Mem 64) (slots : List LkEnvSlot) (rnm : RoNameVal) (Rs Rro : Mem 64 → Prop),
          (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 ∧
          slots.length = cap.toNat ∧
          (lkEnvSlots es slots ⋆ Rs) m ∧ (Eq m_ro ⋆ Rro) m ∧
          RoName m_ro name rnm ∧
          (∀ s ∈ slots, (s.state &&& 3#64) = 1#64 → ∃ snm : RoNameVal, RoName m_ro s.name snm) ∧
          ∀ st : BitVec 64, Q (st, ()) m

theorem lkEnvFindEntryStateRoSpec_mono : SpecMono lkEnvFindEntryStateRoSpec := by
  rintro ⟨_, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi; dsimp only [lkEnvFindEntryStateRoSpec] at h ⊢
  by_cases h0 : env = 0#64 ∨ name = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, Ru, hmu, hbr⟩; refine ⟨up, Ru, hmu, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢; rcases hbr with ⟨es, cap, R1, hm1, hbr2⟩
  refine ⟨es, cap, R1, hm1, ?_⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64; · rw [ite_eq_left hce] at hbr2 ⊢; exact hi _ _ hbr2
  rw [ite_eq_right hce] at hbr2 ⊢
  rcases hbr2 with ⟨m_ro, slots, rnm, Rs, Rro, h1, h2, h3, h4, h5, h6, h7, hq⟩
  exact ⟨m_ro, slots, rnm, Rs, Rro, h1, h2, h3, h4, h5, h6, h7, fun st => hi _ _ (hq st)⟩

theorem lk_env_find_entry_state_ro_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hEq : Γ.Has "lk_name_eq" lkNameEqRoSpec) :
    ∀ xs m Q X, lkEnvFindEntryStateRoSpec xs m Q X →
      Func.wp Γ lk_env_find_entry_state.body xs m Q X := by
  dsimp [lk_env_find_entry_state]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_find_entry_state_body; dsimp only [lkEnvFindEntryStateRoSpec] at h
  by_cases h0 : env = 0#64 ∨ name = 0#64
  · rw [ite_eq_left h0] at h
    rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases he : env = 0#64; · subst he; sym => fsteps
      sym => fsteps
  rw [ite_eq_right h0] at h; have ⟨he0, hn0⟩ := not_or.mp h0
  rcases h with ⟨up, Ru, hmu, hbr⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr; sym => fsteps
  rw [ite_eq_right hup] at hbr; have hup0 : up = 0#64 := Classical.not_not.mp hup; subst hup0
  rcases hbr with ⟨es, cap, R1, hm1, hbr2⟩
  by_cases hce : cap = 0#64 ∨ es = 0#64
  · rw [ite_eq_left hce] at hbr2
    rcases hce with rfl | rfl
    · sym => fsteps
    · by_cases hc : cap = 0#64; · subst hc; sym => fsteps
      sym => fsteps
  rw [ite_eq_right hce] at hbr2; have ⟨hcap0, hes0⟩ := not_or.mp hce
  rcases hbr2 with ⟨m_ro, slots, rnm, Rs, Rro, hpow, hclt, hslen, hms, hmRo, hQnm, hSro, hQall⟩
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
    refine gt_lkNameHash_of_roName hQnm hmRo fun h0 => ?_
    let mask := cap - 1#64
    sym => fsteps_nogrp; ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun s => (s.1, s.2, ())) (fun s => cap.toNat - s.2.toNat)
        (fun s => s.1.toNat < cap.toNat ∧ s.2.toNat ≤ cap.toNat)
        (fun _ => Eq m) emp
        (fun _L hL => hL (h0 &&& mask, 0#64) m
          ⟨gt_bv64_and_mask_lt hcap0 hpow h0, Nat.zero_le _⟩ (by rw [sep_emp]))
        fun _L ⟨idx, step⟩ m1 ⟨hilt, hsle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1; dsimp only [Blocks.get] at hilt hsle ⊢
      by_cases hslt : step.toNat < cap.toNat
      · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
        have hs1 : (step + 1#64).toNat = step.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hm32 := gt_bv64_mul32_eq idx (by omega)
        have hsp := lkEnvSlots_split es slots idx.toNat (by omega)
        have hmSlot : ((slots[idx.toNat]'(by omega)).atPtr (es + idx * 32#64) ⋆
            (lkEnvSlots es (slots.take idx.toNat) ⋆
             lkEnvSlots (es + BitVec.ofNat 64 ((idx.toNat + 1) * 32))
               (slots.drop (idx.toNat + 1)) ⋆ Rs)) m := by
          rw [hm32]; rw [hsp] at hms; framecalc using hms
        unfold LkEnvSlot.atPtr at hmSlot
        have hNext : _L ((idx + 1#64) &&& mask, step + 1#64, ()) m :=
          ih ((idx + 1#64) &&& mask, step + 1#64) m (by dsimp only; rw [hs1]; omega)
            ⟨gt_bv64_and_mask_lt hcap0 hpow _, by dsimp only; rw [hs1]; omega⟩ (by rw [sep_emp])
        by_cases hst0 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 0#64
        · have hq0 := hQall 0#64; clear ih hNext; sym => fsteps; ftactic => exact hq0
        · by_cases hst1 : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64 ∧
              (slots[idx.toNat]'(by omega)).hash = h0
          · rcases hst1 with ⟨hs1eq, hheq⟩
            have hmemS : slots[idx.toNat]'(by omega) ∈ slots := List.getElem_mem _
            obtain ⟨snm, hSnm⟩ := hSro _ hmemS hs1eq
            have hqCur := hQall (slots[idx.toNat]'(by omega)).state
            by_cases hptrEq : (slots[idx.toNat]'(by omega)).name = name
            · clear ih hNext; sym => fsteps; ftactic => exact hqCur
            · clear ih; sym => fsteps; ftactic =>
                apply wp_call_of_spec; apply hEq; dsimp only [vals, Arg.val, lkNameEqRoSpec]
                refine ⟨m_ro, snm, rnm, Rro, hSnm, hQnm, hmRo, fun r hr => ?_⟩
                rcases hr with rfl | rfl
                · sym => fsteps
                · sym => fsteps; ftactic => exact hqCur
          · clear ih
            by_cases hs1eq : ((slots[idx.toNat]'(by omega)).state &&& 3#64) = 1#64
            · have hneH : (slots[idx.toNat]'(by omega)).hash ≠ h0 := fun hh => hst1 ⟨hs1eq, hh⟩
              sym => fsteps
            · sym => fsteps
      · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
        have hq0 := hQall 0#64; clear ih; sym => fsteps; ftactic => exact hq0

/-- `RoName`-generalized clean-bit query contract for `lk_env_is_entry_clean`. -/
@[expose] def lkEnvIsEntryCleanRoSpec : Spec [i64, i64, i64] [i32] :=
  fun (pool, env, name, ()) m Q _ =>
    lkCps lkEnvCleanValidSpec (env, ()) (fun (cv, ()) m1 =>
      if cv = 0#32 then Q (0#32, ()) m1
      else lkCps lkEnvFindEntryStateRoSpec (pool, env, name, ()) (fun (st, ()) m2 =>
        Q (if (st &&& 0x0000000100000000#64) ≠ 0#64 then 1#32 else 0#32, ()) m2) m1) m

theorem lkEnvIsEntryCleanRoSpec_mono : SpecMono lkEnvIsEntryCleanRoSpec := by
  rintro ⟨pool, env, name, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkEnvIsEntryCleanRoSpec, lkCps] at h ⊢
  refine lkEnvCleanValidSpec_mono _ _ _ _ _ _ h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hcv] at h1 ⊢
  exact lkEnvFindEntryStateRoSpec_mono _ _ _ _ _ _ h1 fun _ _ h2 => hi _ _ h2

theorem lk_env_is_entry_clean_ro_wp (Γ : Env)
    (hCv : Γ.Has "lk_env_clean_valid" lkEnvCleanValidSpec)
    (hFs : Γ.Has "lk_env_find_entry_state" lkEnvFindEntryStateRoSpec) :
    ∀ xs m Q X, lkEnvIsEntryCleanRoSpec xs m Q X →
      Func.wp Γ lk_env_is_entry_clean.body xs m Q X := by
  dsimp [lk_env_is_entry_clean]; rintro ⟨pool, env, name, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_env_is_entry_clean_body; dsimp only [lkEnvIsEntryCleanRoSpec] at h
  refine wp_call_m hCv lkEnvCleanValidSpec_mono h fun ⟨cv, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv] at h1; subst hcv; sym => fsteps
  rw [ite_eq_right hcv] at h1; sym => fsteps; ftactic =>
    refine wp_call_m hFs lkEnvFindEntryStateRoSpec_mono h1 fun ⟨st, ⟨⟩⟩ m2 h2 => ?_
    dsimp only at h2 ⊢
    by_cases hcl : (st &&& 0x0000000100000000#64) ≠ 0#64
    · rw [ite_eq_left hcl] at h2; sym => fsteps
    · rw [ite_eq_right hcl] at h2
      have hcl0 : (st &&& 0x0000000100000000#64) = 0#64 := Classical.not_not.mp hcl; sym => fsteps

private theorem gt_lkNameMod_sub_core : List.Sublist lkNameMod.fns lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod]
  exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)

private theorem gt_rtCoreEnv_sub6 {c dl e sc wp dec : List Fn}
    (hC : List.Sublist c lkCoreFullMod.fns) (hDl : List.Sublist dl Env.Decl.lkDecl_fns)
    (hE : List.Sublist e lkSfEnvLocalCore_fns) (hS : List.Sublist sc lkStd3CleanCache_fns)
    (hW : List.Sublist wp lkWpHookMod.fns) (hD : List.Sublist dec lkSfDecodeLayer1_fns) :
    List.Sublist (c ++ dl ++ e ++ sc ++ wp ++ dec) lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 := ((hC.append hDl).append hE).append (List.nil_sublist lkSfEnvLocalRt_fns)
  have h2 := ((((h1.append hS).append (List.nil_sublist lkWhnfCore_fns)).append
    (List.nil_sublist lkC0pp1Util_fns)).append (List.nil_sublist lkRbMap_fns)).append
    (List.nil_sublist lkSfBufferCore_fns)
  have h3 := ((((h2.append (List.nil_sublist Core.ExprMap.lkExprMap_fns)).append
    (List.nil_sublist TypeChecker.LocalCtx.lkLocalCtx_fns)).append
    (List.nil_sublist Env.Quot.lkQuot_fns)).append hW).append hD
  simpa only [List.append_nil, List.nil_append, List.append_assoc] using h3

theorem sfCanonΓL1_has_string_eq_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_eq" lkStringEqRoSpec := by
  have hObj : List.Sublist [lk_string_size, lk_string_byte_at] lkObj_fns :=
    gt_sublist_filter (fun f => f.name == "lk_string_size" || f.name == "lk_string_byte_at") rfl
  have hNm : List.Sublist [lk_string_eq] lkName_fns :=
    gt_sublist_filter (·.name == "lk_string_eq") rfl
  have h1 : List.Sublist [lk_string_size, lk_string_byte_at] lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (List.nil_sublist c0MultiHeapMod.fns).append (List.nil_sublist lkMpzLimbPrims)
    simpa only [List.nil_append, List.append_nil] using (hL.append hObj).append (List.nil_sublist _)
  have hCore : List.Sublist [lk_string_size, lk_string_byte_at, lk_string_eq] lkCoreFullMod.fns :=
    (h1.append hNm).trans gt_lkNameMod_sub_core
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_string_size, lk_string_byte_at])
    (f := lk_string_eq)
    (by have h := gt_rtCoreEnv_sub6 hCore (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_string_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_string_eq_ro_wp _ (sfCanonΓL1_has_string_size ro hnd)
      (sfCanonΓL1_has_string_byte_at ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_name_eq_ro_gen (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_eq" lkNameEqRoSpec := by
  have hObj : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    gt_sublist_filter (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hMpz : List.Sublist [lk_nat_beq] lkMpz_fns :=
    gt_sublist_filter (·.name == "lk_nat_beq") rfl
  have hNm : List.Sublist [lk_string_eq, lk_name_hash, lk_name_eq] lkName_fns :=
    gt_sublist_filter (fun f =>
      f.name == "lk_string_eq" || f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have h1 : List.Sublist ([lk_obj_tag, lk_ctor_get] ++ [lk_nat_beq]) lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    have hL := (List.nil_sublist c0MultiHeapMod.fns).append (List.nil_sublist lkMpzLimbPrims)
    simpa only [List.nil_append] using (hL.append hObj).append hMpz
  have hCore : List.Sublist
      [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash, lk_name_eq]
      lkCoreFullMod.fns := by
    simpa only [List.cons_append, List.nil_append] using (h1.append hNm).trans gt_lkNameMod_sub_core
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_obj_tag, lk_ctor_get, lk_nat_beq, lk_string_eq, lk_name_hash])
    (f := lk_name_eq)
    (by have h := gt_rtCoreEnv_sub6 hCore (List.nil_sublist _) (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_name_eq_ro_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd) (FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd)
      (sfCanonΓL1_has_string_eq_ro ro hnd) (sfCanonΓL1_has_nat_beq_ro ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_sf_env_find_local_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_env_find_local" lkSfEnvFindLocalRoSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    gt_sublist_filter (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns :=
    ((List.nil_sublist lkMpzBridgeMod.fns).append hNm).trans gt_lkNameMod_sub_core
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    gt_sublist_filter (·.name == "lk_sf_env_find_local") rfl
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_sf_env_find_local)
    (by have h := gt_rtCoreEnv_sub6 hCore (List.nil_sublist _) hEnv (List.nil_sublist _)
          (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_env_find_local_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_env_find_local_ro_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_name_eq_ro_gen ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_find_entry_state_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_find_entry_state" lkEnvFindEntryStateRoSpec := by
  have hNm : List.Sublist [lk_name_hash, lk_name_eq] lkName_fns :=
    gt_sublist_filter (fun f => f.name == "lk_name_hash" || f.name == "lk_name_eq") rfl
  have hCore : List.Sublist [lk_name_hash, lk_name_eq] lkCoreFullMod.fns :=
    ((List.nil_sublist lkMpzBridgeMod.fns).append hNm).trans gt_lkNameMod_sub_core
  have hScF : List.Sublist [lk_env_find_entry_state] lkStd3CleanFlags_fns :=
    gt_sublist_filter (·.name == "lk_env_find_entry_state") rfl
  have hSc : List.Sublist [lk_env_find_entry_state] lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_name_hash, lk_name_eq])
    (f := lk_env_find_entry_state)
    (by have h := gt_rtCoreEnv_sub6 hCore (List.nil_sublist _) (List.nil_sublist _) hSc
          (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_env_find_entry_state_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_find_entry_state_ro_wp _ (sfCanonΓL1_has_name_hash ro hnd)
      (sfCanonΓL1_has_name_eq_ro_gen ro hnd) xs m Q _ hs)

theorem sfCanonΓL1_has_env_is_entry_clean_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_env_is_entry_clean" lkEnvIsEntryCleanRoSpec := by
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean]
      lkStd3CleanFlags_fns :=
    gt_sublist_filter (fun f => f.name == "lk_env_clean_valid" ||
      f.name == "lk_env_find_entry_state" || f.name == "lk_env_is_entry_clean") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_find_entry_state, lk_env_is_entry_clean]
      lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact sfL1_has_of_sub_d2 ro hnd (callees := [lk_env_clean_valid, lk_env_find_entry_state])
    (f := lk_env_is_entry_clean)
    (by have h := gt_rtCoreEnv_sub6 (List.nil_sublist _) (List.nil_sublist _) (List.nil_sublist _)
          hSc (List.nil_sublist _) (List.nil_sublist _)
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_env_is_entry_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_env_is_entry_clean_ro_wp _ (sfCanonΓL1_has_env_clean_valid_full ro hnd)
      (sfCanonΓL1_has_env_find_entry_state_ro ro hnd) xs m Q _ hs)

/-- `RoName`-native `LkSfStd3Specs` bundle wired directly to REAL `SF-E2c` callees (`0` mocks!). -/
@[expose] def lkSfStd3RoSpecs : LkSfStd3Specs where
  S_isPtr := lkRoIsPtrSpec
  S_isGnd := lkRoExprIsGroundSpec
  S_cleanValid := lkEnvCleanValidSpec
  S_cget := lkRoCtorGetSpec
  S_isClean := lkEnvIsEntryCleanRoSpec
  S_mal := c0MheapMallocSpec
  S_free := c0MheapFreeSpec
  S_scan := lkRoScanExprStkSpec
  S_find := lkSfEnvFindLocalRoSpec
  S_safe := lkRoCinfoIsSafeDeclSpec
  S_cinm := lkCinfoCValFieldSpec 0
  S_neq := lkRoNameEqSpec
  S_tag := lkRoObjTagSpec
  S_canonAx := lkSfCheckCanonStd3AxiomRoSpec
  S_quot := lkRoNameIsStdQuotSpec
  S_scanCi := lkSfDfsScanCinfoRealSpec

/-- Zero-mock `RoName`-native contract for REAL compiled `lk_sf_check_expr_std3` in `sfCanonΓL1`! -/
@[expose] def lkSfCheckExprStd3RoSpec : Spec [i64, i64, i64] [i32] :=
  lkSfCheckExprStd3Spec lkSfStd3RoSpecs

end

private theorem gt_roExprIsGroundSpec_mono : SpecMono lkRoExprIsGroundSpec := by
  rintro ⟨o, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨hdr, R, h1, h2, hm, h3, hq⟩ | ⟨hdr, d, R, h1, h2, hm, h3, hq⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hdr, R, h1, h2, hm, h3, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨hdr, d, R, h1, h2, hm, h3, hi _ _ hq⟩)

private theorem gt_roNameEqSpec_mono : SpecMono lkRoNameEqSpec :=
  fun _ _ _ _ _ _ ⟨mr, a, b, R, h1, h2, hm, hk⟩ hi =>
    ⟨mr, a, b, R, h1, h2, hm, fun r x y z => hi _ _ (hk r x y z)⟩

private theorem gt_roNameIsStdQuotSpec_mono : SpecMono lkRoNameIsStdQuotSpec :=
  fun _ _ _ _ _ _ ⟨mr, nm, R, h1, hm, hq⟩ hi => ⟨mr, nm, R, h1, hm, hi _ _ hq⟩

private theorem gt_roCinfoIsSafeDeclSpec_mono : SpecMono lkRoCinfoIsSafeDeclSpec :=
  fun _ _ _ _ _ _ ⟨mr, ci, qk, R, h1, h2, hm, hq⟩ hi => ⟨mr, ci, qk, R, h1, h2, hm, hi _ _ hq⟩

private theorem gt_cinfoNameSpec_mono : SpecMono (lkCinfoCValFieldSpec 0) :=
  fun _ _ _ _ _ _ ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hq⟩ hi =>
    ⟨vp, cv, v, R1, R2, R3, h1, h2, h3, hi _ _ hq⟩

private theorem gt_canonAxRoSpec_mono : SpecMono lkSfCheckCanonStd3AxiomRoSpec := by
  rintro ⟨ciO, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  rcases h with ⟨h1, hq⟩ | ⟨mr, hd, R, h1, h2, h3, h4, hm, hq⟩ | ⟨mr, cv, iu, R, h1, hm, hk⟩
  · exact Or.inl ⟨h1, hi _ _ hq⟩
  · exact Or.inr (Or.inl ⟨mr, hd, R, h1, h2, h3, h4, hm, hi _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨mr, cv, iu, R, h1, hm, fun r a b c => hi _ _ (hk r a b c)⟩)

private theorem gt_roScanExprStkSpec_mono : SpecMono lkRoScanExprStkSpec :=
  fun _ _ _ _ _ _ ⟨mr, a, b, c, d, e, f, g, h, i, j, s, v, w, se, vn, R,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, hm, hk⟩ hi =>
    ⟨mr, a, b, c, d, e, f, g, h, i, j, s, v, w, se, vn, R,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, hm,
      fun s1 e1 v1 sw vw ww vn1 m' x1 x2 x3 x4 x5 x6 x7 x8 hm' =>
        hi _ _ (hk s1 e1 v1 sw vw ww vn1 m' x1 x2 x3 x4 x5 x6 x7 x8 hm')⟩

private theorem gt_roEnqueueCinfoNamesSpec_mono : SpecMono lkRoEnqueueCinfoNamesSpec :=
  fun _ _ _ _ _ _ ⟨mr, ci, vw, vl, vn, R, h1, h2, h3, h4, h5, hm, hk⟩ hi =>
    ⟨mr, ci, vw, vl, vn, R, h1, h2, h3, h4, h5, hm,
      fun r vw' vl' vn' m' a b c d e hm' => hi _ _ (hk r vw' vl' vn' m' a b c d e hm')⟩

private theorem gt_roPushCinfoExprsSpec_mono : SpecMono lkRoPushCinfoExprsSpec :=
  fun _ _ _ _ _ _ ⟨mr, ci, tv, ws, sp0, R, h1, h2, h3, h4, h5, hm, hk⟩ hi =>
    ⟨mr, ci, tv, ws, sp0, R, h1, h2, h3, h4, h5, hm,
      fun r ws' sp1 m' a b c hm' => hi _ _ (hk r ws' sp1 m' a b c hm')⟩

private theorem gt_seenFindSpec_mono : SpecMono (lkSfSeenFindSpec lkRoNameEqSpec) := by
  have hlp : ∀ seen nm sl idx xs m (K1 K2 : Post [i64]), (∀ r m', K1 r m' → K2 r m') →
      lkSfSeenFindLoopSpec lkRoNameEqSpec seen nm sl idx xs m K1 →
      lkSfSeenFindLoopSpec lkRoNameEqSpec seen nm sl idx xs m K2 := by
    intro seen nm sl idx xs; induction xs generalizing idx with
    | nil => intro m K1 K2 hi h; exact hi _ _ h
    | cons x xs ih =>
      intro m K1 K2 hi ⟨hc, hbr⟩; refine ⟨hc, ?_⟩
      by_cases hx : x = nm; · rw [ite_eq_left hx] at hbr ⊢; exact hi _ _ hbr
      rw [ite_eq_right hx] at hbr ⊢
      refine gt_roNameEqSpec_mono _ _ _ _ _ _ hbr fun ⟨eq, ⟨⟩⟩ m' h' => ?_; dsimp only at h' ⊢
      by_cases he : eq ≠ 0#32; · rw [ite_eq_left he] at h' ⊢; exact hi _ _ h'
      · rw [ite_eq_right he] at h' ⊢; exact ih (idx + 1) m' K1 K2 hi h'
  rintro ⟨seen, sl, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨xs, h1, h2, hlp0⟩ hi
  exact ⟨xs, h1, h2, hlp seen nm sl 0 xs m Q1 Q2 hi hlp0⟩

private theorem gt_dfsPushDepsSpec_mono :
    SpecMono (lkSfDfsPushDepsSpec (lkSfSeenFindSpec lkRoNameEqSpec)) := by
  have hlp : ∀ raw vl fuel sl ds k m (K1 K2 : Post [i32]), (∀ r m', K1 r m' → K2 r m') →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSpec) raw vl fuel sl ds k m K1 →
      lkSfDfsPushLoopSpec (lkSfSeenFindSpec lkRoNameEqSpec) raw vl fuel sl ds k m K2 := by
    intro raw vl fuel; induction fuel with
    | zero => intro sl ds k m K1 K2 hi ⟨hu, os, od, Rw, hmw, hk⟩
              exact ⟨hu, os, od, Rw, hmw, fun m' hm' => hi _ _ (hk m' hm')⟩
    | succ f ih =>
      intro sl ds k m K1 K2 hi h; dsimp only [lkSfDfsPushLoopSpec] at h ⊢
      by_cases hu : k.ult vl = false
      · rw [ite_eq_left hu] at h ⊢; rcases h with ⟨os, od, Rw, hmw, hk⟩
        exact ⟨os, od, Rw, hmw, fun m' hm' => hi _ _ (hk m' hm')⟩
      rw [ite_eq_right hu] at h ⊢; rcases h with ⟨dep, Rd, hmd, hsf⟩
      refine ⟨dep, Rd, hmd, gt_seenFindSpec_mono _ _ _ _ _ _ hsf fun ⟨j, ⟨⟩⟩ m1 h1 => ?_⟩
      dsimp only at h1 ⊢
      by_cases hj : j.ult sl = true
      · rw [ite_eq_left hj] at h1 ⊢; rcases h1 with ⟨st, Rs, hms, hbr⟩; refine ⟨st, Rs, hms, ?_⟩
        by_cases hs1 : st = 1#64; · rw [ite_eq_left hs1] at hbr ⊢; exact hi _ _ hbr
        rw [ite_eq_right hs1] at hbr ⊢
        by_cases hs0 : st = 0#64
        · rw [ite_eq_left hs0] at hbr ⊢
          by_cases hc : (512#64 : BitVec 64).ule ds = true
          · rw [ite_eq_left hc] at hbr ⊢; exact hi _ _ hbr
          rw [ite_eq_right hc] at hbr ⊢; rcases hbr with ⟨os, Rk, hmk, hk2⟩
          exact ⟨os, Rk, hmk, fun m2 hm2 => ih _ _ _ m2 K1 K2 hi (hk2 m2 hm2)⟩
        rw [ite_eq_right hs0] at hbr ⊢; exact ih _ _ _ m1 K1 K2 hi hbr
      rw [ite_eq_right hj] at h1 ⊢
      by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
      · rw [ite_eq_left hc] at h1 ⊢; exact hi _ _ h1
      rw [ite_eq_right hc] at h1 ⊢; rcases h1 with ⟨o1, o2, o3, Rn, hmn, hk2⟩
      exact ⟨o1, o2, o3, Rn, hmn, fun m2 hm2 => ih _ _ _ m2 K1 K2 hi (hk2 m2 hm2)⟩
  rintro ⟨raw, vl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨sl, ds, R0, fuel, hm, h⟩ hi
  exact ⟨sl, ds, R0, fuel, hm, hlp raw vl fuel sl ds 0#64 m Q1 Q2 hi h⟩

private theorem gt_dfsScanCinfoRealSpec_mono : SpecMono lkSfDfsScanCinfoRealSpec := by
  rintro ⟨raw, ci, steps, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ov, Rvl, hmv, hk1⟩ hi
  dsimp only [lkSfDfsScanCinfoRealSpec, lkSfDfsScanCinfoSpec, lkSfDfsScanRealSpecs, lkCps] at hk1 ⊢
  refine ⟨ov, Rvl, hmv, fun mC1 hmC1 =>
    gt_roEnqueueCinfoNamesSpec_mono _ _ _ _ _ _ (hk1 mC1 hmC1) fun ⟨eok, ⟨⟩⟩ mE hE => ?_⟩
  dsimp only at hE ⊢; by_cases he : eok = 0#32; · rw [ite_eq_left he] at hE ⊢; exact hi _ _ hE
  rw [ite_eq_right he] at hE ⊢; rcases hE with ⟨osp, Rsp, hms, hkE1⟩
  refine ⟨osp, Rsp, hms, fun mE1 hmE1 =>
    gt_roPushCinfoExprsSpec_mono _ _ _ _ _ _ (hkE1 mE1 hmE1) fun ⟨pok, ⟨⟩⟩ mP hP => ?_⟩
  dsimp only at hP ⊢; by_cases hp : pok = 0#32; · rw [ite_eq_left hp] at hP ⊢; exact hi _ _ hP
  rw [ite_eq_right hp] at hP ⊢
  refine lkRoCtorGetSpec_mono _ _ _ _ _ _ hP fun ⟨v, ⟨⟩⟩ _ hV =>
    lkRoCtorGetSpec_mono _ _ _ _ _ _ hV fun ⟨cv, ⟨⟩⟩ _ hCv =>
    lkRoCtorGetSpec_mono _ _ _ _ _ _ hCv fun ⟨lps, ⟨⟩⟩ _ hLp =>
    gt_roScanExprStkSpec_mono _ _ _ _ _ _ hLp fun ⟨st2, ⟨⟩⟩ mSc ⟨esp2, Re2, hme2, hSc⟩ =>
    ⟨esp2, Re2, hme2, ?_⟩
  dsimp only at hSc ⊢; by_cases he2 : esp2 ≠ 0#64; · rw [ite_eq_left he2] at hSc ⊢; exact hi _ _ hSc
  rw [ite_eq_right he2] at hSc ⊢; rcases hSc with ⟨vl2, Rvl2, hmv2, hPd⟩
  refine ⟨vl2, Rvl2, hmv2, gt_dfsPushDepsSpec_mono _ _ _ _ _ _ hPd fun ⟨dok, ⟨⟩⟩ mD hD => ?_⟩
  dsimp only at hD ⊢; by_cases hd : dok = 0#32
  · rw [ite_eq_left hd] at hD ⊢; exact hi _ _ hD
  · rw [ite_eq_right hd] at hD ⊢; exact hi _ _ hD

private theorem gt_wpHook_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hnd f hf hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hspec rfl xs m Q X hs)

public section

theorem lkSfCheckExprStd3RoSpec_mono : SpecMono lkSfCheckExprStd3RoSpec := by
  have hSeedM : ∀ raw sf sl ds k0 m (Kf1 Kf2 : Mem 64 → Prop)
      (Kd1 Kd2 : BitVec 64 → BitVec 64 → Mem 64 → Prop),
      (∀ m', Kf1 m' → Kf2 m') → (∀ a b m', Kd1 a b m' → Kd2 a b m') →
      lkSfSeedLoopSpec raw sf sl ds k0 m Kf1 Kd1 →
      lkSfSeedLoopSpec raw sf sl ds k0 m Kf2 Kd2 := by
    intro raw sf; induction sf with
    | zero => intro sl ds k0 m _ _ _ _ _ hkd ⟨vl, Rv, hmv, hult, hdone⟩
              exact ⟨vl, Rv, hmv, hult, hkd _ _ _ hdone⟩
    | succ f ih =>
      intro sl ds k0 m Kf1 Kf2 Kd1 Kd2 hkf hkd ⟨vl, Rv, hmv, hbr⟩; refine ⟨vl, Rv, hmv, ?_⟩
      by_cases hu : k0.ult vl = false; · rw [ite_eq_left hu] at hbr ⊢; exact hkd _ _ _ hbr
      rw [ite_eq_right hu] at hbr ⊢
      by_cases hc : (256#64 : BitVec 64).ule sl = true ∨ (512#64 : BitVec 64).ule ds = true
      · rw [ite_eq_left hc] at hbr ⊢; exact hkf _ hbr
      rw [ite_eq_right hc] at hbr ⊢; rcases hbr with ⟨dep, o1, o2, o3, Rd, hmd, hk1⟩
      exact ⟨dep, o1, o2, o3, Rd, hmd,
        fun m1 hm1 => ih _ _ _ m1 Kf1 Kf2 Kd1 Kd2 hkf hkd (hk1 m1 hm1)⟩
  have hAfterColM : ∀ raw st1 sl ds2 ci m (K1 K2 : Post [i32])
      (N1 N2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop),
      (∀ r m', K1 r m' → K2 r m') → (∀ a b c m', N1 a b c m' → N2 a b c m') →
      lkSfDfsAfterColorSpec lkSfStd3RoSpecs raw st1 sl ds2 ci m K1 N1 →
      lkSfDfsAfterColorSpec lkSfStd3RoSpecs raw st1 sl ds2 ci m K2 N2 := by
    intro raw st1 sl ds2 ci m K1 K2 N1 N2 hk hn ⟨oS, oD, Rpd, hm, hkPd⟩
    dsimp only [lkSfDfsAfterColorSpec, lkSfStd3RoSpecs, lkCps] at hkPd ⊢
    refine ⟨oS, oD, Rpd, hm, fun mPd hmPd =>
      gt_dfsScanCinfoRealSpec_mono _ _ _ _ _ _ (hkPd mPd hmPd) fun ⟨st2, ⟨⟩⟩ mD hD => ?_⟩
    dsimp only at hD ⊢; by_cases hb : st2 = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hb] at hD ⊢; exact hk _ _ hD
    rw [ite_eq_right hb] at hD ⊢; rcases hD with ⟨sl', ds', Rr, hmr, hN⟩
    exact ⟨sl', ds', Rr, hmr, hn _ _ _ _ hN⟩
  have hAfterTagM : ∀ raw st1 sl ds1 item ci ciTag m (K1 K2 : Post [i32])
      (N1 N2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop),
      (∀ r m', K1 r m' → K2 r m') → (∀ a b c m', N1 a b c m' → N2 a b c m') →
      lkSfDfsAfterTagSpec lkSfStd3RoSpecs raw st1 sl ds1 item ci ciTag m K1 N1 →
      lkSfDfsAfterTagSpec lkSfStd3RoSpecs raw st1 sl ds1 item ci ciTag m K2 N2 := by
    intro raw st1 sl ds1 item ci ciTag m K1 K2 N1 N2 hk hn h
    dsimp only [lkSfDfsAfterTagSpec] at h ⊢
    by_cases hdt : ciTag = 1#32 ∨ ciTag = 2#32
    · rw [ite_eq_left hdt] at h ⊢
      by_cases hc : (512#64 : BitVec 64).ule ds1 = true
      · rw [ite_eq_left hc] at h ⊢; exact hk _ _ h
      rw [ite_eq_right hc] at h ⊢; rcases h with ⟨o1, o2, Rg, hmg, hkC⟩
      exact ⟨o1, o2, Rg, hmg, fun mC hmC => hAfterColM _ _ _ _ _ mC K1 K2 N1 N2 hk hn (hkC mC hmC)⟩
    rw [ite_eq_right hdt] at h ⊢; rcases h with ⟨o1, Rb, hmb, hkC⟩
    exact ⟨o1, Rb, hmb, fun mC hmC => hAfterColM _ _ _ _ _ mC K1 K2 N1 N2 hk hn (hkC mC hmC)⟩
  have hDfsM : ∀ env raw df stp sl ds m (K1 K2 : Post [i32]), (∀ r m', K1 r m' → K2 r m') →
      lkSfDfsLoopSpec lkSfStd3RoSpecs env raw df stp sl ds m K1 →
      lkSfDfsLoopSpec lkSfStd3RoSpecs env raw df stp sl ds m K2 := by
    intro env raw df; induction df with
    | zero => intro stp sl ds m K1 K2 hk ⟨h1, h2⟩; exact ⟨h1, hk _ _ h2⟩
    | succ f ih =>
      intro stp sl ds m K1 K2 hk h; dsimp only [lkSfDfsLoopSpec] at h ⊢
      by_cases hd0 : ds = 0#64; · rw [ite_eq_left hd0] at h ⊢; exact hk _ _ h
      rw [ite_eq_right hd0] at h ⊢
      by_cases hlim : (65536#64 : BitVec 64).ule stp = true
      · rw [ite_eq_left hlim] at h ⊢; exact hk _ _ h
      rw [ite_eq_right hlim] at h ⊢; rcases h with ⟨item, Ri, hmi, hbr⟩; refine ⟨item, Ri, hmi, ?_⟩
      by_cases hhi : (item &&& 0x8000000000000000#64) ≠ 0#64
      · rw [ite_eq_left hhi] at hbr ⊢; rcases hbr with ⟨os, Rc, hmc, hk1⟩
        exact ⟨os, Rc, hmc, fun m1 hm1 => ih _ _ _ m1 K1 K2 hk (hk1 m1 hm1)⟩
      rw [ite_eq_right hhi] at hbr ⊢; rcases hbr with ⟨st, Rst, hms, hbrSt⟩
      refine ⟨st, Rst, hms, ?_⟩
      by_cases hs2 : st = 2#64; · rw [ite_eq_left hs2] at hbrSt ⊢; exact ih _ _ _ m K1 K2 hk hbrSt
      rw [ite_eq_right hs2] at hbrSt ⊢
      by_cases hs1 : st = 1#64; · rw [ite_eq_left hs1] at hbrSt ⊢; exact hk _ _ hbrSt
      rw [ite_eq_right hs1] at hbrSt ⊢; rcases hbrSt with ⟨nm, Rnm, hmn, hcl⟩
      dsimp only [lkSfStd3RoSpecs, lkCps] at hcl ⊢
      refine ⟨nm, Rnm, hmn,
        lkEnvIsEntryCleanRoSpec_mono _ _ _ _ _ _ hcl fun ⟨icl, ⟨⟩⟩ mCl hCl => ?_⟩
      dsimp only at hCl ⊢; by_cases hic : icl ≠ 0#32
      · rw [ite_eq_left hic] at hCl ⊢; rcases hCl with ⟨os, Rcl, hmcl, hkCl⟩
        exact ⟨os, Rcl, hmcl, fun m2 hm2 => ih _ _ _ m2 K1 K2 hk (hkCl m2 hm2)⟩
      rw [ite_eq_right hic] at hCl ⊢
      refine lkSfEnvFindLocalRoSpec_mono _ _ _ _ _ _ hCl fun ⟨ci, ⟨⟩⟩ mF hF => ?_
      dsimp only at hF ⊢
      by_cases hci : ci = 0#64; · rw [ite_eq_left hci] at hF ⊢; exact hk _ _ hF
      rw [ite_eq_right hci] at hF ⊢
      refine gt_roCinfoIsSafeDeclSpec_mono _ _ _ _ _ _ hF fun ⟨sf, ⟨⟩⟩ mS hS => ?_
      dsimp only at hS ⊢; by_cases hsf : sf = 0#32; · rw [ite_eq_left hsf] at hS ⊢; exact hk _ _ hS
      rw [ite_eq_right hsf] at hS ⊢
      refine gt_cinfoNameSpec_mono _ _ _ _ _ _ hS fun ⟨cnm, ⟨⟩⟩ mCn hCn =>
        gt_roNameEqSpec_mono _ _ _ _ _ _ hCn fun ⟨neq, ⟨⟩⟩ mEq hEq => ?_
      dsimp only at hEq ⊢
      by_cases hne : neq = 0#32; · rw [ite_eq_left hne] at hEq ⊢; exact hk _ _ hEq
      rw [ite_eq_right hne] at hEq ⊢
      refine lkRoObjTagSpec_mono _ _ _ _ _ _ hEq fun ⟨ciTag, ⟨⟩⟩ mT hT => ?_; dsimp only at hT ⊢
      by_cases ht0 : ciTag = 0#32
      · rw [ite_eq_left ht0] at hT ⊢
        refine gt_canonAxRoSpec_mono _ _ _ _ _ _ hT fun ⟨axOk, ⟨⟩⟩ mA hA => ?_; dsimp only at hA ⊢
        by_cases ha : axOk = 0#32; · rw [ite_eq_left ha] at hA ⊢; exact hk _ _ hA
        rw [ite_eq_right ha] at hA ⊢
        exact hAfterTagM _ _ _ _ _ _ _ mA K1 K2 _ _ hk
          (fun a b c mN hN => ih a b c mN K1 K2 hk hN) hA
      rw [ite_eq_right ht0] at hT ⊢
      by_cases ht4 : ciTag = 4#32
      · rw [ite_eq_left ht4] at hT ⊢
        refine gt_roNameIsStdQuotSpec_mono _ _ _ _ _ _ hT fun ⟨qOk, ⟨⟩⟩ mQ hQ => ?_
        dsimp only at hQ ⊢
        by_cases hq : qOk = 0#32; · rw [ite_eq_left hq] at hQ ⊢; exact hk _ _ hQ
        rw [ite_eq_right hq] at hQ ⊢
        exact hAfterTagM _ _ _ _ _ _ _ mQ K1 K2 _ _ hk
          (fun a b c mN hN => ih a b c mN K1 K2 hk hN) hQ
      rw [ite_eq_right ht4] at hT ⊢
      refine gt_roNameIsStdQuotSpec_mono _ _ _ _ _ _ hT fun ⟨isQ, ⟨⟩⟩ mQ hQ => ?_
      dsimp only at hQ ⊢
      by_cases hq : isQ ≠ 0#32; · rw [ite_eq_left hq] at hQ ⊢; exact hk _ _ hQ
      rw [ite_eq_right hq] at hQ ⊢
      exact hAfterTagM _ _ _ _ _ _ _ mQ K1 K2 _ _ hk (fun a b c mN hN => ih a b c mN K1 K2 hk hN) hQ
  rintro ⟨rt, env, proofO, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  dsimp only [lkSfCheckExprStd3RoSpec, lkSfCheckExprStd3Spec, lkSfStd3RoSpecs, lkCps] at h ⊢
  by_cases h0 : rt = 0#64 ∨ env = 0#64; · rw [ite_eq_left h0] at h ⊢; exact hi _ _ h
  rw [ite_eq_right h0] at h ⊢; rcases h with ⟨up, R0, hm0, hbr⟩; refine ⟨up, R0, hm0, ?_⟩
  by_cases hup : up ≠ 0#64; · rw [ite_eq_left hup] at hbr ⊢; exact hi _ _ hbr
  rw [ite_eq_right hup] at hbr ⊢
  refine lkRoIsPtrSpec_mono _ _ _ _ _ _ hbr fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hip : ip = 0#32; · rw [ite_eq_left hip] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hip] at h1 ⊢
  refine gt_roExprIsGroundSpec_mono _ _ _ _ _ _ h1 fun ⟨ig, ⟨⟩⟩ m2 h2 => ?_; dsimp only at h2 ⊢
  by_cases hig : ig = 0#32; · rw [ite_eq_left hig] at h2 ⊢; exact hi _ _ h2
  rw [ite_eq_right hig] at h2 ⊢
  have hSlow : ∀ mS,
      lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
        if raw = 0#64 then Q1 (0#32, ()) m3
        else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
          (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
          ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
              65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
            lkCps lkRoScanExprStkSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (st0, ()) m5 =>
              ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop), (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
              if esp ≠ 0#64 then
                lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q1 (0#32, ()) m6) m5
              else ∃ sf, lkSfSeedLoopSpec raw sf 0#64 0#64 0#64 m5
                (fun mF => lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q1 (0#32, ()) m6) mF)
                (fun sl0 ds0 m6 => ∃ df, lkSfDfsLoopSpec lkSfStd3RoSpecs env raw df st0 sl0 ds0 m6
                  (fun (ok, ()) mF => lkCps c0MheapFreeSpec (rt, raw, ())
                    (fun () m6 => Q1 (ok, ()) m6) mF))) m4) mS →
      lkCps c0MheapMallocSpec (rt, 13408#64, ()) (fun (raw, ()) m3 =>
        if raw = 0#64 then Q2 (0#32, ()) m3
        else ∃ (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 e0 : BitVec 64) (Rs : Mem 64 → Prop),
          (lkSfPgScratchMem raw s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 ⋆ cell64 (raw + 80#64) e0 ⋆ Rs) m3 ∧
          ∀ m4, (lkSfPgScratchMem raw (raw + 80#64) 256#64 1#64 (raw + 2128#64) 128#64 0#64
              65536#64 (raw + 3152#64) 128#64 65536#64 ⋆ cell64 (raw + 80#64) proofO ⋆ Rs) m4 →
            lkCps lkRoScanExprStkSpec (raw, 0x00000F0000000000#64, 0#64, ()) (fun (st0, ()) m5 =>
              ∃ (esp : BitVec 64) (R5 : Mem 64 → Prop), (cell64 (raw + 16#64) esp ⋆ R5) m5 ∧
              if esp ≠ 0#64 then
                lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q2 (0#32, ()) m6) m5
              else ∃ sf, lkSfSeedLoopSpec raw sf 0#64 0#64 0#64 m5
                (fun mF => lkCps c0MheapFreeSpec (rt, raw, ()) (fun () m6 => Q2 (0#32, ()) m6) mF)
                (fun sl0 ds0 m6 => ∃ df, lkSfDfsLoopSpec lkSfStd3RoSpecs env raw df st0 sl0 ds0 m6
                  (fun (ok, ()) mF => lkCps c0MheapFreeSpec (rt, raw, ())
                    (fun () m6 => Q2 (ok, ()) m6) mF))) m4) mS := by
    intro mS hS
    refine c0MheapMallocSpec_mono_d2 _ _ _ _ _ _ hS fun ⟨raw, ⟨⟩⟩ m3 h3 => ?_; dsimp only at h3 ⊢
    by_cases hr : raw = 0#64; · rw [ite_eq_left hr] at h3 ⊢; exact hi _ _ h3
    rw [ite_eq_right hr] at h3 ⊢
    rcases h3 with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hm3, hk4⟩
    refine ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, e0, Rs, hm3, fun m4 hm4 =>
      gt_roScanExprStkSpec_mono _ _ _ _ _ _ (hk4 m4 hm4) fun ⟨st0, ⟨⟩⟩ m5 ⟨esp, R5, hm5, h5⟩ =>
        ⟨esp, R5, hm5, ?_⟩⟩
    dsimp only at h5 ⊢
    by_cases he : esp ≠ 0#64
    · rw [ite_eq_left he] at h5 ⊢
      exact c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ h5 fun () m6 => hi _ m6
    rw [ite_eq_right he] at h5 ⊢; rcases h5 with ⟨sf, hsd⟩
    refine ⟨sf, hSeedM raw sf 0#64 0#64 0#64 m5 _ _ _ _
      (fun mF hf => c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hf fun () m6 => hi _ m6)
      (fun sl0 ds0 m6 ⟨df, hdf⟩ => ⟨df, hDfsM env raw df st0 sl0 ds0 m6 _ _
        (fun ⟨ok, ⟨⟩⟩ mF hf => c0MheapFreeSpec_mono_d2 _ _ _ _ _ _ hf fun () m6 => hi _ m6) hdf⟩)
      hsd⟩
  refine lkEnvCleanValidSpec_mono _ _ _ _ _ _ h2 fun ⟨cv, ⟨⟩⟩ m2a h2a => ?_; dsimp only at h2a ⊢
  by_cases hcv : cv = 0#32; · rw [ite_eq_left hcv] at h2a ⊢; exact hSlow m2a h2a
  rw [ite_eq_right hcv] at h2a ⊢
  refine lkRoObjTagSpec_mono _ _ _ _ _ _ h2a fun ⟨ptg, ⟨⟩⟩ m2b h2b => ?_; dsimp only at h2b ⊢
  by_cases hpt : ptg ≠ 4#32; · rw [ite_eq_left hpt] at h2b ⊢; exact hSlow m2b h2b
  rw [ite_eq_right hpt] at h2b ⊢
  refine lkRoCtorGetSpec_mono _ _ _ _ _ _ h2b fun ⟨pus, ⟨⟩⟩ m2c h2c => ?_; dsimp only at h2c ⊢
  by_cases hpu : pus ≠ 1#64; · rw [ite_eq_left hpu] at h2c ⊢; exact hSlow m2c h2c
  rw [ite_eq_right hpu] at h2c ⊢
  refine lkRoCtorGetSpec_mono _ _ _ _ _ _ h2c fun ⟨pnm, ⟨⟩⟩ m2d h2d =>
    lkEnvIsEntryCleanRoSpec_mono _ _ _ _ _ _ h2d fun ⟨icl, ⟨⟩⟩ m2e h2e => ?_
  dsimp only at h2e ⊢; by_cases hic : icl ≠ 0#32
  · rw [ite_eq_left hic] at h2e ⊢; exact hi _ _ h2e
  · rw [ite_eq_right hic] at h2e ⊢; exact hSlow m2e h2e

/-- **Zero-Mock `RoName`-Native Lifter for Compiled `lk_sf_check_expr_std3` in `sfCanonΓL1`!** -/
theorem sfCanonΓL1_has_check_expr_std3_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RoSpec := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    gt_sublist_filter (fun f => f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
  have hCore : List.Sublist [c0_mheap_malloc, c0_mheap_free] lkCoreFullMod.fns :=
    ((hM.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
      gt_lkNameMod_sub_core
  have hDl : List.Sublist [lk_cinfo_name] Env.Decl.lkDecl_fns :=
    gt_sublist_filter (·.name == "lk_cinfo_name") rfl
  have hEnv : List.Sublist [lk_sf_env_find_local] lkSfEnvLocalCore_fns :=
    gt_sublist_filter (·.name == "lk_sf_env_find_local") rfl
  have hScF : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
    gt_sublist_filter (fun f =>
      f.name == "lk_env_clean_valid" || f.name == "lk_env_is_entry_clean") rfl
  have hSc : List.Sublist [lk_env_clean_valid, lk_env_is_entry_clean] lkStd3CleanCache_fns :=
    hScF.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hWp : List.Sublist [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_name_eq,
      lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl, lk_ro_scan_expr_stk]
      lkWpHookMod.fns :=
    gt_sublist_filter (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
      f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq" || f.name == "lk_ro_expr_is_ground" ||
      f.name == "lk_ro_name_is_std_quot" || f.name == "lk_ro_cinfo_is_safe_decl" ||
      f.name == "lk_ro_scan_expr_stk") rfl
  have hAx : List.Sublist [lk_sf_check_canon_std3_axiom] lkSfCanonAxiomSrc_fns :=
    gt_sublist_filter (·.name == "lk_sf_check_canon_std3_axiom") rfl
  have hGt : List.Sublist [lk_sf_dfs_scan_cinfo, lk_sf_check_expr_std3] lkSfGateSrc_fns :=
    gt_sublist_filter (fun f =>
      f.name == "lk_sf_dfs_scan_cinfo" || f.name == "lk_sf_check_expr_std3") rfl
  have hDec : List.Sublist
      [lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo, lk_sf_check_expr_std3]
      lkSfDecodeLayer1_fns :=
    (hAx.append hGt).trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  have hMemC : ∀ s, s ∈ lkHookCodecSpecs → s ∈ lkWpHookFullSpecs := fun _ hs =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_left _ hs))))
  have hMemE : ∀ s, s ∈ lkHookEnvSpecs → s ∈ lkWpHookFullSpecs := fun _ hs =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ hs))))
  have hMemP : ∀ s, s ∈ lkHookProofGateSpecs → s ∈ lkWpHookFullSpecs := fun _ hs =>
    List.mem_append_left _ (List.mem_append_right _ hs)
  have hIsPtr := gt_wpHook_has ro hnd lk_ro_is_ptr lkRoIsPtrSpec (hWp.subset (by simp))
    (hMemC _ (by dsimp only [lk_ro_is_ptr]; simp [lkHookCodecSpecs])) (by t_kernel_rfl)
  have hTag := gt_wpHook_has ro hnd lk_ro_obj_tag lkRoObjTagSpec (hWp.subset (by simp))
    (hMemC _ (by dsimp only [lk_ro_obj_tag]; simp [lkHookCodecSpecs])) (by t_kernel_rfl)
  have hCget := gt_wpHook_has ro hnd lk_ro_ctor_get lkRoCtorGetSpec (hWp.subset (by simp))
    (hMemC _ (by dsimp only [lk_ro_ctor_get]; simp [lkHookCodecSpecs])) (by t_kernel_rfl)
  have hNeq := gt_wpHook_has ro hnd lk_ro_name_eq lkRoNameEqSpec (hWp.subset (by simp))
    (hMemE _ (by dsimp only [lk_ro_name_eq]; simp [lkHookEnvSpecs])) (by t_kernel_rfl)
  have hGnd := gt_wpHook_has ro hnd lk_ro_expr_is_ground lkRoExprIsGroundSpec
    (hWp.subset (by simp))
    (hMemE _ (by dsimp only [lk_ro_expr_is_ground]; simp [lkHookEnvSpecs])) (by t_kernel_rfl)
  have hQuot := gt_wpHook_has ro hnd lk_ro_name_is_std_quot lkRoNameIsStdQuotSpec
    (hWp.subset (by simp))
    (hMemP _ (by dsimp only [lk_ro_name_is_std_quot]; simp [lkHookProofGateSpecs]))
    (by t_kernel_rfl)
  have hSafe := gt_wpHook_has ro hnd lk_ro_cinfo_is_safe_decl lkRoCinfoIsSafeDeclSpec
    (hWp.subset (by simp))
    (hMemP _ (by dsimp only [lk_ro_cinfo_is_safe_decl]; simp [lkHookProofGateSpecs]))
    (by t_kernel_rfl)
  have hScan := gt_wpHook_has ro hnd lk_ro_scan_expr_stk lkRoScanExprStkSpec
    (hWp.subset (by simp))
    (hMemP _ (by dsimp only [lk_ro_scan_expr_stk]; simp [lkHookProofGateSpecs])) (by t_kernel_rfl)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_cinfo_name, lk_sf_env_find_local,
      lk_env_clean_valid, lk_env_is_entry_clean, lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get,
      lk_ro_name_eq, lk_ro_expr_is_ground, lk_ro_name_is_std_quot, lk_ro_cinfo_is_safe_decl,
      lk_ro_scan_expr_stk, lk_sf_check_canon_std3_axiom, lk_sf_dfs_scan_cinfo])
    (f := lk_sf_check_expr_std3)
    (by have h := gt_rtCoreEnv_sub6 hCore hDl hEnv hSc hWp hDec
        simpa only [List.append_nil, List.nil_append, List.cons_append] using h)
    (by t_kernel_rfl) lk_sf_check_expr_std3_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_check_expr_std3_wp _ lkSfStd3RoSpecs
      ⟨lkRoIsPtrSpec_mono, gt_roExprIsGroundSpec_mono, lkEnvCleanValidSpec_mono,
       lkRoCtorGetSpec_mono, lkEnvIsEntryCleanRoSpec_mono, c0MheapMallocSpec_mono_d2,
       c0MheapFreeSpec_mono_d2, gt_roScanExprStkSpec_mono, lkSfEnvFindLocalRoSpec_mono,
       gt_roCinfoIsSafeDeclSpec_mono, gt_cinfoNameSpec_mono, gt_roNameEqSpec_mono,
       lkRoObjTagSpec_mono, gt_canonAxRoSpec_mono, gt_roNameIsStdQuotSpec_mono,
       gt_dfsScanCinfoRealSpec_mono,
       hIsPtr, hGnd, sfCanonΓL1_has_env_clean_valid_full ro hnd, hCget,
       sfCanonΓL1_has_env_is_entry_clean_ro ro hnd, sfCanonΓL1_has_mheap_malloc ro hnd,
       sfCanonΓL1_has_mheap_free ro hnd, hScan, sfCanonΓL1_has_sf_env_find_local_ro ro hnd,
       hSafe, FullWpL1Env.sfCanonΓL1_has_cinfo_name ro hnd, hNeq, hTag,
       sfCanonΓL1_has_check_canon_std3_axiom_ro ro hnd, hQuot,
       sfCanonΓL1_has_dfs_scan_cinfo ro hnd⟩ xs m Q _ hs)

/-- Two disjoint 8-byte `RoCell64`s in `m` separate into `cell64 a v1 ⋆ cell64 (a + off) v2 ⋆ R`. -/
theorem lkDecodeRoCell64_sep_of_off {m : Mem 64} {a off v1 v2 : BitVec 64}
    (hlo : 8 ≤ off.toNat) (hhi : off.toNat + 8 ≤ 2 ^ 64)
    (h1 : RoCell64 m a v1) (h2 : RoCell64 m (a + off) v2) :
    ∃ R, (cell64 a v1 ⋆ cell64 (a + off) v2 ⋆ R) m := by
  rcases h1 with ⟨R1, hm1⟩; rcases h2 with ⟨R2, hm2⟩
  obtain ⟨m1, r1, hu1, hd1, hc1, _⟩ := sep_iff.mp hm1
  obtain ⟨m2, r2, hu2, hd2, hc2, _⟩ := sep_iff.mp hm2
  have heq1 : m1 = (Int.toBytes 8 v1.toInt).At a := hc1.symm
  have heq2 : m2 = (Int.toBytes 8 v2.toInt).At (a + off) := hc2.symm
  have hdisj12 : m1.inter m2 = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, heq1, heq2] at hk
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ a k).mp hk.1
    obtain ⟨j, hj, heq⟩ := (mem_At_iff _ (a + off) _).mp hk.2
    rw [Int.toBytes_length] at hi hj
    have hdiff : BitVec.ofNat 64 i = off + BitVec.ofNat 64 j := by
      have hsub := congrArg (fun x : BitVec 64 => x - a) heq
      simpa [BitVec.add_assoc] using hsub
    have ht := congrArg BitVec.toNat hdiff
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at ht
    rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
  let eraseList : List (BitVec 64) → Mem 64 → Mem 64 :=
    fun ks acc => ks.foldl (fun a k => a.erase k) acc
  have hEraseGet : ∀ (ks : List (BitVec 64)) (acc : Mem 64) (k : BitVec 64),
      (eraseList ks acc)[k]? = if k ∈ ks then none else acc[k]? := by
    intro ks; induction ks with
    | nil => intro acc k; simp [eraseList]
    | cons x xs ih =>
      intro acc k; simp only [eraseList, List.foldl_cons] at ih ⊢
      rw [ih, ExtHashMap.getElem?_erase]
      by_cases hkx : k = x
      · subst hkx; simp
      · simp [hkx, show (x == k) = false from beq_false_of_ne (Ne.symm hkx)]
  let m2Keys : List (BitVec 64) := (List.range 8).map (fun j => a + off + BitVec.ofNat 64 j)
  have hm2Mem : ∀ k, k ∈ m2 ↔ k ∈ m2Keys := fun k => by
    rw [heq2, mem_At_iff, Int.toBytes_length]
    simp only [m2Keys, List.mem_map, List.mem_range]; constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  let mR : Mem 64 := eraseList m2Keys r1
  have hget1 : ∀ k, k ∈ m1 → m[k]? = m1[k]? := fun k hk => by
    have hnr1 : k ∉ r1 := fun hr =>
      ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk, hr⟩)
    rw [← hu1, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hnr1]
    cases m1[k]? <;> rfl
  have hget2 : ∀ k, k ∈ m2 → m[k]? = m2[k]? := fun k hk => by
    have hnr2 : k ∉ r2 := fun hr =>
      ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk, hr⟩)
    rw [← hu2, ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hnr2]
    cases m2[k]? <;> rfl
  have hgetR : ∀ k, mR[k]? = if k ∈ m2 then none else r1[k]? := fun k => by
    dsimp only [mR]; rw [hEraseGet]; by_cases h2k : k ∈ m2
    · rw [ite_eq_left ((hm2Mem k).mp h2k), ite_eq_left h2k]
    · rw [ite_eq_right (fun hm => h2k ((hm2Mem k).mpr hm)), ite_eq_right h2k]
  have hd2R : m2.inter mR = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have hfm := ExtHashMap.mem_iff_isSome_getElem?.mp hk.2
    rw [hgetR k, ite_eq_left hk.1] at hfm; simp at hfm
  have hd12R : m1.inter (m2.union mR) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at hk
    rcases hk.2 with h2k | hRk
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj12 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.1, h2k⟩)
    · have hfm := ExtHashMap.mem_iff_isSome_getElem?.mp hRk
      rw [hgetR k] at hfm
      have hnr1 : k ∉ r1 := fun hr => ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.1, hr⟩)
      rw [ExtHashMap.getElem?_eq_none hnr1] at hfm; split at hfm <;> simp at hfm
  have hunion : m1.union (m2.union mR) = m := by
    apply ExtHashMap.ext_getElem?; intro k
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hgetR]
    by_cases h1k : k ∈ m1
    · have h2n : k ∉ m2 := fun h2k =>
        ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj12 k
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1k, h2k⟩)
      have hnr1 : k ∉ r1 := fun hr => ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1k, hr⟩)
      rw [ite_eq_right h2n, ExtHashMap.getElem?_eq_none hnr1, ExtHashMap.getElem?_eq_none h2n,
        ← hget1 k h1k]; rfl
    · rw [ExtHashMap.getElem?_eq_none h1k]
      by_cases h2k : k ∈ m2
      · rw [ite_eq_left h2k, ← hget2 k h2k]; cases m[k]? <;> rfl
      · rw [ite_eq_right h2k, ExtHashMap.getElem?_eq_none h2k, ← hu1,
          ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none h1k]
        cases r1[k]? <;> rfl
  have hmRes : (cell64 a v1 ⋆ (cell64 (a + off) v2 ⋆ Eq mR)) m :=
    sep_iff.mpr ⟨m1, m2.union mR, hunion, hd12R, hc1,
      sep_iff.mpr ⟨m2, mR, rfl, hd2R, hc2, rfl⟩⟩
  exact ⟨Eq mR, by fperm hmRes⟩

/-- Lift `RoNat mObj o n` into `UpNatAt mCur o n` across any frame `(Eq mObj ⋆ R) mCur`. -/
theorem lkDecodeRoNat_to_upNatAt {mObj mCur : Mem 64} {o : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} (hn : RoNat mObj o n) (hm : (Eq mObj ⋆ R) mCur) :
    UpNatAt mCur o n := gt_roNat_to_upNatAt hn hm

/-- Lift `LiveNameIn H p nm` directly into `UpNameAt mCur p nm` across `(Eq mObj ⋆ R) mCur`. -/
theorem lkDecodeLiveName_to_upNameAt {H : LkHeapMap} {mObj mCur : Mem 64} {R : Mem 64 → Prop}
    (hRo : LkDecodeObjsRo H mObj) (hmObjL : (Eq mObj ⋆ R) mCur) :
    ∀ {nm : LkName} {p : BitVec 64}, LiveNameIn H p nm → UpNameAt mCur p nm := by
  have hLift64 : ∀ {a v}, RoCell64 mObj a v → UpCell64 mCur a v := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ R, by have h1 := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmc) hmObjL; fperm h1⟩
  intro nm; induction nm with
  | anonymous => intro _ h; exact h
  | str pre s ihN =>
    intro q0 ⟨pp, sp, hct, hpre, hs⟩
    obtain ⟨_, hne, hev, _, _, _, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    have hns : isTaggedScalar q0 = false := by unfold isTaggedScalar; simp [hev]
    obtain ⟨hdr, htag1, hmh⟩ : ∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt mCur q0 hdr := by
      rcases hct with ⟨_, _, ⟨o, hHo, htag, _, _⟩ | ⟨_, hP, _⟩⟩
      · obtain ⟨_, _, _, Ro, hmo⟩ := lkDecodeObjsRo_open hRo hHo
        rw [← LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmo
        have hL := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmo) hmObjL
        exact ⟨o.hdr, BitVec.eq_of_toNat_eq (by rw [htag]; rfl), _, by framecalc using hL⟩
      · cases hP
    have hch : RoCell64 mObj (q0 + 24#64) (LkName.str pre s).hash := by
      rcases hsc with ⟨Rsc, hmsc⟩
      have hmsc' : (bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8))
          (scalarToBytes i64 (LkName.str pre s).hash) ⋆ Rsc) mObj := hmsc
      have h64 : bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8))
          (scalarToBytes i64 (LkName.str pre s).hash) =
          cell64 (q0 + 24#64) (LkName.str pre s).hash := by
        rw [show q0 + 8#64 + BitVec.ofNat 64 ([pp, sp].length * 8) = q0 + 24#64 by
          rw [show [pp, sp].length = 2 from rfl]; bv_omega]
        show bytes (q0 + 24#64) (Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre s).hash).toInt) =
          bytes (q0 + 24#64) (Int.toBytes 8 (LkName.str pre s).hash.toInt)
        rw [BitVec.setWidth_eq]
      rw [h64] at hmsc'; exact ⟨Rsc, hmsc'⟩
    have hStrAt : lkStringMemAt sp s mCur := by
      rcases hs with ⟨_, _, hltS, ⟨eS, szS, _, _, hHeS, _, hpayS, hszS⟩ | ⟨_, _, _, _, hP, _⟩⟩
      · obtain ⟨_, _, _, RsS, hmoS⟩ := lkDecodeObjsRo_open hRo hHeS
        rw [hpayS, hszS] at hmoS; dsimp only [LkObjPayload.atPtr] at hmoS
        have hL := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmoS) hmObjL
        have hspS : bytes (sp + 32#64) (s ++ [0]) =
            (bytes (sp + 32#64) s ⋆ bytes (sp + 32#64 + BitVec.ofNat 64 s.length) [0]) :=
          bytes_append_split (sp + 32#64) s [0] s.length rfl (by simp; omega)
        rw [hspS] at hL; exact ⟨hltS, _, by framecalc using hL⟩
      · cases hP
    exact ⟨hne, hns, ⟨hdr, htag1, hmh⟩, pp, sp, hLift64 (gt_roArr0 harr), hLift64 (gt_roArr1 harr),
      hLift64 hch, ihN hpre, hStrAt⟩
  | num pre nv ihN =>
    intro q0 ⟨pp, np0, hct, hpre, hn⟩
    obtain ⟨_, hne, hev, _, _, _, harr, hsc, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
    have hns : isTaggedScalar q0 = false := by unfold isTaggedScalar; simp [hev]
    obtain ⟨hdr, htag2, hmh⟩ : ∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt mCur q0 hdr := by
      rcases hct with ⟨_, _, ⟨o, hHo, htag, _, _⟩ | ⟨_, hP, _⟩⟩
      · obtain ⟨_, _, _, Ro, hmo⟩ := lkDecodeObjsRo_open hRo hHo
        rw [← LeanObjHdr.bytesRep_atPtr_eq_cell64] at hmo
        have hL := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmo) hmObjL
        exact ⟨o.hdr, BitVec.eq_of_toNat_eq (by rw [htag]; rfl), _, by framecalc using hL⟩
      · cases hP
    have hch : RoCell64 mObj (q0 + 24#64) (LkName.num pre nv).hash := by
      rcases hsc with ⟨Rsc, hmsc⟩
      have hmsc' : (bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, np0].length * 8))
          (scalarToBytes i64 (LkName.num pre nv).hash) ⋆ Rsc) mObj := hmsc
      have h64 : bytes (q0 + 8#64 + BitVec.ofNat 64 ([pp, np0].length * 8))
          (scalarToBytes i64 (LkName.num pre nv).hash) =
          cell64 (q0 + 24#64) (LkName.num pre nv).hash := by
        rw [show q0 + 8#64 + BitVec.ofNat 64 ([pp, np0].length * 8) = q0 + 24#64 by
          rw [show [pp, np0].length = 2 from rfl]; bv_omega]
        show bytes (q0 + 24#64)
            (Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre nv).hash).toInt) =
          bytes (q0 + 24#64) (Int.toBytes 8 (LkName.num pre nv).hash.toInt)
        rw [BitVec.setWidth_eq]
      rw [h64] at hmsc'; exact ⟨Rsc, hmsc'⟩
    exact ⟨hne, hns, ⟨hdr, htag2, hmh⟩, pp, np0, hLift64 (gt_roArr0 harr), hLift64 (gt_roArr1 harr),
      hLift64 hch, ihN hpre, lkDecodeRoNat_to_upNatAt (lkDecodeObjsRo_roNat hRo hn) hmObjL⟩

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 LkDecodeObjsRo
#assert_std3 lkDecodeInv_split_mObj
#assert_std3 lkDecodeObjsRo_open
#assert_std3 lkDecodeObjsRo_ctor_ro
#assert_std3 lkDecodeObjsRo_roString
#assert_std3 lkDecodeObjsRo_roNat
#assert_std3 lkDecodeObjsRo_roName
#assert_std3 lkDecodeObjsRo_roLevel
#assert_std3 lkDecodeObjsRo_roListName
#assert_std3 lkDecodeObjsRo_roListLevel
#assert_std3 lkDecodeObjsRo_roLit
#assert_std3 lkDecodeObjsRo_roExpr
#assert_std3 lkDecodeObjsRo_roConstValRep
#assert_std3 lkDecodeObjsRo_roHints
#assert_std3 lkDecodeObjsRo_roRecRules
#assert_std3 lkDecodeObjsRo_roConstInfo
#assert_std3 lkDecodeObjsRo_roThmValAt
#assert_std3 lkDecodeInv_exprObjDataAt
#assert_std3 lkStringEqRoSpec
#assert_std3 lk_string_eq_ro_wp
#assert_std3 lkNameEqRoSpec
#assert_std3 lk_name_eq_ro_wp
#assert_std3 lkSfEnvFindLocalRoSpec
#assert_std3 lkSfEnvFindLocalRoSpec_mono
#assert_std3 lk_sf_env_find_local_ro_wp
#assert_std3 lkEnvFindEntryStateRoSpec
#assert_std3 lkEnvFindEntryStateRoSpec_mono
#assert_std3 lk_env_find_entry_state_ro_wp
#assert_std3 lkEnvIsEntryCleanRoSpec
#assert_std3 lkEnvIsEntryCleanRoSpec_mono
#assert_std3 lk_env_is_entry_clean_ro_wp
#assert_std3 sfCanonΓL1_has_string_eq_ro
#assert_std3 sfCanonΓL1_has_name_eq_ro_gen
#assert_std3 sfCanonΓL1_has_sf_env_find_local_ro
#assert_std3 sfCanonΓL1_has_env_find_entry_state_ro
#assert_std3 sfCanonΓL1_has_env_is_entry_clean_ro
#assert_std3 lkSfStd3RoSpecs
#assert_std3 lkSfCheckExprStd3RoSpec
#assert_std3 lkSfCheckExprStd3RoSpec_mono
#assert_std3 sfCanonΓL1_has_check_expr_std3_ro
#assert_std3 lkDecodeRoCell64_sep_of_off
#assert_std3 lkDecodeRoNat_to_upNatAt
#assert_std3 lkDecodeLiveName_to_upNameAt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
