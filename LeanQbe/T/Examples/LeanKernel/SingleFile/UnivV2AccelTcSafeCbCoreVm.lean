/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 V2 CoreVM Executor Discharge of `SfV2JitExecSafe` (`SingleFile/UnivV2AccelTcSafeCbCoreVm`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) unconditional CoreVM discharge of
`SfV2JitExecSafe` (`lkSfCoreVmExecCbExt_total_safe_reach` & `sfV2JitExecSafe_corevm`) for real
compiled `lk_sf_corevm_exec_cb` in `sfCanonΓL1 lkSfRtLiveMod ro`, preserving BOTH
`LkDecodePreservesReach` AND `SfV2NewMpzOnly` with `0` leaks on every path!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCoreVm

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open Accel Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Decode Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL1Check FullWpPlain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open UnivModeVTotalSafeCoreVm UnivTcWhnfDeepWpDecOom
open UnivV2AccelTcSafeBase UnivV2AccelTcSafeCbCore
open scoped LeanQbe.T.FC LeanQbe.T.BvHom

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcSafeCbCoreVm leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem cv_int_nat_take8 (n : Nat) :
    ((n : Int).take 8).toNat.toUInt8 = UInt8.ofNat (n % 256) := by
  unfold Int.take
  change (Int.toNat ((n : Int) % (256 : Int))).toUInt8 = UInt8.ofNat (n % 256)
  have h : (n : Int) % (256 : Int) = ((n % 256 : Nat) : Int) := by omega
  rw [h, Int.toNat_natCast]

private theorem cv_int_nat_ediv (n : Nat) :
    (n : Int) / (256 : Int) = ((n / 256 : Nat) : Int) := rfl

private theorem cv_nat_and_255 (n : Nat) : n &&& 0xFF = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem cv_toBytes8_eq_encodeU64LE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = NatBytes.encodeU64LE v.toNat := by
  have hmod : v.toInt.take (8 * 8) = (v.toNat : Int).take (8 * 8) := by
    have hv := v.isLt; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
    split <;> first | rfl | omega
  rw [← Int.toBytes_emod, hmod, Int.toBytes_emod]
  unfold NatBytes.encodeU64LE
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Int.toBytes, Nat.shiftRight_eq_div_pow,
    cv_nat_and_255, cv_int_nat_ediv, cv_int_nat_take8, Nat.div_div_eq_div_mul,
    show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
    show 2 ^ (8 * 2) = 256 * 256 from rfl, show 2 ^ (8 * 3) = 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 4) = 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 5) = 256 * 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 6) = 256 * 256 * 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 7) = 256 * 256 * 256 * 256 * 256 * 256 * 256 from rfl, Nat.div_one]

private theorem cv_cell64_three_eq_cfg (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) =
      Eq ((NatBytes.encodeU64LE a.toNat ++ NatBytes.encodeU64LE b.toNat ++
        NatBytes.encodeU64LE c.toNat).At p) := by
  have hc : ∀ q (v : BitVec 64), cell64 q v = Eq ((NatBytes.encodeU64LE v.toNat).At q) :=
    fun q v => by rw [cell64, cv_toBytes8_eq_encodeU64LE]
  have hlen : ∀ n, (NatBytes.encodeU64LE n).length = 8 := fun _ => rfl
  rw [hc p a, hc (p + 8#64) b, hc (p + 16#64) c]
  have h1 := Mem.At_append_sep (NatBytes.encodeU64LE a.toNat ++ NatBytes.encodeU64LE b.toNat)
    (NatBytes.encodeU64LE c.toNat) p (by simp [hlen])
  have h2 := Mem.At_append_sep (NatBytes.encodeU64LE a.toNat) (NatBytes.encodeU64LE b.toNat) p
    (by simp [hlen])
  simp only [List.length_append, hlen] at h1 h2
  rw [h1, h2, sep_assoc]

private theorem cv_decodeU64LE_encode (v : BitVec 64) :
    Accel.CoreVM.decodeU64LE (NatBytes.encodeU64LE v.toNat) = v.toNat := by
  have hv := v.isLt
  unfold Accel.CoreVM.decodeU64LE NatBytes.encodeU64LE NatBytes.bytesToNats
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, loadLE, nthNat, Nat.shiftRight_eq_div_pow,
    cv_nat_and_255, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256),
    show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
    show 2 ^ (8 * 2) = 65536 from rfl, show 2 ^ (8 * 3) = 16777216 from rfl,
    show 2 ^ (8 * 4) = 4294967296 from rfl, show 2 ^ (8 * 5) = 1099511627776 from rfl,
    show 2 ^ (8 * 6) = 281474976710656 from rfl,
    show 2 ^ (8 * 7) = 72057594037927936 from rfl, Nat.div_one]
  omega

private theorem cv_region_unp {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hAt⟩, hR⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hAt.symm, hR⟩⟩

private theorem cv_hdr5_to_reg {hdr a0 a1 a2 a3 a4 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hX : (cell64 hdr a0 ⋆ cell64 (hdr + 8#64) a1 ⋆ cell64 (hdr + 16#64) a2 ⋆
      cell64 (hdr + 24#64) a3 ⋆ cell64 (hdr + 32#64) a4 ⋆ R) m) : (region hdr 40 ⋆ R) m := by
  have h0 := sep_mono (P := cell64 hdr a0) (fun _ h => cell_to_region (b := 8) h) (by fperm hX)
  have h1 := sep_mono (P := cell64 (hdr + 8#64) a1) (fun _ h => cell_to_region (b := 8) h)
    (by fperm h0)
  have h2 := sep_mono (P := cell64 (hdr + 16#64) a2) (fun _ h => cell_to_region (b := 8) h)
    (by fperm h1)
  have h3 := sep_mono (P := cell64 (hdr + 24#64) a3) (fun _ h => cell_to_region (b := 8) h)
    (by fperm h2)
  have h4 := sep_mono (P := cell64 (hdr + 32#64) a4) (fun _ h => cell_to_region (b := 8) h)
    (by fperm h3)
  have m16 := sf_region_merge (a := hdr) (n₁ := 8) (n₂ := 8) (by decide) (by fperm h4)
  have m24 := sf_region_merge (a := hdr) (n₁ := 16) (n₂ := 8) (by decide) (by fperm m16)
  have m32 := sf_region_merge (a := hdr) (n₁ := 24) (n₂ := 8) (by decide) (by fperm m24)
  have m40 := sf_region_merge (a := hdr) (n₁ := 32) (n₂ := 8) (by decide) (by fperm m32)
  fperm m40

private theorem cv_split_work_slice {wb : BitVec 64} {bs : List UInt8}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : off + len ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (Eq (bs.At wb) ⋆ R) m) :
    ∃ (pre mid suf : List UInt8),
      pre.length = off ∧ mid.length = len ∧ pre ++ mid ++ suf = bs ∧
      (bytes (wb + BitVec.ofNat 64 off) mid ⋆ Eq (pre.At wb) ⋆
        Eq (suf.At (wb + BitVec.ofNat 64 (off + len))) ⋆ R) m := by
  let pre := bs.take off
  let rest := bs.drop off
  let mid := rest.take len
  let suf := rest.drop len
  have hpreL : pre.length = off := by simp [pre]; omega
  have hrestL : rest.length = bs.length - off := by simp [rest]
  have hmidL : mid.length = len := by simp [mid, hrestL]; omega
  have hcat1 : pre ++ rest = bs := List.take_append_drop off bs
  have hcat2 : mid ++ suf = rest := List.take_append_drop len rest
  have hcat : pre ++ mid ++ suf = bs := by rw [List.append_assoc, hcat2, hcat1]
  rw [← hcat1, Mem.At_append_sep pre rest wb (by omega), hpreL] at hm
  have hsufl : suf.length = rest.length - len := by simp [suf]
  rw [← hcat2, Mem.At_append_sep mid suf (wb + BitVec.ofNat 64 off) (by omega),
    hmidL, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  exact ⟨pre, mid, suf, hpreL, hmidL, hcat, by unfold bytes; framecalc using hm⟩

private theorem cv_roSbLen_from_inv {rt o slot old : BitVec 64} {n : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i32]}
    (hden : lkDecodeModel.den st o (.nat n))
    (hm : (lkDecodeModel.inv rt st roots ⋆ cell64 slot old ⋆ F) m)
    (hOk : ∀ (blen : Nat) (m' : Mem 64), sizedBytesLen? n = some blen → blen < maxArenaLen →
      (lkDecodeModel.inv rt st roots ⋆ cell64 slot (BitVec.ofNat 64 blen) ⋆ F) m' →
      K (1#32, ()) m')
    (hFail : ∀ (v' : BitVec 64) (m' : Mem 64),
      (lkDecodeModel.inv rt st roots ⋆ cell64 slot v' ⋆ F) m' → K (0#32, ()) m') :
    lkCps lkRoSizedBytesLenSpec (o, slot, ()) K m := by
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (cell64 slot old ⋆ F)) m)
  refine ⟨mInv, n, old, F, lkDecodeInv_as_roNat hInv hden,
    by have h1 := sep_iff.mpr ⟨mInv, mRest, hu, hd, rfl, hRest⟩; framecalc using h1,
    fun blen m' h1 h2 hm' => hOk blen m' h1 h2
      (by have h3 : (Eq mInv ⋆ (cell64 slot (BitVec.ofNat 64 blen) ⋆ F)) m' :=
        by framecalc using hm'
          have h4 := sep_mono (fun _ hx => hx ▸ hInv) h3; framecalc using h4),
    fun v' m' hm' => hFail v' m'
      (by have h3 : (Eq mInv ⋆ (cell64 slot v' ⋆ F)) m' := by framecalc using hm'
          have h4 := sep_mono (fun _ hx => hx ▸ hInv) h3; framecalc using h4)⟩

private theorem cv_roSbCopy_from_inv {rt o dst dstCap slot old : BitVec 64} {n : Nat}
    {dstBs : List UInt8} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {K : Post [i32]}
    (hden : lkDecodeModel.den st o (.nat n)) (hdstL : dstBs.length = dstCap.toNat)
    (hm : (lkDecodeModel.inv rt st roots ⋆ Eq (dstBs.At dst) ⋆ cell64 slot old ⋆ F) m)
    (hOk : ∀ (cp tl : List UInt8) (m' : Mem 64),
      cp.length + tl.length = dstCap.toNat → cp.length < maxArenaLen → encodeBytesU8 cp = n →
      (lkDecodeModel.inv rt st roots ⋆ Eq ((cp ++ tl).At dst) ⋆
        cell64 slot (BitVec.ofNat 64 cp.length) ⋆ F) m' → K (1#32, ()) m')
    (hFail : ∀ (v' : BitVec 64) (m' : Mem 64),
      (lkDecodeModel.inv rt st roots ⋆ region dst dstCap.toNat ⋆ cell64 slot v' ⋆ F) m' →
      K (0#32, ()) m') :
    lkCps lkRoSizedBytesCopySpec (o, dst, dstCap, slot, ()) K m := by
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st roots ⋆ (Eq (dstBs.At dst) ⋆ cell64 slot old ⋆ F)) m)
  refine ⟨mInv, n, dstBs, old, F, lkDecodeInv_as_roNat hInv hden, hdstL,
    by have h1 := sep_iff.mpr ⟨mInv, mRest, hu, hd, rfl, hRest⟩; framecalc using h1,
    fun cp tl m' h1 h2 h3 hm' => hOk cp tl m' h1 h2 h3
      (by have h4 : (Eq mInv ⋆ (Eq ((cp ++ tl).At dst) ⋆
              cell64 slot (BitVec.ofNat 64 cp.length) ⋆ F)) m' := by framecalc using hm'
          have h5 := sep_mono (P := Eq mInv) (P' := lkDecodeModel.inv rt st roots)
            (fun _ hx => hx ▸ hInv) h4; framecalc using h5),
    fun v' m' hm' => by
      have h4 : (Eq mInv ⋆ (Eq (dstBs.At dst) ⋆ cell64 slot v' ⋆ F)) m' := by framecalc using hm'
      have h5 := sep_mono (P := Eq mInv) (P' := lkDecodeModel.inv rt st roots)
        (fun _ hx => hx ▸ hInv) h4
      have h6 := sep_mono (P := Eq (dstBs.At dst)) (P' := region dst dstCap.toNat)
        (fun _ h => ⟨dstBs, hdstL, h.symm⟩) (by fperm h5)
      exact hFail v' m' (by fperm h6)⟩

private theorem cv_allocMap_erase_insert {m : AllocMap} {p : BitVec 64} {c : Nat}
    (hnone : m p = none) : AllocMap.erase (AllocMap.insert m p c) p = m := by
  funext q; by_cases hqp : q = p
  · subst hqp; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hqp]

private theorem cv_free4_keepH {rt wb ib pb hdr : BitVec 64} {capW capI capP capH : Nat}
    {H : LkHeapMap} {raw0 : RawMap} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {K : Mem 64 → Prop}
    (hrawH : raw0 hdr = none)
    (hrawP : (raw0.insert hdr capH) pb = none)
    (hrawI : ((raw0.insert hdr capH).insert pb capP) ib = none)
    (hrawW : (((raw0.insert hdr capH).insert pb capP).insert ib capI) wb = none)
    (hwbL : lkDecodeModel.rawLive
      (H, (((raw0.insert hdr capH).insert pb capP).insert ib capI).insert wb capW) wb capW capW)
    (hibL : lkDecodeModel.rawLive
      (H, ((raw0.insert hdr capH).insert pb capP).insert ib capI) ib capI capI)
    (hpbL : lkDecodeModel.rawLive (H, (raw0.insert hdr capH).insert pb capP) pb capP capP)
    (hhdrL : lkDecodeModel.rawLive (H, raw0.insert hdr capH) hdr capH capH)
    (hm : (lkDecodeModel.inv rt
        (H, (((raw0.insert hdr capH).insert pb capP).insert ib capI).insert wb capW) roots ⋆
      region wb capW ⋆ region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆ F) m)
    (hK : ∀ m', (lkDecodeModel.inv rt (H, raw0) roots ⋆ F) m' → K m') :
    lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
    lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
    lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
    lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => K mD) mC) mB) mA) m := by
  refine lkDecodeMheapFree_raw_keepH hwbL (by framecalc using hm) fun mA hmA => ?_
  rw [cv_allocMap_erase_insert hrawW] at hmA
  refine lkDecodeMheapFree_raw_keepH hibL (by framecalc using hmA) fun mB hmB => ?_
  rw [cv_allocMap_erase_insert hrawI] at hmB
  refine lkDecodeMheapFree_raw_keepH hpbL (by framecalc using hmB) fun mC hmC => ?_
  rw [cv_allocMap_erase_insert hrawP] at hmC
  refine lkDecodeMheapFree_raw_keepH hhdrL (by framecalc using hmC) fun mD hmD => ?_
  rw [cv_allocMap_erase_insert hrawH] at hmD
  exact hK mD hmD

private theorem cv_presReach_of_sub {H H' : LkHeapMap} {raw : RawMap} {roots : Bag}
    (hsub : H ⊆_heap H') : LkDecodePreservesReach (H, raw) (H', raw) roots (fun _ => True) :=
  ⟨⟨fun _ _ _ hd => lkDecodeDenNz_mono hsub hd, fun _ _ _ _ hl => hl⟩,
   fun p o _ ho => hsub p o trivial ho⟩

private theorem cv_extFramed_insert_raw {raw0 : RawMap} {p : BitVec 64} {c : Nat}
    {P R : Mem 64 → Prop} (hFr : LkExtFramed raw0 R)
    (hP : ∀ m, P m → p ∈ m) :
    LkExtFramed (raw0.insert p c) (P ⋆ R) := by
  intro q cq hq m hm
  by_cases hqp : q = p
  · subst hqp; exact sep_mem_of_left hm hP
  · simp only [AllocMap.insert, ite_eq_right hqp] at hq
    exact sep_mem_of_left (by fperm hm) (hFr q cq hq)

private theorem cv_post_exec_reach {rt outRc outBuf wb ib pb hdr ilen outLen : BitVec 64}
    {capW capI capP capH : Nat} {wBs' : List UInt8} {stExec : BitVec 64}
    {H : LkHeapMap} {raw : RawMap} {roots : Bag} {F : Mem 64 → Prop} {m11 : Mem 64}
    {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hFr : LkExtFramed raw F)
    (hrawH : raw hdr = none) (hrawP : (raw.insert hdr capH) pb = none)
    (hrawI : ((raw.insert hdr capH).insert pb capP) ib = none)
    (hrawW : (((raw.insert hdr capH).insert pb capP).insert ib capI) wb = none)
    (hcapHPos : 0 < capH) (hcapPPos : 0 < capP) (hcapIPos : 0 < capI) (hcapWPos : 0 < capW)
    (hcapWLt : capW ≤ 2 ^ 64) (hilenHi : ilen.toNat ≤ 4096) (houtLe : outLen.toNat ≤ 4096)
    (hwLenGe : 16 + ilen.toNat + outLen.toNat ≤ wBs'.length) (hwLenLeCap : wBs'.length ≤ capW)
    (hwbL : lkDecodeModel.rawLive
      (H, (((raw.insert hdr capH).insert pb capP).insert ib capI).insert wb capW) wb capW capW)
    (hibL : lkDecodeModel.rawLive
      (H, ((raw.insert hdr capH).insert pb capP).insert ib capI) ib capI capI)
    (hpbL : lkDecodeModel.rawLive (H, (raw.insert hdr capH).insert pb capP) pb capP capP)
    (hhdrL : lkDecodeModel.rawLive (H, raw.insert hdr capH) hdr capH capH)
    (hm11Rest : (lkDecodeModel.inv rt
        (H, (((raw.insert hdr capH).insert pb capP).insert ib capI).insert wb capW) roots ⋆
      Eq (wBs'.At wb) ⋆
      region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
      region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆
      cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m11)
    (hRetZero : ∀ ex' m', (lkDecodeModel.inv rt (H, raw) (bagAdd ex' roots) ⋆
      cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m' → Q (0#32, ()) m')
    (hOut : ∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach (H, raw) st' roots (fun _ => True) →
      SfV2NewMpzOnly H st'.1 →
      (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st' rcN (.nat nR)) →
      (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st' bufN (.nat nB)) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
            (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) roots))) ⋆
       cell64 outRc rcN ⋆ cell64 outBuf bufN ⋆ F) m' → Q (ret, ()) m') :
    (if stExec ≠ 0#64 then
      lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
      lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
      lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => Q (0#32, ()) mD) mC) mB) mA) m11
    else
      lkCps lqb0LoadLeSpec (wb, 0#64, 8#64, ()) (fun (rcVal, ()) m14 =>
      lkCps lqb0LoadLeSpec (wb, 8#64, 8#64, ()) (fun (resLen, ()) m15 =>
        if outLen.ult resLen = true then
          lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
          lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
          lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
          lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => Q (0#32, ()) mD) mC) mB) mA) m15
        else
          lkCps lkNatFromU64Spec (rt, rcVal, ()) (fun (rcNat, ()) m16 =>
            if rcNat = 0#64 then
              lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
              lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
              lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
              lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => Q (0#32, ()) mD) mC) mB) mA) m16
            else
              lkCps lkSfNatFromSizedBytesRealSpec (rt, wb + 16#64 + ilen, resLen, ())
                (fun (bufNat, ()) m17 =>
                if bufNat = 0#64 then
                  lkCps lkDecExtUncondSpec (rt, rcNat, ()) (fun _ m18 =>
                  lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
                  lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
                  lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
                  lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => Q (0#32, ()) mD) mC) mB) mA)
                    m18) m17
                else
                  ∃ (oR0 oB0 : BitVec 64) (Ro : Mem 64 → Prop),
                    (cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ Ro) m17 ∧
                    ∀ m18, (cell64 outRc rcNat ⋆ cell64 outBuf bufNat ⋆ Ro) m18 →
                      lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
                      lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
                      lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
                      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => Q (1#32, ()) mD)
                        mC) mB) mA) m18) m16) m15) m14) m11) := by
  let raw2 := (raw.insert hdr capH).insert pb capP
  let raw3 := raw2.insert ib capI
  let raw4 := raw3.insert wb capW
  have hWToReg : ∀ (R : Mem 64 → Prop) (mX : Mem 64),
      (Eq (wBs'.At wb) ⋆ region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆ R) mX →
      (region wb capW ⋆ R) mX := fun R mX hmX => by
    have h1 := sep_mono (P := Eq (wBs'.At wb)) (P' := region wb wBs'.length)
      (fun _ hx => ⟨wBs', rfl, hx.symm⟩)
      (by fperm hmX : (Eq (wBs'.At wb) ⋆
        (region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆ R)) mX)
    have h2 := sf_region_merge (a := wb) (n₁ := wBs'.length) (n₂ := capW - wBs'.length)
      (by omega) (by fperm h1)
    rw [Nat.add_sub_of_le hwLenLeCap] at h2; fperm h2
  have hFail0 : ∀ (ex' : Bag) (mX : Mem 64),
      (lkDecodeModel.inv rt (H, raw4) (bagAdd ex' roots) ⋆ Eq (wBs'.At wb) ⋆
       region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
       region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆
       cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
      lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
      lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => Q (0#32, ()) mD) mC) mB) mA) mX := by
    intro ex' mX hmX
    have h1 := hWToReg _ mX (by fperm hmX)
    exact cv_free4_keepH hrawH hrawP hrawI hrawW hwbL hibL hpbL hhdrL (by fperm h1) fun mD hmD =>
      hRetZero ex' mD (by fperm hmD)
  by_cases hst : stExec ≠ 0#64
  · rw [ite_eq_left hst]; exact hFail0 bagEmpty m11 (by rw [bagAdd_empty_left]; exact hm11Rest)
  rw [ite_eq_right hst]
  refine ⟨wBs', _, by omega, by decide, by rw [show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (8#64 : BitVec 64).toNat = 8 from rfl]; omega, by framecalc using hm11Rest, ?_⟩
  refine ⟨wBs', _, by omega, by decide, by rw [show (8#64 : BitVec 64).toNat = 8 from rfl]; omega,
    by framecalc using hm11Rest, ?_⟩
  dsimp only
  let rcVal : BitVec 64 :=
    BitVec.ofNat 64 (loadLE (bytesToNats wBs') (0#64 : BitVec 64).toNat (8#64 : BitVec 64).toNat)
  let resLen : BitVec 64 :=
    BitVec.ofNat 64 (loadLE (bytesToNats wBs') (8#64 : BitVec 64).toNat (8#64 : BitVec 64).toNat)
  by_cases hrl : outLen.ult resLen = true
  · rw [ite_eq_left hrl]; exact hFail0 bagEmpty m11 (by rw [bagAdd_empty_left]; exact hm11Rest)
  rw [ite_eq_right hrl]
  have hresLe : resLen.toNat ≤ outLen.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq] at hrl; omega
  let Frest : Mem 64 → Prop :=
    Eq (wBs'.At wb) ⋆ region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
    region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F
  refine lkDecodeInv_nat_from_u64_reachMpz (F := Frest) (by dsimp only [Frest]; fperm hm11Rest)
    (fun m12 hm12 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFail0 bagEmpty m12 (by rw [bagAdd_empty_left]; dsimp only [Frest] at hm12; fperm hm12))
    fun rcNat H1 m12 hrc0 hSub1 hNm1 hRcObj hrcDen hm12 => ?_
  dsimp only; rw [ite_eq_right hrc0]
  have hOffEq : wb + 16#64 + ilen = wb + BitVec.ofNat 64 (16 + ilen.toNat) := by
    rw [BitVec.add_assoc]; congr 1
  obtain ⟨pre, mid, suf, hpreL, hmidL, hcat, hmSl⟩ := cv_split_work_slice (wb := wb) (bs := wBs')
    (off := 16 + ilen.toNat) (len := resLen.toNat) (by omega) (by omega)
    (by dsimp only [Frest] at hm12; fperm hm12 : (Eq (wBs'.At wb) ⋆ _) m12)
  have hlenCat : pre.length + mid.length + suf.length = wBs'.length := by
    have := congrArg List.length hcat; simpa [List.length_append, Nat.add_assoc] using this
  rw [← hOffEq] at hmSl
  have hRejoin : ∀ (R : Mem 64 → Prop) (mX : Mem 64),
      (bytes (wb + 16#64 + ilen) mid ⋆ Eq (pre.At wb) ⋆
        Eq (suf.At (wb + BitVec.ofNat 64 (16 + ilen.toNat + resLen.toNat))) ⋆ R) mX →
      (Eq (wBs'.At wb) ⋆ R) mX := fun R mX hX => by
    rw [hOffEq] at hX; unfold bytes at hX
    have h1 : (Eq ((mid ++ suf).At (wb + BitVec.ofNat 64 (16 + ilen.toNat))) ⋆
        Eq (pre.At wb) ⋆ R) mX := by
      rw [Mem.At_append_sep mid suf _ (by omega), hmidL, BitVec.add_assoc, ← BitVec.ofNat_add]
      fperm hX
    have h2 : (Eq ((pre ++ (mid ++ suf)).At wb) ⋆ R) mX := by
      rw [Mem.At_append_sep pre (mid ++ suf) wb (by simp only [List.length_append]; omega), hpreL]
      fperm h1
    rwa [← List.append_assoc, hcat] at h2
  let Fsl : Mem 64 → Prop :=
    Eq (pre.At wb) ⋆ Eq (suf.At (wb + BitVec.ofNat 64 (16 + ilen.toNat + resLen.toNat))) ⋆
    region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
    region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F
  have hFr4 : LkExtFramed raw4 (bytes (wb + 16#64 + ilen) mid ⋆ Fsl) := by
    have h1 : LkExtFramed (raw.insert hdr capH) (region hdr capH ⋆ F) :=
      cv_extFramed_insert_raw hFr (fun _ hx => region_mem_base hcapHPos hx)
    have h2 : LkExtFramed raw2 (region pb capP ⋆ (region hdr capH ⋆ F)) :=
      cv_extFramed_insert_raw h1 (fun _ hx => region_mem_base hcapPPos hx)
    have h3 : LkExtFramed raw3 (region ib capI ⋆ (region pb capP ⋆ (region hdr capH ⋆ F))) :=
      cv_extFramed_insert_raw h2 (fun _ hx => region_mem_base hcapIPos hx)
    have h4 : LkExtFramed raw4
        (region wb capW ⋆ (region ib capI ⋆ (region pb capP ⋆ (region hdr capH ⋆ F)))) :=
      cv_extFramed_insert_raw h3 (fun _ hx => region_mem_base hcapWPos hx)
    intro q cq hq mX hmX
    have h5 := hRejoin (region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
      region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆
        F)
      mX (by dsimp only [Fsl] at hmX; fperm hmX)
    have h6 := hWToReg _ mX (by fperm h5)
    exact sep_mem_of_left (by fperm h6 :
      ((region wb capW ⋆ (region ib capI ⋆ (region pb capP ⋆ (region hdr capH ⋆ F)))) ⋆ _) mX)
      (h4 q cq hq)
  refine lkDecodeInv_nat_from_sized_bytes_reachMpz (F := Fsl) hrt0
    (Nat.lt_of_le_of_lt hresLe (by omega)) hmidL
    (by dsimp only [Fsl]; fperm hmSl)
    (fun m13 hm13 => by
      dsimp only; rw [ite_eq_left rfl]
      refine lkDecodeInv_dec_fresh_mpz_eqH hFr4 hRcObj (by fperm hm13) fun m14 ex14 hm14 => ?_
      have hm14' := hRejoin _ m14 (by dsimp only [Fsl] at hm14; fperm hm14)
      exact hFail0 ex14 m14 (by fperm hm14'))
    fun bufNat H2 nB m13 hbuf0 hSub2 hNm2 hbufDen hm13 => ?_
  dsimp only; rw [ite_eq_right hbuf0]
  have hm13' := hRejoin _ m13 (by dsimp only [Fsl] at hm13; fperm hm13)
  refine ⟨0#64, 0#64, _, by framecalc using hm13', fun m14 hm14 => ?_⟩
  have h14W := hWToReg _ m14 (by unfold bytes at hm14; fperm hm14)
  have hBagEq : bagAdd (bagSingle bufNat) (bagAdd (bagSingle rcNat) roots) =
      bagAdd bagEmpty (bagAdd (if rcNat = 0#64 then bagEmpty else bagSingle rcNat)
        (bagAdd (if bufNat = 0#64 then bagEmpty else bagSingle bufNat) roots)) := by
    rw [ite_eq_right hrc0, ite_eq_right hbuf0]; funext q; simp only [bagAdd, bagEmpty]; omega
  rw [hBagEq] at h14W
  have hDom1 : ∀ p, H1 p = none → H p = none := fun p hp => by
    cases h0p : H p with
    | none => rfl
    | some o0 => obtain ⟨_, h1, _⟩ := hSub1 p o0 trivial h0p; rw [hp] at h1; cases h1
  have hSub12 : H ⊆_heap H2 := fun p o _ hp =>
    let ⟨o1, h1, hp1, ht1, ho1, hc1⟩ := hSub1 p o trivial hp
    let ⟨o2, h2, hp2, ht2, ho2, hc2⟩ := hSub2 p o1 trivial h1
    ⟨o2, h2, hp2.trans hp1, ht2.trans ht1, ho2.trans ho1, hc2.trans hc1⟩
  refine cv_free4_keepH (H := H2) (F := cell64 outRc rcNat ⋆ cell64 outBuf bufNat ⋆ F)
    hrawH hrawP hrawI hrawW hwbL hibL hpbL hhdrL (by fperm h14W)
    fun m15 hm15 => ?_
  exact hOut 1#32 rcNat bufNat (H2, raw) bagEmpty m15
    (cv_presReach_of_sub hSub12)
    (sfV2NewMpzOnly_trans_sub hNm1 hNm2 hDom1)
    (Or.inr ⟨rcVal.toNat, lkDecodeDenNz_mono hSub2 hrcDen⟩)
    (Or.inr ⟨nB, hbufDen⟩) (by fperm hm15)

public section

/-! ## 1. Reachability- & `SfV2NewMpzOnly`-Preserving `lk_sf_corevm_exec_cb` -/

/-- Full reachability + `SfV2NewMpzOnly` total-safety theorem for real compiled
`lk_sf_corevm_exec_cb` (`lkSfCoreVmExecCbExtSpec`): preserves `raw` identically (ZERO raw leaks!)
and guarantees `LkDecodePreservesReach` AND `SfV2NewMpzOnly` on EVERY path! -/
theorem lkSfCoreVmExecCbExt_total_safe_reach
    {rt progNat inbufNat scrLen outRc outBuf : BitVec 64}
    {nProg nIn : Nat} {H : LkHeapMap} {raw : RawMap} {roots : Bag} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64) (hoR0 : outRc ≠ 0#64) (hoB0 : outBuf ≠ 0#64)
    (hFr : LkExtFramed raw F)
    (hPden : lkDecodeModel.den (H, raw) progNat (.nat nProg))
    (hIden : lkDecodeModel.den (H, raw) inbufNat (.nat nIn))
    (hm : (lkDecodeModel.inv rt (H, raw) roots ⋆
           cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m)
    (hOut : ∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesReach (H, raw) st' roots (fun _ => True) →
      SfV2NewMpzOnly H st'.1 →
      (rcN = 0#64 ∨ ∃ nR : Nat, lkDecodeModel.den st' rcN (.nat nR)) →
      (bufN = 0#64 ∨ ∃ nB : Nat, lkDecodeModel.den st' bufN (.nat nB)) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rcN = 0#64 then bagEmpty else bagSingle rcN)
            (bagAdd (if bufN = 0#64 then bagEmpty else bagSingle bufN) roots))) ⋆
       cell64 outRc rcN ⋆ cell64 outBuf bufN ⋆ F) m' →
      Q (ret, ()) m') :
    lkCps lkSfCoreVmExecCbExtSpec (rt, progNat, inbufNat, scrLen, outRc, outBuf, ()) Q m := by
  have hRetZero : ∀ (ex' : Bag) (m' : Mem 64),
      (lkDecodeModel.inv rt (H, raw) (bagAdd ex' roots) ⋆
       cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m' → Q (0#32, ()) m' := fun ex' m' hm' =>
    hOut 0#32 0#64 0#64 (H, raw) ex' m' (LkDecodePreservesReach.refl _ _ _) (sfV2NewMpzOnly_refl H)
      (Or.inl rfl) (Or.inl rfl) (by simp only [↓reduceIte, bagAdd_empty_left]; exact hm')
  dsimp only [lkSfCoreVmExecCbExtSpec, lkSfCoreVmExecCbSpec, lkCps]
  have h0 : ¬ (rt = 0#64 ∨ outRc = 0#64 ∨ outBuf = 0#64) :=
    not_or.mpr ⟨hrt0, not_or.mpr ⟨hoR0, hoB0⟩⟩
  rw [ite_eq_right h0]
  by_cases hs : (16384#64 : BitVec 64).ult scrLen = true
  · rw [ite_eq_left hs]; exact hRetZero bagEmpty m (by rw [bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hs]
  have hscrLe : scrLen.toNat ≤ 16384 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hs
    rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl] at hs; omega
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm)
    (fun m1 hm1 => by dsimp only; rw [ite_eq_left rfl]
                      exact hRetZero bagEmpty m1 (by rw [bagAdd_empty_left]; framecalc using hm1))
    fun hdr capH m1 hhdr0 hrawH h48H _ hfitH hhdrL hm1 => ?_
  dsimp only; rw [ite_eq_right hhdr0]
  have h48H' : 48 ≤ capH := h48H
  have hFree1 : ∀ mX, (lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆ region hdr 40 ⋆
      region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mY => Q (0#32, ()) mY) mX := fun mX hmX => by
    have hmg := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega) (by fperm hmX)
    rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at hmg
    exact lkDecodeMheapFree_raw_keepH hhdrL (by framecalc using hmg) fun mF hmF => by
      rw [cv_allocMap_erase_insert hrawH] at hmF
      exact hRetZero bagEmpty mF (by rw [bagAdd_empty_left]; framecalc using hmF)
  have hm1Sp : (lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆ region hdr 40 ⋆
      region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m1 := by
    have h48 := sf_region_merge (a := hdr) (n₁ := 48) (n₂ := capH - 48) (by omega) (by fperm hm1)
    rw [Nat.add_sub_of_le h48H'] at h48
    have h40 := sf_region_split (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega)
      (by rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)]; exact h48)
    framecalc using h40
  obtain ⟨wsH, hwsHL, hm1H⟩ := sf_region_split_u64s (base := hdr) (n := 5) (m := m1) (by decide)
    (by framecalc using hm1Sp)
  rcases wsH with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hwsHL)
  simp only [array64, sep_emp, BitVec.add_assoc] at hm1H
  refine ⟨v0, v1, _, by framecalc using hm1H, fun m2 hm2 => ?_⟩
  have hFreeHdr5 : ∀ a0 a1 a2 a3 a4 mX,
      (lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆
       cell64 hdr a0 ⋆ cell64 (hdr + 8#64) a1 ⋆ cell64 (hdr + 16#64) a2 ⋆
       cell64 (hdr + 24#64) a3 ⋆ cell64 (hdr + 32#64) a4 ⋆ region (hdr + 40#64) (capH - 40) ⋆
       cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mY => Q (0#32, ()) mY) mX :=
    fun a0 a1 a2 a3 a4 mX hmX => hFree1 mX (by have h := cv_hdr5_to_reg (by fperm hmX); fperm h)
  refine cv_roSbLen_from_inv (st := (H, raw.insert hdr capH)) hPden (by framecalc using hm2)
    (fun plenN m3 _ _ hm3 => ?_)
    (fun v' m3 hm3 => by
      dsimp only; rw [ite_eq_left rfl]; exact hFreeHdr5 v' 0#64 v2 v3 v4 m3 (by fperm hm3))
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine cv_roSbLen_from_inv (st := (H, raw.insert hdr capH)) hIden (by framecalc using hm3)
    (fun ilenN m4 _ _ hm4 => ?_)
    (fun v' m4 hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFreeHdr5 (BitVec.ofNat 64 plenN) v' v2 v3 v4 m4 (by fperm hm4))
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let plen : BitVec 64 := BitVec.ofNat 64 plenN
  let ilen : BitVec 64 := BitVec.ofNat 64 ilenN
  refine ⟨plen, ilen, _, by framecalc using hm4, ?_⟩
  by_cases hbd : plen.ult 16#64 = true ∨ (16384#64 : BitVec 64).ult plen = true ∨
      (4096#64 : BitVec 64).ult ilen = true
  · rw [ite_eq_left hbd]; exact hFreeHdr5 plen ilen v2 v3 v4 m4 (by fperm hm4)
  rw [ite_eq_right hbd]
  have ⟨hpGe, hbd2⟩ := not_or.mp hbd; have ⟨hpLe, hiLe⟩ := not_or.mp hbd2
  have hplenLo : 16 ≤ plen.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq] at hpGe
    rw [show (16#64 : BitVec 64).toNat = 16 from rfl] at hpGe; omega
  have hplenHi : plen.toNat ≤ 16384 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hpLe
    rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl] at hpLe; omega
  have hilenHi : ilen.toNat ≤ 4096 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hiLe
    rw [show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hiLe; omega
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm4)
    (fun m5 hm5 => by
      dsimp only; rw [ite_eq_left rfl]; exact hFreeHdr5 plen ilen v2 v3 v4 m5 (by fperm hm5))
    fun pb capP m5 hpb0 hrawP hpLeP _ _ hpbL hm5 => ?_
  dsimp only; rw [ite_eq_right hpb0]
  let raw2 := (raw.insert hdr capH).insert pb capP
  let iCap : BitVec 64 := if (0#64 : BitVec 64).ult ilen then ilen else 1#64
  have hiCapLe : ilen.toNat ≤ iCap.toNat ∧ iCap.toNat ≤ 4096 := by
    dsimp only [iCap]; by_cases h0i : (0#64 : BitVec 64).ult ilen = true
    · rw [ite_eq_left h0i]; exact ⟨Nat.le_refl _, hilenHi⟩
    · rw [ite_eq_right h0i]; simp only [BitVec.ult, decide_eq_true_eq] at h0i
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0i
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm5)
    (fun m6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      have hpbM := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat)
        (by omega) (by fperm hm6)
      rw [Nat.add_sub_of_le hpLeP] at hpbM
      refine lkDecodeMheapFree_raw_keepH hpbL (by framecalc using hpbM) fun m6b hm6b => ?_
      rw [cv_allocMap_erase_insert hrawP] at hm6b
      exact hFreeHdr5 plen ilen v2 v3 v4 m6b (by fperm hm6b))
    fun ib capI m6 hib0 hrawI hiLeI _ _ hibL hm6 => ?_
  dsimp only; rw [ite_eq_right hib0]
  let raw3 := raw2.insert ib capI
  have hFree3 : ∀ a0 a1 a2 a3 a4 mX,
      (lkDecodeModel.inv rt (H, raw3) roots ⋆
       region ib iCap.toNat ⋆ region (ib + BitVec.ofNat 64 iCap.toNat) (capI - iCap.toNat) ⋆
       region pb plen.toNat ⋆ region (pb + BitVec.ofNat 64 plen.toNat) (capP - plen.toNat) ⋆
       cell64 hdr a0 ⋆ cell64 (hdr + 8#64) a1 ⋆ cell64 (hdr + 16#64) a2 ⋆
       cell64 (hdr + 24#64) a3 ⋆ cell64 (hdr + 32#64) a4 ⋆ region (hdr + 40#64) (capH - 40) ⋆
       cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mA =>
      lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mB =>
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mC => Q (0#32, ()) mC) mB) mA) mX := by
    intro a0 a1 a2 a3 a4 mX hmX
    have hiM := sf_region_merge (a := ib) (n₁ := iCap.toNat) (n₂ := capI - iCap.toNat) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hiLeI] at hiM
    have hpM := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat) (by omega)
      (by fperm hiM)
    rw [Nat.add_sub_of_le hpLeP] at hpM
    refine lkDecodeMheapFree_raw_keepH hibL (by framecalc using hpM) fun mA hmA => ?_
    rw [cv_allocMap_erase_insert hrawI] at hmA
    refine lkDecodeMheapFree_raw_keepH hpbL (by framecalc using hmA) fun mB hmB => ?_
    rw [cv_allocMap_erase_insert hrawP] at hmB
    exact hFreeHdr5 a0 a1 a2 a3 a4 mB (by fperm hmB)
  obtain ⟨pBs0, hpBs0L, hm6P⟩ := cv_region_unp (by fperm hm6 : (region pb plen.toNat ⋆ _) m6)
  refine cv_roSbCopy_from_inv (st := (H, raw3)) hPden hpBs0L (by framecalc using hm6P)
    (fun cpP tlP m7 hcpPTot _ _ hm7 => ?_)
    (fun v' m7 hm7 => by
      dsimp only; rw [ite_eq_left rfl]; exact hFree3 v' ilen v2 v3 v4 m7 (by fperm hm7))
  have hcpPLe : cpP.length ≤ plen.toNat := by omega
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let pBs := cpP ++ tlP
  have hpBsL : pBs.length = plen.toNat := by simp [pBs, hcpPTot]
  have hPbToReg : ∀ (R : Mem 64 → Prop) (mX : Mem 64), (Eq (pBs.At pb) ⋆ R) mX →
      (region pb plen.toNat ⋆ R) mX := fun _ _ hX => sep_mono (fun _ hx => ⟨pBs, hpBsL, hx.symm⟩) hX
  obtain ⟨iBs0, hiBs0L, hm7I⟩ := cv_region_unp (by fperm hm7 : (region ib iCap.toNat ⋆ _) m7)
  refine cv_roSbCopy_from_inv (st := (H, raw3)) hIden hiBs0L (by framecalc using hm7I)
    (fun cpI tlI m8 hcpITot _ _ hm8 => ?_)
    (fun v' m8 hm8 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFree3 (BitVec.ofNat 64 cpP.length) v' v2 v3 v4 m8
        (by have h1 := hPbToReg _ m8 (by framecalc using hm8); fperm h1))
  have hcpILe : cpI.length ≤ iCap.toNat := by dsimp only [iCap] at hcpITot ⊢; omega
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  let iFullBs := cpI ++ tlI
  have hiFullL : iFullBs.length = iCap.toNat := by
    dsimp only [iFullBs, iCap] at hcpITot ⊢; simp [hcpITot]
  have hIbToReg : ∀ (R : Mem 64 → Prop) (mX : Mem 64), (Eq (iFullBs.At ib) ⋆ R) mX →
      (region ib iCap.toNat ⋆ R) mX :=
    fun _ _ hX => sep_mono (fun _ hx => ⟨iFullBs, hiFullL, hx.symm⟩) hX
  refine ⟨pBs, _, hpBsL, by framecalc using hm8, fun _ hVal => ?_, fun _ => by
    dsimp only; rw [ite_eq_left rfl]
    have h1 := hPbToReg _ m8 (by framecalc using hm8)
    have h2 := hIbToReg _ m8 (by framecalc using h1)
    exact hFree3 (BitVec.ofNat 64 cpP.length) (BitVec.ofNat 64 cpI.length) v2 v3 v4 m8
      (by fperm h2)⟩
  dsimp only; rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
  refine ⟨pBs, _, by omega, by decide,
    by rw [show (8#64 : BitVec 64).toNat = 8 from rfl]; omega,
    by framecalc using hm8, ?_⟩
  dsimp only
  generalize BitVec.ofNat 64 (loadLE (bytesToNats pBs) (8#64 : BitVec 64).toNat
    (8#64 : BitVec 64).toNat) = w1
  let outLen := w1 &&& 0xFFFFFFFF#64
  let maxD := w1 >>> 32#64
  by_cases hod : (4096#64 : BitVec 64).ult outLen = true ∨ (64#64 : BitVec 64).ult maxD = true
  · rw [ite_eq_left hod]
    have h1 := hPbToReg _ m8 (by framecalc using hm8)
    have h2 := hIbToReg _ m8 (by framecalc using h1)
    exact hFree3 (BitVec.ofNat 64 cpP.length) (BitVec.ofNat 64 cpI.length) v2 v3 v4 m8 (by fperm h2)
  rw [ite_eq_right hod]
  have ⟨hoLe, hdLe⟩ := not_or.mp hod
  have houtLe : outLen.toNat ≤ 4096 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hoLe
    rw [show (4096#64 : BitVec 64).toNat = 4096 from rfl] at hoLe; omega
  have hmaxDLe : maxD.toNat ≤ 64 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hdLe
    rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hdLe; omega
  let aLen := ilen + outLen + scrLen
  let aAl := ((aLen + 7#64) >>> 3#64) <<< 3#64
  let needW := 16#64 + aAl + 64#64 + (maxD + 1#64) * 2080#64
  have haLenTn : aLen.toNat = ilen.toNat + outLen.toNat + scrLen.toNat := by
    dsimp only [aLen]; simp only [BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have haAlTn : aAl.toNat = ((aLen.toNat + 7) / 8) * 8 := by
    dsimp only [aAl]
    have h7 : (aLen + 7#64).toNat = aLen.toNat + 7 := by
      rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hshr : ((aLen + 7#64) >>> 3#64).toNat = (aLen.toNat + 7) / 8 := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h7,
        show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftRight_eq_div_pow]
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hshr,
      show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hneedWTn : needW.toNat = 16 + aAl.toNat + 64 + (maxD.toNat + 1) * 2080 := by
    dsimp only [needW]
    have hmd1 : (maxD + 1#64).toNat = maxD.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hmul : ((maxD + 1#64) * 2080#64).toNat = (maxD.toNat + 1) * 2080 := by
      rw [BitVec.toNat_mul, hmd1, show (2080#64 : BitVec 64).toNat = 2080 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_add, hmul, show (16#64 : BitVec 64).toNat = 16 from rfl,
      show (64#64 : BitVec 64).toNat = 64 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm8)
    (fun m9 hm9 => by
      dsimp only; rw [ite_eq_left rfl]
      have h1 := hPbToReg _ m9 (by framecalc using hm9)
      have h2 := hIbToReg _ m9 (by framecalc using h1)
      exact hFree3 (BitVec.ofNat 64 cpP.length) (BitVec.ofNat 64 cpI.length) v2 v3 v4 m9
        (by fperm h2))
    fun wb capW m9 hwb0 hrawW hwLeW _ _ hwbL hm9 => ?_
  dsimp only; rw [ite_eq_right hwb0]
  let raw4 := raw3.insert wb capW
  refine ⟨v2, v3, v4, _, by framecalc using hm9, fun m10 hm10 => ?_⟩
  obtain ⟨wBs0, hwBs0L, hm10W⟩ := cv_region_unp (by fperm hm10 : (region wb needW.toNat ⋆ _) m10)
  let cfgBs := NatBytes.encodeU64LE scrLen.toNat ++
    NatBytes.encodeU64LE (1048576#64 : BitVec 64).toNat ++ NatBytes.encodeU64LE needW.toNat
  have hlen8 : ∀ n : Nat, (NatBytes.encodeU64LE n).length = 8 := fun _ => rfl
  have hcfgLen : cfgBs.length = 24 := by simp [cfgBs, hlen8]
  have hcfgDrop : Accel.CoreVM.decodeU64LE (cfgBs.drop 16) = needW.toNat := by
    dsimp only [cfgBs]
    rw [List.drop_append_of_le_length (by simp [hlen8]),
      List.drop_eq_nil_of_le (by simp [hlen8]), List.nil_append, cv_decodeU64LE_encode]
  have hcfgMem : (Eq (cfgBs.At (hdr + 16#64)) ⋆ lkDecodeModel.inv rt (H, raw4) roots ⋆
      Eq (pBs.At pb) ⋆ Eq (iFullBs.At ib) ⋆ Eq (wBs0.At wb) ⋆
      region (wb + BitVec.ofNat 64 needW.toNat) (capW - needW.toNat) ⋆
      region (ib + BitVec.ofNat 64 iCap.toNat) (capI - iCap.toNat) ⋆
      region (pb + BitVec.ofNat 64 plen.toNat) (capP - plen.toNat) ⋆
      cell64 hdr (BitVec.ofNat 64 cpP.length) ⋆ cell64 (hdr + 8#64) (BitVec.ofNat 64 cpI.length) ⋆
      region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m10 := by
    have h1 := cv_cell64_three_eq_cfg (hdr + 16#64) scrLen 1048576#64 needW
    simp only [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide,
      show (16#64 : BitVec 64) + 16#64 = 32#64 by decide] at h1
    rw [← h1]; framecalc using hm10W
  let iBs := iFullBs.take ilen.toNat
  let iTail := iFullBs.drop ilen.toNat
  have hiBsL : iBs.length = ilen.toNat := by simp [iBs, hiFullL]; exact Nat.min_eq_left hiCapLe.1
  have hiCat : iBs ++ iTail = iFullBs := List.take_append_drop ilen.toNat iFullBs
  have hiCatLen : iBs.length + iTail.length ≤ 2 ^ 64 := by
    rw [← List.length_append, hiCat, hiFullL]; omega
  rw [← hiCat, Mem.At_append_sep iBs iTail ib hiCatLen, hiBsL] at hcfgMem
  refine ⟨pBs, iBs, wBs0, cfgBs, _, hpBsL, hiBsL, hcfgLen, by rw [hcfgDrop, hwBs0L], by omega,
    by framecalc using hcfgMem, fun stExec wBs' m11 hExecRel hm11 => ?_⟩
  have hwBs'Len : wBs'.length = needW.toNat := hExecRel.1.trans hcfgDrop
  have hm11Rest : (lkDecodeModel.inv rt (H, raw4) roots ⋆ Eq (wBs'.At wb) ⋆
      region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
      region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆
      cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m11 := by
    have hcfgEq : (cell64 (hdr + 16#64) scrLen ⋆ cell64 (hdr + 24#64) 1048576#64 ⋆
        cell64 (hdr + 32#64) needW) = Eq (cfgBs.At (hdr + 16#64)) := by
      have h1 := cv_cell64_three_eq_cfg (hdr + 16#64) scrLen 1048576#64 needW
      simp only [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide,
        show (16#64 : BitVec 64) + 16#64 = 32#64 by decide] at h1
      exact h1
    rw [← hcfgEq] at hm11
    have hiEq : Eq (iFullBs.At ib) =
        (Eq (iBs.At ib) ⋆ Eq (iTail.At (ib + BitVec.ofNat 64 ilen.toNat))) := by
      rw [← hiCat, Mem.At_append_sep iBs iTail ib hiCatLen, hiBsL]
    have hm11i : (Eq (iFullBs.At ib) ⋆ Eq (pBs.At pb) ⋆ Eq (wBs'.At wb) ⋆
        cell64 (hdr + 16#64) scrLen ⋆ cell64 (hdr + 24#64) 1048576#64 ⋆
        cell64 (hdr + 32#64) needW ⋆ lkDecodeModel.inv rt (H, raw4) roots ⋆
        region (wb + BitVec.ofNat 64 needW.toNat) (capW - needW.toNat) ⋆
        region (ib + BitVec.ofNat 64 iCap.toNat) (capI - iCap.toNat) ⋆
        region (pb + BitVec.ofNat 64 plen.toNat) (capP - plen.toNat) ⋆
        cell64 hdr (BitVec.ofNat 64 cpP.length) ⋆ cell64 (hdr + 8#64) (BitVec.ofNat 64 cpI.length) ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc 0#64 ⋆ cell64 outBuf 0#64 ⋆ F) m11 := by
      rw [hiEq]; framecalc using hm11
    have h1 := hPbToReg _ m11 (by framecalc using hm11i)
    have h2 := hIbToReg _ m11 (by framecalc using h1)
    have h3 := sf_region_merge (a := ib) (n₁ := iCap.toNat) (n₂ := capI - iCap.toNat) (by omega)
      (by fperm h2)
    rw [Nat.add_sub_of_le hiLeI] at h3
    have h4 := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat) (by omega)
      (by fperm h3)
    rw [Nat.add_sub_of_le hpLeP] at h4
    have hh := cv_hdr5_to_reg (by unfold bytes at h4; fperm h4 :
      (cell64 hdr (BitVec.ofNat 64 cpP.length) ⋆ cell64 (hdr + 8#64) (BitVec.ofNat 64 cpI.length) ⋆
       cell64 (hdr + 16#64) scrLen ⋆ cell64 (hdr + 24#64) 1048576#64 ⋆
       cell64 (hdr + 32#64) needW ⋆ _) m11)
    have h5 := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega) (by fperm hh)
    rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at h5
    rw [hwBs'Len]; fperm h5
  have hwLenGe : 16 + ilen.toNat + outLen.toNat ≤ wBs'.length := by
    rw [hwBs'Len, hneedWTn]; omega
  have hwLenLeCap : wBs'.length ≤ capW := by rw [hwBs'Len]; exact hwLeW
  exact cv_post_exec_reach hrt0 hFr hrawH hrawP hrawI hrawW
    (by omega) (by omega) (by omega) (by omega) (by omega) hilenHi houtLe
    hwLenGe hwLenLeCap hwbL hibL hpbL hhdrL hm11Rest hRetZero hOut

/-- **Unconditional CoreVM Discharge of `SfV2JitExecSafe` (`sfV2JitExecSafe_corevm`):**
proves real compiled `lk_sf_corevm_exec_cb` at `ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec`
inside `sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro` (for any `L1Mod` containing `lkSfRtLiveMod`)
satisfies `SfV2JitExecSafe` on EVERY `LkExtFramed` state! -/
theorem sfV2JitExecSafe_corevm {L1Mod : Module} {ro : RoState} {Ψ : CodeSpecEnv}
    {pExec rt : BitVec 64}
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hΨCore : ∀ xs m Q X,
      sfCanonΓL1 L1Mod ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32] xs m Q X →
      Ψ pExec [i64, i64, i64, i64, i64, i64] [i32] xs m Q X) :
    SfV2JitExecSafe Ψ pExec rt := by
  intro progNat inbufNat scrLen outRc outBuf nProg nIn ⟨H, raw⟩ roots F m Q
    hrt0 hoR0 hoB0 hFr hP hI hm hOut
  exact hΨCore _ m Q _ (hL1Le _ _ _ _ _ _ _
    (sfCanonΓL1_has_corevm_exec_cb_ext ro hndRt _ m Q _
      (lkSfCoreVmExecCbExt_total_safe_reach hrt0 hoR0 hoB0 hFr hP hI hm hOut)))

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfCoreVmExecCbExt_total_safe_reach
#assert_std3 sfV2JitExecSafe_corevm

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcSafeCbCoreVm
