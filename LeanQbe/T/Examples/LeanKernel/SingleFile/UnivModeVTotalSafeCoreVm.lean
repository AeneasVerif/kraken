/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total No-UB Safety of `lk_sf_corevm_exec_cb` & Raw `c0_mheap_{malloc,free}` Keep-`H` Bridge
(`SingleFile/UnivModeVTotalSafeCoreVm`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
Wave-E5 (`hSafe-B`) CoreVM callback & raw-malloc/free bridge shard:

1. `lkDecodeMheapMalloc_keepH` & `lkDecodeMheapFree_raw`: raw `c0_mheap_malloc`/`c0_mheap_free`
   over `lkDecodeModel.inv` preserving `H` identically (`raw p = none` freshness).
2. `lkSfFoldFnEnv_mono`: monotonicity helper for `foldFnEnv`.
3. `lkSfCoreVmExecCb_execTail_total_safe` & `lkSfCoreVmExecCb_total_safe`: total no-UB memory-safe
   termination of compiled `lk_sf_corevm_exec_cb` (`lkSfCoreVmExecCbRealSpec`) across EVERY path.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCoreVm

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap
open Env.Spec Env.ProofsEnv
open TypeChecker.AccelHook TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpState
open Accel Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert
open Decode Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL1Check FullWpPlain
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivModeVTotalSafeBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVTotalSafeCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeCoreVm leaked arch imports: {arch.toList}"

/-! ## 1. `lk_sf_corevm_exec_cb` Total No-UB Safety over `lkDecodeModel.inv` -/

private theorem mvAll_int_nat_take8 (n : Nat) :
    ((n : Int).take 8).toNat.toUInt8 = UInt8.ofNat (n % 256) := by
  unfold Int.take
  change (Int.toNat ((n : Int) % (256 : Int))).toUInt8 = UInt8.ofNat (n % 256)
  have h : (n : Int) % (256 : Int) = ((n % 256 : Nat) : Int) := by omega
  rw [h, Int.toNat_natCast]

private theorem mvAll_int_nat_ediv (n : Nat) :
    (n : Int) / (256 : Int) = ((n / 256 : Nat) : Int) := rfl

private theorem mvAll_nat_and_255 (n : Nat) : n &&& 0xFF = n % 256 := by
  rw [show (0xFF : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem mvAll_toBytes8_eq_encodeU64LE (v : BitVec 64) :
    Int.toBytes 8 v.toInt = NatBytes.encodeU64LE v.toNat := by
  have hmod : v.toInt.take (8 * 8) = (v.toNat : Int).take (8 * 8) := by
    have hv := v.isLt; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
    split <;> first | rfl | omega
  rw [← Int.toBytes_emod, hmod, Int.toBytes_emod]
  unfold NatBytes.encodeU64LE
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Int.toBytes, Nat.shiftRight_eq_div_pow,
    mvAll_nat_and_255, mvAll_int_nat_ediv, mvAll_int_nat_take8, Nat.div_div_eq_div_mul,
    show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
    show 2 ^ (8 * 2) = 256 * 256 from rfl, show 2 ^ (8 * 3) = 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 4) = 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 5) = 256 * 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 6) = 256 * 256 * 256 * 256 * 256 * 256 from rfl,
    show 2 ^ (8 * 7) = 256 * 256 * 256 * 256 * 256 * 256 * 256 from rfl, Nat.div_one]

private theorem mvAll_cell64_three_eq_cfg (p a b c : BitVec 64) :
    (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) =
      Eq ((NatBytes.encodeU64LE a.toNat ++ NatBytes.encodeU64LE b.toNat ++
        NatBytes.encodeU64LE c.toNat).At p) := by
  have hc : ∀ q (v : BitVec 64), cell64 q v = Eq ((NatBytes.encodeU64LE v.toNat).At q) :=
    fun q v => by rw [cell64, mvAll_toBytes8_eq_encodeU64LE]
  have hlen : ∀ n, (NatBytes.encodeU64LE n).length = 8 := fun _ => rfl
  rw [hc p a, hc (p + 8#64) b, hc (p + 16#64) c]
  have h1 := Mem.At_append_sep (NatBytes.encodeU64LE a.toNat ++ NatBytes.encodeU64LE b.toNat)
    (NatBytes.encodeU64LE c.toNat) p (by simp [hlen])
  have h2 := Mem.At_append_sep (NatBytes.encodeU64LE a.toNat) (NatBytes.encodeU64LE b.toNat) p
    (by simp [hlen])
  simp only [List.length_append, hlen] at h1 h2
  rw [h1, h2, sep_assoc]

private theorem mvAll_decodeU64LE_encode (v : BitVec 64) :
    Accel.CoreVM.decodeU64LE (NatBytes.encodeU64LE v.toNat) = v.toNat := by
  have hv := v.isLt
  unfold Accel.CoreVM.decodeU64LE NatBytes.encodeU64LE NatBytes.bytesToNats
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, loadLE, nthNat, Nat.shiftRight_eq_div_pow,
    mvAll_nat_and_255, UInt8.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 256),
    show 2 ^ (8 * 0) = 1 from rfl, show 2 ^ (8 * 1) = 256 from rfl,
    show 2 ^ (8 * 2) = 65536 from rfl, show 2 ^ (8 * 3) = 16777216 from rfl,
    show 2 ^ (8 * 4) = 4294967296 from rfl, show 2 ^ (8 * 5) = 1099511627776 from rfl,
    show 2 ^ (8 * 6) = 281474976710656 from rfl,
    show 2 ^ (8 * 7) = 72057594037927936 from rfl, Nat.div_one]
  omega

private theorem mvAll_region_unp {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hAt⟩, hR⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hAt.symm, hR⟩⟩

public section

/-- Raw `c0_mheap_malloc` preserving exact heap map `H` (`st' = (H, raw.insert p cap)`) and
proving `raw p = none` so all unrooted `lkDecodeModel.den` and prior raw blocks are preserved! -/

theorem lkDecodeMheapMalloc_keepH {rt sz : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {roots : Bag} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt (H, raw) roots ⋆ R) m)
    (hoom : ∀ m', (lkDecodeModel.inv rt (H, raw) roots ⋆ R) m' → Q (0#64, ()) m')
    (hok : ∀ (p : BitVec 64) (cap : Nat) (m' : Mem 64),
      p ≠ 0#64 → raw p = none → sz.toNat ≤ cap → 16 ≤ cap → p.toNat + cap < 2 ^ 64 →
      lkDecodeModel.rawLive (H, raw.insert p cap) p cap cap →
      (lkDecodeModel.inv rt (H, raw.insert p cap) roots ⋆ region p sz.toNat ⋆
        region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ R) m' →
      Q (p, ()) m') :
    lkCps c0MheapMallocSpec (rt, sz, ()) Q m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hc : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hc; framecalc using hc,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, _, hp_ne, _, hsz_le, _, hcap16, _, hp_fit, hp_none, hm'⟩
  · refine hoom m' ?_
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hp_notA : p ∉ w.addrs := fun h => by
      have ⟨_, h1⟩ := (w.domH p).mpr h; have := (w.objWf p _ (Or.inl h1)).2.2.2.2.1
      rw [hp_none] at this; nomatch this
    have hp_H_none : H p = none := by
      cases hHp : H p with
      | none => rfl | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_notA
    have hp_raw_none : raw p = none := by
      cases hr : raw p with
      | none => rfl | some c => have := w.rawInLive p c hr; rw [hp_none] at this; nomatch this
    have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
      subst heq; have := (w.capPos hpos).2.1; rw [hp_none] at this; nomatch this
    have hp_notMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2; rw [hp_none] at this; nomatch this
    let raw' : RawMap := AllocMap.insert raw p cap
    let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap,
        capPos := fun hp =>
          have ⟨a, b, c, d, e⟩ := w.capPos hp
          ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
        rawInLive := fun q c hqc => by
          dsimp only [raw'] at hqc; by_cases hqp : q = p
          · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
        popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
        rawDisj := fun q c hqc => by
          dsimp only [raw'] at hqc; by_cases hqp : q = p
          · subst hqp; exact ⟨hp_H_none, rfl, hp_neDS, hp_notMpz⟩
          · rw [AllocMap.insert_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
        rawDisjPop := fun _ _ _ => rfl,
        objWf := fun q o hqo => by
          have hwf := w.objWf q o hqo
          have hqp : q ≠ p := fun heq => by
            subst heq; rcases hqo with h1 | h2
            · exact hp_notA ((w.domH q).mp ⟨o, h1⟩)
            · simp [LkHeapMap.empty] at h2
          refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
            by rw [AllocMap.insert_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
            hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
          have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
          have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
          exact ⟨a, b, by rw [AllocMap.insert_ne _ hd_ne]; exact hl⟩,
        liveDom := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [raw', AllocMap.insert_self]
          · simp only [raw', AllocMap.insert_ne _ hqp, w.liveDom q] }
    have hsp : region p cap =
        (region p sz.toNat ⋆ region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat)) :=
      (region_merge_eq (by omega) (by omega)).symm
    rw [hsp] at hm'
    have hpack : (lkDecodeInv rt (H, raw') roots ⋆ region p sz.toNat ⋆
        region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ R) m' := by
      have hm1' : (w'.mem ⋆ (region p sz.toNat ⋆
          region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ R)) m' := by
        dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm'
      have h0 : (lkDecodeInv rt (H, raw') roots ⋆ (region p sz.toNat ⋆
          region (p + BitVec.ofNat 64 sz.toNat) (cap - sz.toNat) ⋆ R)) m' :=
        sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hm1'
      framecalc using h0
    exact hok p cap m' hp_ne hp_raw_none hsz_le hcap16 hp_fit
      ⟨AllocMap.insert_self _ _ _, hp_ne, Nat.le_refl _, hcap16, hp_fit⟩ hpack

theorem lkDecodeMheapFree_raw {rt p : BitVec 64} {cap : Nat} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hpL : lkDecodeModel.rawLive st p cap cap)
    (hm : (lkDecodeModel.inv rt st roots ⋆ region p cap ⋆ F) m)
    (hK : ∀ st' m', LkDecodePreservesOn st st' roots (fun q => q ≠ p) →
      (lkDecodeModel.inv rt st' roots ⋆ F) m' → K m') :
    lkCps c0MheapFreeSpec (rt, p, ()) (fun () mA => K mA) m := by
  have he : lkDecodeModel.rawSlack p cap cap = emp := by
    dsimp only [lkDecodeModel, lkDecodeRawSlack]; rw [Nat.sub_self, region_zero]
  refine lkDecodeInv_mheap_free ⟨st, roots, cap, cap, F, hpL, by rw [he, sep_emp]; exact hm,
    fun stA mA hpA hmA => hK stA mA ⟨hpA.1, fun q sz tk hne hl => hpA.2 q sz tk hne hl⟩ hmA⟩

private theorem mvAll_free4_raw {rt wb ib pb hdr : BitVec 64} {capW capI capP capH : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Mem 64 → Prop}
    (hwbL : lkDecodeModel.rawLive st wb capW capW) (hibL : lkDecodeModel.rawLive st ib capI capI)
    (hpbL : lkDecodeModel.rawLive st pb capP capP) (hhdrL : lkDecodeModel.rawLive st hdr capH capH)
    (hwbNeI : wb ≠ ib) (hwbNeP : wb ≠ pb) (hwbNeH : wb ≠ hdr)
    (hibNeP : ib ≠ pb) (hibNeH : ib ≠ hdr) (hpbNeH : pb ≠ hdr)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           region wb capW ⋆ region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆ F) m)
    (hK : ∀ st' m',
      LkDecodePreservesOn st st' roots (fun q => q ≠ wb ∧ q ≠ ib ∧ q ≠ pb ∧ q ≠ hdr) →
      (lkDecodeModel.inv rt st' roots ⋆ F) m' → K m') :
    lkCps c0MheapFreeSpec (rt, wb, ()) (fun () mA =>
    lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mB =>
    lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mC =>
    lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mD => K mD) mC) mB) mA) m := by
  refine lkDecodeMheapFree_raw hwbL (by framecalc using hm) fun stA mA hpA hmA => ?_
  refine lkDecodeMheapFree_raw (hpA.2 ib capI capI hwbNeI.symm hibL) (by framecalc using hmA)
    fun stB mB hpB hmB => ?_
  refine lkDecodeMheapFree_raw
    (hpB.2 pb capP capP hibNeP.symm (hpA.2 pb capP capP hwbNeP.symm hpbL))
    (by framecalc using hmB) fun stC mC hpC hmC => ?_
  refine lkDecodeMheapFree_raw
    (hpC.2 hdr capH capH hpbNeH.symm
      (hpB.2 hdr capH capH hibNeH.symm (hpA.2 hdr capH capH hwbNeH.symm hhdrL)))
    (by framecalc using hmC) fun stD mD hpD hmD => ?_
  exact hK stD mD
    ⟨fun q v hr hd => hpD.1 q v hr (hpC.1 q v hr (hpB.1 q v hr (hpA.1 q v hr hd))),
     fun q sz tk ⟨h1, h2, h3, h4⟩ hl =>
      hpD.2 q sz tk h4 (hpC.2 q sz tk h3 (hpB.2 q sz tk h2 (hpA.2 q sz tk h1 hl)))⟩ hmD

private theorem mvAll_split_work_slice {wb : BitVec 64} {bs : List UInt8}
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

private theorem mvAll_roSbLen_from_inv {rt o slot old : BitVec 64} {n : Nat}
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
      (by
        have h0 := sep_mono (P := Eq mInv) (P' := lkDecodeModel.inv rt st roots)
          (Q := cell64 slot (BitVec.ofNat 64 blen) ⋆ F)
          (fun _ heq => heq ▸ hInv) (by fperm hm')
        fperm h0),
    fun v' m' hm' => hFail v' m'
      (by
        have h0 := sep_mono (P := Eq mInv) (P' := lkDecodeModel.inv rt st roots)
          (Q := cell64 slot v' ⋆ F)
          (fun _ heq => heq ▸ hInv) (by fperm hm')
        fperm h0)⟩

private theorem mvAll_roSbCopy_from_inv {rt o dst cap slot old : BitVec 64} {n : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i32]}
    (hden : lkDecodeModel.den st o (.nat n))
    (hm : (lkDecodeModel.inv rt st roots ⋆ region dst cap.toNat ⋆ cell64 slot old ⋆ F) m)
    (hOk : ∀ (cp tl : List UInt8) (m' : Mem 64), cp.length + tl.length = cap.toNat →
      cp.length < maxArenaLen → encodeBytesU8 cp = n →
      (lkDecodeModel.inv rt st roots ⋆ Eq ((cp ++ tl).At dst) ⋆
        cell64 slot (BitVec.ofNat 64 cp.length) ⋆ F) m' → K (1#32, ()) m')
    (hFail : ∀ (v' : BitVec 64) (m' : Mem 64),
      (lkDecodeModel.inv rt st roots ⋆ region dst cap.toNat ⋆ cell64 slot v' ⋆ F) m' →
      K (0#32, ()) m') :
    lkCps lkRoSizedBytesCopySpec (o, dst, cap, slot, ()) K m := by
  obtain ⟨dstBs, hdstL, hmD⟩ := mvAll_region_unp (m := m)
    (by fperm hm : (region dst cap.toNat ⋆ _) m)
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hmD :
    (lkDecodeModel.inv rt st roots ⋆ (Eq (dstBs.At dst) ⋆ cell64 slot old ⋆ F)) m)
  refine ⟨mInv, n, dstBs, old, F, lkDecodeInv_as_roNat hInv hden, hdstL,
    by have h1 := sep_iff.mpr ⟨mInv, mRest, hu, hd, rfl, hRest⟩; framecalc using h1,
    fun cp tl m' h1 h2 h3 hm' => hOk cp tl m' h1 h2 h3
      (by
        have h0 := sep_mono (P := Eq mInv) (P' := lkDecodeModel.inv rt st roots)
          (Q := Eq ((cp ++ tl).At dst) ⋆ cell64 slot (BitVec.ofNat 64 cp.length) ⋆ F)
          (fun _ heq => heq ▸ hInv) (by fperm hm')
        fperm h0),
    fun v' m' hm' => by
      have h1 := sep_mono (P := Eq mInv) (P' := lkDecodeModel.inv rt st roots)
        (Q := Eq (dstBs.At dst) ⋆ cell64 slot v' ⋆ F)
        (fun _ heq => heq ▸ hInv) (by fperm hm')
      have h2 := sep_mono (P := Eq (dstBs.At dst)) (P' := region dst cap.toNat)
        (Q := lkDecodeModel.inv rt st roots ⋆ cell64 slot v' ⋆ F)
        (fun _ h => ⟨dstBs, hdstL, h.symm⟩) (by fperm h1)
      exact hFail v' m' (by framecalc using h2)⟩

private theorem mvAll_hdr5_to_reg {hdr a0 a1 a2 a3 a4 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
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

theorem lkSfFoldFnEnv_mono (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fns : List Fn) (Γ₀ : Env),
      (∀ g a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
        (∀ g' c y m', E1 g' c y m' → E2 g' c y m') → Γ₀ g a b xs m P1 E1 → Γ₀ g a b xs m P2 E2) →
      ∀ g a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
        (∀ g' c y m', E1 g' c y m' → E2 g' c y m') →
        foldFnEnv ro Ψ Γ₀ fns g a b xs m P1 E1 → foldFnEnv ro Ψ Γ₀ fns g a b xs m P2 E2
  | [], _, h0, g, a, b, xs, m, P1, P2, E1, E2, hp, he, h =>
    h0 g a b xs m P1 P2 _ _ hp (fun _ _ _ _ hx => False.elim hx) h
  | f :: fs, Γ₀, h0, g, a, b, xs, m, P1, P2, E1, E2, hp, he, h =>
    lkSfFoldFnEnv_mono ro Ψ fs (extendFnEnv ro Ψ Γ₀ f)
      (fun g' a' b' xs' m' P1' P2' E1' E2' hp' he' h' => by
        dsimp only [extendFnEnv] at h' ⊢
        by_cases hg : g' = f.name
        · rw [ite_eq_left hg] at h' ⊢; rcases h' with ⟨rfl, rfl, hwp⟩
          exact ⟨rfl, rfl, wpRoInd_mono hp' (fun _ _ _ _ hx => False.elim hx) _ m' hwp⟩
        · rw [ite_eq_right hg] at h' ⊢
          exact h0 g' a' b' xs' m' P1' P2' _ _ hp' (fun _ _ _ _ hx => False.elim hx) h')
      g a b xs m P1 P2 E1 E2 hp he h

/-- **Stage-2 Post-`lqb0_exec` Tail Total Safety for `lk_sf_corevm_exec_cb` (`<= 250` lines):**
handles `st ≠ 0`, `lqb0_load_le` for `rcVal` & `resLen`, `outLen < resLen`, `lk_nat_from_u64`,
`lk_sf_nat_from_sized_bytes`, OOM `lk_dec` rollback, `*outRc`/`*outBuf` writeback, and LIFO 4-block
`c0_mheap_free` teardown over `lkDecodeModel.inv`! -/
theorem lkSfCoreVmExecCb_execTail_total_safe
    {rt outRc outBuf hdrRaw pbufRaw ibufRaw wbufRaw ilen outLen stExec : BitVec 64}
    {capH capP capI capW : Nat} {wBs' : List UInt8}
    {st : DecodeSt} {roots : Bag} {oR0 oB0 : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hrt0 : rt ≠ 0#64)
    (hwbNeI : wbufRaw ≠ ibufRaw) (hwbNeP : wbufRaw ≠ pbufRaw) (hwbNeH : wbufRaw ≠ hdrRaw)
    (hibNeP : ibufRaw ≠ pbufRaw) (hibNeH : ibufRaw ≠ hdrRaw) (hpbNeH : pbufRaw ≠ hdrRaw)
    (hwbL : lkDecodeModel.rawLive st wbufRaw capW capW)
    (hibL : lkDecodeModel.rawLive st ibufRaw capI capI)
    (hpbL : lkDecodeModel.rawLive st pbufRaw capP capP)
    (hhdrL : lkDecodeModel.rawLive st hdrRaw capH capH)
    (hilenLe : ilen.toNat ≤ 4096) (houtLe : outLen.toNat ≤ 4096)
    (hwLenGe : 16 + ilen.toNat + outLen.toNat ≤ wBs'.length)
    (hwLenLeCap : wBs'.length ≤ capW) (hwCapLt : capW < 2 ^ 64)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           Eq (wBs'.At wbufRaw) ⋆
           region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
           region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
           cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m)
    (hOut : ∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots
        (fun q => q ≠ wbufRaw ∧ q ≠ ibufRaw ∧ q ≠ pbufRaw ∧ q ≠ hdrRaw) →
      (ret = 0#32 → (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆
        cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m') →
      (ret ≠ 0#32 → ∃ nR nB, rcN ≠ 0#64 ∧ bufN ≠ 0#64 ∧
        lkDecodeModel.den st' rcN (.nat nR) ∧ lkDecodeModel.den st' bufN (.nat nB) ∧
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots))) ⋆
          cell64 outRc rcN ⋆ cell64 outBuf bufN ⋆ F) m') →
      Q (ret, ()) m') :
    let kFree4 (ret : BitVec 32) (mF : Mem 64) : Prop :=
      lkCps c0MheapFreeSpec (rt, wbufRaw, ()) (fun () mA =>
      lkCps c0MheapFreeSpec (rt, ibufRaw, ()) (fun () mB =>
      lkCps c0MheapFreeSpec (rt, pbufRaw, ()) (fun () mC =>
      lkCps c0MheapFreeSpec (rt, hdrRaw, ()) (fun () mD => Q (ret, ()) mD) mC) mB) mA) mF
    if stExec ≠ 0#64 then kFree4 0#32 m
    else lkCps lqb0LoadLeSpec (wbufRaw, 0#64, 8#64, ()) (fun (rcVal, ()) m14 =>
      lkCps lqb0LoadLeSpec (wbufRaw, 8#64, 8#64, ()) (fun (resLen, ()) m15 =>
        if outLen.ult resLen = true then kFree4 0#32 m15
        else lkCps lkNatFromU64Spec (rt, rcVal, ()) (fun (rcNat, ()) m16 =>
          if rcNat = 0#64 then kFree4 0#32 m16
          else lkCps lkSfNatFromSizedBytesRealSpec (rt, wbufRaw + 16#64 + ilen, resLen, ())
            (fun (bufNat, ()) m17 =>
              if bufNat = 0#64 then
                lkCps (lkDecObjSpec lkDecodeModel) (rt, rcNat, ())
                  (fun _ m18 => kFree4 0#32 m18) m17
              else ∃ (oR oB : BitVec 64) (Ro : Mem 64 → Prop),
                (cell64 outRc oR ⋆ cell64 outBuf oB ⋆ Ro) m17 ∧
                ∀ m18, (cell64 outRc rcNat ⋆ cell64 outBuf bufNat ⋆ Ro) m18 →
                  kFree4 1#32 m18) m16) m15) m14) m := by
  intro kFree4
  have hWToReg : ∀ (R : Mem 64 → Prop) (mX : Mem 64),
      (Eq (wBs'.At wbufRaw) ⋆
        region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆ R) mX →
      (region wbufRaw capW ⋆ R) mX := fun R mX hX => by
    have h1 := sep_mono (P := Eq (wBs'.At wbufRaw)) (P' := region wbufRaw wBs'.length)
      (fun _ h => ⟨wBs', rfl, h.symm⟩) (by fperm hX : (Eq (wBs'.At wbufRaw) ⋆ _) mX)
    have h2 := sf_region_merge (a := wbufRaw) (n₁ := wBs'.length) (n₂ := capW - wBs'.length)
      (by omega) (by fperm h1)
    rwa [Nat.add_sub_of_le hwLenLeCap] at h2
  have hFail : ∀ (stX : DecodeSt) (exX : Bag) (mX : Mem 64),
      LkDecodePreservesOn st stX roots (fun _ => True) →
      (lkDecodeModel.inv rt stX (bagAdd exX roots) ⋆
       Eq (wBs'.At wbufRaw) ⋆
       region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
       region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
       cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) mX → kFree4 0#32 mX := by
    intro stX exX mX hpX hmX
    have hmR := hWToReg (lkDecodeModel.inv rt stX (bagAdd exX roots) ⋆
      region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
      cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) mX (by fperm hmX)
    exact mvAll_free4_raw (roots := bagAdd exX roots)
      (F := cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
      (hpX.2 _ _ _ trivial hwbL) (hpX.2 _ _ _ trivial hibL)
      (hpX.2 _ _ _ trivial hpbL) (hpX.2 _ _ _ trivial hhdrL)
      hwbNeI hwbNeP hwbNeH hibNeP hibNeH hpbNeH (by fperm hmR)
      fun stD mD hpD hmD => hOut 0#32 0#64 0#64 stD exX mD
        ((hpX.mono (fun _ h => h) (fun _ _ => trivial)).trans
          (hpD.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
        (fun _ => by fperm hmD) (fun hne => absurd rfl hne)
  by_cases hst : stExec ≠ 0#64
  · rw [ite_eq_left hst]
    exact hFail st bagEmpty m (LkDecodePreservesOn.refl _ _ _) (by rw [bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hst]
  refine ⟨wBs', _, by omega, by decide,
    by rw [show (0#64 : BitVec 64).toNat = 0 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl]
       omega,
    by fperm hm, ?_⟩
  refine ⟨wBs', _, by omega, by decide,
    by rw [show (8#64 : BitVec 64).toNat = 8 from rfl]; omega,
    by fperm hm, ?_⟩
  dsimp only
  generalize BitVec.ofNat 64 (loadLE (bytesToNats wBs') (0#64 : BitVec 64).toNat
    (8#64 : BitVec 64).toNat) = rcVal
  generalize BitVec.ofNat 64 (loadLE (bytesToNats wBs') (8#64 : BitVec 64).toNat
    (8#64 : BitVec 64).toNat) = resLen
  by_cases hrl : outLen.ult resLen = true
  · rw [ite_eq_left hrl]
    exact hFail st bagEmpty m (LkDecodePreservesOn.refl _ _ _) (by rw [bagAdd_empty_left]; exact hm)
  rw [ite_eq_right hrl]
  have hresLe : resLen.toNat ≤ outLen.toNat := by
    simp only [BitVec.ult, decide_eq_true_eq] at hrl; omega
  let Frest : Mem 64 → Prop :=
    Eq (wBs'.At wbufRaw) ⋆
    region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
    region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
    cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F
  refine lkDecodeInv_nat_from_u64 ⟨st, roots, Frest, by dsimp only [Frest]; fperm hm,
    fun st1 ex1 m1 hp1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hFail st1 ex1 m1 ⟨hp1.1, fun q sz tk _ hl => hp1.2 q sz tk hl⟩
        (by dsimp only [Frest] at hm1; fperm hm1),
    fun rcNat st1 m1 hrc0 hp1 hrcDen hm1 => ?_⟩
  dsimp only; rw [ite_eq_right hrc0]
  have hPr1 : LkDecodePreservesOn st st1 roots (fun _ => True) :=
    ⟨hp1.1, fun q sz tk _ hl => hp1.2 q sz tk hl⟩
  have hOffEq : wbufRaw + 16#64 + ilen = wbufRaw + BitVec.ofNat 64 (16 + ilen.toNat) := by
    rw [BitVec.add_assoc]; congr 1
  obtain ⟨pre, mid, suf, hpreL, hmidL, hcat, hmSl⟩ := mvAll_split_work_slice (wb := wbufRaw)
    (bs := wBs') (off := 16 + ilen.toNat) (len := resLen.toNat) (by omega) (by omega)
    (by dsimp only [Frest] at hm1; fperm hm1 : (Eq (wBs'.At wbufRaw) ⋆ _) m1)
  have hlenCat : pre.length + mid.length + suf.length = wBs'.length := by
    have := congrArg List.length hcat; simpa [List.length_append, Nat.add_assoc] using this
  rw [← hOffEq] at hmSl
  have hRejoin : ∀ (R : Mem 64 → Prop) (mX : Mem 64),
      (bytes (wbufRaw + 16#64 + ilen) mid ⋆ Eq (pre.At wbufRaw) ⋆
        Eq (suf.At (wbufRaw + BitVec.ofNat 64 (16 + ilen.toNat + resLen.toNat))) ⋆ R) mX →
      (Eq (wBs'.At wbufRaw) ⋆ R) mX := fun R mX hX => by
    rw [hOffEq] at hX; unfold bytes at hX
    have h1 : (Eq ((mid ++ suf).At (wbufRaw + BitVec.ofNat 64 (16 + ilen.toNat))) ⋆
        Eq (pre.At wbufRaw) ⋆ R) mX := by
      rw [Mem.At_append_sep mid suf _ (by omega), hmidL, BitVec.add_assoc, ← BitVec.ofNat_add]
      fperm hX
    have h2 : (Eq ((pre ++ (mid ++ suf)).At wbufRaw) ⋆ R) mX := by
      rw [Mem.At_append_sep pre (mid ++ suf) wbufRaw (by simp only [List.length_append]; omega),
        hpreL]
      fperm h1
    rwa [← List.append_assoc, hcat] at h2
  let Fsl : Mem 64 → Prop :=
    Eq (pre.At wbufRaw) ⋆
    Eq (suf.At (wbufRaw + BitVec.ofNat 64 (16 + ilen.toNat + resLen.toNat))) ⋆
    region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
    region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
    cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F
  refine lkDecodeInv_nat_from_sized_bytes (st := st1) (roots := bagAdd (bagSingle rcNat) roots)
    (len := resLen) (F := Fsl) hrt0 (by omega) hmidL
    (by dsimp only [Fsl, lkDecodeModel] at hmSl ⊢; fperm hmSl)
    (fun st2 m2 hp2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hPr2 : LkDecodePreservesOn st st2 roots (fun _ => True) :=
        hPr1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h))
      refine ⟨st2, roots, bytes (wbufRaw + 16#64 + ilen) mid ⋆ Fsl,
        by dsimp only [lkDecodeModel]; fperm hm2, fun _ st3 ex3 m3 hp3 hm3 => ?_⟩
      have hm3' := hRejoin
        (lkDecodeModel.inv rt st3 (bagAdd ex3 roots) ⋆
          region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
          region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
          cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m3 (by dsimp only [Fsl] at hm3; fperm hm3)
      exact hFail st3 ex3 m3 (hPr2.trans ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩)
        (by fperm hm3'))
    (fun bufNat st2 nB m2 hbuf0 hp2 hbufDen hm2 => ?_)
  dsimp only; rw [ite_eq_right hbuf0]
  have hm2' := hRejoin
    (lkDecodeModel.inv rt st2 (bagAdd (bagSingle bufNat) (bagAdd (bagSingle rcNat) roots)) ⋆
      region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
      region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
      cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m2
    (by dsimp only [Fsl, lkDecodeModel] at hm2 ⊢; fperm hm2)
  refine ⟨oR0, oB0,
    lkDecodeModel.inv rt st2 (bagAdd (bagSingle bufNat) (bagAdd (bagSingle rcNat) roots)) ⋆
    Eq (wBs'.At wbufRaw) ⋆
    region (wbufRaw + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
    region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆ F,
    by fperm hm2', fun m3 hm3 => ?_⟩
  have hPr2 : LkDecodePreservesOn st st2 roots (fun _ => True) :=
    hPr1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h))
  have hrcDen2 : lkDecodeModel.den st2 rcNat (.nat rcVal.toNat) :=
    hp2.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hrcDen
  have hm3R := hWToReg
    (lkDecodeModel.inv rt st2 (bagAdd (bagSingle bufNat) (bagAdd (bagSingle rcNat) roots)) ⋆
      region ibufRaw capI ⋆ region pbufRaw capP ⋆ region hdrRaw capH ⋆
      cell64 outRc rcNat ⋆ cell64 outBuf bufNat ⋆ F) m3 (by fperm hm3)
  have hBagEq : bagAdd (bagSingle bufNat) (bagAdd (bagSingle rcNat) roots) =
      bagAdd bagEmpty (bagAdd (bagSingle rcNat) (bagAdd (bagSingle bufNat) roots)) := by
    funext q; simp only [bagAdd, bagEmpty]; omega
  rw [hBagEq] at hm3R
  exact mvAll_free4_raw
    (roots := bagAdd bagEmpty (bagAdd (bagSingle rcNat) (bagAdd (bagSingle bufNat) roots)))
    (F := cell64 outRc rcNat ⋆ cell64 outBuf bufNat ⋆ F)
    (hPr2.2 _ _ _ trivial hwbL) (hPr2.2 _ _ _ trivial hibL)
    (hPr2.2 _ _ _ trivial hpbL) (hPr2.2 _ _ _ trivial hhdrL)
    hwbNeI hwbNeP hwbNeH hibNeP hibNeH hpbNeH (by fperm hm3R)
    fun stD mD hpD hmD => hOut 1#32 rcNat bufNat stD bagEmpty mD
      ((hPr2.mono (fun _ h => h) (fun _ _ => trivial)).trans
        (hpD.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right h)))
          (fun _ h => h)))
      (fun h0 => absurd h0 (by decide))
      (fun _ => ⟨rcVal.toNat, nB, hrc0, hbuf0,
        hpD.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _))) hrcDen2,
        hpD.1 _ _ (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))) hbufDen,
        by fperm hmD⟩)

/-- **Master Total No-UB Safety of Real Compiled `lk_sf_corevm_exec_cb` (`0` Mocks):**
for ANY inputs `(rt, progNat, inbufNat, scrLen, outRc, outBuf)` over `lkDecodeModel.inv` (null args,
`scrLen > 16384`, bad `SizedBytes`, OOM at any of 4 `malloc`s, invalid CoreVM module, `lqb0_exec`
fail/success, or result-allocation OOM), compiled `lk_sf_corevm_exec_cb` ALWAYS terminates safely
preserving `lkDecodeModel.inv`, `MultiHeapInv`, all outer roots, and outer frame `F`! -/
theorem lkSfCoreVmExecCb_total_safe {rt progNat inbufNat scrLen outRc outBuf oR0 oB0 : BitVec 64}
    {nProg nIn : Nat} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]}
    (hProg : rt ≠ 0#64 → outRc ≠ 0#64 → outBuf ≠ 0#64 → (16384#64 : BitVec 64).ult scrLen ≠ true →
      lkDecodeModel.den st progNat (.nat nProg) ∧ lkDecodeModel.den st inbufNat (.nat nIn))
    (hm : (lkDecodeModel.inv rt st roots ⋆
           (if rt = 0#64 ∨ outRc = 0#64 ∨ outBuf = 0#64 ∨ (16384#64 : BitVec 64).ult scrLen = true
            then emp else cell64 outRc oR0 ⋆ cell64 outBuf oB0) ⋆ F) m)
    (hOut : ∀ (ret : BitVec 32) (rcN bufN : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (ret = 0#32 → (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆
        (if rt = 0#64 ∨ outRc = 0#64 ∨ outBuf = 0#64 ∨ (16384#64 : BitVec 64).ult scrLen = true
         then emp else cell64 outRc oR0 ⋆ cell64 outBuf oB0) ⋆ F) m') →
      (ret ≠ 0#32 → ∃ nR nB, rcN ≠ 0#64 ∧ bufN ≠ 0#64 ∧
        lkDecodeModel.den st' rcN (.nat nR) ∧ lkDecodeModel.den st' bufN (.nat nB) ∧
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots))) ⋆
          cell64 outRc rcN ⋆ cell64 outBuf bufN ⋆ F) m') →
      Q (ret, ()) m') :
    lkCps lkSfCoreVmExecCbRealSpec (rt, progNat, inbufNat, scrLen, outRc, outBuf, ()) Q m := by
  rcases st with ⟨H, raw⟩
  dsimp only [lkSfCoreVmExecCbRealSpec, lkSfCoreVmExecCbSpec, lkCps]
  by_cases h0 : rt = 0#64 ∨ outRc = 0#64 ∨ outBuf = 0#64
  · rw [ite_eq_left h0]
    exact hOut 0#32 0#64 0#64 (H, raw) bagEmpty m (LkDecodePreservesOn.refl _ _ _)
      (fun _ => by rw [bagAdd_empty_left]; exact hm) (fun hne => absurd rfl hne)
  rw [ite_eq_right h0]
  by_cases hs : (16384#64 : BitVec 64).ult scrLen = true
  · rw [ite_eq_left hs]
    exact hOut 0#32 0#64 0#64 (H, raw) bagEmpty m (LkDecodePreservesOn.refl _ _ _)
      (fun _ => by rw [bagAdd_empty_left]; exact hm) (fun hne => absurd rfl hne)
  rw [ite_eq_right hs]
  have hCondF : ¬ (rt = 0#64 ∨ outRc = 0#64 ∨ outBuf = 0#64 ∨
      (16384#64 : BitVec 64).ult scrLen = true) := by
    intro hc; rcases hc with h | h | h | h
    · exact h0 (Or.inl h)
    · exact h0 (Or.inr (Or.inl h))
    · exact h0 (Or.inr (Or.inr h))
    · exact hs h
  have hscrLe : scrLen.toNat ≤ 16384 := by
    simp only [BitVec.ult, decide_eq_true_eq] at hs
    rw [show (16384#64 : BitVec 64).toNat = 16384 from rfl] at hs; omega
  rw [ite_eq_right hCondF] at hm
  have ⟨hrt0, h0b⟩ := not_or.mp h0; have ⟨hoR0, hoB0⟩ := not_or.mp h0b
  have ⟨hPden, hIden⟩ := hProg hrt0 hoR0 hoB0 hs
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm)
    (fun m1 hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact hOut 0#32 0#64 0#64 (H, raw) bagEmpty m1 (LkDecodePreservesOn.refl _ _ _)
        (fun _ => by rw [bagAdd_empty_left, ite_eq_right hCondF]; framecalc using hm1)
        (fun hne => absurd rfl hne))
    (fun hdr capH m1 hhdr0 hrawH h48H _ hfitH hhdrL hm1 => ?_)
  dsimp only; rw [ite_eq_right hhdr0]
  have h48H' : 48 ≤ capH := h48H
  have hraw1Pres : ∀ q sz tk, lkDecodeModel.rawLive (H, raw) q sz tk →
      q ≠ hdr ∧ lkDecodeModel.rawLive (H, raw.insert hdr capH) q sz tk := fun q sz tk hl => by
    dsimp only [lkDecodeModel, lkDecodeRawLive] at hl ⊢
    have hne : q ≠ hdr := fun heq => by subst heq; rw [hrawH] at hl; cases hl.1
    exact ⟨hne, by rw [AllocMap.insert_ne _ hne]; exact hl.1, hl.2⟩
  have hFree1 : ∀ (mX : Mem 64),
      (lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆ region hdr 40 ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mY => Q (0#32, ()) mY) mX := fun mX hmX => by
    have hmg := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at hmg
    exact lkDecodeMheapFree_raw hhdrL (by framecalc using hmg) fun stF mF hpF hmF =>
      hOut 0#32 0#64 0#64 stF bagEmpty mF
        ⟨hpF.1, fun q sz tk _ hl => hpF.2 q sz tk (hraw1Pres q sz tk hl).1 (hraw1Pres q sz tk hl).2⟩
        (fun _ => by rw [bagAdd_empty_left, ite_eq_right hCondF]; framecalc using hmF)
        (fun hne => absurd rfl hne)
  have hm1Sp : (lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆ region hdr 40 ⋆
      region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m1 := by
    have h48 := sf_region_merge (a := hdr) (n₁ := 48) (n₂ := capH - 48) (by omega)
      (by fperm hm1)
    rw [Nat.add_sub_of_le h48H'] at h48
    have h40 := sf_region_split (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega)
      (by rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)]; exact h48)
    framecalc using h40
  obtain ⟨wsH, hwsHL, hm1H⟩ := sf_region_split_u64s (base := hdr) (n := 5) (m := m1) (by decide)
    (by framecalc using hm1Sp)
  rcases wsH with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hwsHL)
  simp only [array64, sep_emp, BitVec.add_assoc] at hm1H
  refine ⟨v0, v1, _, by framecalc using hm1H, fun m2 hm2 => ?_⟩
  have hFreeHdr5 : ∀ (a0 a1 a2 a3 a4 : BitVec 64) (mX : Mem 64),
      (lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆
       cell64 hdr a0 ⋆ cell64 (hdr + 8#64) a1 ⋆ cell64 (hdr + 16#64) a2 ⋆
       cell64 (hdr + 24#64) a3 ⋆ cell64 (hdr + 32#64) a4 ⋆ region (hdr + 40#64) (capH - 40) ⋆
       cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mY => Q (0#32, ()) mY) mX := by
    intro a0 a1 a2 a3 a4 mX hmX
    have h := mvAll_hdr5_to_reg (hdr := hdr) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3)
      (a4 := a4) (R := lkDecodeModel.inv rt (H, raw.insert hdr capH) roots ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
      (m := mX) (by fperm hmX)
    exact hFree1 mX (by fperm h)
  have hPden1 : lkDecodeModel.den (H, raw.insert hdr capH) progNat (.nat nProg) := hPden
  have hIden1 : lkDecodeModel.den (H, raw.insert hdr capH) inbufNat (.nat nIn) := hIden
  refine mvAll_roSbLen_from_inv hPden1 (by framecalc using hm2)
    (fun plenN m3 _ hplenMax hm3 => ?_)
    (fun v' m3 hm3 => by
      dsimp only; rw [ite_eq_left rfl]; exact hFreeHdr5 v' 0#64 v2 v3 v4 m3 (by fperm hm3))
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine mvAll_roSbLen_from_inv hIden1 (by framecalc using hm3)
    (fun ilenN m4 _ hilenMax hm4 => ?_)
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
    (fun pb capP m5 hpb0 hrawP hpLeP _ hfitP hpbL hm5 => ?_)
  dsimp only; rw [ite_eq_right hpb0]
  have hpbNeH : pb ≠ hdr := fun heq => by subst heq; rw [AllocMap.insert_self] at hrawP; cases hrawP
  have hhdrL2 : lkDecodeModel.rawLive (H, (raw.insert hdr capH).insert pb capP) hdr capH capH :=
    ⟨by dsimp only; rw [AllocMap.insert_ne _ hpbNeH.symm]; exact hhdrL.1, hhdrL.2⟩
  let iCap : BitVec 64 := if (0#64 : BitVec 64).ult ilen then ilen else 1#64
  have hiCapLe : ilen.toNat ≤ iCap.toNat ∧ iCap.toNat ≤ 4096 := by
    dsimp only [iCap]; by_cases hiz : (0#64 : BitVec 64).ult ilen = true
    · rw [ite_eq_left hiz]; exact ⟨Nat.le_refl _, hilenHi⟩
    · rw [ite_eq_right hiz]; simp only [BitVec.ult, decide_eq_true_eq] at hiz
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at hiz
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm5)
    (fun m6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      have hmp := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat)
        (by omega) (by fperm hm6)
      rw [Nat.add_sub_of_le hpLeP] at hmp
      refine lkDecodeMheapFree_raw (F := cell64 hdr plen ⋆ cell64 (hdr + 8#64) ilen ⋆
        cell64 (hdr + 16#64) v2 ⋆ cell64 (hdr + 24#64) v3 ⋆ cell64 (hdr + 32#64) v4 ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
        hpbL (by fperm hmp) fun stA mA hpA hmA => ?_
      have hh := mvAll_hdr5_to_reg (hdr := hdr) (a0 := plen) (a1 := ilen) (a2 := v2) (a3 := v3)
        (a4 := v4) (R := lkDecodeModel.inv rt stA roots ⋆ region (hdr + 40#64) (capH - 40) ⋆
          cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) (m := mA) (by fperm hmA)
      have hmh := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega) (by fperm hh)
      rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at hmh
      exact lkDecodeMheapFree_raw (F := cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
        (hpA.2 hdr capH capH hpbNeH.symm hhdrL2) (by fperm hmh)
        fun stB mB hpB hmB => hOut 0#32 0#64 0#64 stB bagEmpty mB
          ⟨fun q v hr hd => hpB.1 q v hr (hpA.1 q v hr hd), fun q sz tk _ hl => by
            have ⟨hqH, hl1⟩ := hraw1Pres q sz tk hl
            dsimp only [lkDecodeModel, lkDecodeRawLive] at hl1
            have hqP : q ≠ pb := fun heq => by subst heq; rw [hrawP] at hl1; cases hl1.1
            have hl2 : lkDecodeModel.rawLive (H, (raw.insert hdr capH).insert pb capP) q sz tk :=
              ⟨by dsimp only; rw [AllocMap.insert_ne _ hqP]; exact hl1.1, hl1.2⟩
            exact hpB.2 q sz tk hqH (hpA.2 q sz tk hqP hl2)⟩
          (fun _ => by rw [bagAdd_empty_left, ite_eq_right hCondF]; fperm hmB)
          (fun hne => absurd rfl hne))
    (fun ib capI m6 hib0 hrawI hiLeI _ hfitI hibL hm6 => ?_)
  dsimp only; rw [ite_eq_right hib0]
  have hibNeP : ib ≠ pb := fun heq => by subst heq; rw [AllocMap.insert_self] at hrawI; cases hrawI
  have hibNeH : ib ≠ hdr := fun heq => by
    subst heq; rw [AllocMap.insert_ne _ hpbNeH.symm, AllocMap.insert_self] at hrawI; cases hrawI
  let raw3 : RawMap := ((raw.insert hdr capH).insert pb capP).insert ib capI
  have hpbL3 : lkDecodeModel.rawLive (H, raw3) pb capP capP :=
    ⟨by dsimp only [raw3]; rw [AllocMap.insert_ne _ hibNeP.symm]; exact hpbL.1, hpbL.2⟩
  have hhdrL3 : lkDecodeModel.rawLive (H, raw3) hdr capH capH :=
    ⟨by dsimp only [raw3]; rw [AllocMap.insert_ne _ hibNeH.symm]; exact hhdrL2.1, hhdrL2.2⟩
  have hFree3 : ∀ (mX : Mem 64),
      (lkDecodeModel.inv rt (H, raw3) roots ⋆ region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆
        cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mA =>
      lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mB =>
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mC => Q (0#32, ()) mC) mB) mA) mX := fun mX hmX =>
    lkDecodeMheapFree_raw (F := region pb capP ⋆ region hdr capH ⋆ cell64 outRc oR0 ⋆
      cell64 outBuf oB0 ⋆ F) hibL (by framecalc using hmX) fun stA mA hpA hmA =>
    lkDecodeMheapFree_raw (F := region hdr capH ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
      (hpA.2 pb capP capP hibNeP.symm hpbL3) (by framecalc using hmA) fun stB mB hpB hmB =>
    lkDecodeMheapFree_raw (F := cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
      (hpB.2 hdr capH capH hpbNeH.symm (hpA.2 hdr capH capH hibNeH.symm hhdrL3))
      (by framecalc using hmB) fun stC mC hpC hmC =>
    hOut 0#32 0#64 0#64 stC bagEmpty mC
      ⟨fun q v hr hd => hpC.1 q v hr (hpB.1 q v hr (hpA.1 q v hr hd)), fun q sz tk _ hl => by
        have ⟨hqH, hl1⟩ := hraw1Pres q sz tk hl
        dsimp only [lkDecodeModel, lkDecodeRawLive] at hl1
        have hqP : q ≠ pb := fun heq => by subst heq; rw [hrawP] at hl1; cases hl1.1
        have hl2 : lkDecodeModel.rawLive (H, (raw.insert hdr capH).insert pb capP) q sz tk :=
          ⟨by dsimp only; rw [AllocMap.insert_ne _ hqP]; exact hl1.1, hl1.2⟩
        dsimp only [lkDecodeModel, lkDecodeRawLive] at hl2
        have hqI : q ≠ ib := fun heq => by subst heq; rw [hrawI] at hl2; cases hl2.1
        have hl3 : lkDecodeModel.rawLive (H, raw3) q sz tk :=
          ⟨by dsimp only [raw3]; rw [AllocMap.insert_ne _ hqI]; exact hl2.1, hl2.2⟩
        exact hpC.2 q sz tk hqH (hpB.2 q sz tk hqP (hpA.2 q sz tk hqI hl3))⟩
      (fun _ => by rw [bagAdd_empty_left, ite_eq_right hCondF]; fperm hmC)
      (fun hne => absurd rfl hne)
  have hMkFree3 : ∀ (a0 a1 a2 a3 a4 : BitVec 64) (mX : Mem 64),
      (lkDecodeModel.inv rt (H, raw3) roots ⋆
       region ib iCap.toNat ⋆ region (ib + BitVec.ofNat 64 iCap.toNat) (capI - iCap.toNat) ⋆
       region pb plen.toNat ⋆ region (pb + BitVec.ofNat 64 plen.toNat) (capP - plen.toNat) ⋆
       cell64 hdr a0 ⋆ cell64 (hdr + 8#64) a1 ⋆ cell64 (hdr + 16#64) a2 ⋆
       cell64 (hdr + 24#64) a3 ⋆ cell64 (hdr + 32#64) a4 ⋆ region (hdr + 40#64) (capH - 40) ⋆
       cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) mX →
      lkCps c0MheapFreeSpec (rt, ib, ()) (fun () mA =>
      lkCps c0MheapFreeSpec (rt, pb, ()) (fun () mB =>
      lkCps c0MheapFreeSpec (rt, hdr, ()) (fun () mC => Q (0#32, ()) mC) mB) mA) mX := by
    intro a0 a1 a2 a3 a4 mX hmX
    have h1 := sf_region_merge (a := ib) (n₁ := iCap.toNat) (n₂ := capI - iCap.toNat) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hiLeI] at h1
    have h2 := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat) (by omega)
      (by fperm h1)
    rw [Nat.add_sub_of_le hpLeP] at h2
    have hh := mvAll_hdr5_to_reg (hdr := hdr) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3)
      (a4 := a4) (R := lkDecodeModel.inv rt (H, raw3) roots ⋆ region ib capI ⋆ region pb capP ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
      (m := mX) (by fperm h2)
    have h3 := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega) (by fperm hh)
    rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at h3
    exact hFree3 mX (by fperm h3)
  have hPden3 : lkDecodeModel.den (H, raw3) progNat (.nat nProg) := hPden
  have hIden3 : lkDecodeModel.den (H, raw3) inbufNat (.nat nIn) := hIden
  refine mvAll_roSbCopy_from_inv hPden3 (by framecalc using hm6)
    (fun cpP tlP m7 hctP _ _ hm7 => ?_)
    (fun v' m7 hm7 => by
      dsimp only; rw [ite_eq_left rfl]; exact hMkFree3 _ _ _ _ _ m7 (by framecalc using hm7))
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hPbToReg : ∀ (R : Mem 64 → Prop) (mX : Mem 64), (Eq ((cpP ++ tlP).At pb) ⋆ R) mX →
      (region pb plen.toNat ⋆ R) mX := fun R mX hX =>
    sep_mono (P := Eq ((cpP ++ tlP).At pb)) (P' := region pb plen.toNat)
      (fun _ h => ⟨cpP ++ tlP, by simp [hctP], h.symm⟩) hX
  refine mvAll_roSbCopy_from_inv hIden3 (by framecalc using hm7)
    (fun cpI tlI m8 hctI _ _ hm8 => ?_)
    (fun v' m8 hm8 => by
      dsimp only; rw [ite_eq_left rfl]
      have h1 := hPbToReg _ m8 (by framecalc using hm8)
      exact hMkFree3 _ _ _ _ _ m8 (by framecalc using h1))
  dsimp only; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  have hctI' : cpI.length + tlI.length = iCap.toNat := hctI
  have hIbToReg : ∀ (R : Mem 64 → Prop) (mX : Mem 64), (Eq ((cpI ++ tlI).At ib) ⋆ R) mX →
      (region ib iCap.toNat ⋆ R) mX := fun R mX hX =>
    sep_mono (P := Eq ((cpI ++ tlI).At ib)) (P' := region ib iCap.toNat)
      (fun _ h => ⟨cpI ++ tlI, by simp [hctI'], h.symm⟩) hX
  let pBs := cpP ++ tlP
  let iFullBs := cpI ++ tlI
  have hpBsL : pBs.length = plen.toNat := by simp [pBs, hctP]
  have hiFullL : iFullBs.length = iCap.toNat := by simp [iFullBs, hctI']
  refine ⟨pBs, _, hpBsL, by framecalc using hm8, ?_, fun _ => by
    dsimp only; rw [ite_eq_left rfl]
    have h1 := hPbToReg _ m8 (by framecalc using hm8)
    have h2 := hIbToReg _ m8 (by framecalc using h1)
    exact hMkFree3 _ _ _ _ _ m8 (by framecalc using h2)⟩
  intro _ _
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
    exact hMkFree3 _ _ _ _ _ m8 (by framecalc using h2)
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
      rw [BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hshr : ((aLen + 7#64) >>> 3#64).toNat = (aLen.toNat + 7) / 8 := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h7,
        show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftRight_eq_div_pow]
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hshr,
      show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show 2 ^ 3 = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hneedWTn : needW.toNat = 16 + aAl.toNat + 64 + (maxD.toNat + 1) * 2080 := by
    dsimp only [needW]
    have hmd1 : (maxD + 1#64).toNat = maxD.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmul : ((maxD + 1#64) * 2080#64).toNat = (maxD.toNat + 1) * 2080 := by
      rw [BitVec.toNat_mul, hmd1, show (2080#64 : BitVec 64).toNat = 2080 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_add, hmul, show (16#64 : BitVec 64).toNat = 16 from rfl,
      show (64#64 : BitVec 64).toNat = 64 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine lkDecodeMheapMalloc_keepH (by framecalc using hm8)
    (fun m11 hm11 => by
      dsimp only; rw [ite_eq_left rfl]
      have h1 := hPbToReg _ m11 (by framecalc using hm11)
      have h2 := hIbToReg _ m11 (by framecalc using h1)
      exact hMkFree3 _ _ _ _ _ m11 (by framecalc using h2))
    (fun wb capW m11 hwb0 hrawW hwLeW _ hfitW hwbL hm11 => ?_)
  dsimp only; rw [ite_eq_right hwb0]
  have hwbNeI : wb ≠ ib := fun heq => by subst heq; rw [AllocMap.insert_self] at hrawW; cases hrawW
  have hwbNeP : wb ≠ pb := fun heq => by
    subst heq; rw [AllocMap.insert_ne _ hibNeP.symm, AllocMap.insert_self] at hrawW; cases hrawW
  have hwbNeH : wb ≠ hdr := fun heq => by
    subst heq; rw [AllocMap.insert_ne _ hibNeH.symm, AllocMap.insert_ne _ hpbNeH.symm,
      AllocMap.insert_self] at hrawW; cases hrawW
  let raw4 : RawMap := raw3.insert wb capW
  have hibL4 : lkDecodeModel.rawLive (H, raw4) ib capI capI :=
    ⟨by dsimp only [raw4]; rw [AllocMap.insert_ne _ hwbNeI.symm]; exact hibL.1, hibL.2⟩
  have hpbL4 : lkDecodeModel.rawLive (H, raw4) pb capP capP :=
    ⟨by dsimp only [raw4]; rw [AllocMap.insert_ne _ hwbNeP.symm]; exact hpbL3.1, hpbL3.2⟩
  have hhdrL4 : lkDecodeModel.rawLive (H, raw4) hdr capH capH :=
    ⟨by dsimp only [raw4]; rw [AllocMap.insert_ne _ hwbNeH.symm]; exact hhdrL3.1, hhdrL3.2⟩
  refine ⟨v2, v3, v4, _, by framecalc using hm11, fun m12 hm12 => ?_⟩
  obtain ⟨wBs0, hwBs0L, hm12W⟩ := mvAll_region_unp (m := m12)
    (by fperm hm12 : (region wb needW.toNat ⋆ _) m12)
  let cfgBs := NatBytes.encodeU64LE scrLen.toNat ++
    NatBytes.encodeU64LE (1048576#64 : BitVec 64).toNat ++ NatBytes.encodeU64LE needW.toNat
  have hlen8 : ∀ n : Nat, (NatBytes.encodeU64LE n).length = 8 := fun _ => rfl
  have hcfgLen : cfgBs.length = 24 := by simp [cfgBs, hlen8]
  have hcfgDrop : Accel.CoreVM.decodeU64LE (cfgBs.drop 16) = needW.toNat := by
    dsimp only [cfgBs]
    have hd : (NatBytes.encodeU64LE scrLen.toNat ++
        NatBytes.encodeU64LE (1048576#64 : BitVec 64).toNat ++
        NatBytes.encodeU64LE needW.toNat).drop 16 = NatBytes.encodeU64LE needW.toNat := by
      rw [List.drop_append_of_le_length (by simp [hlen8]),
        List.drop_eq_nil_of_le (by simp [hlen8]), List.nil_append]
    rw [hd, mvAll_decodeU64LE_encode]
  have hcfgMem : (Eq (cfgBs.At (hdr + 16#64)) ⋆ lkDecodeModel.inv rt (H, raw4) roots ⋆
      Eq (pBs.At pb) ⋆ Eq (iFullBs.At ib) ⋆ Eq (wBs0.At wb) ⋆
      region (wb + BitVec.ofNat 64 needW.toNat) (capW - needW.toNat) ⋆
      region (ib + BitVec.ofNat 64 iCap.toNat) (capI - iCap.toNat) ⋆
      region (pb + BitVec.ofNat 64 plen.toNat) (capP - plen.toNat) ⋆
      cell64 hdr (BitVec.ofNat 64 cpP.length) ⋆ cell64 (hdr + 8#64) (BitVec.ofNat 64 cpI.length) ⋆
      region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m12 := by
    have h1 := mvAll_cell64_three_eq_cfg (hdr + 16#64) scrLen 1048576#64 needW
    simp only [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide,
      show (16#64 : BitVec 64) + 16#64 = 32#64 by decide] at h1
    rw [← h1]; framecalc using hm12W
  let iBs := iFullBs.take ilen.toNat
  let iTail := iFullBs.drop ilen.toNat
  have hiBsL : iBs.length = ilen.toNat := by
    simp [iBs, hiFullL]; exact Nat.min_eq_left hiCapLe.1
  have hiCat : iBs ++ iTail = iFullBs := List.take_append_drop ilen.toNat iFullBs
  have hiCatLen : iBs.length + iTail.length ≤ 2 ^ 64 := by
    rw [← List.length_append, hiCat, hiFullL]; omega
  rw [← hiCat, Mem.At_append_sep iBs iTail ib hiCatLen, hiBsL] at hcfgMem
  refine ⟨pBs, iBs, wBs0, cfgBs, _, hpBsL, hiBsL, hcfgLen, by rw [hcfgDrop, hwBs0L],
    by omega, by framecalc using hcfgMem, fun stExec wBs' m13 hExecRel hm13 => ?_⟩
  have hwBs'Len : wBs'.length = needW.toNat := hExecRel.1.trans hcfgDrop
  have hm13Rest : (lkDecodeModel.inv rt (H, raw4) roots ⋆ Eq (wBs'.At wb) ⋆
      region (wb + BitVec.ofNat 64 wBs'.length) (capW - wBs'.length) ⋆
      region ib capI ⋆ region pb capP ⋆ region hdr capH ⋆
      cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m13 := by
    have hcfgEq : (cell64 (hdr + 16#64) scrLen ⋆ cell64 (hdr + 24#64) 1048576#64 ⋆
        cell64 (hdr + 32#64) needW) = Eq (cfgBs.At (hdr + 16#64)) := by
      have h1 := mvAll_cell64_three_eq_cfg (hdr + 16#64) scrLen 1048576#64 needW
      simp only [BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 by decide,
        show (16#64 : BitVec 64) + 16#64 = 32#64 by decide] at h1
      exact h1
    rw [← hcfgEq] at hm13
    have hiEq : Eq (iFullBs.At ib) =
        (Eq (iBs.At ib) ⋆ Eq (iTail.At (ib + BitVec.ofNat 64 ilen.toNat))) := by
      rw [← hiCat, Mem.At_append_sep iBs iTail ib hiCatLen, hiBsL]
    have hm13i : (Eq (iFullBs.At ib) ⋆ Eq (pBs.At pb) ⋆ Eq (wBs'.At wb) ⋆
        cell64 (hdr + 16#64) scrLen ⋆ cell64 (hdr + 24#64) 1048576#64 ⋆
        cell64 (hdr + 32#64) needW ⋆ lkDecodeModel.inv rt (H, raw4) roots ⋆
        region (wb + BitVec.ofNat 64 needW.toNat) (capW - needW.toNat) ⋆
        region (ib + BitVec.ofNat 64 iCap.toNat) (capI - iCap.toNat) ⋆
        region (pb + BitVec.ofNat 64 plen.toNat) (capP - plen.toNat) ⋆
        cell64 hdr (BitVec.ofNat 64 cpP.length) ⋆
        cell64 (hdr + 8#64) (BitVec.ofNat 64 cpI.length) ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) m13 := by
      rw [hiEq]; framecalc using hm13
    have h1 := hPbToReg _ m13 (by framecalc using hm13i)
    have h2 := hIbToReg _ m13 (by framecalc using h1)
    have h3 := sf_region_merge (a := ib) (n₁ := iCap.toNat) (n₂ := capI - iCap.toNat) (by omega)
      (by fperm h2)
    rw [Nat.add_sub_of_le hiLeI] at h3
    have h4 := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat) (by omega)
      (by fperm h3)
    rw [Nat.add_sub_of_le hpLeP] at h4
    have hh := mvAll_hdr5_to_reg (hdr := hdr) (a0 := BitVec.ofNat 64 cpP.length)
      (a1 := BitVec.ofNat 64 cpI.length) (a2 := scrLen) (a3 := 1048576#64) (a4 := needW)
      (R := lkDecodeModel.inv rt (H, raw4) roots ⋆ Eq (wBs'.At wb) ⋆
        region (wb + BitVec.ofNat 64 needW.toNat) (capW - needW.toNat) ⋆
        region ib capI ⋆ region pb capP ⋆ region (hdr + 40#64) (capH - 40) ⋆
        cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) (m := m13) (by unfold bytes at h4; fperm h4)
    have h5 := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega) (by fperm hh)
    rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at h5
    rw [hwBs'Len]; fperm h5
  have hwLenGe : 16 + ilen.toNat + outLen.toNat ≤ wBs'.length := by
    rw [hwBs'Len, hneedWTn, haAlTn, haLenTn]; omega
  have hwLenLeCap : wBs'.length ≤ capW := by rw [hwBs'Len]; exact hwLeW
  refine lkSfCoreVmExecCb_execTail_total_safe hrt0 hwbNeI hwbNeP hwbNeH hibNeP hibNeH hpbNeH
    hwbL hibL4 hpbL4 hhdrL4 hilenHi houtLe hwLenGe hwLenLeCap (by omega) hm13Rest
    fun ret rcN bufN st' ex' m' hp' hZ hNz => hOut ret rcN bufN st' ex' m'
      ⟨hp'.1, fun q sz tk _ hl => by
        have ⟨hqH, hl1⟩ := hraw1Pres q sz tk hl
        dsimp only [lkDecodeModel, lkDecodeRawLive] at hl1
        have hqP : q ≠ pb := fun heq => by subst heq; rw [hrawP] at hl1; cases hl1.1
        have hl2 : lkDecodeModel.rawLive (H, (raw.insert hdr capH).insert pb capP) q sz tk :=
          ⟨by dsimp only; rw [AllocMap.insert_ne _ hqP]; exact hl1.1, hl1.2⟩
        dsimp only [lkDecodeModel, lkDecodeRawLive] at hl2
        have hqI : q ≠ ib := fun heq => by subst heq; rw [hrawI] at hl2; cases hl2.1
        have hl3 : lkDecodeModel.rawLive (H, raw3) q sz tk :=
          ⟨by dsimp only [raw3]; rw [AllocMap.insert_ne _ hqI]; exact hl2.1, hl2.2⟩
        dsimp only [lkDecodeModel, lkDecodeRawLive, raw3] at hl3
        have hqW : q ≠ wb := fun heq => by subst heq; rw [hrawW] at hl3; cases hl3.1
        have hl4 : lkDecodeModel.rawLive (H, raw4) q sz tk :=
          ⟨by dsimp only [raw4]; rw [AllocMap.insert_ne _ hqW]; exact hl3.1, hl3.2⟩
        exact hp'.2 q sz tk ⟨hqW, hqI, hqP, hqH⟩ hl4⟩
      (fun hz => by rw [ite_eq_right hCondF]; have h := hZ hz; fperm h) hNz

end

/-! ## 2. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkDecodeMheapMalloc_keepH
#assert_std3 lkDecodeMheapFree_raw
#assert_std3 lkSfFoldFnEnv_mono
#assert_std3 lkSfCoreVmExecCb_execTail_total_safe
#assert_std3 lkSfCoreVmExecCb_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCoreVm
