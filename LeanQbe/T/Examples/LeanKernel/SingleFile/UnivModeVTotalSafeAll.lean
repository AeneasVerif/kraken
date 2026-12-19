/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolicyEnforceWpArena
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mode-V Total Safety Capstone: `lk_sf_corevm_exec_cb`, `lk_sf_mode_v_cb`, & Arena Bridge
(`SingleFile/UnivModeVTotalSafeAll`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`)
Wave-E5 (`hSafe-B`) Mode-V total-safety capstone:

1. **`lk_sf_corevm_exec_cb` Total No-UB Safety (`lkSfCoreVmExecCb_total_safe`):**
   - Proves total memory-safe termination of compiled `lk_sf_corevm_exec_cb`
     (`lkSfCoreVmExecCbRealSpec`) over `lkDecodeModel.inv` across EVERY path (null args,
     `scrLen > 16384`, bad `SizedBytes`, bounds checks, 4 OOM rollbacks, invalid CoreVM module,
     `lqb0_exec` fail/success, `lk_nat_from_u64`/`lk_sf_nat_from_sized_bytes` OOM rollback, and
     LIFO 4-block `c0_mheap_free` teardown).
2. **Complete Zero-Mock `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb`:**
   - Lifts `lk_sf_mode_v_run_jit`, `lk_sf_mode_v_exec`, `lk_sf_mode_v_cb_gates`, and
     **`lk_sf_mode_v_cb`** directly into `sfCanonΓplain`, wired to REAL
     `lk_ro_recognize_wp_trigger`, REAL `SF-E2c` `lk_sf_check_expr_std3`, REAL
     `lk_sf_verify_env_pinned`, REAL `lk_cpp0_mk_{res_ok_pair,prod_nat_nat}_expr`, and REAL
     `lk_sf_corevm_exec_cb` via `sfCoreVmCodeSpec` (`0` mocks!).
3. **Total No-UB Safety of `lk_sf_mode_v_run_jit` & `lk_sf_mode_v_cb`:**
   - `lkSfModeVRunJit_decode_total_safe` and `lkSfModeVCb_total_safe` preserve `lkDecodeModel.inv`,
     `MultiHeapInv`, `lkDecodeModeVBlkInv sfSafeMvTcInv`, and `sfModeVRootsBag` across every path!
4. **Unified `lk_tc_accel_dispatch` & `SfDeclStepTotalSafe` Mode-V Bridge + Arena Capstones:**
   - `SfModeVAccelCbTotalSafe`: unified total-safety contract inhabited by BOTH `lk_sf_mode_v_cb`
     AND `lk_sf_native_bin_cb` (`bvSolve` Kissat & `multi5` unconditionally!).
   - `lkTcAccelDispatch_modeV_total_safe`: discharges `LiveAccelWp.lkTcAccelDispatchSpec`
     for both Plain (`hooks = 0`) and Mode-V (`hooks = blk + 400#64`), restoring `inHook = 0#32`.
   - `sfDeclStepTotalSafe_modeV_of_plain_and_hook`: lifts Plain-mode `SfDeclStepTotalSafe` + Mode-V
     hook step safety to literal Mode-V `SfDeclStepTotalSafe` (`lkDecodeModeVBlkInv sfSafeMvTcInv`,
     `sfModeVRootsBag`, `fun q => q = blk ∨ q = pins`).
   - Arena total-safety capstones discharging `EnvInv`/`TcInv`/`MvTcInv` + `hEnvInit`/`hTcInit`/
     `hMvTcInit`/`hMvTcLoc` completely in `UnivPolicyEnforceWpArena` (universal `domChecked`,
     Pass-2 `sfCanonΓWithNb`, and concrete `#[bs_kissat, mv_kissat]` zero-hyp!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.NatBytesCore
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap
open Env.Spec Env.ProofsEnv Env.DeclCicBridge
open LeanKernel.Spec Spec.Model Spec.TcEnvMetaCastCore
open TypeChecker.AccelHook TypeChecker.LocalCtx TypeChecker.LocalCtxProofs
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.LiveAccelWp
open Accel Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert Accel.Qbe3WpKernelSound
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpEmbed FullWpCanon FullWpBadHdr FullWpL1Check FullWpPlain FullWpL2Api
open NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open UnivCanonAxiomsWpBase UnivAddDeclIndWpBase UnivAddDeclIndWp
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp6 UnivDecodeHelpersWp7
open UnivDecodeHelpersWp8 UnivDecodeHelpersWp9
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivSingleFileDeclLoop UnivSingleFileTopWp UnivSingleFileModeVWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpPlain UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop UnivArenaTotalSafetyWpAll
open UnivPolicyEnforceWpBase UnivPolicyEnforceWpAll UnivPolicyEnforceWpArena
open UnivModeVTotalSafeBase UnivModeVTotalSafeCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVTotalSafeAll leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfNativeBinPlainΓ sfCanonΓ1bWithNb sfCanonΓ2WithNb
  sfCanonΓ3aPreWithNb sfCanonΓ3aWithNb sfCanonΓ3bPreWithNb sfCanonΓWithNb
  sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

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

/-- Raw `c0_mheap_malloc` preserving exact heap map `H` (`st' = (H, raw.insert p cap)`) and
proving `raw p = none` so all unrooted `lkDecodeModel.den` and prior raw blocks are preserved! -/
private theorem mvAll_mheap_malloc_keepH {rt sz : BitVec 64} {H : LkHeapMap} {raw : RawMap}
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

private theorem mvAll_free1_raw {rt p : BitVec 64} {cap : Nat} {st : DecodeSt} {roots : Bag}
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
  refine mvAll_free1_raw hwbL (by framecalc using hm) fun stA mA hpA hmA => ?_
  refine mvAll_free1_raw (hpA.2 ib capI capI hwbNeI.symm hibL) (by framecalc using hmA)
    fun stB mB hpB hmB => ?_
  refine mvAll_free1_raw (hpB.2 pb capP capP hibNeP.symm (hpA.2 pb capP capP hwbNeP.symm hpbL))
    (by framecalc using hmB) fun stC mC hpC hmC => ?_
  refine mvAll_free1_raw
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

private theorem mvAll_foldFnEnv_mono (ro : RoState) (Ψ : CodeSpecEnv) :
    ∀ (fns : List Fn) (Γ₀ : Env),
      (∀ g a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
        (∀ g' c y m', E1 g' c y m' → E2 g' c y m') → Γ₀ g a b xs m P1 E1 → Γ₀ g a b xs m P2 E2) →
      ∀ g a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
        (∀ g' c y m', E1 g' c y m' → E2 g' c y m') →
        foldFnEnv ro Ψ Γ₀ fns g a b xs m P1 E1 → foldFnEnv ro Ψ Γ₀ fns g a b xs m P2 E2
  | [], _, h0, g, a, b, xs, m, P1, P2, E1, E2, hp, he, h =>
    h0 g a b xs m P1 P2 _ _ hp (fun _ _ _ _ hx => False.elim hx) h
  | f :: fs, Γ₀, h0, g, a, b, xs, m, P1, P2, E1, E2, hp, he, h =>
    mvAll_foldFnEnv_mono ro Ψ fs (extendFnEnv ro Ψ Γ₀ f)
      (fun g' a' b' xs' m' P1' P2' E1' E2' hp' he' h' => by
        dsimp only [extendFnEnv] at h' ⊢
        by_cases hg : g' = f.name
        · rw [ite_eq_left hg] at h' ⊢; rcases h' with ⟨rfl, rfl, hwp⟩
          exact ⟨rfl, rfl, wpRoInd_mono hp' (fun _ _ _ _ hx => False.elim hx) _ m' hwp⟩
        · rw [ite_eq_right hg] at h' ⊢
          exact h0 g' a' b' xs' m' P1' P2' _ _ hp' (fun _ _ _ _ hx => False.elim hx) h')
      g a b xs m P1 P2 E1 E2 hp he h

public section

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
  refine mvAll_mheap_malloc_keepH (by framecalc using hm)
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
    exact mvAll_free1_raw hhdrL (by framecalc using hmg) fun stF mF hpF hmF =>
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
  refine mvAll_mheap_malloc_keepH (by framecalc using hm4)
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
  refine mvAll_mheap_malloc_keepH (by framecalc using hm5)
    (fun m6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      have hmp := sf_region_merge (a := pb) (n₁ := plen.toNat) (n₂ := capP - plen.toNat)
        (by omega) (by fperm hm6)
      rw [Nat.add_sub_of_le hpLeP] at hmp
      refine mvAll_free1_raw (F := cell64 hdr plen ⋆ cell64 (hdr + 8#64) ilen ⋆
        cell64 (hdr + 16#64) v2 ⋆ cell64 (hdr + 24#64) v3 ⋆ cell64 (hdr + 32#64) v4 ⋆
        region (hdr + 40#64) (capH - 40) ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
        hpbL (by fperm hmp) fun stA mA hpA hmA => ?_
      have hh := mvAll_hdr5_to_reg (hdr := hdr) (a0 := plen) (a1 := ilen) (a2 := v2) (a3 := v3)
        (a4 := v4) (R := lkDecodeModel.inv rt stA roots ⋆ region (hdr + 40#64) (capH - 40) ⋆
          cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F) (m := mA) (by fperm hmA)
      have hmh := sf_region_merge (a := hdr) (n₁ := 40) (n₂ := capH - 40) (by omega) (by fperm hh)
      rw [Nat.add_sub_of_le (by omega : 40 ≤ capH)] at hmh
      exact mvAll_free1_raw (F := cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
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
    mvAll_free1_raw (F := region pb capP ⋆ region hdr capH ⋆ cell64 outRc oR0 ⋆
      cell64 outBuf oB0 ⋆ F) hibL (by framecalc using hmX) fun stA mA hpA hmA =>
    mvAll_free1_raw (F := region hdr capH ⋆ cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
      (hpA.2 pb capP capP hibNeP.symm hpbL3) (by framecalc using hmA) fun stB mB hpB hmB =>
    mvAll_free1_raw (F := cell64 outRc oR0 ⋆ cell64 outBuf oB0 ⋆ F)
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
  refine mvAll_mheap_malloc_keepH (by framecalc using hm8)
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

/-! ## 2. Complete Zero-Mock `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb` -/

private theorem mvAll_roRecognizeWpTriggerSpec_mono : SpecMono lkRoRecognizeWpTriggerSpec :=
  fun _ _ _ _ _ _ ⟨mr, ex, rO, eO, tK, tP, tPr, tIn, tSc, tFu, tPf, R, h1, h2, h3, h4, hm, hk⟩ hi =>
    ⟨mr, ex, rO, eO, tK, tP, tPr, tIn, tSc, tFu, tPf, R, h1, h2, h3, h4, hm,
      fun rc a b c d e f m' htr hm' => hi _ _ (hk rc a b c d e f m' htr hm')⟩

private theorem mvAll_decObjSpec_mono : SpecMono (lkDecObjSpec lkDecodeModel) :=
  fun _ _ _ _ _ _ ⟨st, rest, R, hm, hk⟩ hi =>
    ⟨st, rest, R, hm, fun r st' ex m' hp hm' => hi _ _ (hk r st' ex m' hp hm')⟩

private theorem mvAll_propOom_mono {wctx : BitVec 64} {err : BitVec 32} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop} (h : sfPropOomToWctx wctx err m k1) (hi : ∀ m', k1 m' → k2 m') :
    sfPropOomToWctx wctx err m k2 := by
  dsimp only [sfPropOomToWctx] at h ⊢
  by_cases h15 : err = 15#32
  · rw [ite_eq_left h15] at h ⊢; rcases h with ⟨old, R, hm, hk⟩
    exact ⟨old, R, hm, fun m' hm' => hi m' (hk m' hm')⟩
  · rw [ite_eq_right h15] at h ⊢; exact hi m h

public section

theorem lkSfModeVRunJitSpec_mono {Ψ : CodeSpecEnv} {S_dec : Spec [i64, i64] [i32]}
    {S_mkRes : Spec [i64, i64, i64, i64, i64] [i64]} {S_mkProd : Spec [i64, i64, i64, i64] [i64]}
    (hPsiM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2)
    (hDeM : SpecMono S_dec) (hMrM : SpecMono S_mkRes)
    (hMpM : SpecMono S_mkProd) : SpecMono (lkSfModeVRunJitSpec Ψ S_dec S_mkRes S_mkProd) := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, hPsi⟩ hi
  refine ⟨trBuf, pN, iN, sL, jf, a1, a2, Rj, hmj, fun m1 hm1 =>
    hPsiM jf _ _ _ m1 _ _ _ _ (fun ⟨ok, ⟨⟩⟩ m2 ⟨rcN, bufN, Rk, hmk, hk3⟩ =>
      ⟨rcN, bufN, Rk, hmk, fun m3 hm3 => ?_⟩) (fun _ _ _ _ h => h) (hPsi m1 hm1)⟩
  have h3 := hk3 m3 hm3
  by_cases hjf : ok = 0#32 ∨ rcN = 0#64 ∨ bufN = 0#64
  · rw [ite_eq_left hjf] at h3 ⊢
    by_cases hrc : rcN ≠ 0#64
    · rw [ite_eq_left hrc] at h3 ⊢
      refine hDeM _ _ _ _ _ _ h3 fun _ mA hA => ?_
      dsimp only at hA ⊢
      by_cases hbf : bufN ≠ 0#64
      · rw [ite_eq_left hbf] at hA ⊢; exact hDeM _ _ _ _ _ _ hA fun _ mF => hi _ mF
      · rw [ite_eq_right hbf] at hA ⊢; exact hi _ _ hA
    · rw [ite_eq_right hrc] at h3 ⊢
      by_cases hbf : bufN ≠ 0#64
      · rw [ite_eq_left hbf] at h3 ⊢; exact hDeM _ _ _ _ _ _ h3 fun _ mF => hi _ mF
      · rw [ite_eq_right hbf] at h3 ⊢; exact hi _ _ h3
  · rw [ite_eq_right hjf] at h3 ⊢
    have hkOut : ∀ (r : Tup Val [i64]) (m4 : Mem 64),
        (if r.1 = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q1 (0#64, ()) m5
         else Q1 (r.1, ()) m4) →
        (if r.1 = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q2 (0#64, ()) m5
         else Q2 (r.1, ()) m4) := by
      rintro ⟨oE, ⟨⟩⟩ m4 h4; dsimp only at h4 ⊢
      by_cases ho : oE = 0#64
      · rw [ite_eq_left ho] at h4 ⊢; exact mvAll_propOom_mono h4 fun m5 => hi _ m5
      · rw [ite_eq_right ho] at h4 ⊢; exact hi _ _ h4
    by_cases hk2 : kind = 2#32
    · rw [ite_eq_left hk2] at h3 ⊢; rcases h3 with ⟨rH, pH, Rh, hmh, hMr⟩
      exact ⟨rH, pH, Rh, hmh, hMrM _ _ _ _ _ _ hMr hkOut⟩
    · rw [ite_eq_right hk2] at h3 ⊢; rcases h3 with ⟨pH, Rh, hmh, hMp⟩
      exact ⟨pH, Rh, hmh, hMpM _ _ _ _ _ _ hMp hkOut⟩

theorem lkSfModeVExecSpec_mono {S_chkPrf : Spec [i64, i64, i64] [i32]}
    {S_runJit : Spec [i64, i64, i64, i32] [i64]}
    (hCpM : SpecMono S_chkPrf) (hRjM : SpecMono S_runJit) :
    SpecMono (lkSfModeVExecSpec S_chkPrf S_runJit) := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  refine hCpM _ _ _ _ _ _ h fun ⟨ok, ⟨⟩⟩ m1 h1 => ?_; dsimp only at h1 ⊢
  by_cases hok : ok = 0#32; · rw [ite_eq_left hok] at h1 ⊢; exact hi _ _ h1
  · rw [ite_eq_right hok] at h1 ⊢; exact hRjM _ _ _ _ _ _ h1 hi

theorem lkSfModeVCbGatesSpec_mono {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_pin : Spec [i64, i64, i64, i64] [i32]} {S_exec : Spec [i64, i64, i64, i32] [i64]}
    (hStM : SpecMono S_std3) (hPnM : SpecMono S_pin) (hExM : SpecMono S_exec) :
    SpecMono (lkSfModeVCbGatesSpec S_std3 S_pin S_exec) := by
  rintro ⟨rt, wctx, cbCtx, kind, ⟨⟩⟩ m Q1 Q2 _ _ ⟨env, hCfg, trBuf, proofE, R0, hm0, hStd⟩ hi
  refine ⟨env, hCfg, trBuf, proofE, R0, hm0, hStM _ _ _ _ _ _ hStd fun ⟨sOk, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hso : sOk = 0#32; · rw [ite_eq_left hso] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hso] at h1 ⊢; rcases h1 with ⟨pins, np, R1, hm1, hPin⟩
  refine ⟨pins, np, R1, hm1, hPnM _ _ _ _ _ _ hPin fun ⟨pOk, ⟨⟩⟩ m2 h2 => ?_⟩
  dsimp only at h2 ⊢
  by_cases hpo : pOk = 0#32; · rw [ite_eq_left hpo] at h2 ⊢; exact hi _ _ h2
  · rw [ite_eq_right hpo] at h2 ⊢; exact hExM _ _ _ _ _ _ h2 hi

/-- **Zero-Mock `sfCanonΓplain` Lifter for `lk_sf_mode_v_cb` (`0` Mocks on Gates/JIT/Ctors):**
lifts `lk_sf_mode_v_run_jit`, `lk_sf_mode_v_exec`, `lk_sf_mode_v_cb_gates`, and `lk_sf_mode_v_cb`
directly into `sfCanonΓplain`, wired to REAL `lk_ro_recognize_wp_trigger`, REAL `SF-E2c`
`lk_sf_check_expr_std3`, REAL `lk_sf_verify_env_pinned`, REAL `lk_sf_corevm_exec_cb` via
`sfCoreVmCodeSpec`, and REAL `lk_cpp0_mk_{res_ok_pair,prod_nat_nat}_expr`! -/
theorem sfCanonΓplain_has_mode_v_cb_full {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf) :
    (sfCanonΓplain L1Mod L2PlainMod semL2Plain ro).Has "lk_sf_mode_v_cb"
      (lkSfModeVCbSpec lkRoRecognizeWpTriggerSpec
        (lkSfModeVCbGatesSpec lkSfCheckExprStd3RealSpec lkSfVerifyEnvPinnedRealSpec
          (lkSfModeVExecSpec S_chkPrf
            (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
              (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)))) := by
  let Γs := sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro
  let Ψ := sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro
  have hxb : EnvXFree Γs := by
    dsimp only [Γs]; unfold sfCanonΓSyncPlain; exact foldFnEnv_xFree _ _ _ _
  have hL1ToS : ∀ {g a b} {S : Spec a b}, (sfCanonΓL1 lkSfRtLiveMod ro).Has g S →
      g ∉ lkSfModeVSrc_fns.map Fn.name → Γs.Has g S := by
    intro g a b S h hnin xs m Q X hs
    have h1 := sfCanonΓplain_of_L1 deps ro hL1Le h xs m Q X hs
    unfold sfCanonΓplain at h1; rw [foldFnEnv_eq_of_not_mem hnin] at h1
    exact hxb g a b xs m Q _ X h1
  have hRecogS : Γs.Has "lk_ro_recognize_wp_trigger" lkRoRecognizeWpTriggerSpec :=
    hL1ToS (fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hndRt lk_ro_recognize_wp_trigger
      (by simp [lkWpHookMod, lkHookDispatchWp_fns]) (by t_kernel_rfl) xs m Q X X
      (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat
        (by
          show (⟨"lk_ro_recognize_wp_trigger", [i64, i64, i64, i64], [i32],
            lkRoRecognizeWpTriggerSpec, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs
          simp [lkWpHookFullSpecs, lkHookDispatchWpSpecs]) rfl xs m Q X hs))
      (by decide)
  have hStd3S : Γs.Has "lk_sf_check_expr_std3" lkSfCheckExprStd3RealSpec :=
    hL1ToS (sfCanonΓL1_has_check_expr_std3 ro hndRt) (by decide)
  have hPinS : Γs.Has "lk_sf_verify_env_pinned" lkSfVerifyEnvPinnedRealSpec :=
    hL1ToS (sfCanonΓL1_has_verify_env_pinned ro hndRt) (by decide)
  have hDecS : Γs.Has "lk_dec" (lkDecObjSpec lkDecodeModel) :=
    hL1ToS (sfCanonΓL1_has_dec_obj ro hndRt) (by decide)
  have hMkResS : Γs.Has "lk_cpp0_mk_res_ok_pair_expr" lkDecMkResOkSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_res_ok false ro hL1Le hndRt) (by decide)
  have hMkProdS : Γs.Has "lk_cpp0_mk_prod_nat_nat_expr" lkDecMkProdSpec :=
    sfCanonΓSyncPlain_of_1bPlain deps ro (by decide)
      (sfCanonΓ1b_has_mk_prod false ro hL1Le hndRt) (by decide)
  have hPsiM : ∀ p a b xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
      (∀ g c y m', E1 g c y m' → E2 g c y m') → Ψ p a b xs m P1 E1 → Ψ p a b xs m P2 E2 := by
    intro p a b xs m P1 P2 E1 E2 hP hE h
    rcases h with ⟨has, hbs, ha, hΓ⟩
    refine ⟨has, hbs, ha, ?_⟩
    cases has; cases hbs
    have hL1Mono : ∀ xs m P1 P2 E1 E2, (∀ r m', P1 r m' → P2 r m') →
        (∀ g c y m', E1 g c y m' → E2 g c y m') →
        sfCanonΓL1 L1Mod ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32] xs m P1 E1 →
        sfCanonΓL1 L1Mod ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]
          xs m P2 E2 := by
      intro x m0 P1' P2' E1' E2' hp' he' h'
      unfold sfCanonΓL1 at h' ⊢
      exact mvAll_foldFnEnv_mono ro sfBotCodeSpec L1Mod.fns (fun _ _ _ _ _ _ _ => False)
        (fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h) _ _ _ _ _ _ _ _ _ hp' he' h'
    exact hL1Mono _ _ _ _ _ _ hP hE hΓ
  let pre3 := [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]
  have hLiftPre : ∀ (fs : List Fn) {g a b} {S : Spec a b}, Γs.Has g S →
      g ∉ fs.map Fn.name → (foldFnEnv ro Ψ Γs fs).Has g S :=
    fun fs g a b S hg hnin xs m Q X hs => by
    rw [foldFnEnv_eq_of_not_mem hnin]; exact hxb g a b xs m Q X _ (hg xs m Q X hs)
  have hRunJit : (foldFnEnv ro Ψ Γs (pre3 ++ [lk_sf_mode_v_run_jit])).Has "lk_sf_mode_v_run_jit"
      (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec) :=
    foldFnEnv_has_of_wpRoInd_split (pre := pre3) (post := []) hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_run_jit_wp ro _ Ψ mvAll_decObjSpec_mono lkDecMkResOkSpec_mono
        lkDecMkProdSpec_mono (hLiftPre pre3 hDecS (by decide))
        (hLiftPre pre3 hMkResS (by decide)) (hLiftPre pre3 hMkProdS (by decide)) xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hExec : (foldFnEnv ro Ψ Γs (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec])).Has
      "lk_sf_mode_v_exec"
      (lkSfModeVExecSpec S_chkPrf
        (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)) := by
    have hEq : pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec] =
        (pre3 ++ [lk_sf_mode_v_run_jit]) ++ lk_sf_mode_v_exec :: [] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_exec_wp ro _ Ψ hCpM
        (lkSfModeVRunJitSpec_mono hPsiM mvAll_decObjSpec_mono lkDecMkResOkSpec_mono
          lkDecMkProdSpec_mono)
        (fun x m' Q' X' h' => by
          rw [foldFnEnv_append _ _ hxb, foldFnEnv_eq_of_not_mem (by decide)]
          have hxf3 : EnvXFree (foldFnEnv ro Ψ Γs pre3) := foldFnEnv_xFree _ _ _ _
          exact hxf3 _ _ _ _ _ _ X' _ (hChkPrf x m' Q' X' h'))
        hRunJit xs m Q _ hs) (fun _ _ _ _ _ h => h)
  have hGates : (foldFnEnv ro Ψ Γs
      (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates])).Has
      "lk_sf_mode_v_cb_gates"
      (lkSfModeVCbGatesSpec lkSfCheckExprStd3RealSpec lkSfVerifyEnvPinnedRealSpec
        (lkSfModeVExecSpec S_chkPrf (lkSfModeVRunJitSpec Ψ (lkDecObjSpec lkDecodeModel)
          lkDecMkResOkSpec lkDecMkProdSpec))) := by
    have hEq : pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates] =
        (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec]) ++ lk_sf_mode_v_cb_gates :: [] := rfl
    rw [hEq]
    exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
      (fun xs m Q hs => lk_sf_mode_v_cb_gates_wp ro _ Ψ lkSfCheckExprStd3RealSpec_mono
        lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpM (lkSfModeVRunJitSpec_mono hPsiM mvAll_decObjSpec_mono
          lkDecMkResOkSpec_mono lkDecMkProdSpec_mono))
        (hLiftPre _ hStd3S (by decide)) (hLiftPre _ hPinS (by decide)) hExec xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMvEq : lkSfModeVSrc_fns =
      (pre3 ++ [lk_sf_mode_v_run_jit, lk_sf_mode_v_exec, lk_sf_mode_v_cb_gates]) ++
        lk_sf_mode_v_cb :: [] := rfl
  unfold sfCanonΓplain; rw [hMvEq]
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide)
    (fun xs m Q hs => lk_sf_mode_v_cb_wp ro _ Ψ mvAll_roRecognizeWpTriggerSpec_mono
      (lkSfModeVCbGatesSpec_mono lkSfCheckExprStd3RealSpec_mono lkSfVerifyEnvPinnedRealSpec_mono
        (lkSfModeVExecSpec_mono hCpM (lkSfModeVRunJitSpec_mono hPsiM mvAll_decObjSpec_mono
          lkDecMkResOkSpec_mono lkDecMkProdSpec_mono)))
      (hLiftPre _ hRecogS (by decide)) hGates xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-! ## 3. Total No-UB Safety of `lk_sf_mode_v_run_jit` & `lk_sf_mode_v_cb` -/

/-- `lkDecMkProdSpec` total safety over `lkDecodeModel.inv` (`0` leaks on OOM!). -/
theorem lkDecMkProd_decode_total_safe {rt pH rcN bufN : BitVec 64} {pE : LkExpr} {nR nB : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hrDen : lkDecodeModel.den st rcN (.nat nR)) (hbDen : lkDecodeModel.den st bufN (.nat nB))
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) ⋆ F) m)
    (hOom : ∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K (0#64, ()) m')
    (hOk : ∀ outE st' m', outE ≠ 0#64 → LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE (.expr (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB)))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆ F) m' → K (outE, ()) m') :
    lkCps lkDecMkProdSpec (rt, pH, rcN, bufN, ()) K m := by
  dsimp only [lkDecMkProdSpec, lkCpp0MkProdNatNatGenSpec, lkDecMkNatLitSpec,
    lkCpp0MkNatLitExprSpec, lkDecLitMkNatSpec, lkCtor1ObjSpec, lkCps]
  refine ⟨st, bagAdd (bagSingle bufN) roots, .nat nR, .lit (.natVal nR), F, ⟨nR, rfl, rfl⟩,
    hrDen, hm,
    fun st1 ex1 m1 hp1 hm1 => by
      rw [ite_eq_left rfl]
      refine Or.inr ⟨st1, bagAdd ex1 roots, F,
        by have hba : bagAdd ex1 (bagAdd (bagSingle bufN) roots) =
            bagAdd (bagSingle bufN) (bagAdd ex1 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm1,
        fun _ st2 ex2 m2 hp2 hm2 => by
          have hba : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm2
          exact hOom st2 (bagAdd ex2 ex1) m2
            ⟨fun q v hr hd => hp2.1 q v (bagAdd_pos_right hr) (hp1.1 q v (bagAdd_pos_right hr) hd),
             fun q sz tk _ hl => hp2.2 q sz tk (hp1.2 q sz tk hl)⟩ hm2⟩,
    fun lit1 st1 m1 hlit1 hp1 hLit1Den hm1 => ?_⟩
  rw [ite_eq_right hlit1]
  have hPr1 : LkDecodePreservesOn st st1 (bagAdd (bagSingle bufN) roots) (fun _ => True) :=
    ⟨hp1.1, fun q sz tk _ hl => hp1.2 q sz tk hl⟩
  refine ⟨st1, bagAdd (bagSingle bufN) roots, .lit (.natVal nR), .expr (.lit (.natVal nR)), F,
    ⟨.natVal nR, rfl, rfl⟩, hLit1Den, hm1,
    fun st2 ex2 m2 hp2 hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      refine Or.inr ⟨st2, bagAdd ex2 roots, F,
        by have hba : bagAdd ex2 (bagAdd (bagSingle bufN) roots) =
            bagAdd (bagSingle bufN) (bagAdd ex2 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm2,
        fun _ st3 ex3 m3 hp3 hm3 => by
          have hba : bagAdd ex3 (bagAdd ex2 roots) = bagAdd (bagAdd ex3 ex2) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm3
          exact hOom st3 (bagAdd ex3 ex2) m3
            ⟨fun q v hr hd => hp3.1 q v (bagAdd_pos_right hr)
                (hp2.1 q v (bagAdd_pos_right hr) (hPr1.1 q v (bagAdd_pos_right hr) hd)),
             fun q sz tk _ hl => hp3.2 q sz tk (hp2.2 q sz tk (hPr1.2 q sz tk trivial hl))⟩ hm3⟩,
    fun rcE st2 m2 hrcE0 hp2 hrcEDen hm2 => ?_⟩
  dsimp only; rw [ite_eq_right hrcE0]
  have hPr2 : LkDecodePreservesOn st st2 (bagAdd (bagSingle bufN) roots) (fun _ => True) :=
    hPr1.trans ⟨hp2.1, fun q sz tk _ hl => hp2.2 q sz tk hl⟩
  have hbDen2 : lkDecodeModel.den st2 bufN (.nat nB) :=
    hPr2.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hbDen
  have hba2 : bagAdd (bagSingle rcE) (bagAdd (bagSingle bufN) roots) =
      bagAdd (bagSingle bufN) (bagAdd (bagSingle rcE) roots) := by
    funext q; simp only [bagAdd]; omega
  rw [hba2] at hm2
  refine ⟨st2, bagAdd (bagSingle rcE) roots, .nat nB, .lit (.natVal nB), F, ⟨nB, rfl, rfl⟩,
    hbDen2, hm2,
    fun st3 ex3 m3 hp3 hm3 => by
      rw [ite_eq_left rfl]
      refine Or.inr ⟨st3, bagAdd ex3 roots, F,
        by have hba : bagAdd ex3 (bagAdd (bagSingle rcE) roots) =
            bagAdd (bagSingle rcE) (bagAdd ex3 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm3,
        fun _ st4 ex4 m4 hp4 hm4 => by
          have hba : bagAdd ex4 (bagAdd ex3 roots) = bagAdd (bagAdd ex4 ex3) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm4
          exact hOom st4 (bagAdd ex4 ex3) m4
            ⟨fun q v hr hd => hp4.1 q v (bagAdd_pos_right hr)
                (hp3.1 q v (bagAdd_pos_right hr) (hPr2.1 q v (bagAdd_pos_right hr) hd)),
             fun q sz tk _ hl => hp4.2 q sz tk (hp3.2 q sz tk (hPr2.2 q sz tk trivial hl))⟩ hm4⟩,
    fun lit2 st3 m3 hlit2 hp3 hLit2Den hm3 => ?_⟩
  rw [ite_eq_right hlit2]
  have hPr3 : LkDecodePreservesOn st2 st3 (bagAdd (bagSingle rcE) roots) (fun _ => True) :=
    ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩
  refine ⟨st3, bagAdd (bagSingle rcE) roots, .lit (.natVal nB), .expr (.lit (.natVal nB)), F,
    ⟨.natVal nB, rfl, rfl⟩, hLit2Den, hm3,
    fun st4 ex4 m4 hp4 hm4 => by
      dsimp only; rw [ite_eq_left rfl]
      refine Or.inr ⟨st4, bagAdd ex4 roots, F,
        by have hba : bagAdd ex4 (bagAdd (bagSingle rcE) roots) =
            bagAdd (bagSingle rcE) (bagAdd ex4 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm4,
        fun _ st5 ex5 m5 hp5 hm5 => by
          have hba : bagAdd ex5 (bagAdd ex4 roots) = bagAdd (bagAdd ex5 ex4) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm5
          exact hOom st5 (bagAdd ex5 ex4) m5
            ⟨fun q v hr hd => hp5.1 q v (bagAdd_pos_right hr) (hp4.1 q v (bagAdd_pos_right hr)
                (hPr3.1 q v (bagAdd_pos_right hr) (hPr2.1 q v (bagAdd_pos_right hr) hd))),
             fun q sz tk _ hl => hp5.2 q sz tk (hp4.2 q sz tk
                (hPr3.2 q sz tk trivial (hPr2.2 q sz tk trivial hl)))⟩ hm5⟩,
    fun outE st4 m4 houtE0 hp4 houtEDen hm4 => ?_⟩
  dsimp only; rw [ite_eq_right houtE0]
  have hPr4 : LkDecodePreservesOn st2 st4 (bagAdd (bagSingle rcE) roots) (fun _ => True) :=
    hPr3.trans ⟨hp4.1, fun q sz tk _ hl => hp4.2 q sz tk hl⟩
  have hba4 : bagAdd (bagSingle outE) (bagAdd (bagSingle rcE) roots) =
      bagAdd (bagSingle rcE) (bagAdd (bagSingle outE) roots) := by
    funext q; simp only [bagAdd]; omega
  refine lkDecodeInv_inc ⟨rt, st4, bagAdd (bagSingle outE) (bagAdd (bagSingle rcE) roots), F,
    bagAdd_pos_right (bagAdd_pos_right hpR), hm4, fun st5 m5 hp5 hm5 => ?_⟩
  have hPr5 : LkDecodePreservesOn st st5 roots (fun _ => True) :=
    ⟨fun q v hr hd => hp5.1 q v (bagAdd_pos_right (bagAdd_pos_right hr))
        (hPr4.1 q v (bagAdd_pos_right hr) (hPr2.1 q v (bagAdd_pos_right hr) hd)),
     fun q sz tk _ hl => hp5.2 q sz tk (hPr4.2 q sz tk trivial (hPr2.2 q sz tk trivial hl))⟩
  have hrcE5 : lkDecodeModel.den st5 rcE (.expr (.lit (.natVal nR))) :=
    hp5.1 _ _ (bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos _)))
      (hPr4.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hrcEDen)
  have houtE5 : lkDecodeModel.den st5 outE (.expr (.lit (.natVal nB))) :=
    hp5.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) houtEDen
  rw [hba4] at hm5
  refine ⟨st5, bagAdd (bagSingle outE) roots, .expr pE, .expr (.lit (.natVal nR)),
    .expr (.app pE (.lit (.natVal nR))), F, ⟨pE, .lit (.natVal nR), rfl, rfl, rfl⟩,
    hPr5.1 _ _ hpR hpDen, hrcE5, hm5,
    fun st6 ex6 m6 hp6 hm6 => by
      dsimp only; rw [ite_eq_left rfl]
      refine Or.inr ⟨st6, bagAdd ex6 roots, F,
        by have hba : bagAdd ex6 (bagAdd (bagSingle outE) roots) =
            bagAdd (bagSingle outE) (bagAdd ex6 roots) := by funext q; simp only [bagAdd]; omega
           rwa [hba] at hm6,
        fun _ st7 ex7 m7 hp7 hm7 => by
          have hba : bagAdd ex7 (bagAdd ex6 roots) = bagAdd (bagAdd ex7 ex6) roots := by
            funext q; simp only [bagAdd]; omega
          rw [hba] at hm7
          exact hOom st7 (bagAdd ex7 ex6) m7
            (hPr5.trans ⟨fun q v hr hd => hp7.1 q v (bagAdd_pos_right hr)
                (hp6.1 q v (bagAdd_pos_right hr) hd),
              fun q sz tk _ hl => hp7.2 q sz tk (hp6.2 q sz tk hl)⟩) hm7⟩,
    fun a1 st6 m6 ha10 hp6 ha1Den hm6 => ?_⟩
  dsimp only; rw [ite_eq_right ha10]
  have houtE6 : lkDecodeModel.den st6 outE (.expr (.lit (.natVal nB))) :=
    hp6.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) houtE5
  refine ⟨st6, roots, .expr (.app pE (.lit (.natVal nR))), .expr (.lit (.natVal nB)),
    .expr (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB))), F,
    ⟨.app pE (.lit (.natVal nR)), .lit (.natVal nB), rfl, rfl, rfl⟩, ha1Den, houtE6, hm6,
    fun st7 ex7 m7 hp7 hm7 =>
      hOom st7 ex7 m7 (hPr5.trans ⟨fun q v hr hd =>
        hp7.1 q v hr (hp6.1 q v (bagAdd_pos_right hr) hd),
        fun q sz tk _ hl => hp7.2 q sz tk (hp6.2 q sz tk hl)⟩) hm7,
    fun a2 st7 m7 ha20 hp7 ha2Den hm7 =>
      hOk a2 st7 m7 ha20
        (hPr5.trans ⟨fun q v hr hd => hp7.1 q v hr (hp6.1 q v (bagAdd_pos_right hr) hd),
          fun q sz tk _ hl => hp7.2 q sz tk (hp6.2 q sz tk hl)⟩) ha2Den hm7⟩

/-- `lkDecMkResOkSpec` total safety over `lkDecodeModel.inv` (`0` leaks on OOM!). -/
theorem lkDecMkResOk_decode_total_safe {rt rH pH rcN bufN : BitVec 64} {rE pE : LkExpr}
    {nR nB : Nat} {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {K : Post [i64]}
    (hrHDen : lkDecodeModel.den st rH (.expr rE)) (hrHR : 0 < roots rH)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hrDen : lkDecodeModel.den st rcN (.nat nR)) (hbDen : lkDecodeModel.den st bufN (.nat nB))
    (hm : (lkDecodeModel.inv rt st (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) ⋆ F) m)
    (hOom : ∀ st' ex' m', LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆ F) m' → K (0#64, ()) m')
    (hOk : ∀ outE st' m', outE ≠ 0#64 → LkDecodePreservesOn st st' roots (fun _ => True) →
      lkDecodeModel.den st' outE
        (.expr (.app rE (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB))))) →
      (lkDecodeModel.inv rt st' (bagAdd (bagSingle outE) roots) ⋆ F) m' → K (outE, ()) m') :
    lkCps lkDecMkResOkSpec (rt, rH, pH, rcN, bufN, ()) K m := by
  let Kmid : Post [i64] := fun (pairE, ()) m1 =>
    if pairE = 0#64 then K (0#64, ()) m1
    else lkCps lkIncSpec (rH, ()) (fun () m2 =>
      lkCps lkDecExprMkAppSpec (rt, rH, pairE, ()) K m2) m1
  have hProd : lkCps lkDecMkProdSpec (rt, pH, rcN, bufN, ()) Kmid m := by
    refine lkDecMkProd_decode_total_safe hpDen hpR hrDen hbDen hm
      (fun st1 ex1 m1 hp1 hm1 => by
        dsimp only [Kmid]; rw [ite_eq_left rfl]; exact hOom st1 ex1 m1 hp1 hm1)
      fun pairE st1 m1 hpr0 hp1 hpairDen hm1 => ?_
    dsimp only [Kmid]; rw [ite_eq_right hpr0]
    refine lkDecodeInv_inc ⟨rt, st1, bagAdd (bagSingle pairE) roots, F,
      bagAdd_pos_right hrHR, hm1, fun st2 m2 hp2 hm2 => ?_⟩
    have hPr2 : LkDecodePreservesOn st st2 roots (fun _ => True) :=
      hp1.trans ⟨fun q v hr hd => hp2.1 q v (bagAdd_pos_right hr) hd,
        fun q sz tk _ hl => hp2.2 q sz tk hl⟩
    have hpair2 := hp2.1 _ _ (bagAdd_pos_left (bagSingle_pos _)) hpairDen
    refine ⟨st2, roots, .expr rE, .expr (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB))),
      .expr (.app rE (.app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB)))), F,
      ⟨rE, .app (.app pE (.lit (.natVal nR))) (.lit (.natVal nB)), rfl, rfl, rfl⟩,
      hPr2.1 _ _ hrHR hrHDen, hpair2, hm2,
      fun st3 ex3 m3 hp3 hm3 => hOom st3 ex3 m3
        (hPr2.trans ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩) hm3,
      fun outE st3 m3 hout0 hp3 houtDen hm3 => hOk outE st3 m3 hout0
        (hPr2.trans ⟨hp3.1, fun q sz tk _ hl => hp3.2 q sz tk hl⟩) houtDen hm3⟩
  exact hProd

/-- **Total No-UB Safety of `lk_sf_mode_v_run_jit` (`0` Mocks, Wired to Real
`lk_sf_corevm_exec_cb` via `sfCoreVmCodeSpec`!):**
executes compiled `lk_sf_corevm_exec_cb`, constructs `Res.ok (Prod.mk ...)` (`kind = 2`) or
`Prod.mk ...` (`kind = 3`), releases partial outputs on OOM with zero leaks, and preserves
`lkDecodeModel.inv` and all outer Mode-V roots! -/
theorem lkSfModeVRunJit_decode_total_safe {L1Mod : Module} {ro : RoState}
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt wctx cbCtx trBuf pN iN sL jf a1 a2 rH pH : BitVec 64} {kind : BitVec 32}
    {rE pE : LkExpr} {nProg nIn : Nat}
    {st : DecodeSt} {roots : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hJfAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some jf)
    (hProg : lkDecodeModel.den st pN (.nat nProg)) (hIn : lkDecodeModel.den st iN (.nat nIn))
    (hrHDen : kind = 2#32 → lkDecodeModel.den st rH (.expr rE) ∧ 0 < roots rH)
    (hpDen : lkDecodeModel.den st pH (.expr pE)) (hpR : 0 < roots pH)
    (hm : (lkDecodeModel.inv rt st roots ⋆
           cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
           cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) jf ⋆
           cell64 (cbCtx + 64#64) a1 ⋆ cell64 (cbCtx + 72#64) a2 ⋆
           cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
           cell64 (trBuf + 24#64) sL ⋆ F) m)
    (hOut : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' roots) ⋆
       cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
       cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) jf ⋆
       cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
       cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
       cell64 (trBuf + 24#64) sL ⋆ F) m' →
      if res = 0#64 then
        Q (0#64, ()) m' ∧ (sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
      else Q (res, ()) m') :
    lkCps (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)
      (rt, wctx, cbCtx, kind, ()) Q m := by
  refine ⟨trBuf, pN, iN, sL, jf, a1, a2, _, by framecalc using hm, fun m1 hm1 => ?_⟩
  refine ⟨rfl, rfl, hJfAddr, hL1Le _ _ _ _ _ _ _
    (sfCanonΓL1_has_corevm_exec_cb ro hndRt _ m1 _ _ ?_)⟩
  have hm1C : (lkDecodeModel.inv rt st roots ⋆
      (if rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
       then emp else cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64) ⋆
      (if rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
       then cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 else emp) ⋆
      cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆
      cell64 (cbCtx + 56#64) jf ⋆ cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
      cell64 (trBuf + 24#64) sL ⋆ F) m1 := by
    by_cases hc : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
        (16384#64 : BitVec 64).ult sL = true
    · rw [ite_eq_left hc, ite_eq_left hc]; framecalc using hm1
    · rw [ite_eq_right hc, ite_eq_right hc]; framecalc using hm1
  refine lkSfCoreVmExecCb_total_safe (fun _ _ _ _ => ⟨hProg, hIn⟩) (by framecalc using hm1C)
    fun ret rcN bufN st1 ex1 m2 hp1 hZ hNz => ?_
  by_cases hret : ret = 0#32
  · have hm2Z : (lkDecodeModel.inv rt st1 (bagAdd ex1 roots) ⋆
        cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆
        cell64 (cbCtx + 56#64) jf ⋆ cell64 (cbCtx + 64#64) 0#64 ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
        cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
        cell64 (trBuf + 24#64) sL ⋆ F) m2 := by
      have h0 := hZ hret
      by_cases hc : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
      · rw [ite_eq_left hc, ite_eq_left hc] at h0; framecalc using h0
      · rw [ite_eq_right hc, ite_eq_right hc] at h0; framecalc using h0
    refine ⟨0#64, 0#64, _, by framecalc using hm2Z, fun m3 hm3 => ?_⟩
    rw [ite_eq_left (Or.inl hret), ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    dsimp only; rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64) ≠ 0#64)]
    exact (hOut 0#64 st1 ex1 m3 hp1 (by framecalc using hm3)).1
  · obtain ⟨nR, nB, hrc0, hbuf0, hrcDen1, hbufDen1, hm2N⟩ := hNz hret
    have hm2N' : (lkDecodeModel.inv rt st1
          (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots))) ⋆
        cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆ cell64 (cbCtx + 32#64) pH ⋆
        cell64 (cbCtx + 56#64) jf ⋆ cell64 (cbCtx + 64#64) rcN ⋆ cell64 (cbCtx + 72#64) bufN ⋆
        cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
        cell64 (trBuf + 24#64) sL ⋆ F) m2 := by
      have hba : bagAdd ex1 (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) roots)) =
          bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots)) := by
        funext q; simp only [bagAdd]; omega
      rw [hba] at hm2N
      by_cases hc : rt = 0#64 ∨ cbCtx + 64#64 = 0#64 ∨ cbCtx + 72#64 = 0#64 ∨
          (16384#64 : BitVec 64).ult sL = true
      · exfalso
        rw [ite_eq_left hc] at hm2N
        have hd : (cell64 (cbCtx + 64#64) rcN ⋆ (cell64 (cbCtx + 64#64) 0#64 ⋆
            (lkDecodeModel.inv rt st1
                (bagAdd (bagSingle rcN) (bagAdd (bagSingle bufN) (bagAdd ex1 roots))) ⋆
             cell64 (cbCtx + 72#64) bufN ⋆ cell64 (cbCtx + 72#64) 0#64 ⋆
             cell64 (cbCtx + 16#64) trBuf ⋆ cell64 (cbCtx + 24#64) rH ⋆
             cell64 (cbCtx + 32#64) pH ⋆ cell64 (cbCtx + 56#64) jf ⋆
             cell64 (trBuf + 8#64) pN ⋆ cell64 (trBuf + 16#64) iN ⋆
             cell64 (trBuf + 24#64) sL ⋆ F))) m2 := by framecalc using hm2N
        obtain ⟨mA, mB, _, hdj, hA, hB⟩ := sep_iff.mp hd
        obtain ⟨mB1, _, _, _, hB1, _⟩ := sep_iff.mp hB
        have hmA : cbCtx + 64#64 ∈ mA := region_mem_base (n := 8) (by decide)
          ⟨Int.toBytes 8 rcN.toInt, by rw [Int.toBytes_length], hA.symm⟩
        have hmB : cbCtx + 64#64 ∈ mB := by
          obtain ⟨mB1', mB2', huB, _, hB1', _⟩ := sep_iff.mp hB
          rw [← huB, union_eq, mem_union_iff]
          exact Or.inl (region_mem_base (n := 8) (by decide)
            ⟨Int.toBytes 8 (0#64 : BitVec 64).toInt, by decide, hB1'.symm⟩)
        have hmt := ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj (cbCtx + 64#64)
        exact hmt (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmA, hmB⟩)
      · rw [ite_eq_right hc] at hm2N; framecalc using hm2N
    refine ⟨rcN, bufN, _, by framecalc using hm2N', fun m3 hm3 => ?_⟩
    rw [ite_eq_right (by
      intro h; rcases h with h | h | h; exact hret h; exact hrc0 h; exact hbuf0 h)]
    have hpDen1 := hp1.1 _ _ hpR hpDen
    by_cases hk2 : kind = 2#32
    · rw [ite_eq_left hk2]
      obtain ⟨hrHDen0, hrHR0⟩ := hrHDen hk2
      refine ⟨rH, pH, _, by framecalc using hm3,
        lkDecMkResOk_decode_total_safe (hp1.1 _ _ hrHR0 hrHDen0) (bagAdd_pos_right hrHR0)
          hpDen1 (bagAdd_pos_right hpR) hrcDen1 hbufDen1 (by framecalc using hm3)
          (fun st2 ex2 m4 hp2 hm4 => by
            dsimp only; rw [ite_eq_left rfl]
            have hba : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
              funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            exact (hOut 0#64 st2 (bagAdd ex2 ex1) m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
              (by framecalc using hm4)).2)
          (fun outE st2 m4 hout0 hp2 _ hm4 => by
            dsimp only; rw [ite_eq_right hout0]
            have hba : bagAdd (bagSingle outE) (bagAdd ex1 roots) =
                bagAdd (bagAdd (bagSingle outE) ex1) roots := by funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            have h0 := hOut outE st2 (bagAdd (bagSingle outE) ex1) m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
              (by framecalc using hm4)
            rwa [ite_eq_right hout0] at h0)⟩
    · rw [ite_eq_right hk2]
      refine ⟨pH, _, by framecalc using hm3,
        lkDecMkProd_decode_total_safe hpDen1 (bagAdd_pos_right hpR) hrcDen1 hbufDen1
          (by framecalc using hm3)
          (fun st2 ex2 m4 hp2 hm4 => by
            dsimp only; rw [ite_eq_left rfl]
            have hba : bagAdd ex2 (bagAdd ex1 roots) = bagAdd (bagAdd ex2 ex1) roots := by
              funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            exact (hOut 0#64 st2 (bagAdd ex2 ex1) m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
              (by framecalc using hm4)).2)
          (fun outE st2 m4 hout0 hp2 _ hm4 => by
            dsimp only; rw [ite_eq_right hout0]
            have hba : bagAdd (bagSingle outE) (bagAdd ex1 roots) =
                bagAdd (bagAdd (bagSingle outE) ex1) roots := by funext q; simp only [bagAdd]; omega
            rw [hba] at hm4
            have h0 := hOut outE st2 (bagAdd (bagSingle outE) ex1) m4
              (hp1.trans (hp2.mono (fun _ h => bagAdd_pos_right h) (fun _ h => h)))
              (by framecalc using hm4)
            rwa [ite_eq_right hout0] at h0)⟩

/-- Modular post-trigger gate + proof-check total-safety obligation for `lk_sf_mode_v_cb`
(parallel to `SfNativeBinRecognizeAndGatesSafe`), isolating `lk_ro_recognize_wp_trigger`,
`lk_sf_check_expr_std3`, `lk_sf_verify_env_pinned`, and `lk_sf_mode_v_check_proof` from
`lkSfModeVRunJit_decode_total_safe`! -/
@[expose] def SfModeVRecognizeAndGatesSafe (L1Mod : Module) (ro : RoState)
    (S_chkPrf : Spec [i64, i64, i64] [i32])
    (rt wctx e blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64)
    (pes : List PinEntryTuple) (mvM : UnivModeVBlob)
    (st : DecodeSt) (roots : Bag) (F : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∀ (Q : Post [i64]),
    (∀ (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd hBag' roots)) ⋆
       lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
         st' hBag' ⋆ F) m' →
      Q (0#64, ()) m') →
    (∀ (kind : BitVec 32) (t1 : BitVec 32) (pN iN sL t5 t6 u8 u9 u10 u11 u12 : BitVec 64)
       (hits misses rej : BitVec 64) (rE pE : LkExpr) (nProg nIn : Nat)
       (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64)
       (mvTc' : LkDecodeTcStateData) (mvEnv' : BitVec 64),
      (kind = 2#32 ∨ kind = 3#32) →
      lkDecodeModel.den st' pN (.nat nProg) → lkDecodeModel.den st' iN (.nat nIn) →
      (kind = 2#32 → lkDecodeModel.den st' roH (.expr rE) ∧ 0 < roots roH) →
      lkDecodeModel.den st' pm (.expr pE) → 0 < roots pm →
      LkDecodePreservesOn st st' roots (fun _ => True) →
      ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM →
      hBag' = mvTc'.bag → sfSafeMvTcInv st' blk mvEnv' mvTc' →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd hBag' roots)) ⋆
       mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind t1 pN iN sL t5 t6 ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits misses rej ⋆
       univPinArrayMem pins pes ⋆ F) m' →
      (∀ (st'' : DecodeSt) (ex'' : Bag) (m'' : Mem 64),
        LkDecodePreservesOn st st'' roots (fun _ => True) →
        (lkDecodeModel.inv rt st'' (bagAdd ex'' (bagAdd hBag' roots)) ⋆
         lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
           st'' hBag' ⋆ F) m'' →
        sfPropOomToWctx wctx 15#32 m'' fun mFin => Q (0#64, ()) mFin) →
      lkCps (lkSfModeVRunJitSpec (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
        (lkDecObjSpec lkDecodeModel) lkDecMkResOkSpec lkDecMkProdSpec)
        (rt, wctx, blk + 296#64, kind, ()) Q m') →
    lkCps lkRoRecognizeWpTriggerSpec (e, rsl, ev, blk + 248#64, ()) (fun (trRc, ()) m1 =>
      if trRc ≠ 0#32 then Q (0#64, ()) m1
      else ∃ (kind : BitVec 32) (Rt1 : Mem 64 → Prop),
        (cell (t := i32) (blk + 248#64) kind ⋆ Rt1) m1 ∧
        if kind ≠ 2#32 ∧ kind ≠ 3#32 then Q (0#64, ()) m1
        else ∃ (resOk1 : BitVec 64) (Rr1 : Mem 64 → Prop),
          (if kind = 2#32 then cell64 (blk + 296#64 + 24#64) resOk1 ⋆ Rr1 else Rr1) m1 ∧
          if kind = 2#32 ∧ resOk1 = 0#64 then Q (0#64, ()) m1
          else lkCps (lkSfModeVCbGatesSpec lkSfCheckExprStd3RealSpec lkSfVerifyEnvPinnedRealSpec
            (lkSfModeVExecSpec S_chkPrf (lkSfModeVRunJitSpec
              (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro) (lkDecObjSpec lkDecodeModel)
              lkDecMkResOkSpec lkDecMkProdSpec)))
            (rt, wctx, blk + 296#64, kind, ()) Q m1) m

/-- **Master Total No-UB Safety of Real Compiled `lk_sf_mode_v_cb` (`0` Mocks):**
in `sfCanonΓplain`, calling compiled `lk_sf_mode_v_cb(rt, wctx, e, blk + 296#64)` over ANY input
ALWAYS terminates safely (`XPost := False`), preserving `lkDecodeModel.inv`, `MultiHeapInv`,
`lkDecodeModeVBlkInv sfSafeMvTcInv`, `sfModeVRootsBag`, and outer frame `F`! -/
theorem lkSfModeVCb_total_safe {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_chkPrf : Spec [i64, i64, i64] [i32]} (hCpM : SpecMono S_chkPrf)
    (hChkPrf : (foldFnEnv ro (sfCoreVmCodeSpec (sfCanonΓL1 L1Mod) ro)
      (sfCanonΓSyncPlain L1Mod L2PlainMod semL2Plain ro)
      [lk_sf_mk_cs_app3, lk_sf_mk_expected_cs_type, lk_sf_mode_v_check_proof]).Has
      "lk_sf_mode_v_check_proof" S_chkPrf)
    {rt wctx e env upEnv blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hExecAddr : ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hMvRoots : SfModeVRootsIn rsl ev roH pm cw cs pes roots)
    (hm : (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆
           lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
             st hBag ⋆ F) m)
    (hEnv : rt ≠ 0#64 → wctx ≠ 0#64 → blk + 296#64 ≠ 0#64 → e ≠ 0#64 →
      ∃ R0, (cell64 wctx env ⋆ (if env = 0#64 then emp else cell64 (env + 48#64) upEnv) ⋆ R0) m)
    (hGates : rt ≠ 0#64 → wctx ≠ 0#64 → blk + 296#64 ≠ 0#64 → e ≠ 0#64 →
      env ≠ 0#64 → upEnv = 0#64 → blk ≠ 0#64 → blk + 216#64 ≠ 0#64 → blk + 248#64 ≠ 0#64 →
      pExec ≠ 0#64 → pm ≠ 0#64 →
      SfModeVRecognizeAndGatesSafe L1Mod ro S_chkPrf rt wctx e blk rsl ev roH pm cw cs pins np
        pCb pExec pes mvM st roots F m)
    (hOut : ∀ (res : BitVec 64) (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd hBag' roots)) ⋆
       lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
         st' hBag' ⋆ F) m' →
      Q (res, ()) m') :
    sfCanonΓplain L1Mod L2PlainMod semL2Plain ro "lk_sf_mode_v_cb"
      [i64, i64, i64, i64] [i64] (rt, wctx, e, blk + 296#64, ()) m Q X := by
  apply sfCanonΓplain_has_mode_v_cb_full deps ro hL1Le hndRt hCpM hChkPrf
  dsimp only [lkSfModeVCbSpec]
  by_cases h0 : rt = 0#64 ∨ wctx = 0#64 ∨ blk + 296#64 = 0#64 ∨ e = 0#64
  · rw [ite_eq_left h0]
    exact hOut 0#64 st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right h0]
  have ⟨hrt0, h01⟩ := not_or.mp h0; have ⟨hw0, h02⟩ := not_or.mp h01
  have ⟨hc0, he0⟩ := not_or.mp h02
  obtain ⟨R0, hmEnv⟩ := hEnv hrt0 hw0 hc0 he0
  refine ⟨env, upEnv, R0, hmEnv, ?_⟩
  by_cases henv : env = 0#64 ∨ upEnv ≠ 0#64
  · rw [ite_eq_left henv]
    exact hOut 0#64 st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right henv]
  have ⟨henv0, hupn⟩ := not_or.mp henv; have hup0 : upEnv = 0#64 := Classical.not_not.mp hupn
  obtain ⟨mInv, mRest, hu, hd, hInv, hRest⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
      st hBag ⋆ (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ F)) m)
  rcases hInv with ⟨hnp1, hnpLe, hpins0, hpesL, _, mvTc, mvEnv, hits0, _, _, hmBlk⟩
  obtain ⟨mTc0, mMid0, huM, hdM, hTcM0, hMidRest0⟩ := sep_iff.mp (by fperm hmBlk :
    (mvTc.mem st blk rt 0#64 mvEnv ⋆
      (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits0 ⋆
        univPinArrayMem pins pes)) mInv)
  obtain ⟨mMd, mPn, huP, hdP,
    ⟨t0, t1, t2, t3, t4, t5, t6, u8, u9, u10, u11, u12, ms0, rj0, hMid0⟩, hPn0⟩ :=
    sep_iff.mp hMidRest0
  have hmUnp : (lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
      roH pm cw cs pExec u8 u9 u10 u11 u12 ⋆
      lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
      lkSfWpTriggerMem (blk + 248#64) t0 t1 t2 t3 t4 t5 t6 ⋆
      lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits0 ms0 rj0 ⋆
      mvTc.mem st blk rt 0#64 mvEnv ⋆ univPinArrayMem pins pes ⋆
      lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ F) m := by
    have h1 := sep_iff.mpr ⟨mInv, mRest, hu, hd,
      sep_iff.mpr ⟨mTc0, mMid0, huM, hdM, hTcM0, sep_iff.mpr ⟨mMd, mPn, huP, hdP, hMid0, hPn0⟩⟩,
      hRest⟩
    framecalc using h1
  refine ⟨blk, blk + 216#64, blk + 248#64, roH, pm, cw, cs, pExec, u8, u9, u10, u11, u12, _,
    by framecalc using hmUnp, ?_⟩
  by_cases hmBad : blk = 0#64 ∨ blk + 216#64 = 0#64 ∨ blk + 248#64 = 0#64 ∨ pExec = 0#64 ∨ pm = 0#64
  · rw [ite_eq_left hmBad]
    exact hOut 0#64 st bagEmpty hBag m (LkDecodePreservesOn.refl _ _ _) (by rwa [bagAdd_empty_left])
  rw [ite_eq_right hmBad]
  have ⟨hblk0, hb1⟩ := not_or.mp hmBad; have ⟨h216, hb2⟩ := not_or.mp hb1
  have ⟨h248, hb3⟩ := not_or.mp hb2; have ⟨hpEx0, hpm0⟩ := not_or.mp hb3
  refine ⟨rsl, ev, _, by unfold lkSfHookCfgMem at hmUnp; framecalc using hmUnp, ?_⟩
  have hGt := hGates hrt0 hw0 hc0 he0 henv0 hup0 hblk0 h216 h248 hpEx0 hpm0
  dsimp only [SfModeVRecognizeAndGatesSafe] at hGt
  refine hGt Q (fun st' ex' hBag' m' hp' hm' => hOut 0#64 st' ex' hBag' m' hp' hm')
    fun kind t1' pN iN sL t5' t6' u8' u9' u10' u11' u12' hits' ms' rj' rE pE nProg nIn
        st' ex' hBag' m' mvTc' mvEnv' _ hPden' hIden' hrHDen' hpDen' hpR' hp' hDen' hBagEq'
        hMvSafe' hm' hOomW => ?_
  have hRepack : ∀ (st'' : DecodeSt) (mX : Mem 64) (R_out : Mem 64 → Prop),
      LkDecodePreservesOn st' st'' (bagAdd ex' (bagAdd hBag' roots)) (fun _ => True) →
      (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
       lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       lkSfWpTriggerMem (blk + 248#64) kind t1' pN iN sL t5' t6' ⋆
       lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
         roH pm cw cs pExec 0#64 0#64 u10' u11' u12' ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits' ms' rj' ⋆
       univPinArrayMem pins pes ⋆ R_out) mX →
      (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
        st'' hBag' ⋆ R_out) mX := by
    intro st'' mX R_out hp'' hmX
    have hMidX : (lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits' ⋆
        (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ univPinArrayMem pins pes ⋆ R_out)) mX :=
      sep_mono (P := lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
        lkSfWpTriggerMem (blk + 248#64) kind t1' pN iN sL t5' t6' ⋆
        lkSfModeVCtxMem (blk + 296#64) blk (blk + 216#64) (blk + 248#64)
          roH pm cw cs pExec 0#64 0#64 u10' u11' u12' ⋆
        lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits' ms' rj')
        (fun _ h => ⟨kind, t1', pN, iN, sL, t5', t6', 0#64, 0#64, u10', u11', u12', ms', rj', h⟩)
        (by framecalc using hmX)
    have hBlk' : (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
        pes mvM st' hBag' ⋆ R_out) mX :=
      sep_mono (P := mvTc'.mem st' blk rt 0#64 mvEnv' ⋆
        lkDecodeModeVBlkMidMem blk rsl ev roH pm cw cs pins np pCb pExec hits' ⋆
        univPinArrayMem pins pes)
        (fun _ h => ⟨hnp1, hnpLe, hpins0, hpesL, hDen', mvTc', mvEnv', hits', hBagEq', hMvSafe', h⟩)
        (by framecalc using hMidX)
    exact sep_mono (fun mH hH => lkDecodeModeVBlkInv_safe_local hblk0 hMvRoots hH
      (hp''.mono (fun _ h => bagAdd_pos_right h) (fun _ _ => trivial))) hBlk'
  have hmJit : (lkDecodeModel.inv rt st' (bagAdd ex' (bagAdd hBag' roots)) ⋆
      cell64 (blk + 296#64 + 16#64) (blk + 248#64) ⋆ cell64 (blk + 296#64 + 24#64) roH ⋆
      cell64 (blk + 296#64 + 32#64) pm ⋆ cell64 (blk + 296#64 + 56#64) pExec ⋆
      cell64 (blk + 296#64 + 64#64) u8' ⋆ cell64 (blk + 296#64 + 72#64) u9' ⋆
      cell64 (blk + 248#64 + 8#64) pN ⋆ cell64 (blk + 248#64 + 16#64) iN ⋆
      cell64 (blk + 248#64 + 24#64) sL ⋆
      (mvTc'.mem st' blk rt 0#64 mvEnv' ⋆ lkSfHookCfgMem (blk + 216#64) rsl ev pins np ⋆
       cell (t := i32) (blk + 248#64) kind ⋆ cell (t := i32) (blk + 248#64 + 4#64) t1' ⋆
       cell64 (blk + 248#64 + 32#64) t5' ⋆ cell64 (blk + 248#64 + 40#64) t6' ⋆
       cell64 (blk + 296#64) blk ⋆ cell64 (blk + 296#64 + 8#64) (blk + 216#64) ⋆
       cell64 (blk + 296#64 + 40#64) cw ⋆ cell64 (blk + 296#64 + 48#64) cs ⋆
       cell64 (blk + 296#64 + 80#64) u10' ⋆ cell64 (blk + 296#64 + 88#64) u11' ⋆
       cell64 (blk + 296#64 + 96#64) u12' ⋆
       lkAccelHooksMem (blk + 400#64) pCb (blk + 296#64) 0#32 1#32 hits' ms' rj' ⋆
       univPinArrayMem pins pes ⋆ F)) m' := by
    unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm'; framecalc using hm'
  refine lkSfModeVRunJit_decode_total_safe hL1Le hndRt hExecAddr hPden' hIden'
    (fun hk2 => let ⟨h1, h2⟩ := hrHDen' hk2; ⟨h1, bagAdd_pos_right (bagAdd_pos_right h2)⟩)
    hpDen' (bagAdd_pos_right (bagAdd_pos_right hpR')) hmJit
    fun res st'' ex'' m'' hp'' hm'' => ?_
  have hmBlk'' : (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
      pes mvM st'' hBag' ⋆
      (lkDecodeModel.inv rt st'' (bagAdd ex'' (bagAdd ex' (bagAdd hBag' roots))) ⋆ F)) m'' := by
    refine hRepack st'' m'' _ hp'' ?_
    unfold lkSfModeVCtxMem lkSfWpTriggerMem; framecalc using hm''
  have hba : bagAdd ex'' (bagAdd ex' (bagAdd hBag' roots)) =
      bagAdd (bagAdd ex'' ex') (bagAdd hBag' roots) := by funext q; simp only [bagAdd]; omega
  rw [hba] at hmBlk''
  have hpTot : LkDecodePreservesOn st st'' roots (fun _ => True) :=
    hp'.trans (hp''.mono (fun _ h => bagAdd_pos_right (bagAdd_pos_right h)) (fun _ _ => trivial))
  by_cases hres0 : res = 0#64
  · rw [ite_eq_left hres0]
    exact ⟨hOut 0#64 st'' (bagAdd ex'' ex') hBag' m'' hpTot (by framecalc using hmBlk''),
      hOomW st'' (bagAdd ex'' ex') m'' hpTot (by framecalc using hmBlk'')⟩
  · rw [ite_eq_right hres0]
    exact hOut res st'' (bagAdd ex'' ex') hBag' m'' hpTot (by framecalc using hmBlk'')

/-! ## 4. Unified `lk_tc_accel_dispatch` & `SfDeclStepTotalSafe` Mode-V Bridge + Arena Capstones -/

/-- **Unified Mode-V Callback Total-Safety Contract (`SfModeVAccelCbTotalSafe`):**
abstracts the exact total-safety contract needed by `lk_tc_accel_dispatch` (`inHook = 1#32` held
read-only during the callback!), satisfied by BOTH `lk_sf_mode_v_cb` (`lkSfModeVCb_total_safe`) AND
`lk_sf_native_bin_cb` (`lkSfNativeBinCb_{total,kissat,multi5}_total_safe`)! -/
@[expose] def SfModeVAccelCbTotalSafe (Ψ : CodeSpecEnv) (rt cb cbCtx : BitVec 64)
    (HookBodyInv : DecodeSt → Bag → Mem 64 → Prop) : Prop :=
  ∀ (wctx e : BitVec 64) (st : DecodeSt) (roots hBag : Bag) (F_cb : Mem 64 → Prop) (m : Mem 64)
    (Q : Post [i64]),
    (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ HookBodyInv st hBag ⋆ F_cb) m →
    (∀ (rawR : BitVec 64) (st' : DecodeSt) (ex' hBag' : Bag) (m' : Mem 64),
      LkDecodePreservesOn st st' roots (fun _ => True) →
      (rawR = 0#64 ∨ ∃ outE : LkExpr, lkDecodeModel.den st' rawR (.expr outE) ∧
        isTaggedScalar rawR = false) →
      (lkDecodeModel.inv rt st'
          (bagAdd ex' (bagAdd (if rawR = 0#64 then bagEmpty else bagSingle rawR)
            (bagAdd hBag' roots))) ⋆ HookBodyInv st' hBag' ⋆ F_cb) m' →
      Q (rawR, ()) m') →
    Ψ cb [i64, i64, i64, i64] [i64] (rt, wctx, e, cbCtx, ()) m Q (fun _ _ _ _ => False)

/-- **Mode-V `lk_tc_accel_dispatch` Total-Safety Bridge (`lkTcAccelDispatch_modeV_total_safe`):**
discharges `TypeChecker.LiveAccelWp.lkTcAccelDispatchSpec Ψ` for BOTH Plain (`hooks = 0#64`) AND
Mode-V (`hooks ≠ 0#64` with disabled/re-entrant fast-path, scalar/non-App/non-ground rejection, or
live `c0_mheap_malloc(96)` → `lk_cpp0_try_reduce_accel_gated` → `c0_mheap_free` preserving
`inHook = 0#32`, `lkDecodeModel.inv`, and `HookBodyInv`)! -/
theorem lkTcAccelDispatch_modeV_total_safe {Ψ : CodeSpecEnv}
    {tc e stPtr rt hooks cb cbCtx : BitVec 64} {inHook wpMode : BitVec 32}
    {hits misses rej : BitVec 64}
    {HookBodyInv : DecodeSt → Bag → Mem 64 → Prop}
    {st : DecodeSt} {roots hBag : Bag} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hm : (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ cell64 (tc + 104#64) hooks ⋆
           (if hooks = 0#64 then emp
            else lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
                 HookBodyInv st hBag) ⋆ F) m)
    (hFast : (hooks = 0#64 ∨ cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32 ∨
              e = 0#64 ∨ isTaggedScalar e = true) →
      ∀ (rej' : BitVec 64) (m' : Mem 64),
        (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ cell64 (tc + 104#64) hooks ⋆
         (if hooks = 0#64 then emp
          else lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej' ⋆
               HookBodyInv st hBag) ⋆ F) m' →
        Q (0#64, ()) m')
    (hLive : hooks ≠ 0#64 → cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
      e ≠ 0#64 → isTaggedScalar e = false →
      ∃ (eHdr : LeanObjHdr) (Re : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e eHdr ⋆ Re) m ∧
        (eHdr.tag ≠ 5#8 → ∀ m',
          (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ cell64 (tc + 104#64) hooks ⋆
           lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆
           HookBodyInv st hBag ⋆ F) m' → Q (0#64, ()) m') ∧
        (eHdr.tag = 5#8 → ∃ eData, lkExprObjDataAt e eHdr eData m ∧
          (lkDataIsGround eData = false → ∀ m',
            (lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ cell64 (tc + 104#64) hooks ⋆
             lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses (rej + 1#64) ⋆
             HookBodyInv st hBag ⋆ F) m' → Q (0#64, ()) m') ∧
          (lkDataIsGround eData = true →
            ∃ Rst, (cell64 tc stPtr ⋆ cell64 stPtr rt ⋆ Rst) m ∧
            c0MheapMallocSpec (rt, 96#64, ()) m
              (fun (raw, ()) m1 =>
                if raw = 0#64 then
                  lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) m1
                    (fun () m2 => Q (0#64, ()) m2) (fun _ _ _ _ => False)
                else
                  ∃ (envP fuel0 : BitVec 64) (R1 : Mem 64 → Prop),
                    (if envP = 0#64 then
                      (cell64 tc stPtr ⋆ cell64 (stPtr + 16#64) 0#64 ⋆
                        cell64 (tc + 64#64) fuel0 ⋆ region raw 96 ⋆ R1) m1 ∧
                      ∀ m2, (cell64 tc stPtr ⋆ cell64 (stPtr + 16#64) 0#64 ⋆
                        cell64 (tc + 64#64) fuel0 ⋆
                        TypeChecker.LiveAccelWp.lkWhnfCtxMem raw 0#64 0#64 0#64 0#64 0#64 0#64 0#64
                          fuel0 0#32 0#32 1#32 1#32 0#64 0#64 ⋆ R1) m2 →
                        lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                          (fun (r, ()) m3 =>
                            ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                              (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                              (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                              (cell64 (tc + 64#64) fuelOld ⋆
                                TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC dcL
                                  fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                              ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                                c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
                                  if werr ≠ 0#32 then
                                    let ec := lkWhnfErrToTcErr werr
                                    if r ≠ 0#64 then
                                      lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                                        lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                          (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
                                        (fun _ _ _ _ => False)
                                    else
                                      lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                        (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
                                  else Q (r, ()) m5) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                    else
                      ∃ envVer,
                        (cell64 tc stPtr ⋆ cell64 (stPtr + 16#64) envP ⋆
                          cell64 (tc + 64#64) fuel0 ⋆ cell64 (envP + 40#64) envVer ⋆
                          region raw 96 ⋆ R1) m1 ∧
                        ∀ m2, (cell64 tc stPtr ⋆ cell64 (stPtr + 16#64) envP ⋆
                          cell64 (tc + 64#64) fuel0 ⋆ cell64 (envP + 40#64) envVer ⋆
                          TypeChecker.LiveAccelWp.lkWhnfCtxMem raw envP 0#64 0#64 0#64 0#64 0#64
                            0#64 fuel0 0#32 0#32 1#32 1#32 envP envVer ⋆ R1) m2 →
                          lkCpp0TryReduceAccelGatedSpec Ψ (rt, raw, hooks, e, 1#32, ()) m2
                            (fun (r, ()) m3 =>
                              ∃ (fuelOld fuelNew : BitVec 64) (werr : BitVec 32)
                                (e' wcE wcC wcL dcE dcC dcL cenv' cver' : BitVec 64)
                                (uc' pi' cpi' : BitVec 32) (R3 : Mem 64 → Prop),
                                (cell64 (tc + 64#64) fuelOld ⋆
                                  TypeChecker.LiveAccelWp.lkWhnfCtxMem raw e' wcE wcC wcL dcE dcC
                                    dcL fuelNew werr uc' pi' cpi' cenv' cver' ⋆ R3) m3 ∧
                                ∀ m4, (cell64 (tc + 64#64) fuelNew ⋆ region raw 96 ⋆ R3) m4 →
                                  c0MheapFreeSpec (rt, raw, ()) m4 (fun () m5 =>
                                    if werr ≠ 0#32 then
                                      let ec := lkWhnfErrToTcErr werr
                                      if r ≠ 0#64 then
                                        lkDecCoreSpec (rt, r, ()) m5 (fun _ m6 =>
                                          lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m6
                                            (fun () m7 => Q (0#64, ()) m7) (fun _ _ _ _ => False))
                                          (fun _ _ _ _ => False)
                                      else
                                        lkTcSetErrSpec (tc, ec, 0#64, 0#64, 0#64, ()) m5
                                          (fun () m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False)
                                    else Q (r, ()) m5) (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))) (fun _ _ _ _ => False)))) :
    lkCps (lkTcAccelDispatchSpec Ψ) (tc, e, ()) Q m := by
  refine ⟨hooks, _, by framecalc using hm, ?_⟩
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0]; exact hFast (Or.inl hh0) rej m hm
  rw [ite_eq_right hh0]; rw [ite_eq_right hh0] at hm
  refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej,
    lkDecodeModel.inv rt st (bagAdd hBag roots) ⋆ cell64 (tc + 104#64) hooks ⋆
      HookBodyInv st hBag ⋆ F,
    by framecalc using hm, ?_⟩
  by_cases hdis : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
  · rw [ite_eq_left hdis]
    have hf : hooks = 0#64 ∨ cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32 ∨
        e = 0#64 ∨ isTaggedScalar e = true := by
      rcases hdis with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    exact hFast hf rej m (by rw [ite_eq_right hh0]; exact hm)
  rw [ite_eq_right hdis]
  by_cases hebad : e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hebad]; intro m' hm'
    have hf : hooks = 0#64 ∨ cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32 ∨
        e = 0#64 ∨ isTaggedScalar e = true := by
      rcases hebad with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    exact hFast hf (rej + 1#64) m' (by rw [ite_eq_right hh0]; framecalc using hm')
  rw [ite_eq_right hebad]
  have ⟨hcb0, hd1⟩ := not_or.mp hdis; have ⟨hwp0, hih⟩ := not_or.mp hd1
  have hih0 : inHook = 0#32 := Classical.not_not.mp hih
  have ⟨he0, hsc⟩ := not_or.mp hebad
  have hscF : isTaggedScalar e = false := Bool.eq_false_iff.mpr hsc
  obtain ⟨eHdr, Re, hmE, hNotApp, hApp⟩ := hLive hh0 hcb0 hwp0 hih0 he0 hscF
  refine ⟨eHdr, Re, hmE, ?_⟩
  by_cases htag : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag]; intro m' hm'; exact hNotApp htag m' (by framecalc using hm')
  rw [ite_eq_right htag]
  have htag5 : eHdr.tag = 5#8 := Classical.not_not.mp htag
  obtain ⟨eData, hData, hNotGnd, hGnd⟩ := hApp htag5
  refine ⟨eData, hData, ?_⟩
  by_cases hgnd : lkDataIsGround eData = false
  · rw [ite_eq_left hgnd]; intro m' hm'; exact hNotGnd hgnd m' (by framecalc using hm')
  rw [ite_eq_right hgnd]
  have hgndT : lkDataIsGround eData = true := by
    cases h : lkDataIsGround eData
    · exact absurd h hgnd
    · rfl
  obtain ⟨Rst, hmSt, hMal⟩ := hGnd hgndT
  exact ⟨stPtr, rt, Rst, hmSt, hMal⟩

/-- **Plain → Mode-V `SfDeclStepTotalSafe` Bridge (`sfDeclStepTotalSafe_modeV_of_plain_and_hook`):**
lifts Plain-mode `SfDeclStepTotalSafe` (`sfPlainHookInv`) + Mode-V hook-step safety (which
preserves `lkDecodeModeVBlkInv sfSafeMvTcInv`, `sfModeVRootsBag`, and `(fun q => q = blk ∨ q =
pins)`) into literal Mode-V `SfDeclStepTotalSafe`! In particular, whenever `S_declModeV` frames or
dispatches to Mode-V callbacks preserving `lkDecodeModeVBlkInv sfSafeMvTcInv`, this immediately
inhabits `hSafeMvIn` / `hSafeMvOut` of `UnivPolicyEnforceWpArena`! -/
theorem sfDeclStepTotalSafe_modeV_of_plain_and_hook
    {S_declPlain S_declModeV : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {DeclPre : LkDecl → Prop}
    {rt blk rsl ev roH pm cw cs pins np pCb pExec : BitVec 64}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    (hBlk0 : blk ≠ 0#64) (hPlainM : SpecMono S_declPlain)
    (hPlain : SfDeclStepTotalSafe S_declPlain DeclPre sfSafeEnvInv sfSafeMvTcInv bagEmpty
      rt 0#64 sfPlainHookInv (fun _ => False))
    (hLiftStep : ∀ (envRaw stRaw declPtr : BitVec 64) (d : LkDecl) (st : DecodeSt)
      (restRoots hBag : Bag) (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
      (F_frame : Mem 64 → Prop) (m : Mem 64) (K : Post [i32]),
      rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 → SfSupportedDecl d → DeclPre d →
      sfSafeEnvInv st envRaw envData → sfSafeMvTcInv st stRaw envRaw tcData →
      SfModeVRootsIn rsl ev roH pm cw cs pes restRoots →
      lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
      (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
        lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM
          st hBag ⋆ F_frame) m →
      lkCps S_declPlain (rt, 0#64, stRaw, declPtr, 1#32, 0#64, ()) K m →
      lkCps S_declModeV (rt, 0#64, stRaw, declPtr, 1#32, blk + 400#64, ()) K m) :
    SfDeclStepTotalSafe S_declModeV DeclPre sfSafeEnvInv sfSafeMvTcInv
      (sfModeVRootsBag rsl ev roH pm cw cs pes) rt (blk + 400#64)
      (lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec pes mvM)
      (fun q => q = blk ∨ q = pins) := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrt0 henv0 hst0 hSup hPre hEnv0 hTc0 hNeed hDen hRoot hm
  refine hLiftStep envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m _
    hrt0 henv0 hst0 hSup hPre hEnv0 hTc0 hNeed hDen hRoot hm ?_
  let HookM := lkDecodeModeVBlkInv sfSafeMvTcInv rt blk rsl ev roH pm cw cs pins np pCb pExec
    pes mvM
  obtain ⟨mH, mRest, huH, hdH, hHk0, hRest0⟩ := sep_iff.mp (by fperm hm :
    (HookM st hBag ⋆ (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame)) m)
  have hmPl : (lkDecodeModel.inv rt st
      (bagAdd envData.bag (bagAdd tcData.bag (bagAdd bagEmpty (bagAdd hBag restRoots)))) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      sfPlainHookInv st bagEmpty ⋆ (Eq mH ⋆ F_frame)) m := by
    rw [bagAdd_empty_left]
    have h0 := sep_iff.mpr ⟨mH, mRest, huH, hdH, rfl, hRest0⟩
    have h1 : (sfPlainHookInv st bagEmpty ⋆ (lkDecodeModel.inv rt st
        (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
        envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ Eq mH ⋆ F_frame)) m := by
      have he : sfPlainHookInv st bagEmpty = emp := by
        funext mx; apply propext; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      rw [he, emp_sep]; framecalc using h0
    framecalc using h1
  have hPl := hPlain envRaw stRaw declPtr d st (bagAdd hBag restRoots) bagEmpty envData tcData
    (Eq mH ⋆ F_frame) m hrt0 henv0 hst0 hSup hPre hEnv0 hTc0
    (fun _ h => by simp [bagEmpty] at h) hDen (bagAdd_pos_right hRoot) hmPl
  refine lkCps_mono hPlainM hPl fun ⟨rc, ⟨⟩⟩ m' h' => ?_
  rcases h' with ⟨st', ex', hb', envData', tcData', hp', hEnv', hTc', hm'⟩
  obtain ⟨mH', mR', hu', hd', ⟨rhb, hemp⟩, hRest'⟩ := sep_iff.mp (by fperm hm' :
    (sfPlainHookInv st' hb' ⋆ (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag
          (bagAdd hb' (bagAdd hBag restRoots))))) ⋆
      envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ (Eq mH ⋆ F_frame))) m')
  subst rhb
  have hm1' : (lkDecodeModel.inv rt st'
      (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag restRoots)))) ⋆
      envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ Eq mH ⋆ F_frame) m' := by
    have hE : (emp ⋆ (lkDecodeModel.inv rt st'
        (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag
          (bagAdd bagEmpty (bagAdd hBag restRoots))))) ⋆
        envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆ (Eq mH ⋆ F_frame))) m' :=
      sep_iff.mpr ⟨mH', mR', hu', hd', hemp, hRest'⟩
    rw [emp_sep, bagAdd_empty_left] at hE; framecalc using hE
  have hSubH : ∀ q, q ∈ mH → ∀ mF, (Eq mH ⋆ F_frame) mF → q ∈ mF := fun q hq mF hmF =>
    sep_mem_of_left hmF fun _ heq => heq ▸ hq
  have hHk' : HookM st' hBag mH :=
    lkDecodeModeVBlkInv_safe_local hBlk0 hNeed hHk0
      (hp'.mono (fun _ h => h) fun q hq => Or.inr (Or.inr (Or.inr (hSubH q hq))))
  have hmOut : (lkDecodeModel.inv rt st'
      (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag (bagAdd hBag restRoots)))) ⋆
      envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
      HookM st' hBag ⋆ F_frame) m' := by
    have h0 := sep_mono (P := Eq mH) (fun _ heq => heq ▸ hHk') (by fperm hm1' : (Eq mH ⋆ _) m')
    framecalc using h0
  refine ⟨st', ex', hBag, envData', tcData', ?_, hEnv', hTc', hmOut⟩
  refine hp'.mono (fun _ h => bagAdd_pos_right h) fun q hq => ?_
  rcases hq with rfl | rfl | hqH | hqF
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (hSubH q (lkDecodeModeVBlkInv_mem_base hHk0 hqH))))
  · exact Or.inr (Or.inr (Or.inr fun mF hmF =>
      sep_mem_of_left (by fperm hmF : (F_frame ⋆ Eq mH) mF) fun _ hF => hqF _ hF))

/-- **Concrete-Invariant Universal Mode-V Arena Capstone (`sfUnivModeVArenaDomChecked`):**
eliminates ALL `EnvInv`, `TcInv`, `MvTcInv`, `hEnvInit`, `hTcInit`, `hMvTcInit`, and `hMvTcLoc`
parameters from `lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked` by
plugging in our concrete `sfSafeEnvInv` & `sfSafeMvTcInv`! -/
theorem lk_sf_check_arena_native_modeV_hbody_safeInv_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_total_domChecked deps api hL2Sub modeV ro
    hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hStep
    sfSafeEnvInv_empty sfSafeTcInv_init (fun _ => sfSafeMvTcInv_init)
    (fun _ blk hblk => sfSafeMvTcInv_mvLocal (scrBufs[0]!).1 blk hblk)
    hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

/-- **Concrete-Invariant Pass-2 NativeBin (`sfCanonΓWithNb`) Mode-V Arena Capstone!** -/
theorem lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked
    {CanonAxOk : LkAxiomVal → Prop} {L1Mod L2PlainMod L2Mod : Module}
    {semL2Plain semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (ro : RoState)
    (bins : List VerifiedNativeBin)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 true ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {ins : NativeInputs} {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hDom : sfUnivModeVArenaDomChecked ins = true) (hin : ArenaMatchesInputs inBufs ins)
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep CanonAxOk sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafePlainOut : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins))
    (hSafeMvOut : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure ins[1]! = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declOut (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB CanonAxOk ins ⟨rets.1, outs⟩)
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_withNb_total_domChecked deps api hL2Sub ro
    bins hL1Le hndRt hfl hsc hInM hOutM hDeclOut hDom hin hscr hnwi hCb hEx hm hStep
    sfSafeEnvInv_empty sfSafeTcInv_init (fun _ => sfSafeMvTcInv_init)
    (fun _ blk hblk => sfSafeMvTcInv_mvLocal (scrBufs[0]!).1 blk hblk)
    hSafePlainIn hSafePlainOut hSafeMvIn hSafeMvOut

/-- **Concrete-Invariant `#[bs_kissat, mv_kissat]` Zero-Hyp Mode-V Arena Capstone!**
Discharges domain, 19-rule step-indexed policy, `lkTcStateDestroyExtSpec`, `filePtr = 0#64`,
AND concrete `sfSafeEnvInv`/`sfSafeMvTcInv` (`0` invariant-init/locality hyps!) simultaneously! -/
theorem lk_sf_check_arena_native_modeV_hbody_safeInv_kissat_zeroHyp
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hfl : minFloor ≤ maxB) (hsc : stepCost ≤ maxB) {pCb pExec : BitVec 64}
    {S_declIn S_declOut : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hInM : SpecMono S_declIn) (hOutM : SpecMono S_declOut)
    (hDeclOut : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks" S_declOut)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)} {m0 : Mem 64}
    (hin : ArenaMatchesInputs inBufs #[bs_kissat, mv_kissat])
    (hscr : ArenaMatchesScratch scrBufs (lkSfArenaAbiModeV sfSlabLen).scratch)
    (hnwi : ArenaNoWrap inBufs)
    (hCb : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_mode_v_cb" = some pCb)
    (hEx : (inBufs[1]!).1 ≠ 0#64 → ro.codeAddr "lk_sf_corevm_exec_cb" = some pExec)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m0)
    (hStep : ∀ (slabPtr hooks envRaw stRaw declsPtr : BitVec 64),
      SfLoopStepSoundCastBStep LkAxiomIsCanonStd3 sfTcStateInitMem (sfScratchPad 216#64 stRaw)
        (SfScratchOwned (sfScratchOwn slabPtr) [(216#64, stRaw)]) S_declIn S_declOut
        slabPtr 0#64 stRaw envRaw declsPtr hooks)
    (hSafePlainIn : (inBufs[1]!).1 = 0#64 →
      SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv bagEmpty
        (scrBufs[0]!).1 0#64 sfPlainHookInv (fun _ => False))
    (hSafeMvIn : (inBufs[1]!).1 ≠ 0#64 →
      ∀ (blk rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (mvM : UnivModeVBlob),
        blk ≠ 0#64 → univDecodeModeVBlobPure mv_kissat = some mvM →
        1 ≤ np.toNat → np.toNat ≤ 256 → pins ≠ 0#64 → pes.length = np.toNat →
        SfDeclStepTotalSafe S_declIn (fun _ => True) sfSafeEnvInv sfSafeMvTcInv
          (sfModeVRootsBag rsl ev roH pm cw cs pes) (scrBufs[0]!).1 (blk + 400#64)
          (lkDecodeModeVBlkInv sfSafeMvTcInv (scrBufs[0]!).1 blk rsl ev roH pm cw cs pins np
            pCb pExec pes mvM)
          (fun q => q = blk ∨ q = pins)) :
    Func.wpRoInd ro (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
      (sfAdCodeSpec (sfCanonΓplain L1Mod L2PlainMod semL2Plain)
        (sfCanonΓ L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV) ro)
      lk_sf_check_arena_native.body
      (nativeArgs inBufs scrBufs (lkSfArenaAbiModeV sfSlabLen).args.toList) m0
      (fun rets m' =>
        ∃ outs : NativeOutputs,
          ArenaReadsOuts m' scrBufs (lkSfArenaAbiModeV sfSlabLen).outs outs ∧
          sfUnivStepNativePostCastB LkAxiomIsCanonStd3 #[bs_kissat, mv_kissat] ⟨rets.1, outs⟩ ∧
          (rets.1 = 0#64 → SfBytesSoundCastB8 bs_kissat))
      (fun _ _ _ _ => False) :=
  lk_sf_check_arena_native_modeV_hbody_castB_stepPolicy_kissat_total_zeroHyp deps api hL2Sub
    modeV ro hL1Le hndRt hfl hsc hInM hOutM hDeclOut hin hscr hnwi hCb hEx hm hStep
    sfSafeEnvInv_empty sfSafeTcInv_init (fun _ => sfSafeMvTcInv_init)
    (fun _ blk hblk => sfSafeMvTcInv_mvLocal (scrBufs[0]!).1 blk hblk)
    hSafePlainIn hSafeMvIn

end

/-! ## 5. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkSfCoreVmExecCb_execTail_total_safe
#assert_std3 lkSfCoreVmExecCb_total_safe
#assert_std3 lkSfModeVRunJitSpec_mono
#assert_std3 lkSfModeVExecSpec_mono
#assert_std3 lkSfModeVCbGatesSpec_mono
#assert_std3 sfCanonΓplain_has_mode_v_cb_full
#assert_std3 lkDecMkProd_decode_total_safe
#assert_std3 lkDecMkResOk_decode_total_safe
#assert_std3 lkSfModeVRunJit_decode_total_safe
#assert_std3 SfModeVRecognizeAndGatesSafe
#assert_std3 lkSfModeVCb_total_safe
#assert_std3 SfModeVAccelCbTotalSafe
#assert_std3 lkTcAccelDispatch_modeV_total_safe
#assert_std3 sfDeclStepTotalSafe_modeV_of_plain_and_hook
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeInv_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeInv_withNb_domChecked
#assert_std3 lk_sf_check_arena_native_modeV_hbody_safeInv_kissat_zeroHyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeAll
