/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# `lkDecodeModel` Heap-Transition Primitives & Read-Only Views (`UnivDecodeBridgeWpOps`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) operational transitions and read-only
view extractors over `UnivDecodeBridgeWpBase.lkDecodeModel`:
- `c0_mheap_malloc`, `c0_mheap_free`, `lk_inc`,
- unified fresh-object insertion (`lkDecodeInv_insert_fresh`, `lkDecodeInv_alloc_ctor`),
- `lk_alloc_string`, `lk_nat_from_u64`, `lk_alloc_mpz_limbs`, `lk_rh_mk_regular`,
- linear in-place finishers (`lkDecodeInv_induct_val_finish_live`,
  `lkDecodeInv_ctor_val_set_unsafe_live`),
- read-only views (`lkNameHashAt`, `lkStringMemAt`, `lkNameNumHashPartAt`, `lkLevelDataAt`,
  `lkLevelListMemAt`, `lkExprObjDataAt`, `lkNatModU64At`, `lkNatHashAt`, `lkLitHashAt`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivDecodeBridgeWpOps leaked arch imports: {arch.toList}"

public section
/-! ## 3. `MultiHeapInv` Capacity Bound & Core Heap-Transition Primitives -/

private theorem allocHeapInv_live_lt_pow64 {h base : BitVec 64} {cap : Nat} {live : AllocMap}
    {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : AllocHeapInv h base cap live m) (hl : live p = some c) : c < 2 ^ 64 := by
  rcases hm with ⟨st, hwf, rfl, _⟩; unfold HeapState.liveAt at hl
  split at hl
  · dsimp only at hl; split at hl
    · rename_i pm hpm
      have hbwf := hwf.1.2.1.1 _ (List.getElem?_eq_some_iff.mp hpm).1
      rw [show st.pages.getD ((p.toNat - st.dataBase.toNat) >>> pageShift) default = pm by
        rw [List.getD_eq_getElem?_getD, hpm]; rfl] at hbwf
      split at hl
      · simp only [Option.some.injEq] at hl
        have hrp := pm.run_pages.isLt
        unfold pageSize at hl; omega
      · split at hl
        · rename_i hsl; split at hl
          · simp only [Option.some.injEq] at hl; rw [← hl]
            have hsc : pm.sc_or_ord.toNat < 23 := (hbwf.2.2.2 hsl).1
            have hle : slabStride pm.sc_or_ord.toNat ≤ 2048 :=
              (by decide : ∀ k : Fin 23, slabStride k.val ≤ 2048) ⟨pm.sc_or_ord.toNat, hsc⟩
            omega
          · nomatch hl
        · nomatch hl
    · nomatch hl
  · nomatch hl

private theorem regionsMem_multiLive_lt_pow64 :
    ∀ {regs : List RegionEntry} {m : Mem 64} {p : BitVec 64} {c : Nat},
      regionsMem regs m → multiLive regs p = some c → c < 2 ^ 64
  | [], _, _, _, _, hl => by simp [multiLive, AllocMap.empty] at hl
  | r :: rs, _, p, c, hm, hl => by
    rcases sep_iff.mp hm with ⟨_, _, _, _, hm1, hm2⟩; simp only [multiLive] at hl
    cases hr : r.live p with
    | some c' =>
      rw [hr] at hl; simp only [Option.some.injEq] at hl; subst hl
      exact allocHeapInv_live_lt_pow64 hm1 hr
    | none =>
      rw [hr] at hl
      exact regionsMem_multiLive_lt_pow64 hm2 hl

theorem multiHeapInv_live_lt_pow64 {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv rt regs live m) (hl : live p = some c) : c < 2 ^ 64 := by
  rcases hm with ⟨st, _, rfl, rfl, hmem⟩; unfold mheapMem at hmem
  rcases sep_iff.mp (by framecalc using hmem : (regionsMem st.regs ⋆
      (cell64 rt (BitVec.ofNat 64 st.regs.length) ⋆ cell64 (rt + 8#64) (BitVec.ofNat 64 st.active) ⋆
       array64 (rt + 16#64) st.heaps ⋆ array64 (rt + 528#64) st.bases ⋆
       array64 (rt + 1040#64) st.ends)) m) with ⟨_, _, _, _, hm1, _⟩
  exact regionsMem_multiLive_lt_pow64 hm1 hl

/-- Helper: `addrs.length + 1 < 2 ^ 64` for any `LkDecodeZoneData` (since `0`, `1` are absent). -/
theorem lkDecodeZoneData_addrs_lt {rt : BitVec 64} {H Hq : LkHeapMap} {Q : List (BitVec 64)}
    {raw : RawMap} {extraObjs : Nat} {popLive : AllocMap}
    (w : LkDecodeZoneData rt H Hq Q raw extraObjs popLive) :
    w.addrs.length + 1 < 2 ^ 64 := by
  have hmap_nd : (w.addrs.map BitVec.toNat).Nodup :=
    nodup_map_inj (fun _ _ h => BitVec.eq_of_toNat_eq h) w.nd
  have h0_not : 0 ∉ w.addrs.map BitVec.toNat := fun hmem => by
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
    obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
    exact (w.objWf q oq (Or.inl hHq)).1 (BitVec.eq_of_toNat_eq heq)
  have h1_not : 1 ∉ w.addrs.map BitVec.toNat := fun hmem => by
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
    obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
    have hsc := (w.objWf q oq (Or.inl hHq)).2.1
    rw [BitVec.eq_of_toNat_eq (show q.toNat = (1#64 : BitVec 64).toNat from heq)] at hsc
    exact absurd hsc (by decide)
  have hnd2 : (0 :: 1 :: w.addrs.map BitVec.toNat).Nodup :=
    List.nodup_cons.mpr ⟨by simp [h0_not], List.nodup_cons.mpr ⟨h1_not, hmap_nd⟩⟩
  have hle2 := nodup_lt_len (2 ^ 64) (0 :: 1 :: w.addrs.map BitVec.toNat) hnd2 (fun x hx => by
    simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨q, _, rfl⟩
    · decide
    · decide
    · exact q.isLt)
  simp at hle2; omega

theorem lkDecodeInv_mheap_malloc {rt sz : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : mheapMallocObjSpec lkDecodeModel (rt, sz, ()) m Q X) :
    c0MheapMallocSpec (rt, sz, ()) m Q X := by
  rcases hspec with ⟨hpos, ⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  have hmAll : (w.mem ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, rfl⟩
  dsimp only [c0MheapMallocSpec, LkDecodeZoneData.mem] at hmAll ⊢
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hcomb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      framecalc using hcomb,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hsz_le, _, hcap16, _, hp_fit, hp_none, hm'⟩
  · refine hoom (H, raw) m' (DecodeModel.PreservesRoots.refl _ _) ?_
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hp_notA : p ∉ w.addrs := fun h => by
      have ⟨_, h1⟩ := (w.domH p).mpr h; have := (w.objWf p _ (Or.inl h1)).2.2.2.2.1
      rw [hp_none] at this; nomatch this
    have hp_H_none : H p = none := by
      cases hHp : H p with
      | none => rfl
      | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_notA
    have hp_raw_none : raw p = none := by
      cases hr : raw p with
      | none => rfl
      | some c => have := w.rawInLive p c hr; rw [hp_none] at this; nomatch this
    have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
      subst heq; have := (w.capPos hpos).2.1; rw [hp_none] at this; nomatch this
    have hp_notMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
      have := ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2
      rw [hp_none] at this; nomatch this
    let raw' : RawMap := AllocMap.insert raw p cap
    let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
      { w with
        regs := regs', live := AllocMap.insert w.live p cap,
        capPos := fun hp =>
          have ⟨a, b, c, d, e⟩ := w.capPos hp
          ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
        rawInLive := fun q c hqc => by
          dsimp only [raw'] at hqc
          by_cases hqp : q = p
          · subst hqp; rw [AllocMap.insert_self, Option.some.injEq] at hqc; subst hqc
            exact AllocMap.insert_self _ _ _
          · rw [AllocMap.insert_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
        popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
        rawDisj := fun q c hqc => by
          dsimp only [raw'] at hqc
          by_cases hqp : q = p
          · subst hqp
            exact ⟨hp_H_none, rfl, hp_neDS, hp_notMpz⟩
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
      (region_merge_eq (by omega : sz.toNat + (cap - sz.toNat) = cap) (by omega)).symm
    rw [hsp] at hm'
    have hpack : (lkDecodeInv rt (H, raw') roots ⋆ region p sz.toNat ⋆
        lkDecodeRawSlack p sz.toNat cap ⋆ R) m' := by
      have hm1' : (w'.mem ⋆ (region p sz.toNat ⋆ lkDecodeRawSlack p sz.toNat cap ⋆ R)) m' := by
        dsimp only [LkDecodeZoneData.mem, w', lkDecodeRawSlack]; framecalc using hm'
      have hpack0 : (lkDecodeInv rt (H, raw') roots ⋆
          (region p sz.toNat ⋆ lkDecodeRawSlack p sz.toNat cap ⋆ R)) m' :=
        sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hm1'
      framecalc using hpack0
    refine hok p (H, raw') cap m' hp_ne
      ⟨fun _ _ _ h => h, fun q szq tk hq => ?_⟩
      ⟨AllocMap.insert_self _ _ _, hp_ne, hsz_le, hcap16, hp_fit⟩
      (fun q szq tk hq heq => by
        dsimp only [lkDecodeModel, lkDecodeRawLive] at hq
        subst heq; rw [hp_raw_none] at hq; cases hq.1)
      hpack
    dsimp only [lkDecodeModel, lkDecodeRawLive] at hq ⊢
    have hqne : q ≠ p := fun heq => by subst heq; rw [hp_raw_none] at hq; cases hq.1
    exact ⟨by dsimp only [raw']; rw [AllocMap.insert_ne _ hqne]; exact hq.1, hq.2⟩

theorem lkDecodeInv_mheap_free {rt p : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hspec : mheapFreeObjSpec lkDecodeModel (rt, p, ()) m Q X) :
    c0MheapFreeSpec (rt, p, ()) m Q X := by
  dsimp only [mheapFreeObjSpec, lkDecodeModel, lkDecodeRawLive] at hspec
  rcases hspec with ⟨⟨H, raw⟩, roots, sz, cap, R, ⟨hrawp, hp_ne, hsz_le, hcap16, hp_fit⟩, hm, hk⟩
  have hm0 : (lkDecodeInv rt (H, raw) roots ⋆ (region p sz ⋆ lkDecodeRawSlack p sz cap ⋆ R)) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm0
  dsimp only at w hrl hnd hrc hwmem
  have hlive_p : w.live p = some cap := w.rawInLive p cap hrawp
  have ⟨hp_H, _, hp_neDS, hp_notMpz⟩ := w.rawDisj p cap hrawp
  have hp_notA : p ∉ w.addrs := fun h => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr h; rw [hp_H] at ho; cases ho
  have hreg : (region p sz ⋆ lkDecodeRawSlack p sz cap ⋆ R) m2 → (region p cap ⋆ R) m2 := by
    intro h2
    have hmrg := region_merge_eq (a := p) (n1 := sz) (n2 := cap - sz) (n := cap)
      (by omega) (by omega)
    dsimp only [lkDecodeRawSlack] at h2
    rw [← hmrg]; framecalc using h2
  have hmReg := hreg hR
  dsimp only [c0MheapFreeSpec]
  refine ⟨w.regs, w.live, lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R, ?_⟩
  rw [ite_eq_right hp_ne]
  refine ⟨cap, hlive_p, by
    have hcomb : ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
        (region p cap ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hmReg⟩
    framecalc using hcomb,
    fun regs' m' _ hm' => ?_⟩
  let raw' : RawMap := AllocMap.erase raw p
  let w' : LkDecodeZoneData rt H LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { w with
      regs := regs', live := AllocMap.erase w.live p,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, by rw [AllocMap.erase_ne _ (Ne.symm (hp_neDS hp))]; exact b, c, d, e⟩,
      rawInLive := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc ⊢; exact w.rawInLive q c hqc,
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        dsimp only [raw'] at hqc
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.erase] at hqc
        · rw [AllocMap.erase_ne _ hqp] at hqc; exact w.rawDisj q c hqc,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q o hqo => by
        have hwf := w.objWf q o hqo
        have hqp : q ≠ p := fun heq => by
          subst heq; rcases hqo with h1 | h2
          · rw [hp_H] at h1; cases h1
          · simp [LkHeapMap.empty] at h2
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
          by rw [AllocMap.erase_ne _ hqp]; exact hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, fun d l hdl => ?_⟩
        have hd_ne : d ≠ p := fun heq => hp_notMpz q o l hqo (heq ▸ hdl)
        have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl
        exact ⟨a, b, by rw [AllocMap.erase_ne _ hd_ne]; exact hl⟩,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp
          refine ⟨fun ⟨_, h⟩ => by simp [AllocMap.erase] at h, fun h => False.elim ?_⟩
          rcases h with h1 | h2 | ⟨hp, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨r, o, lc, hro, hmb⟩
          · exact hp_notA h1
          · cases h2
          · exact hp_neDS hp h3
          · dsimp only [raw'] at h4; simp [AllocMap.erase] at h4
          · simp [AllocMap.empty] at h5
          · exact hp_notMpz r o lc hro hmb
        · simp only [raw', AllocMap.erase_ne _ hqp, w.liveDom q] }
  refine hk (H, raw') m' ⟨fun _ _ _ h => h, fun q szq tk hne hq =>
      ⟨by dsimp only [raw']; rw [AllocMap.erase_ne _ hne]; exact hq.1, hq.2⟩⟩ ?_
  have hm1' : (w'.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem, w']; framecalc using hm'
  exact sep_mono (fun _ hx => ⟨w', hrl, hnd, hrc, hx⟩) hm1'

theorem lkDecodeInv_inc {o : BitVec 64} {m : Mem 64} {Q : Post []} {X : XPost}
    (hspec : lkIncObjSpec lkDecodeModel (o, ()) m Q X) :
    lkIncSpec (o, ()) m Q X := by
  dsimp only [lkIncObjSpec, lkDecodeModel] at hspec
  rcases hspec with ⟨rt, ⟨H, raw⟩, roots, R, hpos, hm, hk⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  dsimp only [lkIncSpec]
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip]
    refine hk (H, raw) m (DecodeModel.PreservesRoots.refl _ _) ?_
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqo : q = o
      · subst q; rcases hskip with rfl | hsc
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
      · rw [ite_eq_right hqo, Nat.zero_add] at hq; exact hrl q hq
    · have hwq := w.objWf q eo (Or.inl heo)
      have hne : q ≠ o := fun heq => by
        subst q; rcases hskip with rfl | hsc
        · exact hwq.1 rfl
        · rw [hsc] at hwq; cases hwq.2.1
      have hb : bagAdd (bagSingle o) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hne, Nat.zero_add]
      rw [hb]; exact hrc q eo heo
  · rw [ite_eq_right hskip]
    have hlive := hrl o hpos
    rcases hlive with rfl | hsc | ⟨eo, hHo⟩
    · exact absurd (Or.inl rfl) hskip
    · exact absurd (Or.inr hsc) hskip
    have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
    have hwf_o := w.objWf o eo (Or.inl hHo)
    have hsplit := lkHeapObjsMem_split_mem H w.nd ho_mem hHo
    have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
    dsimp only [LkDecodeZoneData.mem] at hcomb
    rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
    refine ⟨eo.hdr, eo.pay.atPtr o eo.cap ⋆ lkHeapObjsMem H (w.addrs.erase o) ⋆
      MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by framecalc using hcomb, fun m' hm' => ?_⟩
    let eo' : LkHeapObj := { eo with hdr := lkIncRcN eo.hdr 1 }
    let H' : LkHeapMap := H.insert o eo'
    have hincEq : H' = H.incAtN o 1 := by
      dsimp only [H', eo', LkHeapMap.incAtN]; rw [hHo]
    have hfields : (lkIncRcN eo.hdr 1).tag = eo.hdr.tag ∧
        (lkIncRcN eo.hdr 1).other = eo.hdr.other ∧
        (lkIncRcN eo.hdr 1).csSz = eo.hdr.csSz := by
      have hle := lkHeapLe_of_incAtN H o 1 o eo trivial hHo
      rw [← hincEq] at hle; rcases hle with ⟨o1, h1, _, ht, hoth, hcs⟩
      dsimp only [H'] at h1; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
      exact ⟨ht, hoth, hcs⟩
    have hpayWf' : eo'.pay.Wf eo'.hdr eo'.cap := by
      have h0 := hwf_o.2.2.2.2.2.1
      cases hp : eo.pay <;> rw [hp] at h0 <;>
        simpa [eo', hp, LkObjPayload.Wf, hfields.1, hfields.2.1] using h0
    have hcsWf' : LkObjCsSzWf eo' := fun objs sc hp => by
      have h0 := hwf_o.2.2.2.2.2.2.1 objs sc hp
      simpa [eo', hfields.2.2] using h0
    have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
      (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
    have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_mem (lkHeapMap_insert_self _ _ _)
    let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
      { w with
        disjHQ := fun _ => Or.inr rfl,
        domH := fun q => by
          by_cases hqo : q = o
          · subst q; simp [H', lkHeapMap_insert_self, ho_mem]
          · simp [H', lkHeapMap_insert_ne _ hqo, w.domH q],
        rawDisj := fun q c hqc => by
          have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
          have hqo : q ≠ o := fun heq => by subst q; rw [hHo] at h1; cases h1
          refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact h1, h2, h3,
            fun r obj lc hro hmb => ?_⟩
          rcases hro with hH | hQ
          · dsimp only [H'] at hH
            by_cases hro' : r = o
            · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
              exact h4 o eo lc (Or.inl hHo) hmb
            · rw [lkHeapMap_insert_ne _ hro'] at hH; exact h4 r obj lc (Or.inl hH) hmb
          · exact h4 r obj lc (Or.inr hQ) hmb,
        objWf := fun q obj hqo => by
          rcases hqo with h1 | h2
          · dsimp only [H'] at h1
            by_cases hqo' : q = o
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1,
                lkIncRcN_never_zero eo.hdr 1 hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, hpayWf',
                hcsWf', hwf_o.2.2.2.2.2.2.2⟩
            · rw [lkHeapMap_insert_ne _ hqo'] at h1; exact w.objWf q obj (Or.inl h1)
          · exact w.objWf q obj (Or.inr h2),
        mpzWf := fun q obj ma ms md ls lc hqo hpay => by
          rcases hqo with h1 | h2
          · dsimp only [H'] at h1
            by_cases hqo' : q = o
            · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              exact w.mpzWf o eo ma ms md ls lc (Or.inl hHo) hpay
            · rw [lkHeapMap_insert_ne _ hqo'] at h1
              exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay
          · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay,
        liveDom := fun q => by
          rw [w.liveDom q]
          refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl
            (or_congr Iff.rfl ⟨?_, ?_⟩)
          · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
            · by_cases hro : r = o
              · subst r; rw [hHo, Option.some.injEq] at h1; subst h1
                exact ⟨o, eo', lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
              · exact ⟨r, obj, lc,
                  Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hro]; exact h1), hmb⟩
            · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
          · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
            · dsimp only [H'] at h1
              by_cases hro : r = o
              · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                exact ⟨o, eo, lc, Or.inl hHo, hmb⟩
              · rw [lkHeapMap_insert_ne _ hro] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
            · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
    have hchEq : ∀ q, internalRefsAux H' q w.addrs = internalRefsAux H q w.addrs := fun q =>
      internalRefsAux_congr_children fun r _ => by
        dsimp only [H']
        by_cases hro : r = o
        · subst r; rw [lkHeapMap_insert_self, hHo]; rfl
        · rw [lkHeapMap_insert_ne _ hro]
    have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) roots) := by
      intro q obj hq
      rw [hchEq q]; dsimp only [H'] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        rcases hrc o eo hHo with hst | ⟨heq, hgt0, hlt31⟩
        · left; dsimp only [eo']; rw [lkIncRcN_sticky_frozen eo.hdr 1
            (by rw [hst]; decide) (by rw [hst]; decide)]; exact hst
        · dsimp only [eo']; by_cases hov : eo.hdr.rc.toNat + 1 < 2 ^ 31
          · right
            have hne0 : eo.hdr.rc ≠ 0#32 := hwf_o.2.2.2.1
            have hinc : (lkIncRcN eo.hdr 1).rc = BitVec.ofNat 32 (eo.hdr.rc.toNat + 1) := by
              unfold lkIncRcN; simp [hne0, hlt31, hov]
            rw [hinc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            simp only [bagAdd, bagSingle, ite_true]; omega
          · left; exact lkIncRcN_overflow_stuck eo.hdr 1 hgt0 hlt31 (by omega)
      · rw [lkHeapMap_insert_ne _ hqo] at hq
        have hb : bagAdd (bagSingle o) roots q = roots q := by
          simp only [bagAdd, bagSingle, ite_eq_right hqo, Nat.zero_add]
        rw [hb]; exact hrc q obj hq
    have hle : H ⊆_heap H' := hincEq ▸ lkHeapLe_of_incAtN H o 1
    have hnoD' : LkDecodeNoDangling H' := by
      intro q obj hq c hc
      have horig : LkDecodeLiveAt H c := by
        dsimp only [H'] at hq
        by_cases hqo : q = o
        · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
          exact hnd o eo hHo c hc
        · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hnd q obj hq c hc
      rcases horig with rfl | hsc | ⟨oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oc', hoc', _⟩ := hle c oc trivial hoc; exact Or.inr (Or.inr ⟨oc', hoc'⟩)
    have hrl' : ∀ q, 0 < bagAdd (bagSingle o) roots q → LkDecodeLiveAt H' q := by
      intro q hq
      have horig : LkDecodeLiveAt H q := by
        dsimp only [bagAdd, bagSingle] at hq
        by_cases hqo : q = o
        · subst q; exact Or.inr (Or.inr ⟨eo, hHo⟩)
        · rw [ite_eq_right hqo, Nat.zero_add] at hq; exact hrl q hq
      rcases horig with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oq', hoq', _⟩ := hle q oq trivial hoq; exact Or.inr (Or.inr ⟨oq', hoq'⟩)
    refine hk (H', raw) m'
      ⟨fun q v _ hd => lkDecodeDenNz_mono_on hle.to_on (heapClosed_true H) trivial hd,
       fun _ _ _ h => h⟩ ?_
    have hm1' : (w'.mem ⋆ R) m' := by
      dsimp only [LkDecodeZoneData.mem, w']
      rw [hsplit', ← hcongr]; unfold LkHeapObj.atPtr; dsimp only [eo']; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w', hrl', hnoD', hrc', hx⟩) hm1'

/-- Global monotonicity corollary for `lkDecodeDenNz` under `H ⊆_heap H'`. -/
theorem lkDecodeDenNz_mono {st st' : DecodeSt} (hm : st.1 ⊆_heap st'.1)
    {p : BitVec 64} {v : LkDecVal} (hd : lkDecodeDenNz st p v) : lkDecodeDenNz st' p v :=
  lkDecodeDenNz_mono_on hm.to_on (heapClosed_true st.1) trivial hd

/-- Unified fresh-object insertion into `lkDecodeInv` for ANY fresh `LkHeapObj` (`ctor`, `string`,
`mpz`) with `rc = 1#32`, consuming `bagOfPtrList consumed` from `roots` when `o.pay.children =
consumed` (or `o.pay.children = consumed ++ [1#64]` for `lk_induct_val_mk`!) and allocating
optional `mpzBuf?` (`none` or `some (lp, lcap)`). -/
theorem lkDecodeInv_insert_fresh {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {rest : Bag} {consumed : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (hrl : ∀ q, 0 < bagAdd (bagOfPtrList consumed) rest q → LkDecodeLiveAt H q)
    (hnd : LkDecodeNoDangling H)
    (hrc : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList consumed) rest))
    {regs' : List RegionEntry} {eo : LkHeapObj} {extraLive : AllocMap}
    {liveMpz' : Nat}
    (hp_ne : p ≠ 0#64) (hp_sc : isTaggedScalar p = false) (hp_al : p.toNat % 16 = 0)
    (heo_rc : eo.hdr.rc = 1#32)
    (heo_wf : eo.pay.Wf eo.hdr eo.cap) (heo_cs : LkObjCsSzWf eo)
    (heo_mpzWf : ∀ ma ms md ls lc, eo.pay = .mpz ma ms md ls lc →
      ls.length < 2 ^ 31 ∧ ma.toNat < 2 ^ 31 ∧ (md ≠ 0#64 → ms.toNat = ls.length ∧ 0 < ls.length))
    (hp_none : w.live p = none)
    (hch_eq : ∀ q, q ≠ 0#64 → isTaggedScalar q = false →
      countPtr q eo.pay.children = countPtr q consumed)
    (hch_live : ∀ c ∈ eo.pay.children, LkDecodeLiveAt H c)
    (hmpz_spec :
      (eo.pay.mpzBuf? = none ∧ extraLive = AllocMap.insert w.live p eo.cap) ∨
      (∃ lp lcap, eo.pay.mpzBuf? = some (lp, lcap) ∧
        lp ≠ 0#64 ∧ lp ≠ p ∧ w.live lp = none ∧
        extraLive = AllocMap.insert (AllocMap.insert w.live lp lcap) p eo.cap))
    (hm' : (MultiHeapInv rt regs' extraLive ⋆
      lkRtMetaMem rt { w.rm with
        liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
        liveMpzLimbs := liveMpz' } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m') :
    let H' := H.insert p eo
    H p = none ∧ H ⊆_heap H' ∧
    (lkDecodeInv rt (H', raw) (bagAdd (bagSingle p) rest) ⋆ R) m' := by
  have hp_notA : p ∉ w.addrs := fun hm => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr hm
    have := (w.objWf p o (Or.inl ho)).2.2.2.2.1; rw [hp_none] at this; nomatch this
  have hp_H_none : H p = none := by
    cases hHp : H p with
    | none => rfl
    | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hp_notA
  have hp_neDS : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hp heq => by
    subst heq; have := (w.capPos hp).2.1; rw [hp_none] at this; nomatch this
  have hp_raw_none : raw p = none := by
    cases hr : raw p with
    | none => rfl
    | some c => have := w.rawInLive p c hr; rw [hp_none] at this; nomatch this
  have hp_notMpz : ∀ q o lc, (H q = some o ∨ LkHeapMap.empty q = some o) →
      o.pay.mpzBuf? = some (p, lc) → False := fun q o lc hqo hmb => by
    have := ((w.objWf q o hqo).2.2.2.2.2.2.2 p lc hmb).2.2; rw [hp_none] at this; nomatch this
  have hlive_old : ∀ q c, w.live q = some c → extraLive q = some c := by
    intro q c hqc
    have hqp : q ≠ p := fun heq => by subst heq; rw [hp_none] at hqc; nomatch hqc
    rcases hmpz_spec with ⟨_, rfl⟩ | ⟨lp, lcap, _, _, _, hlp_none, rfl⟩
    · rw [AllocMap.insert_ne _ hqp]; exact hqc
    · have hql : q ≠ lp := fun heq => by subst heq; rw [hlp_none] at hqc; nomatch hqc
      rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hql]; exact hqc
  have hlive_p : extraLive p = some eo.cap := by
    rcases hmpz_spec with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact AllocMap.insert_self _ _ _
  have hlive_mpz : ∀ mpD lcap, eo.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ extraLive mpD = some lcap := by
    intro mpD lcap hmb
    rcases hmpz_spec with ⟨hno, _⟩ | ⟨lp, lcap', hmb', hlp0, hlpp, _, rfl⟩
    · rw [hno] at hmb; cases hmb
    · rw [hmb'] at hmb; injection hmb with hpr; injection hpr with h1 h2; subst h1; subst h2
      exact ⟨hlp0, hlpp, by rw [AllocMap.insert_ne _ hlpp]; exact AllocMap.insert_self _ _ _⟩
  have haddrs_lt := lkDecodeZoneData_addrs_lt w
  let rm1 : LkRtMeta :=
    { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat, liveMpzLimbs := liveMpz' }
  have hrm_live : rm1.liveObjs = (p :: w.addrs).length + 0 + 0 := by
    have hlo := w.liveObjs; simp at hlo
    dsimp only [rm1]
    rw [hlo, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
  let H' : LkHeapMap := H.insert p eo
  have hcongr := lkHeapObjsMem_congr w.addrs fun q hq =>
    (lkHeapMap_insert_ne H (q := q) (p := p) (fun hqp => hp_notA (by rw [← hqp]; exact hq)) eo).symm
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { w with
      regs := regs', live := extraLive, rm := rm1, addrs := p :: w.addrs,
      nd := List.nodup_cons.mpr ⟨hp_notA, w.nd⟩,
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [H', lkHeapMap_insert_self]
        · simp only [H', lkHeapMap_insert_ne _ hqp, List.mem_cons, hqp, false_or]; exact w.domH q,
      liveObjs := hrm_live,
      capPos := fun hp =>
        have ⟨a, b, c, d, e⟩ := w.capPos hp
        ⟨a, hlive_old _ _ b, c, d, e⟩,
      rawInLive := fun q c hqc => hlive_old _ _ (w.rawInLive q c hqc),
      popInLive := fun _ _ h => by simp [AllocMap.empty] at h,
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        have hqp : q ≠ p := fun heq => by subst heq; rw [hp_raw_none] at hqc; cases hqc
        refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqp]; exact h1, h2, h3,
          fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · dsimp only [H'] at hH
          by_cases hrp : r = p
          · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            rcases hmpz_spec with ⟨hno, _⟩ | ⟨lp, lcap, hmb', _, _, hlp_none, _⟩
            · rw [hno] at hmb; cases hmb
            · rw [hmb'] at hmb; injection hmb with hpr; injection hpr with hql _
              rw [← hql] at hqc; have := w.rawInLive lp c hqc; rw [hlp_none] at this; cases this
          · rw [lkHeapMap_insert_ne _ hrp] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · simp [LkHeapMap.empty] at hQ,
      rawDisjPop := fun _ _ _ => rfl,
      objWf := fun q obj hqo => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqp : q = p
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hp_ne, hp_sc, hp_al, by rw [heo_rc]; decide, hlive_p, heo_wf, heo_cs, hlive_mpz⟩
          · rw [lkHeapMap_insert_ne _ hqp] at h1
            have hwf := w.objWf q obj (Or.inl h1)
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hlive_old _ _ hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, fun d l hdl =>
              have ⟨a, b, hl⟩ := hwf.2.2.2.2.2.2.2 d l hdl; ⟨a, b, hlive_old _ _ hl⟩⟩
        · simp [LkHeapMap.empty] at h2,
      mpzWf := fun q obj ma ms md ls lc hqo hpay => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqp : q = p
          · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact heo_mpzWf ma ms md ls lc hpay
          · rw [lkHeapMap_insert_ne _ hqp] at h1
            exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay
        · simp [LkHeapMap.empty] at h2,
      liveDom := fun q => by
        by_cases hqp : q = p
        · subst q; exact ⟨fun _ => Or.inl List.mem_cons_self, fun _ => ⟨eo.cap, hlive_p⟩⟩
        · have hmpz_iff :
              ∀ (P_extra : Prop),
                (P_extra ↔ (∃ lc, eo.pay.mpzBuf? = some (q, lc))) →
                (((∃ c, w.live q = some c) ∨ P_extra) ↔
                 (q ∈ p :: w.addrs ∨ q ∈ ([] : List (BitVec 64)) ∨
                   (0 < rm1.delCap ∧ q = rm1.delStack) ∨
                  (∃ c, raw q = some c) ∨ (∃ c, AllocMap.empty q = some c) ∨
                  ∃ r obj lc, (H' r = some obj ∨ LkHeapMap.empty r = some obj) ∧
                    obj.pay.mpzBuf? = some (q, lc))) := by
            intro P_extra hPe
            rw [w.liveDom q]
            have hmpz : (P_extra ∨ ∃ r obj lc, (H r = some obj ∨ LkHeapMap.empty r = some obj) ∧
                obj.pay.mpzBuf? = some (q, lc)) ↔
                (∃ r obj lc, (H' r = some obj ∨ LkHeapMap.empty r = some obj) ∧
                  obj.pay.mpzBuf? = some (q, lc)) := by
              constructor
              · rintro (hpe | ⟨r, obj, lc, h1 | h2, hmb⟩)
                · obtain ⟨lc, hmb⟩ := hPe.mp hpe
                  exact ⟨p, eo, lc, Or.inl (lkHeapMap_insert_self _ _ _), hmb⟩
                · have hrp : r ≠ p := fun heq => by subst r; rw [hp_H_none] at h1; cases h1
                  exact ⟨r, obj, lc,
                    Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hrp]; exact h1), hmb⟩
                · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
              · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
                · dsimp only [H'] at h1
                  by_cases hrp : r = p
                  · subst r; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                    exact Or.inl (hPe.mpr ⟨lc, hmb⟩)
                  · rw [lkHeapMap_insert_ne _ hrp] at h1
                    exact Or.inr ⟨r, obj, lc, Or.inl h1, hmb⟩
                · exact Or.inr ⟨r, obj, lc, Or.inr h2, hmb⟩
            simp only [List.mem_cons, hqp, false_or, rm1]
            constructor
            · rintro ((h1 | h2 | h3 | h4 | h5 | h6) | hpe)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmpz.mp (Or.inr h6))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hmpz.mp (Or.inl hpe))))))
            · rintro (h1 | h2 | h3 | h4 | h5 | h6)
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr (Or.inl h2))
              · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h4))))
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
              · rcases hmpz.mpr h6 with hpe | h6'
                · exact Or.inr hpe
                · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6')))))
          rcases hmpz_spec with ⟨hno, rfl⟩ | ⟨lp, lcap, hmb', _, _, _, rfl⟩
          · rw [AllocMap.insert_ne _ hqp]
            have h := hmpz_iff False (by simp [hno])
            simpa using h
          · rw [AllocMap.insert_ne _ hqp]
            by_cases hql : q = lp
            · subst q
              have h := hmpz_iff True (by simp [hmb'])
              simp only [AllocMap.insert_self, Option.some.injEq, exists_eq', true_iff]
              exact h.mp (Or.inr trivial)
            · rw [AllocMap.insert_ne _ hql]
              have h := hmpz_iff False (by simp [hmb', Ne.symm hql])
              simpa using h }
  have hle : H ⊆_heap H' := lkHeapLe_of_alloc hp_H_none
  have hrl' : ∀ q, 0 < bagAdd (bagSingle p) rest q → LkDecodeLiveAt H' q := by
    intro q hq
    dsimp only [bagAdd, bagSingle] at hq
    by_cases hqp : q = p
    · subst q; exact Or.inr (Or.inr ⟨eo, lkHeapMap_insert_self _ _ _⟩)
    · rw [ite_eq_right hqp, Nat.zero_add] at hq
      have h0 := hrl q (bagAdd_pos_right hq)
      rcases h0 with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · obtain ⟨oq', hoq', _⟩ := hle q oq trivial hoq; exact Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hnoD' : LkDecodeNoDangling H' := by
    intro q obj hq c hc
    have h0 : LkDecodeLiveAt H c := by
      dsimp only [H'] at hq
      by_cases hqp : q = p
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hch_live c hc
      · rw [lkHeapMap_insert_ne _ hqp] at hq; exact hnd q obj hq c hc
    rcases h0 with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨oc', hoc', _⟩ := hle c oc trivial hoc; exact Or.inr (Or.inr ⟨oc', hoc'⟩)
  have hp_not_rest : rest p = 0 := by
    cases h : rest p with
    | zero => rfl
    | succ k =>
      have h0 := hrl p (bagAdd_pos_right (by omega : 0 < rest p))
      rcases h0 with h' | h' | ⟨o, ho⟩
      · exact absurd h' hp_ne
      · rw [hp_sc] at h'; cases h'
      · rw [hp_H_none] at ho; cases ho
  have hp_not_ch : p ∉ eo.pay.children := fun hmem => by
    rcases hch_live p hmem with h | h | ⟨o, ho⟩
    · exact hp_ne h
    · rw [hp_sc] at h; cases h
    · rw [hp_H_none] at ho; cases ho
  have hp_not_inH : ∀ q ∈ w.addrs, ∀ obj, H q = some obj → p ∉ obj.pay.children := by
    intro q _ obj hq hmem
    rcases hnd q obj hq p hmem with h | h | ⟨o, ho⟩
    · exact hp_ne h
    · rw [hp_sc] at h; cases h
    · rw [hp_H_none] at ho; cases ho
  have hrc' : LkDecodeRcCons H' (p :: w.addrs) (bagAdd (bagSingle p) rest) := by
    intro q obj hq
    have hir_tail : internalRefsAux H' q w.addrs = internalRefsAux H q w.addrs :=
      internalRefsAux_congr fun r hr =>
        lkHeapMap_insert_ne H (q := r) (p := p) (fun heq => hp_notA (by rw [← heq]; exact hr)) eo
    dsimp only [H'] at hq
    by_cases hqp : q = p
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      right
      rw [show internalRefsAux H' p (p :: w.addrs) =
            countPtr p eo.pay.children + internalRefsAux H' p w.addrs by
          dsimp only [internalRefsAux, H']; rw [lkHeapMap_insert_self],
        hir_tail, countPtr_zero_of_not_mem hp_not_ch,
        internalRefsAux_zero_of_no_child hp_not_inH, heo_rc]
      simp only [bagAdd, bagSingle, ite_true, hp_not_rest]; decide
    · rw [lkHeapMap_insert_ne _ hqp] at hq
      have hwf_q := w.objWf q obj (Or.inl hq)
      have hcntEq : countPtr q eo.pay.children = bagOfPtrList consumed q :=
        (hch_eq q hwf_q.1 hwf_q.2.1).trans (countPtr_eq_bagOfPtrList q consumed)
      have hsum : bagAdd (bagSingle p) rest q + internalRefsAux H' q (p :: w.addrs) =
          bagAdd (bagOfPtrList consumed) rest q + internalRefsAux H q w.addrs := by
        rw [show internalRefsAux H' q (p :: w.addrs) =
              countPtr q eo.pay.children + internalRefsAux H' q w.addrs by
            dsimp only [internalRefsAux, H']; rw [lkHeapMap_insert_self],
          hir_tail, hcntEq]
        simp only [bagAdd, bagSingle, ite_eq_right hqp, Nat.zero_add]; omega
      rw [hsum]; exact hrc q obj hq
  refine ⟨hp_H_none, hle, ?_⟩
  have hdelEq : lkDelStackMem rm1 [] w.dsRest w.dsCapBytes =
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
  have hconsEq : lkHeapObjsMem H' (p :: w.addrs) = (eo.atPtr p ⋆ lkHeapObjsMem H w.addrs) := by
    dsimp only [lkHeapObjsMem, H']; rw [lkHeapMap_insert_self, ← hcongr]
  have hm1' : (w'.mem ⋆ R) m' := by
    dsimp only [LkDecodeZoneData.mem, w']
    rw [hconsEq, hdelEq]; framecalc using hm'
  exact sep_mono (fun _ hx => ⟨w', hrl', hnoD', hrc', hx⟩) hm1'

/-- Convert `array (t := i8) p bs` to `bytes p (bs.map UInt8.ofBitVec)` when `bs.length ≤ 2^64`. -/
theorem array_i8_eq_bytes (p : BitVec 64) :
    ∀ (bs : List (BitVec 8)), bs.length ≤ 2 ^ 64 →
      array (t := i8) p bs = bytes p (bs.map UInt8.ofBitVec)
  | [], _ => by simp only [array, List.map_nil, bytes_nil]
  | b :: bs, hfit => by
    simp only [array, List.map_cons]
    have h1 : cell (t := i8) p b = bytes p [UInt8.ofBitVec b] := by
      have h := univ_bytes_singleton_eq_cell p (UInt8.ofBitVec b)
      simpa using h.symm
    have hih := array_i8_eq_bytes (p + 1#64) bs (by simp at hfit; omega)
    have hsp := univ_bytes_split_at p (UInt8.ofBitVec b :: bs.map UInt8.ofBitVec) 1
      (by simp) (by simp at hfit ⊢; exact hfit)
    dsimp only [List.take, List.drop] at hsp
    rw [show BitVec.ofNat 64 i8.bytes = 1#64 from rfl, h1, hih, ← hsp]

theorem lkDecodeInv_alloc_ctor {rt p : BitVec 64} {H : LkHeapMap} {raw : RawMap}
    {rest : Bag} {consumed objs : List (BitVec 64)} {sc : List UInt8}
    {tag cap : Nat} {regs' : List RegionEntry} {R : Mem 64 → Prop} {m' : Mem 64}
    (w : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty)
    (hrl : ∀ q, 0 < bagAdd (bagOfPtrList consumed) rest q → LkDecodeLiveAt H q)
    (hnd : LkDecodeNoDangling H)
    (hrc : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList consumed) rest))
    (htag : tag ≤ lkMaxCtorTag) (hno : objs.length ≤ lkMaxCtorNumObjs)
    (hsc : sc.length ≤ lkMaxCtorScalarsSize)
    (hp_ne : p ≠ 0#64) (hp_sc : isTaggedScalar p = false) (hp_al : p.toNat % 16 = 0)
    (hcap_le : lkCtorAlignedSize objs.length sc.length ≤ cap)
    (hp_none : w.live p = none)
    (hch_eq : ∀ q, q ≠ 0#64 → isTaggedScalar q = false → countPtr q objs = countPtr q consumed)
    (hch_live : ∀ c ∈ objs, LkDecodeLiveAt H c)
    (hm' : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag objs.length sc.length) ⋆
      array64 (p + 8#64) objs ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (cap - (8 + objs.length * 8 + sc.length)) ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m') :
    let eo : LkHeapObj := { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap,
                            pay := .ctor objs sc }
    let H' := H.insert p eo
    H p = none ∧ H ⊆_heap H' ∧
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc ∧
    (lkDecodeInv rt (H', raw) (bagAdd (bagSingle p) rest) ⋆ R) m' := by
  have hcap_lt : cap < 2 ^ 64 := by
    obtain ⟨m1, _, _, _, hmh, _⟩ := sep_iff.mp (show (MultiHeapInv rt regs'
      (AllocMap.insert w.live p cap) ⋆
      (lkRtMetaMem rt _ ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      LeanObjHdr.bytesRep.atPtr p _ ⋆ array64 _ _ ⋆ bytes _ _ ⋆ region _ _ ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R)) m' by framecalc using hm')
    exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
  have hal_lt : lkCtorAlignedSize objs.length sc.length < 65536 := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize
    unfold lkMaxCtorNumObjs at hno; unfold lkMaxCtorScalarsSize at hsc; omega
  have hraw_le : 8 + objs.length * 8 + sc.length ≤ cap := by
    unfold lkCtorAlignedSize lkAlign8 lkCtorRawSize at hcap_le; omega
  let eo : LkHeapObj :=
    { hdr := lkMkCtorHdr tag objs.length sc.length, cap := cap, pay := .ctor objs sc }
  have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
    dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr]
    refine ⟨?_, ?_, hno, hraw_le, by omega⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]; exact htag
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hno; omega)]
  have heo_cs : LkObjCsSzWf eo := lkObjCsSzWf_mkCtor hal_lt hcap_le
  have hres := lkDecodeInv_insert_fresh (eo := eo) (liveMpz' := w.rm.liveMpzLimbs)
    w hrl hnd hrc hp_ne hp_sc hp_al rfl heo_wf heo_cs
    (fun _ _ _ _ _ h => by simp [eo] at h) hp_none hch_eq hch_live
    (Or.inl ⟨rfl, rfl⟩) (by
      have hm1 : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
        lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
        lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
        eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m' := by
        unfold LkHeapObj.atPtr LkObjPayload.atPtr eo; dsimp only; framecalc using hm'
      exact hm1)
  refine ⟨hres.1, hres.2.1, ⟨hp_ne, hp_sc, Or.inl ⟨eo, lkHeapMap_insert_self _ _ _, ?_, ?_, rfl⟩⟩,
    hres.2.2⟩
  · dsimp only [eo, lkMkCtorHdr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorTag at htag; omega)]
  · dsimp only [eo, lkMkCtorHdr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxCtorNumObjs at hno; omega)]

private theorem univUtf8Len_le : ∀ bs : List UInt8, univUtf8Len bs ≤ bs.length
  | [] => by simp [univUtf8Len]
  | b :: bs => by
    have ih := univUtf8Len_le bs
    dsimp only [univUtf8Len]; simp only [List.length_cons]
    split <;> omega

theorem lkDecodeInv_alloc_string {rt sz cap ul : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkAllocStringObjSpec lkDecodeModel (rt, sz, cap, ul, ()) m Q X) :
    lkAllocStringSpec (rt, sz, cap, ul, ()) m Q X := by
  dsimp only [lkAllocStringObjSpec, lkDecodeModel] at hspec
  rcases hspec with ⟨strBs, ⟨H, raw⟩, roots, R, hsz, hcap, hul, hlen, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  have hsz_nat : sz.toNat = strBs.length + 1 := by
    rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_nat : cap.toNat = strBs.length + 1 := by
    rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hul_nat : ul.toNat = univUtf8Len strBs := by
    have hle := univUtf8Len_le strBs
    rw [hul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnotBad : ¬ (sz.toNat = 0 ∨ cap.toNat < sz.toNat ∨ 0x10000000 < cap.toNat) := by omega
  dsimp only [lkAllocStringSpec]; rw [ite_eq_right hnotBad]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun s m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', allocCapN, _, hs_ne, hs_al, hs_sc, htot_le, _, _, _, hs_fit, hs_none, hm'⟩
  · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · let Pstr : Mem 64 → Prop :=
      MultiHeapInv rt regs' (AllocMap.insert w.live s allocCapN) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) cap ⋆ cell64 (s + 24#64) ul ⋆
      region (s + BitVec.ofNat 64 (32 + sz.toNat)) (allocCapN - (32 + sz.toNat)) ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
    have hm_reg : (region (s + 32#64) (strBs.length + 1) ⋆ Pstr ⋆ R) m' := by
      have h0 : ((region (s + 32#64) (sz.toNat - 1) ⋆
          cell (t := i8) (s + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 0#8) ⋆ (Pstr ⋆ R)) m' := by
        dsimp only [Pstr]; framecalc using hm'
      have h1 : (region (s + 32#64) (strBs.length + 1) ⋆ (Pstr ⋆ R)) m' :=
        sep_mono (fun _ hx => by
          have h2 : (region (s + 32#64) (sz.toNat - 1) ⋆
              region (s + 32#64 + BitVec.ofNat 64 (sz.toNat - 1)) 1) _ :=
            sep_mono_r (fun _ hc => ⟨Int.toBytes 1 (0#8 : BitVec 8).toInt,
              Int.toBytes_length 1 _, hc.symm⟩) hx
          rwa [region_merge_eq (by omega : (sz.toNat - 1) + 1 = strBs.length + 1) (by omega)] at h2)
          h0
      framecalc using h1
    refine hok s Pstr m' hs_ne hm_reg fun R2 m'' hm'' => ?_
    let eo : LkHeapObj :=
      { hdr := lkMkStringHdr, cap := allocCapN,
        pay := .string (strBs.length + 1) (strBs.length + 1) (univUtf8Len strBs) (strBs ++ [0]) }
    have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
      dsimp only [eo, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
      refine ⟨by decide, by omega, Nat.le_refl _, by simp, by omega, by omega⟩
    have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
    have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
      intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
    have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
      rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
    have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
      (liveMpz' := w.rm.liveMpzLimbs) w hrl0 hnd hrc0 hs_ne hs_sc hs_al rfl heo_wf heo_cs
      (fun _ _ _ _ _ h => by simp [eo] at h) hs_none (fun _ _ _ => rfl)
      (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
      (Or.inl ⟨rfl, rfl⟩) (by
        have hm1 : (MultiHeapInv rt regs' (AllocMap.insert w.live s allocCapN) ⋆
          lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          eo.atPtr s ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R2) m'' := by
          dsimp only [Pstr] at hm''
          rw [hsz_nat, hsz, hcap, hul] at hm''
          dsimp only [eo, LkHeapObj.atPtr, LkObjPayload.atPtr]
          rw [List.length_append, List.length_singleton]
          framecalc using hm''
        exact hm1)
    refine ⟨(H.insert s eo, raw),
      ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩,
      ⟨hs_ne, hs_ne, hs_sc, by omega, Or.inl ⟨eo, strBs.length + 1, strBs.length + 1,
        univUtf8Len strBs, lkHeapMap_insert_self _ _ _,
        by dsimp only [eo, lkMkStringHdr, lkTagString]; decide, rfl, rfl⟩⟩,
      hres.2.2⟩

theorem lkDecodeInv_nat_from_u64 {rt n : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hspec : lkNatFromU64ObjSpec lkDecodeModel (rt, n, ()) m Q X) :
    lkNatFromU64Spec (rt, n, ()) m Q X := by
  dsimp only [lkNatFromU64ObjSpec, lkDecodeModel] at hspec
  rcases hspec with ⟨⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  dsimp only [lkNatFromU64Spec]
  by_cases hsm : n.toNat ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm]
    have hne : lkBox n ≠ 0#64 := lkBox_ne_zero n
    have hsc : isTaggedScalar (lkBox n) = true := lkBox_isTaggedScalar n
    have hboxEq : lkBox n = lkBox (BitVec.ofNat 64 n.toNat) := by
      congr 1; exact BitVec.eq_of_toNat_eq (by simp)
    refine hok (lkBox n) (H, raw) m hne (DecodeModel.PreservesRoots.refl _ _)
      ⟨hne, Or.inl (Or.inl ⟨hsm, hboxEq⟩)⟩ ?_
    refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨w, fun q hq => ?_, hnd, fun q eo heo => ?_, hwmem⟩, hR⟩
    · dsimp only [bagAdd, bagSingle] at hq
      by_cases hqb : q = lkBox n
      · subst hqb; exact Or.inr (Or.inl hsc)
      · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq
    · have hns := (w.objWf q eo (Or.inl heo)).2.1
      have hqb : q ≠ lkBox n := fun heq => by rw [heq, hsc] at hns; cases hns
      have hb : bagAdd (bagSingle (lkBox n)) roots q = roots q := by
        simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
      rw [hb]; exact hrc q eo heo
  · rw [ite_eq_right hsm]
    refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
      by
        have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
        dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
      fun p m' hres => ?_⟩
    rcases hres with ⟨rfl, regs', _, hm'⟩ |
      ⟨regs', lp, lcap, zcap, _, hp_ne, hp_sc, hp_al, hlp_ne, hlp_p, hlp_al,
       hlcap8, hzcap24, hlp_none, hp_none, hm'⟩
    · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
      rw [bagAdd_empty_left]
      let w1 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
        { w with regs := regs' }
      have hm1' : (w1.mem ⋆ R) m' := by
        dsimp only [LkDecodeZoneData.mem, w1]; framecalc using hm'
      exact sep_mono (fun _ hx => ⟨w1, hrl, hnd, hrc, hx⟩) hm1'
    · have hmh_live : MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) m' ∨
          ∃ F', (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆ F') m' :=
        Or.inr ⟨_, by framecalc using hm'⟩
      have hlcap_lt : lcap < 2 ^ 64 := by
        rcases hmh_live with h | ⟨_, h⟩
        · exact multiHeapInv_live_lt_pow64 h
            (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
        · obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
          exact multiHeapInv_live_lt_pow64 hmh
            (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
      have hzcap_lt : zcap < 2 ^ 64 := by
        rcases hmh_live with h | ⟨_, h⟩
        · exact multiHeapInv_live_lt_pow64 h (AllocMap.insert_self _ _ _)
        · obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
          exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
      let eo : LkHeapObj := { hdr := lkMkMpzHdr, cap := zcap, pay := .mpz 1#32 1#32 lp [n] lcap }
      have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp_ne, fun _ => ?_⟩
        exact ⟨by simp, by simp, by simp; omega, by omega⟩
      have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
      have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
        intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
      have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
        rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
      have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
        (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
        w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf heo_cs
        (fun ma ms md ls lc h => by
          dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
          exact ⟨by simp, by simp, fun _ => ⟨by simp, by simp⟩⟩)
        hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
        (Or.inr ⟨lp, lcap, by simp [eo, LkObjPayload.mpzBuf?, hlp_ne], hlp_ne, hlp_p, hlp_none,
          rfl⟩)
        (by
          have hm1 : (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆
            lkRtMetaMem rt { w.rm with
              liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m' := by
            dsimp only [eo]; framecalc using hm'
          exact hm1)
      have hnNe0 : n ≠ 0#64 := fun h => by
        subst h; exact hsm (by unfold lkMaxSmallNat; decide)
      refine hok p (H.insert p eo, raw) m' hp_ne
        ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
        ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, 1#32, 1#32, lp, [n], lcap,
          lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
          hlp_ne, by simp, by simp, by simpa using hnNe0, by simp [limbsVal]⟩)⟩
        hres.2.2

theorem limbsVal_eq_univLimbsToNat :
    ∀ ws : List (BitVec 64), limbsVal ws = univLimbsToNat (ws.map BitVec.toNat)
  | [] => rfl
  | w :: ws => by
    simp only [limbsVal_cons, List.map_cons, univLimbsToNat, limbsVal_eq_univLimbsToNat ws]

private theorem limbsVal_lt_pow64 : ∀ ws : List (BitVec 64), limbsVal ws < 2 ^ (64 * ws.length)
  | [] => by simp [limbsVal]
  | x :: xs => by
    have ih := limbsVal_lt_pow64 xs
    simp only [limbsVal_cons, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have hx := x.isLt
    have hmul : 2 ^ 64 * limbsVal xs + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * xs.length) := by
      have := Nat.mul_le_mul_left (2 ^ 64) (show limbsVal xs + 1 ≤ 2 ^ (64 * xs.length) by omega)
      simpa [Nat.mul_add] using this
    omega

theorem lkDecodeInv_alloc_mpz_limbs {rt src nl : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkAllocMpzLimbsObjSpec lkDecodeModel (rt, src, nl, ()) m Q X) :
    lkAllocMpzLimbsSpec (rt, src, nl, ()) m Q X := by
  dsimp only [lkAllocMpzLimbsObjSpec, lkDecodeModel] at hspec
  rcases hspec with ⟨ws, ⟨H, raw⟩, roots, R, hlen, hpos, hle, hm, hoom, hok⟩
  have hm0 : (lkDecodeInv rt (H, raw) roots ⋆ (array64 src ws ⋆ R)) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm0
  dsimp only at w hrl hnd hrc hwmem
  have hnotGt : ¬ lkMaxMpzLimbs < nl.toNat := by unfold lkMaxMpzLimbs; omega
  dsimp only [lkAllocMpzLimbsSpec]; rw [ite_eq_right hnotGt]
  refine ⟨w.regs, w.live, w.rm, ws, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by omega,
    by
      have hcomb : (w.mem ⋆ (array64 src ws ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m' hres => ?_⟩
  have htake : ws.take nl.toNat = ws := by rw [← hlen, List.take_length]
  rw [htake, limbsVal_eq_univLimbsToNat] at hres
  dsimp only [LkNatOut] at hres
  by_cases hsm : univLimbsToNat (ws.map BitVec.toNat) ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at hres
    rcases hres with ⟨rfl, regs', _, hm'⟩
    have hne := lkBox_ne_zero (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))
    have hsc := lkBox_isTaggedScalar (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))
    let w1 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
      { w with regs := regs' }
    refine hok _ (H, raw) m' hne (DecodeModel.PreservesRoots.refl _ _)
      ⟨hne, Or.inl (Or.inl ⟨hsm, rfl⟩)⟩ ?_
    have hm1' : (w1.mem ⋆ (array64 src ws ⋆ R)) m' := by
      dsimp only [LkDecodeZoneData.mem, w1]; framecalc using hm'
    have hpack : (lkDecodeInv rt (H, raw)
        (bagAdd (bagSingle (lkBox (BitVec.ofNat 64
          (univLimbsToNat (ws.map BitVec.toNat))))) roots) ⋆
        (array64 src ws ⋆ R)) m' :=
      sep_mono (fun _ hx => ⟨w1, fun q hq => by
        dsimp only [bagAdd, bagSingle] at hq
        by_cases hqb : q = lkBox (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat)))
        · subst hqb; exact Or.inr (Or.inl hsc)
        · rw [ite_eq_right hqb, Nat.zero_add] at hq; exact hrl q hq,
        hnd, fun q eo heo => by
        have hns := (w.objWf q eo (Or.inl heo)).2.1
        have hqb : q ≠ lkBox (BitVec.ofNat 64 (univLimbsToNat (ws.map BitVec.toNat))) :=
          fun heq => by rw [heq, hsc] at hns; cases hns
        have hb : bagAdd (bagSingle (lkBox (BitVec.ofNat 64
            (univLimbsToNat (ws.map BitVec.toNat)))))
            roots q = roots q := by simp only [bagAdd, bagSingle, ite_eq_right hqb, Nat.zero_add]
        rw [hb]; exact hrc q eo heo, hx⟩) hm1'
    framecalc using hpack
  · rw [ite_eq_right hsm] at hres
    rcases hres with ⟨rfl, regs', _, hm'⟩ |
      ⟨regs', lp, limbs, lcap, zcap, _, hp_ne, hp_sc, hp_al, hlp_ne, hlp_p, hlp_al,
       hlimLen, hlimPos, hlimTop, hlimVal, hlcapLe, hzcap24, hlp_none, hp_none, hm'⟩
    · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
      rw [bagAdd_empty_left]
      let w1 : LkDecodeZoneData rt H LkHeapMap.empty [] raw 0 AllocMap.empty :=
        { w with regs := regs' }
      have hm1' : (w1.mem ⋆ (array64 src ws ⋆ R)) m' := by
        dsimp only [LkDecodeZoneData.mem, w1]; framecalc using hm'
      have hpack : (lkDecodeInv rt (H, raw) roots ⋆ (array64 src ws ⋆ R)) m' :=
        sep_mono (fun _ hx => ⟨w1, hrl, hnd, hrc, hx⟩) hm1'
      framecalc using hpack
    · have hlimBound : limbs.length ≤ ws.length := by
        have h1 : limbsVal limbs = limbsVal ws := by rw [hlimVal, limbsVal_eq_univLimbsToNat]
        have hltPow : limbsVal ws < 2 ^ (64 * ws.length) := limbsVal_lt_pow64 ws
        have hgePow : 2 ^ (64 * (limbs.length - 1)) ≤ limbsVal limbs := by
          have aux : ∀ (ls : List (BitVec 64)), 0 < ls.length → ls[ls.length - 1]! ≠ 0#64 →
              2 ^ (64 * (ls.length - 1)) ≤ limbsVal ls := by
            intro ls
            induction ls with
            | nil => intro h; cases h
            | cons x xs ih =>
              cases xs with
              | nil =>
                intro _ htop
                simp only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.pow_zero,
                  limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
                have hx : x.toNat ≠ 0 := fun h0 => htop (by simpa using BitVec.eq_of_toNat_eq h0)
                omega
              | cons y ys =>
                intro _ htop
                have htop' : (y :: ys)[(y :: ys).length - 1]! ≠ 0#64 := by simpa using htop
                have h2 := ih (by simp) htop'
                simp only [List.length_cons, Nat.add_sub_cancel, limbsVal_cons] at h2 ⊢
                have heq : 64 * (ys.length + 1) = 64 + 64 * ys.length := by omega
                rw [heq, Nat.pow_add]
                have hmul := Nat.mul_le_mul_left (2 ^ 64) h2
                omega
          exact aux limbs hlimPos hlimTop
        rw [h1] at hgePow
        by_cases hle' : limbs.length ≤ ws.length
        · exact hle'
        · have hpow : 2 ^ (64 * ws.length) ≤ 2 ^ (64 * (limbs.length - 1)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hlimLt31 : limbs.length < 2 ^ 31 := by omega
      have hmh_live : ∃ F', (MultiHeapInv rt regs'
          (AllocMap.insert (AllocMap.insert w.live lp lcap) p zcap) ⋆ F') m' :=
        ⟨_, by framecalc using hm'⟩
      have hlcap_lt : lcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh
          (by rw [AllocMap.insert_ne _ hlp_p]; exact AllocMap.insert_self _ _ _)
      have hzcap_lt : zcap < 2 ^ 64 := by
        obtain ⟨_, h⟩ := hmh_live; obtain ⟨_, _, _, _, hmh, _⟩ := sep_iff.mp h
        exact multiHeapInv_live_lt_pow64 hmh (AllocMap.insert_self _ _ _)
      let eo : LkHeapObj :=
        { hdr := lkMkMpzHdr, cap := zcap,
          pay := .mpz (BitVec.ofNat 32 limbs.length) (BitVec.ofNat 32 limbs.length) lp limbs lcap }
      have hszToInt : (BitVec.ofNat 32 limbs.length).toInt.natAbs = limbs.length := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left (by omega)]; exact Int.natAbs_natCast _
      have heo_wf : eo.pay.Wf eo.hdr eo.cap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        refine ⟨by decide, hzcap24, by omega, fun h => absurd h hlp_ne, fun _ => ?_⟩
        refine ⟨hszToInt, ?_, hlcapLe, by omega⟩
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
      have heo_cs : LkObjCsSzWf eo := fun _ _ h => by cases h
      have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
        intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
      have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
        rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
      have hres := lkDecodeInv_insert_fresh (consumed := []) (eo := eo)
        (liveMpz' := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat)
        w hrl0 hnd hrc0 hp_ne hp_sc hp_al rfl heo_wf heo_cs
        (fun ma ms md ls lc h => by
          dsimp only [eo] at h; injection h with h1 h2 h3 h4 h5; subst h1; subst h2; subst h4
          refine ⟨hlimLt31, ?_, fun _ => ⟨?_, hlimPos⟩⟩
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hlimLt31
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        hp_none (fun _ _ _ => rfl) (fun _ hc => by simp [eo, LkObjPayload.children] at hc)
        (Or.inr ⟨lp, lcap, by simp [eo, LkObjPayload.mpzBuf?, hlp_ne], hlp_ne, hlp_p, hlp_none,
          rfl⟩)
        (by
          have hm1 : (MultiHeapInv rt regs' ((w.live.insert lp lcap).insert p zcap) ⋆
            lkRtMetaMem rt { w.rm with
              liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat } ⋆
            lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
            eo.atPtr p ⋆ lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
            (array64 src ws ⋆ R)) m' := by
            dsimp only [eo]; framecalc using hm'
          exact hm1)
      refine hok p (H.insert p eo, raw) m' hp_ne
        ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
        ⟨hp_ne, Or.inl (Or.inr ⟨by omega, eo, BitVec.ofNat 32 limbs.length,
          BitVec.ofNat 32 limbs.length, lp, limbs, lcap,
          lkHeapMap_insert_self _ _ _, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide, rfl,
          hlp_ne, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)],
          hlimPos, hlimTop, hlimVal⟩)⟩
        (by have h22 := hres.2.2; framecalc using h22)

theorem lkDecodeInv_rh_regular {rt : BitVec 64} {hh : BitVec 32} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (hspec : lkRhRegularObjSpec lkDecodeModel (rt, hh, ()) m Q X) :
    lkRhMkRegularSpec (rt, hh, ()) m Q X := by
  dsimp only [lkRhRegularObjSpec, lkDecodeModel] at hspec
  rcases hspec with ⟨⟨H, raw⟩, roots, R, hm, hoom, hok⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  dsimp only [lkRhMkRegularSpec]
  refine ⟨w.regs, w.live, w.rm, lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R,
    by
      have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
      dsimp only [LkDecodeZoneData.mem] at hcomb; framecalc using hcomb,
    fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, _, hm'⟩ |
    ⟨regs', cap, _, hp_ne, hp_al, hp_sc, h16, _, hp_none, hm'⟩
  · refine hoom (H, raw) bagEmpty m' (DecodeModel.PreservesRoots.refl _ _) ?_
    rw [bagAdd_empty_left]
    have hm1' : (w.mem ⋆ R) m' := by dsimp only [LkDecodeZoneData.mem]; framecalc using hm'
    exact sep_mono (fun _ hx => ⟨w, hrl, hnd, hrc, hx⟩) hm1'
  · have hrl0 : ∀ q, 0 < bagAdd (bagOfPtrList []) roots q → LkDecodeLiveAt H q := by
      intro q hq; rw [bagOfPtrList, bagAdd_empty_left] at hq; exact hrl q hq
    have hrc0 : LkDecodeRcCons H w.addrs (bagAdd (bagOfPtrList []) roots) := by
      rw [bagOfPtrList, bagAdd_empty_left]; exact hrc
    have hscLen : (scalarToBytes i32 hh).length = 4 := scalarToBytes_length i32 hh
    have hcellEq : cell (t := i32) (p + 8#64) hh = bytes (p + 8#64) (scalarToBytes i32 hh) := rfl
    have hres := lkDecodeInv_alloc_ctor (consumed := []) (objs := []) (sc := scalarToBytes i32 hh)
      (tag := 2) (cap := cap) w hrl0 hnd hrc0 (by decide) (by decide) (by rw [hscLen]; decide)
      hp_ne hp_sc hp_al (by rw [List.length_nil, hscLen]; exact h16) hp_none
      (fun _ _ _ => rfl) (fun _ hc => by cases hc)
      (by
        have hm1 : (MultiHeapInv rt regs' (AllocMap.insert w.live p cap) ⋆
          lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 ([] : List (BitVec 64)).length
            (scalarToBytes i32 hh).length) ⋆
          array64 (p + 8#64) [] ⋆
          bytes (p + BitVec.ofNat 64 (8 + ([] : List (BitVec 64)).length * 8))
            (scalarToBytes i32 hh) ⋆
          region (p + BitVec.ofNat 64 (8 + ([] : List (BitVec 64)).length * 8 +
              (scalarToBytes i32 hh).length))
            (cap - (8 + ([] : List (BitVec 64)).length * 8 + (scalarToBytes i32 hh).length)) ⋆
          lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R) m' := by
          simp only [List.length_nil, hscLen, Nat.zero_mul, Nat.add_zero, array64,
            show (8 : Nat) + 4 = 12 by decide]
          rw [← hcellEq]; framecalc using hm'
        exact hm1)
    let eoRh : LkHeapObj :=
      { hdr := lkMkCtorHdr 2 ([] : List (BitVec 64)).length (scalarToBytes i32 hh).length
      , cap := cap, pay := .ctor [] (scalarToBytes i32 hh) }
    exact hok p (H.insert p eoRh, raw) m' hp_ne
      ⟨fun q v _ hd => lkDecodeDenNz_mono hres.2.1 hd, fun _ _ _ h => h⟩
      ⟨hp_ne, hres.2.2.1⟩ hres.2.2.2

/-- In-place linear update for `lk_induct_val_finish` (`o ≠ 0`, `o.hdr.rc = 1#32` via
`LkInductValPartialLive`): overwrites slot 5 (`1#64 ↦ nn`) and bytes `+56..+62` (`flags`),
transferring `bagSingle nn` into `internalRefs`, preserving `LkDecodeRcCons` and ALL `rest`! -/
theorem lkDecodeInv_induct_val_finish_live {rt o nn : BitVec 64} {fl : BitVec 32}
    {H : LkHeapMap} {raw : RawMap} {rest : Bag} {cv : LkConstantVal} {np nidx nnM : Nat}
    {all ctors : List LkName} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hoNe : o ≠ 0#64)
    (hpart : LkInductValPartialLive H o cv np nidx all ctors)
    (hnn : lkDecodeDenNz (H, raw) nn (.nat nnM))
    (hm : (lkDecodeInv rt (H, raw) (bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest)) ⋆ R) m)
    (hk : ∀ (H' : LkHeapMap) (m' : Mem 64),
      lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest →
      let f := fl.toNat
      let iv : LkInductiveVal :=
        { toConstantVal := cv, numParams := np, numIndices := nidx, all := all, ctors := ctors
        , numNested := nnM
        , isRec := (f &&& 1) != 0, isUnsafe := (f &&& 2) != 0
        , isImpredicative := (f &&& 4) != 0, isK := (f &&& 8) != 0
        , hasProjections := (f &&& 16) != 0, hasEta := (f &&& 32) != 0
        , hasLargeElim := (f &&& 64) != 0, isReflexive := false }
      lkDecodeDenNz (H', raw) o (.inductVal iv) →
      (lkDecodeInv rt (H', raw) (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m') :
    lkInductValFinishSpec (rt, o, nn, fl, ()) m Q X := by
  rcases hpart with ⟨eo, cvp, npp, nip, ap, ctp, _, hns, hHo, hrc1, htag, hoth, hpay,
    hcv, hnp, hni, hall, hcts⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
  have hwf_o := w.objWf o eo (Or.inl hHo)
  have hrc_o := hrc o eo hHo
  have ⟨hrest_o, hnn_ne_o, hir_o⟩ :
      rest o = 0 ∧ nn ≠ o ∧ internalRefsAux H o w.addrs = 0 := by
    rcases hrc_o with hst | ⟨heq, _, _⟩
    · rw [hrc1] at hst; cases hst
    · rw [hrc1] at heq; simp only [bagAdd, bagSingle, ite_true] at heq
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [h1] at heq
      refine ⟨by omega, fun h => by subst h; simp at heq; omega, by omega⟩
  have hsplit := lkHeapObjsMem_split_mem H w.nd ho_mem hHo
  have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
  dsimp only [LkDecodeZoneData.mem] at hcomb
  rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
  rw [hpay] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
  have ha6 : array64 (o + 8#64) [cvp, npp, nip, ap, ctp, 1#64] =
      (cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
       cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) ctp ⋆ cell64 (o + 48#64) 1#64) := by
    simp only [array64, sep_emp,
      show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
      show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
      show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
      show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
      show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  have hb7 : bytes (o + 56#64) [0, 0, 0, 0, 0, 0, 0] =
      (cell (t := i8) (o + 56#64) 0#8 ⋆ cell (t := i8) (o + 57#64) 0#8 ⋆
       cell (t := i8) (o + 58#64) 0#8 ⋆ cell (t := i8) (o + 59#64) 0#8 ⋆
       cell (t := i8) (o + 60#64) 0#8 ⋆ cell (t := i8) (o + 61#64) 0#8 ⋆
       cell (t := i8) (o + 62#64) 0#8) := by
    have h := array_i8_eq_bytes (o + 56#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] (by decide)
    change array (t := i8) (o + 56#64) [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] =
      bytes (o + 56#64) [0, 0, 0, 0, 0, 0, 0] at h
    rw [← h]; simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
      show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
      show o + 57#64 + 1#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
      show o + 58#64 + 1#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
      show o + 59#64 + 1#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
      show o + 60#64 + 1#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
      show o + 61#64 + 1#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
  simp only [List.length_cons, List.length_nil] at hcomb
  rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6, hb7] at hcomb
  dsimp only [lkInductValFinishSpec]; rw [ite_eq_right hoNe]
  let Frest : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆
    cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
    cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) ctp ⋆
    region (o + BitVec.ofNat 64 (8 + 6 * 8 + 7)) (eo.cap - (8 + 6 * 8 + 7)) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R
  refine ⟨1#64, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, Frest,
    by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
  let bfl (k : Nat) : UInt8 := if (fl.toNat &&& (2 ^ k)) != 0 then 1 else 0
  have hbEq : ∀ k : Nat, k ≤ 6 →
      UInt8.ofBitVec (((fl >>> BitVec.ofNat 32 k) &&& 1#32).setWidth 8) = bfl k := by
    intro k hk
    have hpow : (fl.toNat &&& 2 ^ k) = if fl.toNat / 2 ^ k % 2 = 1 then 2 ^ k else 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hm : fl.toNat / 2 ^ i % 2 = 1
        · simp [hm]
        · simp [hm]
      · have hne : k ≠ i := Ne.symm hik
        by_cases hm : fl.toNat / 2 ^ k % 2 = 1
        · simp [hm, hne]
        · simp [hm, hne]
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    dsimp only [bfl]
    rw [UInt8.toBitVec_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, hpow]
    have hmod2 : fl.toNat / 2 ^ k % 2 = 0 ∨ fl.toNat / 2 ^ k % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1, bne_iff_ne]
  let sc' : List UInt8 := [bfl 0, bfl 1, bfl 2, bfl 3, bfl 4, bfl 5, bfl 6]
  let eo' : LkHeapObj :=
    { eo with pay := .ctor [cvp, npp, nip, ap, ctp, nn] sc' }
  let H' : LkHeapMap := H.insert o eo'
  have heo'_wf : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_o.2.2.2.2.2.1; rw [hpay] at h0; simpa [eo', sc', LkObjPayload.Wf] using h0
  have heo'_cs : LkObjCsSzWf eo' := fun objs' sc0 hp => by
    dsimp only [eo'] at hp; injection hp with h1 h2; subst h1; subst h2
    have h0 := hwf_o.2.2.2.2.2.2.1 _ _ hpay; simpa [sc'] using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_mem (lkHeapMap_insert_self _ _ _)
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqo : q = o
        · subst hqo; simp [H', lkHeapMap_insert_self, ho_mem]
        · simp [H', lkHeapMap_insert_ne _ hqo, w.domH q],
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        have hqo : q ≠ o := fun heq => by subst heq; rw [hHo] at h1; cases h1
        refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact h1, h2, h3,
          fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · dsimp only [H'] at hH
          by_cases hro' : r = o
          · subst hro'; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            simp [eo', LkObjPayload.mpzBuf?] at hmb
          · rw [lkHeapMap_insert_ne _ hro'] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · exact h4 r obj lc (Or.inr hQ) hmb,
      objWf := fun q obj hqo => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1, hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, heo'_wf,
              heo'_cs, fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
          · rw [lkHeapMap_insert_ne _ hqo'] at h1; exact w.objWf q obj (Or.inl h1)
        · exact w.objWf q obj (Or.inr h2),
      mpzWf := fun q obj ma ms md ls lc hqo hpay' => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            simp [eo'] at hpay'
          · rw [lkHeapMap_insert_ne _ hqo'] at h1
            exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay'
        · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay',
      liveDom := fun q => by
        rw [w.liveDom q]
        refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · by_cases hro : r = o
            · subst hro; rw [hHo, Option.some.injEq] at h1; subst h1
              rw [hpay] at hmb; simp [LkObjPayload.mpzBuf?] at hmb
            · exact ⟨r, obj, lc,
                Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hro]; exact h1), hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · dsimp only [H'] at h1
            by_cases hro : r = o
            · subst hro; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              simp [eo', LkObjPayload.mpzBuf?] at hmb
            · rw [lkHeapMap_insert_ne _ hro] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
  -- `o` is unreachable from any pointer `≠ o` (since `internalRefsAux H o w.addrs = 0`)!
  have hS_closed : HeapClosed H (fun q => q ≠ o) := by
    intro q r hqo hstep heq; subst heq
    rcases hstep with ⟨_, objs, _, ⟨_, _, ⟨oq, hoq, _, _, hpq⟩ | ⟨_, hp, _⟩⟩, hro⟩ |
        ⟨elems, ⟨_, _, ⟨oq, _, hoq, _, hpq⟩ | ⟨_, _, _, hp, _⟩⟩, hro⟩
    · have hpos := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq
        (by rw [hpq]; exact hro)
      omega
    · cases hp
    · have hpos := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq
        (by rw [hpq]; exact hro)
      omega
    · cases hp
  have hleOn : LkHeapLeOn (fun q => q ≠ o) H H' :=
    lkHeapLeOn_of_insert_outside (fun h => h rfl)
  have hrl' : ∀ q, 0 < bagAdd (bagSingle o) rest q → LkDecodeLiveAt H' q := by
    intro q hq
    dsimp only [bagAdd, bagSingle] at hq
    by_cases hqo : q = o
    · subst hqo; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
    · rw [ite_eq_right hqo, Nat.zero_add] at hq
      rcases hrl q (bagAdd_pos_right (bagAdd_pos_right hq)) with rfl | hsc | ⟨oq, hoq⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oq, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact hoq⟩)
  have hnoD' : LkDecodeNoDangling H' := by
    intro q obj hq c hc
    have h0 : LkDecodeLiveAt H c := by
      dsimp only [H'] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        simp only [eo', LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact hnd o eo hHo c (by rw [hpay]; simp [LkObjPayload.children])
        · exact lkDecodeDen_liveAt hnn.2
      · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hnd q obj hq c hc
    rcases h0 with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hco : c = o
      · subst c; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨oc, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hco]; exact hoc⟩)
  have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) rest) := by
    intro q obj hq
    have hir_er : internalRefsAux H' q (w.addrs.erase o) = internalRefsAux H q (w.addrs.erase o) :=
      internalRefsAux_congr fun r hr => lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hr) eo'
    have hspH := internalRefsAux_split_mem (H := H) (p := q) w.nd ho_mem hHo
    have hspH' := internalRefsAux_split_mem (H := H') (p := q) w.nd ho_mem
      (lkHeapMap_insert_self _ _ _)
    dsimp only [H'] at hq
    by_cases hqo : q = o
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      right
      have hcnt0 : countPtr o eo.pay.children = 0 := by omega
      have her0 : internalRefsAux H o (w.addrs.erase o) = 0 := by omega
      have hcnt' : countPtr o eo'.pay.children = 0 := by
        rw [hpay] at hcnt0; simp only [LkObjPayload.children, countPtr] at hcnt0
        simp only [eo', LkObjPayload.children, countPtr, ite_eq_right hnn_ne_o]; omega
      rw [hspH', hir_er, her0, hcnt']
      simp only [eo', hrc1, bagAdd, bagSingle, ite_true, hrest_o]; decide
    · rw [lkHeapMap_insert_ne _ hqo] at hq
      have hwf_q := w.objWf q obj (Or.inl hq)
      have h1ne : (1#64 : BitVec 64) ≠ q := fun heq => by
        rw [← heq] at hwf_q; exact Bool.noConfusion hwf_q.2.1
      have hdiff : countPtr q eo'.pay.children =
          (if nn = q then 1 else 0) + countPtr q eo.pay.children := by
        rw [hpay]; simp only [eo', LkObjPayload.children, countPtr, ite_eq_right h1ne]; omega
      have hsum : bagAdd (bagSingle o) rest q + internalRefsAux H' q w.addrs =
          bagAdd (bagSingle o) (bagAdd (bagSingle nn) rest) q + internalRefsAux H q w.addrs := by
        rw [hspH', hspH, hir_er, hdiff]
        simp only [bagAdd, bagSingle, ite_eq_right hqo, Nat.zero_add]
        by_cases hqn : q = nn
        · subst hqn; simp; omega
        · simp [hqn, Ne.symm hqn]
      rw [hsum]; exact hrc q obj hq
  have hPres : lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest := by
    refine ⟨fun q v hq hd => ?_, fun _ _ _ h => h⟩
    have hqo : q ≠ o := fun heq => by rw [heq] at hq; omega
    dsimp only [lkDecodeModel] at hd ⊢
    exact lkDecodeDenNz_mono_on (st := (H, raw)) (st' := (H', raw)) hleOn hS_closed hqo hd
  have hcv' : cv.Realizes H' LkPersistMap.empty cvp :=
    liveCValIn_mono_on hleOn hS_closed (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children])
      omega) hcv
  have hnp' : LiveNatIn H' npp np :=
    liveNatIn_mono_on hleOn (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children])
      omega) hnp
  have hni' : LiveNatIn H' nip nidx :=
    liveNatIn_mono_on hleOn (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children])
      omega) hni
  have hall' : LiveLpsIn H' ap all :=
    liveLpsIn_mono_on hleOn hS_closed (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children])
      omega) hall
  have hcts' : LiveLpsIn H' ctp ctors :=
    liveLpsIn_mono_on hleOn hS_closed (fun heq => by
      have := internalRefsAux_pos_of_child (p := o) ho_mem hHo
        (by rw [hpay, ← heq]; simp [LkObjPayload.children])
      omega) hcts
  have hnn' : LiveNatIn H' nn nnM := liveNatIn_mono_on hleOn hnn_ne_o hnn.2
  have hct' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, npp, nip, ap, ctp, nn] sc' :=
    ⟨hoNe, hns, Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, by simp [eo', htag],
      by simp [eo', hoth], rfl⟩⟩
  have hm1' : (w'.mem ⋆ R) m' := by
    dsimp only [LkDecodeZoneData.mem, w']; rw [hsplit', ← hcongr]
    unfold LkHeapObj.atPtr LkObjPayload.atPtr eo'; dsimp only
    have ha6' : array64 (o + 8#64) [cvp, npp, nip, ap, ctp, nn] =
        (cell64 (o + 8#64) cvp ⋆ cell64 (o + 16#64) npp ⋆ cell64 (o + 24#64) nip ⋆
         cell64 (o + 32#64) ap ⋆ cell64 (o + 40#64) ctp ⋆ cell64 (o + 48#64) nn) := by
      simp only [array64, sep_emp,
        show o + 8#64 + 8 = o + 16#64 by rw [BitVec.add_assoc]; rfl,
        show o + 16#64 + 8 = o + 24#64 by rw [BitVec.add_assoc]; rfl,
        show o + 24#64 + 8 = o + 32#64 by rw [BitVec.add_assoc]; rfl,
        show o + 32#64 + 8 = o + 40#64 by rw [BitVec.add_assoc]; rfl,
        show o + 40#64 + 8 = o + 48#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    have hb7' : bytes (o + 56#64) sc' =
        (cell (t := i8) (o + 56#64) ((fl &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 57#64) (((fl >>> 1#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 58#64) (((fl >>> 2#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 59#64) (((fl >>> 3#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 60#64) (((fl >>> 4#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 61#64) (((fl >>> 5#32) &&& 1#32).setWidth 8) ⋆
         cell (t := i8) (o + 62#64) (((fl >>> 6#32) &&& 1#32).setWidth 8)) := by
      have h := array_i8_eq_bytes (o + 56#64)
        [((fl &&& 1#32).setWidth 8), (((fl >>> 1#32) &&& 1#32).setWidth 8),
         (((fl >>> 2#32) &&& 1#32).setWidth 8), (((fl >>> 3#32) &&& 1#32).setWidth 8),
         (((fl >>> 4#32) &&& 1#32).setWidth 8), (((fl >>> 5#32) &&& 1#32).setWidth 8),
         (((fl >>> 6#32) &&& 1#32).setWidth 8)] (by simp)
      have hmEq : [((fl &&& 1#32).setWidth 8), (((fl >>> 1#32) &&& 1#32).setWidth 8),
          (((fl >>> 2#32) &&& 1#32).setWidth 8), (((fl >>> 3#32) &&& 1#32).setWidth 8),
          (((fl >>> 4#32) &&& 1#32).setWidth 8), (((fl >>> 5#32) &&& 1#32).setWidth 8),
          (((fl >>> 6#32) &&& 1#32).setWidth 8)].map UInt8.ofBitVec = sc' := by
        simp only [List.map_cons, List.map_nil, sc']
        have h0 := hbEq 0 (by decide)
        rw [show fl >>> BitVec.ofNat 32 0 = fl by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.ushiftRight_eq']] at h0
        rw [h0, hbEq 1 (by decide), hbEq 2 (by decide), hbEq 3 (by decide),
          hbEq 4 (by decide), hbEq 5 (by decide), hbEq 6 (by decide)]
      rw [hmEq] at h; rw [← h]
      simp only [array, sep_emp, show BitVec.ofNat 64 i8.bytes = 1#64 from rfl,
        show o + 56#64 + 1#64 = o + 57#64 by rw [BitVec.add_assoc]; rfl,
        show o + 57#64 + 1#64 = o + 58#64 by rw [BitVec.add_assoc]; rfl,
        show o + 58#64 + 1#64 = o + 59#64 by rw [BitVec.add_assoc]; rfl,
        show o + 59#64 + 1#64 = o + 60#64 by rw [BitVec.add_assoc]; rfl,
        show o + 60#64 + 1#64 = o + 61#64 by rw [BitVec.add_assoc]; rfl,
        show o + 61#64 + 1#64 = o + 62#64 by rw [BitVec.add_assoc]; rfl]; ac_rfl
    simp only [List.length_cons, List.length_nil, sc']
    rw [show BitVec.ofNat 64 (8 + 6 * 8) = 56#64 by decide, ha6', hb7']
    dsimp only [Frest] at hm'; framecalc using hm'
  exact hk H' m' hPres ⟨hoNe, rfl, cvp, npp, nip, ap, ctp, nn, hct', hcv', hnp', hni', hall',
    hcts', hnn'⟩ (sep_mono (fun _ hx => ⟨w', hrl', hnoD', hrc', hx⟩) hm1')

/-- In-place linear update for `lk_ctor_val_set_unsafe` (`o ≠ 0`, `o.hdr.rc = 1#32` via
`LkCtorValPartialLive`): overwrites byte `+48` (`isUnsafe`), preserving `LkDecodeRcCons` and ALL
`rest`! -/
theorem lkDecodeInv_ctor_val_set_unsafe_live {rt o : BitVec 64} {iu : BitVec 32}
    {H : LkHeapMap} {raw : RawMap} {rest : Bag} {cv : LkConstantVal} {ind : LkName}
    {cidx np nf : Nat} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hoNe : o ≠ 0#64)
    (hpart : LkCtorValPartialLive H o cv ind cidx np nf)
    (hm : (lkDecodeInv rt (H, raw) (bagAdd (bagSingle o) rest) ⋆ R) m)
    (hk : ∀ (H' : LkHeapMap) (m' : Mem 64),
      lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest →
      lkDecodeDenNz (H', raw) o (.ctorVal ⟨cv, ind, cidx, np, nf, iu ≠ 0#32⟩) →
      (lkDecodeInv rt (H', raw) (bagAdd (bagSingle o) rest) ⋆ R) m' → Q (o, ()) m') :
    lkCtorValSetUnsafeSpec (o, iu, ()) m Q X := by
  rcases hpart with ⟨eo, cvp, indp, cidxp, npp, nfp, _, hns, hHo, hrc1, htag, hoth, hpay,
    hcv, hind, hcidx, hnp, hnf⟩
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hR⟩ := sep_iff.mp hm
  dsimp only at w hrl hnd hrc hwmem
  have ho_mem : o ∈ w.addrs := (w.domH o).mp ⟨eo, hHo⟩
  have hwf_o := w.objWf o eo (Or.inl hHo)
  have ⟨hrest_o, hir_o⟩ : rest o = 0 ∧ internalRefsAux H o w.addrs = 0 := by
    rcases hrc o eo hHo with hst | ⟨heq, _, _⟩
    · rw [hrc1] at hst; cases hst
    · rw [hrc1] at heq; simp only [bagAdd, bagSingle, ite_true] at heq
      have h1 : (1#32 : BitVec 32).toNat = 1 := rfl; rw [h1] at heq; omega
  have hsplit := lkHeapObjsMem_split_mem H w.nd ho_mem hHo
  have hcomb : (w.mem ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hR⟩
  dsimp only [LkDecodeZoneData.mem] at hcomb
  rw [hsplit] at hcomb; unfold LkHeapObj.atPtr at hcomb
  rw [hpay] at hcomb; unfold LkObjPayload.atPtr at hcomb; dsimp only at hcomb
  simp only [List.length_cons, List.length_nil] at hcomb
  rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide,
    univ_bytes_singleton_eq_cell (o + 48#64) 0] at hcomb
  dsimp only [lkCtorValSetUnsafeSpec]; rw [ite_eq_right hoNe]
  let Frest : Mem 64 → Prop :=
    LeanObjHdr.bytesRep.atPtr o eo.hdr ⋆ array64 (o + 8#64) [cvp, indp, cidxp, npp, nfp] ⋆
    region (o + BitVec.ofNat 64 (8 + 5 * 8 + 1)) (eo.cap - (8 + 5 * 8 + 1)) ⋆
    MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
    lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem H (w.addrs.erase o) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ R
  refine ⟨0#8, Frest, by dsimp only [Frest]; framecalc using hcomb, fun m' hm' => ?_⟩
  let biu : UInt8 := if decide (iu ≠ 0#32) then 1 else 0
  let eo' : LkHeapObj := { eo with pay := .ctor [cvp, indp, cidxp, npp, nfp] [biu] }
  let H' : LkHeapMap := H.insert o eo'
  have hchSame : eo'.pay.children = eo.pay.children := by rw [hpay]; rfl
  have heo'_wf : eo'.pay.Wf eo'.hdr eo'.cap := by
    have h0 := hwf_o.2.2.2.2.2.1; rw [hpay] at h0; simpa [eo', LkObjPayload.Wf] using h0
  have heo'_cs : LkObjCsSzWf eo' := fun objs' sc0 hp => by
    dsimp only [eo'] at hp; injection hp with h1 h2; subst h1; subst h2
    have h0 := hwf_o.2.2.2.2.2.2.1 _ _ hpay; simpa using h0
  have hcongr := lkHeapObjsMem_congr (w.addrs.erase o) fun q hq =>
    (lkHeapMap_insert_ne H (ne_of_mem_erase_nodup w.nd hq) eo').symm
  have hsplit' := lkHeapObjsMem_split_mem H' w.nd ho_mem (lkHeapMap_insert_self _ _ _)
  let w' : LkDecodeZoneData rt H' LkHeapMap.empty [] raw 0 AllocMap.empty :=
    { w with
      disjHQ := fun _ => Or.inr rfl,
      domH := fun q => by
        by_cases hqo : q = o
        · subst hqo; simp [H', lkHeapMap_insert_self, ho_mem]
        · simp [H', lkHeapMap_insert_ne _ hqo, w.domH q],
      rawDisj := fun q c hqc => by
        have ⟨h1, h2, h3, h4⟩ := w.rawDisj q c hqc
        have hqo : q ≠ o := fun heq => by subst heq; rw [hHo] at h1; cases h1
        refine ⟨by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact h1, h2, h3,
          fun r obj lc hro hmb => ?_⟩
        rcases hro with hH | hQ
        · dsimp only [H'] at hH
          by_cases hro' : r = o
          · subst hro'; rw [lkHeapMap_insert_self, Option.some.injEq] at hH; subst hH
            simp [eo', LkObjPayload.mpzBuf?] at hmb
          · rw [lkHeapMap_insert_ne _ hro'] at hH; exact h4 r obj lc (Or.inl hH) hmb
        · exact h4 r obj lc (Or.inr hQ) hmb,
      objWf := fun q obj hqo => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hwf_o.1, hwf_o.2.1, hwf_o.2.2.1, hwf_o.2.2.2.1, hwf_o.2.2.2.2.1, heo'_wf,
              heo'_cs, fun _ _ h => by simp [eo', LkObjPayload.mpzBuf?] at h⟩
          · rw [lkHeapMap_insert_ne _ hqo'] at h1; exact w.objWf q obj (Or.inl h1)
        · exact w.objWf q obj (Or.inr h2),
      mpzWf := fun q obj ma ms md ls lc hqo hpay' => by
        rcases hqo with h1 | h2
        · dsimp only [H'] at h1
          by_cases hqo' : q = o
          · subst hqo'; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            simp [eo'] at hpay'
          · rw [lkHeapMap_insert_ne _ hqo'] at h1
            exact w.mpzWf q obj ma ms md ls lc (Or.inl h1) hpay'
        · exact w.mpzWf q obj ma ms md ls lc (Or.inr h2) hpay',
      liveDom := fun q => by
        rw [w.liveDom q]
        refine or5_congr Iff.rfl Iff.rfl Iff.rfl Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · by_cases hro : r = o
            · subst hro; rw [hHo, Option.some.injEq] at h1; subst h1
              rw [hpay] at hmb; simp [LkObjPayload.mpzBuf?] at hmb
            · exact ⟨r, obj, lc,
                Or.inl (by dsimp only [H']; rw [lkHeapMap_insert_ne _ hro]; exact h1), hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩
        · rintro ⟨r, obj, lc, h1 | h2, hmb⟩
          · dsimp only [H'] at h1
            by_cases hro : r = o
            · subst hro; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
              simp [eo', LkObjPayload.mpzBuf?] at hmb
            · rw [lkHeapMap_insert_ne _ hro] at h1; exact ⟨r, obj, lc, Or.inl h1, hmb⟩
          · exact ⟨r, obj, lc, Or.inr h2, hmb⟩ }
  have hS_closed : HeapClosed H (fun q => q ≠ o) := by
    intro q r hqo hstep heq; subst heq
    rcases hstep with ⟨_, objs, _, ⟨_, _, ⟨oq, hoq, _, _, hpq⟩ | ⟨_, hp, _⟩⟩, hro⟩ |
        ⟨elems, ⟨_, _, ⟨oq, _, hoq, _, hpq⟩ | ⟨_, _, _, hp, _⟩⟩, hro⟩
    · have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq (by rw [hpq]; exact hro)
      omega
    · cases hp
    · have := internalRefsAux_pos_of_child ((w.domH q).mp ⟨oq, hoq⟩) hoq (by rw [hpq]; exact hro)
      omega
    · cases hp
  have hleOn : LkHeapLeOn (fun q => q ≠ o) H H' := lkHeapLeOn_of_insert_outside (fun h => h rfl)
  have hchEq : ∀ q, internalRefsAux H' q w.addrs = internalRefsAux H q w.addrs := fun q =>
    internalRefsAux_congr_children fun r _ => by
      dsimp only [H']
      by_cases hro : r = o
      · subst r; rw [lkHeapMap_insert_self, hHo]; exact congrArg some hchSame
      · rw [lkHeapMap_insert_ne _ hro]
  have hrl' : ∀ q, 0 < bagAdd (bagSingle o) rest q → LkDecodeLiveAt H' q := by
    intro q hq
    rcases hrl q hq with rfl | hsc | ⟨oq, hoq⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hqo : q = o
      · subst q; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨oq, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hqo]; exact hoq⟩)
  have hnoD' : LkDecodeNoDangling H' := by
    intro q obj hq c hc
    have h0 : LkDecodeLiveAt H c := by
      dsimp only [H'] at hq
      by_cases hqo : q = o
      · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
        exact hnd o eo hHo c (hchSame ▸ hc)
      · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hnd q obj hq c hc
    rcases h0 with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hco : c = o
      · subst c; exact Or.inr (Or.inr ⟨eo', lkHeapMap_insert_self _ _ _⟩)
      · exact Or.inr (Or.inr ⟨oc, by dsimp only [H']; rw [lkHeapMap_insert_ne _ hco]; exact hoc⟩)
  have hrc' : LkDecodeRcCons H' w.addrs (bagAdd (bagSingle o) rest) := by
    intro q obj hq; rw [hchEq q]; dsimp only [H'] at hq
    by_cases hqo : q = o
    · subst q; rw [lkHeapMap_insert_self, Option.some.injEq] at hq; subst hq
      exact hrc o eo hHo
    · rw [lkHeapMap_insert_ne _ hqo] at hq; exact hrc q obj hq
  have hPres : lkDecodeModel.PreservesRoots (H, raw) (H', raw) rest := by
    refine ⟨fun q v hq hd => ?_, fun _ _ _ h => h⟩
    have hqo : q ≠ o := fun heq => by subst heq; omega
    dsimp only [lkDecodeModel] at hd ⊢
    exact lkDecodeDenNz_mono_on (st := (H, raw)) (st' := (H', raw)) hleOn hS_closed hqo hd
  have hch_ne : ∀ c ∈ [cvp, indp, cidxp, npp, nfp], c ≠ o := fun c hc heq => by
    subst heq; have := internalRefsAux_pos_of_child ho_mem hHo (by rw [hpay]; exact hc); omega
  have hct' : LkTwoZoneCtor H' LkPersistMap.empty o 0 [cvp, indp, cidxp, npp, nfp] [biu] :=
    ⟨hoNe, hns, Or.inl ⟨eo', lkHeapMap_insert_self _ _ _, by simp [eo', htag],
      by simp [eo', hoth], rfl⟩⟩
  have hbiuCell : cell (t := i8) (o + 48#64) (if iu ≠ 0#32 then 1#8 else 0#8) =
      bytes (o + 48#64) [biu] := by
    rw [univ_bytes_singleton_eq_cell]; congr 1; by_cases h : iu ≠ 0#32 <;> simp [biu, h]
  have hm1' : (w'.mem ⋆ R) m' := by
    dsimp only [LkDecodeZoneData.mem, w']; rw [hsplit', ← hcongr]
    unfold LkHeapObj.atPtr LkObjPayload.atPtr eo'; dsimp only
    simp only [List.length_cons, List.length_nil]
    rw [show BitVec.ofNat 64 (8 + 5 * 8) = 48#64 by decide, ← hbiuCell]
    dsimp only [Frest] at hm'; framecalc using hm'
  exact hk H' m' hPres ⟨hoNe, cvp, indp, cidxp, npp, nfp, hct',
    liveCValIn_mono_on hleOn hS_closed (hch_ne _ (by simp)) hcv,
    liveNameIn_mono_on hleOn hS_closed (hch_ne _ (by simp)) hind,
    liveNatIn_mono_on hleOn (hch_ne _ (by simp)) hcidx,
    liveNatIn_mono_on hleOn (hch_ne _ (by simp)) hnp,
    liveNatIn_mono_on hleOn (hch_ne _ (by simp)) hnf⟩
    (sep_mono (fun _ hx => ⟨w', hrl', hnoD', hrc', hx⟩) hm1')

/-! ## 4. Non-Separating Read-Only View Extractors from `lkDecodeInv` -/

private theorem bytes_scalarToBytes_i64_eq (p v : BitVec 64) :
    bytes p (scalarToBytes i64 v) = cell64 p v := by
  unfold bytes cell64 scalarToBytes toBits; rfl

private theorem lkUnbox_lkBox_small {n : Nat} (hsm : n ≤ lkMaxSmallNat) :
    lkUnbox (lkBox (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  unfold lkMaxSmallNat at hsm
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold lkUnbox lkBox
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have h1bit : (1#64 : BitVec 64).getLsbD (1 + i) = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega : 1 + i ≠ 0))]
  rw [h1bit, Bool.or_false]
  by_cases h63 : i < 63
  · simp; omega
  · have h63eq : i = 63 := by omega
    have hlt63 : n < 2 ^ 63 := by omega
    rw [h63eq]; simp only [show ¬ (1 + 63 < 64) by decide]
    symm
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt63]

theorem lkDecodeInv_obj_sep {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {o : LkHeapObj}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (ho : st.1 p = some o) :
    ∃ F : Mem 64 → Prop, (o.atPtr p ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, hinv, hR⟩ := sep_iff.mp hm
  obtain ⟨Fds, hcore⟩ := lkDecodeInv_to_liveHeapInvCore hinv
  have h1 : (LkLiveHeapInvCore rt st.1 ⋆ (Fds ⋆ Eq m2)) m := by
    have h0 : ((LkLiveHeapInvCore rt st.1 ⋆ Fds) ⋆ Eq m2) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hcore, rfl⟩
    framecalc using h0
  exact lkLiveHeapInv_obj_sep (lkLiveHeapInv_of_core h1) ho

theorem lkDecodeInv_mpzWf {rt : BitVec 64} {st : DecodeSt} {roots : Bag} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (lkDecodeInv rt st roots ⋆ R) m) : LkDecodeMpzWf st.1 := by
  obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
  intro p o ma ms md ls lc ho hpay; exact w.mpzWf p o ma ms md ls lc (Or.inl ho) hpay

theorem lkDecodeInv_nameHashAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {nm : LkName}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hnm : LiveNameIn st.1 p nm) :
    lkNameHashAt p nm.hash m := by
  cases nm with
  | anonymous => rw [hnm]; rfl
  | str pre s =>
    rcases hnm with ⟨pp, sp, ⟨_, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · dsimp only [lkNameHashAt]; rw [ite_eq_right (by simp [hns])]
      obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [List.length_cons, List.length_nil] at hF
      rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
        bytes_scalarToBytes_i64_eq] at hF
      exact ⟨_, by framecalc using hF⟩
    · cases hp
  | num pre k =>
    rcases hnm with ⟨pp, np, ⟨_, hns, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · dsimp only [lkNameHashAt]; rw [ite_eq_right (by simp [hns])]
      obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [List.length_cons, List.length_nil] at hF
      rw [show BitVec.ofNat 64 (8 + 2 * 8) = 24#64 by decide,
        bytes_scalarToBytes_i64_eq] at hF
      exact ⟨_, by framecalc using hF⟩
    · cases hp

theorem lkDecodeInv_stringMemAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hs : LiveStrIn st.1 p bs) :
    lkStringMemAt p bs m := by
  rcases hs with ⟨_, _, hlt, ⟨o, sz, ac, ul, ho, _, hpay, rfl⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
    unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
    unfold LkObjPayload.atPtr at hF; dsimp only at hF
    have hsp := univ_bytes_split_at (p + 32#64) (bs ++ [0]) bs.length (by simp) (by simp; omega)
    rw [List.take_left, List.drop_left] at hsp; rw [hsp] at hF
    exact ⟨hlt, _, by framecalc using hF⟩
  · cases hp

theorem lkDecodeInv_nameNumHashPartAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hn : LiveNatIn st.1 p n) :
    lkNameNumHashPartAt p (lkNameNumHashPart n) m := by
  rcases hn with (⟨hsm, rfl⟩ |
      ⟨hgt, o, ma, ms, md, ls, lc, ho, _, hpay, hmd, hms, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · dsimp only [lkNameNumHashPartAt, lkNameNumHashPart]
    rw [ite_eq_left (lkBox_isTaggedScalar _), ite_eq_left (by unfold lkMaxSmallNat at hsm; omega)]
    exact (lkUnbox_lkBox_small hsm).symm
  · obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
    have hns := (w.objWf p o (Or.inl ho)).2.1
    obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
    unfold LkHeapObj.atPtr at hF; rw [hpay] at hF; unfold LkObjPayload.atPtr at hF; dsimp only at hF
    rw [ite_eq_right hmd] at hF
    dsimp only [lkNameNumHashPartAt, lkNameNumHashPart]
    rw [ite_eq_right (by simp [hns])]
    by_cases h1 : ms = 1#32
    · have hlen1 : ls.length = 1 := by rw [← hms, h1]; rfl
      cases ls with
      | nil => simp at hlen1
      | cons w0 tl =>
        cases tl with
        | cons _ _ => simp at hlen1
        | nil =>
          simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero] at hval
          have hlt64 : n < 2 ^ 64 := by rw [← hval]; exact w0.isLt
          rw [ite_eq_left hlt64, show BitVec.ofNat 64 n = w0 by
            apply BitVec.eq_of_toNat_eq; rw [← hval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w0.isLt]]
          simp only [array64, sep_emp] at hF
          refine ⟨ms, md, LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
            region (p + 24#64) (o.cap - 24) ⋆
            region (md + BitVec.ofNat 64 ([w0].length * 8)) (lc - [w0].length * 8) ⋆ F, ?_⟩
          rw [ite_eq_left h1]; framecalc using hF
    · have hge2 : 2 ≤ ls.length := by
        have hne1 : ls.length ≠ 1 := fun h => h1 (BitVec.eq_of_toNat_eq (hms.trans h))
        omega
      have hge64 : 2 ^ 64 ≤ n := by
        cases ls with
        | nil => simp at hge2
        | cons w0 tl =>
          cases tl with
          | nil => simp at hge2
          | cons w1 ys =>
            have hpos1 : 0 < limbsVal (w1 :: ys) := by
              have aux : ∀ (xs : List (BitVec 64)), 0 < xs.length → xs[xs.length - 1]! ≠ 0#64 →
                  0 < limbsVal xs := by
                intro xs; induction xs with
                | nil => intro h; cases h
                | cons a as ih =>
                  cases as with
                  | nil =>
                    intro _ ht; simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
                    have ha : a.toNat ≠ 0 := fun h0 => ht (by simpa using BitVec.eq_of_toNat_eq h0)
                    omega
                  | cons b bs =>
                    intro _ ht; rw [limbsVal_cons]
                    have hsub := ih (by simp) (by simpa using ht)
                    have hmul : 2 ^ 64 ≤ 2 ^ 64 * limbsVal (b :: bs) := by
                      simpa using Nat.mul_le_mul_left (2 ^ 64) hsub
                    omega
              exact aux (w1 :: ys) (by simp) (by simpa using htop)
            rw [← hval, limbsVal_cons]
            have := Nat.mul_le_mul_left (2 ^ 64) hpos1; omega
      rw [ite_eq_right (by omega)]
      refine ⟨ms, md, LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
        cell64 (p + 16#64) md ⋆ region (p + 24#64) (o.cap - 24) ⋆
        array64 md ls ⋆ region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ F, ?_⟩
      rw [ite_eq_right h1]
      exact ⟨by framecalc using hF, rfl⟩
  · cases hp

theorem lkDecodeInv_levelDataAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {u : LkLevel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hu : LiveLevelIn st.1 p u) :
    lkLevelDataAt p u.data m := by
  cases u with
  | zero => rw [hu]; rfl
  | succ _ | param _ | mvar _ =>
    rcases hu with ⟨a, ⟨_, hns, ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hp, _⟩⟩, _⟩
    · dsimp only [lkLevelDataAt, lkExprObjDataAt]; rw [ite_eq_right (by simp [hns])]
      obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [List.length_singleton] at hoth hF
      have hoth1 : o.hdr.other = 1#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
      rw [bytes_scalarToBytes_i64_eq] at hF
      simp only [scalarToBytes_length] at hF
      refine ⟨o.hdr, array64 (p + 8#64) [a] ⋆
        region (p + BitVec.ofNat 64 (8 + 1 * 8 + i64.bytes))
          (o.cap - (8 + 1 * 8 + i64.bytes)) ⋆ F, ?_⟩
      rw [hoth1, show ((1#8 : BitVec 8).setWidth 64 <<< 3) = 8#64 by decide, BitVec.add_assoc]
      rw [show (8#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 (8 + 1 * 8) by decide]
      framecalc using hF
    · cases hp
  | max _ _ | imax _ _ =>
    rcases hu with ⟨a, b, ⟨_, hns, ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · dsimp only [lkLevelDataAt, lkExprObjDataAt]; rw [ite_eq_right (by simp [hns])]
      obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [List.length_cons, List.length_nil] at hoth hF
      have hoth2 : o.hdr.other = 2#8 := BitVec.eq_of_toNat_eq (by simpa using hoth)
      rw [bytes_scalarToBytes_i64_eq] at hF
      simp only [scalarToBytes_length] at hF
      refine ⟨o.hdr, array64 (p + 8#64) [a, b] ⋆
        region (p + BitVec.ofNat 64 (8 + 2 * 8 + i64.bytes))
          (o.cap - (8 + 2 * 8 + i64.bytes)) ⋆ F, ?_⟩
      rw [hoth2, show ((2#8 : BitVec 8).setWidth 64 <<< 3) = 16#64 by decide, BitVec.add_assoc]
      rw [show (8#64 : BitVec 64) + 16#64 = BitVec.ofNat 64 (8 + 2 * 8) by decide]
      framecalc using hF
    · cases hp

theorem lkDecodeInv_levelListMemAt {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lkDecodeInv rt st roots ⋆ R) m) :
    ∀ {us : List LkLevel} {p : BitVec 64},
      LkListRealizes st.1 LkPersistMap.empty
        (fun u q => LiveLevelIn st.1 q u ∧ u.DepthBounded) us p →
      lkLevelListMemAt p (us.map LkLevel.data) m
  | [], p, hr => by rw [hr]; rfl
  | u :: us, p, ⟨hp, tp, ⟨_, hns, hzone⟩, hu, htl⟩ => by
    rcases hzone with ⟨o, ho, _, _, hpay⟩ | ⟨_, hpers, _⟩
    · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [array64, sep_emp, BitVec.add_assoc,
        show (8#64 : BitVec 64) + 8 = 16#64 by decide] at hF
      exact ⟨hns, hp, tp, _, by framecalc using hF,
        lkDecodeInv_levelDataAt hm hu.1, lkDecodeInv_levelListMemAt hm htl⟩
    · cases hpers

theorem lkDecodeInv_exprObjDataAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {e : LkExpr}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (he : LiveExprIn st.1 p e) :
    ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
  have extract : ∀ {tag : Nat} {objs : List (BitVec 64)} {tail : List UInt8},
      LkTwoZoneCtor st.1 LkPersistMap.empty p tag objs (scalarToBytes i64 e.data ++ tail) →
      ∃ hdr : LeanObjHdr, lkExprObjDataAt p hdr e.data m := by
    intro tag objs tail ⟨_, _, hzone⟩
    rcases hzone with ⟨o, ho, _, hoth, hpay⟩ | ⟨_, hp, _⟩
    · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
      have hwO := (w.objWf p o (Or.inl ho)).2.2.2.2.2.1; rw [hpay] at hwO
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      have hlen8 : (scalarToBytes i64 e.data).length = 8 := scalarToBytes_length i64 e.data
      have hfit : (scalarToBytes i64 e.data ++ tail).length ≤ 2 ^ 64 := by
        have := hwO.2.2.2.1; have := hwO.2.2.2.2; omega
      have hsp := univ_bytes_split_at (p + BitVec.ofNat 64 (8 + objs.length * 8))
        (scalarToBytes i64 e.data ++ tail) 8 (by rw [List.length_append, hlen8]; omega) hfit
      rw [List.take_left' hlen8, bytes_scalarToBytes_i64_eq] at hsp
      rw [hsp] at hF
      have hoff : p + 8#64 + (o.hdr.other.setWidth 64 <<< 3) =
          p + BitVec.ofNat 64 (8 + objs.length * 8) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        have hlt := o.hdr.other.isLt
        rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : o.hdr.other.toNat < 2 ^ 64),
          Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, hoth,
          Nat.mod_eq_of_lt (by omega : 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : objs.length * 8 < 2 ^ 64)]
      refine ⟨o.hdr, array64 (p + 8#64) objs ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8) + BitVec.ofNat 64 8)
          ((scalarToBytes i64 e.data ++ tail).drop 8) ⋆
        region (p + BitVec.ofNat 64
          (8 + objs.length * 8 + (scalarToBytes i64 e.data ++ tail).length))
          (o.cap - (8 + objs.length * 8 + (scalarToBytes i64 e.data ++ tail).length)) ⋆ F, ?_⟩
      rw [hoff]; framecalc using hF
    · cases hp
  cases e with
  | bvar _ => rcases he with ⟨_, hc, _, _⟩; exact extract (tail := []) (by simpa using hc)
  | fvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact extract (tail := []) (by simpa using hc)
  | sort _ => rcases he with ⟨_, hc, _, _⟩; exact extract (tail := []) (by simpa using hc)
  | const _ _ => rcases he with ⟨_, _, hc, _, _, _⟩; exact extract (tail := []) (by simpa using hc)
  | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _, _⟩; exact extract (tail := []) (by simpa using hc)
  | lam _ _ _ _ | forallE _ _ _ _ => rcases he with ⟨_, _, _, hc, _, _, _⟩; exact extract hc
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _, _, _, _⟩; exact extract hc
  | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _, _, _⟩; exact extract (tail := []) (by simpa using hc)

theorem lkDecodeInv_natModU64At {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hn : LiveNatIn st.1 p n) :
    lkNatModU64At p (BitVec.ofNat 64 n) m := by
  rcases hn with (⟨hsm, rfl⟩ | ⟨_, o, ma, ms, md, ls, lc, ho, _, hpay, hmd, hms, hpos, _, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · dsimp only [lkNatModU64At]; rw [ite_eq_left (lkBox_isTaggedScalar _)]
    exact (lkUnbox_lkBox_small hsm).symm
  · obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
    have hns := (w.objWf p o (Or.inl ho)).2.1
    obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
    unfold LkHeapObj.atPtr at hF; rw [hpay] at hF; unfold LkObjPayload.atPtr at hF; dsimp only at hF
    rw [ite_eq_right hmd] at hF
    have hmsNe : ms ≠ 0#32 := fun h => by rw [h] at hms; simp at hms; omega
    dsimp only [lkNatModU64At]; rw [ite_eq_right (by simp [hns])]
    cases ls with
    | nil => simp at hpos
    | cons w0 tl =>
      have hw0Eq : BitVec.ofNat 64 n = w0 := by
        apply BitVec.eq_of_toNat_eq
        rw [← hval, limbsVal_cons, BitVec.toNat_ofNat, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt w0.isLt]
      rw [array64_cons] at hF
      refine ⟨ms, md, LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
        region (p + 24#64) (o.cap - 24) ⋆ array64 (md + 8) tl ⋆
        region (md + BitVec.ofNat 64 ((w0 :: tl).length * 8)) (lc - (w0 :: tl).length * 8) ⋆ F, ?_⟩
      rw [ite_eq_right hmsNe, hw0Eq]; framecalc using hF
  · cases hp

theorem lkDecodeInv_natHashAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hn : LiveNatIn st.1 p n) :
    lkNatHashAt p (lkNatHash n) m := by
  rcases hn with (⟨hsm, rfl⟩ |
      ⟨hgt, o, ma, ms, md, ls, lc, ho, _, hpay, hmd, hms, hpos, htop, hval⟩) |
      ⟨_, _, _, _, hp, _⟩
  · dsimp only [lkNatHashAt]
    rw [ite_eq_left (lkBox_isTaggedScalar _), lkUnbox_lkBox_small hsm]
    unfold lkNatHash lkHashLimbs
    by_cases h0 : n = 0
    · subst h0; unfold lkNatLimbs; rfl
    · have hdiv0 : n / 2 ^ 64 = 0 :=
        Nat.div_eq_of_lt (by unfold lkMaxSmallNat at hsm; omega)
      have hnl : lkNatLimbs n = [BitVec.ofNat 64 n] := by
        unfold lkNatLimbs; rw [dite_eq_right h0, hdiv0]; unfold lkNatLimbs; rfl
      have hbvNe : BitVec.ofNat 64 n ≠ 0#64 := fun heq => by
        have htn := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hsm; omega)] at htn
        exact h0 htn
      rw [hnl]; simp [lkTrimZeroLimbs, hbvNe, lkHashLimbsAcc]
  · obtain ⟨_, _, _, _, ⟨w, _⟩, _⟩ := sep_iff.mp hm
    have hns := (w.objWf p o (Or.inl ho)).2.1
    have hlt31 := (w.mpzWf p o ma ms md ls lc (Or.inl ho) hpay).1
    obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
    unfold LkHeapObj.atPtr at hF; rw [hpay] at hF; unfold LkObjPayload.atPtr at hF; dsimp only at hF
    rw [ite_eq_right hmd] at hF
    have hsleF : ms.sle 0#32 = false := by
      unfold BitVec.sle
      have hposI : (0 : Int) < ms.toInt := by
        rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega : 2 * ms.toNat < 2 ^ 32)]; omega
      have h0I : (0#32 : BitVec 32).toInt = 0 := rfl
      exact decide_eq_false (by omega)
    have hlimEq : lkNatLimbs n = ls := by
      have aux : ∀ (k : Nat) (xs : List (BitVec 64)), xs.length = k →
          (0 < xs.length → xs[xs.length - 1]! ≠ 0#64) → lkNatLimbs (limbsVal xs) = xs := by
        intro k
        induction k with
        | zero =>
          intro xs hlen _
          cases xs with
          | nil => unfold lkNatLimbs; simp [limbsVal]
          | cons _ _ => simp at hlen
        | succ k ih =>
          intro xs hlen ht
          cases xs with
          | nil => simp at hlen
          | cons a as =>
            have hne0 : limbsVal (a :: as) ≠ 0 := by
              cases as with
              | nil =>
                have ha : a ≠ 0#64 := by simpa using ht (by simp)
                simp only [limbsVal_cons, limbsVal_nil, Nat.mul_zero, Nat.add_zero]
                exact fun h0 => ha (BitVec.eq_of_toNat_eq h0)
              | cons b bs =>
                have hpos' : 0 < limbsVal (b :: bs) := by
                  have hsub := ih (b :: bs) (by simp at hlen; omega)
                    (fun _ => by simpa using ht (by simp))
                  cases hv : limbsVal (b :: bs) with
                  | zero => rw [hv] at hsub; simp [lkNatLimbs] at hsub
                  | succ k => omega
                rw [limbsVal_cons]
                have hge : 2 ^ 64 ≤ 2 ^ 64 * limbsVal (b :: bs) := by
                  simpa using Nat.mul_le_mul_left (2 ^ 64) hpos'
                omega
            unfold lkNatLimbs; rw [dite_eq_right hne0]
            have hmod : limbsVal (a :: as) % 2 ^ 64 = a.toNat := by
              simp only [limbsVal_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
            have hdiv : limbsVal (a :: as) / 2 ^ 64 = limbsVal as := by
              simp only [limbsVal_cons]
              rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt a.isLt, Nat.zero_add]
            have hof : BitVec.ofNat 64 (limbsVal (a :: as)) = a := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hmod]
            rw [hof, hdiv]
            congr 1
            cases as with
            | nil => unfold lkNatLimbs; simp [limbsVal]
            | cons b bs =>
              exact ih (b :: bs) (by simp at hlen; omega) (fun _ => by simpa using ht (by simp))
      rw [← hval]; exact aux ls.length ls rfl (fun _ => htop)
    dsimp only [lkNatHashAt, lkNatHash]
    rw [ite_eq_right (by simp [hns])]
    refine ⟨ms, md, ls, LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
      region (p + 24#64) (o.cap - 24) ⋆
      region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ F, ?_⟩
    rw [hsleF]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hms, hlt31, by framecalc using hF, by rw [hlimEq]⟩
  · cases hp

theorem lkDecodeInv_litHashAt {rt p : BitVec 64} {st : DecodeSt} {roots : Bag} {l : LkLiteral}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeInv rt st roots ⋆ R) m) (hl : LiveLitIn st.1 p l) :
    lkLitHashAt p l.hash m := by
  cases l with
  | natVal n =>
    rcases hl with ⟨np, ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, hn⟩
    · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [array64, sep_emp] at hF
      have ht0 : o.hdr.tag = 0#8 := BitVec.eq_of_toNat_eq ht
      refine ⟨hns, o.hdr, np, _, by framecalc using hF, ?_⟩
      rw [ite_eq_left ht0]; exact lkDecodeInv_natHashAt hm hn
    · cases hp
  | strVal bs =>
    rcases hl with ⟨sp, ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, hs⟩
    · obtain ⟨F, hF⟩ := lkDecodeInv_obj_sep hm ho
      unfold LkHeapObj.atPtr at hF; rw [hpay] at hF
      unfold LkObjPayload.atPtr at hF; dsimp only at hF
      simp only [array64, sep_emp] at hF
      have ht1 : o.hdr.tag ≠ 0#8 := fun h => by rw [h] at ht; cases ht
      refine ⟨hns, o.hdr, sp, _, by framecalc using hF, ?_⟩
      rw [ite_eq_right ht1]; exact ⟨bs, lkDecodeInv_stringMemAt hm hs, rfl⟩
    · cases hp

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 multiHeapInv_live_lt_pow64
#assert_std3 lkDecodeZoneData_addrs_lt
#assert_std3 lkDecodeInv_mheap_malloc
#assert_std3 lkDecodeInv_mheap_free
#assert_std3 lkDecodeInv_inc
#assert_std3 lkDecodeDenNz_mono
#assert_std3 lkDecodeInv_insert_fresh
#assert_std3 array_i8_eq_bytes
#assert_std3 lkDecodeInv_alloc_ctor
#assert_std3 lkDecodeInv_alloc_string
#assert_std3 lkDecodeInv_nat_from_u64
#assert_std3 limbsVal_eq_univLimbsToNat
#assert_std3 lkDecodeInv_alloc_mpz_limbs
#assert_std3 lkDecodeInv_rh_regular
#assert_std3 lkDecodeInv_induct_val_finish_live
#assert_std3 lkDecodeInv_ctor_val_set_unsafe_live
#assert_std3 lkDecodeInv_obj_sep
#assert_std3 lkDecodeInv_mpzWf
#assert_std3 lkDecodeInv_nameHashAt
#assert_std3 lkDecodeInv_stringMemAt
#assert_std3 lkDecodeInv_nameNumHashPartAt
#assert_std3 lkDecodeInv_levelDataAt
#assert_std3 lkDecodeInv_levelListMemAt
#assert_std3 lkDecodeInv_exprObjDataAt
#assert_std3 lkDecodeInv_natModU64At
#assert_std3 lkDecodeInv_natHashAt
#assert_std3 lkDecodeInv_litHashAt

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeBridgeWpOps
