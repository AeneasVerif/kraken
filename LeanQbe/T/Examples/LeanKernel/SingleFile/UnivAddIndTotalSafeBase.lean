/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Total No-UB Inductive Safety Foundation (`SingleFile/UnivAddIndTotalSafeBase`)

100% architecture-free (`0` ISA imports, `XPost := False`, `0` `sorry`, `0` `axiom`, `0` `unsafe`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`) Wave-E5 Track `hSafe-A2` foundation:

1. **`lkDecodeModel.inv` ↔ `LkTwoZoneExtInv` / `MultiHeapInv` Bridges & Decoded-Decl Layout:**
   - `lkDecodeInv_to_twoZoneExt` & `lkDecodeInv_to_multiHeapInv`: extracts `LkTwoZoneExtInv` and
     `MultiHeapInv` directly from `lkDecodeModel.inv` (keeping `lkDelStackMem` inside
     `LkZoneCoreInv` even when `rm.delCap > 0`, ZERO `ExtraLivePinSafe` on raw buffers!).
   - `lkDecodeInv_decl_induct_fields` & `lkDecodeInv_decl_nonInduct_reject`: extracts concrete
     header tag, `nparams` scalarity (`npVal < 2^63`), and field cells for arbitrary decoded
     `LkDecl`s.
   - `sfWriteOptU32_of_slot`, `sfRegion40_to_lkSfCtxMem`, `sfRegion56_to_lkSfIndTcOpsMem`,
     `lkDecodeEnvData_preserve_on`, `lkDecodeTcStateData_preserve_on`, and
     `lkDecodePreservesOn_malloc_free`.
2. **Owned-Cache + Owned-`ngPfx` `LkTcState` Lifecycle (Anti-Vacuity Compliant):**
   - ZERO unconstrained `sfTcStateInitMem`!
   - On `DecodeSt`: `lkTcStateInitExt_decode_owned` (via `lkTcStateInitExt_decode_witness_rich`:
     `c0..s1 = .empty`, `ngPfx = nm` realizing `lkKernelFreshName` rooted in `bagSingle nm`) and
     `lkTcStateDestroyExt_decode_owned` (real freeing `lkTcStateDestroyExtSpec` on ANY empty or
     arbitrarily cache-populated `LkDecodeTcStateData`).
   - On `LkTwoZoneExtInv`: `SfOwnedTcStateExtData` (`c0..s1 = 0#64`, owned `"_kernel_fresh"`
     string & name with `rc = 1#32` cleanly inside `H`) with BOTH
     `lkTcStateInitExt_twoZoneExt_owned` AND `lkTcStateDestroyExt_twoZoneExt_owned`!
3. **Memory-Safety-Only TC Callback Contract (`SfIndCbMemSafe`) & Real Compiled 6-Wrapper
   Discharge + `sfCanonΓ3aPre` Lifting:**
   - Clean memory-safety-only contract `SfIndCbMemSafe` for all 6 `LkIndTcOps` callbacks (`whnf`,
     `infer`, `check`, `ensure_sort`, `ensure_type`, `is_def_eq`) with ZERO semantic CIC typing.
   - `sfIndCbMemSafe_of_compiled_wrappers`: proves all 6 real compiled C0 wrappers in
     `SingleFile/Kernel.lean` satisfy `SfIndCbMemSafe` directly from `SfTcCoreMemSafe` (including
     `lk_sf_alloc_tc` OOM recording `ctx->last_err = 15#32`, cache-sync clear, `lctx->head` inc,
     `diag.err` mapping, and `lk_sf_free_tc` cleanup!).
   - Lifts `lk_sf_tc_err_to_ad_err`, `lk_sf_ind_err_to_ad_err`, `lk_sf_resolve_ind_err`, and all 6
     `lk_sf_ind_*` callbacks directly into `sfCanonΓ3aPre` (and `sfIndCodeSpec`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.ExprMap Core.ProofsTwoZone Core.ProofsNameLevel Core.ProofsNameLevelCtors
open Env.Spec Env.ProofsEnv Env.ProofsDecl Env.ProofsDeclCtors Env.ProofsUpstreamBase
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineProofs TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpBadHdr FullWpL1Check FullWpCanon FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp7 UnivDecodeBridgeWpBase
open UnivDecodeBridgeWpOps
open UnivAddDeclIndWpBase
open UnivTcCicEnvWpZoneEx
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndTotalSafeBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

private theorem lkTcStateMem_emptyCaches_to_region216_i {st rt pool env ngP ngI ev : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkTcStateMem st rt pool env ngP ngI 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
      0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 ev ⋆ R) m) :
    (region st 216 ⋆ R) m := by
  have h27 : (array64 st [rt, pool, env, ngP, ngI, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
      0#64, ev] ⋆ R) m := by
    unfold lkTcStateMem lkNameGenMem lkExprMapMem lkExprPsetMem at hm
    simp only [array64, BitVec.add_assoc] at hm ⊢; framecalc using hm
  exact sf_array64_to_region (by simp) h27

private theorem lkPersistMem_empty_eq_emp : LkPersistMem LkPersistMap.empty = emp := by
  funext m; apply propext; simp only [LkPersistMem, LkPersistMap.empty, emp_iff]
  constructor
  · rintro ⟨pAddrs, _, h, _, hm⟩
    cases pAddrs with
    | nil => exact emp_iff.mp hm
    | cons x _ =>
      have ⟨_, hx⟩ := (h x).mpr List.mem_cons_self; cases hx
  · intro h
    refine ⟨[], List.nodup_nil, ?_, ?_, emp_iff.mpr h⟩
    · intro p; constructor
      · rintro ⟨_, hx⟩; cases hx
      · intro hm; cases hm
    · intro _ _ hx; cases hx

private theorem lkExprMapSlotsMem_to_region_i :
    ∀ (base : BitVec 64) (xs : List LkExprMapSlot) {m : Mem 64},
      xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs m → region base (xs.length * 24) m
  | base, [], _, _, h => by simpa [lkExprMapSlotsMem, region_zero] using h
  | base, x :: xs', m, hfit, h0 => by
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
      have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a3)
      have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide) (by fperm m16)
      have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide)
        (by rw [← sep_emp (p := region (base + 20#64) 4)]; fperm m20)
      rwa [sep_emp] at m24
    have h1 := sep_mono hx h0
    have h2 := sep_mono_r (fun _ hxs => lkExprMapSlotsMem_to_region_i (base + 24#64) xs'
      (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs'.length * 24)
      (n := (xs'.length + 1) * 24) (by omega) hfit
    rwa [← hmg]

private theorem lkExprPsetSlotsMem_to_region_i :
    ∀ (base : BitVec 64) (xs : List LkExprPsetSlot) {m : Mem 64},
      xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs m → region base (xs.length * 32) m
  | base, [], _, _, h => by simpa [lkExprPsetSlotsMem, region_zero] using h
  | base, x :: xs', m, hfit, h0 => by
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
      have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide) (by fperm a4)
      have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide) (by fperm m16)
      have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide) (by fperm m20)
      have m32 := sf_region_merge (a := base) (n₁ := 24) (n₂ := 8) (by decide)
        (by rw [← sep_emp (p := region (base + 24#64) 8)]; fperm m24)
      rwa [sep_emp] at m32
    have h1 := sep_mono hx h0
    have h2 := sep_mono_r (fun _ hxs => lkExprPsetSlotsMem_to_region_i (base + 32#64) xs'
      (by omega) hxs) h1
    have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs'.length * 32)
      (n := (xs'.length + 1) * 32) (by omega) hfit
    rwa [← hmg]

private theorem lkStrObj_atPtr_i {s : BitVec 64} {cap1 : Nat} (h46 : 46 ≤ cap1)
    (hfit : cap1 ≤ 2 ^ 64) :
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    sObj.pay.Wf sObj.hdr sObj.cap ∧
    sObj.atPtr s =
      (LeanObjHdr.bytesRep.atPtr s lkStrHdr ⋆
       cell64 (s + 8#64) 14#64 ⋆ cell64 (s + 16#64) 14#64 ⋆ cell64 (s + 24#64) 13#64 ⋆
       bytes (s + 32#64) lkKernelFreshBytes ⋆ region (s + 46#64) (cap1 - 46)) := by
  intro sObj
  have hlen : lkKernelFreshBytes.length = 14 := by decide
  refine ⟨⟨rfl, by decide, by decide, by decide, by omega, hfit⟩, ?_⟩
  dsimp only [sObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [hlen]; ac_rfl

private theorem lkNameObj_atPtr_i {p pre s hash : BitVec 64} {cap2 : Nat}
    (h32 : 32 ≤ cap2) (hfit : cap2 ≤ 2 ^ 64) :
    let nmObj : LkHeapObj :=
      { hdr := lkMkCtorHdr 1 2 8, cap := cap2
      , pay := .ctor [pre, s] (scalarToBytes i64 hash) }
    nmObj.pay.Wf nmObj.hdr nmObj.cap ∧
    nmObj.atPtr p =
      (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆ cell64 (p + 24#64) hash ⋆
       region (p + 32#64) (cap2 - 32)) := by
  intro nmObj
  have hscLen : (scalarToBytes i64 hash).length = 8 := scalarToBytes_length i64 hash
  refine ⟨⟨by simp [nmObj, lkMkCtorHdr, lkMaxCtorTag], by simp [nmObj, lkMkCtorHdr],
    by simp [lkMaxCtorNumObjs], by simp [hscLen]; omega, hfit⟩, ?_⟩
  dsimp only [nmObj, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, hscLen]
  simp only [List.length_cons, List.length_nil]
  have ha16 : p + 8#64 + 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hcell24 : bytes (p + BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8)) (scalarToBytes i64 hash) =
      cell64 (p + 24#64) hash := rfl
  rw [ha16, hcell24]
  change (LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
    ((cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) ⋆
     cell64 (p + 24#64) hash ⋆ region (p + 32#64) (cap2 - 32))) = _
  ac_rfl

private theorem lkKernelFresh_strMemAt_i {s : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 (s + 8#64) 14#64 ⋆ bytes (s + 32#64) lkKernelFreshBytes ⋆ R) m) :
    lkStringMemAt s (lkKernelFreshBytes.take 13) m := by
  have hsp : bytes (s + 32#64) lkKernelFreshBytes =
      (bytes (s + 32#64) (lkKernelFreshBytes.take 13) ⋆
       bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0]) := by
    have hlen : lkKernelFreshBytes = lkKernelFreshBytes.take 13 ++ [0] := by decide
    rw [hlen]; unfold bytes; exact Mem.At_append_sep _ _ _ (by decide)
  rw [hsp] at hm
  refine ⟨by decide,
    bytes (s + 32#64 + BitVec.ofNat 64 (lkKernelFreshBytes.take 13).length) [0] ⋆ R, ?_⟩
  rw [show BitVec.ofNat 64 ((lkKernelFreshBytes.take 13).length + 1) = 14#64 by decide]; fperm hm

private theorem lkZoneCore_insert_fresh_obj {rt p : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {regs' : List RegionEntry} {eo : LkHeapObj} {F : Mem 64 → Prop} {m' : Mem 64}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0)
    (hpNe : p ≠ 0#64) (hpNs : isTaggedScalar p = false) (hpAl : p.toNat % 16 = 0)
    (hrcNe : eo.hdr.rc ≠ 0#32) (hwf : eo.pay.Wf eo.hdr eo.cap)
    (hNoMpz : ∀ mpD lcap, eo.pay.mpzBuf? = some (mpD, lcap) → False)
    (hlvNone : w.live p = none)
    (hm' : (MultiHeapInv rt regs' (AllocMap.insert w.live p eo.cap) ⋆
      lkRtMetaMem rt { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat } ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ eo.atPtr p ⋆ F) m')
    (hNoWrap : w.rm.liveObjs + 1 < 2 ^ 64) :
    H p = none ∧
    (LkTwoZoneExtInv rt (H.insert p eo) LkPersistMap.empty ext ⋆ F) m' := by
  have hpNotA : p ∉ w.addrs := fun h => by
    obtain ⟨o, ho⟩ := (w.domH p).mpr h
    have hlv := (w.objWf p o (Or.inl ho)).2.2.2.2.1; rw [hlvNone] at hlv; cases hlv
  have hpHNone : H p = none := by
    cases hHp : H p with
    | none => rfl
    | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hpNotA
  have hpNeDs : 0 < w.rm.delCap → p ≠ w.rm.delStack := fun hpos heq => by
    subst heq; have := (w.capPos hpos).2.1; rw [hlvNone] at this; cases this
  have hLvAdd : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat = w.rm.liveObjs + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hObjs : lkHeapObjsMem (H.insert p eo) (p :: w.addrs) =
      (eo.atPtr p ⋆ lkHeapObjsMem H w.addrs) := by
    simp only [lkHeapObjsMem, lkHeapMap_insert_self]
    congr 1
    have go : ∀ (xs : List (BitVec 64)), p ∉ xs →
        lkHeapObjsMem (H.insert p eo) xs = lkHeapObjsMem H xs := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons x xs' ih =>
        intro hni
        have hxp : x ≠ p := fun h => hni (h ▸ List.mem_cons_self)
        simp only [lkHeapObjsMem, lkHeapMap_insert_ne _ hxp,
          ih (fun hm => hni (List.mem_cons_of_mem _ hm))]
    exact go w.addrs hpNotA
  let rm' : LkRtMeta := { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat }
  let w' : LkZoneCoreData rt (H.insert p eo) [] LkHeapMap.empty 0 ext 0 :=
    { regs := regs', live := AllocMap.insert w.live p eo.cap, rm := rm'
    , addrs := p :: w.addrs, dsRest := w.dsRest, dsCapBytes := w.dsCapBytes
    , nd := List.nodup_cons.mpr ⟨hpNotA, w.nd⟩
    , qnd := w.qnd
    , disjHQ := fun _ => Or.inr rfl
    , domH := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [lkHeapMap_insert_self]
        · simp [lkHeapMap_insert_ne _ hqp, w.domH q, hqp]
    , domQ := w.domQ
    , delLen := w.delLen
    , delLe := w.delLe
    , hMinCap := Nat.zero_le _
    , liveObjs := by dsimp only [rm']; rw [hLvAdd, w.liveObjs]; simp
    , cap0 := w.cap0
    , capPos := fun hpos =>
        let ⟨a, b, c, d, e⟩ := w.capPos hpos
        ⟨a, by rw [AllocMap.insert_ne _ (Ne.symm (hpNeDs hpos))]; exact b, c, d, e⟩
    , extra := fun q c hqc => by
        have hqp : q ≠ p := fun heq => by
          subst heq; have := w.extra q c hqc; rw [hlvNone] at this; cases this
        rw [AllocMap.insert_ne _ hqp]; exact w.extra q c hqc
    , objWf := fun q o hqo => by
        rcases hqo with h1 | h2
        · by_cases hqp : q = p
          · subst hqp; rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
            exact ⟨hpNe, hpNs, hpAl, hrcNe, AllocMap.insert_self _ _ _, hwf,
              fun d l hdl => False.elim (hNoMpz d l hdl)⟩
          · rw [lkHeapMap_insert_ne _ hqp] at h1
            have hw := w.objWf q o (Or.inl h1)
            refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
              by rw [AllocMap.insert_ne _ hqp]; exact hw.2.2.2.2.1, hw.2.2.2.2.2.1,
              fun d l hdl => ?_⟩
            have hdp : d ≠ p := fun heq => by
              subst heq; have := (hw.2.2.2.2.2.2 d l hdl).2.2; rw [hlvNone] at this; cases this
            have ⟨a, b, c⟩ := hw.2.2.2.2.2.2 d l hdl
            exact ⟨a, b, by rw [AllocMap.insert_ne _ hdp]; exact c⟩
        · simp [LkHeapMap.empty] at h2
    , liveDom := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [AllocMap.insert_self]
        · simp only [AllocMap.insert_ne _ hqp, List.mem_cons, hqp, false_or, w.liveDom q]
          constructor
          · rintro (h1 | h2 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · rcases hro with h1' | h2'
              · have hrp : r ≠ p := fun heq => by subst heq; rw [hpHNone] at h1'; cases h1'
                exact Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrp]; exact h1'), hmb⟩)))
              · simp [LkHeapMap.empty] at h2'
          · rintro (h1 | h2 | h3 | h4 | ⟨r, o, lc, hro, hmb⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · rcases hro with h1' | h2'
              · by_cases hrp : r = p
                · subst hrp; rw [lkHeapMap_insert_self, Option.some.injEq] at h1'; subst h1'
                  exact False.elim (hNoMpz q lc hmb)
                · rw [lkHeapMap_insert_ne _ hrp] at h1'
                  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl h1', hmb⟩)))
              · simp [LkHeapMap.empty] at h2' }
  have hDelEq : lkDelStackMem rm' [] w.dsRest w.dsCapBytes =
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes := rfl
  refine ⟨hpHNone, sep_pure_l.mpr ⟨fun _ => Or.inr rfl, ?_⟩⟩
  have hPack := lkZoneCore_pack w' (F := F) (by
    dsimp only [LkZoneCoreData.mem, w']; rw [hDelEq, hObjs]; fperm hm')
  rw [lkPersistMem_empty_eq_emp]; fperm hPack

public section

/-! ## 1. `lkDecodeModel.inv` ↔ `LkTwoZoneExtInv` / `MultiHeapInv` Bridges & Layout Helpers -/

/-- Direct bridge from `lkDecodeModel.inv` into `LkTwoZoneExtInv` (`H_persist = empty`,
`extLive = st.2`), keeping `lkDelStackMem` inside `LkZoneCoreInv` even when `rm.delCap > 0`
(ZERO `ExtraLivePinSafe` on raw buffers, ZERO `Frame` stealing `lkDelStackMem`!). -/
theorem lkDecodeInv_to_twoZoneExt {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    (LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨fun _ => Or.inr rfl, ?_⟩, hF⟩
  rw [lkPersistMem_empty_eq_emp, sep_emp]
  refine ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes, w.nd, w.qnd, w.disjHQ,
    w.domH, w.domQ, w.delLen, w.delLe, Nat.zero_le _, w.liveObjs, w.cap0, w.capPos,
    w.rawInLive, fun p o hpo => ?_, fun p => ?_, hwmem⟩
  · have h := w.objWf p o hpo
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · rw [w.liveDom p]
    constructor
    · rintro (h1 | h2 | h3 | h4 | ⟨_, h5⟩ | h6)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · simp [AllocMap.empty] at h5
      · exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
    · rintro (h1 | h2 | h3 | h4 | h5)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

/-- Extract `MultiHeapInv rt regs live` directly from `lkDecodeModel.inv rt st roots ⋆ F`. -/
theorem lkDecodeInv_to_multiHeapInv {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    ∃ (regs : List RegionEntry) (live : AllocMap) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
  have ht : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
  unfold LkDecodeZoneData.mem at ht
  exact ⟨w.regs, w.live, _, by fperm ht⟩

/-- Extract `LkLiveHeapInv rt st.1 m` directly from `lkDecodeModel.inv rt st roots ⋆ F`. -/
theorem lkDecodeInv_to_liveHeapInv {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    LkLiveHeapInv rt st.1 m := by
  obtain ⟨m1, m2, hu, hd, ⟨w, _, _, _, hwmem⟩, hF⟩ := sep_iff.mp hm
  have ht : (w.mem ⋆ F) m := sep_iff.mpr ⟨m1, m2, hu, hd, hwmem, hF⟩
  unfold LkDecodeZoneData.mem at ht
  refine ⟨lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F, ?_⟩
  refine sep_mono (P := MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkHeapObjsMem st.1 w.addrs) (P' := LkLiveHeapInvCore rt st.1)
    (fun _ h => ⟨w.regs, w.live, w.rm, w.addrs, w.nd, w.domH,
      fun p o ho => w.objWf p o (Or.inl ho), h⟩) (by fperm ht)

/-- Extract a single live heap object `o.atPtr p` from `lkDecodeModel.inv rt st roots ⋆ F`. -/
theorem lkDecodeInv_obj_sep {rt p : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {o : LkHeapObj}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) (ho : st.1 p = some o) :
    ∃ R : Mem 64 → Prop, (o.atPtr p ⋆ R) m :=
  lkLiveHeapInv_obj_sep (lkDecodeInv_to_liveHeapInv hm) ho

/-- Extract full concrete layout for any decoded `.inductDecl lps np tys isU` inside
`lkDecodeModel.inv`: non-null, non-scalar, `hdr.tag = 6#8`, exact 3 field cells `(lp, npp, tp)`,
realizations of `(lps, np, tys)`, AND exact `nparams` scalarity `isTaggedScalar npp = decide (np <
2^63)`! -/
theorem lkDecodeInv_decl_induct_fields {rt declPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hden : lkDecodeModel.denDecl st declPtr (.inductDecl lps np tys isU)) :
    declPtr ≠ 0#64 ∧
    isTaggedScalar declPtr = false ∧
    (∃ hdr Rh, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m ∧ hdr.tag = 6#8) ∧
    (∃ lp npp tp : BitVec 64,
      UpCell64 m (declPtr + 8#64) lp ∧
      UpCell64 m (declPtr + 16#64) npp ∧
      UpCell64 m (declPtr + 24#64) tp ∧
      LiveLpsIn st.1 lp lps ∧
      LiveNatIn st.1 npp np ∧
      LkListRealizes st.1 LkPersistMap.empty
        (LkInductiveType.Realizes st.1 LkPersistMap.empty) tys tp ∧
      isTaggedScalar npp = decide (np < 2 ^ 63)) := by
  have hinv := lkDecodeInv_to_liveHeapInv hm
  have hdecl : LiveDeclIn st.1 declPtr (.inductDecl lps np tys isU) := hden.2
  obtain ⟨hne, hns, htag, ⟨lp, npp, tp, hlpC, hnpC, htpC, hlps, hnp, htys⟩, _⟩ :=
    liveDeclIn_induct_layout hinv hdecl
  rcases hdecl with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, _⟩ | ⟨_, hp, _⟩⟩, _, _, _⟩
  · obtain ⟨Ro, hSep⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hSep
    have hHdr : (LeanObjHdr.bytesRep.atPtr declPtr o.hdr ⋆ (o.pay.atPtr declPtr o.cap ⋆ Ro)) m := by
      fperm hSep
    have hTag6 : o.hdr.tag = 6#8 := htag o.hdr _ hHdr
    have hScIff : isTaggedScalar npp = decide (np < 2 ^ 63) := by
      rcases hnp with (⟨hle, rfl⟩ | ⟨hgt, e, _, _, _, _, _, hEnpp, _⟩) | ⟨_, _, _, po, hpo, _⟩
      · have hlt : np < 2 ^ 63 := by unfold lkMaxSmallNat at hle; omega
        simp only [hlt, decide_true, isTaggedScalar, lkBox]
        have hlsb : (((BitVec.ofNat 64 np) <<< 1) ||| 1#64) &&& 1#64 = 1#64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          cases i with
          | zero => simp
          | succ k => simp
        rw [hlsb]; decide
      · have hge : ¬ np < 2 ^ 63 := by unfold lkMaxSmallNat at hgt; omega
        obtain ⟨_, _, _, _, ⟨w, _, _, _, _⟩, _⟩ := sep_iff.mp hm
        have hnpNs : isTaggedScalar npp = false := (w.objWf npp e (Or.inl hEnpp)).2.1
        rw [hnpNs]; simp [hge]
      · cases hpo
    exact ⟨hne, hns, ⟨o.hdr, _, hHdr, hTag6⟩,
      ⟨lp, npp, tp, hlpC, hnpC, htpC, hlps, hnp, htys, hScIff⟩⟩
  · cases hp

/-- Concrete rejection witness for every non-`.inductDecl` decoded declaration: either scalar
(`.quotDecl`), OR non-scalar with `hdr.tag ≠ 6#8` (`axDecl`/`defnDecl`/`thmDecl`/`opaqueDecl`/
`mutualDefnDecl`)! -/
theorem lkDecodeInv_decl_nonInduct_reject {rt declPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64} {d : LkDecl}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m)
    (hden : lkDecodeModel.denDecl st declPtr d)
    (hNotInd : ∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) :
    isTaggedScalar declPtr = true ∨
    (isTaggedScalar declPtr = false ∧
      ∃ hdr Rh, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m ∧ hdr.tag ≠ 6#8) := by
  have hinv := lkDecodeInv_to_liveHeapInv hm
  have hCtorTag : ∀ {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      tag ≠ 6 → tag < 256 →
      LkTwoZoneCtor st.1 LkPersistMap.empty declPtr tag objs sc →
      isTaggedScalar declPtr = false ∧
        ∃ hdr Rh, (LeanObjHdr.bytesRep.atPtr declPtr hdr ⋆ Rh) m ∧ hdr.tag ≠ 6#8 := by
    intro tag objs sc hne6 hlt256 hc
    rcases hc with ⟨_, hns, ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩⟩
    · obtain ⟨Ro, hSep⟩ := lkLiveHeapInv_obj_sep hinv ho
      dsimp only [LkHeapObj.atPtr] at hSep
      refine ⟨hns, o.hdr, o.pay.atPtr declPtr o.cap ⋆ Ro, by fperm hSep, fun h6 => ?_⟩
      have htn := congrArg BitVec.toNat h6
      rw [htg] at htn; exact hne6 htn
    · cases hp
  have hdecl : LiveDeclIn st.1 declPtr d := hden.2
  cases d with
  | axDecl av =>
    rcases hdecl with ⟨_, hc, _⟩; exact Or.inr (hCtorTag (by decide) (by decide) hc)
  | defnDecl dv =>
    rcases hdecl with ⟨_, hc, _⟩; exact Or.inr (hCtorTag (by decide) (by decide) hc)
  | thmDecl tv =>
    rcases hdecl with ⟨_, hc, _⟩; exact Or.inr (hCtorTag (by decide) (by decide) hc)
  | opaqueDecl ov =>
    rcases hdecl with ⟨_, hc, _⟩; exact Or.inr (hCtorTag (by decide) (by decide) hc)
  | quotDecl =>
    have hq : declPtr = 9#64 := hdecl
    rw [hq]; exact Or.inl (by decide)
  | mutualDefnDecl ds =>
    rcases hdecl with ⟨_, hc, _⟩; exact Or.inr (hCtorTag (by decide) (by decide) hc)
  | inductDecl lps np tys isU => exact absurd rfl (hNotInd lps np tys isU)

/-- Split `region ctx 40` into `lkSfCtxMem ctx ...`. -/
theorem sfRegion40_to_lkSfCtxMem {ctx : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ctx 40 ⋆ R) m) :
    ∃ (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32),
      (lkSfCtxMem ctx c0 c1 c2 c3 c4 c5 ⋆ R) m := by
  obtain ⟨c0, c1, c2, c3, c4, c5, hm'⟩ := sf_region40_to_ctx hm
  exact ⟨c0, c1, c2, c3, c4, c5, by unfold lkSfCtxMem; unfold sfCtxMem at hm'; exact hm'⟩

/-- Split `region ops 56` into `lkSfIndTcOpsMem ops ...`. -/
theorem sfRegion56_to_lkSfIndTcOpsMem {ops : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region ops 56 ⋆ R) m) :
    ∃ (o0 o1 o2 o3 o4 o5 o6 : BitVec 64),
      (lkSfIndTcOpsMem ops o0 o1 o2 o3 o4 o5 o6 ⋆ R) m := by
  obtain ⟨vs, hl, hvs⟩ := sf_region_split_u64s (base := ops) (n := 7) (m := m) (by decide) hm
  rcases vs with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hl)
  refine ⟨o0, o1, o2, o3, o4, o5, o6, ?_⟩
  unfold lkSfIndTcOpsMem; simp only [array64, sep_emp, BitVec.add_assoc] at hvs ⊢
  framecalc using hvs

/-- Optional `u32` error-out slot: `emp` when `outErr = 0#64`, else `∃ old, cell32 outErr old`. -/
@[expose] def sfOptErrSlot (outErr : BitVec 64) : Mem 64 → Prop :=
  if outErr = 0#64 then emp else fun m => ∃ old : BitVec 32, cell (t := i32) outErr old m

/-- Exact postcondition of writing `e` to `sfOptErrSlot outErr`. -/
@[expose] def sfOptErrVal (outErr : BitVec 64) (e : BitVec 32) : Mem 64 → Prop :=
  if outErr = 0#64 then emp else cell (t := i32) outErr e

/-- Discharge `sfWriteOptU32 outErr e m K` directly from `(sfOptErrSlot outErr ⋆ P) m`, preserving
`P` untouched! -/
theorem sfWriteOptU32_of_slot {outErr : BitVec 64} {e : BitVec 32} {P : Mem 64 → Prop}
    {m : Mem 64} {K : Mem 64 → Prop}
    (hm : (sfOptErrSlot outErr ⋆ P) m)
    (hK : ∀ m', (sfOptErrVal outErr e ⋆ P) m' → K m') :
    sfWriteOptU32 outErr e m K := by
  unfold sfWriteOptU32; unfold sfOptErrSlot at hm; unfold sfOptErrVal at hK
  by_cases h0 : outErr = 0#64
  · rw [ite_eq_left h0] at hm hK ⊢; exact hK m hm
  · rw [ite_eq_right h0] at hm hK ⊢
    obtain ⟨m1, m2, hu, hd, ⟨old, hc⟩, hP⟩ := sep_iff.mp hm
    exact ⟨old, P, sep_iff.mpr ⟨m1, m2, hu, hd, hc, hP⟩, hK⟩

/-- Every `sfOptErrVal outErr e` weakens back to `sfOptErrSlot outErr`. -/
theorem sfOptErrVal_to_slot {outErr : BitVec 64} {e : BitVec 32} {m : Mem 64}
    (h : sfOptErrVal outErr e m) : sfOptErrSlot outErr m := by
  unfold sfOptErrVal at h; unfold sfOptErrSlot
  by_cases h0 : outErr = 0#64
  · rw [ite_eq_left h0] at h ⊢; exact h
  · rw [ite_eq_right h0] at h ⊢; exact ⟨e, h⟩

/-- Preserve `LkDecodeEnvData.mem` under any raw-preservation relation covering `m`. -/
theorem lkDecodeEnvData_preserve_on {d : LkDecodeEnvData} {stA stB : DecodeSt}
    {envRaw : BitVec 64} {m : Mem 64}
    (hm : d.mem stA envRaw m)
    (hraw : ∀ q sz tk, q ∈ m → lkDecodeModel.rawLive stA q sz tk →
      lkDecodeModel.rawLive stB q sz tk) :
    d.mem stB envRaw m := by
  have h1 := d.preserve (R := emp) (fun sz tk hne hl => hraw d.es sz tk ?_ hl)
    (by rwa [sep_emp])
  · rwa [sep_emp] at h1
  · unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
    cases htok : d.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some allocSz =>
      rw [htok] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
      have hS : ((lkEnvSlots d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
          lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen) m := by
        fperm hsp
      refine sep_mem_of_left hS fun _ hArr => ?_
      have hreg := sep_mono (P := lkEnvSlots d.es d.slots)
        (fun _ hs => by
          have hr := lkEnvSlots_to_region d.es d.slots
            (by have := hlv.2.2.1; have := hlv.2.2.2.2; omega) hs
          rwa [hslen] at hr) hArr
      exact lkDecodeRawLive_region_mem_base hlv hreg

/-- Preserve `LkDecodeTcStateData.mem` under any raw-preservation relation covering `m`. -/
theorem lkDecodeTcStateData_preserve_on {d : LkDecodeTcStateData} {stA stB : DecodeSt}
    {stPtr rt pool envPtr : BitVec 64} {m : Mem 64}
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
        have hreg := sep_mono (P := lkExprMapSlotsMem dM.es dM.slots)
          (fun _ hs => by
            have hr := lkExprMapSlotsMem_to_region_i dM.es dM.slots (by omega) hs
            rwa [hslen] at hr) hArr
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
        have hreg := sep_mono (P := lkExprPsetSlotsMem dS.es dS.slots)
          (fun _ hs => by
            have hr := lkExprPsetSlotsMem_to_region_i dS.es dS.slots (by omega) hs
            rwa [hslen] at hr) hArr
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

/-- Compositional `LkDecodePreservesOn` cancellation across one fresh `malloc p` → work → `free p`
bracket! -/
theorem lkDecodePreservesOn_malloc_free {st0 st1 st2 st3 : DecodeSt} {roots : Bag}
    {p : BitVec 64} {KeepRaw : BitVec 64 → Prop}
    (hp01 : lkDecodeModel.PreservesRoots st0 st1 roots)
    (hFresh : ∀ q sz tk, lkDecodeModel.rawLive st0 q sz tk → q ≠ p)
    (hp12 : LkDecodePreservesOn st1 st2 roots (fun q => q = p ∨ KeepRaw q))
    (hp23 : lkDecodeModel.PreservesRootsExcept st2 st3 roots p) :
    LkDecodePreservesOn st0 st3 roots KeepRaw :=
  ⟨fun q v hq hd => hp23.1 q v hq (hp12.1 q v hq (hp01.1 q v hq hd)),
   fun q sz tk hk hl =>
     hp23.2 q sz tk (hFresh q sz tk hl)
       (hp12.2 q sz tk (Or.inr hk) (hp01.2 q sz tk hl))⟩

/-! ## 2. Owned-Cache + Owned-`ngPfx` `LkTcState` Lifecycle (Anti-Vacuity Compliant!) -/

/-- **Owned-Cache + Owned-`ngPfx` `lkTcStateInitExtSpec` over `lkDecodeModel.inv` +
`LkDecodeEnvData` (`envRaw ≠ 0#64`)**:
uses `lkTcStateInitExt_decode_witness_rich` so `indTc0 := LkDecodeTcStateData.init nm
(lkTcEnvVerTag envRaw envData.ver)` has ALL 7 caches `0#64`, exact `envVer = lkTcEnvVerTag envRaw
envData.ver`, and `nm` realizing `lkKernelFreshName` cleanly rooted in `bagSingle nm` (handling
BOTH `MultiMayOom regs 46` AND `MultiMayOom regs 32` OOM rollback)! -/
theorem lkTcStateInitExt_decode_owned {rt stRaw pool envRaw : BitVec 64}
    {envData : LkDecodeEnvData} {st0 : DecodeSt} {roots : Bag} {F : Mem 64 → Prop}
    {m0 : Mem 64} {Q : Post [i32]}
    (hm0 : (lkDecodeModel.inv rt st0 roots ⋆ region stRaw 216 ⋆
      envData.mem st0 envRaw ⋆ F) m0)
    (hOom : ∀ (st' : DecodeSt) (extra : Bag) (m1 : Mem 64),
      lkDecodeModel.PreservesRoots st0 st' roots →
      (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆ region stRaw 216 ⋆
       envData.mem st' envRaw ⋆ F) m1 → Q (0#32, ()) m1)
    (hOk : ∀ (nm : BitVec 64) (st2 : DecodeSt) (m1 : Mem 64),
      lkDecodeModel.PreservesRoots st0 st2 roots →
      lkDecodeModel.denName st2 nm lkKernelFreshName →
      let indTc0 := LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)
      (lkDecodeModel.inv rt st2 (bagAdd indTc0.bag roots) ⋆
       indTc0.mem st2 stRaw rt pool envRaw ⋆
       envData.mem st2 envRaw ⋆ F) m1 →
      Q (1#32, ()) m1) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envRaw, ()) m0 Q (fun _ _ _ _ => False) := by
  obtain ⟨Fenv, hEnvEq⟩ := envData.ver_eq (st := st0) (envRaw := envRaw)
  have hFComb : (envData.mem st0 envRaw ⋆ F) = (cell64 (envRaw + 40#64) envData.ver ⋆ (Fenv ⋆ F)) :=
    by rw [hEnvEq, sep_assoc]
  refine lkTcStateInitExt_decode_witness_rich (st0 := st0) (roots := roots)
    (ver0 := envData.ver) (F := envData.mem st0 envRaw ⋆ F) (Or.inr ⟨Fenv ⋆ F, hFComb⟩)
    (by fperm hm0)
    (fun st' ex' m1 hp hm1 => by
      have hm1' := envData.preserve (st' := st') (fun sz tk _ hl => hp.2 _ sz tk hl)
        (by fperm hm1 : (envData.mem st0 envRaw ⋆ _) m1)
      exact hOom st' ex' m1 hp (by fperm hm1'))
    (fun nm st2 m1 hp hNm hm1 => by
      have hBag : (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw envData.ver)).bag =
          bagSingle nm := LkDecodeTcStateData.init_bag _ _
      have hm1e := envData.preserve (st' := st2) (fun sz tk _ hl => hp.2 _ sz tk hl)
        (by fperm hm1 : (envData.mem st0 envRaw ⋆ _) m1)
      have hm1t := sep_mono
        (P := lkTcStateMem stRaw rt pool envRaw nm 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
          0#64 0#64 0#64 0#64 0#64 0#64 (lkTcEnvVerTag envRaw envData.ver))
        (fun _ h => LkDecodeTcStateData.init_mem st2 h) (by fperm hm1e)
      exact hOk nm st2 m1 hp hNm (by rw [hBag]; fperm hm1t))

/-- **Owned-Cache + Owned-`ngPfx` `lkTcStateDestroyExtSpec` over `lkDecodeModel.inv`**:
wraps `lkTcStateDestroyExt_decode_any` to tear down ANY empty OR arbitrarily cache-populated
`LkDecodeTcStateData`, returning `region stPtr 216` while preserving `lkDecodeModel.inv` (and
therefore `LkTwoZoneExtInv` + `MultiHeapInv`), `rest`, `F`, and `LkDecodePreservesOn`! -/
theorem lkTcStateDestroyExt_decode_owned {rt stPtr pool envPtr : BitVec 64}
    {d : LkDecodeTcStateData} {st0 : DecodeSt} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []}
    (hm : (lkDecodeModel.inv rt st0 (bagAdd d.bag rest) ⋆
      d.mem st0 stPtr rt pool envPtr ⋆ F) m)
    (hQ : ∀ (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
      LkDecodePreservesOn st0 st' rest (fun q => q = stPtr ∨ ∀ mF, F mF → q ∈ mF) →
      (lkDecodeModel.inv rt st' (bagAdd extra rest) ⋆ region stPtr 216 ⋆ F) m' → Q () m') :
    lkTcStateDestroyExtSpec (stPtr, ()) m Q (fun _ _ _ _ => False) :=
  lkTcStateDestroyExt_decode_any hm hQ

/-- **Owned-Cache + Owned-`ngPfx` `LkTcState` Descriptor on `LkTwoZoneExtInv`** (ZERO
unconstrained `sfTcStateInitMem`!): records the freshly allocated `"_kernel_fresh"` string `s` and
`LkName` `nm` (`rc = 1#32`, disjoint from `H_outer`) plus all 7 empty (`0#64`) caches! -/
structure SfOwnedTcStateExtData (H_outer : LkHeapMap) where
  s       : BitVec 64
  nm      : BitVec 64
  capS    : Nat
  capNm   : Nat
  envVer  : BitVec 64
  sNeNm   : s ≠ nm
  sFresh  : H_outer s = none
  nmFresh : H_outer nm = none
  h46     : 46 ≤ capS
  hcapS   : capS = allocCap 46
  h32     : 32 ≤ capNm
  hcapNm  : capNm = allocCap 32

/-- The owned `"_kernel_fresh"` string object in `SfOwnedTcStateExtData`. -/
@[expose] def SfOwnedTcStateExtData.strObj {H : LkHeapMap} (d : SfOwnedTcStateExtData H) :
    LkHeapObj :=
  { hdr := lkStrHdr, cap := d.capS, pay := .string 14 14 13 lkKernelFreshBytes }

/-- The owned `"_kernel_fresh"` `LkName` object in `SfOwnedTcStateExtData`. -/
@[expose] def SfOwnedTcStateExtData.nmObj {H : LkHeapMap} (d : SfOwnedTcStateExtData H) :
    LkHeapObj :=
  let hashV := lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64)
  { hdr := lkMkCtorHdr 1 2 8, cap := d.capNm
  , pay := .ctor [1#64, d.s] (scalarToBytes i64 hashV) }

/-- Extended heap map `H` with `d`'s privately owned `s` and `nm` (`rc = 1#32`). -/
@[expose] def SfOwnedTcStateExtData.heap {H : LkHeapMap} (d : SfOwnedTcStateExtData H) :
    LkHeapMap :=
  (H.insert d.s d.strObj).insert d.nm d.nmObj

/-- Exact `LkTcState` 216-byte struct footprint for `SfOwnedTcStateExtData` (`c0..s1 = 0#64`,
`ngPfx = d.nm`, `ngIdx = 0#64`, `envVer = d.envVer`). -/
@[expose] def SfOwnedTcStateExtData.structMem {H : LkHeapMap} (d : SfOwnedTcStateExtData H)
    (stRaw rt pool envPtr : BitVec 64) : Mem 64 → Prop :=
  lkTcStateMem stRaw rt pool envPtr d.nm 0#64
    0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64
    0#64 0#64 0#64 0#64 0#64 0#64 d.envVer

/-- Post-teardown heap predicate for `lkTcStateDestroyExt_twoZoneExt_owned`: EITHER exact original
`H` (normal free of both `d.nm` and `d.s`) OR `H` plus `del_stack`-OOM-sticky `d.s` (`H ⊆_heap H'`
in BOTH cases!). -/
@[expose] def SfOwnedTcStateExtData.postDestroyHeap {H : LkHeapMap} (d : SfOwnedTcStateExtData H)
    (H' : LkHeapMap) : Prop :=
  H' = H ∨ H' = H.insert d.s { d.strObj with hdr := { d.strObj.hdr with rc := lkRcStuckSt } }

theorem SfOwnedTcStateExtData.postDestroyHeap_mono {H H' : LkHeapMap}
    {d : SfOwnedTcStateExtData H} (h : d.postDestroyHeap H') : H ⊆_heap H' := by
  intro q o _ hqo
  rcases h with rfl | rfl
  · exact ⟨o, hqo, rfl, rfl, rfl, rfl⟩
  · have hqs : q ≠ d.s := fun heq => by subst heq; rw [d.sFresh] at hqo; cases hqo
    exact ⟨o, by rw [lkHeapMap_insert_ne _ hqs]; exact hqo, rfl, rfl, rfl, rfl⟩

/-- **Direct `LkTwoZoneExtInv` Witness (`lkTcStateInitExt_twoZoneExt_owned`)**:
executes REAL `lkTcStateInitExtSpec` on `LkTwoZoneExtInv rt H LkPersistMap.empty ext` (handling BOTH
`MultiMayOom regs 46` AND `MultiMayOom regs 32` via freeing `lkTwoZoneExt_dec_free_step`!) and
produces owned-cache + owned-`ngPfx` `SfOwnedTcStateExtData H` (ZERO unconstrained
`sfTcStateInitMem`, ZERO `ExtraLivePinSafe` on raw buffers, ZERO `Frame` stealing
`lkDelStackMem`!). -/
theorem lkTcStateInitExt_twoZoneExt_owned {rt stRaw pool envPtr ver0 : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i32]}
    (henvNe : envPtr ≠ 0#64)
    (hExtFr : LkExtFramed ext (region stRaw 216 ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F))
    (hNoWrap : ∀ w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext 0, w.rm.liveObjs + 2 < 2 ^ 64)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      region stRaw 216 ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F) m0)
    (hOom : ∀ m1,
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       region stRaw 216 ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F) m1 → Q (0#32, ()) m1)
    (hOk : ∀ (d : SfOwnedTcStateExtData H) (m1 : Mem 64),
      d.envVer = lkTcEnvVerTag envPtr ver0 →
      (LkTwoZoneExtInv rt d.heap LkPersistMap.empty ext ⋆
       d.structMem stRaw rt pool envPtr ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F) m1 →
      Q (1#32, ()) m1) :
    lkTcStateInitExtSpec (stRaw, rt, pool, envPtr, ()) m0 Q (fun _ _ _ _ => False) := by
  let Rest0 : Mem 64 → Prop := LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F
  refine ⟨ver0, Rest0, by rw [ite_eq_right henvNe]; dsimp only [Rest0]; fperm hm0, fun m1 hm1 => ?_⟩
  rw [ite_eq_right henvNe] at hm1
  let stNoNg : Mem 64 → Prop :=
    cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆
    cell64 (stRaw + 208#64) (lkTcEnvVerTag envPtr ver0)
  have hPreEq : lkTcStateInitPreNgen stRaw rt pool envPtr (lkTcEnvVerTag envPtr ver0) =
      (region (stRaw + 24#64) 16 ⋆ stNoNg) := by
    funext x; apply propext; unfold lkTcStateInitPreNgen; dsimp only [stNoNg]
    constructor <;> intro hx <;> fperm hx
  rw [hPreEq] at hm1
  have hExtFr1 : LkExtFramed ext (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆
      cell64 (envPtr + 40#64) ver0 ⋆ F) := fun q c hqc mx hmx => by
    have hReg := sep_mono (P := region (stRaw + 24#64) 16 ⋆ stNoNg) (P' := region stRaw 216)
      (fun _ h => by
        obtain ⟨m1a, m1b, hu1, hd1, h16, hno⟩ := sep_iff.mp h
        obtain ⟨vs, hl, ha⟩ := sf_region_split_u64s (base := stRaw + 24#64) (n := 2)
          (m := m1a) (R := emp) (by decide) (by rwa [sep_emp])
        rcases vs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hl)
        rw [sep_emp] at ha; simp only [array64, sep_emp, BitVec.add_assoc] at ha
        have h16c : (lkNameGenMem (stRaw + 24#64) a b ⋆ stNoNg) _ :=
          sep_iff.mpr ⟨m1a, m1b, hu1, hd1, by
            unfold lkNameGenMem; rw [show stRaw + 24#64 + 8#64 = stRaw + (24#64 + 8) by
              rw [BitVec.add_assoc]; rfl]; fperm ha, hno⟩
        have hst := lkTcStateMem_emptyCaches_to_region216_i (st := stRaw) (R := emp)
          (by unfold lkTcStateMem; dsimp only [stNoNg] at h16c; rw [sep_emp]; fperm h16c)
        rwa [sep_emp] at hst)
      (by fperm hmx : ((region (stRaw + 24#64) 16 ⋆ stNoNg) ⋆
        (cell64 (envPtr + 40#64) ver0 ⋆ F)) mx)
    exact hExtFr q c hqc mx (by fperm hReg)
  rcases sep_pure_l.mp (by dsimp only [Rest0] at hm1; fperm hm1 :
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
     (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F)) m1) with ⟨_, hZ0⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hZ0 :
    (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆
      cell64 (envPtr + 40#64) ver0 ⋆ F)) m1)
  have hNw0 := hNoWrap w0
  let Rw0 := lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
    lkHeapObjsMem H w0.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
  rw [lkPersistMem_empty_eq_emp, emp_sep] at hmW0
  refine ⟨w0.regs, w0.live, w0.rm, Rw0 ⋆ stNoNg ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F,
    by dsimp only [LkZoneCoreData.mem, Rw0] at hmW0 ⊢; fperm hmW0,
    fun mOom _ hmOom => ?_, fun s m2 hs => ?_⟩
  · simp only [↓reduceIte]
    have hZ := lkZoneCore_pack w0 (F := lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stNoNg ⋆
        cell64 (envPtr + 40#64) ver0 ⋆ F)
      (by dsimp only [LkZoneCoreData.mem, Rw0] at hmOom ⊢; fperm hmOom)
    have hReg := lkTcStateMem_emptyCaches_to_region216_i (st := stRaw) (m := mOom)
      (R := LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F)
      (by unfold lkTcStateMem
          have hT : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
              (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ stNoNg ⋆
               cell64 (envPtr + 40#64) ver0 ⋆ F)) mOom :=
            sep_pure_l.mpr ⟨fun _ => Or.inr rfl,
              by rw [lkPersistMem_empty_eq_emp, sep_emp]; fperm hZ⟩
          dsimp only [stNoNg] at hT; fperm hT)
    exact hOom mOom (by fperm hReg)
  · rcases hs with ⟨regs1, cap1, _, hsNe, hsAl, hsNs, h46, hcap1, hlvNoneS, hm2⟩
    have hcap1Fit : cap1 ≤ 2 ^ 64 := by rw [hcap1]; decide
    obtain ⟨hSWf, hSAtEq⟩ := lkStrObj_atPtr_i (s := s) h46 hcap1Fit
    let sObj : LkHeapObj :=
      { hdr := lkStrHdr, cap := cap1, pay := .string 14 14 13 lkKernelFreshBytes }
    have hSMem : lkStringMemAt s (lkKernelFreshBytes.take 13) m2 :=
      lkKernelFresh_strMemAt_i (by fperm hm2)
    have ⟨hsFresh, hm2Ext⟩ := lkZoneCore_insert_fresh_obj (eo := sObj) (regs' := regs1) (m' := m2)
      (F := region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F)
      w0 hsNe hsNs hsAl (by dsimp only [sObj]; decide) hSWf (fun _ _ h => by cases h) hlvNoneS
      (by dsimp only [Rw0] at hm2; rw [hSAtEq, show sObj.cap = cap1 from rfl]; fperm hm2) (by omega)
    rcases sep_pure_l.mp hm2Ext with ⟨_, hZ1⟩
    rw [lkPersistMem_empty_eq_emp, sep_emp] at hZ1
    obtain ⟨w1, hmW1⟩ := lkZoneCore_unpack hZ1
    have hNw1 : w1.rm.liveObjs + 1 < 2 ^ 64 := by
      have hLen : w1.addrs.length = w0.addrs.length + 1 := by
        have hSub1 : ∀ x, x ∈ w1.addrs ↔ x = s ∨ x ∈ w0.addrs := fun x => by
          rw [← w1.domH x, ← w0.domH x]
          by_cases hxs : x = s
          · subst hxs; simp [lkHeapMap_insert_self]
          · simp [lkHeapMap_insert_ne _ hxs, hxs]
        have hsNotA0 : s ∉ w0.addrs := fun hm => by
          obtain ⟨o, ho⟩ := (w0.domH s).mpr hm; rw [hsFresh] at ho; cases ho
        have hPerm := (List.perm_ext_iff_of_nodup w1.nd (List.nodup_cons.mpr ⟨hsNotA0, w0.nd⟩)).mpr
          (fun x => by simp [hSub1])
        simpa using hPerm.length_eq
      have h1 := w1.liveObjs; have h0 := w0.liveObjs
      simp only [List.length_nil, Nat.add_zero] at h1 h0; omega
    let Rw1 := lkDelStackMem w1.rm [] w1.dsRest w1.dsCapBytes ⋆
      lkHeapObjsMem (H.insert s sObj) w1.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []
    refine ⟨1723#64, lkKernelFreshBytes.take 13, w1.regs, w1.live, w1.rm,
      Rw1 ⋆ region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F,
      by simp [lkNameHashAt, isTaggedScalar], hSMem,
      by dsimp only [LkZoneCoreData.mem, Rw1] at hmW1 ⊢; fperm hmW1,
      fun mOom _ hmOom => ?_, fun nm m3 hnm => ?_⟩
    · have hmOomExt : (LkTwoZoneExtInv rt (H.insert s sObj) LkPersistMap.empty ext ⋆
          (region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F)) mOom :=
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by
          rw [lkPersistMem_empty_eq_emp, sep_emp]
          exact lkZoneCore_pack w1 (F := region (stRaw + 24#64) 16 ⋆ stNoNg ⋆
              cell64 (envPtr + 40#64) ver0 ⋆ F)
            (by dsimp only [LkZoneCoreData.mem, Rw1] at hmOom ⊢; fperm hmOom)⟩
      refine Or.inl (Or.inl (Or.inr (by
        dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
        have hDropS : LkWorklistDropOomSafe LkPersistMap.empty (Eq H) 0 s sObj
            ((H.insert s sObj).erase s) [] LkHeapMap.empty := by
          simp only [LkWorklistDropOomSafe, sObj, LkObjPayload.children, LkDecChildrenOomPost]
          refine ⟨trivial, trivial, ?_⟩
          funext q; by_cases hqs : q = s
          · subst hqs; rw [lkHeapMap_erase_self, hsFresh]
          · rw [lkHeapMap_erase_ne _ hqs, lkHeapMap_insert_ne _ hqs]
        refine Or.inl (lkTwoZoneExt_dec_free_step hExtFr1 hmOomExt
          (lkHeapMap_insert_self H s sObj) (by dsimp only [sObj]; decide)
          hDropS fun H' m3 hH' hm3 => ?_)
        subst hH'
        refine ⟨LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ stNoNg ⋆
          cell64 (envPtr + 40#64) ver0 ⋆ F, by fperm hm3, ?_⟩
        rw [ite_eq_left rfl]; intro m4 hm4; simp only [↓reduceIte]
        have hReg := lkTcStateMem_emptyCaches_to_region216_i (st := stRaw) (m := m4)
          (R := LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F)
          (by unfold lkTcStateMem; dsimp only [stNoNg] at hm4; fperm hm4)
        exact hOom m4 (by fperm hReg))))
    · rcases hnm with ⟨regs2, cap2, _, hnmNe, hnmAl, hnmNs, h32, hcap2, hlvNoneNm, hm3⟩
      have hcap2Fit : cap2 ≤ 2 ^ 64 := by rw [hcap2]; decide
      generalize hhv : lkMixHash 1723#64 (lkHashStrBytes (lkKernelFreshBytes.take 13) 11#64) = hashV
        at hm3
      obtain ⟨hNWf, hNAtEq⟩ := lkNameObj_atPtr_i (p := nm) (pre := 1#64) (s := s) (hash := hashV)
        h32 hcap2Fit
      let nmObj : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 2 8, cap := cap2
        , pay := .ctor [1#64, s] (scalarToBytes i64 hashV) }
      have ⟨hnmFresh1, hm3Ext⟩ := lkZoneCore_insert_fresh_obj (eo := nmObj)
        (regs' := regs2) (m' := m3)
        (F := region (stRaw + 24#64) 16 ⋆ stNoNg ⋆ cell64 (envPtr + 40#64) ver0 ⋆ F)
        w1 hnmNe hnmNs hnmAl (by dsimp only [nmObj]; decide) hNWf (fun _ _ h => by cases h)
        hlvNoneNm
        (by dsimp only [Rw1] at hm3; rw [hNAtEq, show nmObj.cap = cap2 from rfl]; fperm hm3) hNw1
      have hsNeNm : s ≠ nm := fun heq => by
        subst heq; rw [lkHeapMap_insert_self] at hnmFresh1; cases hnmFresh1
      have hnmFresh : H nm = none := by
        rw [lkHeapMap_insert_ne _ hsNeNm.symm] at hnmFresh1; exact hnmFresh1
      let d : SfOwnedTcStateExtData H :=
        { s := s, nm := nm, capS := cap1, capNm := cap2, envVer := lkTcEnvVerTag envPtr ver0
        , sNeNm := hsNeNm, sFresh := hsFresh, nmFresh := hnmFresh
        , h46 := h46, hcapS := hcap1, h32 := h32, hcapNm := hcap2 }
      have hHeapEq : (H.insert s sObj).insert nm nmObj = d.heap := by
        unfold SfOwnedTcStateExtData.heap SfOwnedTcStateExtData.strObj SfOwnedTcStateExtData.nmObj
        dsimp only [d, sObj, nmObj]; rw [hhv]
      rw [hHeapEq] at hm3Ext
      refine ⟨LkTwoZoneExtInv rt d.heap LkPersistMap.empty ext ⋆ stNoNg ⋆
        cell64 (envPtr + 40#64) ver0 ⋆ F, by fperm hm3Ext, ?_⟩
      rw [ite_eq_right hnmNe]; intro m4 hm4
      simp only [show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
      exact hOk d m4 rfl (by
        unfold SfOwnedTcStateExtData.structMem lkTcStateMem; dsimp only [stNoNg, d] at hm4 ⊢
        fperm hm4)

/-- **Direct `LkTwoZoneExtInv` `lkTcStateDestroyExtSpec` Witness
(`lkTcStateDestroyExt_twoZoneExt_owned`)**:
executes REAL freeing `lkTcStateDestroyExtSpec` on `SfOwnedTcStateExtData H`, freeing `d.nm` and
recursively reclaiming (or `del_stack`-OOM-freezing) `d.s` via `lkTwoZoneExt_dec_free_step` (zero
mocks!), clearing all 7 empty caches, and returning `region stRaw 216` + `LkTwoZoneExtInv rt H'`
with `d.postDestroyHeap H'` (`H ⊆_heap H'`)! -/
theorem lkTcStateDestroyExt_twoZoneExt_owned {rt stRaw pool envPtr : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {d : SfOwnedTcStateExtData H}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post []}
    (hExtFr : LkExtFramed ext (d.structMem stRaw rt pool envPtr ⋆ F))
    (hm : (LkTwoZoneExtInv rt d.heap LkPersistMap.empty ext ⋆
      d.structMem stRaw rt pool envPtr ⋆ F) m)
    (hQ : ∀ (H' : LkHeapMap) (m' : Mem 64),
      d.postDestroyHeap H' → H ⊆_heap H' →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ region stRaw 216 ⋆ F) m' → Q () m') :
    lkTcStateDestroyExtSpec (stRaw, ()) m Q (fun _ _ _ _ => False) := by
  have hMap0 : ∀ (mp : BitVec 64) (Rm : Mem 64 → Prop) (mx : Mem 64) (K : Post []),
      (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprMapMem mp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      lkCps lkExprMapDestroyExtSpec (rt, mp, ()) K mx := fun mp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
      ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
  have hPset0 : ∀ (sp : BitVec 64) (Rm : Mem 64 → Prop) (mx : Mem 64) (K : Post []),
      (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx →
      (∀ mx', (lkExprPsetMem sp 0#64 0#64 0#64 ⋆ Rm) mx' → K () mx') →
      lkCps lkExprPsetDestroyExtSpec (rt, sp, ()) K mx := fun sp Rm mx K hmx hKx =>
    ⟨0#64, 0#64, 0#64, Rm, hmx, by simp only [↓reduceIte]; exact fun mx1 hmx1 =>
      ⟨0#64, 0#64, 0#64, Rm, hmx1, by simp only [↓reduceIte]; exact hKx⟩⟩
  let StRest := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64 ⋆ lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64 ⋆
    lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64 ⋆ lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64 ⋆
    lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64 ⋆ cell64 (stRaw + 208#64) d.envVer
  have hExtFr1 : LkExtFramed ext (lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ StRest ⋆ F) :=
    fun q c hqc mx hmx => by
      obtain ⟨mS, _, _, _, hdS, _⟩ := sep_iff.mp (by fperm hm :
        (d.structMem stRaw rt pool envPtr ⋆
         (LkTwoZoneExtInv rt d.heap LkPersistMap.empty ext ⋆ F)) m)
      have hreg2 := lkTcStateMem_emptyCaches_to_region216_i (st := stRaw) (R := emp) (m := mS)
        (by unfold SfOwnedTcStateExtData.structMem at hdS; rwa [sep_emp])
      rw [sep_emp] at hreg2; obtain ⟨bs2, hbs2, hAt2⟩ := hreg2
      obtain ⟨m1, mF, hu, hd, h1, hF⟩ := sep_iff.mp (by fperm hmx :
        ((lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ StRest) ⋆ F) mx)
      have hreg1 := lkTcStateMem_emptyCaches_to_region216_i (st := stRaw) (R := emp) (m := m1)
        (by unfold lkTcStateMem; dsimp only [StRest] at h1; rw [sep_emp]; fperm h1)
      rw [sep_emp] at hreg1; obtain ⟨bs1, hbs1, hAt1⟩ := hreg1
      have hdom : ∀ k, k ∈ m1 ↔ k ∈ mS := fun k => by
        rw [hAt1, hAt2, mem_At_iff, mem_At_iff, hbs1, hbs2]
      have hd2 : mS.inter mF = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
        exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
              exact ⟨(hdom k).mpr hk.1, hk.2⟩)
      have hqIn2 := hExtFr q c hqc (mS.union mF) (sep_iff.mpr ⟨mS, mF, rfl, hd2, hdS, hF⟩)
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hqIn2
      exact hqIn2.imp (hdom q).mpr id
  have hSNotSc : isTaggedScalar d.s = false := by
    rcases sep_pure_l.mp (by fperm hm :
      (LkTwoZoneExtInv rt d.heap LkPersistMap.empty ext ⋆
       (d.structMem stRaw rt pool envPtr ⋆ F)) m) with ⟨_, hZ⟩
    obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hZ :
      (LkZoneCoreInv rt d.heap [] LkHeapMap.empty 0 ext 0 ⋆ _) m)
    exact (w.objWf d.s d.strObj (Or.inl (by
      dsimp only [SfOwnedTcStateExtData.heap]
      rw [lkHeapMap_insert_ne _ d.sNeNm, lkHeapMap_insert_self]))).2.1
  have hSNe0 : d.s ≠ 0#64 := by
    rcases sep_pure_l.mp (by fperm hm :
      (LkTwoZoneExtInv rt d.heap LkPersistMap.empty ext ⋆
       (d.structMem stRaw rt pool envPtr ⋆ F)) m) with ⟨_, hZ⟩
    obtain ⟨w, _⟩ := lkZoneCore_unpack (by fperm hZ :
      (LkZoneCoreInv rt d.heap [] LkHeapMap.empty 0 ext 0 ⋆ _) m)
    exact (w.objWf d.s d.strObj (Or.inl (by
      dsimp only [SfOwnedTcStateExtData.heap]
      rw [lkHeapMap_insert_ne _ d.sNeNm, lkHeapMap_insert_self]))).1
  have hDropNm : LkWorklistDropOomSafe LkPersistMap.empty d.postDestroyHeap 1 d.nm d.nmObj
      (d.heap.erase d.nm) [] LkHeapMap.empty := by
    have hErNm : d.heap.erase d.nm = H.insert d.s d.strObj := by
      funext q; by_cases hq : q = d.nm
      · subst hq; rw [lkHeapMap_erase_self, lkHeapMap_insert_ne _ d.sNeNm.symm, d.nmFresh]
      · dsimp only [SfOwnedTcStateExtData.heap]
        rw [lkHeapMap_erase_ne _ hq, lkHeapMap_insert_ne _ hq]
    have hErS : (H.insert d.s d.strObj).erase d.s = H := by
      funext q; by_cases hq : q = d.s
      · subst hq; rw [lkHeapMap_erase_self, d.sFresh]
      · rw [lkHeapMap_erase_ne _ hq, lkHeapMap_insert_ne _ hq]
    have hErQ : (LkHeapMap.empty.insert d.s d.strObj).erase d.s = LkHeapMap.empty := by
      funext q; by_cases hq : q = d.s
      · subst hq; rw [lkHeapMap_erase_self]; rfl
      · rw [lkHeapMap_erase_ne _ hq, lkHeapMap_insert_ne _ hq]
    have hStuckEq : (H.insert d.s d.strObj).insert d.s
        { d.strObj with hdr := { d.strObj.hdr with rc := lkRcStuckSt } } =
        H.insert d.s { d.strObj with hdr := { d.strObj.hdr with rc := lkRcStuckSt } } := by
      funext q; by_cases hq : q = d.s
      · subst hq; simp [lkHeapMap_insert_self]
      · simp [lkHeapMap_insert_ne _ hq]
    unfold LkWorklistDropOomSafe
    simp only [SfOwnedTcStateExtData.nmObj, LkObjPayload.children, LkDecChildrenOomPost,
      LkDecChildOomPost, hErNm]
    rw [ite_eq_left (Or.inr (by decide)),
      ite_eq_right (not_or.mpr ⟨hSNe0, by rw [hSNotSc]; decide⟩)]
    have hRcS : lkRcIsLastRef d.strObj.hdr.rc = true := by
      dsimp only [SfOwnedTcStateExtData.strObj]; decide
    simp only [LkPersistMap.empty, lkHeapMap_insert_self, hRcS, ↓reduceIte]
    refine ⟨Or.inr ⟨[], d.s, d.strObj, rfl, lkHeapMap_insert_self _ _ _, ?_⟩,
      Or.inl ⟨trivial, trivial, Or.inr hStuckEq⟩⟩
    unfold LkWorklistDropOomSafe
    simp only [SfOwnedTcStateExtData.strObj, LkObjPayload.children, LkDecChildrenOomPost]
    exact ⟨trivial, hErQ, Or.inl hErS⟩
  have hRcNm : lkRcIsLastRef d.nmObj.hdr.rc = true := by
    dsimp only [SfOwnedTcStateExtData.nmObj]; decide
  unfold SfOwnedTcStateExtData.structMem lkTcStateMem at hm
  refine ⟨rt, _, by fperm hm, d.nm, 0#64, _, by fperm hm, fun m1 hm1 => ?_⟩
  refine Or.inl (lkTwoZoneExt_dec_free_step hExtFr1 (by dsimp only [StRest]; fperm hm1)
    (lkHeapMap_insert_self _ d.nm d.nmObj) hRcNm hDropNm fun H' m2 hPost hm2 => ?_)
  let Rcore := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F
  let M0 := lkExprMapMem (stRaw + 40#64) 0#64 0#64 0#64
  let M1 := lkExprMapMem (stRaw + 64#64) 0#64 0#64 0#64
  let M2 := lkExprMapMem (stRaw + 88#64) 0#64 0#64 0#64
  let M3 := lkExprMapMem (stRaw + 112#64) 0#64 0#64 0#64
  let M4 := lkExprMapMem (stRaw + 136#64) 0#64 0#64 0#64
  let S0 := lkExprPsetMem (stRaw + 160#64) 0#64 0#64 0#64
  let S1 := lkExprPsetMem (stRaw + 184#64) 0#64 0#64 0#64
  let Rf0 := cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆
    lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ cell64 (stRaw + 208#64) d.envVer ⋆ Rcore
  refine hMap0 (stRaw + 40#64) (M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m2 _
    (by dsimp only [StRest, Rf0, Rcore, M0, M1, M2, M3, M4, S0, S1] at hm2 ⊢; fperm hm2)
    fun m3 hm3 =>
    hMap0 (stRaw + 64#64) (M0 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m3 _ (by fperm hm3) fun m4 hm4 =>
    hMap0 (stRaw + 88#64) (M0 ⋆ M1 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m4 _ (by fperm hm4) fun m5 hm5 =>
    hMap0 (stRaw + 112#64) (M0 ⋆ M1 ⋆ M2 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rf0) m5 _ (by fperm hm5) fun m6 hm6 =>
    hMap0 (stRaw + 136#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ S0 ⋆ S1 ⋆ Rf0) m6 _ (by fperm hm6) fun m7 hm7 =>
    hPset0 (stRaw + 160#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S1 ⋆ Rf0) m7 _ (by fperm hm7) fun m8 hm8 =>
    hPset0 (stRaw + 184#64) (M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ Rf0) m8 _ (by fperm hm8) fun m9 hm9 =>
      ⟨envPtr, d.envVer, cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆
        lkNameGenMem (stRaw + 24#64) 1#64 0#64 ⋆ M0 ⋆ M1 ⋆ M2 ⋆ M3 ⋆ M4 ⋆ S0 ⋆ S1 ⋆ Rcore,
        by dsimp only [Rf0] at hm9; fperm hm9,
        fun m10 hm10 => hQ H' m10 hPost (d.postDestroyHeap_mono hPost) (by
          have hst := lkTcStateMem_emptyCaches_to_region216_i (st := stRaw) (m := m10) (R := Rcore)
            (by unfold lkTcStateMem; dsimp only [M0, M1, M2, M3, M4, S0, S1] at hm10; fperm hm10)
          dsimp only [Rcore] at hst; fperm hst)⟩

/-- Non-null `LkDecodeEnvData.es` lies in the memory footprint of `d.mem st envRaw`. -/
theorem lkDecodeEnvData_es_mem {d : LkDecodeEnvData} {st : DecodeSt} {envRaw : BitVec 64}
    {m : Mem 64} (hne : d.es ≠ 0#64) (hm : d.mem st envRaw m) : d.es ∈ m := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
  cases htok : d.tokEs with
  | none => rw [htok] at hm; exact False.elim hm
  | some allocSz =>
    rw [htok] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots d.es d.slots ⋆
        lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
        lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen) m := by
      fperm hsp
    refine sep_mem_of_left hS fun _ hArr => ?_
    have hreg := sep_mono (P := lkEnvSlots d.es d.slots)
      (fun _ hs => by
        have hr := lkEnvSlots_to_region d.es d.slots
          (by have := hlv.2.2.1; have := hlv.2.2.2.2; omega) hs
        rwa [hslen] at hr) hArr
    exact lkDecodeRawLive_region_mem_base hlv hreg

end

/-! ## 3. Direct `#assert_std3` Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkDecodeInv_to_twoZoneExt
#assert_std3 lkDecodeInv_to_multiHeapInv
#assert_std3 lkDecodeInv_to_liveHeapInv
#assert_std3 lkDecodeInv_obj_sep
#assert_std3 lkDecodeInv_decl_induct_fields
#assert_std3 lkDecodeInv_decl_nonInduct_reject
#assert_std3 sfRegion40_to_lkSfCtxMem
#assert_std3 sfRegion56_to_lkSfIndTcOpsMem
#assert_std3 sfOptErrSlot
#assert_std3 sfOptErrVal
#assert_std3 sfWriteOptU32_of_slot
#assert_std3 sfOptErrVal_to_slot
#assert_std3 lkDecodeEnvData_preserve_on
#assert_std3 lkDecodeTcStateData_preserve_on
#assert_std3 lkDecodePreservesOn_malloc_free
#assert_std3 lkTcStateInitExt_decode_owned
#assert_std3 lkTcStateDestroyExt_decode_owned
#assert_std3 SfOwnedTcStateExtData
#assert_std3 SfOwnedTcStateExtData.strObj
#assert_std3 SfOwnedTcStateExtData.nmObj
#assert_std3 SfOwnedTcStateExtData.heap
#assert_std3 SfOwnedTcStateExtData.structMem
#assert_std3 SfOwnedTcStateExtData.postDestroyHeap
#assert_std3 SfOwnedTcStateExtData.postDestroyHeap_mono
#assert_std3 lkTcStateInitExt_twoZoneExt_owned
#assert_std3 lkTcStateDestroyExt_twoZoneExt_owned
#assert_std3 lkDecodeEnvData_es_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeBase
