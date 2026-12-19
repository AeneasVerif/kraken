/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaTotalSafetyWpAll
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Plain-Mode Per-Declaration Total Safety Foundation (`SingleFile/UnivDeclStepTotalSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `XPost := False`, `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) Wave-E5 Track
`hSafe-A` foundation:

1. **Exact `MultiHeapInv` Live-Bounds & Bidirectional `lkDecodeInv ↔ LkTwoZoneExtInv + LkRcInv`:**
   - `multiHeapInv_live_bounds`: every live block in `MultiHeapInv rt regs live` satisfies
     `p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ 16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64`.
   - `lkDecodeInv_to_twoZoneExt_rc`: projects any `lkDecodeModel.inv rt st roots ⋆ F` directly into
     `LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 ⋆ F`, `LkRcInv st.1 roots`, `LkHeapWf st.1`,
     `LkHeapNoDanglingH st.1`, `LkHeapCsSzStWf st.1`, and `LkDecodeMpzWf st.1`.
   - `lkTwoZoneExt_rc_to_decodeInv` & `lkTwoZoneExt_rc_to_decodeInv_mpzBoundLe`: packs ANY
     `LkTwoZoneExtInv rt H' LkPersistMap.empty raw' ⋆ F` + `LkRcInv H' R'` + `LkHeapNoDanglingH H'`
     + `LkObjCsSzWf` + `LkHeapMpzBoundLe H'` (`≤ lkMaxMpzLimbs`) + `LkExtFramed raw' F` back into
     `∃ ex', (lkDecodeModel.inv rt (H', raw') (bagAdd ex' R') ⋆ F) m'`!
2. **Concrete Loop-Carried `sfSafeEnvInv` & `sfSafeTcInv` on `DecodeSt`:**
   - `sfSafeEnvInv` (full open-addressing hash-table well-formedness: power-of-2 `cap < 2^59`,
     `allocCap (cap * 32)`, `slots.length = cap`, `lkEnvCountUsed = len`, `len + tombs ≤ cap`,
     `LkEnvProbeWf`, sound occupied `(name, cinfo)` denotations, zeroed unused names, key
     uniqueness) with **unconditional** `sfSafeEnvInv_empty` (`∀ st envRaw ≠ 0`) and exact bridge
     `sfSafeEnvInv_to_lkEnvLiveMemWf` to `UnivAddDeclOwned.lkEnvLiveMemWf`!
   - `sfSafeTcInv` (`ngPfx ≠ 0` denoting a live `LkName`, plus power-of-2 well-formedness, slot
     state `{0, 1}`, `countUsed ≤ len`, and live expression denotations for all 5 `LkExprMap` and
     2 `LkExprPairSet` caches) with `sfSafeTcInv_init`, `sfSafeTcInv_mvInit`, and
     `sfSafeTcInv_mvLocal : SfMvTcInvLocal`!
3. **Stage A — Unconditional Real-C0 `lk_sf_check_decl_hooks` Total-Safety Reduction:**
   - `SfAdCbAddrs ro`, `SfAddDeclStepTotalSafe S_addDecl ro rt`,
   - `sfDeclStepTotalSafe_of_checkDeclHooks`: reduces `SfDeclStepTotalSafe` of real compiled
     `lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec S_addDecl` (handling ALL OOM
     rollbacks on `40` B `ctx` and `56` B `ops`, plus post-`lk_env_add_decl` frees on ANY `rc`)
     100% unconditionally to `SfAddDeclStepTotalSafe S_addDecl ro rt`!
   - `sf3b_has_check_decl_hooks_gen`: lifts real compiled `lk_sf_check_decl_hooks.body` directly
     into `sf3bEnvAt ... sf3bPreDeclsHooks`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.Lib (liveAt_some_bounds)
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.ExprMap Core.ProofsTwoZone Core.ProofsCoreAlgExprMap
open Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.AddDeclProofs
open TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.EngineWpState
open Kernel Wp Wp2 FullWpCanon FullWpBadHdr FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclIndWp
open UnivTcWhnfDeepWpBase
open UnivTcCicEnvWpBase UnivTcCicEnvWpInv
open UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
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
    throwError "SingleFile.UnivDeclStepTotalSafeBase leaked arch imports: {arch.toList}"

private theorem regionsMem_multiLive_bounds :
    ∀ {regs : List RegionEntry} {m : Mem 64} {p : BitVec 64} {c : Nat},
      regionsMem regs m → multiLive regs p = some c →
      p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ 16 ≤ c ∧ c % 16 = 0 ∧ p.toNat + c < 2 ^ 64
  | [], _, _, _, _, hl => by simp [multiLive, AllocMap.empty] at hl
  | r :: rs, _, p, c, hm, hl => by
    rcases sep_iff.mp hm with ⟨_, _, _, _, hm1, hm2⟩; simp only [multiLive] at hl
    cases hr : r.live p with
    | some c' =>
      rw [hr] at hl; simp only [Option.some.injEq] at hl; subst hl
      rcases hm1 with ⟨st, hwf, hliveEq, _⟩
      exact liveAt_some_bounds hwf.1 (hliveEq ▸ hr)
    | none =>
      rw [hr] at hl; exact regionsMem_multiLive_bounds hm2 hl

private theorem countPtr_eq_count (p : BitVec 64) :
    ∀ cs : List (BitVec 64), countPtr p cs = cs.count p
  | [] => rfl
  | c :: cs => by
    simp only [countPtr, List.count_cons, beq_iff_eq, countPtr_eq_count p cs]
    by_cases h : c = p
    · subst h; simp [Nat.add_comm]
    · simp [h]

private theorem lkHeapObjsMem_mem_base {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m → p ∈ m
  | [], _, _, _, hmem, _, _ => by cases hmem
  | a :: as, p, o, m, hmem, ho, hm => by
    dsimp only [lkHeapObjsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · left; rw [ho] at h1; dsimp only [LkHeapObj.atPtr] at h1
      exact sep_mem_of_left h1 fun _ => cell64_mem_base
    · right; exact lkHeapObjsMem_mem_base hmem' ho h2

private theorem lkHeapObjsMem_mem_mpz {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p mpD : BitVec 64} {o : LkHeapObj} {lcap : Nat} {m : Mem 64},
      p ∈ addrs → H p = some o → o.pay.mpzBuf? = some (mpD, lcap) →
      0 < lcap → lkHeapObjsMem H addrs m → mpD ∈ m
  | [], _, _, _, _, _, hmem, _, _, _, _ => by cases hmem
  | a :: as, p, mpD, o, lcap, m, hmem, ho, hmp, hlpos, hm => by
    dsimp only [lkHeapObjsMem] at hm
    obtain ⟨m1, m2, hu, _, h1, h2⟩ := sep_iff.mp hm
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · left; rw [ho] at h1
      cases hpay : o.pay with
      | mpz mpA mpS mpD0 limbs limbCap =>
        rw [hpay] at hmp; dsimp only [LkObjPayload.mpzBuf?] at hmp
        by_cases h0 : mpD0 = 0#64
        · rw [ite_eq_left h0] at hmp; cases hmp
        rw [ite_eq_right h0] at hmp; injection hmp with hp; injection hp with heq1 heq2
        subst heq1; subst heq2
        dsimp only [LkHeapObj.atPtr] at h1; rw [hpay] at h1
        dsimp only [LkObjPayload.atPtr] at h1; rw [ite_eq_right h0] at h1
        obtain ⟨_, mPay, hu1, _, _, hPay⟩ := sep_iff.mp h1
        obtain ⟨_, mBuf, hu2, _, _, hBuf⟩ := sep_iff.mp hPay
        rw [← hu1, ← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.union_eq,
          Std.ExtHashMap.mem_union_iff, Std.ExtHashMap.mem_union_iff]
        right; right
        obtain ⟨mArr, mReg, hu3, _, hArr, hReg⟩ := sep_iff.mp hBuf
        rw [← hu3, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
        cases limbs with
        | nil =>
          right
          have hr : region mpD0 limbCap mReg := by simpa using hReg
          exact region_mem_base hlpos hr
        | cons _ _ => left; exact array64_mem_base (by simp) hArr
      | _ => rw [hpay] at hmp; simp [LkObjPayload.mpzBuf?] at hmp
    · right; exact lkHeapObjsMem_mem_mpz hmem' ho hmp hlpos h2

private theorem lkDelStackMem_mem_base {rm : LkRtMeta} {dsRest : List (BitVec 64)}
    {dsCapBytes : Nat} {m : Mem 64}
    (hpos : 0 < rm.delCap) (hlen : dsRest.length = rm.delCap)
    (hm : lkDelStackMem rm [] dsRest dsCapBytes m) : rm.delStack ∈ m := by
  unfold lkDelStackMem at hm
  rw [ite_eq_right (by omega : rm.delCap ≠ 0)] at hm
  simp only [List.nil_append] at hm
  exact sep_mem_of_left hm fun _ ha => array64_mem_base (by omega) ha

private theorem lkPersistMem_empty_emp : LkPersistMem LkPersistMap.empty = emp := by
  funext m; apply propext; constructor
  · rintro ⟨pAddrs, _, hdom, _, hm⟩
    cases pAddrs with
    | nil => exact hm
    | cons a _ =>
      obtain ⟨_, ho⟩ := (hdom a).mpr List.mem_cons_self; simp [LkPersistMap.empty] at ho
  · intro hm; exact ⟨[], List.nodup_nil, fun _ => by simp [LkPersistMap.empty],
      fun _ _ h => by simp [LkPersistMap.empty] at h, hm⟩

private theorem sep_tighten_r_sb {P R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ R) m) :
    ∃ mR, (P ⋆ Eq mR) m ∧ R mR :=
  let ⟨mP, mR, hu, hd, hP, hR⟩ := sep_iff.mp h; ⟨mR, sep_iff.mpr ⟨mP, mR, hu, hd, hP, rfl⟩, hR⟩

private theorem lkSfCtxMem_eq_sfCtxMem (ctx st hooks mrd fuel : BitVec 64)
    (le pad : BitVec 32) :
    lkSfCtxMem ctx st hooks mrd fuel le pad = sfCtxMem ctx st hooks mrd fuel le pad := rfl

private theorem lkAddDeclTcOpsMem_eq_sfAdOpsMem (ops f0 f1 f2 f3 f4 f5 : BitVec 64)
    (e0 e1 : BitVec 32) :
    lkAddDeclTcOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 = sfAdOpsMem ops f0 f1 f2 f3 f4 f5 e0 e1 := rfl

public section

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain

/-! ## 1. `MultiHeapInv` Live-Bounds & `lkDecodeInv ↔ LkTwoZoneExtInv + LkRcInv` Bridge -/

/-- Every live block `live p = some c` inside `MultiHeapInv rt regs live` satisfies
non-nullness, 16-byte alignment, `16 ≤ c`, `c % 16 = 0`, and no-wrap `p.toNat + c < 2^64`. -/
theorem multiHeapInv_live_bounds {rt : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv rt regs live m) (hl : live p = some c) :
    p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ 16 ≤ c ∧ c % 16 = 0 ∧ p.toNat + c < 2 ^ 64 := by
  rcases hm with ⟨st, _, rfl, rfl, hmem⟩; unfold mheapMem at hmem
  rcases sep_iff.mp (by framecalc using hmem : (regionsMem st.regs ⋆
      (cell64 rt (BitVec.ofNat 64 st.regs.length) ⋆ cell64 (rt + 8#64) (BitVec.ofNat 64 st.active) ⋆
       array64 (rt + 16#64) st.heaps ⋆ array64 (rt + 528#64) st.bases ⋆
       array64 (rt + 1040#64) st.ends)) m) with ⟨_, _, _, _, hm1, _⟩
  exact regionsMem_multiLive_bounds hm1 hl

/-- Exact equality between `UnivDecodeBridgeWpBase.internalRefsAux` and `lkInDeg`. -/
theorem internalRefsAux_eq_lkInDeg (H : LkHeapMap) (p : BitVec 64) :
    ∀ addrs : List (BitVec 64), internalRefsAux H p addrs = lkInDeg H addrs p
  | [] => rfl
  | q :: qs => by
    simp only [internalRefsAux, lkInDeg, internalRefsAux_eq_lkInDeg H p qs]
    cases H q with
    | none => rfl
    | some o => dsimp only; rw [countPtr_eq_count]

/-- **Forward Bridge (`lkDecodeInv → LkTwoZoneExtInv + LkRcInv + Wf`):**
projects any `lkDecodeModel.inv rt st roots ⋆ F` directly into `LkTwoZoneExtInv`, `LkRcInv`,
`LkHeapWf`, `LkHeapNoDanglingH`, `LkHeapCsSzStWf`, and `LkDecodeMpzWf`. -/
theorem lkDecodeInv_to_twoZoneExt_rc {rt : BitVec 64} {st : DecodeSt} {roots : Bag}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (lkDecodeModel.inv rt st roots ⋆ F) m) :
    (LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 ⋆ F) m ∧
    LkRcInv st.1 roots ∧
    LkHeapWf st.1 ∧
    LkHeapNoDanglingH st.1 ∧
    LkHeapCsSzStWf st.1 ∧
    LkDecodeMpzWf st.1 ∧
    (∀ q, 0 < roots q → LkLiveObjAtH st.1 q) := by
  obtain ⟨m1, m2, hu, hd, ⟨w, hrl, hnd, hrc, hwmem⟩, hF⟩ := sep_iff.mp hm
  have hrcAcc : LkRcAcc st.1 w.addrs roots :=
    ⟨w.nd, w.domH, fun p o ho => (hrc p o ho).elim Or.inl fun ⟨heq, hpos, hlt⟩ =>
      Or.inr ⟨by rw [← internalRefsAux_eq_lkInDeg]; omega, hpos, hlt⟩⟩
  have hwf : LkHeapWf st.1 := fun p o ho =>
    let hw := w.objWf p o (Or.inl ho); ⟨hw.1, hw.2.1⟩
  have hndH : LkHeapNoDanglingH st.1 := hnd
  have hcs : LkHeapCsSzStWf st.1 := fun p o ho =>
    ⟨(w.objWf p o (Or.inl ho)).2.2.2.2.2.2.1,
     (hrc p o ho).elim Or.inr fun ⟨_, hpos, hlt⟩ => Or.inl ⟨hpos, hlt⟩⟩
  have hmpz : LkDecodeMpzWf st.1 := fun p o a s d ls lc ho hp =>
    w.mpzWf p o a s d ls lc (Or.inl ho) hp
  have htz : LkTwoZoneExtInv rt st.1 LkPersistMap.empty st.2 m1 := by
    refine ⟨fun _ => Or.inr rfl, ?_⟩
    rw [lkPersistMem_empty_emp, sep_emp]
    refine ⟨w.regs, w.live, w.rm, w.addrs, w.dsRest, w.dsCapBytes,
      w.nd, w.qnd, w.disjHQ, w.domH, w.domQ, w.delLen, w.delLe, Nat.zero_le _,
      by simpa using w.liveObjs, w.cap0, w.capPos, w.rawInLive,
      fun p o hqo =>
        let hw := w.objWf p o hqo
        ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2⟩,
      fun p => by simpa [AllocMap.empty] using w.liveDom p, hwmem⟩
  exact ⟨sep_iff.mpr ⟨m1, m2, hu, hd, htz, hF⟩, ⟨w.addrs, hrcAcc⟩, hwf, hndH, hcs, hmpz, hrl⟩

/-- **Backward Bridge (`LkTwoZoneExtInv + LkRcInv → ∃ ex', lkDecodeInv (bagAdd ex' R')`):**
packs ANY `LkTwoZoneExtInv rt H' LkPersistMap.empty raw' ⋆ F` with `LkRcInv H' R'`,
`LkHeapNoDanglingH H'`, `LkObjCsSzWf`, `LkDecodeMpzWf`, and `LkExtFramed raw' F` back into
`lkDecodeModel.inv rt (H', raw') (bagAdd ex' R') ⋆ F`, absorbing any `≤` RC slack cleanly into
`ex'`! -/
theorem lkTwoZoneExt_rc_to_decodeInv {rt : BitVec 64} {H' : LkHeapMap} {raw' : RawMap}
    {R' : Bag} {F : Mem 64 → Prop} {m' : Mem 64}
    (hm : (LkTwoZoneExtInv rt H' LkPersistMap.empty raw' ⋆ F) m')
    (hrc : LkRcInv H' R')
    (hnd : LkHeapNoDanglingH H')
    (hrl : ∀ q, 0 < R' q → LkDecodeLiveAt H' q)
    (hcs : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hmpz : LkDecodeMpzWf H')
    (hfr : LkExtFramed raw' F) :
    ∃ ex' : Bag,
      (lkDecodeModel.inv rt (H', raw') (bagAdd ex' R') ⋆ F) m' := by
  obtain ⟨mTZ, mF, hu, hd, ⟨_, hZoneP⟩, hF⟩ := sep_iff.mp hm
  rw [lkPersistMem_empty_emp, sep_emp] at hZoneP
  rcases hZoneP with ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
    hndA, hndQ, hdisjHQ, hdomH, hdomQ, hdelLen, hdelLe, _, hliveObjs,
    hcap0, hcapPos, hrawInLive, hobjWf, hliveDom, hmemTZ⟩
  have hrawDisj : LkRawDisj H' LkHeapMap.empty rm raw' := by
    intro p c hpc
    have hpF : p ∈ mF := hfr p c hpc mF hF
    have hnotTZ : p ∉ mTZ := fun hpTZ =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd p)
        (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hpTZ, hpF⟩)
    have hHnone : H' p = none := by
      cases hHp : H' p with
      | none => rfl
      | some o =>
        have hpTZ : p ∈ mTZ :=
          sep_mem_of_left (by fperm hmemTZ : (lkHeapObjsMem H' addrs ⋆ _) mTZ)
            fun _ ho => lkHeapObjsMem_mem_base ((hdomH p).mp ⟨o, hHp⟩) hHp ho
        exact False.elim (hnotTZ hpTZ)
    have hneDS : 0 < rm.delCap → p ≠ rm.delStack := fun hcapP heq => by
      subst heq
      obtain ⟨_, _, _, _, hlenDs⟩ := hcapPos hcapP
      simp only [List.length_nil, Nat.zero_add] at hlenDs
      have hpTZ : rm.delStack ∈ mTZ :=
        sep_mem_of_left (by fperm hmemTZ : (lkDelStackMem rm [] dsRest dsCapBytes ⋆ _) mTZ)
          fun _ hds => lkDelStackMem_mem_base hcapP hlenDs hds
      exact hnotTZ hpTZ
    have hnotMpz : ∀ q o lc, (H' q = some o ∨ LkHeapMap.empty q = some o) →
        o.pay.mpzBuf? = some (p, lc) → False := by
      intro q o lc hqo hmb
      rcases hqo with hHq | hEq
      · cases hpay : o.pay with
        | mpz mpA mpS mpD limbs lcap =>
          rw [hpay] at hmb; dsimp only [LkObjPayload.mpzBuf?] at hmb
          by_cases hd0 : mpD = 0#64
          · rw [ite_eq_left hd0] at hmb; cases hmb
          rw [ite_eq_right hd0] at hmb; injection hmb with hp; injection hp with heq1 heq2
          subst heq1; subst heq2
          have hwfQ := (hobjWf q o (Or.inl hHq)).2.2.2.2.2.1
          rw [hpay] at hwfQ
          have hmpzQ := hmpz q o mpA mpS mpD limbs lcap hHq hpay
          have hlimbsPos : 0 < limbs.length := (hmpzQ.2.2 hd0).2
          have hlcapPos : 0 < lcap := by
            have := (hwfQ.2.2.2.2 hd0).2.2.1; omega
          have hpTZ : mpD ∈ mTZ :=
            sep_mem_of_left (by fperm hmemTZ : (lkHeapObjsMem H' addrs ⋆ _) mTZ)
              fun _ ho => lkHeapObjsMem_mem_mpz ((hdomH q).mp ⟨o, hHq⟩) hHq
                (by rw [hpay]; dsimp only [LkObjPayload.mpzBuf?]; rw [ite_eq_right hd0]) hlcapPos ho
          exact hnotTZ hpTZ
        | _ => rw [hpay] at hmb; simp [LkObjPayload.mpzBuf?] at hmb
      · simp [LkHeapMap.empty] at hEq
    exact ⟨hHnone, rfl, hneDS, hnotMpz⟩
  obtain ⟨addrsR, hndR, hdomR, hrcR⟩ := hrc
  have hperm : List.Perm addrs addrsR :=
    (List.perm_ext_iff_of_nodup hndA hndR).mpr fun p => (hdomH p).symm.trans (hdomR p)
  have hindEq : ∀ p, internalRefsAux H' p addrs = lkInDeg H' addrsR p := by
    intro p; rw [internalRefsAux_eq_lkInDeg]
    have go : ∀ {l1 l2 : List (BitVec 64)}, List.Perm l1 l2 →
        lkInDeg H' l1 p = lkInDeg H' l2 p := by
      intro l1 l2 hp; induction hp with
      | nil => rfl
      | cons _ _ ih => simp only [lkInDeg, ih]
      | swap _ _ _ => simp only [lkInDeg]; omega
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact go hperm
  let ex' : Bag := fun p =>
    match H' p with
    | some o =>
      if o.hdr.rc = lkRcStuckSt then 0 else o.hdr.rc.toNat - (lkInDeg H' addrsR p + R' p)
    | none => 0
  have hrlAll : ∀ q, 0 < bagAdd ex' R' q → LkDecodeLiveAt H' q := by
    intro q hq; unfold bagAdd at hq
    by_cases h1 : 0 < R' q
    · exact hrl q h1
    · have hexPos : 0 < ex' q := by omega
      cases hHq : H' q with
      | none => simp only [ex', hHq] at hexPos; omega
      | some o => exact Or.inr (Or.inr ⟨o, hHq⟩)
  have hrcCons : LkDecodeRcCons H' addrs (bagAdd ex' R') := by
    intro p o ho
    rcases hrcR p o ho with hsk | ⟨hle, hpos, hlt⟩
    · exact Or.inl hsk
    · right
      have hneSk : o.hdr.rc ≠ lkRcStuckSt := fun hs => by
        rw [hs] at hlt; exact absurd hlt (by decide)
      have hexP : ex' p = o.hdr.rc.toNat - (lkInDeg H' addrsR p + R' p) := by
        simp only [ex', ho, ite_eq_right hneSk]
      refine ⟨?_, hpos, hlt⟩
      rw [bagAdd, hexP, hindEq p]; omega
  let w : LkDecodeZoneData rt H' LkHeapMap.empty [] raw' 0 AllocMap.empty :=
    { regs := regs, live := live, rm := rm, addrs := addrs, dsRest := dsRest
    , dsCapBytes := dsCapBytes, nd := hndA, qnd := hndQ, disjHQ := hdisjHQ
    , domH := hdomH, domQ := hdomQ, delLen := hdelLen, delLe := hdelLe
    , liveObjs := by simpa using hliveObjs, cap0 := hcap0, capPos := hcapPos
    , rawInLive := hrawInLive, popInLive := fun _ _ h => by simp [AllocMap.empty] at h
    , rawDisj := hrawDisj, rawDisjPop := fun _ _ _ => rfl
    , objWf := fun p o hqo => by
        rcases hqo with hHo | hEo
        · have hw := hobjWf p o (Or.inl hHo)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hcs p o hHo, hw.2.2.2.2.2.2⟩
        · simp [LkHeapMap.empty] at hEo
    , mpzWf := fun p o a s d ls lc hqo hp => by
        rcases hqo with hHo | hEo
        · exact hmpz p o a s d ls lc hHo hp
        · simp [LkHeapMap.empty] at hEo
    , liveDom := fun p => by simpa [AllocMap.empty] using hliveDom p }
  exact ⟨ex', sep_iff.mpr ⟨mTZ, mF, hu, hd, ⟨w, hrlAll, hnd, hrcCons, hmemTZ⟩, hF⟩⟩

/-- Every `LkHeapMpzBoundLe H` (`limbs.length ≤ lkMaxMpzLimbs`) + `LkHeapMpzWf H` +
`mpAlloc < 2^31` satisfies `LkDecodeMpzWf H`. -/
theorem lkDecodeMpzWf_of_mpzBoundLe {H : LkHeapMap}
    (hb : LkHeapMpzBoundLe H) (hwf : LkHeapMpzWf H)
    (halloc : ∀ p o a s d ls lc, H p = some o → o.pay = .mpz a s d ls lc → a.toNat < 2 ^ 31) :
    LkDecodeMpzWf H := by
  intro p o a s d ls lc ho hp
  have hle := hb p o a s d ls lc ho hp
  have hw := hwf p o a s d ls lc ho hp
  have hlt31 : ls.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hle; omega
  exact ⟨hlt31, halloc p o a s d ls lc ho hp, fun _ => ⟨hw.2.1, hw.2.2.1⟩⟩

/-- **Backward Bridge (`≤ lkMaxMpzLimbs` variant):** directly consumes `LkHeapMpzBoundLe H'` +
`LkHeapMpzWf H'` to pack `LkTwoZoneExtInv` + `LkRcInv` back into `lkDecodeModel.inv`! -/
theorem lkTwoZoneExt_rc_to_decodeInv_mpzBoundLe {rt : BitVec 64} {H' : LkHeapMap} {raw' : RawMap}
    {R' : Bag} {F : Mem 64 → Prop} {m' : Mem 64}
    (hm : (LkTwoZoneExtInv rt H' LkPersistMap.empty raw' ⋆ F) m')
    (hrc : LkRcInv H' R') (hnd : LkHeapNoDanglingH H')
    (hrl : ∀ q, 0 < R' q → LkDecodeLiveAt H' q)
    (hcs : ∀ p o, H' p = some o → LkObjCsSzWf o)
    (hb : LkHeapMpzBoundLe H') (hmpz : LkHeapMpzWf H')
    (halloc : ∀ p o a s d ls lc, H' p = some o → o.pay = .mpz a s d ls lc → a.toNat < 2 ^ 31)
    (hfr : LkExtFramed raw' F) :
    ∃ ex' : Bag, (lkDecodeModel.inv rt (H', raw') (bagAdd ex' R') ⋆ F) m' :=
  lkTwoZoneExt_rc_to_decodeInv hm hrc hnd hrl hcs (lkDecodeMpzWf_of_mpzBoundLe hb hmpz halloc) hfr

/-- Every multi-limb `Nat` decoded under `LKSF`'s `sfMaxLimbs = 4096` satisfies
`limbs.length ≤ lkMaxMpzLimbs` (`0x0FFFFFFF`). -/
theorem sfMaxLimbs_le_lkMaxMpzLimbs : sfMaxLimbs ≤ lkMaxMpzLimbs := by decide

/-- Lift `LkHeapLeOn (HeapReach st.1 (rcSupp roots)) st.1 H'` + raw-block preservation directly
into `LkDecodePreservesOn st (H', raw') roots KeepRaw`! -/
theorem lkDecodePreservesOn_of_heapLeOn {st : DecodeSt} {H' : LkHeapMap} {raw' : RawMap}
    {roots : Bag} {KeepRaw : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach st.1 (rcSupp roots)) st.1 H')
    (hRaw : ∀ p c, KeepRaw p → st.2 p = some c → raw' p = some c) :
    LkDecodePreservesOn st (H', raw') roots KeepRaw := by
  refine ⟨fun q v hq hd => ?_, fun p sz tk hk hl => ⟨hRaw p tk hk hl.1, hl.2⟩⟩
  exact lkDecodeDenNz_mono_on hLe (fun _ _ hSp hedge => TwoZoneReach.step hSp hedge)
    (TwoZoneReach.root hq) hd

/-! ## 2. Concrete Loop-Carried `sfSafeEnvInv` & `sfSafeTcInv` on `DecodeSt` -/

/-- Count of `LK_SLOT_TOMB` (`(state &&& 3#64) == 2#64`) slots. -/
@[expose] def lkEnvCountTombs (slots : List LkEnvSlot) : Nat :=
  slots.countP (fun s => (s.state &&& 3#64) == 2#64)

theorem lkEnvCountUsed_add_tombs_le :
    ∀ slots : List LkEnvSlot, lkEnvCountUsed slots + lkEnvCountTombs slots ≤ slots.length
  | [] => Nat.le_refl 0
  | s :: ss => by
    have ih := lkEnvCountUsed_add_tombs_le ss
    simp only [lkEnvCountUsed, lkEnvCountTombs, List.countP_cons, List.length_cons] at ih ⊢
    by_cases h1 : (s.state &&& 3#64) = 1#64
    · have h12 : (1#64 : BitVec 64) ≠ 2#64 := by decide
      simp only [beq_iff_eq, h1, h12, ↓reduceIte]; omega
    · by_cases h2 : (s.state &&& 3#64) = 2#64
      · have h21 : (2#64 : BitVec 64) ≠ 1#64 := by decide
        simp only [beq_iff_eq, h2, h21, ↓reduceIte]; omega
      · simp only [beq_iff_eq, h1, h2, ↓reduceIte]; omega

/-- **Concrete Loop-Carried `LkEnv` Well-Formedness Invariant (`sfSafeEnvInv`) on `DecodeSt`:**
enforces exact open-addressing hash-table invariants matching `lk_sf_env_find_local`,
`lk_env_rehash`, `lk_env_insert_slot`, `lk_sf_env_insert_core_local`, `lk_env_erase`, and
`UnivAddDeclOwned.lkEnvLiveMemWf`:
- `envRaw ≠ 0#64`;
- empty table (`es = 0#64`): `cap = len = tombs = 0#64`, `slots = []`, `tokEs = none`;
- allocated table (`es ≠ 0#64`): power-of-2 `cap` (`0 < cap < 2^59`), `tokEs = some (allocCap
  (cap * 32))`, `slots.length = cap`, `lkEnvCountUsed slots = len`, `lkEnvCountTombs slots = tombs`,
  `LkEnvProbeWf slots`, every occupied slot denotes `(nm, ci)` with `hash = nm.hash ∧ ci.name = nm`,
  every unused slot has `name = 0#64`, and no two occupied slots share the same `LkName`! -/
@[expose] def sfSafeEnvInv (st : DecodeSt) (envRaw : BitVec 64) (d : LkDecodeEnvData) : Prop :=
  envRaw ≠ 0#64 ∧
  (d.es = 0#64 →
    d.cap = 0#64 ∧ d.len = 0#64 ∧ d.tombs = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧
    d.cap.toNat < 2 ^ 59 ∧
    d.cap.toNat * 32 ≤ allocCap (d.cap.toNat * 32) ∧
    allocCap (d.cap.toNat * 32) ≤ 2 ^ 64 ∧
    d.tokEs = some (allocCap (d.cap.toNat * 32)) ∧
    d.slots.length = d.cap.toNat ∧
    lkEnvCountUsed d.slots = d.len.toNat ∧
    lkEnvCountTombs d.slots = d.tombs.toNat ∧
    LkEnvProbeWf d.slots ∧
    (∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn st.1 s.name nm ∧ s.hash = nm.hash ∧
        LiveCInfoIn st.1 s.cinfo ci ∧ ci.name = nm) ∧
    (∀ s ∈ d.slots, (s.state &&& 3#64) ≠ 1#64 → s.name = 0#64) ∧
    (∀ (i j : Nat) (hi : i < d.slots.length) (hj : j < d.slots.length),
      ((d.slots[i]'hi).state &&& 3#64) = 1#64 → ((d.slots[j]'hj).state &&& 3#64) = 1#64 →
      ∀ nm, LiveNameIn st.1 (d.slots[i]'hi).name nm →
        LiveNameIn st.1 (d.slots[j]'hj).name nm → i = j))

/-- Unconditional base-init lemma for `sfSafeEnvInv` (`0` hypotheses on `st : DecodeSt`!),
matching `SF-E2b`'s exact `hEnvInit` obligation! -/
theorem sfSafeEnvInv_empty (st : DecodeSt) (envRaw : BitVec 64) (hne : envRaw ≠ 0#64) :
    sfSafeEnvInv st envRaw LkDecodeEnvData.empty :=
  ⟨hne, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

private theorem bagOfEnvSlots_pos_of_mem {ss : List LkEnvSlot} {s : LkEnvSlot}
    (hm : s ∈ ss) (hu : (s.state &&& 3#64) = 1#64) :
    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfEnvSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos s.name),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos s.cinfo))⟩
    · have ⟨h1, h2⟩ := ih htl
      by_cases hx : (x.state &&& 3#64) = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem liveNameIn_ne_zero_sb {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ | num _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1

private theorem liveCInfoIn_ne_zero_sb {H : LkHeapMap} {p : BitVec 64} {ci : LkConstInfo}
    (h : LiveCInfoIn H p ci) : p ≠ 0#64 := by
  cases ci <;> (rcases h with ⟨_, hc, _⟩; exact hc.1)

private theorem liveExprIn_ne_zero_sb {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : p ≠ 0#64 := by
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | const _ _ | app _ _ | mdata _ _ => rcases h with ⟨_, _, hc, _⟩; exact hc.1
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ => rcases h with ⟨_, _, _, hc, _⟩; exact hc.1
  | letE _ _ _ _ _ => rcases h with ⟨_, _, _, _, hc, _⟩; exact hc.1

/-- `sfSafeEnvInv` is preserved across any `LkDecodePreservesOn` preserving `d.bag` when
`LkHeapWf stB.1` holds (so `LiveNameIn stB` is functional)! -/
theorem sfSafeEnvInv_preserve {stA stB : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {KeepRaw : BitVec 64 → Prop}
    (hEnv : sfSafeEnvInv stA envRaw d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw)
    (hwfB : LkHeapWf stB.1) :
    sfSafeEnvInv stB envRaw d := by
  have hDet : ∀ p nm1 nm2, LiveNameIn stB.1 p nm1 → LiveNameIn stB.1 p nm2 → nm1 = nm2 :=
    fun _ _ _ h1 h2 => liveNameIn_func hwfB h1 h2
  rcases hEnv with ⟨hne, h0, h1⟩
  refine ⟨hne, h0, fun hes => ?_⟩
  obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, hltC, hpwf, hsnd, hunu, huniq⟩ :=
    h1 hes
  have hsndB : ∀ s ∈ d.slots, (s.state &&& 3#64) = 1#64 →
      ∃ nm ci, LiveNameIn stB.1 s.name nm ∧ s.hash = nm.hash ∧
        LiveCInfoIn stB.1 s.cinfo ci ∧ ci.name = nm := by
    intro s hs hu
    obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := hsnd s hs hu
    have ⟨hnBag, hcBag⟩ := bagOfEnvSlots_pos_of_mem hs hu
    have hnmB := (hp.1 s.name (.name nm) hnBag ⟨liveNameIn_ne_zero_sb hnm, hnm⟩).2
    have hciB := (hp.1 s.cinfo (.cinfo ci) hcBag ⟨liveCInfoIn_ne_zero_sb hci, hci⟩).2
    exact ⟨nm, ci, hnmB, hh, hciB, hcn⟩
  refine ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, hltC, hpwf, hsndB, hunu, ?_⟩
  intro i j hi hj hui huj nm hni hnj
  obtain ⟨nmi, _, hnmiA, _, _, _⟩ := hsnd (d.slots[i]'hi) (List.getElem_mem hi) hui
  obtain ⟨nmj, _, hnmjA, _, _, _⟩ := hsnd (d.slots[j]'hj) (List.getElem_mem hj) huj
  have hiBag := (bagOfEnvSlots_pos_of_mem (List.getElem_mem hi) hui).1
  have hjBag := (bagOfEnvSlots_pos_of_mem (List.getElem_mem hj) huj).1
  have hnmiB := (hp.1 _ (.name nmi) hiBag ⟨liveNameIn_ne_zero_sb hnmiA, hnmiA⟩).2
  have hnmjB := (hp.1 _ (.name nmj) hjBag ⟨liveNameIn_ne_zero_sb hnmjA, hnmjA⟩).2
  have heqI : nmi = nm := hDet _ nmi nm hnmiB hni
  have heqJ : nmj = nm := hDet _ nmj nm hnmjB hnj
  subst heqI; rw [← heqJ] at hnmiA
  exact huniq i j hi hj hui huj nmj hnmiA hnmjA

/-- Construct the abstract `LkEnv` list of constants represented by a well-formed `LkDecodeEnvData`
over `st.1`, and bridge `(d.mem st envRaw)` directly into `UnivAddDeclOwned.lkEnvLiveMemWf`! -/
theorem sfSafeEnvInv_to_lkEnvLiveMemWf {st : DecodeSt} {envRaw : BitVec 64} {d : LkDecodeEnvData}
    {m : Mem 64} (hwfH : LkHeapWf st.1)
    (hInv : sfSafeEnvInv st envRaw d) (hm : d.mem st envRaw m) :
    ∃ lkenv : LkEnv,
      lkenv.quotInit = ((d.qi &&& 1#32) != 0#32) ∧
      lkenv.trustLevel = d.tl.toNat ∧
      lkEnvLiveMemWf st.1 envRaw lkenv m := by
  rcases hInv with ⟨hne, h0, h1⟩
  unfold LkDecodeEnvData.mem at hm
  by_cases hes : d.es = 0#64
  · rw [ite_eq_left hes] at hm
    obtain ⟨hcap0, hlen0, _, hsl0, _⟩ := h0 hes
    let lkenv : LkEnv :=
      { constants := [], quotInit := ((d.qi &&& 1#32) != 0#32), trustLevel := d.tl.toNat }
    refine ⟨lkenv, rfl, rfl, hne, 0#64, 0#64, 0#64, d.tombs, d.ver, d.upGen, d.qi, d.tl, [],
      rfl, rfl, rfl, (fun _ => ⟨rfl, rfl⟩), (fun h => absurd rfl h), rfl, lkEnvProbeWf_nil,
      (fun _ h => by cases h), (fun _ _ hf => by simp [lkenv, LkEnv.find?] at hf),
      (fun _ h => by cases h), ?_⟩
    simp only [↓reduceIte, sep_emp]; rw [hcap0, hlen0] at hm; exact hm.2.2
  · rw [ite_eq_right hes] at hm
    obtain ⟨hcapPos, hpow, hclt, hleAc, hfitAc, htok, hsl, hcnt, _, hpwf, hsnd, hunu, huniq⟩ :=
      h1 hes
    rw [htok] at hm
    rcases hm with ⟨_, _, hmMem⟩
    have hcapNe : d.cap ≠ 0#64 := fun h => by rw [h] at hcapPos; simp at hcapPos
    -- Build abstract constant list by folding over indices `0 .. d.slots.length - 1`
    have hexAll : ∀ (xs : List LkEnvSlot),
        (∀ s ∈ xs, (s.state &&& 3#64) = 1#64 →
          ∃ nm ci, LiveNameIn st.1 s.name nm ∧ s.hash = nm.hash ∧
            LiveCInfoIn st.1 s.cinfo ci ∧ ci.name = nm) →
        ∃ cs : List (LkName × LkConstInfo),
          (∀ p ∈ cs, ∃ s ∈ xs, (s.state &&& 3#64) = 1#64 ∧
            LiveNameIn st.1 s.name p.1 ∧ s.hash = p.1.hash ∧
            LiveCInfoIn st.1 s.cinfo p.2 ∧ p.2.name = p.1) ∧
          (∀ s ∈ xs, (s.state &&& 3#64) = 1#64 →
            ∃ nm ci, (nm, ci) ∈ cs ∧ LiveNameIn st.1 s.name nm ∧ s.hash = nm.hash ∧
              LiveCInfoIn st.1 s.cinfo ci ∧ ci.name = nm) := by
      intro xs; induction xs with
      | nil => intro _; exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons x rest ih =>
        intro hxs
        obtain ⟨csR, h1R, h2R⟩ := ih fun s hs => hxs s (List.mem_cons_of_mem _ hs)
        by_cases hx : (x.state &&& 3#64) = 1#64
        · obtain ⟨nm, ci, hnm, hh, hci, hcn⟩ := hxs x List.mem_cons_self hx
          refine ⟨(nm, ci) :: csR, ?_, ?_⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hpR
            · exact ⟨x, List.mem_cons_self, hx, hnm, hh, hci, hcn⟩
            · obtain ⟨s, hs, hu, a, b, c, e⟩ := h1R p hpR
              exact ⟨s, List.mem_cons_of_mem _ hs, hu, a, b, c, e⟩
          · intro s hs hu; rcases List.mem_cons.mp hs with rfl | hsR
            · exact ⟨nm, ci, List.mem_cons_self, hnm, hh, hci, hcn⟩
            · obtain ⟨n2, c2, hmem2, a, b, c, e⟩ := h2R s hsR hu
              exact ⟨n2, c2, List.mem_cons_of_mem _ hmem2, a, b, c, e⟩
        · refine ⟨csR, ?_, ?_⟩
          · intro p hp
            obtain ⟨s, hs, hu, a, b, c, e⟩ := h1R p hp
            exact ⟨s, List.mem_cons_of_mem _ hs, hu, a, b, c, e⟩
          · intro s hs hu; rcases List.mem_cons.mp hs with rfl | hsR
            · exact absurd hu hx
            · exact h2R s hsR hu
    obtain ⟨cs, hcs1, hcs2⟩ := hexAll d.slots hsnd
    let lkenv : LkEnv :=
      { constants := cs, quotInit := ((d.qi &&& 1#32) != 0#32), trustLevel := d.tl.toNat }
    have hciFunc : ∀ {p : BitVec 64} {c1 c2 : LkConstInfo},
        LiveCInfoIn st.1 p c1 → LiveCInfoIn st.1 p c2 → c1 = c2 := fun h1 h2 =>
      liveCInfoIn_func hwfH h1 h2
    have hcsUniq : ∀ nm c1 c2, (nm, c1) ∈ cs → (nm, c2) ∈ cs → c1 = c2 := by
      intro nm c1 c2 hm1 hm2
      obtain ⟨s1, hs1, hu1, hn1, _, hc1, _⟩ := hcs1 (nm, c1) hm1
      obtain ⟨s2, hs2, hu2, hn2, _, hc2, _⟩ := hcs1 (nm, c2) hm2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs1
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs2
      have hij := huniq i j hi hj hu1 hu2 nm hn1 hn2
      subst hij; exact hciFunc hc1 hc2
    have hfind_iff : ∀ nm ci, lkenv.find? nm = some ci ↔ (nm, ci) ∈ cs := by
      intro nm ci; unfold LkEnv.find?; dsimp only [lkenv]; constructor
      · intro hf
        have go : ∀ {l : List (LkName × LkConstInfo)},
            (l.find? fun p => p.1 == nm).map Prod.snd = some ci → (nm, ci) ∈ l := by
          intro l; induction l with
          | nil => intro h; simp at h
          | cons hd tl ih =>
            intro h; simp only [List.find?_cons] at h
            by_cases he : (hd.1 == nm) = true
            · rw [he] at h; simp only [Option.map_some, Option.some.injEq] at h
              have h1 := beq_iff_eq.mp he; rcases hd with ⟨a, b⟩; dsimp only at h h1
              subst h1; subst h; exact List.mem_cons_self
            · rw [Bool.eq_false_iff.mpr he] at h; exact List.mem_cons_of_mem _ (ih h)
        exact go hf
      · intro hmem
        have go : ∀ {l : List (LkName × LkConstInfo)},
            (∀ a b, (nm, a) ∈ l → (nm, b) ∈ l → a = b) → (nm, ci) ∈ l →
            (l.find? fun p => p.1 == nm).map Prod.snd = some ci := by
          intro l; induction l with
          | nil => intro _ h; cases h
          | cons hd tl ih =>
            intro hu h; simp only [List.find?_cons]
            by_cases he : (hd.1 == nm) = true
            · rw [he]; simp only [Option.map_some, Option.some.injEq]
              have h1 := beq_iff_eq.mp he; rcases hd with ⟨a, b⟩; dsimp only at h1 ⊢
              subst h1; exact hu b ci List.mem_cons_self h
            · rw [Bool.eq_false_iff.mpr he]
              have htl : (nm, ci) ∈ tl := by
                rcases List.mem_cons.mp h with rfl | h'
                · exact absurd (beq_iff_eq.mpr rfl) he
                · exact h'
              exact ih (fun a b ha hb => hu a b (List.mem_cons_of_mem _ ha)
                (List.mem_cons_of_mem _ hb)) htl
        exact go (hcsUniq nm) hmem
    refine ⟨lkenv, rfl, rfl, hne, d.es, d.cap, d.len, d.tombs, d.ver, d.upGen, d.qi, d.tl,
      d.slots, rfl, rfl, hsl, fun h => absurd h hcapNe,
      fun _ => ⟨hes, hpow, hclt, hleAc, hfitAc⟩, hcnt, hpwf, ?_, ?_, hunu, ?_⟩
    · intro ent hmem hu
      obtain ⟨nm, ci, hcsMem, hnm, hh, hci, hcn⟩ := hcs2 ent hmem hu
      exact ⟨nm, ci, hnm, hh, hci, hcn, (hfind_iff nm ci).mpr hcsMem⟩
    · intro nm ci hf
      obtain ⟨s, hs, hu, hnm, hh, hci, _⟩ := hcs1 (nm, ci) ((hfind_iff nm ci).mp hf)
      exact ⟨s, hs, hu, hnm, hh, hci⟩
    · rw [ite_eq_right hcapNe]; dsimp only [lkDecodeModel, lkDecodeRawSlack] at hmMem; fperm hmMem

/-- Number of occupied (`s.st = 1#32`) slots in an `LkExprMap` slot array. -/
@[expose] def sfExprMapCountUsed : List LkExprMapSlot → Nat
  | [] => 0
  | s :: ss => (if s.st = 1#32 then 1 else 0) + sfExprMapCountUsed ss

/-- Number of occupied (`s.st = 1#64`) slots in an `LkExprPairSet` slot array. -/
@[expose] def sfExprPsetCountUsed : List LkExprPsetSlot → Nat
  | [] => 0
  | s :: ss => (if s.st = 1#64 then 1 else 0) + sfExprPsetCountUsed ss

/-- Concrete per-`LkExprMap` well-formedness invariant on `DecodeSt`: enforces power-of-2
`cap < 2^59`, `allocCap (cap * 24)`, `slots.length = cap`, `countUsed ≤ len ≤ cap`, valid slot
states `{0#32, 1#32}`, and live `LkExpr` key/value denotations on every occupied slot. -/
@[expose] def sfSafeExprMapInv (st : DecodeSt) (d : LkDecodeExprMapData) : Prop :=
  (d.es = 0#64 → d.cap = 0#64 ∧ d.len = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧
    d.cap.toNat < 2 ^ 59 ∧
    d.cap.toNat * 24 ≤ allocCap (d.cap.toNat * 24) ∧
    allocCap (d.cap.toNat * 24) ≤ 2 ^ 64 ∧
    d.tokEs = some (allocCap (d.cap.toNat * 24)) ∧
    d.slots.length = d.cap.toNat ∧
    d.len.toNat ≤ d.cap.toNat ∧
    sfExprMapCountUsed d.slots ≤ d.len.toNat ∧
    (∀ s ∈ d.slots, s.st = 0#32 ∨ s.st = 1#32) ∧
    (∀ s ∈ d.slots, s.st = 1#32 →
      (∃ ek : LkExpr, LiveExprIn st.1 s.key ek) ∧ (∃ ev : LkExpr, LiveExprIn st.1 s.val ev)))

theorem sfSafeExprMapInv_empty (st : DecodeSt) : sfSafeExprMapInv st LkDecodeExprMapData.empty :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

/-- Concrete per-`LkExprPairSet` well-formedness invariant on `DecodeSt`: enforces power-of-2
`cap < 2^58`, `allocCap (cap * 32)`, `slots.length = cap`, `countUsed ≤ len ≤ cap`, valid slot
states `{0#64, 1#64}`, and live `LkExpr` pair denotations on every occupied slot. -/
@[expose] def sfSafeExprPsetInv (st : DecodeSt) (d : LkDecodeExprPsetData) : Prop :=
  (d.es = 0#64 → d.cap = 0#64 ∧ d.len = 0#64 ∧ d.slots = [] ∧ d.tokEs = none) ∧
  (d.es ≠ 0#64 →
    0 < d.cap.toNat ∧ (d.cap &&& (d.cap - 1#64)) = 0#64 ∧
    d.cap.toNat < 2 ^ 58 ∧
    d.cap.toNat * 32 ≤ allocCap (d.cap.toNat * 32) ∧
    allocCap (d.cap.toNat * 32) ≤ 2 ^ 64 ∧
    d.tokEs = some (allocCap (d.cap.toNat * 32)) ∧
    d.slots.length = d.cap.toNat ∧
    d.len.toNat ≤ d.cap.toNat ∧
    sfExprPsetCountUsed d.slots ≤ d.len.toNat ∧
    (∀ s ∈ d.slots, s.st = 0#64 ∨ s.st = 1#64) ∧
    (∀ s ∈ d.slots, s.st = 1#64 →
      (∃ ea : LkExpr, LiveExprIn st.1 s.a ea) ∧ (∃ eb : LkExpr, LiveExprIn st.1 s.b eb)))

theorem sfSafeExprPsetInv_empty (st : DecodeSt) : sfSafeExprPsetInv st LkDecodeExprPsetData.empty :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩

/-- **Concrete Loop-Carried `LkTcState` Well-Formedness Invariant (`sfSafeTcInv`) on `DecodeSt`:**
tracks non-null `stRaw`, live `ngPfx` denoting an `LkName`, and full power-of-2 + live-`Expr`
well-formedness for all 5 `LkExprMap` and 2 `LkExprPairSet` caches! -/
@[expose] def sfSafeTcInv (st : DecodeSt) (stRaw _envRaw : BitVec 64)
    (d : LkDecodeTcStateData) : Prop :=
  stRaw ≠ 0#64 ∧ d.ngPfx ≠ 0#64 ∧
  (∃ nmVal : LkName, lkDecodeModel.denName st d.ngPfx nmVal) ∧
  sfSafeExprMapInv st d.c0 ∧ sfSafeExprMapInv st d.c1 ∧
  sfSafeExprMapInv st d.c2 ∧ sfSafeExprMapInv st d.c3 ∧
  sfSafeExprMapInv st d.c4 ∧
  sfSafeExprPsetInv st d.s0 ∧ sfSafeExprPsetInv st d.s1

/-- Base-init lemma matching `SF-E2b`'s exact `hTcInit` obligation! -/
theorem sfSafeTcInv_init (st : DecodeSt) (stRaw envRaw nm : BitVec 64)
    (hstNe : stRaw ≠ 0#64) (_henvNe : envRaw ≠ 0#64)
    (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSafeTcInv st stRaw envRaw (LkDecodeTcStateData.init nm (lkTcEnvVerTag envRaw 0#64)) :=
  ⟨hstNe, lkDecodeModel.den_ne_zero st _ _ hNm, ⟨lkKernelFreshName, hNm⟩,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprPsetInv_empty st, sfSafeExprPsetInv_empty st⟩

/-- Base-init lemma for Mode-V embedded `LkTcState` (`envRaw = 0#64, ver = 0#64`). -/
theorem sfSafeTcInv_mvInit (st : DecodeSt) (blk nm : BitVec 64)
    (hblkNe : blk ≠ 0#64) (hNm : lkDecodeModel.denName st nm lkKernelFreshName) :
    sfSafeTcInv st blk 0#64 (LkDecodeTcStateData.init nm 0#64) :=
  ⟨hblkNe, lkDecodeModel.den_ne_zero st _ _ hNm, ⟨lkKernelFreshName, hNm⟩,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprMapInv_empty st, sfSafeExprMapInv_empty st,
   sfSafeExprPsetInv_empty st, sfSafeExprPsetInv_empty st⟩

private theorem bagOfExprMapSlots_pos_of_mem {ss : List LkExprMapSlot} {s : LkExprMapSlot}
    (hm : s ∈ ss) (hu : s.st = 1#32) :
    0 < bagOfExprMapSlots ss s.key ∧ 0 < bagOfExprMapSlots ss s.val := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprMapSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos s.key),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos s.val))⟩
    · have ⟨h1, h2⟩ := ih htl
      by_cases hx : x.st = 1#32
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

private theorem bagOfExprPsetSlots_pos_of_mem {ss : List LkExprPsetSlot} {s : LkExprPsetSlot}
    (hm : s ∈ ss) (hu : s.st = 1#64) :
    0 < bagOfExprPsetSlots ss s.a ∧ 0 < bagOfExprPsetSlots ss s.b := by
  induction ss with
  | nil => cases hm
  | cons x xs ih =>
    dsimp only [bagOfExprPsetSlots]
    rcases List.mem_cons.mp hm with rfl | htl
    · rw [ite_eq_left hu]
      exact ⟨bagAdd_pos_left (bagSingle_pos s.a),
             bagAdd_pos_right (bagAdd_pos_left (bagSingle_pos s.b))⟩
    · have ⟨h1, h2⟩ := ih htl
      by_cases hx : x.st = 1#64
      · rw [ite_eq_left hx]
        exact ⟨bagAdd_pos_right (bagAdd_pos_right h1), bagAdd_pos_right (bagAdd_pos_right h2)⟩
      · rw [ite_eq_right hx]; exact ⟨h1, h2⟩

theorem sfSafeExprMapInv_preserve {stA stB : DecodeSt} {d : LkDecodeExprMapData}
    {KeepRaw : BitVec 64 → Prop} (hM : sfSafeExprMapInv stA d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw) : sfSafeExprMapInv stB d := by
  refine ⟨hM.1, fun hes => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hocc⟩ := hM.2 hes
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun s hs hu => ?_⟩
  obtain ⟨⟨ek, hek⟩, ⟨ev, hev⟩⟩ := hocc s hs hu
  have ⟨hkB, hvB⟩ := bagOfExprMapSlots_pos_of_mem hs hu
  exact ⟨⟨ek, (hp.1 s.key (.expr ek) hkB ⟨liveExprIn_ne_zero_sb hek, hek⟩).2⟩,
         ⟨ev, (hp.1 s.val (.expr ev) hvB ⟨liveExprIn_ne_zero_sb hev, hev⟩).2⟩⟩

theorem sfSafeExprPsetInv_preserve {stA stB : DecodeSt} {d : LkDecodeExprPsetData}
    {KeepRaw : BitVec 64 → Prop} (hS : sfSafeExprPsetInv stA d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw) : sfSafeExprPsetInv stB d := by
  refine ⟨hS.1, fun hes => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hocc⟩ := hS.2 hes
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun s hs hu => ?_⟩
  obtain ⟨⟨ea, hea⟩, ⟨eb, heb⟩⟩ := hocc s hs hu
  have ⟨haB, hbB⟩ := bagOfExprPsetSlots_pos_of_mem hs hu
  exact ⟨⟨ea, (hp.1 s.a (.expr ea) haB ⟨liveExprIn_ne_zero_sb hea, hea⟩).2⟩,
         ⟨eb, (hp.1 s.b (.expr eb) hbB ⟨liveExprIn_ne_zero_sb heb, heb⟩).2⟩⟩

/-- `sfSafeTcInv` is preserved across any `LkDecodePreservesOn` preserving `d.bag`! -/
theorem sfSafeTcInv_preserve {stA stB : DecodeSt} {stRaw envRaw : BitVec 64}
    {d : LkDecodeTcStateData} {KeepRaw : BitVec 64 → Prop}
    (hTc : sfSafeTcInv stA stRaw envRaw d)
    (hp : LkDecodePreservesOn stA stB d.bag KeepRaw) : sfSafeTcInv stB stRaw envRaw d := by
  rcases hTc with ⟨hstNe, hngNe, ⟨nmVal, hnm⟩, hc0, hc1, hc2, hc3, hc4, hs0, hs1⟩
  have hsub : ∀ (b : Bag), (∀ q, 0 < b q → 0 < d.bag q) →
      LkDecodePreservesOn stA stB b KeepRaw := fun b hb => hp.mono hb (fun _ h => h)
  refine ⟨hstNe, hngNe, ⟨nmVal, hp.1 d.ngPfx (.name nmVal)
      (by unfold LkDecodeTcStateData.bag; exact bagAdd_pos_left (bagSingle_pos d.ngPfx)) hnm⟩,
    sfSafeExprMapInv_preserve hc0 (hsub d.c0.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag; exact bagAdd_pos_right (bagAdd_pos_left hq)),
    sfSafeExprMapInv_preserve hc1 (hsub d.c1.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag
         exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))),
    sfSafeExprMapInv_preserve hc2 (hsub d.c2.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag
         exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))),
    sfSafeExprMapInv_preserve hc3 (hsub d.c3.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag
         exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
           (bagAdd_pos_right (bagAdd_pos_left hq))))),
    sfSafeExprMapInv_preserve hc4 (hsub d.c4.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag
         exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
           (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq)))))),
    sfSafeExprPsetInv_preserve hs0 (hsub d.s0.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag
         exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
           (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))))))),
    sfSafeExprPsetInv_preserve hs1 (hsub d.s1.bag fun _ hq =>
      by unfold LkDecodeTcStateData.bag
         exact bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right
           (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq)))))))⟩

/-- Exact Mode-V locality lemma `SfMvTcInvLocal rt blk sfSafeTcInv`! -/
theorem sfSafeTcInv_mvLocal (rt blk : BitVec 64) : SfMvTcInvLocal rt blk sfSafeTcInv :=
  fun _ hTc hp => sfSafeTcInv_preserve hTc hp

/-! ## 3. Stage A — 100% Unconditional Real-C0 `lk_sf_check_decl_hooks` Wrapper Reduction -/

/-- Exact `ro.codeAddr` bindings for all `5` `LkAddDeclTcOps` single-file callbacks! -/
structure SfAdCbAddrs (ro : RoState) where
  pChk  : BitVec 64
  pES   : BitVec 64
  pIP   : BitVec 64
  pDE   : BitVec 64
  pAI   : BitVec 64
  hChk  : ro.codeAddr "lk_sf_ad_check" = some pChk
  hES   : ro.codeAddr "lk_sf_ad_ensure_sort" = some pES
  hIP   : ro.codeAddr "lk_sf_ad_is_prop" = some pIP
  hDE   : ro.codeAddr "lk_sf_ad_is_def_eq" = some pDE
  hAI   : ro.codeAddr "lk_sf_ad_add_inductive" = some pAI

/-- **Post-Stage-A `lk_env_add_decl` Total-Safety Obligation (`SfAddDeclStepTotalSafe`):**
for ANY supported decoded declaration `d` rooted in `restRoots`, with freshly allocated `40` B
`LkSfCtx` at `ctxRaw` and `56` B `LkAddDeclTcOps` at `opsRaw` tracked in `st.2`, one call to
`S_addDecl(rt, 0#64, envRaw, declPtr, 1#32, opsRaw)` terminates safely for BOTH `rc = 0#32` AND
`rc ≠ 0#32` (error / OOM / fuel / depth exhaustion!), preserving `lkDecodeModel.inv`,
`sfSafeEnvInv`, `sfSafeTcInv`, `restRoots`, `F_frame`, `envRaw`, `stRaw`, `ctxRaw`, `opsRaw`, and
the `40` B `LkSfCtx` / `56` B `LkAddDeclTcOps` footprints! -/
@[expose] def SfAddDeclStepTotalSafe
    (S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32])
    (ro : RoState) (addrs : SfAdCbAddrs ro) (rt : BitVec 64) : Prop :=
  ∀ (envRaw stRaw declPtr ctxRaw opsRaw : BitVec 64) (cCap oCap : Nat) (d : LkDecl)
    (st : DecodeSt) (restRoots : Bag)
    (envData : LkDecodeEnvData) (tcData : LkDecodeTcStateData)
    (F_frame : Mem 64 → Prop) (m : Mem 64),
    rt ≠ 0#64 → envRaw ≠ 0#64 → stRaw ≠ 0#64 →
    SfSupportedDecl d →
    sfSafeEnvInv st envRaw envData → sfSafeTcInv st stRaw envRaw tcData →
    lkDecodeModel.denDecl st declPtr d → 0 < restRoots declPtr →
    lkDecodeModel.rawLive st ctxRaw 40 cCap →
    lkDecodeModel.rawLive st opsRaw 56 oCap →
    ctxRaw ≠ opsRaw →
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag restRoots)) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆
      lkSfCtxMem ctxRaw stRaw 0#64 0#64 0#64 0#32 0#32 ⋆
      lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
      lkAddDeclTcOpsMem opsRaw addrs.pChk addrs.pES addrs.pIP addrs.pDE addrs.pAI ctxRaw
        0#32 0#32 ⋆
      lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m →
    lkCps S_addDecl (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) (fun (_rc, ()) m' =>
      ∃ (st' : DecodeSt) (ex' : Bag)
        (envData' : LkDecodeEnvData) (tcData' : LkDecodeTcStateData)
        (c0 c1 c2 c3 : BitVec 64) (c4 c5 : BitVec 32)
        (o0 o1 o2 o3 o4 o5 : BitVec 64) (o6 o7 : BitVec 32),
        LkDecodePreservesOn st st' restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
            ∀ mF, F_frame mF → q ∈ mF) ∧
        sfSafeEnvInv st' envRaw envData' ∧ sfSafeTcInv st' stRaw envRaw tcData' ∧
        (lkDecodeModel.inv rt st'
            (bagAdd ex' (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))) ⋆
          envData'.mem st' envRaw ⋆ tcData'.mem st' stRaw rt 0#64 envRaw ⋆
          lkSfCtxMem ctxRaw c0 c1 c2 c3 c4 c5 ⋆
          lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          lkAddDeclTcOpsMem opsRaw o0 o1 o2 o3 o4 o5 o6 o7 ⋆
          lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame) m') m

private theorem lkDecodeEnvData_preserve_of_pres {stA stB : DecodeSt} {envRaw : BitVec 64}
    {d : LkDecodeEnvData} {roots : Bag} {KeepRaw : BitVec 64 → Prop} {m : Mem 64}
    (hm : d.mem stA envRaw m)
    (hp : LkDecodePreservesOn stA stB roots KeepRaw)
    (hK : ∀ q, q ∈ m → KeepRaw q) : d.mem stB envRaw m := by
  have hmE : (d.mem stA envRaw ⋆ emp) m := by rwa [sep_emp]
  have hmE' := d.preserve (fun sz tk hne hl => hp.2 d.es sz tk (hK d.es (by
    unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hne] at hm
    cases htok : d.tokEs with
    | none => rw [htok] at hm; exact False.elim hm
    | some allocSz =>
      rw [htok] at hm; rcases hm with ⟨hsl, hlv, hsp⟩
      have hS : ((lkEnvSlots d.es d.slots ⋆
          lkDecodeModel.rawSlack d.es (d.cap.toNat * 32) allocSz) ⋆
          lkEnvFullMem envRaw d.es d.cap d.len d.tombs d.qi d.tl d.ver 0#64 d.upGen) m := by
        fperm hsp
      refine sep_mem_of_left hS fun _ hArr => ?_
      have hreg := sep_mono (P := lkEnvSlots d.es d.slots) (fun _ hs => by
        have hle := hlv.2.2.1; have hfit := hlv.2.2.2.2
        have hr := lkEnvSlots_to_region d.es d.slots (by omega) hs
        rwa [hsl] at hr) hArr
      exact lkDecodeRawLive_region_mem_base hlv hreg)) hl) hmE
  rwa [sep_emp] at hmE'

private theorem lkDecodeTcStateData_preserve_of_pres {stA stB : DecodeSt}
    {stPtr rt pool envPtr : BitVec 64} {d : LkDecodeTcStateData} {roots : Bag}
    {KeepRaw : BitVec 64 → Prop} {m : Mem 64}
    (hm : d.mem stA stPtr rt pool envPtr m)
    (hp : LkDecodePreservesOn stA stB roots KeepRaw)
    (hK : ∀ q, q ∈ m → KeepRaw q) : d.mem stB stPtr rt pool envPtr m := by
  have hMap : ∀ {dM : LkDecodeExprMapData} {mp : BitVec 64} {P : Mem 64 → Prop},
      (dM.mem stA mp ⋆ P) m → (dM.mem stB mp ⋆ P) m := fun {dM mp P} hX =>
    dM.preserve (fun sz tk hne hl => hp.2 dM.es sz tk (hK dM.es (sep_mem_of_left hX fun mx hM => by
      unfold LkDecodeExprMapData.mem at hM; rw [ite_eq_right hne] at hM
      cases htok : dM.tokEs with
      | none => rw [htok] at hM; exact False.elim hM
      | some allocSz =>
        rw [htok] at hM; rcases hM with ⟨hsl, hfit24, hlv, hsp⟩
        have hS : ((lkExprMapSlotsMem dM.es dM.slots ⋆
            lkDecodeModel.rawSlack dM.es (dM.cap.toNat * 24) allocSz) ⋆
            lkExprMapMem mp dM.es dM.cap dM.len) mx := by fperm hsp
        refine sep_mem_of_left hS fun _ hArr => ?_
        have hreg := sep_mono (P := lkExprMapSlotsMem dM.es dM.slots) (fun _ hs => by
          have go : ∀ (base : BitVec 64) (xs : List LkExprMapSlot) {mx : Mem 64},
              xs.length * 24 ≤ 2 ^ 64 → lkExprMapSlotsMem base xs mx →
              region base (xs.length * 24) mx := by
            intro base xs; induction xs generalizing base with
            | nil => intro _ _ h; simpa [lkExprMapSlotsMem, region_zero] using h
            | cons x xs' ih =>
              intro mx hfit h0; simp only [lkExprMapSlotsMem, List.length_cons] at h0 hfit ⊢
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
                have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide)
                  (by fperm a3)
                have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide)
                  (by fperm m16)
                have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide)
                  (by rw [← sep_emp (p := region (base + 20#64) 4)]; fperm m20)
                rwa [sep_emp] at m24
              have h1 := sep_mono hx h0
              have h2 := sep_mono_r (fun _ hxs => ih (base + 24#64) (by omega) hxs) h1
              have hmg := region_merge_eq (a := base) (n1 := 24) (n2 := xs'.length * 24)
                (n := (xs'.length + 1) * 24) (by omega) hfit
              rwa [← hmg]
          have hr := go dM.es dM.slots (by omega) hs; rwa [hsl] at hr) hArr
        exact lkDecodeRawLive_region_mem_base hlv hreg)) hl) hX
  have hSet : ∀ {dS : LkDecodeExprPsetData} {sp : BitVec 64} {P : Mem 64 → Prop},
      (dS.mem stA sp ⋆ P) m → (dS.mem stB sp ⋆ P) m := fun {dS sp P} hX =>
    dS.preserve (fun sz tk hne hl => hp.2 dS.es sz tk (hK dS.es (sep_mem_of_left hX fun mx hS0 => by
      unfold LkDecodeExprPsetData.mem at hS0; rw [ite_eq_right hne] at hS0
      cases htok : dS.tokEs with
      | none => rw [htok] at hS0; exact False.elim hS0
      | some allocSz =>
        rw [htok] at hS0; rcases hS0 with ⟨hsl, hfit32, hlv, hsp⟩
        have hS : ((lkExprPsetSlotsMem dS.es dS.slots ⋆
            lkDecodeModel.rawSlack dS.es (dS.cap.toNat * 32) allocSz) ⋆
            lkExprPsetMem sp dS.es dS.cap dS.len) mx := by fperm hsp
        refine sep_mem_of_left hS fun _ hArr => ?_
        have hreg := sep_mono (P := lkExprPsetSlotsMem dS.es dS.slots) (fun _ hs => by
          have go : ∀ (base : BitVec 64) (xs : List LkExprPsetSlot) {mx : Mem 64},
              xs.length * 32 ≤ 2 ^ 64 → lkExprPsetSlotsMem base xs mx →
              region base (xs.length * 32) mx := by
            intro base xs; induction xs generalizing base with
            | nil => intro _ _ h; simpa [lkExprPsetSlotsMem, region_zero] using h
            | cons x xs' ih =>
              intro mx hfit h0; simp only [lkExprPsetSlotsMem, List.length_cons] at h0 hfit ⊢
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
                have m16 := sf_region_merge (a := base) (n₁ := 8) (n₂ := 8) (by decide)
                  (by fperm a4)
                have m20 := sf_region_merge (a := base) (n₁ := 16) (n₂ := 4) (by decide)
                  (by fperm m16)
                have m24 := sf_region_merge (a := base) (n₁ := 20) (n₂ := 4) (by decide)
                  (by fperm m20)
                have m32 := sf_region_merge (a := base) (n₁ := 24) (n₂ := 8) (by decide)
                  (by rw [← sep_emp (p := region (base + 24#64) 8)]; fperm m24)
                rwa [sep_emp] at m32
              have h1 := sep_mono hx h0
              have h2 := sep_mono_r (fun _ hxs => ih (base + 32#64) (by omega) hxs) h1
              have hmg := region_merge_eq (a := base) (n1 := 32) (n2 := xs'.length * 32)
                (n := (xs'.length + 1) * 32) (by omega) hfit
              rwa [← hmg]
          have hr := go dS.es dS.slots (by omega) hs; rwa [hsl] at hr) hArr
        exact lkDecodeRawLive_region_mem_base hlv hreg)) hl) hX
  unfold LkDecodeTcStateData.mem at hm ⊢
  have h0 := hMap (by fperm hm : (d.c0.mem stA (stPtr + 40#64) ⋆ _) m)
  have h1 := hMap (by fperm h0 : (d.c1.mem stA (stPtr + 64#64) ⋆ _) m)
  have h2 := hMap (by fperm h1 : (d.c2.mem stA (stPtr + 88#64) ⋆ _) m)
  have h3 := hMap (by fperm h2 : (d.c3.mem stA (stPtr + 112#64) ⋆ _) m)
  have h4 := hMap (by fperm h3 : (d.c4.mem stA (stPtr + 136#64) ⋆ _) m)
  have h5 := hSet (by fperm h4 : (d.s0.mem stA (stPtr + 160#64) ⋆ _) m)
  have h6 := hSet (by fperm h5 : (d.s1.mem stA (stPtr + 184#64) ⋆ _) m)
  fperm h6

/-- **Stage A Master Reduction (`sfDeclStepTotalSafe_of_checkDeclHooks`):**
100% unconditionally proves `SfDeclStepTotalSafe` for real compiled
`lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec S_addDecl` from
`SfAddDeclStepTotalSafe S_addDecl ro addrs rt`, covering BOTH OOM exits (`ctxRaw = 0`, `opsRaw = 0`
+ `c0_mheap_free(ctxRaw)`) AND normal execution + cleanup (`c0_mheap_free(opsRaw)` +
`c0_mheap_free(ctxRaw)`) for ANY `rc : BitVec 32`! -/
theorem sfDeclStepTotalSafe_of_checkDeclHooks
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    (hAdM : SpecMono S_addDecl)
    {ro : RoState} (addrs : SfAdCbAddrs ro) {rt : BitVec 64}
    (hAddDecl : SfAddDeclStepTotalSafe S_addDecl ro addrs rt) :
    SfDeclStepTotalSafe
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec S_addDecl)
      (fun _ => True) sfSafeEnvInv sfSafeTcInv bagEmpty rt 0#64
      sfPlainHookInv (fun _ => False) := by
  intro envRaw stRaw declPtr d st restRoots hBag envData tcData F_frame m
    hrtNe henvNe hstNe hSup _ hEnv hTc _ hden hrootD hm
  obtain ⟨mInv, mRest0, hu0, hd0, hInv0, hRest0⟩ := sep_iff.mp (by fperm hm :
    (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag (bagAdd hBag restRoots))) ⋆
      (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆
       (sfPlainHookInv st hBag ⋆ F_frame)))) m)
  obtain ⟨mE, mRest1, hu1, hd1, hE0, hRest1⟩ := sep_iff.mp hRest0
  obtain ⟨mT, mRest2, hu2, hd2, hT0, hRest2⟩ := sep_iff.mp hRest1
  obtain ⟨mH, mF, hu3, hd3, ⟨rfl, hEmpH⟩, hF0⟩ := sep_iff.mp hRest2
  rw [bagAdd_empty_left] at hInv0
  -- Recombine clean `hmClean` without `sfPlainHookInv`
  have hmClean : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag restRoots)) ⋆
      envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame) m := by
    have hH2 : F_frame mRest2 := by
      have hEF0 : (emp ⋆ F_frame) mRest2 := sep_iff.mpr ⟨mH, mF, hu3, hd3, hEmpH, hF0⟩
      rw [sep_comm, sep_emp] at hEF0; exact hEF0
    have hm0 : (lkDecodeModel.inv rt st (bagAdd envData.bag (bagAdd tcData.bag restRoots)) ⋆
        (envData.mem st envRaw ⋆ (tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame))) m :=
      sep_iff.mpr ⟨mInv, mRest0, hu0, hd0, hInv0,
        sep_iff.mpr ⟨mE, mRest1, hu1, hd1, hE0, sep_iff.mpr ⟨mT, mRest2, hu2, hd2, hT0, hH2⟩⟩⟩
    fperm hm0
  dsimp only [lkSfCheckDeclHooksSpec, lkCps]
  rw [ite_eq_right (not_or.mpr ⟨hrtNe, hstNe⟩)]
  -- Extract `cell64 (stRaw + 16) envRaw ⋆ cell64 (envRaw + 48) 0#64`
  obtain ⟨R1, hUp⟩ := envData.upEnv_zero (R := emp) (by rw [sep_emp]; exact hE0)
  obtain ⟨R2, hHdr⟩ := tcData.header (R := emp) (by rw [sep_emp]; exact hT0)
  have hmCells : (cell64 (stRaw + 16#64) envRaw ⋆
      (if envRaw = 0#64 then emp else cell64 (envRaw + 48#64) 0#64) ⋆
      (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) 0#64 ⋆ R1 ⋆ R2 ⋆ Eq mInv ⋆ Eq mRest2)) m := by
    rw [ite_eq_right henvNe]
    have t : (Eq mInv ⋆ (Eq mE ⋆ (Eq mT ⋆ Eq mRest2))) m :=
      sep_iff.mpr ⟨mInv, mRest0, hu0, hd0, rfl,
        sep_iff.mpr ⟨mE, mRest1, hu1, hd1, rfl, sep_iff.mpr ⟨mT, mRest2, hu2, hd2, rfl, rfl⟩⟩⟩
    have t1 := sep_mono (P := Eq mE) (fun _ h => h ▸ hUp) (by fperm t)
    have t2 := sep_mono (P := Eq mT) (fun _ h => h ▸ hHdr) (by fperm t1)
    fperm t2
  refine ⟨envRaw, 0#64, _, hmCells, ?_⟩
  have hdeclNe : declPtr ≠ 0#64 := lkDecodeModel.den_ne_zero st _ _ hden
  rw [ite_eq_right (not_or.mpr ⟨henvNe, not_or.mpr ⟨hdeclNe, by decide⟩⟩)]
  -- 1. `c0_mheap_malloc(rt, 40)` for `ctxRaw`
  let roots0 := bagAdd envData.bag (bagAdd tcData.bag restRoots)
  let Rbody := envData.mem st envRaw ⋆ tcData.mem st stRaw rt 0#64 envRaw ⋆ F_frame
  refine lkDecodeInv_mheap_malloc ⟨by decide, st, roots0, Rbody,
    by dsimp only [roots0, Rbody]; fperm hmClean,
    fun stO mO hpO hmO => ?_,
    fun ctxRaw st1 cCap m1 hctxNe hp1 hctxLive hctxFresh hm1 => ?_⟩
  · -- OOM #1 (`ctxRaw = 0#64`): returns `15#32` preserving everything!
    dsimp only; rw [ite_eq_left rfl]
    have hwfO : LkHeapWf stO.1 := (lkDecodeInv_to_twoZoneExt_rc hmO).2.2.1
    have hpAll : LkDecodePreservesOn st stO restRoots
        (fun q => q = envRaw ∨ q = stRaw ∨ False ∨ ∀ mF, F_frame mF → q ∈ mF) :=
      LkDecodePreservesOn.of_preservesRoots
        (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
    have hEnvO : sfSafeEnvInv stO envRaw envData :=
      sfSafeEnvInv_preserve hEnv
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
          (hpO.mono fun _ hq => bagAdd_pos_left hq)) hwfO
    have hTcO : sfSafeTcInv stO stRaw envRaw tcData :=
      sfSafeTcInv_preserve hTc
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
          (hpO.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
    have hmO1 := sep_mono (P := envData.mem st envRaw)
      (fun _ he => lkDecodeEnvData_preserve_of_pres he
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hpO) (fun _ _ => trivial))
      (by dsimp only [Rbody] at hmO; fperm hmO)
    have hmO2 := sep_mono (P := tcData.mem st stRaw rt 0#64 envRaw)
      (fun _ ht => lkDecodeTcStateData_preserve_of_pres ht
        (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hpO) (fun _ _ => trivial))
      (by fperm hmO1)
    refine ⟨stO, bagEmpty, bagEmpty, envData, tcData, hpAll, hEnvO, hTcO, ?_⟩
    rw [bagAdd_empty_left, bagAdd_empty_left]
    have hph : (sfPlainHookInv stO bagEmpty ⋆
        (lkDecodeModel.inv rt stO roots0 ⋆ envData.mem stO envRaw ⋆
         tcData.mem stO stRaw rt 0#64 envRaw ⋆ F_frame)) mO := by
      have h0 : (emp ⋆ (lkDecodeModel.inv rt stO roots0 ⋆ envData.mem stO envRaw ⋆
          tcData.mem stO stRaw rt 0#64 envRaw ⋆ F_frame)) mO := by
        rw [sep_comm, sep_emp]; fperm hmO2
      exact sep_mono (fun _ he => ⟨rfl, he⟩) h0
    dsimp only [roots0] at hph; fperm hph
  · -- `ctxRaw ≠ 0#64`: `c0_mheap_malloc(rt, 56)` for `opsRaw`
    dsimp only; rw [ite_eq_right hctxNe]
    have h40 : (40#64 : BitVec 64).toNat = 40 := rfl
    rw [h40] at hctxLive hm1
    let R1m := region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Rbody
    refine lkDecodeInv_mheap_malloc ⟨by decide, st1, roots0, R1m,
      by dsimp only [R1m]; fperm hm1,
      fun stO mO hpO hmO => ?_,
      fun opsRaw st2 oCap m2 hopsNe hp2 hopsLive hopsFresh hm2 => ?_⟩
    · -- OOM #2 (`opsRaw = 0#64`): `c0_mheap_free(rt, ctxRaw)` then return `15#32`!
      dsimp only; rw [ite_eq_left rfl]
      refine lkDecodeInv_mheap_free ⟨stO, roots0, 40, cCap, Rbody,
        hpO.2 ctxRaw 40 cCap hctxLive, by dsimp only [R1m] at hmO; fperm hmO,
        fun stF mF hpF hmF => ?_⟩
      have hp0F : lkDecodeModel.PreservesRoots st stF roots0 :=
        lkDecode_preservesRoots_malloc_free_e hp1 hctxFresh hpO hpF
      have hwfF : LkHeapWf stF.1 := (lkDecodeInv_to_twoZoneExt_rc hmF).2.2.1
      have hpAll : LkDecodePreservesOn st stF restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ False ∨ ∀ mF, F_frame mF → q ∈ mF) :=
        LkDecodePreservesOn.of_preservesRoots
          (hp0F.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_right hq))
      have hEnvF : sfSafeEnvInv stF envRaw envData :=
        sfSafeEnvInv_preserve hEnv
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp0F.mono fun _ hq => bagAdd_pos_left hq)) hwfF
      have hTcF : sfSafeTcInv stF stRaw envRaw tcData :=
        sfSafeTcInv_preserve hTc
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp0F.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
      have hmF1 := sep_mono (P := envData.mem st envRaw)
        (fun _ he => lkDecodeEnvData_preserve_of_pres he
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp0F)
          (fun _ _ => trivial))
        (by dsimp only [Rbody] at hmF; fperm hmF)
      have hmF2 := sep_mono (P := tcData.mem st stRaw rt 0#64 envRaw)
        (fun _ ht => lkDecodeTcStateData_preserve_of_pres ht
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp0F)
          (fun _ _ => trivial))
        (by fperm hmF1)
      refine ⟨stF, bagEmpty, bagEmpty, envData, tcData, hpAll, hEnvF, hTcF, ?_⟩
      rw [bagAdd_empty_left, bagAdd_empty_left]
      have hph : (sfPlainHookInv stF bagEmpty ⋆
          (lkDecodeModel.inv rt stF roots0 ⋆ envData.mem stF envRaw ⋆
           tcData.mem stF stRaw rt 0#64 envRaw ⋆ F_frame)) mF := by
        have h0 : (emp ⋆ (lkDecodeModel.inv rt stF roots0 ⋆ envData.mem stF envRaw ⋆
            tcData.mem stF stRaw rt 0#64 envRaw ⋆ F_frame)) mF := by
          rw [sep_comm, sep_emp]; fperm hmF2
        exact sep_mono (fun _ he => ⟨rfl, he⟩) h0
      dsimp only [roots0] at hph; fperm hph
    · -- Both `ctxRaw` (`40` B) and `opsRaw` (`56` B) allocated!
      dsimp only; rw [ite_eq_right hopsNe]
      have h56 : (56#64 : BitVec 64).toNat = 56 := rfl
      rw [h56] at hopsLive hm2
      have hctxLive2 : lkDecodeModel.rawLive st2 ctxRaw 40 cCap := hp2.2 ctxRaw 40 cCap hctxLive
      have hctxNeOps : ctxRaw ≠ opsRaw := hopsFresh ctxRaw 40 cCap hctxLive
      obtain ⟨c0, c1, c2, c3, c4, c5, hm2C⟩ :=
        sf_region40_to_ctx (ctx := ctxRaw) (m := m2) (by dsimp only [R1m] at hm2; fperm hm2)
      obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2O⟩ :=
        sf_region56_to_adOps (ops := opsRaw) (m := m2) (by fperm hm2C)
      refine ⟨addrs.pChk, addrs.pES, addrs.pIP, addrs.pDE, addrs.pAI,
        c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, o7,
        lkDecodeModel.inv rt st2 roots0 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
        lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ Rbody,
        addrs.hChk, addrs.hES, addrs.hIP, addrs.hDE, addrs.hAI,
        by rw [lkSfCtxMem_eq_sfCtxMem, lkAddDeclTcOpsMem_eq_sfAdOpsMem]; fperm hm2O,
        fun m3 hm3 => ?_⟩
      have hp02 : lkDecodeModel.PreservesRoots st st2 roots0 := hp1.trans hp2
      have hwf2 : LkHeapWf st2.1 := (lkDecodeInv_to_twoZoneExt_rc (by fperm hm3)).2.2.1
      have hEnv2 : sfSafeEnvInv st2 envRaw envData :=
        sfSafeEnvInv_preserve hEnv
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp02.mono fun _ hq => bagAdd_pos_left hq)) hwf2
      have hTc2 : sfSafeTcInv st2 stRaw envRaw tcData :=
        sfSafeTcInv_preserve hTc
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => False)
            (hp02.mono fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)))
      have hden2 : lkDecodeModel.denDecl st2 declPtr d :=
        hp02.1 declPtr (.decl d) (bagAdd_pos_right (bagAdd_pos_right hrootD)) hden
      have hm3a := sep_mono (P := envData.mem st envRaw)
        (fun _ he => lkDecodeEnvData_preserve_of_pres he
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp02)
          (fun _ _ => trivial))
        (by dsimp only [Rbody] at hm3; fperm hm3)
      have hm3b := sep_mono (P := tcData.mem st stRaw rt 0#64 envRaw)
        (fun _ ht => lkDecodeTcStateData_preserve_of_pres ht
          (LkDecodePreservesOn.of_preservesRoots (KeepRaw := fun _ => True) hp02)
          (fun _ _ => trivial))
        (by fperm hm3a)
      have hCall := hAddDecl envRaw stRaw declPtr ctxRaw opsRaw cCap oCap d st2 restRoots
        envData tcData F_frame m3 hrtNe henvNe hstNe hSup hEnv2 hTc2 hden2 hrootD
        hctxLive2 hopsLive hctxNeOps (by dsimp only [roots0] at hm3b; fperm hm3b)
      refine lkCps_mono hAdM hCall fun ⟨rc, ⟨⟩⟩ m4
        ⟨st3, ex3, envData', tcData', c0', c1', c2', c3', c4', c5',
         o0', o1', o2', o3', o4', o5', o6', o7', hp23, hEnv3, hTc3, hm4⟩ => ?_
      have hopsLive3 : lkDecodeModel.rawLive st3 opsRaw 56 oCap :=
        hp23.2 opsRaw 56 oCap (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hopsLive
      have hctxLive3 : lkDecodeModel.rawLive st3 ctxRaw 40 cCap :=
        hp23.2 ctxRaw 40 cCap (Or.inr (Or.inr (Or.inl rfl))) hctxLive2
      have hm4O : (lkDecodeModel.inv rt st3
            (bagAdd ex3 (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))) ⋆
          region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
          (region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
           envData'.mem st3 envRaw ⋆ tcData'.mem st3 stRaw rt 0#64 envRaw ⋆ F_frame)) m4 := by
        have h1 := sf_adOps_to_region56 (ops := opsRaw) (f0 := o0') (f1 := o1') (f2 := o2')
          (f3 := o3') (f4 := o4') (f5 := o5') (e0 := o6') (e1 := o7') (m := m4)
          (R := lkDecodeModel.inv rt st3
              (bagAdd ex3 (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))) ⋆
            envData'.mem st3 envRaw ⋆ tcData'.mem st3 stRaw rt 0#64 envRaw ⋆
            lkSfCtxMem ctxRaw c0' c1' c2' c3' c4' c5' ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ F_frame)
          (by rw [lkAddDeclTcOpsMem_eq_sfAdOpsMem] at hm4; fperm hm4)
        have h2 := sf_ctx_to_region40 (ctx := ctxRaw) (st := c0') (hooks := c1') (mrd := c2')
          (fuel := c3') (le := c4') (pad := c5') (m := m4)
          (R := lkDecodeModel.inv rt st3
              (bagAdd ex3 (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))) ⋆
            envData'.mem st3 envRaw ⋆ tcData'.mem st3 stRaw rt 0#64 envRaw ⋆
            region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ F_frame)
          (by rw [lkSfCtxMem_eq_sfCtxMem] at h1; fperm h1)
        fperm h2
      -- Tighten `mE'` and `mT'` from `hm4O` so `opsRaw, ctxRaw ∉ mE', mT'` holds by disjointness!
      obtain ⟨mE', hm4E, hE3⟩ := sep_tighten_r_sb (by fperm hm4O :
        ((lkDecodeModel.inv rt st3
            (bagAdd ex3 (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))) ⋆
          region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
          region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          tcData'.mem st3 stRaw rt 0#64 envRaw ⋆ F_frame) ⋆
         envData'.mem st3 envRaw) m4)
      obtain ⟨mT', hm4ET, hT3⟩ := sep_tighten_r_sb (by fperm hm4E :
        ((lkDecodeModel.inv rt st3
            (bagAdd ex3 (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))) ⋆
          region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
          region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆
          Eq mE' ⋆ F_frame) ⋆
         tcData'.mem st3 stRaw rt 0#64 envRaw) m4)
      let roots3 := bagAdd ex3 (bagAdd envData'.bag (bagAdd tcData'.bag restRoots))
      have hOpsNotE : opsRaw ∉ mE' := fun h =>
        sep_disjoint_mem_ne (by dsimp only [roots3]; fperm hm4ET :
          (region opsRaw 56 ⋆ (Eq mE' ⋆ (lkDecodeModel.inv rt st3 roots3 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ region ctxRaw 40 ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Eq mT' ⋆ F_frame))) m4)
          (fun _ hr => region_mem_base (by decide) hr)
          (fun _ hb => sep_mem_of_left hb (fun _ heq => heq ▸ h)) rfl
      have hOpsNotT : opsRaw ∉ mT' := fun h =>
        sep_disjoint_mem_ne (by dsimp only [roots3]; fperm hm4ET :
          (region opsRaw 56 ⋆ (Eq mT' ⋆ (lkDecodeModel.inv rt st3 roots3 ⋆
            lkDecodeModel.rawSlack opsRaw 56 oCap ⋆ region ctxRaw 40 ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Eq mE' ⋆ F_frame))) m4)
          (fun _ hr => region_mem_base (by decide) hr)
          (fun _ hb => sep_mem_of_left hb (fun _ heq => heq ▸ h)) rfl
      have hCtxNotE : ctxRaw ∉ mE' := fun h =>
        sep_disjoint_mem_ne (by dsimp only [roots3]; fperm hm4ET :
          (region ctxRaw 40 ⋆ (Eq mE' ⋆ (lkDecodeModel.inv rt st3 roots3 ⋆
            region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Eq mT' ⋆ F_frame))) m4)
          (fun _ hr => region_mem_base (by decide) hr)
          (fun _ hb => sep_mem_of_left hb (fun _ heq => heq ▸ h)) rfl
      have hCtxNotT : ctxRaw ∉ mT' := fun h =>
        sep_disjoint_mem_ne (by dsimp only [roots3]; fperm hm4ET :
          (region ctxRaw 40 ⋆ (Eq mT' ⋆ (lkDecodeModel.inv rt st3 roots3 ⋆
            region opsRaw 56 ⋆ lkDecodeModel.rawSlack opsRaw 56 oCap ⋆
            lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Eq mE' ⋆ F_frame))) m4)
          (fun _ hr => region_mem_base (by decide) hr)
          (fun _ hb => sep_mem_of_left hb (fun _ heq => heq ▸ h)) rfl
      let Rpost := Eq mE' ⋆ Eq mT' ⋆ F_frame
      refine lkDecodeInv_mheap_free ⟨st3, roots3, 56, oCap,
        region ctxRaw 40 ⋆ lkDecodeModel.rawSlack ctxRaw 40 cCap ⋆ Rpost,
        hopsLive3, by dsimp only [roots3, Rpost]; fperm hm4ET, fun st4 m5 hp34 hm5 => ?_⟩
      have hctxLive4 : lkDecodeModel.rawLive st4 ctxRaw 40 cCap :=
        hp34.2 ctxRaw 40 cCap hctxNeOps hctxLive3
      refine lkDecodeInv_mheap_free ⟨st4, roots3, 40, cCap, Rpost,
        hctxLive4, by fperm hm5, fun st5 m6 hp45 hm6 => ?_⟩
      -- Preserve `envData'`, `tcData'`, `sfSafeEnvInv`, `sfSafeTcInv`, and `LkDecodePreservesOn`!
      have hwf5 : LkHeapWf st5.1 := (lkDecodeInv_to_twoZoneExt_rc hm6).2.2.1
      have hp35On : ∀ (r : Bag) (K : BitVec 64 → Prop),
          (∀ q, 0 < r q → 0 < roots3 q) → ¬ K opsRaw → ¬ K ctxRaw →
          LkDecodePreservesOn st3 st5 r K := fun r K hr hno hnc =>
        (LkDecodePreservesOn.of_preservesRootsExcept (hp34.mono hr) hno).trans
          (LkDecodePreservesOn.of_preservesRootsExcept (hp45.mono hr) hnc)
      have hEnv5 : sfSafeEnvInv st5 envRaw envData' :=
        sfSafeEnvInv_preserve hEnv3
          (hp35On envData'.bag (fun _ => False)
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_left hq)) id id) hwf5
      have hTc5 : sfSafeTcInv st5 stRaw envRaw tcData' :=
        sfSafeTcInv_preserve hTc3
          (hp35On tcData'.bag (fun _ => False)
            (fun _ hq => bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_left hq))) id id)
      have hE5 : envData'.mem st5 envRaw mE' :=
        lkDecodeEnvData_preserve_of_pres hE3
          (hp35On bagEmpty (fun q => q ∈ mE') (fun _ h => by simp [bagEmpty] at h)
            hOpsNotE hCtxNotE) (fun _ h => h)
      have hT5 : tcData'.mem st5 stRaw rt 0#64 envRaw mT' :=
        lkDecodeTcStateData_preserve_of_pres hT3
          (hp35On bagEmpty (fun q => q ∈ mT') (fun _ h => by simp [bagEmpty] at h)
            hOpsNotT hCtxNotT) (fun _ h => h)
      have hp05 : LkDecodePreservesOn st st5 restRoots
          (fun q => q = envRaw ∨ q = stRaw ∨ False ∨ ∀ mF, F_frame mF → q ∈ mF) := by
        refine ⟨fun q v hq hd => ?_, fun q sz tk hk hl => ?_⟩
        · have hd2 := hp02.1 q v (bagAdd_pos_right (bagAdd_pos_right hq)) hd
          have hd3 := hp23.1 q v hq hd2
          have hq3 : 0 < roots3 q :=
            bagAdd_pos_right (bagAdd_pos_right (bagAdd_pos_right hq))
          exact hp45.1 q v hq3 (hp34.1 q v hq3 hd3)
        · have hneC : q ≠ ctxRaw := hctxFresh q sz tk hl
          have hl1 := hp1.2 q sz tk hl
          have hneO : q ≠ opsRaw := hopsFresh q sz tk hl1
          have hl2 := hp2.2 q sz tk hl1
          have hk23 : q = envRaw ∨ q = stRaw ∨ q = ctxRaw ∨ q = opsRaw ∨
              ∀ mF, F_frame mF → q ∈ mF := by
            rcases hk with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact False.elim h3
            · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
          have hl3 := hp23.2 q sz tk hk23 hl2
          exact hp45.2 q sz tk hneC (hp34.2 q sz tk hneO hl3)
      refine ⟨st5, ex3, bagEmpty, envData', tcData', hp05, hEnv5, hTc5, ?_⟩
      rw [bagAdd_empty_left]
      have hm6a := sep_mono (P := Eq mE') (fun _ h => h ▸ hE5)
        (by dsimp only [Rpost] at hm6; fperm hm6)
      have hm6b := sep_mono (P := Eq mT') (fun _ h => h ▸ hT5) (by fperm hm6a)
      have hph : (sfPlainHookInv st5 bagEmpty ⋆
          (lkDecodeModel.inv rt st5 roots3 ⋆ envData'.mem st5 envRaw ⋆
           tcData'.mem st5 stRaw rt 0#64 envRaw ⋆ F_frame)) m6 := by
        have h0 : (emp ⋆ (lkDecodeModel.inv rt st5 roots3 ⋆ envData'.mem st5 envRaw ⋆
            tcData'.mem st5 stRaw rt 0#64 envRaw ⋆ F_frame)) m6 := by
          rw [sep_comm, sep_emp]; fperm hm6b
        exact sep_mono (fun _ he => ⟨rfl, he⟩) h0
      dsimp only [roots3] at hph; fperm hph

/-- **Real Compiled C0 `sf3b` Lifter for `lk_sf_check_decl_hooks`:**
lifts `SingleFile/Wp.lean`'s real compiled `lk_sf_check_decl_hooks_wp` directly into
`sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks` for ANY
`SpecMono S_addDecl` available at `sf3bPreDeclHooks`! -/
theorem sf3b_has_check_decl_hooks_gen
    {L1Mod L2PlainMod L2Mod : Module} {semL2Plain semL2 : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2) (modeV : Bool) (ro : RoState)
    (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hndRt : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {S_addDecl : Spec [i64, i64, i64, i64, i32, i64] [i32]} (hAdM : SpecMono S_addDecl)
    (hAd : (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclHooks).Has
      "lk_env_add_decl" S_addDecl) :
    (sf3bEnvAt L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro sf3bPreDeclsHooks).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec S_addDecl) := by
  have hxb : EnvXFree (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro) := by
    unfold sfCanonΓ3bPre; exact foldFnEnv_xFree _ _ _ _
  change (foldFnEnv ro (sf3bAdCode L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (sfCanonΓ3bPre L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro)
    (sf3bPreDeclHooks ++ lk_sf_check_decl_hooks :: [lk_sf_check_decl])).Has
      "lk_sf_check_decl_hooks"
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec S_addDecl)
  exact foldFnEnv_has_of_wpRoInd_split hxb (by decide) (fun xs m Q hs =>
    lk_sf_check_decl_hooks_wp ro _ _ c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2 hAdM
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_malloc ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      (sf3b_prefix_of_L1 deps modeV ro hL1Le (sfCanonΓL1_has_mheap_free ro hndRt)
        (by decide) (by decide) (by decide) (by decide))
      hAd xs m Q _ hs) (fun _ _ _ _ _ h => h)

end

/-! ## 4. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 multiHeapInv_live_bounds
#assert_std3 internalRefsAux_eq_lkInDeg
#assert_std3 lkDecodeInv_to_twoZoneExt_rc
#assert_std3 lkTwoZoneExt_rc_to_decodeInv
#assert_std3 lkDecodeMpzWf_of_mpzBoundLe
#assert_std3 lkTwoZoneExt_rc_to_decodeInv_mpzBoundLe
#assert_std3 sfMaxLimbs_le_lkMaxMpzLimbs
#assert_std3 lkDecodePreservesOn_of_heapLeOn
#assert_std3 lkEnvCountTombs
#assert_std3 lkEnvCountUsed_add_tombs_le
#assert_std3 sfSafeEnvInv
#assert_std3 sfSafeEnvInv_empty
#assert_std3 sfSafeEnvInv_preserve
#assert_std3 sfSafeEnvInv_to_lkEnvLiveMemWf
#assert_std3 sfExprMapCountUsed
#assert_std3 sfExprPsetCountUsed
#assert_std3 sfSafeExprMapInv
#assert_std3 sfSafeExprMapInv_empty
#assert_std3 sfSafeExprPsetInv
#assert_std3 sfSafeExprPsetInv_empty
#assert_std3 sfSafeTcInv
#assert_std3 sfSafeTcInv_init
#assert_std3 sfSafeTcInv_mvInit
#assert_std3 sfSafeExprMapInv_preserve
#assert_std3 sfSafeExprPsetInv_preserve
#assert_std3 sfSafeTcInv_preserve
#assert_std3 sfSafeTcInv_mvLocal
#assert_std3 SfAdCbAddrs
#assert_std3 SfAddDeclStepTotalSafe
#assert_std3 sfDeclStepTotalSafe_of_checkDeclHooks
#assert_std3 sf3b_has_check_decl_hooks_gen

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeBase
