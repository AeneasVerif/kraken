/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Shared Pass-1 MR 128 Proof-Gate Shard (`SingleFile/UnivV2AccelTcPlugGate`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) shared Pass-1 proof-gate proofs:

1. `plug_verifyExpTy_core_mr128`: parametric over `proofCellAddr`, discharging the shared
   fastpath → sync → malloc → `lk_tc_init` → `lk_tc_check` → `lk_tc_is_def_eq` → destroy → free →
   `lk_dec` body used by BOTH NativeBin (`trBuf + 48#64`) AND Mode-V/JIT (`mvTrig + 40#64`) via
   MR 128's `sfMpzBoundLe_budgetApi_plain_7entries_rawExt` (`hooks = 0#64`, `fl = 128`).
2. `plug_verifyExpTy_mr128`: discharges `lkSfV2NbVerifyExpTySpec` directly from
   `plug_verifyExpTy_core_mr128`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugGate

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec Env.ProofsEnv Env.Std3CleanCacheWp Env.ProofsUpstreamBase
open TypeChecker.State TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpCore (t1 t2 t3)
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkIncSpec_mono
open UnivV2AccelTcSafeNb5Wp (lkSfV2NbVerifyExpTySpec)
open Kernel KernelV2 SimpleInductV2 Wp Wp2 FullWpL2Api
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase
open UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open UnivTcCicUnifiedWpBase
  (rcUnit lkEnvLiveMemVerCov lkEnvLiveMemVerCov_to_ver lkEnvLiveMemVerCov_mono_on sfTcCachesMapRc)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcFull rcSupp_sub_add1 rcAdd1_self_pos LkRcInv
   heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivTcTotalTermBase UnivTcTotalTermEnv
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin UnivMpzBoundLeReach
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv)
open UnivTcBudgetStepMemSafeBase UnivTcBudgetStepMemSafeTop
open UnivV2AccelTcSafeTopBridgeBase UnivV2AccelTcPlugBridge
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugGate leaked arch imports: {arch.toList}"


/-! ## 1. Pure Helpers -/

private theorem pg_mem_union_l {m1 m2 m : Mem 64} {q : BitVec 64}
    (hu : m1.union m2 = m) (h : q ∈ m1) : q ∈ m := by
  rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h

private theorem pg_bytes_same_dom {a : BitVec 64} {bs1 bs2 : List UInt8} {m1 m2 : Mem 64}
    (hlen : bs1.length = bs2.length) (h1 : bytes a bs1 m1) (h2 : bytes a bs2 m2) :
    ∀ q, q ∈ m1 → q ∈ m2 := by
  intro q hq
  change bs1.At a = m1 at h1; change bs2.At a = m2 at h2; subst h1; subst h2
  obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs1 a q).mp hq
  exact (mem_At_iff bs2 a _).mpr ⟨i, hlen ▸ hi, rfl⟩

private theorem pg_cell64_det {p v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : ∃ R1, (cell64 p v1 ⋆ R1) m) (h2 : UpCell64 m p v2) : v1 = v2 := by
  obtain ⟨R1, hm1⟩ := h1; obtain ⟨R2, hm2⟩ := h2
  have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem pg_cell32_det {p : BitVec 64} {v1 v2 : BitVec 32} {m : Mem 64}
    (h1 : ∃ R1, (cell (t := i32) p v1 ⋆ R1) m) (h2 : ∃ R2, (cell (t := i32) p v2 ⋆ R2) m) :
    v1 = v2 := by
  obtain ⟨R1, hm1⟩ := h1; obtain ⟨R2, hm2⟩ := h2
  have e1 := loadVal_cell (by decide) hm1; have e2 := loadVal_cell (by decide) hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem pg_c0MheapFreeSpec_mono : SpecMono c0MheapFreeSpec := by
  rintro ⟨mh, p, ⟨⟩⟩ m Q1 Q2 _ _ ⟨regs, live, R, hbr⟩ himp
  refine ⟨regs, live, R, ?_⟩
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at hbr ⊢; exact ⟨hbr.1, fun m' hm' => himp _ _ (hbr.2 m' hm')⟩
  · rw [ite_eq_right hp] at hbr ⊢
    rcases hbr with ⟨cap, hl, hm, hk⟩
    exact ⟨cap, hl, hm, fun regs' m' hg hm' => himp _ _ (hk regs' m' hg hm')⟩

private theorem pg_heapReach_to_strictSub {H_sub H : LkHeapMap} {S_all S : BitVec 64 → Prop}
    (hSub : LkHeapStrictSub H_sub H S_all) (hS : ∀ q, HeapReach H S q → HeapReach H S_all q) :
    ∀ {p : BitVec 64}, HeapReach H S p → HeapReach H_sub S p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step h1 hedge ih =>
    rcases hedge with ⟨t, os, sc, ⟨hq0, hns, ⟨ox, hHx, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hc⟩ |
      ⟨es, ⟨hq0, hns, ⟨ox, ac, hHx, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hc⟩
    · exact TwoZoneReach.step ih (Or.inl ⟨t, os, sc,
        ⟨hq0, hns, Or.inl ⟨ox, hSub.2.2.2 _ ox (hS _ h1) hHx, htg, hoth, hpy⟩⟩, hc⟩)
    · cases hP
    · exact TwoZoneReach.step ih (Or.inr ⟨es,
        ⟨hq0, hns, Or.inl ⟨ox, ac, hSub.2.2.2 _ ox (hS _ h1) hHx, htg, hpy⟩⟩, hc⟩)
    · cases hP

private theorem pg_liveExprIn_of_strictSub {H_sub H : LkHeapMap} {S_all : BitVec 64 → Prop}
    {p : BitVec 64} {e : LkExpr} (hSub : LkHeapStrictSub H_sub H S_all)
    (hp : HeapReach H S_all p) (he : LiveExprIn H p e) : LiveExprIn H_sub p e :=
  liveExprIn_mono_on (fun q o hq hHq => ⟨o, hSub.2.2.2 q o hq hHq, rfl, rfl, rfl, rfl⟩)
    (heapClosed_reach H S_all) hp he

private theorem pg_region_split {p : BitVec 64} {n1 n2 n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : n = n1 + n2) (hfit : p.toNat + n ≤ 2 ^ 64) (hm : (region p n ⋆ R) m) :
    (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m := by
  subst hn
  rw [← region_merge_eq (a := p) (n1 := n1) (n2 := n2) (n := n1 + n2) rfl (by omega)] at hm
  fperm hm

private theorem pg_region_merge {p : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : p.toNat + (n1 + n2) ≤ 2 ^ 64)
    (hm : (region p n1 ⋆ region (p + BitVec.ofNat 64 n1) n2 ⋆ R) m) :
    (region p (n1 + n2) ⋆ R) m := by
  rw [← region_merge_eq (a := p) (n1 := n1) (n2 := n2) (n := n1 + n2) rfl (by omega)]
  fperm hm

private theorem pg_tc8Ne {tcRaw : BitVec 64} {tcCap : Nat}
    (h120 : 120 ≤ tcCap) (hfit : tcRaw.toNat + tcCap < 2 ^ 64) : tcRaw + 8#64 ≠ 0#64 := by
  intro h; have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1

private theorem pg_heapReach_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) :
    ∀ {p : BitVec 64}, HeapReach H0 S p → HeapReach H1 S p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step h1 hedge ih =>
    rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o0, hHo, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq⟩ |
      ⟨elems, ⟨hp0, hns, ⟨o0, ac, hHo, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq⟩
    · obtain ⟨o1, hH1, hpy1, htg1, hoth1, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o1, hH1, htg1 ▸ htg, hoth1 ▸ hoth, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP
    · obtain ⟨o1, hH1, hpy1, htg1, _, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hp0, hns, Or.inl ⟨o1, ac, hH1, htg1 ▸ htg, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP

private theorem pg_sub_preserves_mpzOnReach {H H' : LkHeapMap} {S S' : BitVec 64 → Prop}
    (hB : LkHeapMpzBoundWfOnReach H S)
    (hle : LkHeapLeOn (HeapReach H S') H H')
    (hsub : ∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay)
    (hS : ∀ p, S' p → HeapReach H S p) :
    LkHeapMpzBoundWfOnReach H' S' := by
  have hReachBack : ∀ {q : BitVec 64}, HeapReach H' S' q → HeapReach H S' q := by
    intro q hq; induction hq with
    | root hr => exact TwoZoneReach.root hr
    | step _ hedge ih =>
      rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o1, hH1, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq'⟩ |
        ⟨elems, ⟨hp0, hns, ⟨o1, ac, hH1, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq'⟩
      · obtain ⟨o0, hH0, _⟩ := hsub _ _ hH1
        obtain ⟨o1', hH1', hpy', htg', hoth', _⟩ := hle _ o0 ih hH0
        rw [hH1] at hH1'; cases hH1'
        exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
          ⟨hp0, hns, Or.inl ⟨o0, hH0, htg' ▸ htg, hoth' ▸ hoth, hpy'.symm.trans hpy⟩⟩, hq'⟩)
      · cases hP
      · obtain ⟨o0, hH0, _⟩ := hsub _ _ hH1
        obtain ⟨o1', hH1', hpy', htg', _, _⟩ := hle _ o0 ih hH0
        rw [hH1] at hH1'; cases hH1'
        exact TwoZoneReach.step ih (Or.inr ⟨elems,
          ⟨hp0, hns, Or.inl ⟨o0, ac, hH0, htg' ▸ htg, hpy'.symm.trans hpy⟩⟩, hq'⟩)
      · cases hP
  have hLiftS : ∀ {q : BitVec 64}, HeapReach H S' q → HeapReach H S q := by
    intro q hq; induction hq with
    | root hr => exact hS _ hr
    | step _ hedge ih => exact TwoZoneReach.step ih hedge
  refine ⟨fun p o' a s d ls lc ho' hpay => ?_, fun p o' a s d ls lc hp' ho' hpay => ?_⟩
  · obtain ⟨o0, ho0, hpEq⟩ := hsub p o' ho'
    exact hB.1 p o0 a s d ls lc ho0 (hpEq ▸ hpay)
  · obtain ⟨o0, ho0, hpEq⟩ := hsub p o' ho'
    exact hB.2 p o0 a s d ls lc (hLiftS (hReachBack hp')) ho0 (hpEq ▸ hpay)

private theorem pg_dec_in_cleanEx {cfg1 : SfTcMemSafeCfg} {rawBase1 : AllocMap}
    {extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop}
    {F : Mem 64 → Prop} {H0 : LkHeapMap} {R_keep : BitVec 64 → Nat} {x : BitVec 64}
    {m : Mem 64} {Q : Post [i32]}
    (extMono1 : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv1 H0 R0 A0 m0 → extInv1 H1 R0 A0 m0)
    (extFramed1 : ∀ {H R A m0}, extInv1 H R A m0 → LkExtFramed A (Eq m0))
    (hInv : SfTcMemSafeInvAtMemReachCleanEx cfg1 rawBase1 extInv1 H0 (rcAdd1 R_keep x)
      AllocMap.empty F 0 128 m)
    (hQ : ∀ (r : BitVec 32) (H1 : LkHeapMap) (m1 : Mem 64),
      MsStep cfg1.R_env R_keep H0 H1 →
      (∀ err, (∃ Rc, (cell (t := i32) (cfg1.tc + 72#64) err ⋆ Rc) m) →
        ∃ Rc', (cell (t := i32) (cfg1.tc + 72#64) err ⋆ Rc') m1) →
      SfTcMemSafeInvAtMemReachCleanEx cfg1 rawBase1 extInv1 H1 R_keep
        AllocMap.empty F 0 128 m1 → Q (r, ()) m1) :
    lkDecExtCoreSpec (cfg1.rt, x, ()) m Q (fun _ _ _ _ => False) := by
  rcases hInv with ⟨H_sub, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext,
    ngPfx, ngIdx, pfxNm, nodes, hmF, hAF, hFrA, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC,
    hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, hm⟩, hHeq⟩
  let R_base : BitVec 64 → Nat := fun p =>
    (msLocRc dyn cs R_pin ngPfx p + R_ext p) + rcFull cfg1.R_env R_keep p
  have hReq : (fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
        rcFull cfg1.R_env (rcAdd1 R_keep x) p) = rcAdd1 R_base x := by
    funext p; dsimp only [R_base]; unfold rcFull rcAdd1; by_cases hpx : p = x <;> simp [hpx]
    omega
  have hAlg0 : LkAlgHeapInvLe cfg1.M H_real (rcAdd1 R_base x) :=
    hReq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
  have hFr0 := msReachEx_extFramed (cfg := cfg1) (H_real := H_real) (dyn := dyn)
    (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw (extFramed1 hmExt) hcsWf hFrA
  refine lkAlgLe_dec hFr0 hAlg0 (by fperm hm) fun r H1 m1 hle1 hsub1 hAlg1 hm1 => ?_
  have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
  have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_base) :=
    pg_sub_preserves_mpzOnReach hB0 hle1 hsub1 fun p hp =>
      TwoZoneReach.root (by rw [hReq]; exact rcSupp_sub_add1 R_base x p hp)
  let H1_sub := lkHeapReachPart H1 (rcSupp R_base)
  have hSub1 : LkHeapStrictSub H1_sub H1 (rcSupp R_base) := lkHeapReachPart_strictSub hB1
  have hms01 : MsStep cfg1.R_env R_keep H_sub H1_sub := by
    intro q o hq hH0
    have hR : HeapReach H_real (rcSupp R_base) q :=
      heapReach_mono_root (fun r hr => by
        unfold rcSupp at hr ⊢; dsimp only [R_base]; omega) q
        (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) q hq)
    obtain ⟨o1, hH1, hpay, htg, hoth, hcs⟩ := hle1 q o hR (hSub.1 q o hH0)
    exact ⟨o1, hSub1.2.2.2 q o1 (pg_heapReach_mono_on hle1 hR) hH1, hpay, htg, hoth, hcs⟩
  have hleCS : LkHeapLeOn
      (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_base, msLocRc] at hq ⊢; omega)
  have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp cfg1.R_env)) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_base]; unfold rcFull; omega)
  have hLiveEnv : ∀ p, rcSupp cfg1.R_env p → LkLiveObjAtH H_real p := fun p hp =>
    hLive p (by
      unfold rcSupp at hp ⊢; unfold rcFull rcAdd1; by_cases hpx : p = x <;> simp [hpx] <;> omega)
  have hcs1 : SfMemSafeCachesWf H1 R_pin cs :=
    sfMemSafeCachesWf_mono_on hnd (fun p hp => hLive p (by
      unfold rcSupp at hp ⊢; dsimp only [msLocRc] at hp ⊢; omega)) hleCS hcsWf
  have hch1 : LiveLctxChainMemSafe H1 nodes dyn.head :=
    liveLctxChainMemSafe_mono_on hle1 (heapClosed_reach H_real _)
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_base, msLocRc]; unfold rcUnit; rw [ite_eq_left rfl]; omega))
      hch
  have hlp1 : dyn.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H1 dyn.lpP lps ∧
      (dyn.lpP = 1#64 ∨ HeapReach H1 (rcSupp cfg1.R_env) dyn.lpP)) := by
    rcases hlp with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      rw [h1] at hlps ⊢; cases lps with
      | nil => exact rfl
      | cons _ _ => rcases hlps with ⟨_, _, hc, _⟩; exact absurd hc.2.1 (by decide)
    · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv (heapClosed_reach H_real _) hR hlps,
        Or.inr (heapReach_mono_leOn_sub (heapClosed_reach H_real _) hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hng1 : LiveNameIn H1 ngPfx pfxNm :=
    liveNameIn_mono_on hle1 (heapClosed_reach H_real _)
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_base, msLocRc]; unfold rcUnit; rw [ite_eq_left rfl]; omega))
      hng
  have hdLive1 : ∀ y, (∀ q, rcUnitOpt y q ≤ diagRc dyn q) → LkLiveObjAtH H1 y := fun y hy => by
    by_cases hy0 : y = 0#64
    · exact Or.inl hy0
    · exact hAlg1.2.2.2.2.2.2.2 y (by
        have h1 := hy y; unfold rcUnitOpt rcUnit at h1
        rw [ite_eq_right hy0, ite_eq_left rfl] at h1
        unfold rcSupp; dsimp only [R_base, msLocRc, diagRc] at h1 ⊢; omega)
  have hleExt1 : LkHeapLeOn (HeapReach H_real (rcSupp R_ext)) H_real H1 :=
    hle1.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_base]; omega)
  have hInv1 : SfTcMemSafeInvAtMemReachEx cfg1 rawBase1 extInv1 H1_sub R_keep
      AllocMap.empty F 0 128 m1 :=
    ⟨mF, mExt, mEnv, H1, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hmF, hAF, hFrA, extMono1 hleExt1 hmExt, sfEnvCovPinned_mono_on hnd hLiveEnv hleEnv hmEnv,
     hRaw, hSub1, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
     hAlg1.1, hAlg1.2.1, hAlg1.2.2.1, hAlg1.2.2.2.1, hAlg1.2.2.2.2.1, hAlg1.2.2.2.2.2.1,
     hAlg1.2.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.2, hcs1, hfl, herr0,
     hdLive1 dyn.d1 (fun q => by unfold diagRc; omega),
     hdLive1 dyn.d2 (fun q => by unfold diagRc; omega),
     hdLive1 dyn.dn (fun q => by unfold diagRc; omega),
     hlen, hch1, hlp1, hng1, hngIdx, by fperm hm1⟩
  have hmsOut : MsStep cfg1.R_env R_keep H0 (lkHeapMaskTwoZone H1_sub) := by
    rw [hHeq]; exact msStep_mask hms01
  have hErrPres : ∀ err, (∃ Rc, (cell (t := i32) (cfg1.tc + 72#64) err ⋆ Rc) m) →
      ∃ Rc', (cell (t := i32) (cfg1.tc + 72#64) err ⋆ Rc') m1 := by
    intro err ⟨Rc, hRc⟩
    obtain ⟨R2, hR2⟩ : ∃ R2, (cell (t := i32) (cfg1.tc + 72#64) dyn.err ⋆ R2) m :=
      ⟨_, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; framecalc using hm⟩
    have e1 := loadVal_cell (t := i32) (by decide) hRc
    have e2 := loadVal_cell (t := i32) (by decide) hR2
    rw [e1] at e2; have herrEq : err = dyn.err := Option.some.inj e2
    rw [herrEq]
    exact ⟨_, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm1; framecalc using hm1⟩
  exact hQ r (lkHeapMaskTwoZone H1_sub) m1 hmsOut hErrPres ⟨H1_sub, hInv1, rfl⟩

private theorem pg_allocMapUnion_reassoc (P : BitVec 64 → Prop) [DecidablePred P]
    (r a o c : AllocMap) (q : BitVec 64)
    (h1 : r q = none ∨ a q = none) (h2 : r q = none ∨ o q = none) (h3 : o q = none ∨ a q = none)
    (h4 : r q = none ∨ c q = none) (h5 : c q = none ∨ a q = none) (h6 : o q = none ∨ c q = none) :
    allocMapUnion (fun x => if P x then allocMapUnion r a x else none)
      (allocMapUnion (allocMapUnion (fun x => if P x then none else allocMapUnion r a x) o) c) q =
    allocMapUnion r (allocMapUnion (allocMapUnion c o) a) q := by
  unfold allocMapUnion
  by_cases hP : P q <;> cases hr : r q <;> cases ha : a q <;>
    cases ho : o q <;> cases hc : c q <;> simp_all

private theorem pg_destroyFree_p1 {M : Nat}
    {rt pool envP envVer tcSt tcRaw : BitVec 64}
    {tcCap : Nat} {lkenv : LkEnv} {R_env : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap}
    {R_keep : BitVec 64 → Nat} {H0 : LkHeapMap}
    {mEnv0 mPack m : Mem 64} {K : BitVec 32 → Mem 64 → Prop}
    (htc0 : tcRaw ≠ 0#64) (h120 : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, rawOuter p = none ∨ A p = none)
    (hTcNone : rawBase tcRaw = none ∧ rawOuter tcRaw = none ∧ A tcRaw = none)
    (hFixDisjEnv : ∀ (q : BitVec 64),
      (∀ (dyn : SfTcDyn) (ngP ngI : BitVec 64) (m0 : Mem 64),
        msTcFixedMem (sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv
          (fun p => R_env p + rcUnit 1#64 p) htc8 hrt0 henv0 hmGe hRecAr) dyn ngP ngI m0 →
        q ∈ m0) → q ∉ mEnv0)
    (hFrPack : LkExtFramed
      (allocMapUnion (fun q => if q ∈ mEnv0 then none else (allocMapUnion rawBase A) q) rawOuter)
      (Eq mPack))
    (hAnonReach : (∃ ci, lkenv.find? .anonymous = some ci) → HeapReach H0 (rcSupp R_env) 1#64)
    (hInv : let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
      let cfg1 := sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv R_env1
        htc8 hrt0 henv0 hmGe hRecAr
      let rawEnv : AllocMap := fun q => if q ∈ mEnv0 then (allocMapUnion rawBase A) q else none
      let rawNonEnv : AllocMap := fun q => if q ∈ mEnv0 then none else (allocMapUnion rawBase A) q
      let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuter
      let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
      SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
        H0 R_keep AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120)) 0 128 m)
    (hOut : ∀ (errOut : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches) (R_pin' : BitVec 64 → Nat)
        (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName) (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach H0 (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_keep p)))
        H0 (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv0 → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ Eq mPack) m' →
      K errOut m') :
    lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m1 =>
      lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m2 =>
        ∀ (err : BitVec 32),
          (∃ Re, (cell (t := i32) (tcRaw + 72#64) err ⋆ Re) m) → K err m2) m1) m := by
  let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
  let cfg1 := sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv R_env1
    htc8 hrt0 henv0 hmGe hRecAr
  let rawEnv : AllocMap := fun q => if q ∈ mEnv0 then (allocMapUnion rawBase A) q else none
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv0 then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuter
  rcases hInv with ⟨H_sub, ⟨mF, mExt1, mEnv1, H_real, dyn, cs, R_pin, R_ext1, A_ext1',
    ngPfx, ngIdx, pfxNm, nodes, hmF, _, hFrA, ⟨hR0, hA1eq, hmpEq⟩, hmEnv1, hRaw1, hSub,
    hdisjRE, hdisjRC, hdisjEC, _, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    _, _, _, _, _, hlen, hch, _, hng, hngIdx, hm⟩, hHeq⟩
  subst hR0; subst hA1eq; subst mExt1
  cases nodes with
  | cons _ _ => cases hlen
  | nil =>
    have hHead1 : dyn.head = 1#64 := match dyn.head, hch with | _, .nil => rfl
    let A_tot1 := allocMapUnion (allocMapUnion (rawEnv.insert tcRaw tcCap)
      (allocMapUnion A_ext1 cs.bufLive)) AllocMap.empty
    let R_base : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
      rcFull R_env1 R_keep p
    have hru : ∀ x p, rcUnitOpt x p = if x ≠ 0#64 ∧ p = x then 1 else 0 := fun x p => by
      unfold rcUnitOpt rcUnit; by_cases hx : x = 0#64 <;> by_cases hp : p = x <;> simp [hx, hp]
    have hRtotEq : (fun p => (msLocRc dyn cs R_pin ngPfx p + 0) + rcFull R_env1 R_keep p) =
        fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) := by
      funext p; dsimp only [R_base, msLocRc, diagRc]
      rw [hHead1, hru dyn.d1, hru dyn.d2, hru dyn.dn]; omega
    have hAlg0 : LkAlgHeapInvLe M H_real
        (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) :=
      hRtotEq ▸ ⟨hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive⟩
    let dynClr : SfTcDyn := { dyn with err := 0#32, d1 := 0#64, d2 := 0#64, dn := 0#64 }
    have hFrClr : LkExtFramed A_tot1
        (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF) :=
      msReachEx_extFramed (cfg := cfg1) (H_real := H_real) (dyn := dynClr)
        (ngPfx := ngPfx) (ngIdx := ngIdx) hRaw1 hFrPack hcsWf hFrA
    have hDecOpt : ∀ (x : BitVec 64) (H1 : LkHeapMap) (Rx : BitVec 64 → Nat) (m0 : Mem 64)
        (K0 : Mem 64 → Prop),
        LkAlgHeapInvLe M H1 (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty A_tot1 ⋆
          (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m0 →
        (∀ H2 m2, LkHeapLeOn (HeapReach H1 (rcSupp Rx)) H1 H2 →
          (∀ p o', H2 p = some o' → ∃ o0, H1 p = some o0 ∧ o'.pay = o0.pay) →
          LkAlgHeapInvLe M H2 Rx →
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty A_tot1 ⋆
            (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m2 →
          K0 m2) →
        if x ≠ 0#64 then lkCps lkDecExtCoreSpec (rt, x, ()) (fun _ m2 => K0 m2) m0
        else K0 m0 := by
      intro x H1 Rx m0 K0 hA0 hm0 hK0
      by_cases hx0 : x ≠ 0#64
      · rw [ite_eq_left hx0]
        have hEq1 : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = rcAdd1 Rx x := by
          funext p; unfold rcAdd1; by_cases hp : p = x <;> simp [hx0, hp]
        exact lkAlgLe_dec hFrClr (hEq1 ▸ hA0) hm0 fun _ H2 m2 hle hsub hA2 hm2 =>
          hK0 H2 m2 hle hsub hA2 hm2
      · rw [ite_eq_right hx0]
        have hEq0 : (fun p => Rx p + (if x ≠ 0#64 ∧ p = x then 1 else 0)) = Rx := by
          funext p; simp [hx0]
        exact hK0 H1 m0 (LkHeapLeOn.refl _ _) (fun _ o' ho' => ⟨o', ho', rfl⟩) (hEq0 ▸ hA0) hm0
    dsimp only [lkCps, lkTcDestroyExtCoreSpec, lkTcClearErrExtCoreSpec]
    refine ⟨tcSt, rt, dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm
         unfold lkKernelDiagMem
         dsimp only [cfg1, sfV2AdMkCfg] at hm; framecalc using hm,
      fun mC hmC => ?_⟩
    have hmClr : (LkTwoZoneExtInv rt H_real LkPersistMap.empty A_tot1 ⋆
        (msTcFixedMem cfg1 dynClr ngPfx ngIdx ⋆ cs.mem tcSt ⋆ Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) mC := by
      unfold lkKernelDiagMem at hmC
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem
      dsimp only [cfg1, sfV2AdMkCfg, dynClr] at hmC ⊢; fperm hmC
    have hAlg0' : LkAlgHeapInvLe M H_real
        (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) +
          (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) := by
      have hEq : (fun p => R_base p + (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0) +
          (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0) +
          (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0)) =
          (fun p => (R_base p + (if dyn.dn ≠ 0#64 ∧ p = dyn.dn then 1 else 0) +
            (if dyn.d2 ≠ 0#64 ∧ p = dyn.d2 then 1 else 0)) +
            (if dyn.d1 ≠ 0#64 ∧ p = dyn.d1 then 1 else 0)) := by funext p; omega
      exact hEq ▸ hAlg0
    refine hDecOpt dyn.d1 H_real _ mC _ hAlg0' hmClr fun H1 m1 hle1 hsub1 hAlg1 hm1 => ?_
    refine hDecOpt dyn.d2 H1 _ m1 _ hAlg1 hm1 fun H2 m2 hle2 hsub2 hAlg2 hm2 => ?_
    refine hDecOpt dyn.dn H2 _ m2 _ hAlg2 hm2 fun H3 m3 hle3 hsub3 hAlg3 hm3 => ?_
    refine ⟨tcSt, rt, _, by
      unfold msTcFixedMem lkTypeCheckerMem at hm3
      dsimp only [cfg1, sfV2AdMkCfg] at hm3; framecalc using hm3, ?_⟩
    dsimp only [lkLctxDestroySpec]
    refine ⟨1#64, dyn.numIdx, pool, _,
      by unfold msTcFixedMem lkTypeCheckerMem at hm3; rw [hHead1] at hm3
         dsimp only [cfg1, sfV2AdMkCfg, dynClr] at hm3
         framecalc using hm3,
      fun m4 hm4 => ?_⟩
    dsimp only [lkDecCoreSpec, lkDecNonFreeSpec]
    right; rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]
    refine ⟨dyn.lpP, 0#64, _, by framecalc using hm4, fun m5 hm5 => ?_⟩
    have hTc120 : (region tcRaw 120 ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot1 ⋆
         cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m5 := by
      have h0 : (lkTypeCheckerMem tcRaw tcSt 1#64 0#64 pool 1#32 dyn.er 0#64 dyn.recD dyn.maxRecD
          dyn.fl 0#32 dyn.pad 0#64 0#64 0#64 0#64 134217728#64 ⋆
          (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot1 ⋆
           cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
           lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
           cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           Eq mEnv1 ⋆ Eq mPack ⋆ Eq mF)) m5 := by
        unfold lkTypeCheckerMem lkKernelDiagMem at hm5 ⊢; fperm hm5
      exact sep_mono (fun _ hx => sfV2AdBridge_tcMem_to_region120 hx) h0
    have hm5Unp : (region tcRaw 120 ⋆ region (tcRaw + 120#64) (tcCap - 120) ⋆
        (LkTwoZoneExtInv rt H3 LkPersistMap.empty A_tot1 ⋆
         cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv1 ⋆ Eq mPack)) m5 := by
      have h1 := sep_mono (P := Eq mF) (fun _ hx => hx ▸ hmF) (by fperm hTc120)
      fperm h1
    have hm5Mrg := pg_region_merge (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (by omega) hm5Unp
    rw [Nat.add_sub_of_le h120] at hm5Mrg
    have hDisjBAC : ∀ p, (allocMapUnion rawBase A) p = none ∨ cs.bufLive p = none := fun p => by
      by_cases hpm : p ∈ mEnv0
      · rcases hdisjRC p with h1 | h2
        · by_cases hpt : p = tcRaw
          · subst hpt; exact Or.inl (by simp [allocMapUnion, hTcNone.1, hTcNone.2.2])
          · rw [AllocMap.insert_ne _ hpt] at h1
            rw [ite_eq_left hpm] at h1; exact Or.inl h1
        · exact Or.inr h2
      · rcases hdisjEC p with h1 | h2
        · simp only [allocMapUnion_none_iff] at h1
          rw [ite_eq_right hpm] at h1; exact Or.inl h1.1
        · exact Or.inr h2
    have hDisjRC_all : ∀ p, rawBase p = none ∨ cs.bufLive p = none := fun p => by
      rcases hDisjBAC p with h1 | h2
      · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1.1
      · exact Or.inr h2
    have hDisjAC : ∀ p, cs.bufLive p = none ∨ A p = none := fun p => by
      rcases hDisjBAC p with h1 | h2
      · simp only [allocMapUnion_none_iff] at h1; exact Or.inr h1.2
      · exact Or.inl h2
    have hDisjOC : ∀ p, rawOuter p = none ∨ cs.bufLive p = none := fun p => by
      rcases hdisjEC p with h1 | h2
      · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1.2
      · exact Or.inr h2
    have hCsTcNone : cs.bufLive tcRaw = none := by
      rcases hdisjRC tcRaw with h1 | h2
      · rw [AllocMap.insert_self] at h1; cases h1
      · exact h2
    let A_out : AllocMap :=
      allocMapUnion rawBase (allocMapUnion (allocMapUnion cs.bufLive rawOuter) A)
    have hAtot1Eq : A_tot1 = A_out.insert tcRaw tcCap := by
      funext q; dsimp only [A_tot1, A_out]; rw [allocMapUnion_empty_right]
      by_cases hqt : q = tcRaw
      · subst hqt; simp [allocMapUnion, AllocMap.insert]
      · rw [AllocMap.insert_ne _ hqt]
        have hIns : allocMapUnion (rawEnv.insert tcRaw tcCap)
            (allocMapUnion A_ext1 cs.bufLive) q =
            allocMapUnion rawEnv (allocMapUnion A_ext1 cs.bufLive) q := by
          unfold allocMapUnion; rw [AllocMap.insert_ne _ hqt]
        rw [hIns]
        exact pg_allocMapUnion_reassoc (fun x => x ∈ mEnv0) rawBase A rawOuter cs.bufLive q
          (hDisjBA q) (hDisjBE q) (hDisjEA q)
          (hDisjRC_all q) (hDisjAC q) (hDisjOC q)
    have hOutTcNone : A_out tcRaw = none := by
      dsimp only [A_out]; simp [allocMapUnion, hTcNone.1, hTcNone.2.1, hTcNone.2.2, hCsTcNone]
    have hEraseEq : (A_out.insert tcRaw tcCap).erase tcRaw = A_out := by
      funext q; by_cases hq : q = tcRaw
      · subst hq; simp [AllocMap.erase, hOutTcNone]
      · simp [AllocMap.erase, AllocMap.insert, hq]
    have hBAEnvDom : ∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv0 → q ∈ mEnv1 := by
      intro q c hr hqm
      have hqt : q ≠ tcRaw := fun h => by
        subst h; simp [allocMapUnion, hTcNone.1, hTcNone.2.2] at hr
      have hIns : (rawEnv.insert tcRaw tcCap) q = some c := by
        rw [AllocMap.insert_ne _ hqt]; dsimp only [rawEnv]; rw [ite_eq_left hqm]; exact hr
      rcases hRaw1 q c hIns with hfix | hmem
      · exact absurd hqm (hFixDisjEnv q hfix)
      · exact hmem
    have hRawEnvDom : ∀ q c, rawBase q = some c → q ∈ mEnv0 → q ∈ mEnv1 :=
      fun q c hr hqm => hBAEnvDom q c (by simp [allocMapUnion, hr]) hqm
    have hDisjBE' : ∀ p, rawBase p = none ∨ allocMapUnion cs.bufLive rawOuter p = none :=
      fun p => by
      rcases hDisjBE p with h1 | h2; · exact Or.inl h1
      rcases hDisjRC_all p with h1 | h3; · exact Or.inl h1
      exact Or.inr (by simp [allocMapUnion, h3, h2])
    have hDisjEA' : ∀ p, allocMapUnion cs.bufLive rawOuter p = none ∨ A p = none := fun p => by
      rcases hDisjEA p with h1 | h2
      · rcases hDisjAC p with h3 | h2
        · exact Or.inl (by simp [allocMapUnion, h3, h1])
        · exact Or.inr h2
      · exact Or.inr h2
    have hFrFree : LkExtFramed A_out
        (cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ cs.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         Eq mEnv1 ⋆ Eq mPack) := by
      intro q c hqc mx hmx
      dsimp only [A_out] at hqc; unfold allocMapUnion at hqc
      cases hr : rawBase q with
      | some c1 =>
        rw [hr] at hqc; cases hqc
        by_cases hqm : q ∈ mEnv0
        · exact sep_mem_of_left (by fperm hmx : (Eq mEnv1 ⋆ _) mx)
            (fun _ heq => heq ▸ hRawEnvDom q c hr hqm)
        · have hA1 : A_ext1 q = some c := by
            dsimp only [A_ext1, rawNonEnv]; simp [allocMapUnion, hqm, hr]
          exact sep_mem_of_left (by fperm hmx : (Eq mPack ⋆ _) mx) (hFrPack q c hA1)
      | none =>
        simp only [hr] at hqc
        cases hcb : cs.bufLive q with
        | some c1 =>
          simp only [hcb] at hqc; cases hqc
          exact sep_mem_of_left (by fperm hmx : (cs.mem tcSt ⋆ _) mx)
            (sfMemSafeCachesWf_extFramed hcsWf q c hcb)
        | none =>
          simp only [hcb] at hqc
          cases hO : rawOuter q with
          | some c1 =>
            simp only [hO] at hqc; cases hqc
            rcases hDisjEA q with hOn | hAn; · rw [hO] at hOn; cases hOn
            have hA1 : A_ext1 q = some c := by
              dsimp only [A_ext1, rawNonEnv]; simp [allocMapUnion, hr, hAn, hO]
            exact sep_mem_of_left (by fperm hmx : (Eq mPack ⋆ _) mx) (hFrPack q c hA1)
          | none =>
            simp only [hO] at hqc
            by_cases hqm : q ∈ mEnv0
            · exact sep_mem_of_left (by fperm hmx : (Eq mEnv1 ⋆ _) mx)
                (fun _ heq => heq ▸ hBAEnvDom q c (by simp [allocMapUnion, hr, hqc]) hqm)
            · have hA1 : A_ext1 q = some c := by
                dsimp only [A_ext1, rawNonEnv]; simp [allocMapUnion, hqm, hr, hqc]
              exact sep_mem_of_left (by fperm hmx : (Eq mPack ⋆ _) mx) (hFrPack q c hA1)
    rw [hAtot1Eq] at hm5Mrg
    refine lkTwoZoneExt_free_buf htc0 (by omega) (AllocMap.insert_self _ _ _)
      (hEraseEq.symm ▸ hFrFree) (by fperm hm5Mrg) fun m6 hm6 => ?_
    rw [hEraseEq] at hm6
    have hle13 : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H3 := by
      have h1' : LkHeapLeOn (HeapReach H_real (rcSupp R_base)) H_real H1 :=
        hle1.anti (heapReach_mono_root (R1 := rcSupp R_base) fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      have h2' : LkHeapLeOn (HeapReach H1 (rcSupp R_base)) H1 H2 :=
        hle2.anti (heapReach_mono_root (R1 := rcSupp R_base) fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
      exact (h1'.trans (h2'.anti (fun p hp => pg_heapReach_mono_on h1' hp))).trans
        (hle3.anti fun p hp => pg_heapReach_mono_on h2' (pg_heapReach_mono_on h1' hp))
    have hsub13 : ∀ p o', H3 p = some o' → ∃ o0, H_real p = some o0 ∧ o'.pay = o0.pay :=
      fun p o' h3 => let ⟨o2, h2, e2⟩ := hsub3 p o' h3
        let ⟨o1, h1, e1⟩ := hsub2 p o2 h2
        let ⟨o0, h0, e0⟩ := hsub1 p o1 h1
        ⟨o0, h0, e2.trans (e1.trans e0)⟩
    have hB0 := lkHeapStrictSub_to_mpzOnReach hSub hmpzLe
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_base) :=
      pg_sub_preserves_mpzOnReach hB0 hle13 hsub13 fun p hp =>
        TwoZoneReach.root (by
          dsimp only [cfg1, sfV2AdMkCfg]; rw [hRtotEq]
          unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega)
    have hleCS : LkHeapLeOn
        (HeapReach H_real (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H_real H3 :=
      hle13.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_base] at hq ⊢; omega)
    have hleEnv : LkHeapLeOn (HeapReach H_real (rcSupp R_env1)) H_real H3 :=
      hle13.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_base, rcFull]; omega)
    have hLiveEnv : ∀ p, rcSupp R_env1 p → LkLiveObjAtH H_real p := fun p hp =>
      hLive p (by
        dsimp only [cfg1, sfV2AdMkCfg]; rw [hRtotEq]
        unfold rcSupp at hp ⊢; dsimp only [R_base, rcFull] at hp ⊢; omega)
    have hcs3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd (fun p hp => hLive p (by
        unfold rcSupp at hp ⊢; dsimp only [msLocRc] at hp ⊢; omega)) hleCS hcsWf
    have hng3 : LiveNameIn H3 ngPfx pfxNm :=
      liveNameIn_mono_on hle13 (heapClosed_reach H_real _)
        (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_base]; unfold rcUnit; rw [ite_eq_left rfl]; omega))
        hng
    have hleH0 : LkHeapLeOn
        (HeapReach H0 (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_keep p)))
        H0 (lkHeapMaskTwoZone H3) := by
      intro p o hp ho
      rw [hHeq] at hp ho
      have hRealM : lkHeapMaskTwoZone H_real p = some o := by
        unfold lkHeapMaskTwoZone at ho ⊢
        cases hsp : H_sub p with
        | none => rw [hsp] at ho; cases ho
        | some o0 => rw [hsp] at ho; rw [hSub.1 p o0 hsp]; exact ho
      have hReachR : HeapReach H_real (rcSupp R_base) p :=
        heapReach_mono_root (R1 := rcSupp (fun q => R_env q + rcUnit 1#64 q + R_keep q))
          (fun q hq => by
            unfold rcSupp at hq ⊢; simp only [R_base, rcFull, R_env1] at hq ⊢; omega) p
          (heapReach_mono_le_sub (lkHeapStrictSub_le hSub) p (heapReach_mask_iff.mp hp))
      exact lkHeapLeOn_mask hle13 p o hReachR hRealM
    have hmEnv3_1 : lkEnvLiveMemVerCov H3 R_env1 envP envVer lkenv mEnv1 :=
      lkEnvLiveMemVerCov_mono_on hnd hLiveEnv hleEnv hmEnv1.1
    have hmEnv3 : lkEnvLiveMemVerCov H3 R_env envP envVer lkenv mEnv1 := by
      rcases hmEnv3_1 with ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        h2, h3, h4, h5, hOcc, hCompl, hmE⟩, hUp, hPow⟩
      refine ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
        h2, h3, h4, h5, fun ent hent hst => ?_, hCompl, hmE⟩, hUp, hPow⟩
      obtain ⟨rN, rC, rest⟩ := hOcc ent hent hst
      have hDrop1 : ∀ {p : BitVec 64}, p ≠ 1#64 →
          HeapReach H3 (rcSupp R_env1) p → HeapReach H3 (rcSupp R_env) p := by
        intro p hp1 hr; induction hr with
        | root hr0 =>
          apply TwoZoneReach.root; unfold rcSupp at hr0 ⊢; dsimp only [R_env1] at hr0
          unfold rcUnit at hr0; rw [ite_eq_right hp1] at hr0; omega
        | @step a _ h1 hedge ih =>
          have hne1 : a ≠ 1#64 := fun h => by
            subst h; rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
              exact absurd hns (by decide)
          exact TwoZoneReach.step (ih hne1) hedge
      have hRN' : HeapReach H3 (rcSupp R_env) ent.name := by
        obtain ⟨nm, ci, hnm, _, _, _, hfind⟩ := rest
        cases nm with
        | anonymous =>
          have hEq1 : ent.name = 1#64 := hnm
          rw [hEq1]
          have hR0 := hAnonReach ⟨ci, hfind⟩
          exact heapReach_mask_iff.mp (pg_heapReach_mono_on
            (hleH0.anti (heapReach_mono_root fun q hq => by
              unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hR0)
        | str _ _ =>
          rcases hnm with ⟨_, _, hc, _, _⟩
          exact hDrop1 (fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)) rN
        | num _ _ =>
          rcases hnm with ⟨_, _, hc, _, _⟩
          exact hDrop1 (fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)) rN
      have hCiNe1 : ent.cinfo ≠ 1#64 := by
        obtain ⟨_, ci, _, _, hci, _, _⟩ := rest
        cases ci <;> rcases hci with ⟨_, hc, _⟩ <;>
          exact fun h => by rw [h] at hc; exact absurd hc.2.1 (by decide)
      exact ⟨hRN', hDrop1 hCiNe1 rC, rest⟩
    -- `R_base` uses `R_env1 = R_env + rcUnit 1#64`; dropping `rcUnit 1#64` preserves invariants.
    let R_out : BitVec 64 → Nat := fun p =>
      (rcUnit 1#64 p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull R_env R_keep p
    have hRsuppEq : ∀ p, rcSupp R_out p ↔ rcSupp R_base p := fun p => by
      unfold rcSupp; dsimp only [R_out, R_base, rcFull, R_env1]; omega
    have hAlgOut : LkAlgHeapInvLe M H3 R_out := by
      rcases hAlg3 with ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, hrcA⟩, a8⟩
      refine ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, fun p o ho => ?_⟩,
        fun p hp => a8 p ((hRsuppEq p).mp hp)⟩
      have hp1 : p ≠ 1#64 := fun h => by subst h; exact absurd (a1 _ o ho).2 (by decide)
      have hReq : R_out p = R_base p := by
        dsimp only [R_out, R_base, rcFull, R_env1, rcUnit]; rw [ite_eq_right hp1]; omega
      rw [hReq]; exact hrcA p o ho
    have hBOut : LkHeapMpzBoundWfOnReach H3 (rcSupp R_out) :=
      ⟨hB3.1, fun p o a s d ls lc hp =>
        hB3.2 p o a s d ls lc (heapReach_mono_root (fun q hq => (hRsuppEq q).mp hq) p hp)⟩
    intro err herr
    have hErrEq : err = dyn.err := pg_cell32_det herr
      ⟨_, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm; fperm hm⟩
    subst hErrEq
    exact hOut dyn.err H3 cs R_pin ngPfx ngIdx pfxNm mEnv1 m6 hleH0 hAlgOut hBOut hcs3 hng3 hngIdx
      hmEnv3 hBAEnvDom hDisjBE' hDisjEA' (by fperm hm6)


private theorem pg_propAndDec {M : Nat}
    {rt pool envP envVer tcSt wctx expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {H : LkHeapMap}
    {mEnv mPack : Mem 64} {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hmPack : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
      uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) mPack)
    (hFrPack : LkExtFramed
      (allocMapUnion (fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q) rawOuter)
      (Eq mPack))
    (hOut : ∀ (prfOk werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' →
      Q (prfOk, ()) m') :
    ∀ (okRet errIn : BitVec 32) (HX : LkHeapMap) (csX : SfTcCaches)
      (R_pinX : BitVec 64 → Nat) (ngPfxX ngIdxX : BitVec 64) (pfxNmX : LkName)
      (mEnvX mX : Mem 64),
      let R_tcX : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc csX p + R_pinX p + rcUnit ngPfxX p
      let R_baseX : BitVec 64 → Nat := fun p => R_tcX p + rcFull R_env R_keep p
      let A_extX : AllocMap := allocMapUnion csX.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone HX) →
      LkAlgHeapInvLe M HX (rcAdd1 R_baseX expTy) →
      LkHeapMpzBoundWfOnReach HX (rcSupp (rcAdd1 R_baseX expTy)) →
      SfMemSafeCachesWf HX R_pinX csX →
      LiveNameIn HX ngPfxX pfxNmX → ngIdxX.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov HX R_env envP envVer lkenv mEnvX →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      (∀ p, rawBase p = none ∨ A_extX p = none) →
      (∀ p, A_extX p = none ∨ A p = none) →
      (okRet ≠ 0#32 → errIn ≠ 15#32) →
      (LkTwoZoneExtInv rt HX LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_extX A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnvX ⋆ Eq mPack) mX →
      sfPropOomToWctx wctx errIn mX fun mY =>
        lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ mZ => Q (okRet, ()) mZ) mY := by
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuter
  have hFrAtotX : ∀ {HX : LkHeapMap} {csX : SfTcCaches} {R_pinX : BitVec 64 → Nat}
      {ngPfxX ngIdxX : BitVec 64} {mEnvX mPackX : Mem 64},
      SfMemSafeCachesWf HX R_pinX csX →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      (∀ q, q ∈ mPack → q ∈ mPackX) →
      (∀ p, rawBase p = none ∨ allocMapUnion csX.bufLive rawOuter p = none) →
      (∀ p, allocMapUnion csX.bufLive rawOuter p = none ∨ A p = none) →
      LkExtFramed (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A))
        (cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
         lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
         cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnvX ⋆ Eq mPackX) := by
    intro HX csX R_pinX ngPfxX ngIdxX mEnvX mPackX hCsX hDomE hDomP _ hDEAX q c hqc mx hmx
    unfold allocMapUnion at hqc
    cases hr : rawBase q with
    | some c1 =>
      rw [hr] at hqc; cases hqc
      by_cases hqm : q ∈ mEnv
      · exact sep_mem_of_left (by fperm hmx : (Eq mEnvX ⋆ _) mx)
          (fun _ hx => hx ▸ hDomE q c (by simp [allocMapUnion, hr]) hqm)
      · exact sep_mem_of_left (by fperm hmx : (Eq mPackX ⋆ _) mx)
          (fun _ hx => hx ▸ hDomP q (hFrPack q c (by simp [allocMapUnion, hqm, hr]) mPack rfl))
    | none =>
      rw [hr] at hqc; dsimp only at hqc
      cases hcb : csX.bufLive q with
      | some c1 =>
        rw [hcb] at hqc; cases hqc
        exact sep_mem_of_left (by fperm hmx : (csX.mem tcSt ⋆ _) mx)
          (sfMemSafeCachesWf_extFramed hCsX q c hcb)
      | none =>
        rw [hcb] at hqc
        cases hO : rawOuter q with
        | some c1 =>
          rw [hO] at hqc; cases hqc
          have hAn : A q = none := by
            rcases hDEAX q with h1 | h2
            · simp [allocMapUnion, hcb, hO] at h1
            · exact h2
          exact sep_mem_of_left (by fperm hmx : (Eq mPackX ⋆ _) mx)
            (fun _ hx => hx ▸ hDomP q (hFrPack q c (by
              simp [allocMapUnion, hr, hAn, hO]) mPack rfl))
        | none =>
          rw [hO] at hqc
          by_cases hqm : q ∈ mEnv
          · exact sep_mem_of_left (by fperm hmx : (Eq mEnvX ⋆ _) mx)
              (fun _ hx => hx ▸ hDomE q c (by simp [allocMapUnion, hr, hqc]) hqm)
          · exact sep_mem_of_left (by fperm hmx : (Eq mPackX ⋆ _) mx)
              (fun _ hx => hx ▸ hDomP q (hFrPack q c (by
                simp [allocMapUnion, hqm, hr, hqc]) mPack rfl))
  intro okRet errIn HX csX R_pinX ngPfxX ngIdxX pfxNmX mEnvX mX
  dsimp only
  intro hleX hAlgX hBX hCsX hNgX hNgIdxX hmEnvX hDomEX hDBEX hDEAX hokErr hmX
  have hRunDec : ∀ (werr0 : BitVec 32) (mPackW mY : Mem 64),
      (okRet ≠ 0#32 → werr0 = 0#32) →
      (∀ q, q ∈ mPack → q ∈ mPackW) →
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr0
        uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) mPackW →
      (LkTwoZoneExtInv rt HX LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnvX ⋆ Eq mPackW) mY →
      lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ mZ => Q (okRet, ()) mZ) mY := by
    intro werr0 mPackW mY hokw hDomPW hmPackW hmY
    let R_tcX : BitVec 64 → Nat := fun p =>
      rcUnit 1#64 p + sfTcCachesMapRc csX p + R_pinX p + rcUnit ngPfxX p
    let R_baseX : BitVec 64 → Nat := fun p => R_tcX p + rcFull R_env R_keep p
    refine lkAlgLe_dec (hFrAtotX hCsX hDomEX hDomPW hDBEX hDEAX) hAlgX (by fperm hmY)
      fun _ H1 mZ hle1 hsub1 hAlg1 hmZ => ?_
    have hB1 : LkHeapMpzBoundWfOnReach H1 (rcSupp R_baseX) :=
      pg_sub_preserves_mpzOnReach hBX hle1 hsub1 fun p hp =>
        TwoZoneReach.root (rcSupp_sub_add1 R_baseX expTy p hp)
    have hleEnv : LkHeapLeOn (HeapReach HX (rcSupp R_env)) HX H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_baseX, rcFull]; omega)
    have hLiveEnv : ∀ p, rcSupp R_env p → LkLiveObjAtH HX p := fun p hp =>
      hAlgX.2.2.2.2.2.2.2 p (by
        unfold rcSupp at hp ⊢; unfold rcAdd1; dsimp only [R_baseX, rcFull]; omega)
    have hleCS : LkHeapLeOn
        (HeapReach HX (rcSupp (fun p => sfTcCachesMapRc csX p + R_pinX p))) HX H1 :=
      hle1.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_baseX, R_tcX] at hq ⊢; omega)
    have hcs1 : SfMemSafeCachesWf H1 R_pinX csX :=
      sfMemSafeCachesWf_mono_on hAlgX.2.1 (fun p hp => hAlgX.2.2.2.2.2.2.2 p (by
        unfold rcSupp at hp ⊢; unfold rcAdd1; dsimp only [R_baseX, R_tcX] at hp ⊢; omega))
        hleCS hCsX
    have hng1 : LiveNameIn H1 ngPfxX pfxNmX :=
      liveNameIn_mono_on hle1 (heapClosed_reach HX _)
        (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_baseX, R_tcX]; unfold rcUnit
          rw [ite_eq_left rfl]; omega)) hNgX
    have hleTot : LkHeapLeOn
        (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H1) :=
      hleX.trans ((lkHeapLeOn_mask hle1).anti fun q hq =>
        heapReach_mask_iff.mp (heapReach_mono_root (R1 := rcSupp (fun p => R_env p + R_keep p))
          (fun r hr => by
            unfold rcSupp at hr ⊢; dsimp only at hr; dsimp only [R_baseX]; unfold rcFull; omega) q
          (pg_heapReach_mono_on hleX hq)))
    have hmZOut := sep_mono (P := Eq mPackW) (fun _ hx => hx ▸ hmPackW) (by fperm hmZ)
    exact hOut okRet werr0 H1 csX R_pinX ngPfxX ngIdxX pfxNmX mEnvX mZ
      hleTot hAlg1 hB1 hcs1 hng1 hNgIdxX
      (lkEnvLiveMemVerCov_mono_on hAlgX.2.1 hLiveEnv hleEnv hmEnvX)
      hDomEX
      hDBEX hDEAX hokw (by fperm hmZOut)
  dsimp only [sfPropOomToWctx]
  by_cases he15 : errIn = 15#32
  · rw [ite_eq_left he15]
    obtain ⟨mC, mPO, huPO, hdPO, hmC, hmPO⟩ := sep_iff.mp (by
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at hmPack; fperm hmPack :
      (cell (t := i32) (wctx + 64#64) 0#32 ⋆ _) mPack)
    have hmXUnp : (cell (t := i32) (wctx + 64#64) 0#32 ⋆
        (Eq mPO ⋆ LkTwoZoneExtInv rt HX LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnvX)) mX := by
      have h0 := sep_mono (P := Eq mPack)
        (fun _ hx => hx ▸ sep_iff.mpr ⟨mC, mPO, huPO, hdPO, hmC, rfl⟩) (by fperm hmX)
      fperm h0
    refine ⟨0#32, _, hmXUnp, fun mY hmY => ?_⟩
    obtain ⟨mPackW, mRY, huPW, hdPW, hmPackW0, hmRY⟩ := sep_iff.mp (by fperm hmY :
      ((cell (t := i32) (wctx + 64#64) 1#32 ⋆ Eq mPO) ⋆ _) mY)
    obtain ⟨mC1, mPO1, huC1, hdC1, hmC1, hEqPO⟩ := sep_iff.mp hmPackW0; subst hEqPO
    have hDomPW : ∀ q, q ∈ mPack → q ∈ mPackW := fun q hq => by
      rw [← huPO, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hq
      rw [← huC1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
      rcases hq with h1 | h2
      · exact Or.inl (pg_bytes_same_dom (by simp) hmC hmC1 q h1)
      · exact Or.inr h2
    have hmPackW : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
        fuel0 1#32 uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) mPackW := by
      unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem
      have ht := sep_iff.mpr ⟨mC1, mPO, huC1, hdC1, hmC1, hmPO⟩; fperm ht
    have hmY' : (LkTwoZoneExtInv rt HX LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion csX.bufLive rawOuter) A)) ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnvX ⋆ Eq mPackW) mY := by
      have ht := sep_iff.mpr ⟨mPackW, mRY, huPW, hdPW, rfl, hmRY⟩; fperm ht
    exact hRunDec 1#32 mPackW mY (fun h => absurd he15 (hokErr h)) hDomPW hmPackW hmY'
  · rw [ite_eq_right he15]
    exact hRunDec 0#32 mPack mX (fun _ => rfl) (fun _ h => h) hmPack hmX

private theorem pg_pass1_check_deq
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M tcCap : Nat} {rt pool envP envVer tcSt tcRaw wctx proofE expTy : BitVec 64}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap} {tcCs : SfTcCaches} {ngPfx : BitVec 64}
    {H H_sub0 : LkHeapMap} {proofExpr expE : LkExpr}
    {mEnv mPack m3 : Mem 64} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (htc0 : tcRaw ≠ 0#64) (h120le : 120 ≤ tcCap) (hfitTc : tcRaw.toNat + tcCap < 2 ^ 64)
    (htc8 : tcRaw + 8#64 ≠ 0#64) (hrt0 : rt ≠ 0#64) (henv0 : envP ≠ 0#64)
    (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBO : ∀ p, rawBase p = none ∨ rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjOA : ∀ p, rawOuter p = none ∨ A p = none)
    (hTcParts : rawBase tcRaw = none ∧ rawOuter tcRaw = none ∧ A tcRaw = none)
    (hFixDisjEnv : ∀ (q : BitVec 64),
      (∀ (dyn : SfTcDyn) (ngP ngI : BitVec 64) (m0 : Mem 64),
        msTcFixedMem (sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv
          (fun p => R_env p + rcUnit 1#64 p) htc8 hrt0 henv0 hmGe hRecAr) dyn ngP ngI m0 →
        q ∈ m0) → q ∉ mEnv)
    (hFrPack : LkExtFramed
      (allocMapUnion (fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q) rawOuter)
      (Eq mPack))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hExp : LiveExprIn H expTy expE)
    (hSub0 : let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
      let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
      let dyn0 : SfTcDyn :=
        { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
          maxRecD := 64#64, fl := 128#64, err := 0#32, pad := 0#32,
          d1 := 0#64, d2 := 0#64, dn := 0#64 }
      LkHeapStrictSub H_sub0 H (rcSupp (fun p =>
        (msLocRc dyn0 tcCs R_pin ngPfx p + 0) + rcFull R_env1 R_p1 p)))
    (hInv0 : let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
      let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
      let cfg1 := sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv R_env1
        htc8 hrt0 henv0 hmGe hRecAr
      let rawEnv : AllocMap := fun q => if q ∈ mEnv then (allocMapUnion rawBase A) q else none
      let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
      let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuter
      let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
        fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
      SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
        (lkHeapMaskTwoZone H_sub0) R_p1 AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120))
        0 128 m3)
    (hPropAndDec : ∀ (okRet errIn : BitVec 32) (HX : LkHeapMap) (csX : SfTcCaches)
        (R_pinX : BitVec 64 → Nat) (ngPfxX ngIdxX : BitVec 64) (pfxNmX : LkName)
        (mEnvX mX : Mem 64),
      let R_tcX : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc csX p + R_pinX p + rcUnit ngPfxX p
      let R_baseX : BitVec 64 → Nat := fun p => R_tcX p + rcFull R_env R_keep p
      let A_extX : AllocMap := allocMapUnion csX.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone HX) →
      LkAlgHeapInvLe M HX (rcAdd1 R_baseX expTy) →
      LkHeapMpzBoundWfOnReach HX (rcSupp (rcAdd1 R_baseX expTy)) →
      SfMemSafeCachesWf HX R_pinX csX →
      LiveNameIn HX ngPfxX pfxNmX → ngIdxX.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov HX R_env envP envVer lkenv mEnvX →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnvX) →
      (∀ p, rawBase p = none ∨ A_extX p = none) →
      (∀ p, A_extX p = none ∨ A p = none) →
      (okRet ≠ 0#32 → errIn ≠ 15#32) →
      (LkTwoZoneExtInv rt HX LkPersistMap.empty (allocMapUnion rawBase (allocMapUnion A_extX A)) ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfxX ngIdxX ⋆ csX.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnvX ⋆ Eq mPack) mX →
      sfPropOomToWctx wctx errIn mX fun mY =>
        lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ mZ => Q (okRet, ()) mZ) mY) :
    lkCps (semL2 Γ₀ "lk_tc_check" t3 t1) (tcRaw, proofE, 1#64, ()) (fun (infTy, ()) m4 =>
      ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
        (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m4 ∧
        if infTy = 0#64 ∨ chkErr ≠ 0#32 then
          let kFail (m5b : Mem 64) : Prop :=
            lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m6 =>
            lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m7 =>
              sfPropOomToWctx wctx chkErr m7 fun m8 =>
                lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8) m6) m5b
          if infTy ≠ 0#64 then
            lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m5b => kFail m5b) m4
          else kFail m4
        else lkCps (semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32]) (tcRaw, infTy, expTy, ())
          (fun (deq, ()) m5 =>
            ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
              (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m5 ∧
              lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m6 =>
              lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m7 =>
              lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m8 =>
                if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                  sfPropOomToWctx wctx deqErr m8 fun m9 =>
                    lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m10 => Q (0#32, ()) m10) m9
                else lkCps lkDecExtCoreSpec (rt, expTy, ())
                  (fun _ m10 => Q (1#32, ()) m10) m8) m7) m6) m5) m4) m3 := by
  let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
  let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
  let cfg1 := sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv R_env1
    htc8 hrt0 henv0 hmGe hRecAr
  let rawEnv : AllocMap := fun q => if q ∈ mEnv then (allocMapUnion rawBase A) q else none
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuter
  let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
  let dyn0 : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
      maxRecD := 64#64, fl := 128#64, err := 0#32, pad := 0#32,
      d1 := 0#64, d2 := 0#64, dn := 0#64 }
  let R_tot1 : BitVec 64 → Nat :=
    fun p => (msLocRc dyn0 tcCs R_pin ngPfx p + 0) + rcFull R_env1 R_p1 p
  have hPlain7 := sfMpzBoundLe_budgetApi_plain_7entries_rawExt api cfg1 (rawEnv.insert tcRaw tcCap)
    extInv1 (fun _ h => h) (fun ⟨_, hA, hmp⟩ => hA ▸ hmp ▸ hFrPack) Ψ rfl hΓ₀ hB
  have hSubTot : ∀ {S : BitVec 64 → Prop}, (∀ q, S q → rcSupp R_tot1 q) →
      ∀ q, HeapReach H S q → HeapReach H (rcSupp R_tot1) q :=
    fun hS q hq => heapReach_mono_root hS q hq
  have hR_envKeep_to_tot1 : ∀ q, rcSupp (fun p => R_env p + R_keep p) q → rcSupp R_tot1 q := by
    intro q hq; unfold rcSupp at hq ⊢; dsimp only at hq
    simp only [R_tot1, R_p1, R_env1, rcFull, rcAdd1]; omega
  have hR_envKeep_to_p1 : ∀ q, rcSupp (fun p => R_env p + R_keep p) q →
      rcSupp (rcFull R_env1 R_p1) q := by
    intro q hq; unfold rcSupp at hq ⊢; dsimp only at hq
    simp only [R_p1, R_env1, rcFull, rcAdd1]; omega
  have hPrfSub : LiveExprIn (lkHeapMaskTwoZone H_sub0) proofE proofExpr :=
    liveExprIn_mask_iff.mpr (pg_liveExprIn_of_strictSub hSub0
      (hSubTot hR_envKeep_to_tot1 _ hRPrf) hPrf)
  have hRPrfSub : RcReachMs R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) proofE :=
    heapReach_mask_iff.mpr (pg_heapReach_to_strictSub hSub0
      (hSubTot (S := rcSupp (rcFull R_env1 R_p1)) fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only [R_tot1]; omega)
      (heapReach_mono_root hR_envKeep_to_p1 _ hRPrf))
  have hExpSub : LiveExprIn (lkHeapMaskTwoZone H_sub0) expTy expE :=
    liveExprIn_mask_iff.mpr (pg_liveExprIn_of_strictSub hSub0
      (TwoZoneReach.root (by
        unfold rcSupp; dsimp only [R_tot1, R_p1]; unfold rcFull rcAdd1
        rw [ite_eq_left rfl]; omega)) hExp)
  have hRExpSub : RcReachMs R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) expTy :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_p1]; unfold rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
  have hLpNil : LiveLpsIn (lkHeapMaskTwoZone H_sub0) 1#64 [] := rfl
  have hRLpNil : HeapReach (lkHeapMaskTwoZone H_sub0) (rcSupp R_env1) 1#64 :=
    TwoZoneReach.root (by unfold rcSupp; dsimp only [R_env1, rcUnit]; rw [ite_eq_left rfl]; omega)
  have hMsToH : ∀ {H_mid H_fin : LkHeapMap} {R_mid : BitVec 64 → Nat},
      MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H_mid →
      (∀ q, R_keep q ≤ R_mid q) →
      LkHeapLeOn (HeapReach H_mid (rcSupp (fun p => R_env p + rcUnit 1#64 p + R_mid p)))
        H_mid (lkHeapMaskTwoZone H_fin) →
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H_fin) := by
    intro H_mid H_fin R_mid hms hRle hleFin p o hp ho
    have hpH : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) p := heapReach_mask_iff.mp hp
    have hR0 : HeapReach H (rcSupp R_tot1) p := hSubTot hR_envKeep_to_tot1 p hpH
    have hMaskP : lkHeapMaskTwoZone H_sub0 p = some o := by
      unfold lkHeapMaskTwoZone at ho ⊢
      cases hHp : H p with
      | none => rw [hHp] at ho; cases ho
      | some o0 => rw [hHp] at ho; rw [hSub0.2.2.2 p o0 hR0 hHp]; exact ho
    have hReachMask : HeapReach (lkHeapMaskTwoZone H_sub0)
        (rcSupp (rcFull R_env1 R_p1)) p :=
      heapReach_mask_iff.mpr (pg_heapReach_to_strictSub hSub0
        (hSubTot (S := rcSupp (rcFull R_env1 R_p1)) fun q hq => by
          unfold rcSupp at hq ⊢; dsimp only [R_tot1]; omega)
        (heapReach_mono_root hR_envKeep_to_p1 p hpH))
    obtain ⟨o1, ho1, hp1, ht1, hot1, hcs1⟩ := hms p o hReachMask hMaskP
    have hReachMid : HeapReach H_mid (rcSupp (fun q => R_env q + rcUnit 1#64 q + R_mid q)) p :=
      pg_heapReach_mono_on (fun q oq hq hoq => hms q oq
        (heapReach_mono_root (R1 := rcSupp (fun x => R_env x + rcUnit 1#64 x + R_keep x))
          (fun x hx => by
            unfold rcSupp at hx ⊢; dsimp only at hx
            simp only [R_env1, R_p1, rcFull, rcAdd1]; omega) q hq)
        hoq)
        (heapReach_mask_iff.mpr (pg_heapReach_to_strictSub hSub0
          (hSubTot (S := rcSupp (fun x => R_env x + rcUnit 1#64 x + R_keep x)) fun q hq => by
            unfold rcSupp at hq ⊢; dsimp only at hq
            simp only [R_tot1, R_env1, R_p1, rcFull, rcAdd1]; omega)
          (heapReach_mono_root (R1 := rcSupp (fun x => R_env x + R_keep x))
            (fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega) p hpH)))
      |> heapReach_mono_root (R1 := rcSupp (fun q => R_env q + rcUnit 1#64 q + R_keep q))
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; have := hRle q; omega) p
    obtain ⟨o2, ho2, hp2, ht2, hot2, hcs2⟩ := hleFin p o1 hReachMid ho1
    exact ⟨o2, ho2, hp2.trans hp1, ht2.trans ht1, hot2.trans hot1, hcs2.trans hcs1⟩
  have hMsTrans : ∀ {H_a H_b H_c : LkHeapMap} {R_b : BitVec 64 → Nat},
      MsStep R_env1 R_p1 H_a H_b → MsStep R_env1 R_b H_b H_c →
      (∀ q, R_p1 q ≤ R_b q) → MsStep R_env1 R_p1 H_a H_c := fun h1 h2 hle =>
    h1.trans (h2.anti fun q hq =>
      heapReach_mono_root (R1 := rcSupp (rcFull R_env1 R_p1))
        (fun x hx => by unfold rcSupp at hx ⊢; unfold rcFull at hx ⊢; have := hle x; omega) q
        (pg_heapReach_mono_on h1 hq))
  have hAnonR0 : (∃ ci, lkenv.find? .anonymous = some ci) →
      HeapReach (lkHeapMaskTwoZone H_sub0) (rcSupp R_env) 1#64 := by
    rintro ⟨ci, hfind⟩
    rcases hmEnv.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hOcc, hCompl, _⟩
    obtain ⟨ent, hent, hst, hnm, _, _⟩ := hCompl .anonymous ci hfind
    have hEq1 : ent.name = 1#64 := hnm
    have hR := (hOcc ent hent hst).1; rw [hEq1] at hR
    exact heapReach_mask_iff.mpr (pg_heapReach_to_strictSub hSub0
      (hSubTot (S := rcSupp R_env) fun q hq => by
        unfold rcSupp at hq ⊢; simp only [R_tot1, R_env1, R_p1, rcFull, rcAdd1]; omega) hR)
  have hAnonStep : ∀ {H_f : LkHeapMap},
      MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H_f →
      (∃ ci, lkenv.find? .anonymous = some ci) → HeapReach H_f (rcSupp R_env) 1#64 :=
    fun hms hci => pg_heapReach_mono_on
      (hms.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; simp only [R_env1, R_p1, rcFull, rcAdd1]; omega))
      (hAnonR0 hci)
  refine hPlain7.1 (Nat.le_refl _) hInv0 hPrfSub hRPrfSub hLpNil hRLpNil
    fun infTy H1 m4 hms01 hInv1 hInfLive => ?_
  have hChkErrCell : ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
      (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m4 := by
    rcases hInv1 with ⟨_, ⟨_, _, _, _, dyn1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm4⟩, _⟩
    exact ⟨dyn1.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm4; fperm hm4⟩
  obtain ⟨chkErr, Rc5, hmChkErr⟩ := hChkErrCell
  refine ⟨chkErr, Rc5, hmChkErr, ?_⟩
  by_cases hcf : infTy = 0#64 ∨ chkErr ≠ 0#32
  · rw [ite_eq_left hcf]
    let kFail (H_f : LkHeapMap) (m_f : Mem 64)
        (hms_f : MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H_f)
        (hInv_f : SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
          H_f R_p1 AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120)) 0 128 m_f)
        (hErrF : ∃ Rc, (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc) m_f) :
        lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m6 =>
          lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m7 =>
            sfPropOomToWctx wctx chkErr m7 fun m8 =>
              lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8) m6) m_f :=
      lkCps_mono lkTcDestroyExtCoreSpec_mono
        (pg_destroyFree_p1 htc0 h120le hfitTc htc8 hrt0 henv0 hmGe hRecAr
          hDisjBO hDisjBA hDisjOA hTcParts
          hFixDisjEnv hFrPack (hAnonStep hms_f) hInv_f
          fun errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m' hle' hAlg' hB' hCs' hNg' hNgIdx'
              hmEnv' hDomE' hDBE' hDEA' hm' => by
            have hReq' : (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                  rcUnit ngPfx' p) p + rcFull R_env R_p1 p) =
                rcAdd1 (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                  rcUnit ngPfx' p) p + rcFull R_env R_keep p) expTy := by
              funext p; simp only [R_p1, rcFull, rcAdd1]; omega
            rw [hReq'] at hAlg' hB'
            exact hPropAndDec 0#32 errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m'
              (hMsToH hms_f (fun q => by dsimp only [R_p1, rcAdd1]; omega) hle')
              hAlg' hB' hCs' hNg' hNgIdx' hmEnv' hDomE' hDBE' hDEA'
              (fun h => absurd rfl h) hm')
        fun () m6 h6 => lkCps_mono pg_c0MheapFreeSpec_mono h6 fun () m7 h7 => h7 chkErr hErrF
    by_cases hinf0 : infTy ≠ 0#64
    · rw [ite_eq_left hinf0]
      rw [ite_eq_right hinf0] at hInv1
      refine pg_dec_in_cleanEx (fun _ h => h) (fun ⟨_, hA, hmp⟩ => hA ▸ hmp ▸ hFrPack) hInv1
        fun _ H1b m4b hms1b hErrP hInv1b =>
          kFail H1b m4b (hMsTrans hms01 hms1b (fun _ => Nat.le_refl _)) hInv1b
            (hErrP chkErr ⟨Rc5, hmChkErr⟩)
    · rw [ite_eq_right hinf0]
      have hinfEq0 : infTy = 0#64 := Classical.not_not.mp hinf0
      rw [ite_eq_left hinfEq0] at hInv1
      exact kFail H1 m4 hms01 hInv1 ⟨Rc5, hmChkErr⟩
  · rw [ite_eq_right hcf]
    have hinfNe0 : infTy ≠ 0#64 := fun h => hcf (Or.inl h)
    rw [ite_eq_right hinfNe0] at hInv1
    obtain ⟨infE, hInfE⟩ := hInfLive hinfNe0
    have hRInf1 : RcReachMs R_env1 (rcAdd1 R_p1 infTy) H1 infTy :=
      TwoZoneReach.root (by
        unfold rcSupp; unfold rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
    have hExp1 : LiveExprIn H1 expTy expE :=
      liveExprIn_mono_on hms01 (heapClosed_reach _ _) hRExpSub hExpSub
    have hRExp1 : RcReachMs R_env1 (rcAdd1 R_p1 infTy) H1 expTy :=
      TwoZoneReach.root (by
        unfold rcSupp rcFull rcAdd1; dsimp only [R_p1]; unfold rcAdd1; simp; omega)
    refine hPlain7.2.2.2.1 (Nat.le_refl _) hInv1 hInfE hRInf1 hExp1 hRExp1
      fun deq H2 m5 hms12 hInv2 => ?_
    have hDeqErrCell : ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
        (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m5 := by
      rcases hInv2 with ⟨_, ⟨_, _, _, _, dyn2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5⟩, _⟩
      exact ⟨dyn2.err, _, by unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hm5; fperm hm5⟩
    obtain ⟨deqErr, Rd6, hmDeqErr⟩ := hDeqErrCell
    refine ⟨deqErr, Rd6, hmDeqErr, ?_⟩
    refine pg_dec_in_cleanEx (fun _ h => h) (fun ⟨_, hA, hmp⟩ => hA ▸ hmp ▸ hFrPack) hInv2
      fun _ H2b m6 hms2b hErrP hInv2b => ?_
    have hMs02 : MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H2 :=
      hMsTrans hms01 hms12 (fun q => Nat.le_add_right _ _)
    have hMs02b : MsStep R_env1 R_p1 (lkHeapMaskTwoZone H_sub0) H2b :=
      hMsTrans hMs02 hms2b (fun _ => Nat.le_refl _)
    refine lkCps_mono lkTcDestroyExtCoreSpec_mono
      (pg_destroyFree_p1
        (K := fun errOut m8 =>
          if deq ≠ 1#32 ∨ errOut ≠ 0#32 then
            sfPropOomToWctx wctx errOut m8 fun m4 =>
              lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m5 => Q (0#32, ()) m5) m4
          else lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m10 => Q (1#32, ()) m10) m8)
        htc0 h120le hfitTc htc8 hrt0 henv0 hmGe hRecAr
        hDisjBO hDisjBA hDisjOA hTcParts
        hFixDisjEnv hFrPack (hAnonStep hMs02b) hInv2b
        fun errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m' hle' hAlg' hB' hCs' hNg' hNgIdx'
            hmEnv' hDomE' hDBE' hDEA' hm' => by
          have hReq' : (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                rcUnit ngPfx' p) p + rcFull R_env R_p1 p) =
              rcAdd1 (fun p => (fun p => rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p +
                rcUnit ngPfx' p) p + rcFull R_env R_keep p) expTy := by
            funext p; simp only [R_p1, rcFull, rcAdd1]; omega
          rw [hReq'] at hAlg' hB'
          by_cases hdf : deq ≠ 1#32 ∨ errOut ≠ 0#32
          · rw [ite_eq_left hdf]
            exact hPropAndDec 0#32 errOut H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m'
              (hMsToH hMs02b (fun q => by dsimp only [R_p1, rcAdd1]; omega) hle')
              hAlg' hB' hCs' hNg' hNgIdx' hmEnv' hDomE' hDBE' hDEA'
              (fun h => absurd rfl h) hm'
          · rw [ite_eq_right hdf]
            have h := hPropAndDec 1#32 0#32 H' cs' R_pin' ngPfx' ngIdx' pfxNm' mEnv' m'
              (hMsToH hMs02b (fun q => by dsimp only [R_p1, rcAdd1]; omega) hle')
              hAlg' hB' hCs' hNg' hNgIdx' hmEnv' hDomE' hDBE' hDEA'
              (fun _ => by decide) hm'
            dsimp only [sfPropOomToWctx] at h; rw [ite_eq_right (by decide)] at h; exact h)
      fun () m7 h7 => lkCps_mono pg_c0MheapFreeSpec_mono h7 fun () m8 h8 =>
        h8 deqErr (hErrP deqErr ⟨Rd6, hmDeqErr⟩)

/-! ## 2. Public Capstone: Shared Pass-1 MR 128 Proof Gate (`plug_verifyExpTy_mr128`) -/

public section

/-- **Shared Pass-1 MR 128 Proof-Gate Core (`plug_verifyExpTy_core_mr128`):**
discharges the shared fastpath → sync → malloc → `lk_tc_init` → `lk_tc_check` → `lk_tc_is_def_eq`
→ destroy → free → `lk_dec` body used by BOTH `lkSfV2NbVerifyExpTySpec` (`trBuf + 48#64`) AND
`lkSfV2ModeVCheckProofSpec` (`mvTrig + 40#64`) directly via MR 128's plain `SfL2BudgetApi`! -/
theorem plug_verifyExpTy_core_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer tcSt wctx proofCellAddr proofE expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap}
    {tcCs : SfTcCaches} {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {H : LkHeapMap} {proofExpr expE : LkExpr} {mEnv m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : LkExtFramed rawOuter F_outer)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe M H (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) expTy))
    (hMpzR : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) expTy)))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNg : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hExp : LiveExprIn H expTy expE)
    (hProofCell : ∀ mx, F_outer mx → ∃ R0, (cell64 proofCellAddr proofE ⋆ R0) mx)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ F_outer ⋆ F_rest) m)
    (hOut : ∀ (prfOk werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' →
      Q (prfOk, ()) m') :
    let S_fp := lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
      (lkCinfoCValFieldSpec 2) UnivV2AccelTcPlugRo.lkScFastAppLitEqMr128Spec
      UnivTcCicUnifiedWpExprEq.lkExprEqualHeapSpec
    let S_sync := lkSfSyncCtxEnvSpec (fun _ _ _ _ => False)
    lkCps S_fp (rt, 0#64, envP, proofE, expTy, ()) (fun (fp, ()) m1 =>
      if fp ≠ 0#32 then lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m2 => Q (1#32, ()) m2) m1
      else lkCps S_sync (tcSt, envP, ()) (fun () m2 =>
        lkCps c0MheapMallocSpec (rt, 120#64, ()) (fun (tcRaw, ()) m3 =>
          if tcRaw = 0#64 then
            sfPropOomToWctx wctx 15#32 m3 fun m4 =>
              lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m5 => Q (0#32, ()) m5) m4
          else lkCps lkTcInitSpec (tcRaw, tcSt, 1#32, 64#64, 128#64, 0#64, ()) (fun () m4 =>
            ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
              (cell64 proofCellAddr proofE4 ⋆ Rp4) m4 ∧
              lkCps (semL2 Γ₀ "lk_tc_check" t3 t1) (tcRaw, proofE4, 1#64, ()) (fun (infTy, ()) m5 =>
                ∃ (chkErr : BitVec 32) (Rc5 : Mem 64 → Prop),
                  (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc5) m5 ∧
                  if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                    let kFail (m5b : Mem 64) : Prop :=
                      lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m6 =>
                      lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m7 =>
                        sfPropOomToWctx wctx chkErr m7 fun m8 =>
                          lkCps lkDecExtCoreSpec (rt, expTy, ()) (fun _ m9 => Q (0#32, ()) m9) m8)
                        m6) m5b
                    if infTy ≠ 0#64 then
                      lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m5b => kFail m5b) m5
                    else kFail m5
                  else lkCps (semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32]) (tcRaw, infTy, expTy, ())
                    (fun (deq, ()) m6 =>
                      ∃ (deqErr : BitVec 32) (Rd6 : Mem 64 → Prop),
                        (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd6) m6 ∧
                        lkCps lkDecExtCoreSpec (rt, infTy, ()) (fun _ m7 =>
                        lkCps lkTcDestroyExtCoreSpec (tcRaw, ()) (fun () m8 =>
                        lkCps c0MheapFreeSpec (rt, tcRaw, ()) (fun () m9 =>
                          if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                            sfPropOomToWctx wctx deqErr m9 fun m10 =>
                              lkCps lkDecExtCoreSpec (rt, expTy, ())
                                (fun _ m11 => Q (0#32, ()) m11) m10
                          else
                            lkCps lkDecExtCoreSpec (rt, expTy, ())
                              (fun _ m10 =>
                                Q (1#32, ()) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m := by
  let R_tc0 : BitVec 64 → Nat := fun p =>
    rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
  let R_base0 : BitVec 64 → Nat := fun p => R_tc0 p + rcFull R_env R_keep p
  let A_ext0 : AllocMap := allocMapUnion tcCs.bufLive rawOuter
  let A_tot0 : AllocMap := allocMapUnion rawBase (allocMapUnion A_ext0 A)
  -- Split `mPack` ONCE upfront from `m` so `Eq mPack` is preserved across Pass-1 and `lk_dec`!
  obtain ⟨mPack, mRest0, huP0, hdP0, hmPack, hmRest0⟩ := sep_iff.mp (by fperm hm :
    ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ F_outer ⋆ F_rest) ⋆
     (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot0 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv)) m)
  have hmPacked0 : (LkTwoZoneExtInv rt H LkPersistMap.empty A_tot0 ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆ Eq mEnv ⋆ Eq mPack) m := by
    have ht := sep_iff.mpr ⟨mPack, mRest0, huP0, hdP0, rfl, hmRest0⟩; fperm ht
  let rawEnv : AllocMap := fun q => if q ∈ mEnv then (allocMapUnion rawBase A) q else none
  let rawNonEnv : AllocMap := fun q => if q ∈ mEnv then none else (allocMapUnion rawBase A) q
  let A_ext1 : AllocMap := allocMapUnion rawNonEnv rawOuter
  have hFrPack : LkExtFramed A_ext1 (Eq mPack) := by
    intro q c hqc mx hmx; subst hmx
    dsimp only [A_ext1] at hqc; unfold allocMapUnion at hqc
    cases hne : rawNonEnv q with
    | some c1 =>
      rw [hne] at hqc; cases hqc
      dsimp only [rawNonEnv] at hne
      by_cases hqm : q ∈ mEnv
      · rw [ite_eq_left hqm] at hne; cases hne
      · rw [ite_eq_right hqm] at hne
        obtain ⟨mW, mO, huW, _, hmW, _⟩ := sep_iff.mp (by fperm hmPack :
          ((TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
              uc pi cpi cenv cver ⋆ F_rest) ⋆ F_outer) mPack)
        have hdEW : mEnv.inter mW = ∅ := by
          obtain ⟨mE, _, huE, _, hE, _⟩ := sep_iff.mp (by fperm hmRest0 : (Eq mEnv ⋆ _) mRest0)
          subst hE
          apply Std.ExtHashMap.ext_getElem?; intro x
          simp only [Std.ExtHashMap.getElem?_empty]
          cases hix : (mEnv.inter mW)[x]? with
          | none => rfl
          | some _ =>
            have hxM : x ∈ mEnv.inter mW :=
              Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hix]; rfl)
            simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hxM
            have hxP : x ∈ mPack.inter mRest0 := by
              simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
              exact ⟨pg_mem_union_l huW hxM.2, pg_mem_union_l huE hxM.1⟩
            rw [hdP0] at hxP; exact absurd hxP (by simp)
        have hU : (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL
            fuel0 0#32 uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest) (mEnv.union mW) := by
          have ht := sep_iff.mpr ⟨mEnv, mW, rfl, hdEW, rfl, hmW⟩; fperm ht
        have hqU := hFrRest q c hne _ hU
        rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hqU
        rcases hqU with h1 | h2
        · exact absurd h1 hqm
        · exact pg_mem_union_l huW h2
    | none =>
      rw [hne] at hqc
      exact sep_mem_of_left (by fperm hmPack : (F_outer ⋆ _) mPack) (hFrOuter q c hqc)
  have hPropAndDec := pg_propAndDec (expTy := expTy) hmPack hFrPack hOut
  dsimp only [lkCps]
  -- Step 1: `lk_env_const_proof_fastpath`!
  refine plug_constProofFastpath_envCov hrt0 hAlg hMpzR
    (fun q hq => by unfold rcAdd1 rcFull; dsimp only [R_base0]; omega)
    (by unfold rcAdd1; simp) hmEnv hPrf hExp
    (by fperm hmPacked0) fun fp m1 hm1 => ?_
  dsimp only
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp]
    have h := hPropAndDec 1#32 0#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m1
      (LkHeapLeOn.refl _ _) hAlg hMpzR hCsWf hNg hNgIdx hmEnv (fun _ _ _ h => h)
      hDisjBE hDisjEA (fun _ => by decide) (by fperm hm1)
    dsimp only [sfPropOomToWctx] at h; rw [ite_eq_right (by decide)] at h; exact h
  rw [ite_eq_right hfp]
  -- Step 2: `lk_sf_v2_sync_ctx_env` (fast-path equal!)
  obtain ⟨⟨henv0, _, _, _, _, ver, _, _, _, _, _, _, _, _, _, _, hmE0⟩, hUpVer, _⟩ :=
    lkEnvLiveMemVerCov_to_ver hmEnv
  have hveq : ver = envVer := pg_cell64_det ⟨_, by fperm hmE0⟩ hUpVer; subst ver
  obtain ⟨mVer, mEnvRest, huVer, hdVer, hmVer, _⟩ := sep_iff.mp
    (by fperm hmE0 : (cell64 (envP + 40#64) envVer ⋆ _) mEnv)
  have hmEnvSp : (cell64 (envP + 40#64) envVer ⋆ Eq mEnvRest) mEnv :=
    sep_iff.mpr ⟨mVer, mEnvRest, huVer, hdVer, hmVer, rfl⟩
  have hComb := sep_mono (P := Eq mEnv) (fun _ hx => hx ▸ hmEnvSp)
    (by fperm hm1 : (Eq mEnv ⋆ _) m1)
  dsimp only [lkCps, lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _,
    by rw [ite_eq_right henv0]; fperm hComb, ?_⟩
  have hMix : lkTcEnvVerTag envP envVer = lkSfMixEnvVer envP envVer := rfl
  simp only [hMix, ne_eq, not_true_eq_false, ↓reduceIte]
  -- Step 3: `c0_mheap_malloc(rt, 120)`
  refine lkTwoZoneExt_malloc_buf (by fperm hm1) fun tcRaw m2 hres => ?_
  rcases hres with ⟨rfl, hm2⟩ |
    ⟨tcCap, htc0, _, h120le, _, _, _, hfitTc, htcExtNone, _, hm2⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hPropAndDec 0#32 15#32 H tcCs R_pin ngPfx ngIdx pfxNm mEnv m2
      (LkHeapLeOn.refl _ _) hAlg hMpzR hCsWf hNg hNgIdx hmEnv (fun _ _ _ h => h)
      hDisjBE hDisjEA (fun h => absurd rfl h) (by fperm hm2)
  dsimp only; rw [ite_eq_right htc0]
  have h120 : (120#64 : BitVec 64).toNat = 120 := rfl; rw [h120] at h120le
  have htc8 := pg_tc8Ne h120le hfitTc
  have hsp := pg_region_split (p := tcRaw) (n1 := 120) (n2 := tcCap - 120) (n := tcCap)
    (by omega) (by omega) (by fperm hm2 : (region tcRaw tcCap ⋆ _) m2)
  -- Step 4: `lk_tc_init(tcRaw, tcSt, 1, 64, 128, 0)` (Pass-1 Plain Mode `hooks = 0#64`!)
  dsimp only [lkCps, lkTcInitSpec]
  refine ⟨pool, _, by fperm hsp, fun m3 hm3 => ?_⟩
  rw [ite_eq_right (by decide : (64#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : (128#64 : BitVec 64) ≠ 0#64)] at hm3
  have hTcParts : rawBase tcRaw = none ∧ tcCs.bufLive tcRaw = none ∧
      rawOuter tcRaw = none ∧ A tcRaw = none := by
    simp only [A_tot0, A_ext0, allocMapUnion_none_iff] at htcExtNone
    exact ⟨htcExtNone.1, htcExtNone.2.1.1, htcExtNone.2.1.2, htcExtNone.2.2⟩
  have hDisjBO : ∀ p, rawBase p = none ∨ rawOuter p = none := fun p => by
    rcases hDisjBE p with h1 | h2; · exact Or.inl h1
    simp only [allocMapUnion_none_iff] at h2; exact Or.inr h2.2
  have hDisjOA : ∀ p, rawOuter p = none ∨ A p = none := fun p => by
    rcases hDisjEA p with h1 | h2
    · simp only [allocMapUnion_none_iff] at h1; exact Or.inl h1.2
    · exact Or.inr h2
  let R_env1 : BitVec 64 → Nat := fun p => R_env p + rcUnit 1#64 p
  let R_p1 : BitVec 64 → Nat := rcAdd1 R_keep expTy
  let cfg1 := sfV2AdMkCfg M rt pool envP envVer tcSt tcRaw 0#64 1#32 lkenv R_env1
    htc8 hrt0 henv0 hmGe hRecAr
  let extInv1 : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop :=
    fun _ Rx Ax mx => Rx = (fun _ => 0) ∧ Ax = A_ext1 ∧ mx = mPack
  let dyn0 : SfTcDyn :=
    { head := 1#64, numIdx := 0#64, er := 0#32, lpP := 0#64, recD := 0#64,
      maxRecD := 64#64, fl := 128#64, err := 0#32, pad := 0#32,
      d1 := 0#64, d2 := 0#64, dn := 0#64 }
  have hFixDisjEnv : ∀ (q : BitVec 64),
      (∀ (dyn : SfTcDyn) (ngP ngI : BitVec 64) (m0 : Mem 64),
        msTcFixedMem cfg1 dyn ngP ngI m0 → q ∈ m0) → q ∉ mEnv := by
    intro q hfix hqm
    obtain ⟨mFix, mRestF, _, hdF, hmFix, hmRestF⟩ := sep_iff.mp (by
      unfold lkTypeCheckerMem lkKernelDiagMem at hm3
      unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem
      dsimp only [cfg1, sfV2AdMkCfg, dyn0] at hm3 ⊢
      framecalc using hm3 : (msTcFixedMem cfg1 dyn0 ngPfx ngIdx ⋆ _) m3)
    have hqFix : q ∈ mFix := hfix dyn0 ngPfx ngIdx mFix hmFix
    have hqRest : q ∈ mRestF :=
      sep_mem_of_left (by fperm hmRestF : (Eq mEnv ⋆ _) mRestF) (fun _ hx => hx ▸ hqm)
    have hqIn : q ∈ mFix.inter mRestF := by
      simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hqFix, hqRest⟩
    rw [hdF] at hqIn; exact absurd hqIn (by simp)
  -- Pack `SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1`!
  let R_tot1 : BitVec 64 → Nat :=
    fun p => (msLocRc dyn0 tcCs R_pin ngPfx p + 0) + rcFull R_env1 R_p1 p
  have hR1supp : ∀ p, rcSupp R_tot1 p ↔ rcSupp (rcAdd1 R_base0 expTy) p := fun p => by
    unfold rcSupp; dsimp only [R_tot1, R_base0, R_tc0, R_p1, R_env1, msLocRc, diagRc, dyn0]
    unfold rcFull rcAdd1 rcUnitOpt rcUnit; simp; omega
  have hAlg1 : LkAlgHeapInvLe M H R_tot1 := by
    rcases hAlg with ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, hrcA⟩, a8⟩
    refine ⟨a1, a2, a3, a4, a5, a6, ⟨addrs, hndA, hdomA, fun p o ho => ?_⟩,
      fun p hp => a8 p ((hR1supp p).mp hp)⟩
    have hp1 : p ≠ 1#64 := fun h => by subst h; exact absurd (a1 _ o ho).2 (by decide)
    have hReq : R_tot1 p = rcAdd1 R_base0 expTy p := by
      dsimp only [R_tot1, R_base0, R_tc0, R_p1, R_env1, msLocRc, diagRc, dyn0]
      unfold rcFull rcAdd1 rcUnitOpt rcUnit; rw [ite_eq_right hp1]; simp; omega
    rw [hReq]; exact hrcA p o ho
  have hMpzR1 : LkHeapMpzBoundWfOnReach H (rcSupp R_tot1) :=
    ⟨hMpzR.1, fun p o a s d ls lc hp =>
      hMpzR.2 p o a s d ls lc (heapReach_mono_root (fun q hq => (hR1supp q).mp hq) p hp)⟩
  let H_sub0 := lkHeapReachPart H (rcSupp R_tot1)
  have hSub0 : LkHeapStrictSub H_sub0 H (rcSupp R_tot1) := lkHeapReachPart_strictSub hMpzR1
  have hAtotEq : allocMapUnion (allocMapUnion (rawEnv.insert tcRaw tcCap)
        (allocMapUnion A_ext1 tcCs.bufLive)) AllocMap.empty = A_tot0.insert tcRaw tcCap := by
    funext q; rw [allocMapUnion_empty_right]
    by_cases hqt : q = tcRaw
    · subst hqt; simp [allocMapUnion, AllocMap.insert]
    · rw [AllocMap.insert_ne _ hqt]
      unfold allocMapUnion; rw [AllocMap.insert_ne _ hqt]
      dsimp only [rawEnv, rawNonEnv, A_ext1, A_tot0, A_ext0]
      by_cases hqm : q ∈ mEnv
      · simp only [ite_eq_left hqm]
        cases hr : rawBase q with
        | some c => simp [allocMapUnion, hr]
        | none =>
          cases hA : A q with
          | some c =>
            rcases hDisjEA q with hEC | hAn
            · simp only [allocMapUnion_none_iff] at hEC
              simp [allocMapUnion, hr, hA, hEC.1, hEC.2]
            · rw [hA] at hAn; cases hAn
          | none =>
            cases hO : rawOuter q with
            | some c =>
              rcases hDisjCO q with hC | hOn
              · simp [allocMapUnion, hr, hA, hO, hC]
              · rw [hO] at hOn; cases hOn
            | none => cases hcb : tcCs.bufLive q <;> simp [allocMapUnion, hr, hA, hO, hcb]
      · simp only [ite_eq_right hqm]
        cases hr : rawBase q with
        | some c =>
          rcases hDisjBE q with hRn | hEC
          · rw [hr] at hRn; cases hRn
          · simp only [allocMapUnion_none_iff] at hEC
            cases hA : A q <;> simp only [allocMapUnion, ite_eq_right hqm, hr]
        | none =>
          cases hA : A q with
          | some c =>
            rcases hDisjEA q with hEC | hAn
            · simp only [allocMapUnion_none_iff] at hEC
              simp only [allocMapUnion, ite_eq_right hqm, hr, hA, hEC.1, hEC.2]
            · rw [hA] at hAn; cases hAn
          | none =>
            cases hO : rawOuter q with
            | some c =>
              rcases hDisjCO q with hC | hOn
              · simp [allocMapUnion, hr, hA, hO, hC]
              · rw [hO] at hOn; cases hOn
            | none => cases hcb : tcCs.bufLive q <;> simp [allocMapUnion, hr, hA, hO, hcb]
  have hDisj1RE : ∀ p, rawEnv.insert tcRaw tcCap p = none ∨ A_ext1 p = none := fun p => by
    by_cases hpt : p = tcRaw
    · subst hpt; exact Or.inr (by
        dsimp only [A_ext1, rawNonEnv]
        simp [allocMapUnion, hTcParts.1, hTcParts.2.2.1, hTcParts.2.2.2])
    · rw [AllocMap.insert_ne _ hpt]; dsimp only [rawEnv, A_ext1, rawNonEnv]
      by_cases hpm : p ∈ mEnv
      · simp only [allocMapUnion, ite_eq_left hpm]
        cases hr : rawBase p with
        | some c =>
          rcases hDisjBO p with h1 | h2
          · rw [hr] at h1; cases h1
          · exact Or.inr (by simp [h2])
        | none =>
          cases hA : A p with
          | some c =>
            rcases hDisjOA p with h1 | h2
            · exact Or.inr (by simp [h1])
            · rw [hA] at h2; cases h2
          | none => exact Or.inl (by simp)
      · exact Or.inl (by simp only [ite_eq_right hpm])
  have hDisj1RC : ∀ p, rawEnv.insert tcRaw tcCap p = none ∨ tcCs.bufLive p = none := fun p => by
    by_cases hpt : p = tcRaw
    · subst hpt; exact Or.inr hTcParts.2.1
    · rw [AllocMap.insert_ne _ hpt]; dsimp only [rawEnv]
      by_cases hpm : p ∈ mEnv
      · rw [ite_eq_left hpm]
        rcases hDisjBE p with h1 | h2
        · rcases hDisjEA p with h3 | h4
          · simp only [allocMapUnion_none_iff] at h3; exact Or.inr h3.1
          · exact Or.inl (by simp [allocMapUnion, h1, h4])
        · simp only [allocMapUnion_none_iff] at h2; exact Or.inr h2.1
      · rw [ite_eq_right hpm]; exact Or.inl rfl
  have hDisj1EC : ∀ p, A_ext1 p = none ∨ tcCs.bufLive p = none := fun p => by
    dsimp only [A_ext1, rawNonEnv]
    rcases hDisjCO p with hC | hO; · exact Or.inr hC
    by_cases hpm : p ∈ mEnv
    · exact Or.inl (by simp [allocMapUnion, ite_eq_left hpm, hO])
    · rcases hDisjBE p with h1 | h2
      · rcases hDisjEA p with h3 | h4
        · simp only [allocMapUnion_none_iff] at h3; exact Or.inr h3.1
        · exact Or.inl (by simp [allocMapUnion, h1, h4, hO])
      · simp only [allocMapUnion_none_iff] at h2; exact Or.inr h2.1
  have hRaw1 : RawBaseFramedIn cfg1 (rawEnv.insert tcRaw tcCap) mEnv := by
    intro q c hqc
    by_cases hqt : q = tcRaw
    · subst hqt; left; intro dyn ngP ngI m0 hm0
      obtain ⟨mC, _, hu, _, hC, _⟩ := sep_iff.mp
        (by unfold msTcFixedMem lkTypeCheckerMem at hm0; fperm hm0 : (cell64 q tcSt ⋆ _) m0)
      exact pg_mem_union_l hu (mem_dom_of_region_pos (by decide) (cell_to_region (b := 8) hC))
    · rw [AllocMap.insert_ne _ hqt] at hqc; dsimp only [rawEnv] at hqc
      by_cases hqm : q ∈ mEnv
      · exact Or.inr hqm
      · rw [ite_eq_right hqm] at hqc; cases hqc
  have hmEnv1 : lkEnvLiveMemVerCov H R_env1 envP envVer lkenv mEnv := by
    rcases hmEnv with ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      h2, h3, h4, h5, hOcc, hCompl, hmE⟩, hUp, hPow⟩
    refine ⟨⟨h1, es, cap, len, tomb, ver, upGen, qi, tl, slots,
      h2, h3, h4, h5, fun ent hent hst => ?_, hCompl, hmE⟩, hUp, hPow⟩
    obtain ⟨rN, rC, rest⟩ := hOcc ent hent hst
    exact ⟨heapReach_mono_root (R1 := rcSupp R_env)
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_env1]; omega) _ rN,
      heapReach_mono_root (R1 := rcSupp R_env)
        (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_env1]; omega) _ rC,
      rest⟩
  obtain ⟨mTail, m3R, huT, hdT, hmTail, hm3R⟩ := sep_iff.mp (by fperm hm3 :
    (region (tcRaw + 120#64) (tcCap - 120) ⋆ _) m3)
  have hInv0 : SfTcMemSafeInvAtMemReachCleanEx cfg1 (rawEnv.insert tcRaw tcCap) extInv1
      (lkHeapMaskTwoZone H_sub0) R_p1 AllocMap.empty (region (tcRaw + 120#64) (tcCap - 120))
      0 128 m3 := by
    refine ⟨H_sub0, ⟨mTail, mPack, mEnv, H, dyn0, tcCs, R_pin, fun _ => 0, A_ext1,
      ngPfx, ngIdx, pfxNm, [], hmTail, fun _ _ h => by simp [AllocMap.empty] at h,
      lkExtFramed_empty _, ⟨rfl, rfl, rfl⟩, ⟨hmEnv1, trivial, trivial⟩, hRaw1, hSub0,
      hDisj1RE, hDisj1RC, hDisj1EC, fun _ => Or.inr rfl,
      hAlg1.1, hAlg1.2.1, hAlg1.2.2.1, hAlg1.2.2.2.1, hAlg1.2.2.2.2.1, hAlg1.2.2.2.2.2.1,
      hAlg1.2.2.2.2.2.2.1, hAlg1.2.2.2.2.2.2.2, hCsWf, Nat.le_refl _,
      fun _ => ⟨rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl rfl, rfl,
      LiveLctxChainMemSafe.nil, Or.inl rfl, hNg, hNgIdx, ?_⟩, rfl⟩
    rw [hAtotEq]
    have ht := sep_iff.mpr ⟨mTail, m3R, huT, hdT, rfl, hm3R⟩
    unfold lkTypeCheckerMem lkKernelDiagMem at ht
    unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; dsimp only [cfg1, sfV2AdMkCfg, dyn0]
    fperm ht
  -- Read `proofCellAddr` = `proofE`, then run Pass-1 `lk_tc_check` + `lk_tc_is_def_eq`!
  have hPrfCell : ∃ Rp4, (cell64 proofCellAddr proofE ⋆ Rp4) m3 := by
    obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp (by fperm hmPack : (F_outer ⋆ _) mPack)
    obtain ⟨R1, h1⟩ := hProofCell mO hO
    have h2 : (cell64 proofCellAddr proofE ⋆
        (R1 ⋆ (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
            uc pi cpi cenv cver ⋆ F_rest))) mPack := by
      have ht := sep_iff.mpr ⟨mO, mR, hu, hd, h1, hR⟩; fperm ht
    have h3 := sep_mono (P := Eq mPack) (fun _ hx => hx ▸ h2) (by fperm hm3 : (Eq mPack ⋆ _) m3)
    exact ⟨_, by fperm h3⟩
  obtain ⟨Rp4, hmRp4⟩ := hPrfCell
  refine ⟨proofE, Rp4, hmRp4,
    pg_pass1_check_deq api Ψ hΓ₀ hB htc0 h120le hfitTc htc8 hrt0 henv0 hmGe hRecAr
      hDisjBO hDisjBA hDisjOA ⟨hTcParts.1, hTcParts.2.2.1, hTcParts.2.2.2⟩
      hFixDisjEnv hFrPack hmEnv hPrf hRPrf hExp hSub0 hInv0 hPropAndDec⟩

/-- **Shared Pass-1 MR 128 Proof Gate (`plug_verifyExpTy_mr128`):**
discharges `lkSfV2NbVerifyExpTySpec` (shared by 4-arg and 5-arg NativeBin) directly via
`plug_verifyExpTy_core_mr128` (`hooks = 0#64`, `fl = 128`, ZERO circularity, ZERO open structures!).
-/
theorem plug_verifyExpTy_mr128
    {semL2 : Env → Env} {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (Ψ : CodeSpecEnv) {Γ₀ : Env}
    (hΓ₀ : Env.le (sfMpzBoundLeCompiledEnv Ψ) Γ₀)
    {M : Nat} {rt pool envP envVer tcSt wctx nctx trBuf proofE expTy : BitVec 64}
    {wcE wcC wcL dcE dcC dcL fuel0 cenv cver : BitVec 64} {uc pi cpi : BitVec 32}
    {lkenv : LkEnv} {R_env R_keep R_pin : BitVec 64 → Nat}
    {rawBase A rawOuter : AllocMap}
    {tcCs : SfTcCaches} {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    {H : LkHeapMap} {proofExpr expE : LkExpr} {mEnv m : Mem 64}
    {F_outer F_rest : Mem 64 → Prop} {Q : Post [i32]}
    (hB : minFloor + tcMemSafeDagConst M * 129 * stepCost ≤ maxB)
    (hrt0 : rt ≠ 0#64) (hmGe : M = 0 ∨ 2 ^ 64 ≤ M)
    (hRecAr : ∀ nm rv, lkenv.find? nm = some (.recInfo rv) →
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices < 2 ^ 64)
    (hDisjBE : ∀ p, rawBase p = none ∨ allocMapUnion tcCs.bufLive rawOuter p = none)
    (hDisjBA : ∀ p, rawBase p = none ∨ A p = none)
    (hDisjEA : ∀ p, allocMapUnion tcCs.bufLive rawOuter p = none ∨ A p = none)
    (hDisjCO : ∀ p, tcCs.bufLive p = none ∨ rawOuter p = none)
    (hFrOuter : LkExtFramed rawOuter F_outer)
    (hFrRest : LkExtFramed (allocMapUnion rawBase A)
      (TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆ Eq mEnv ⋆ F_rest))
    (hAlg : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkAlgHeapInvLe M H (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) expTy))
    (hMpzR : let R_tc : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc tcCs p + R_pin p + rcUnit ngPfx p
      LkHeapMpzBoundWfOnReach H (rcSupp (rcAdd1 (fun p => R_tc p + rcFull R_env R_keep p) expTy)))
    (hmEnv : lkEnvLiveMemVerCov H R_env envP envVer lkenv mEnv)
    (hCsWf : SfMemSafeCachesWf H R_pin tcCs)
    (hNg : LiveNameIn H ngPfx pfxNm) (hNgIdx : ngIdx.toNat ≤ 0xFFFFFFFF)
    (hPrf : LiveExprIn H proofE proofExpr)
    (hRPrf : HeapReach H (rcSupp (fun p => R_env p + R_keep p)) proofE)
    (hExp : LiveExprIn H expTy expE)
    (hCtxCells : ∀ mx, F_outer mx →
      ∃ R0, (cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
        cell64 (trBuf + 48#64) proofE ⋆ R0) mx)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMapUnion rawBase (allocMapUnion (allocMapUnion tcCs.bufLive rawOuter) A)) ⋆
      TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 0#32
        uc pi cpi cenv cver ⋆
      cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
      lkNameGenMem (tcSt + 24#64) ngPfx ngIdx ⋆ tcCs.mem tcSt ⋆
      cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      Eq mEnv ⋆ F_outer ⋆ F_rest) m)
    (hOut : ∀ (prfOk werr' : BitVec 32) (H' : LkHeapMap) (cs' : SfTcCaches)
        (R_pin' : BitVec 64 → Nat) (ngPfx' ngIdx' : BitVec 64) (pfxNm' : LkName)
        (mEnv' m' : Mem 64),
      let R_tc' : BitVec 64 → Nat := fun p =>
        rcUnit 1#64 p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p
      let R_tot' : BitVec 64 → Nat := fun p => R_tc' p + rcFull R_env R_keep p
      let A_ext' : AllocMap := allocMapUnion cs'.bufLive rawOuter
      LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H) (rcSupp (fun p => R_env p + R_keep p)))
        (lkHeapMaskTwoZone H) (lkHeapMaskTwoZone H') →
      LkAlgHeapInvLe M H' R_tot' →
      LkHeapMpzBoundWfOnReach H' (rcSupp R_tot') →
      SfMemSafeCachesWf H' R_pin' cs' →
      LiveNameIn H' ngPfx' pfxNm' → ngIdx'.toNat ≤ 0xFFFFFFFF →
      lkEnvLiveMemVerCov H' R_env envP envVer lkenv mEnv' →
      (∀ q c, (allocMapUnion rawBase A) q = some c → q ∈ mEnv → q ∈ mEnv') →
      (∀ p, rawBase p = none ∨ A_ext' p = none) →
      (∀ p, A_ext' p = none ∨ A p = none) →
      (prfOk ≠ 0#32 → werr' = 0#32) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMapUnion rawBase (allocMapUnion A_ext' A)) ⋆
        TypeChecker.LiveAccelWp.lkWhnfCtxMem wctx envP wcE wcC wcL dcE dcC dcL fuel0 werr'
          uc pi cpi cenv cver ⋆
        cell64 tcSt rt ⋆ cell64 (tcSt + 8#64) pool ⋆ cell64 (tcSt + 16#64) envP ⋆
        lkNameGenMem (tcSt + 24#64) ngPfx' ngIdx' ⋆ cs'.mem tcSt ⋆
        cell64 (tcSt + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        Eq mEnv' ⋆ F_outer ⋆ F_rest) m' →
      Q (prfOk, ()) m') :
    lkSfV2NbVerifyExpTySpec
      (lkEnvConstProofFastpathSpec lkObjTagSpec lkCtorGetSpec (lkCinfoCValFieldSpec 1)
        (lkCinfoCValFieldSpec 2) UnivV2AccelTcPlugRo.lkScFastAppLitEqMr128Spec
        UnivTcCicUnifiedWpExprEq.lkExprEqualHeapSpec)
      (lkSfSyncCtxEnvSpec (fun _ _ _ _ => False))
      c0MheapMallocSpec c0MheapFreeSpec lkTcInitSpec lkTcDestroyExtCoreSpec
      (semL2 Γ₀ "lk_tc_check" t3 t1) (semL2 Γ₀ "lk_tc_is_def_eq" t3 [i32]) lkDecExtCoreSpec
      (rt, wctx, nctx, expTy, ()) m Q (fun _ _ _ _ => False) := by
  have hC0 : ∃ R0, (cell64 wctx envP ⋆ cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆
      cell64 (trBuf + 48#64) proofE ⋆ R0) m := by
    obtain ⟨mO, mR, hu, hd, hO, hR⟩ := sep_iff.mp (by fperm hm : (F_outer ⋆ _) m)
    obtain ⟨R1, h1⟩ := hCtxCells mO hO
    have h2 := sep_iff.mpr ⟨mO, mR, hu, hd, h1, hR⟩
    unfold TypeChecker.LiveAccelWp.lkWhnfCtxMem at h2; exact ⟨_, by fperm h2⟩
  obtain ⟨R0, hmC0⟩ := hC0
  dsimp only [lkSfV2NbVerifyExpTySpec]
  exact ⟨envP, tcSt, trBuf, proofE, R0, hmC0,
    plug_verifyExpTy_core_mr128 api Ψ hΓ₀ hB hrt0 hmGe hRecAr hDisjBE hDisjBA hDisjEA hDisjCO
      hFrOuter hFrRest hAlg hMpzR hmEnv hCsWf hNg hNgIdx hPrf hRPrf hExp
      (fun mx hmx => let ⟨R1, h1⟩ := hCtxCells mx hmx
        ⟨cell64 nctx tcSt ⋆ cell64 (nctx + 40#64) trBuf ⋆ R1, by fperm h1⟩) hm hOut⟩

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 plug_verifyExpTy_core_mr128
#assert_std3 plug_verifyExpTy_mr128

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugGate
