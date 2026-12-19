/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Unified `State`/`Env`/`LitType`/`WhnfLit`/`LocalCtx` Externs
(`SingleFile/UnivTcCicUnifiedWpState`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of `15`
`State` / `Env` / `LitType` / `WhnfLit` / `LocalCtx` externs over `SfUnifiedTcInvAt` with exact
`LkRcAcc` ST refcount accounting and 19-rule `IsDefEqCastB` (`sfu_isNatSucc_sound` +
`lk_nat_sub_rc_wp` live in companion shard `UnivTcCicUnifiedWpNatSub`):

1. **State & Env Diagnostics / Predicates (`8` externs)**:
   `sfu_setErr_spec`, `sfu_setErr_ok`, `sfu_syncEnv_spec`, `sfu_syncEnv_ok`,
   `sfu_isEagerReduce_ok`, `sfu_toProjIdx_ok`, `sfu_checkNatSize_ok`, `sfu_isQuotInit_ok`
   (`lk_env_is_quot_init` AND `lk_sf_env_is_quot_init`), `sfu_isStrOfList_ok`, `sfu_checkLevel_ok`.
2. **Bool / NatZero / StrLit / LitType Soundness (`4` externs)**:
   `sfu_isBoolTrue_sound`, `sfu_isNatZero_sound`, `sfu_strLitToCtor_sound`, `sfu_litType_ok`.
3. **19-Rule `LiveVLCtxChainWfCastB` LocalCtx Externs (`3` externs)**:
   `liveVLCtxChainWfCastB_to_chainAt`, `sfu_isLetFvar_ok`, `sfu_lctxFindDeclFvar_ok`,
   `sfu_lctxWhnfFvar_ok`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpStrLit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpState leaked arch imports: {arch.toList}"

private theorem bytes_u8_cons_s (p : BitVec 64) (b : UInt8) (rest : List UInt8)
    (h : rest.length + 1 ≤ 2 ^ 64) :
    bytes p (b :: rest) = (cell (t := i8) p b.toBitVec ⋆ bytes (p + 1#64) rest) := by
  have hc : cell (t := i8) p b.toBitVec = bytes p [b] := by
    rw [TypeChecker.EngineWpState.cell_i8_eq_bytes]; simp
  rw [show b :: rest = [b] ++ rest from rfl,
    bytes_append_split p [b] rest 1 rfl (by simpa using h), ← hc]

private theorem bytes_u64_at24_s (p h : BitVec 64) :
    bytes (p + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 h) = cell64 (p + 24#64) h := rfl

private theorem liveStr_eqU64Le_s {rt : BitVec 64} {H : LkHeapMap} {s len w0 w1 : BitVec 64}
    {bs : List UInt8} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hs : LiveStrIn H s bs) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32, (r ≠ 0#32 → lkBytesMatchU64Le bs len.toNat w0 w1) → Q (r, ()) m) :
    lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q m := by
  obtain ⟨hlt, F, hm⟩ := liveStrIn_to_lkStringMemAt hinv hs
  dsimp only [lkCps, lkStrEqU64LeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), _, by fperm hm, ?_⟩; dsimp only
  by_cases hsz : BitVec.ofNat 64 (bs.length + 1) ≠ len + 1#64
  · rw [ite_eq_left hsz]; exact hQ 0#32 fun h => absurd rfl h
  · rw [ite_eq_right hsz]
    have hblen : bs.length = len.toNat := by
      have heq := Decidable.of_not_not hsz; have htn := congrArg BitVec.toNat heq
      have h1 : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have h2 : (len + 1#64).toNat = len.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlen]
      omega
    suffices ∀ (i rem : Nat), i + rem = len.toNat →
        (∀ j (hj : j < i) (hjb : j < bs.length), (bs[j]'hjb).toBitVec.setWidth 32 =
          lkU64LeWant (BitVec.ofNat 64 j) w0 w1) →
        lkStrEqU64LeLoop s len w0 w1 i rem Q m from
      this 0 len.toNat (Nat.zero_add _) fun j hj _ => by omega
    intro i rem; induction rem generalizing i with
    | zero =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      exact hQ 1#32 fun _ => ⟨hblen, fun j hj => hprev j (by omega) (by omega)⟩
    | succ r ih =>
      intro hir hprev; dsimp only [lkStrEqU64LeLoop]
      have hiB : i < bs.length := by omega
      have hsp : bs = bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1)) := by
        rw [← List.drop_eq_getElem_cons hiB, List.take_append_drop]
      have hbi : (cell (t := i8) (s + 32#64 + BitVec.ofNat 64 i) (bs[i]'hiB).toBitVec ⋆
          (bytes (s + 32#64) (bs.take i) ⋆
           bytes (s + 32#64 + BitVec.ofNat 64 i + 1#64) (bs.drop (i + 1)) ⋆
           cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
        have hm' : (bytes (s + 32#64) (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))) ⋆
            (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F)) m := by
          rw [← hsp]; fperm hm
        have hlenSum : (bs.take i ++ (bs[i]'hiB :: bs.drop (i + 1))).length ≤ 2 ^ 64 := by
          rw [← hsp]; omega
        rw [bytes_append_split (s + 32#64) (bs.take i) (bs[i]'hiB :: bs.drop (i + 1)) i
            (List.length_take_of_le (by omega)) hlenSum,
          bytes_u8_cons_s _ _ _ (by simp; omega)] at hm'; fperm hm'
      refine ⟨(bs[i]'hiB).toBitVec, _, hbi, ?_⟩; dsimp only
      by_cases hb : (bs[i]'hiB).toBitVec.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hb]; exact hQ 0#32 fun h => absurd rfl h
      · rw [ite_eq_right hb]
        refine ih (i + 1) (by omega) fun j hj hjb => ?_
        by_cases hji : j = i
        · subst hji; exact Decidable.of_not_not hb
        · exact hprev j (by omega) hjb

private theorem liveName_isStr1_s {rt : BitVec 64} {H : LkHeapMap} {nm len w0 : BitVec 64}
    {n : LkName} {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m)
    (hn : LiveNameIn H nm n) (hlen : len.toNat + 1 < 2 ^ 64)
    (hQ : ∀ r : BitVec 32,
      (r ≠ 0#32 → ∃ bs, n = .str .anonymous bs ∧ lkBytesMatchU64Le bs len.toNat w0 0#64) →
      Q (r, ()) m) :
    lkCps lkNameIsStr1Spec (nm, len, w0, ()) Q m := by
  dsimp only [lkCps, lkNameIsStr1Spec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 fun h => absurd rfl h)
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_; dsimp only
      cases pre with
      | anonymous =>
        rw [hpre, ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        exact liveStr_eqU64Le_s hinv hs hlen fun r hr => hQ r fun hne => ⟨bs, rfl, hr hne⟩
      | str _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 fun h => absurd rfl h
      | num _ _ =>
        rcases hpre with ⟨_, _, hpc, _, _⟩
        rw [ite_eq_left (isTaggedScalar_false_and1 hpc.2.1)]; exact hQ 0#32 fun h => absurd rfl h)

private theorem sfu_diag_upd {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m) :
    ∃ err pad d1 d2 dn Rd,
      (lkKernelDiagMem (cfg.base.tc + 72#64) err pad d1 d2 dn ⋆ Rd) m ∧
      ∀ err' d1' d2' dn' m',
        (lkKernelDiagMem (cfg.base.tc + 72#64) err' pad d1' d2' dn' ⋆ Rd) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hfl, h11, h12,
    h13, h14, h15, hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _, by fperm hmem, fun e' d1' d2' dn' m' hm' =>
    ⟨hFr, { dyn with err := e', d1 := d1', d2 := d2', dn := dn' }, cs, R_pin, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, hfl, h11, h12, h13, h14, h15,
      by unfold lkTypeCheckerMem; fperm hm'⟩⟩

private theorem sfu_diag_slot {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H Fr Δ lps k m}
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m) :
    (∃ old1 R1, (cell64 (cfg.base.tc + 80#64) old1 ⋆ R1) m ∧
      ∀ v' m', (cell64 (cfg.base.tc + 80#64) v' ⋆ R1) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m') ∧
    (∃ old2 R2, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R2) m ∧
      ∀ v' m', (cell64 (cfg.base.tc + 88#64) v' ⋆ R2) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m') ∧
    (∃ old3 R3, (cell64 (cfg.base.tc + 96#64) old3 ⋆ R3) m ∧
      ∀ v' m', (cell64 (cfg.base.tc + 96#64) v' ⋆ R3) m' →
        SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m') := by
  obtain ⟨err, pad, d1, d2, dn, Rd, hdiag, hre⟩ := sfu_diag_upd hm
  have ha80 : cfg.base.tc + 72#64 + 8#64 = cfg.base.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
  have ha88 : cfg.base.tc + 72#64 + 16#64 = cfg.base.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
  have ha96 : cfg.base.tc + 72#64 + 24#64 = cfg.base.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
  unfold lkKernelDiagMem at hdiag; rw [ha80, ha88, ha96] at hdiag
  refine ⟨⟨d1, _, by fperm hdiag, fun v' m' hm' => hre err v' d2 dn m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩,
    ⟨d2, _, by fperm hdiag, fun v' m' hm' => hre err d1 v' dn m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩,
    ⟨dn, _, by fperm hdiag, fun v' m' hm' => hre err d1 d2 v' m' (by
      unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hm')⟩⟩

private theorem sfu_repack_freshRc {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {roots : List (BitVec 64)} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisjA : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hwfH : LkHeapWf H) (hndH : LkHeapNoDanglingH H) (htc : LkHeapTcWf cfg.base.M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
      rcFull cfg.R_env R p))
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H p)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hFrOk : LkFreshRcOk H H' roots)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    H ⊆_heap H' ∧
    SfUnifiedTcInvAt cfg Ψ fvSt H' (fun p => R p + roots.count p, A, F) Δ lps k m' := by
  have hle := lkFreshRcOk_to_heapLe hFrOk
  obtain ⟨hwf', hnd', hmpz', hmpzB', hrc', hRlive'⟩ :=
    lkFreshRcOk_to_lkRcAcc hwfH hndH hmpz hmpzB hrc hRlive hFrOk
  have hsum :
      (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (fun q => R q + roots.count q) p) =
      (fun p => ((rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p) +
        roots.count p) := by
    funext p; unfold rcFull; dsimp only; omega
  refine ⟨hle, sfu_repack_mono hFr hdisjA hle hwf' hnd' (lkFreshRcOk_to_heapTcWf htc hFrOk)
    hmpz' hmpzB' (lkFreshRcOk_to_csSzWf hcs0 hFrOk) hndH (hsum ▸ hRlive')
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega))
    (hsum ▸ hrc') hcs hfl hcompat hndV hch hlp hrlp hm'⟩

private theorem rc_add_singleton_eq (R : BitVec 64 → Nat) (x : BitVec 64) :
    (fun p => R p + [x].count p) = rcAdd1 R x := by
  funext p; unfold rcAdd1
  by_cases h : p = x
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem rc_add_nil_eq (R : BitVec 64 → Nat) :
    (fun p => R p + ([] : List (BitVec 64)).count p) = R := by
  funext p; simp

public section

/-- Public helper: expose `liveName_isNatOp` CPS discharge for `UnivTcCicUnifiedWpNatSub`. -/
theorem sfu_liveName_isNatOp {rt : BitVec 64} {H : LkHeapMap} {nm : BitVec 64} {n : LkName}
    {m : Mem 64} {Q : Post [i32]} (hinv : LkLiveHeapInv rt H m) (hn : LiveNameIn H nm n)
    (hQ : ∀ op : BitVec 32,
      (op = 16#32 → n = lkStrName2 "Nat" "zero") → (op = 1#32 → n = lkStrName2 "Nat" "succ") →
      Q (op, ()) m) :
    lkCps lkNameIsNatOpSpec (nm, ()) Q m := by
  dsimp only [lkCps, lkNameIsNatOpSpec]
  cases n with
  | anonymous =>
    rw [hn, ite_eq_left (by decide)]
    exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
  | num _ _ =>
    rcases hn with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_left (by decide)]
      exact hQ 0#32 (fun h => by cases h) (fun h => by cases h))
  | str pre bs =>
    rcases hn with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine liveName_isStr1_s hinv hpre (by decide) fun isN hN => ?_; dsimp only
      by_cases h0 : isN = 0#32
      · rw [ite_eq_left h0]; exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
      · rw [ite_eq_right h0]
        obtain ⟨pbs, rfl, hpm⟩ := hN h0
        have hpNat : pbs = "Nat".toUTF8.toList := lkBytesMatchU64Le_nat hpm
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        suffices ∀ tbl : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32),
            (∀ l w0 w1 c, (l, w0, w1, c) ∈ tbl → l.toNat + 1 < 2 ^ 64 ∧
              (c = 16#32 → l = 4#64 ∧ w0 = 0x000000006F72657A#64 ∧ w1 = 0#64) ∧
              (c = 1#32 → l = 4#64 ∧ w0 = 0x0000000063637573#64 ∧ w1 = 0#64)) →
            lkStrMatchChain sp tbl Q m from
          this lkNatOpTable (by intro l w0 w1 c hm; simp [lkNatOpTable] at hm; rcases hm with
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ <;> refine ⟨by decide, fun h => ?_, fun h => ?_⟩ <;>
              first | exact ⟨rfl, rfl, rfl⟩ | cases h)
        intro tbl; induction tbl with
        | nil => intro _; exact hQ 0#32 (fun h => by cases h) (fun h => by cases h)
        | cons hd tl ih =>
          rcases hd with ⟨l, w0, w1, c⟩; intro hall
          obtain ⟨hll, hc16, hc1⟩ := hall l w0 w1 c (List.mem_cons_self ..)
          refine liveStr_eqU64Le_s hinv hs hll fun r hr => ?_; dsimp only
          by_cases hr0 : r ≠ 0#32
          · rw [ite_eq_left hr0]
            exact hQ c
              (fun h => by
                obtain ⟨rfl, rfl, rfl⟩ := hc16 h
                have hz := lkBytesMatchU64Le_zero (hr hr0)
                simp [lkStrName2, lkStrName1, hpNat, hz])
              (fun h => by
                obtain ⟨rfl, rfl, rfl⟩ := hc1 h
                have hs' := lkBytesMatchU64Le_succ (hr hr0)
                simp [lkStrName2, lkStrName1, hpNat, hs'])
          · rw [ite_eq_right hr0]
            exact ih fun l' w0' w1' c' hm => hall l' w0' w1' c' (List.mem_cons_of_mem _ hm))

/-! ## 1. State & Env Externs (8 Externs) -/

/-- Exact `lk_tc_set_err` spec transition preserving `SfUnifiedTcInvAt`. -/
theorem sfu_setErr_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k c e1 e2 nm m}
    {Q : Post []}
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, e1, e2, nm, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, hre⟩ := sfu_diag_upd hm
  refine ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, ?_⟩
  by_cases herr : curErr ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (LkHeapLe.refl H) hm
  · rw [ite_eq_right herr]; intro m1 hm1
    have hm1Inv := hre c curE1 curE2 curNm m1 hm1
    have hliveUp : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
        Ha ⊆_heap Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun {Ha Hb x} hle hx =>
      hx.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨ox, hox⟩ =>
        let ⟨ox', hox', _⟩ := hle x ox trivial hox; Or.inr (Or.inr ⟨ox', hox'⟩)
    have doNm : ∀ {Hb : LkHeapMap} {mb : Mem 64}, H ⊆_heap Hb →
        SfUnifiedTcInvAt cfg Ψ fvSt Hb (R, A, F) Δ lps k mb →
        (if nm ≠ 0#64 then
          lkIncSpec (nm, ()) mb
            (fun () m6 => ∃ oldN R6, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R6) m6 ∧
              ∀ m7, (cell64 (cfg.base.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
            (fun _ _ _ _ => False)
         else Q () mb) := fun {Hb mb} hleB hmB => by
      by_cases hnm0 : nm ≠ 0#64
      · rw [ite_eq_left hnm0]
        refine sfu_lk_inc_spec hmB (hliveUp hleB hnm) fun m6 hle6 hm6 => ?_
        have hm6W := sfu_weaken_R (rc_le_add1 R nm) hm6
        obtain ⟨_, _, oldN, R6, h6, hupd6⟩ := sfu_diag_slot hm6W
        exact ⟨oldN, R6, h6, fun m7 hm7 => hQ _ m7 (hleB.trans hle6) (hupd6 nm m7 hm7)⟩
      · rw [ite_eq_right hnm0]; exact hQ Hb mb hleB hmB
    have doE2 : ∀ {Ha : LkHeapMap} {ma : Mem 64}, H ⊆_heap Ha →
        SfUnifiedTcInvAt cfg Ψ fvSt Ha (R, A, F) Δ lps k ma →
        (if e2 ≠ 0#64 then
          lkIncSpec (e2, ()) ma
            (fun () m4 => ∃ old2 R4, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.base.tc + 88#64) e2 ⋆ R4) m5 →
                if nm ≠ 0#64 then
                  lkIncSpec (nm, ()) m5
                    (fun () m6 => ∃ oldN R6, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R6) m6 ∧
                      ∀ m7, (cell64 (cfg.base.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
                    (fun _ _ _ _ => False)
                else Q () m5)
            (fun _ _ _ _ => False)
         else if nm ≠ 0#64 then
          lkIncSpec (nm, ()) ma
            (fun () m4 => ∃ oldN R4, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R4) m4 ∧
              ∀ m5, (cell64 (cfg.base.tc + 96#64) nm ⋆ R4) m5 → Q () m5)
            (fun _ _ _ _ => False)
         else Q () ma) := fun {Ha ma} hleA hmA => by
      by_cases he20 : e2 ≠ 0#64
      · rw [ite_eq_left he20]
        refine sfu_lk_inc_spec hmA (hliveUp hleA he2) fun m4 hle4 hm4 => ?_
        have hm4W := sfu_weaken_R (rc_le_add1 R e2) hm4
        obtain ⟨_, ⟨old2, R4, h4, hupd4⟩, _⟩ := sfu_diag_slot hm4W
        exact ⟨old2, R4, h4, fun m5 hm5 => doNm (hleA.trans hle4) (hupd4 e2 m5 hm5)⟩
      · rw [ite_eq_right he20]; exact doNm hleA hmA
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      refine sfu_lk_inc_spec hm1Inv he1 fun m2 hle2 hm2 => ?_
      have hm2W := sfu_weaken_R (rc_le_add1 R e1) hm2
      obtain ⟨⟨old1, R2, h2, hupd2⟩, _, _⟩ := sfu_diag_slot hm2W
      exact ⟨old1, R2, h2, fun m3 hm3 => doE2 hle2 (hupd2 e1 m3 hm3)⟩
    · rw [ite_eq_right he10]; exact doE2 (LkHeapLe.refl H) hm1Inv

/-- Extern 18 (`setErr_ok`): real compiled `lk_tc_set_err` preserves `SfUnifiedTcInvAt`. -/
theorem sfu_setErr_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k c e1 e2 nm m} {Q : Post []}
    (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q () m') :
    Γ "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (cfg.base.tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False) :=
  hEnv.hSetErr _ _ _ _ (sfu_setErr_spec hm he1 he2 hnm hQ)

theorem sfu_syncEnv_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H Fr Δ lps k m} {Q : Post []}
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m) (hQ : Q () m) :
    lkTcSyncEnvSpec (cfg.base.tc, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
  have h1 : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.2.1) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ Fr.2.2)) m := by fperm hmem
  obtain ⟨mE, mR, hu, hd, hEnv, hmR⟩ := sep_iff.mp h1
  obtain ⟨⟨hne, entries, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, _, _, _, _, hmE⟩, hUpVer, _⟩ := lkEnvLiveMemVerCov_to_ver hEnv
  have hveq : ver = cfg.base.envVer := upCell64_det ⟨_, by fperm hmE⟩ hUpVer; subst hveq
  have hE' : (cell64 (cfg.base.envP + 40#64) cfg.base.envVer ⋆
      (lkEnvStructMem cfg.base.envP entries cap len tomb qi tl ⋆
       cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots))) mE := by fperm hmE
  have hComb := sep_iff.mpr ⟨mE, mR, hu, hd, hE', hmR⟩
  unfold lkTypeCheckerMem at hComb
  let Rsync : Mem 64 → Prop :=
    (lkEnvStructMem cfg.base.envP entries cap len tomb qi tl ⋆
     cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) upGen ⋆
     (if cap = 0#64 then emp else lkEnvEntriesMem entries slots)) ⋆
    LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.2.1) ⋆
    lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
    cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
    cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
    cell64 (cfg.base.tc + 40#64) dyn.lpP ⋆ cell64 (cfg.base.tc + 48#64) dyn.recD ⋆
    cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆ cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
    lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
    cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    region (cfg.base.st + 24#64) 16 ⋆ cs.mem cfg.base.st ⋆ SfUnifiedHooksMem cfg Ψ ⋆ Fr.2.2
  refine ⟨cfg.base.st, cfg.base.envP, cfg.base.envVer,
    lkTcEnvVerTag cfg.base.envP cfg.base.envVer, Rsync, ?_, ?_⟩
  · rw [ite_eq_right hne]; dsimp only [Rsync]; fperm hComb
  · dsimp only; rw [ite_eq_left rfl]; exact hQ

/-- Extern 19 (`syncEnv_ok`): real compiled `lk_tc_sync_env` takes the fast no-op path. -/
theorem sfu_syncEnv_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env} {fvSt H Fr Δ lps k m}
    {Q : Post []} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hQ : ∀ m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q () m') :
    Γ "lk_tc_sync_env" [i64] [] (cfg.base.tc, ()) m Q (fun _ _ _ _ => False) :=
  hEnv.hSyncEnv _ _ _ _ (sfu_syncEnv_spec hm (hQ m hm))

/-- Extern 20 (`isEagerReduce_ok`): real compiled `lk_tc_is_eager_reduce`. -/
theorem sfu_isEagerReduce_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') :
    Γ "lk_tc_is_eager_reduce" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  obtain ⟨hd, fnE, revP, _, _, hhd, _, _, _, hsp, _⟩ := liveExpr_appSpine hinv he
  apply hEnv.hIsEager; dsimp only [lkTcIsEagerReduceSpec]
  refine ⟨hd, revP.length, hsp, ?_⟩; dsimp only
  by_cases hn2 : BitVec.ofNat 64 revP.length ≠ 2#64
  · rw [ite_eq_left hn2]; exact hQ (0#32, ()) m hm
  · rw [ite_eq_right hn2]; refine ⟨hd, revP.length, hsp, ?_⟩
    refine liveExpr_objTag_ctor hinv hhd fun t _ _ h4 _ _ => ?_; dsimp only
    by_cases ht4 : t ≠ 4#32
    · rw [ite_eq_left ht4]; exact hQ (0#32, ()) m hm
    · rw [ite_eq_right ht4]
      obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
      rcases hhd with ⟨nmp, _, hc, hnm, _, _⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
      cases nm with
      | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm
      | num _ _ =>
        rcases hnm with ⟨_, _, hnc, _, _⟩
        rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
        exact liveCtor_objTag hinv hnc (by decide)
          (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm)
      | str pre bs =>
        rcases hnm with ⟨pp, sp, hnc, _, hs⟩
        rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
        refine liveCtor_objTag hinv hnc (by decide) (by
          dsimp only; rw [ite_eq_right (by decide)]
          refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
          dsimp only
          by_cases hp0 : (pp &&& 1#64) = 0#64
          · rw [ite_eq_left hp0]; exact hQ (0#32, ()) m hm
          · rw [ite_eq_right hp0]
            refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
            dsimp only
            exact liveStr_eqU64Le_s hinv hs (by decide) fun r _ => hQ (r, ()) m hm)

/-- Extern 21 (`toProjIdx_ok`): real compiled `lk_tc_to_proj_idx`. -/
theorem sfu_toProjIdx_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k idxNat n m} {Q : Post [i64]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hn : LiveNatIn H idxNat n)
    (hQ : ∀ idx m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (idx ≠ 0xFFFFFFFFFFFFFFFF#64 → idx.toNat = n) → Q (idx, ()) m') :
    Γ "lk_tc_to_proj_idx" [i64] [i64] (idxNat, ()) m Q (fun _ _ _ _ => False) := by
  apply hEnv.hToProj; dsimp only [lkTcToProjIdxSpec]
  exact hQ _ m hm (liveNatIn_toProjIdx hm.to_heapWf hn)

/-- Extern 22 (`checkNatSize_ok`): real compiled `lk_tc_check_nat_size`. -/
theorem sfu_checkNatSize_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k nb m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' → Q r m') :
    Γ "lk_tc_check_nat_size" [i64, i64] [i32] (cfg.base.tc, nb, ()) m Q (fun _ _ _ _ => False) := by
  have hcell : ∃ R0, (cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hcell
  apply hEnv.hChkNat; refine ⟨cfg.base.natMax, R0, hR0, ?_⟩
  by_cases hlt : cfg.base.natMax.ult nb = true
  · rw [ite_eq_left hlt]
    exact sfu_setErr_spec hm (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H' m' hle hm' =>
      hQ (0#32, ()) H' m' hle hm'
  · rw [ite_eq_right hlt]; exact hQ (1#32, ()) H m (LkHeapLe.refl H) hm

/-- Extern 23 (`isQuotInit_ok`): discharges BOTH `lk_env_is_quot_init` AND `lk_sf_env_is_quot_init`
on any `envP` cell matching `st + 16`! -/
theorem sfu_isQuotInit_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k envP m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (henvP : ∃ R4, (cell64 (cfg.base.st + 16#64) envP ⋆ R4) m)
    (hQ : ∀ qi m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (qi ≠ 0#32 → lkenv.quotInit = true) → Q (qi, ()) m') :
    Γ "lk_env_is_quot_init" [i64] [i32] (envP, ()) m Q (fun _ _ _ _ => False) ∧
    Γ "lk_sf_env_is_quot_init" [i64] [i32] (envP, ()) m Q (fun _ _ _ _ => False) := by
  have heq : envP = cfg.base.envP := by
    obtain ⟨R4, h4⟩ := henvP
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    exact Option.some.inj ((loadVal_cell64 h4).symm.trans (loadVal_cell64 (by fperm hmem)))
  subst heq
  have hEL : ∃ F0, (lkEnvLiveMem H cfg.base.envP lkenv ⋆ F0) m := by
    rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    have h1 : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.2.1) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         SfUnifiedHooksMem cfg Ψ ⋆ Fr.2.2)) m := by fperm hmem
    exact ⟨_, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) h1⟩
  obtain ⟨F0, hF0⟩ := hEL
  exact ⟨hEnv.hQuot _ _ _ _ (lkEnvLiveMem_to_isQuotInit hF0 fun qi hqi => hQ qi m hm hqi),
         hEnv.hSfQuot _ _ _ _ (lkEnvLiveMem_to_sfIsQuotInit hF0 fun qi hqi => hQ qi m hm hqi)⟩

/-- Extern 24 (`isStrOfList_ok`): real compiled `lk_is_str_oflist_app`. -/
theorem sfu_isStrOfList_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k s sE m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hs : LiveExprIn H s sE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') :
    Γ "lk_is_str_oflist_app" [i64] [i32] (s, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  apply hEnv.hStrOfList; dsimp only [lkIsStrOfListAppSpec]
  have hsP := liveExpr_ptr_props hs
  rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hsP.1 h0;
                        exact h1 (isTaggedScalar_false_and1 hsP.2.1))]
  refine liveExpr_objTag_ctor hinv hs fun t _ _ _ h5 _ => ?_; dsimp only
  by_cases ht5 : t ≠ 5#32
  · rw [ite_eq_left ht5]; exact hQ (0#32, ()) m hm
  · rw [ite_eq_right ht5]; obtain ⟨f, a, rfl⟩ := h5 (Decidable.of_not_not ht5)
    rcases hs with ⟨fp, _, hc, hf, _⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := fp) (by simp) (by decide) rfl ?_; dsimp only
    have hfP := liveExpr_ptr_props hf
    rw [ite_eq_right (by intro h; rcases h with h0 | h1; exact hfP.1 h0;
                          exact h1 (isTaggedScalar_false_and1 hfP.2.1))]
    refine liveExpr_objTag_ctor hinv hf fun ft _ _ hf4 _ _ => ?_; dsimp only
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft]; exact hQ (0#32, ()) m hm
    · rw [ite_eq_right hft]; obtain ⟨nm, us, rfl⟩ := hf4 (Decidable.of_not_not hft)
      rcases hf with ⟨nmp, usp, hfc, hnm, _, _⟩
      refine liveCtor_ctorGet hinv hfc (i := 1) (v := usp) (by simp) (by decide) rfl ?_; dsimp only
      by_cases hus : (usp &&& 1#64) = 0#64
      · rw [ite_eq_left hus]; exact hQ (0#32, ()) m hm
      · rw [ite_eq_right hus]
        refine liveCtor_ctorGet hinv hfc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
        dsimp only
        cases nm with
        | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm
        | num _ _ =>
          rcases hnm with ⟨_, _, hnc, _, _⟩
          rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
          exact liveCtor_objTag hinv hnc (by decide)
            (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ (0#32, ()) m hm)
        | str pre bs =>
          rcases hnm with ⟨pp, sp, hnc, hpre, hstr⟩
          rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
          refine liveCtor_objTag hinv hnc (by decide) (by
            dsimp only; rw [ite_eq_right (by decide)]
            refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
            refine liveName_isStr1_s hinv hpre (by decide) fun isS _ => ?_; dsimp only
            by_cases hs0' : isS = 0#32
            · rw [ite_eq_left hs0']; exact hQ (0#32, ()) m hm
            · rw [ite_eq_right hs0']
              refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
              dsimp only
              exact liveStr_eqU64Le_s hinv hstr (by decide) fun r _ => hQ (r, ()) m hm)

/-- Extern 25 (`checkLevel_ok`): real compiled `lk_tc_check_level`. -/
theorem sfu_checkLevel_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k u uE m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') :
    Γ "lk_tc_check_level" [i64, i64] [i32] (cfg.base.tc, u, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  have hlpNe : dyn.lpP ≠ 0#64 := by
    cases lps with
    | nil => rw [hlp]; decide
    | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; exact hc.1
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  apply hEnv.hChkLvl
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  rw [ite_eq_right hlpNe]
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, _,
    by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  refine ⟨cfg.base.rtNe, H, uE, lps, allocMapUnion cs.bufLive A, Frest, htc.1, hcs0, hu, hlp,
    hExtFr, by dsimp only [Frest]; fperm hmem, fun undef m1 h0 hne hm1 => ?_⟩
  have hm1Inv : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m1 :=
    ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
      hcs, hfl, hcompat, hndV, hch, hlp, hrlp, by dsimp only [Frest] at hm1; fperm hm1⟩
  dsimp only
  by_cases hu0 : undef = 0#64
  · rw [ite_eq_left hu0]
    exact hQ 1#32 H m1 (LkHeapLe.refl H) hm1Inv fun _ => lkLevelToVLevel_of_paramsIn (h0 hu0)
  · rw [ite_eq_right hu0]
    have hfail : ∀ c e1 e2 nm, LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
        lkCps lkTcSetErrSpec (cfg.base.tc, c, e1, e2, nm, ()) (fun () m2 => Q (0#32, ()) m2) m1 :=
      fun c e1 e2 nm h1 h2 h3 =>
        sfu_setErr_spec (c := c) hm1Inv h1 h2 h3 fun H' m' hle hm' =>
          hQ 0#32 H' m' hle hm' fun h => absurd rfl h
    rcases hne hu0 with rfl | rfl | rfl | hsc | hlive
    · rw [ite_eq_left rfl]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · have h2 : undef ≠ 2#64 := fun h => by rw [h] at hsc; cases hsc
      have h4 : undef ≠ 4#64 := fun h => by rw [h] at hsc; cases hsc
      have h6 : undef ≠ 6#64 := fun h => by rw [h] at hsc; cases hsc
      rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right h6]
      exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl hsc))
    · by_cases h2 : undef = 2#64
      · rw [ite_eq_left h2]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      · rw [ite_eq_right h2]; by_cases h4 : undef = 4#64
        · rw [ite_eq_left h4]
          exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        · rw [ite_eq_right h4]; by_cases h6 : undef = 6#64
          · rw [ite_eq_left h6]
            exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          · rw [ite_eq_right h6]
            exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) hlive

/-! ## 2. Bool / NatZero / StrLit / LitType Soundness under 19-Rule `IsDefEqCastB` & `LkRcAcc` -/

/-- Extern 26 (`isBoolTrue_sound`): real compiled `lk_tc_is_bool_true` → `e' = vBoolCtor true`
under 19-rule `HasTypeCastB`! -/
theorem sfu_isBoolTrue_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e e' m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') :
    Γ "lk_tc_is_bool_true" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  obtain ⟨eE, he, _, _, htr⟩ := hd
  apply hEnv.hBoolT; dsimp only [lkTcIsBoolTrueSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ _ => ?_; dsimp only
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4]; exact hQ 0#32 m hm fun h _ => absurd rfl h
  · rw [ite_eq_right ht4]; obtain ⟨nm, us, rfl⟩ := h4 (Decidable.of_not_not ht4)
    rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_; dsimp only
    cases nm with
    | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h _ => absurd rfl h
    | num _ _ =>
      rcases hnm with ⟨_, _, hnc, _, _⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      exact liveCtor_objTag hinv hnc (by decide)
        (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ 0#32 m hm fun h _ => absurd rfl h)
    | str pre bs =>
      rcases hnm with ⟨pp, sp, hnc, hpre, hs⟩
      rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hnc.2.1]; decide)]
      refine liveCtor_objTag hinv hnc (by decide) (by
        dsimp only; rw [ite_eq_right (by decide)]
        refine liveCtor_ctorGet hinv hnc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
        refine liveName_isStr1_s hinv hpre (by decide) fun isB hB => ?_; dsimp only
        by_cases hb0 : isB = 0#32
        · rw [ite_eq_left hb0]; exact hQ 0#32 m hm fun h _ => absurd rfl h
        · rw [ite_eq_right hb0]; obtain ⟨pbs, rfl, hpm⟩ := hB hb0
          refine liveCtor_ctorGet hinv hnc (i := 1) (v := sp) (by simp) (by decide) rfl ?_
          dsimp only
          refine liveStr_eqU64Le_s hinv hs (by decide) fun r hr =>
            hQ r m hm fun hr0 ⟨A, heT⟩ => ?_
          cases htr with
          | const _ =>
            have h1 := lkBytesMatchU64Le_bool hpm; have h2 := lkBytesMatchU64Le_true (hr hr0)
            have hnmEq : lkNameToVName (.str (.str .anonymous pbs) bs) = vNameBoolTrue := by
              rw [h1, h2]; rfl
            rw [hnmEq] at heT ⊢; rw [hMeta.bool_true_no_us heT]; rfl)

/-- Extern 27 (`isNatZero_sound`): real compiled `lk_tc_is_nat_zero` → `e' = trNatLit 0`. -/
theorem sfu_isNatZero_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e e' m} {Q : Post [i32]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (r ≠ 0#32 → e' = trNatLit 0) → Q (r, ()) m') :
    Γ "lk_tc_is_nat_zero" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := hm.to_heapWf
  obtain ⟨eE, he, _, _, htr⟩ := hd
  apply hEnv.hNatZ; dsimp only [lkTcIsNatZeroSpec]
  refine liveExpr_objTag_ctor hinv he fun t _ _ h4 _ h9 => ?_; dsimp only
  by_cases ht9 : t = 9#32
  · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9; rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := lp) (by simp) (by decide) rfl ?_
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      exact liveCtor_objTag hinv hlc (by decide)
        (by dsimp only; rw [ite_eq_right (by decide)]; exact hQ 0#32 m hm fun h => absurd rfl h)
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) (by
        dsimp only; rw [ite_eq_left rfl]
        refine liveCtor_ctorGet hinv hlc (i := 0) (v := np) (by simp) (by decide) rfl ?_; dsimp only
        refine hQ _ m hm fun hr0 => ?_
        have hnp1 : np = 1#64 :=
          Classical.byContradiction fun h => by rw [ite_eq_right h] at hr0; exact hr0 rfl
        have hn0 : n = 0 := by
          have := liveNatIn_toProjIdx hwfH hn; rw [hnp1] at this; exact (this (by decide)).symm
        subst hn0; cases htr; rfl)
  · rw [ite_eq_right ht9]
    by_cases ht4 : t = 4#32
    · rw [ite_eq_left ht4]; obtain ⟨nm, us, rfl⟩ := h4 ht4
      rcases he with ⟨nmp, usp, hc, hnm, hus, hdb⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
      refine sfu_liveName_isNatOp hinv hnm fun op h16 _ => ?_; dsimp only
      by_cases hop : op = 16#32
      · rw [ite_eq_left hop]; have hnmEq := h16 hop
        refine liveCtor_ctorGet hinv hc (i := 1) (v := usp) (by simp) (by decide) rfl ?_; dsimp only
        refine hQ _ m hm fun hr0 => ?_
        have hsc : (usp &&& 1#64) ≠ 0#64 :=
          Classical.byContradiction fun h => by rw [ite_eq_right h] at hr0; exact hr0 rfl
        have husNil : us = [] := by
          cases us with
          | nil => rfl
          | cons _ _ =>
            rcases hus with ⟨_, _, huc, _, _⟩
            exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
        subst hnmEq; subst husNil; cases htr with
        | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
      · rw [ite_eq_right hop]; exact hQ 0#32 m hm fun h => absurd rfl h
    · rw [ite_eq_right ht4]; exact hQ 0#32 m hm fun h => absurd rfl h

/-- Extern 28 (`strLitToCtor_sound`): real compiled `lk_str_lit_to_ctor` via
`lkFreshRcOk_to_lkRcAcc`, returning `(if r = 0 then R else rcAdd1 R r, A, F)` with 19-rule
`IsDefEqCastB`! -/
theorem sfu_strLitToCtor_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e e' Aty m} {Q : Post [i64]} (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (r, ()) m') :
    Γ "lk_str_lit_to_ctor" [i64, i64] [i64] (cfg.base.rt, e, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨eE, he, _, _, htr⟩ := hd
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  apply hEnv.hStrToCtor
  refine ⟨H, eE, allocMapUnion cs.bufLive A, Frest, htc.1, hcs0, he, hExtFr,
    by dsimp only [Frest]; fperm hmem, fun r H' m' hFr' hm' hr => ?_⟩
  obtain ⟨hle, hm'Inv⟩ := sfu_repack_freshRc hFr hdisjA hwfH hndH htc hmpz hmpzB hcs0 hrc hRlive
    hcs hfl hcompat hndV hch hlp hrlp hFr' (by dsimp only [Frest] at hm'; fperm hm')
  have hR' : (fun p => R p + (if r = 0#64 then [] else [r]).count p) =
      (if r = 0#64 then R else rcAdd1 R r) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0, ite_eq_left hr0]; exact rc_add_nil_eq R
    · rw [ite_eq_right hr0, ite_eq_right hr0]; exact rc_add_singleton_eq R r
  rw [hR'] at hm'Inv
  refine hQ r H' m' hle hm'Inv fun hr0 => ?_
  obtain ⟨bs, rfl, hliveR⟩ := hr hr0
  cases htr
  have hfold : ∀ (cps : List Nat) (acc : LkExpr), lkExprNoProj acc → lkExprLC acc →
      let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero])
        (.const (lkStrName1 "Char") [])
      let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
      let res := cps.foldr
        (fun cp a => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) a) acc
      lkExprNoProj res ∧ lkExprLC res := by
    intro cps acc hnp hlc; induction cps with
    | nil => exact ⟨hnp, hlc⟩
    | cons _ tl ih =>
      exact ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ih.1⟩,
        (lkExprLC_app_iff _ _).mpr
          ⟨(lkExprLC_app_iff _ _).mpr ⟨(lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩,
            (lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩⟩, ih.2⟩⟩
  have hfl := hfold (lkUtf8CodePoints bs)
    (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))
    ⟨trivial, trivial⟩ ((lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩)
  have hnp : lkExprNoProj (lkStrLitToCtorPure bs) := ⟨trivial, hfl.1⟩
  have hlc : lkExprLC (lkStrLitToCtorPure bs) := (lkExprLC_app_iff _ _).mpr ⟨rfl, hfl.2⟩
  exact ⟨trStrLit bs,
    ⟨lkStrLitToCtorPure bs, hliveR, hlc, trExprCohSub_of_noProj hnp, trExprS_lkStrLitToCtorPure bs⟩,
    heT⟩

/-- Extern 29 (`litType_ok`): real compiled `lk_lit_type` via `lkFreshRcOk_to_lkRcAcc` returning
`(if ty = 0 then R else rcAdd1 R ty, A, F)` with 19-rule `TcInferPostCastB`! -/
theorem sfu_litType_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k lit l m} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hl : LiveLitIn H lit l)
    (hHasNat : (∃ n, l = .natVal n) → env.constants vNameNat ≠ none)
    (hHasStr : (∃ bs, l = .strVal bs) → env.constants vNameString ≠ none)
    (hQ : ∀ ty H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if ty = 0#64 then R else rcAdd1 R ty, A, F) Δ lps k m' →
      (ty ≠ 0#64 → TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') :
    Γ "lk_lit_type" [i64, i64] [i64] (cfg.base.rt, lit, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  have hcl := hMeta.castMeta.metaCast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    hMeta.castMeta.curIdx_lt
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hmExt0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive A) ⋆ Frest) m := by dsimp only [Frest]; fperm hmem
  have hFr0 : LkFreshRcOk H H [] := lkFreshRcOk_init hmExt0
  have hRepack0 : ∀ {H' : LkHeapMap} {m' : Mem 64}, LkFreshRcOk H H' [] →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m' →
      H ⊆_heap H' ∧ SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' := fun hFr' hm' => by
    obtain ⟨hle, hi⟩ := sfu_repack_freshRc hFr hdisjA hwfH hndH htc hmpz hmpzB hcs0 hrc hRlive
      hcs hfl hcompat hndV hch hlp hrlp hFr' (by dsimp only [Frest] at hm'; fperm hm')
    rw [rc_add_nil_eq] at hi; exact ⟨hle, hi⟩
  have hRepack1 : ∀ {ty : BitVec 64} {H' : LkHeapMap} {m' : Mem 64}, LkFreshRcOk H H' [ty] →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m' →
      H ⊆_heap H' ∧ SfUnifiedTcInvAt cfg Ψ fvSt H' (rcAdd1 R ty, A, F) Δ lps k m' :=
    fun hFr' hm' => by
      obtain ⟨hle, hi⟩ := sfu_repack_freshRc hFr hdisjA hwfH hndH htc hmpz hmpzB hcs0 hrc hRlive
        hcs hfl hcompat hndV hch hlp hrlp hFr' (by dsimp only [Frest] at hm'; fperm hm')
      rw [rc_add_singleton_eq] at hi; exact ⟨hle, hi⟩
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, l = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, l = .strVal sbs ∧ tag = 1#32)) →
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs0 : List RegionEntry) (live0 : AllocMap) (rm0 : LkRtMeta) (R0 : Mem 64 → Prop),
        (MultiHeapInv cfg.base.rt regs0 live0 ⋆ lkRtMetaMem cfg.base.rt rm0 ⋆ R0) m ∧
        (∀ m1, MultiMayOom regs0 total →
          (MultiHeapInv cfg.base.rt regs0 live0 ⋆ lkRtMetaMem cfg.base.rt rm0 ⋆ R0) m1 →
          Q (0#64, ()) m1) ∧
        (∀ s regs1 capS m2, SameRegionsGeom regs0 regs1 → s ≠ 0#64 → s.toNat % 16 = 0 →
          isTaggedScalar s = false → total ≤ capS → capS = allocCap total → 16 ≤ capS →
          capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live0 s = none →
          (MultiHeapInv cfg.base.rt regs1 (live0.insert s capS) ⋆
           lkRtMetaMem cfg.base.rt
             { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R0) m2 →
          lkCps lkNameMkStrExtSpec (cfg.base.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps lkExprMkConstExtSpec (cfg.base.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmExt0
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 hgeom hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · exact hQ 0#64 H m1 (LkHeapLe.refl H)
        (by rw [ite_eq_left rfl]; exact (hRepack0 hFr0 (hKeep regs m1 (sameRegionsGeom_refl regs)
          hm1)).2) fun h => absurd rfl h
    let bs := lkLitTypeBytes tag
    let strObj := lkFreshAsciiStrObj bs capS
    have hpayWf : strObj.pay.Wf strObj.hdr capS := by
      dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
      exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
    have hm2' : (MultiHeapInv cfg.base.rt regs1 (live.insert s capS) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s strObj.hdr ⋆ strObj.pay.atPtr s capS ⋆ R0) m2 := by
      dsimp only [strObj, LkHeapObj.atPtr] at hm2 ⊢; fperm hm2
    obtain ⟨hHs, hm2Ext⟩ := hIns s capS regs1 m2 strObj.hdr strObj.pay hgeom hsNe hsAl hsNs
      (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide) hnone hpayWf rfl hm2'
    have hFrS : LkFreshRcOk H (H.insert s strObj) [s] :=
      lkFreshRcOk_alloc (eo := strObj)
        (by simpa [strObj, lkFreshAsciiStrObj, LkObjPayload.children] using hFr0)
        hHs hsNe hsNs rfl
        (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    have hStrLive : LiveStrIn (H.insert s strObj) s bs :=
      ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
        Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
          by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
    have hFrS' : LkFreshRcOk H (H.insert s strObj) [1#64, s] :=
      lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrS
    refine lkFresh_nameMkStr_step hExtFr hFrS' (pre := .anonymous) rfl hStrLive hm2Ext
      fun nm H1 m3 hres1 => ?_; dsimp only
    rcases hres1 with ⟨rfl, hFr1, hm3⟩ | ⟨hnm0, _, hFr1, hNm1, hm3⟩
    · rw [ite_eq_left rfl]
      obtain ⟨hle1, hm3Inv⟩ := hRepack0 hFr1 hm3
      exact hQ 0#64 H1 m3 hle1 (by rw [ite_eq_left rfl]; exact hm3Inv) fun h => absurd rfl h
    · rw [ite_eq_right hnm0]
      have hFr1' : LkFreshRcOk H H1 [nm, 1#64] :=
        lkFreshRcOk_perm (lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1)
          fun q => by simp only [List.count_cons]; omega
      refine lkFresh_exprMkConst_step hExtFr (lkFreshRcOk_to_csSzWf hcs0 hFr1') hFr1' hNm1
        (us := []) rfl (fun _ h => nomatch h) hm3 fun ty H2 m4 hres2 => ?_
      rcases hres2 with ⟨rfl, hFr2, hm4⟩ | ⟨hty0, _, hFr2, hTy2, _, hm4⟩
      · obtain ⟨hle2, hm4Inv⟩ := hRepack0 hFr2 hm4
        exact hQ 0#64 H2 m4 hle2 (by rw [ite_eq_left rfl]; exact hm4Inv) fun h => absurd rfl h
      · obtain ⟨hle2, hm4Inv⟩ := hRepack1 hFr2 hm4
        refine hQ ty H2 m4 hle2 (by rw [ite_eq_right hty0]; exact hm4Inv) fun _ => ?_
        rcases hlt with ⟨n0, hlEq, rfl⟩ | ⟨bs0, hlEq, rfl⟩
        · have hNat := hHasNat ⟨n0, hlEq⟩
          obtain ⟨u, hBu, huT⟩ := hMeta.nat_type hNat v
          have hTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (trNatLit n0) (.const vNameNat []) :=
            hasTypeCastB_lift_closed0 hcl hcur (hMeta.nat_lit_ty hNat n0 v)
              (by simp [VExpr.ClosedN])
          have hSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (.const vNameNat []) (.sort u) :=
            hasTypeCastB_lift_closed0 hcl hcur huT (by simp [VExpr.ClosedN])
          have hBsNat : lkLitTypeBytes 0#32 = "Nat".toUTF8.toList := by
            rw [byteArray_toList_eq_data_toList]; decide
          have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 0#32)) = vNameNat := by
            rw [hBsNat]; rfl
          have hTrC : TrExprS env lkenv lps Δ
              (.const (.str .anonymous (lkLitTypeBytes 0#32)) []) (.const vNameNat []) := by
            rw [← hNmEq]; exact .const rfl
          rw [hlEq]
          exact ⟨.const (.str .anonymous (lkLitTypeBytes 0#32)) [], trNatLit n0, .const vNameNat [],
            u, hTy2, rfl, trExprCohSub_of_noProj trivial, .lit hTrC hTy, .lit, hTrC, hTy, hBu,
            hSort⟩
        · have hStr := hHasStr ⟨bs0, hlEq⟩
          obtain ⟨u, hBu, huT⟩ := hMeta.str_type hStr v
          have hTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (trStrLit bs0) (.const vNameString []) :=
            hasTypeCastB_lift_closed0 hcl hcur (hMeta.str_lit_ty hStr bs0 v)
              (by simp [VExpr.ClosedN])
          have hSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (.const vNameString []) (.sort u) :=
            hasTypeCastB_lift_closed0 hcl hcur huT (by simp [VExpr.ClosedN])
          have hBsStr : lkLitTypeBytes 1#32 = "String".toUTF8.toList := by
            rw [byteArray_toList_eq_data_toList]; decide
          have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 1#32)) = vNameString := by
            rw [hBsStr]; rfl
          have hTrC : TrExprS env lkenv lps Δ
              (.const (.str .anonymous (lkLitTypeBytes 1#32)) []) (.const vNameString []) := by
            rw [← hNmEq]; exact .const rfl
          rw [hlEq]
          exact ⟨.const (.str .anonymous (lkLitTypeBytes 1#32)) [], trStrLit bs0,
            .const vNameString [], u, hTy2, rfl, trExprCohSub_of_noProj trivial, .lit hTrC hTy,
            .lit, hTrC, hTy, hBu, hSort⟩
  apply hEnv.hLitTy; dsimp only [lkLitTypeLiveSpec]
  cases l with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 0#32 (Or.inl ⟨n, rfl, rfl⟩))
  | strVal sbs =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 1#32 (Or.inr ⟨sbs, rfl, rfl⟩))

/-! ## 3. 19-Rule `LiveVLCtxChainWfCastB` LocalCtx Externs (3 Externs) -/

/-- Lift `LiveVLCtxChainWfCastB` into `lkLctxChainAt` with full 19-rule `HasTypeCastB` and
`TrExprCohSub` at the outer context `⟨es⟩`! -/
theorem liveVLCtxChainWfCastB_to_chainAt {InBound bud env oc lkenv lps v rt H m}
    (hinv : LkLiveHeapInv rt H m) (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    ∀ {head : BitVec 64} {es : List (Option LkName × VLocalDecl)},
      VLCtx.FVarsNodup es →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H head es →
      ∃ nodes : List LkLctxNode, lkLctxChainAt (LiveNatIn H) m nodes head ∧
        (∀ nd ∈ nodes, nd.hashVal = nd.fvarName.hash ∧ nd.declPtr ≠ 0#64) ∧
        (∀ id d, lkLctxChainLookup id.hash id nodes = d → d ≠ 0#64 →
          ∃ (hdr : LeanObjHdr) (typ : BitVec 64) (tyE : LkExpr) (e' ty' : VExpr) (u : VLevel),
            isTaggedScalar d = false ∧ (∃ R, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m) ∧
            (∃ R, (cell64 (d + 32#64) typ ⋆ R) m) ∧ LiveExprIn H typ tyE ∧
            lkExprLC tyE ∧
            (∀ pref, VLCtx.FVarsNodup (pref ++ es) →
              TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ es⟩ tyE) ∧
            vLCtxLookupFVar es id = some e' ∧
            TrExprS env lkenv lps ⟨es⟩ tyE ty' ∧
            HasTypeCastB InBound bud env oc lps.length v (vLCtxToVCtx es) e' ty' ∧
            InBound (u.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v (vLCtxToVCtx es) ty' (.sort u) ∧
            (hdr.tag = 1#8 → ∃ (valp : BitVec 64) (valE : LkExpr),
              (∃ R, (cell64 (d + 40#64) valp ⋆ R) m) ∧ LiveExprIn H valp valE ∧
              lkExprLC valE ∧
              (∀ pref, VLCtx.FVarsNodup (pref ++ es) →
                TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ es⟩ valE) ∧
              TrExprS env lkenv lps ⟨es⟩ valE e')) := by
  intro head es hnd hch
  induction es generalizing head with
  | nil =>
    exact ⟨[], Or.inr (by rw [hch]; decide), (fun _ h => by cases h),
      (fun _ _ hlu hne => by simp [lkLctxChainLookup] at hlu; exact absurd hlu.symm hne)⟩
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u,
        hc, hdc, _, hfid, _, htyE, rfl, htyBvr, htyCoh, htyTr, hBu, htySort, hrest⟩
      rcases hnd with ⟨hFresh, hndR⟩
      obtain ⟨nodesR, hchR, hmetaR, hsemR⟩ := ih hndR hrest
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl, bytes_u64_at24_s] at hmNode
      obtain ⟨dhdr, F2, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
      let nd : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
      refine ⟨nd :: nodesR,
        ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmDecl⟩,
          liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hchR⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hdc.1⟩) (hmetaR x),
        fun id d hlu hne => ?_⟩
      unfold lkLctxChainLookup at hlu; dsimp only [nd] at hlu
      have hLift1 : ∀ {e1 e2 T : VExpr},
          IsDefEqCastB InBound bud env oc lps.length v (vLCtxToVCtx rest) e1 e2 T →
          IsDefEqCastB InBound bud env oc lps.length v (ty' :: vLCtxToVCtx rest)
            (e1.liftN 1 0) (e2.liftN 1 0) (T.liftN 1 0) :=
        fun h => IsDefEqCastB.liftN hcl hcur (CtxLift.zero (Δ := [ty']) rfl) h
      by_cases hfidEq : fid = id
      · subst hfidEq; rw [ite_eq_left rfl, ite_eq_left (beq_self_eq_true fid)] at hlu; subst hlu
        have hdtag0 : dhdr.tag = 0#8 := BitVec.eq_of_toNat_eq hdtag
        exact ⟨dhdr, typ, tyE, .bvar 0, ty'.liftN 1 0, u, hdc.2.1, ⟨_, by fperm hmDecl⟩,
          ⟨_, by fperm hmDecl⟩, htyE, htyBvr,
          (fun pref hp => by
            have h1 := htyCoh (pref ++ [(some fid, .vlam ty')]) (by simpa using hp)
            simpa using h1),
          by simp [vLCtxLookupFVar], trExprS_weaken_lam hcl hFresh htyBvr htyTr,
          .bvar .zero, hBu, hLift1 htySort, fun ht1 => by rw [hdtag0] at ht1; cases ht1⟩
      · have hluR : lkLctxChainLookup id.hash id nodesR = d := by
          by_cases hh : fid.hash = id.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [beq_false_of_ne hfidEq])] at hlu; exact hlu
          · rw [ite_eq_right hh] at hlu; exact hlu
        obtain ⟨hdr', typ', tyE', eR, tyR, uR, hsc', hmH', hmT', htyE', htyBvr', hcohR, hfvR,
          htrR, hTR, hBuR, hSR, hletR⟩ := hsemR id d hluR hne
        exact ⟨hdr', typ', tyE', eR.liftN 1 0, tyR.liftN 1 0, uR, hsc', hmH', hmT', htyE', htyBvr',
          (fun pref hp => by
            have h1 := hcohR (pref ++ [(some fid, .vlam ty')]) (by simpa using hp)
            simpa using h1),
          by simp [vLCtxLookupFVar, beq_false_of_ne hfidEq, hfvR],
          trExprS_weaken_lam hcl hFresh htyBvr' htrR, hLift1 hTR, hBuR, hLift1 hSR,
          fun ht1 => let ⟨vp, vE, hmV, hvE, hvB, hvCoh, hvT⟩ := hletR ht1
            ⟨vp, vE, hmV, hvE, hvB,
              (fun pref hp => by
                have h1 := hvCoh (pref ++ [(some fid, .vlam ty')]) (by simpa using hp)
                simpa using h1),
              trExprS_weaken_lam hcl hFresh hvB hvT⟩⟩
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u,
        hc, hdc, _, hfid, _, htyE, hvalE, rfl, htyBvr, hvalBvr, htyCoh, hvalCoh, htyTr, hvalTr,
        hBu, htySort, hvalT, hrest⟩
      rcases hnd with ⟨hFresh, hndR⟩
      obtain ⟨nodesR, hchR, hmetaR, hsemR⟩ := ih hndR hrest
      obtain ⟨chdr, F1, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl, bytes_u64_at24_s] at hmNode
      obtain ⟨dhdr, F2, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
      rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
        show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
        show dp + 32#64 + 8 = dp + 40#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
      let nd : LkLctxNode := ⟨dp, fid.hash, fidp, fid⟩
      refine ⟨nd :: nodesR,
        ⟨hc.1, hc.2.1, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmNode⟩, ⟨_, by fperm hmDecl⟩,
          liveNameIn_to_lkNameMemAt hinv hfid, np, _, by fperm hmNode, hchR⟩,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨rfl, hdc.1⟩) (hmetaR x),
        fun id d hlu hne => ?_⟩
      unfold lkLctxChainLookup at hlu; dsimp only [nd] at hlu
      by_cases hfidEq : fid = id
      · subst hfidEq; rw [ite_eq_left rfl, ite_eq_left (beq_self_eq_true fid)] at hlu; subst hlu
        have hmVal : ∃ R, (cell64 (dp + 40#64) valp ⋆ R) m :=
          ⟨LeanObjHdr.bytesRep.atPtr dp dhdr ⋆ cell64 (dp + 8#64) idxp ⋆
            cell64 (dp + 16#64) fidp ⋆ cell64 (dp + 24#64) unp ⋆ cell64 (dp + 32#64) typ ⋆
            bytes (dp + BitVec.ofNat 64 (8 + [idxp, fidp, unp, typ, valp].length * 8)) [] ⋆ F2,
            by fperm hmDecl⟩
        exact ⟨dhdr, typ, tyE, val', ty', u, hdc.2.1, ⟨_, by fperm hmDecl⟩,
          ⟨_, by fperm hmDecl⟩, htyE, htyBvr,
          (fun pref hp => by
            have h1 := htyCoh (pref ++ [(some fid, .vlet ty' val')]) (by simpa using hp)
            simpa using h1),
          by simp [vLCtxLookupFVar], trExprS_weaken_let hFresh htyBvr htyTr, hvalT, hBu, htySort,
          fun _ => ⟨valp, valE, hmVal, hvalE, hvalBvr,
            (fun pref hp => by
              have h1 := hvalCoh (pref ++ [(some fid, .vlet ty' val')]) (by simpa using hp)
              simpa using h1),
            trExprS_weaken_let hFresh hvalBvr hvalTr⟩⟩
      · have hluR : lkLctxChainLookup id.hash id nodesR = d := by
          by_cases hh : fid.hash = id.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [beq_false_of_ne hfidEq])] at hlu; exact hlu
          · rw [ite_eq_right hh] at hlu; exact hlu
        obtain ⟨hdr', typ', tyE', eR, tyR, uR, hsc', hmH', hmT', htyE', htyBvr', hcohR, hfvR,
          htrR, hTR, hBuR, hSR, hletR⟩ := hsemR id d hluR hne
        exact ⟨hdr', typ', tyE', eR, tyR, uR, hsc', hmH', hmT', htyE', htyBvr',
          (fun pref hp => by
            have h1 := hcohR (pref ++ [(some fid, .vlet ty' val')]) (by simpa using hp)
            simpa using h1),
          by simp [vLCtxLookupFVar, beq_false_of_ne hfidEq, hfvR],
          trExprS_weaken_let hFresh htyBvr' htrR, hTR, hBuR, hSR,
          fun ht1 => let ⟨vp, vE, hmV, hvE, hvB, hvCoh, hvT⟩ := hletR ht1
            ⟨vp, vE, hmV, hvE, hvB,
              (fun pref hp => by
                have h1 := hvCoh (pref ++ [(some fid, .vlet ty' val')]) (by simpa using hp)
                simpa using h1),
              trExprS_weaken_let hFresh hvB hvT⟩⟩

private theorem liveVLCtxChainWf_decl_type_ctor_u {rt : BitVec 64} {env : SpecVEnv} {lkenv : LkEnv}
    {lps : List LkName} {H : LkHeapMap} {m : Mem 64} (hinv : LkLiveHeapInv rt H m) :
    ∀ {head : BitVec 64} {es : List (Option LkName × VLocalDecl)} {nodes : List LkLctxNode},
      LiveVLCtxChainWf env lkenv lps H head es → lkLctxChainAt (LiveNatIn H) m nodes head →
      ∀ id d, lkLctxChainLookup id.hash id nodes = d → d ≠ 0#64 →
        ∃ (tag : Nat) (objs : List (BitVec 64)) (sc : List UInt8) (hi : 3 < objs.length),
          LkTwoZoneCtor H LkPersistMap.empty d tag objs sc ∧
          (∃ R, (cell64 (d + 32#64) (objs[3]'hi) ⋆ R) m) := by
  intro head es nodes hch hAt
  induction es generalizing head nodes with
  | nil =>
    intro id d hlu hne; cases nodes with
    | nil => simp [lkLctxChainLookup] at hlu; exact absurd hlu.symm hne
    | cons _ _ =>
      dsimp only [lkLctxChainAt] at hAt; rw [hch] at hAt; exact absurd hAt.2.1 (by decide)
  | cons entry rest ih =>
    rcases entry with ⟨fv?, decl⟩
    cases decl with
    | vlam ty' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi,
        hc, hdc, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨_, _, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl] at hmNode
      cases nodes with
      | nil =>
        dsimp only [lkLctxChainAt] at hAt
        rcases hAt with h0 | hsc
        · exact absurd h0 hc.1
        · rw [hc.2.1] at hsc; cases hsc
      | cons nd tl =>
        rcases hAt with ⟨_, _, _, ⟨R2, hR2⟩, _, _, nxt, R4, hR4, htl⟩
        have hdpEq : nd.declPtr = dp :=
          Option.some.inj ((loadVal_cell64 hR2).symm.trans (loadVal_cell64 (by fperm hmNode)))
        have hnpEq : nxt = np :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmNode)))
        intro id d hlu hne; dsimp only [lkLctxChainLookup] at hlu
        by_cases hhit : nd.hashVal = id.hash
        · rw [ite_eq_left hhit] at hlu
          by_cases hnm : (nd.fvarName == id) = true
          · rw [ite_eq_left hnm] at hlu; subst hlu; subst hdpEq
            obtain ⟨R, hcell⟩ := liveCtor_field_cell64 hinv hdc (i := 3) (by simp)
            exact ⟨0, [idxp, fidp, unp, typ], [bi.toU8.toNat.toUInt8], by simp, hdc, ⟨R, hcell⟩⟩
          · rw [ite_eq_right hnm] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
        · rw [ite_eq_right hhit] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
    | vlet ty' val' =>
      rcases hch with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE,
        hc, hdc, _, _, _, _, _, _, _, _, _, _, hrest⟩
      obtain ⟨_, _, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show head + 8#64 + 8 = head + 16#64 by rw [BitVec.add_assoc]; rfl] at hmNode
      cases nodes with
      | nil =>
        dsimp only [lkLctxChainAt] at hAt
        rcases hAt with h0 | hsc
        · exact absurd h0 hc.1
        · rw [hc.2.1] at hsc; cases hsc
      | cons nd tl =>
        rcases hAt with ⟨_, _, _, ⟨R2, hR2⟩, _, _, nxt, R4, hR4, htl⟩
        have hdpEq : nd.declPtr = dp :=
          Option.some.inj ((loadVal_cell64 hR2).symm.trans (loadVal_cell64 (by fperm hmNode)))
        have hnpEq : nxt = np :=
          Option.some.inj ((loadVal_cell64 hR4).symm.trans (loadVal_cell64 (by fperm hmNode)))
        intro id d hlu hne; dsimp only [lkLctxChainLookup] at hlu
        by_cases hhit : nd.hashVal = id.hash
        · rw [ite_eq_left hhit] at hlu
          by_cases hnm : (nd.fvarName == id) = true
          · rw [ite_eq_left hnm] at hlu; subst hlu; subst hdpEq
            obtain ⟨R, hcell⟩ := liveCtor_field_cell64 hinv hdc (i := 3) (by simp)
            exact ⟨1, [idxp, fidp, unp, typ, valp], [], by simp, hdc, ⟨R, hcell⟩⟩
          · rw [ite_eq_right hnm] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne
        · rw [ite_eq_right hhit] at hlu; exact ih hrest (hnpEq ▸ htl) id d hlu hne

private theorem sfu_lctxFindDeclFvar_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H Fr Δ lps k e eE m}
    {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ d,
      (d ≠ 0#64 → ∃ (id : LkName) (hdr : LeanObjHdr) (typ : BitVec 64) (tyE : LkExpr)
        (e' ty' : VExpr) (u : VLevel),
        eE = .fvar id ∧ isTaggedScalar d = false ∧ (∃ R, (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m) ∧
        (∃ R, (cell64 (d + 32#64) typ ⋆ R) m) ∧
        (∃ tag objs sc, ∃ hi : 3 < objs.length, LkTwoZoneCtor H LkPersistMap.empty d tag objs sc ∧
          objs[3]'hi = typ) ∧
        LiveExprIn H typ tyE ∧ lkExprLC tyE ∧
        TrExprCohSub InBound bud env oc lkenv lps v Δ tyE ∧
        vLCtxLookupFVar Δ.entries id = some e' ∧
        TrExprS env lkenv lps Δ tyE ty' ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' ty' ∧
        InBound (u.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx ty' (.sort u) ∧
        (hdr.tag = 1#8 → ∃ (valp : BitVec 64) (valE : LkExpr),
          (∃ R, (cell64 (d + 40#64) valp ⋆ R) m) ∧ LiveExprIn H valp valE ∧
          lkExprLC valE ∧ TrExprCohSub InBound bud env oc lkenv lps v Δ valE ∧
          TrExprS env lkenv lps Δ valE e')) → Q (d, ()) m) :
    lkLctxFindDeclFvarSpec (cfg.base.tc + 8#64, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := hm.to_heapWf
  rcases hm with ⟨_, dyn, cs, R_pin, _, _, _, htc, _, _, _, _, _, _, _, _, hndV, hch, _, _, hmem⟩
  have heP := liveExpr_ptr_props he
  dsimp only [lkLctxFindDeclFvarSpec]
  have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true) := by
    intro h; rcases h with h0 | h1 | h2
    · exact cfg.base.tc8Ne h0
    · exact heP.1 h1
    · rw [heP.2.1] at h2; cases h2
  rw [ite_eq_right hnotBad]
  cases eE with
  | fvar id =>
    rcases he with ⟨fidp, hc, hfid⟩
    obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
    have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
    refine ⟨hdr, _, by fperm hmE, ?_⟩
    rw [ite_eq_right (by rw [htag1]; decide)]
    obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
    refine ⟨fidp, F1, hfidCell, ?_⟩
    have hfidNe : fidp ≠ 0#64 := by
      cases id with
      | anonymous => rw [hfid]; decide
      | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
      | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
    dsimp only [lkLctxFindDeclSpec]
    rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hfidNe)]
    obtain ⟨nodes, hchainAt, _, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt hinv
      hMeta.castMeta.metaCast.closed hMeta.castMeta.curIdx_lt hndV hch
    have hlcMem : ∃ Rctx,
        (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
      unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
    obtain ⟨Rctx, hRctx⟩ := hlcMem
    refine ⟨LiveNatIn H, id, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
      lkNatPairCompat_of_liveHeapInv hinv htc.1, lkNameMemAt_det_of_wf hwfH,
      liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
    refine hQ (lkLctxChainLookup id.hash id nodes) fun hne => ?_
    obtain ⟨dhdr, typ, tyE, e', ty', u, hdNs, hdHdr, ⟨Rt0, hdTyp⟩, htyLive, htyBvr, htyCoh, hlu,
      htyTr, heT, hBu, htySort, hlet⟩ := hsem id _ rfl hne
    obtain ⟨dtag, dobjs, dsc, dhi, hdc, ⟨Rt1, hdTyp1⟩⟩ :=
      liveVLCtxChainWf_decl_type_ctor_u hinv (liveVLCtxChainWfCastB_to_chainWf hch)
        hchainAt id _ rfl hne
    have htypEq : dobjs[3]'dhi = typ :=
      Option.some.inj ((loadVal_cell64 hdTyp1).symm.trans (loadVal_cell64 hdTyp))
    exact ⟨id, dhdr, typ, tyE, e', ty', u, rfl, hdNs, hdHdr, ⟨Rt0, hdTyp⟩,
      ⟨dtag, dobjs, dsc, dhi, hdc, htypEq⟩, htyLive, htyBvr, htyCoh [] (by simpa using hndV),
      hlu, htyTr, heT, hBu, htySort, fun ht1 =>
        let ⟨vp, vE, hmV, hvE, hvB, hvCoh, hvT⟩ := hlet ht1
        ⟨vp, vE, hmV, hvE, hvB, hvCoh [] (by simpa using hndV), hvT⟩⟩
  | bvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    have hct : ∃ tag objs sc, tag ≠ 1 ∧ LkTwoZoneCtor H LkPersistMap.empty e tag objs sc := by
      first
      | (rcases he with ⟨_, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
      | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, by decide, hc⟩)
    obtain ⟨tag, objs, sc, ht1, hc⟩ := hct
    obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
    have hne1 : hdr.tag ≠ 1#8 := fun h => ht1 (by rw [← htag, h]; rfl)
    exact ⟨hdr, _, by fperm hmE, by rw [ite_eq_left hne1]; exact hQ 0#64 fun h => absurd rfl h⟩

/-- Extern 31 (`isLetFvar_ok`): real compiled `lk_lctx_is_let_fvar`. -/
theorem sfu_isLetFvar_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' → Q r m') :
    Γ "lk_lctx_is_let_fvar" [i64, i64] [i32] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hEnv.hIsLet; dsimp only [lkLctxIsLetFvarSpec]
  refine sfu_lctxFindDeclFvar_spec hMeta hm he fun d hd => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]; exact hQ (0#32, ()) m hm
  · rw [ite_eq_right hd0]
    obtain ⟨_, hdr, _, _, _, _, _, _, hdNs, ⟨Rh, hmH⟩, _⟩ := hd hd0
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
    exact ⟨hdr, Rh, hmH, hQ _ m hm⟩

/-- Extern 32 (`lctxFindDeclFvar_ok`): real compiled `lk_lctx_find_decl_fvar` + `lk_ctor_get(d, 3)`
returns full 19-rule `TcInferPostCastB ... (.fvar id) ty`! -/
theorem sfu_lctxFindDeclFvar_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e id m} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e (.fvar id))
    (hQ : ∀ d m', SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m' →
      (d ≠ 0#64 → ∀ k1 m1 (Q1 : Post [i64]), SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k1 m1 →
        (∀ ty m2, SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k1 m2 →
          TcInferPostCastB InBound bud env oc lkenv lps v H Δ (.fvar id) ty → Q1 (ty, ()) m2) →
        Γ "lk_ctor_get" [i64, i32] [i64] (d, 3#32, ()) m1 Q1 (fun _ _ _ _ => False)) →
      Q (d, ()) m') :
    Γ "lk_lctx_find_decl_fvar" [i64, i64] [i64] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  apply hEnv.hFindFvar
  refine sfu_lctxFindDeclFvar_spec hMeta hm he fun d hd => hQ d m hm fun hd0 k1 m1 Q1 hm1 hQ1 => ?_
  obtain ⟨id', _, typ, tyE, e', ty', u, hid, _, _, _, ⟨dtag, dobjs, dsc, dhi, hdc, htypEq⟩,
    htyLive, htyLC, htyCoh, hlu, htyTr, heT, hBu, htySort, _⟩ := hd hd0
  injection hid with hidEq; subst hidEq
  exact hEnv.hCtorGet _ _ _ _ (liveCtor_ctorGet hm1.to_liveHeapInv hdc (i := 3) (v := typ)
    dhi (by decide) htypEq (hQ1 typ m1 hm1
      ⟨tyE, e', ty', u, htyLive, htyLC, htyCoh, .fvar hlu htyTr heT, .fvar hlu, htyTr,
        heT, hBu, htySort⟩))

/-- Extern 33 (`lctxWhnfFvar_ok`): real compiled `lk_lctx_whnf_fvar` unfolds let-bound fvars with
exact `LkRcAcc` `(if r = 0 then R else rcAdd1 R r, A, F)` and `denVOfHC`! -/
theorem sfu_lctxWhnfFvar_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e e' m} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hEnv : SfLowerCalleeEnv Γ Ψ)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') :
    Γ "lk_lctx_whnf_fvar" [i64, i64] [i64] (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨eE, he, _, _, htr⟩ := hd
  apply hEnv.hWhnfFvar; dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec]
  refine sfu_lctxFindDeclFvar_spec hMeta hm he fun d hfd => ?_; dsimp only
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0]
    exact hQ 0#64 H m (LkHeapLe.refl H) (by rw [ite_eq_left rfl]; exact hm) fun h => absurd rfl h
  · rw [ite_eq_right hd0]
    obtain ⟨id, hdr, _, _, eL, _, _, rfl, hdNs, ⟨Rh, hmH⟩, _, _, _, _, _, hlu, _, _, _, _, hlet⟩ :=
      hfd hd0
    dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
    refine ⟨hdr, Rh, hmH, ?_⟩
    by_cases ht1 : hdr.tag.setWidth 32 ≠ 1#32
    · rw [ite_eq_left ht1]
      exact hQ 0#64 H m (LkHeapLe.refl H) (by rw [ite_eq_left rfl]; exact hm) fun h => absurd rfl h
    · rw [ite_eq_right ht1]
      have htag1 : hdr.tag = 1#8 := by
        have h := Decidable.of_not_not ht1
        have htn := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32)] at htn
        exact BitVec.eq_of_toNat_eq htn
      obtain ⟨valp, valE, ⟨Rv, hmV⟩, hvalLive, hvalLC, hvalCoh, hvalTr⟩ := hlet htag1
      have hoff : d + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) = d + 40#64 := by
        rw [BitVec.add_assoc]; rfl
      refine ⟨valp, Rv, by rw [hoff]; exact hmV, ?_⟩; dsimp only
      by_cases hv0 : valp = 0#64
      · rw [ite_eq_left hv0]
        exact hQ 0#64 H m (LkHeapLe.refl H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
      · rw [ite_eq_right hv0]
        refine sfu_lk_inc_spec hm (liveExprIn_liveObjAtH hvalLive) fun m1 hle1 hm1Inv => ?_
        refine hQ valp (H.incAtN valp 1) m1 hle1
          (by rw [ite_eq_right hv0]; exact hm1Inv) fun _ => ?_
        cases htr with
        | fvar hlu' =>
          dsimp only [VLCtx.lookupFVar] at hlu'; rw [hlu] at hlu'; cases hlu'
          exact ⟨valE, liveExprIn_mono hle1 hvalLive, hvalLC, hvalCoh, hvalTr⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfu_liveName_isNatOp
#assert_std3 sfu_setErr_spec
#assert_std3 sfu_setErr_ok
#assert_std3 sfu_syncEnv_spec
#assert_std3 sfu_syncEnv_ok
#assert_std3 sfu_isEagerReduce_ok
#assert_std3 sfu_toProjIdx_ok
#assert_std3 sfu_checkNatSize_ok
#assert_std3 sfu_isQuotInit_ok
#assert_std3 sfu_isStrOfList_ok
#assert_std3 sfu_checkLevel_ok
#assert_std3 sfu_isBoolTrue_sound
#assert_std3 sfu_isNatZero_sound
#assert_std3 sfu_strLitToCtor_sound
#assert_std3 sfu_litType_ok
#assert_std3 liveVLCtxChainWfCastB_to_chainAt
#assert_std3 sfu_isLetFvar_ok
#assert_std3 sfu_lctxFindDeclFvar_ok
#assert_std3 sfu_lctxWhnfFvar_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
