/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugStd3
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Check
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Clean
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
import LeanQbe.T.Examples.LeanKernel.Core.FullCert
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.DispatchWpCert
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCanonAxiomsWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeBase
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — Zero-`hEnvSub` `lk_sf_check_expr_std3` Safe-Miss Discharge
(`SingleFile/UnivV2LoopAlignDriverRoStd3`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Removes `LkMpzAllocClosedOn` / `hEnvSub` completely from `lk_sf_check_expr_std3` so Mode-V Kissat
acceleration remains unconditionally memory-safe after `SimpleInductV2` adds arbitrary inductive,
ctor, and recursor constants to `env`:
1. `lkRoNameIsStd3AxSafeSpec` (`lk_ro_name_is_std3_axiom_safe_wp`),
   `lkRoCinfoIsSafeDeclSafeSpec` (`lk_ro_cinfo_is_safe_decl_safe_wp`),
   `lkSfCheckCanonStd3AxSafeSpec` (`lk_sf_check_canon_std3_axiom_safe_wp`):
   strictly read-only total-safety WPs directly over `LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk` +
   `LkBadMpzRo H mObjBad` (`LiveCInfoIn H`, ZERO `mpAlloc < 2^31` required!).
2. `lkSfStd3NoEnvClSpecs`, `lkSfCheckExprStd3NoEnvClSpec`, `sfCanonΓL1_has_check_expr_std3_noEnvCl`,
   and `plug_checkExprStd3_noEnvCl`: complete compiled `lk_sf_check_expr_std3` total-safety
   discharge with ZERO `LkMpzAllocClosedOn` and ZERO `hEnvSub`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoStd3

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone Core.FullCert
open Env.Decl Env.Spec Env.ProofsEnv Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open Env.ProofsUpstreamBase Env.WhnfCore Env.C0pp1Prelude Env.Quot
open TypeChecker.LocalCtx
open TypeChecker.EngineWpState (SpecMono lkCps lkCps_mono)
open Accel.Hook.Codec Accel.Hook.Spec Accel.Hook.ProofGateSpec
open Accel.Hook.ProofGate Accel.Hook.EnvPinned Accel.Hook.DispatchWp Accel.Hook.Cert
open Accel.Hook.DispatchWpCert
open Accel.Hook.ProofsBase Accel.Hook.Proofs Accel.Hook.ProofGateCoreProofs
open Kernel Decode Wp WpDecode FullWpBadHdr FullWpL1Check FullWpL1Env FullWpL1Clean
open FullWpCanon FullWpEmbed
open UnivHeapDen hiding LkHeapDen
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivCanonAxiomsWp
open UnivArenaDriverWpBase UnivModeVTotalSafeRo UnivModeVTotalSafeGates UnivModeVRootedCbSafeLifts
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcCicUnifiedWpBase (lkEnvLiveMemVerCov)
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugRo2 UnivV2AccelTcPlugRo3
open UnivV2AccelTcPlugBridge UnivV2AccelTcPlugStd3
open UnivLeafQuotSafeBase (sfCanonΓL1_has_env_is_entry_clean_q)
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDriverRoStd3 leaked arch imports: {arch.toList}"

/-! ## 0. Shared `mObjOk`/`mObjBad` Ctor, Name, Level, Expr, & CInfo Helpers -/

private theorem rs_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases h with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private theorem rs_liveStr_good {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (h : LiveStrIn H p bs) : LiveStrIn (lkHeapGoodMpz H) p bs := by
  rcases h with ⟨hp0, hns, hlt, ⟨o, sz, ac, ul, ho, htg, hpy, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · exact ⟨hp0, hns, hlt,
      Or.inl ⟨o, sz, ac, ul, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hpy, hsz⟩⟩
  · cases hp

private theorem rs_roArr0 {mObj : Mem 64} {p v : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v :: tl)) : RoCell64 mObj (p + 8#64) v := by
  rcases h with ⟨R, hm⟩; rw [array64_cons] at hm; exact ⟨_, by fperm hm⟩

private theorem rs_roArr1 {mObj : Mem 64} {p v0 v1 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: tl)) : RoCell64 mObj (p + 8#64 + 8#64) v1 := by
  rcases h with ⟨R, hm⟩; rw [array64_cons, array64_cons] at hm; exact ⟨_, by fperm hm⟩

private theorem rs_roArr2 {mObj : Mem 64} {p v0 v1 v2 : BitVec 64} {tl : List (BitVec 64)}
    (h : RoArray64 mObj (p + 8#64) (v0 :: v1 :: v2 :: tl)) :
    RoCell64 mObj (p + 8#64 + 16#64) v2 := by
  rcases h with ⟨R, hm⟩; rw [array64_cons, array64_cons, array64_cons] at hm
  rw [show p + 8#64 + 8 + 8 = p + 8#64 + 16#64 by rw [BitVec.add_assoc]; rfl] at hm
  exact ⟨_, by fperm hm⟩

private theorem rs_roBytes_to_cell64 {mObj : Mem 64} {p v : BitVec 64}
    (h : RoBytes mObj p (scalarToBytes i64 v)) : RoCell64 mObj p v := h

private theorem rs_roBytes_at_cell8 {mObj : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (hlt : bs.length < 2 ^ 64) (h : RoBytes mObj p bs) :
    ∀ (i : Nat) (hi : i < bs.length),
      RoCell8 mObj (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec := by
  induction bs generalizing p with
  | nil => intro _ hi; simp at hi
  | cons b tl ih =>
    rcases h with ⟨R, hm⟩
    have hsp : Eq ((b :: tl).At p) = (cell (t := i8) p b.toBitVec ⋆ Eq (tl.At (p + 1#64))) := by
      have h1 := bytes_append_split p [b] tl 1 rfl (by simp at hlt ⊢; omega)
      rw [show ([b] : List UInt8) ++ tl = b :: tl from rfl] at h1
      change bytes p (b :: tl) = _; rw [h1]; congr 1
      rw [FC.cell_i8_eq_bytes, ← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow]
      exact congrArg (bytes _) (toBytes_u8 b).symm
    rw [hsp] at hm
    intro i hi
    cases i with
    | zero => exact ⟨_, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; fperm hm⟩
    | succ k =>
      have hk := ih (p := p + 1#64) (by simp at hlt; omega) ⟨cell (t := i8) p b.toBitVec ⋆ R,
        by fperm hm⟩ k (Nat.lt_of_succ_lt_succ hi)
      have hoff : p + 1#64 + BitVec.ofNat 64 k = p + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
        congr 1; omega
      rwa [hoff] at hk

private theorem rs_plugRoName_cases {H : LkHeapMap} {mOk mBad : Mem 64} {p : BitVec 64}
    (h : PlugRoName H mOk mBad p) :
    p = 1#64 ∨
    (∃ (hdr preP strP hVal : BitVec 64) (s : List UInt8),
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 1#32 ∧
      RoCell64 mOk p hdr ∧ RoCell64 mOk (p + 8#64) preP ∧
      RoCell64 mOk (p + 16#64) strP ∧ RoCell64 mOk (p + 24#64) hVal ∧
      RoString mOk strP (s ++ [0]) ∧ PlugRoName H mOk mBad preP) ∨
    (∃ (hdr preP natP hVal : BitVec 64),
      p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = 2#32 ∧
      RoCell64 mOk p hdr ∧ RoCell64 mOk (p + 8#64) preP ∧
      RoCell64 mOk (p + 16#64) natP ∧ RoCell64 mOk (p + 24#64) hVal ∧
      PlugRoName H mOk mBad preP) := by
  rcases h with ⟨hRo, hBad, nm, hnm⟩
  cases nm with
  | anonymous => exact Or.inl hnm
  | str pre s =>
    rcases hnm with ⟨preP, strP, hct, hpre, hstr⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    have hc0 := rs_roArr0 harr
    have hc1 : RoCell64 mOk (p + 16#64) strP := by
      have h1 := rs_roArr1 harr; rwa [BitVec.add_assoc] at h1
    have hc2 : RoCell64 mOk (p + 24#64) (LkName.str pre s).hash := by
      have h2 := rs_roBytes_to_cell64 hsc
      rwa [show p + 8#64 + BitVec.ofNat 64 ([preP, strP].length * 8) = p + 24#64 by
        rw [BitVec.add_assoc]; rfl] at h2
    exact Or.inr (Or.inl ⟨hdr, preP, strP, (LkName.str pre s).hash, s, hne, hev, htg,
      hcH, hc0, hc1, hc2, lkDecodeObjsRo_roString hRo (rs_liveStr_good hstr),
      ⟨hRo, hBad, pre, hpre⟩⟩)
  | num pre n =>
    rcases hnm with ⟨preP, natP, hct, hpre, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, hsc, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    have hc0 := rs_roArr0 harr
    have hc1 : RoCell64 mOk (p + 16#64) natP := by
      have h1 := rs_roArr1 harr; rwa [BitVec.add_assoc] at h1
    have hc2 : RoCell64 mOk (p + 24#64) (LkName.num pre n).hash := by
      have h2 := rs_roBytes_to_cell64 hsc
      rwa [show p + 8#64 + BitVec.ofNat 64 ([preP, natP].length * 8) = p + 24#64 by
        rw [BitVec.add_assoc]; rfl] at h2
    exact Or.inr (Or.inr ⟨hdr, preP, natP, (LkName.num pre n).hash, hne, hev, htg,
      hcH, hc0, hc1, hc2, ⟨hRo, hBad, pre, hpre⟩⟩)

private theorem rs_ctor_tag_of_liveExpr {H : LkHeapMap} {mOk mBad : Mem 64} {p : BitVec 64}
    (h : PlugRoExpr H mOk mBad p) :
    ∃ (hdr : BitVec 64) (t : Nat) (objs : List (BitVec 64)) (sc : List UInt8),
      t ≤ 11 ∧ p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 t ∧
      RoCell64 mOk p hdr ∧ RoArray64 mOk (p + 8#64) objs ∧
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc ∧
      (t = 0 → ∃ bp, objs = [bp]) ∧
      (t = 3 → ∃ lp, objs = [lp] ∧ PlugRoLevel H mOk lp) ∧
      (t = 4 → ∃ np lsp, objs = [np, lsp] ∧ PlugRoName H mOk mBad np ∧
        PlugRoLevelList H mOk lsp) ∧
      (t = 5 → ∃ fp ap, objs = [fp, ap] ∧ PlugRoExpr H mOk mBad fp ∧
        PlugRoExpr H mOk mBad ap) ∧
      (t = 7 → ∃ np dp bp, objs = [np, dp, bp] ∧ PlugRoName H mOk mBad np ∧
        PlugRoExpr H mOk mBad dp ∧ PlugRoExpr H mOk mBad bp) := by
  rcases h with ⟨hRo, hBad, e, he⟩
  cases e with
  | bvar n =>
    rcases he with ⟨bp, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 0, [bp], _, by decide, hne, hev, htg, hcH, harr, hct, fun _ => ⟨bp, rfl⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | fvar nm =>
    rcases he with ⟨np, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 1, [np], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | mvar nm =>
    rcases he with ⟨np, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 2, [np], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | sort u =>
    rcases he with ⟨lp, hct, hl⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 3, [lp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      fun _ => ⟨lp, rfl, ⟨hRo, u, hl.1⟩⟩, (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)),
      (fun h => False.elim (by cases h))⟩
  | const nm us =>
    rcases he with ⟨np, lsp, hct, hnm, hlsp⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 4, [np, lsp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), fun _ => ⟨np, lsp, rfl, ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, us,
        hlsp.1⟩⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | app f a =>
    rcases he with ⟨fp, ap, hct, hf, ha⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 5, [fp, ap], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)),
      fun _ => ⟨fp, ap, rfl, ⟨hRo, hBad, f, hf⟩, ⟨hRo, hBad, a, ha⟩⟩, (fun h =>
        False.elim (by cases h))⟩
  | lam nm ty body bi =>
    rcases he with ⟨np, dp, bp, hct, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 6, [np, dp, bp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | forallE nm ty body bi =>
    rcases he with ⟨np, dp, bp, hct, hnm, hdp, hbp⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 7, [np, dp, bp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)),
      fun _ => ⟨np, dp, bp, rfl, ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, hBad, ty, hdp⟩,
        ⟨hRo, hBad, body, hbp⟩⟩⟩
  | letE nm ty val body nd =>
    rcases he with ⟨np, dp, vp, bp, hct, _, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 8, [np, dp, vp, bp], _, by decide, hne, hev, htg, hcH, harr, hct,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h))⟩
  | lit l =>
    rcases he with ⟨lp, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 9, [lp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | mdata md b =>
    rcases he with ⟨mp, bp, hct, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 10, [mp, bp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | proj sn idx s =>
    rcases he with ⟨np, ip, sp, hct, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨hdr, 11, [np, ip, sp], _, by decide, hne, hev, htg, hcH, harr, hct, (fun h =>
      False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩

private theorem rs_liveLevel_cases {H : LkHeapMap} {mOk mBad : Mem 64} {p : BitVec 64}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hl : ∃ u : LkLevel, LiveLevelIn H p u) :
    p = 1#64 ∨
    (∃ (hdr : BitVec 64) (t : Nat) (objs : List (BitVec 64)),
      t ≤ 5 ∧ p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 t ∧
      RoCell64 mOk p hdr ∧ RoArray64 mOk (p + 8#64) objs ∧
      (t = 1 → ∃ u0, objs = [u0]) ∧
      (t = 2 → ∃ u0 u1, objs = [u0, u1] ∧ (∃ a, LiveLevelIn H u0 a) ∧
        (∃ b, LiveLevelIn H u1 b)) ∧
      (t = 4 → ∃ nmp, objs = [nmp] ∧ PlugRoName H mOk mBad nmp)) := by
  obtain ⟨u, hu⟩ := hl
  cases u with
  | zero => exact Or.inl hu
  | succ u0 =>
    rcases hu with ⟨p0, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact Or.inr ⟨hdr, 1, [p0], by decide, hne, hev, htg, hcH, harr, fun _ => ⟨p0, rfl⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | max u0 u1 =>
    rcases hu with ⟨p0, p1, hct, h0, h1⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact Or.inr ⟨hdr, 2, [p0, p1], by decide, hne, hev, htg, hcH, harr,
      (fun h => False.elim (by cases h)),
      fun _ => ⟨p0, p1, rfl, ⟨u0, h0⟩, ⟨u1, h1⟩⟩, (fun h => False.elim (by cases h))⟩
  | imax u0 u1 =>
    rcases hu with ⟨p0, p1, hct, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact Or.inr ⟨hdr, 3, [p0, p1], by decide, hne, hev, htg, hcH, harr,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h))⟩
  | param nm =>
    rcases hu with ⟨np, hct, hnm⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact Or.inr ⟨hdr, 4, [np], by decide, hne, hev, htg, hcH, harr,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)),
      fun _ => ⟨np, rfl, ⟨hRo, hBad, nm, hnm⟩⟩⟩
  | mvar nm =>
    rcases hu with ⟨np, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact Or.inr ⟨hdr, 5, [np], by decide, hne, hev, htg, hcH, harr,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h))⟩

/-! ## 1. Safe-Miss `lk_ro_name_is_std3_axiom` & `lk_ro_cinfo_is_safe_decl` -/

public section

/-- Total-safety MR 128 spec for `lk_ro_name_is_std3_axiom` over `PlugRoName` (ZERO `goodMpz`!). -/
@[expose] def lkRoNameIsStd3AxSafeSpec : Spec [i64] [i32] :=
  fun (p, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mObjOk mObjBad p ∧ (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lkRoNameIsStd3AxSafeSpec_mono : SpecMono lkRoNameIsStd3AxSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, R, hp, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, R, hp, hm, fun r hr => hi _ _ (hQ r hr)⟩

/-- Total-safety MR 128 spec for `lk_ro_cinfo_is_safe_decl` over `LiveCInfoIn H`
(ZERO `goodMpz`!). -/
@[expose] def lkRoCinfoIsSafeDeclSafeSpec : Spec [i64] [i32] :=
  fun (ciP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (ci : LkConstInfo) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveCInfoIn H ciP ci ∧ (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lkRoCinfoIsSafeDeclSafeSpec_mono : SpecMono lkRoCinfoIsSafeDeclSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, ci, R, h1, h2, h3, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, ci, R, h1, h2, h3, hm, fun r hr => hi _ _ (hQ r hr)⟩

end

private theorem lk_ro_name_is_std3_axiom_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, lkRoNameIsStd3AxSafeSpec xs m Q X →
      Func.wp Γ lk_ro_name_is_std3_axiom.body xs m Q X := by
  rintro ⟨nmPtr, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, hnm, hm, hQ⟩
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ01 : ∀ b : Bool, Q (if b then 1#32 else 0#32, ()) m := fun b => by
    cases b; exact hQ 0#32 (Or.inl rfl); exact hQ 1#32 (Or.inr rfl)
  rcases rs_plugRoName_cases hnm with rfl |
      ⟨hdr, preP, strP, hVal, s, hne, hev, htg, hcH, hc0, hc1, hc2, hStr, hPre⟩ |
      ⟨hdr, _, _, _, hne, hev, htg, hcH, _, _, _, _⟩
  · exact lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (1#64, ()) m Q X
      ⟨mOk, .anon, Eq mBad ⋆ R, rfl, hmOk, hQ01 _⟩
  · rcases rs_plugRoName_cases hPre with rfl |
        ⟨phdr, p2P, pstrP, phVal, ps, hpne, hpev, hptg, hpcH, hpc0, hpc1, hpc2, hpStr, hP2⟩ |
        ⟨phdr, _, _, _, hpne, hpev, hptg, hpcH, _, _, _, _⟩
    · exact lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m Q X
        ⟨mOk, .str .anon (s ++ [0]) hVal, Eq mBad ⋆ R,
         ⟨hdr, 1#64, strP, hne, hev, htg, hcH, hc0, hc1, hc2, rfl, hStr⟩, hmOk, hQ01 _⟩
    · rcases rs_plugRoName_cases hP2 with rfl |
          ⟨_, _, _, _, _, _, hp2ev, _, _, _, _, _, _, _⟩ |
          ⟨_, _, _, _, _, hp2ev, _, _, _, _, _, _⟩
      · exact lk_ro_name_is_std3_axiom_wp Γ hIsPtr hTag hGet hStrP (nmPtr, ()) m Q X
          ⟨mOk, .str (.str .anon (ps ++ [0]) phVal) (s ++ [0]) hVal, Eq mBad ⋆ R,
           ⟨hdr, preP, strP, hne, hev, htg, hcH, hc0, hc1, hc2,
            ⟨phdr, 1#64, pstrP, hpne, hpev, hptg, hpcH, hpc0, hpc1, hpc2, rfl, hpStr⟩, hStr⟩,
           hmOk, hQ01 _⟩
      · have hpNe1 : preP ≠ 1#64 := fun h => by rw [h] at hpev; cases hpev
        have hp2Ne1 : p2P ≠ 1#64 := fun h => by rw [h] at hp2ev; cases hp2ev
        dsimp [lk_ro_name_is_std3_axiom]; unfold Func.wp lk_ro_name_is_std3_axiom_body; dsimp only
        sym =>
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hmOk ?_; rw [hptg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpc0) hmOk ?_
          fsteps; tactic => exact hQ 0#32 (Or.inl rfl)
      · have hpNe1 : preP ≠ 1#64 := fun h => by rw [h] at hpev; cases hpev
        have hp2Ne1 : p2P ≠ 1#64 := fun h => by rw [h] at hp2ev; cases hp2ev
        dsimp [lk_ro_name_is_std3_axiom]; unfold Func.wp lk_ro_name_is_std3_axiom_body; dsimp only
        sym =>
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
          fsteps_nogrp
          ftactic =>
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
          fsteps_nogrp
          ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hmOk ?_; rw [hptg]
          fsteps_nogrp
          ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hpc0) hmOk ?_
          fsteps; tactic => exact hQ 0#32 (Or.inl rfl)
    · have hpNe1 : preP ≠ 1#64 := fun h => by rw [h] at hpev; cases hpev
      dsimp [lk_ro_name_is_std3_axiom]; unfold Func.wp lk_ro_name_is_std3_axiom_body; dsimp only
      sym =>
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
        fsteps_nogrp
        ftactic => refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
        fsteps_nogrp
        ftactic =>
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hpne, hpev, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
        fsteps_nogrp
        ftactic => refine wp_call_ro_obj_tag_ptr hTag hpne hpev hpcH hmOk ?_; rw [hptg]
        fsteps; tactic => exact hQ 0#32 (Or.inl rfl)
  · dsimp [lk_ro_name_is_std3_axiom]; unfold Func.wp lk_ro_name_is_std3_axiom_body; dsimp only
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
      fsteps; tactic => exact hQ 0#32 (Or.inl rfl)

private theorem rs_cinfo_hdr_v_cval {H : LkHeapMap} {mOk mBad : Mem 64} {ciP : BitVec 64}
    {ci : LkConstInfo} (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mOk) (hBad : LkBadMpzRo H mBad)
    (hci : LiveCInfoIn H ciP ci) :
    ∃ (ciHdr vP cvP nmP lpsP tyP : BitVec 64) (t : Nat) (u8Off : BitVec 32) (u8B : BitVec 8),
      t ≤ 7 ∧ ciP ≠ 0#64 ∧ (ciP &&& 1#64) = 0#64 ∧ hdrTag ciHdr = BitVec.ofNat 32 t ∧
      vP ≠ 0#64 ∧ (vP &&& 1#64) = 0#64 ∧ cvP ≠ 0#64 ∧ (cvP &&& 1#64) = 0#64 ∧
      RoCell64 mOk ciP ciHdr ∧ RoCell64 mOk (ciP + 8#64) vP ∧
      RoCell64 mOk (vP + 8#64) cvP ∧ RoCell64 mOk (cvP + 8#64) nmP ∧
      RoCell64 mOk (cvP + 16#64) lpsP ∧ RoCell64 mOk (cvP + 24#64) tyP ∧
      PlugRoName H mOk mBad nmP ∧ PlugRoExpr H mOk mBad tyP ∧
      (∃ lps : List LkName, LiveLpsIn H lpsP lps) ∧
      ((t = 0 → u8Off = 8#32 ∧ RoCell8 mOk (vP + 8#64 + 8#64) u8B) ∧
       (t = 1 → u8Off = 32#32 ∧ RoCell8 mOk (vP + 8#64 + 32#64) u8B) ∧
       (t = 4 → u8Off = 8#32 ∧ RoCell8 mOk (vP + 8#64 + 8#64) u8B) ∧
       (t = 5 → u8Off = 49#32 ∧ RoCell8 mOk (vP + 8#64 + 49#64) u8B) ∧
       (t = 6 → u8Off = 40#32 ∧ RoCell8 mOk (vP + 8#64 + 40#64) u8B) ∧
       (t = 7 → u8Off = 57#32 ∧ RoCell8 mOk (vP + 8#64 + 57#64) u8B)) := by
  have mkCv : ∀ {cv : LkConstantVal} {cp : BitVec 64}, cv.Realizes H LkPersistMap.empty cp →
      ∃ nmP lpsP tyP, cp ≠ 0#64 ∧ (cp &&& 1#64) = 0#64 ∧
        RoCell64 mOk (cp + 8#64) nmP ∧ RoCell64 mOk (cp + 16#64) lpsP ∧
        RoCell64 mOk (cp + 24#64) tyP ∧ PlugRoName H mOk mBad nmP ∧
        PlugRoExpr H mOk mBad tyP ∧ ∃ lps : List LkName, LiveLpsIn H lpsP lps := by
    intro ⟨nm, lps, ty⟩ cp ⟨np, lp, tp, hct, hnm, hlps, hty⟩
    obtain ⟨_, hne, hev, _, _, _, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    exact ⟨np, lp, tp, hne, hev, rs_roArr0 harr,
      by have h := rs_roArr1 harr; rwa [BitVec.add_assoc] at h,
      by have h := rs_roArr2 harr; rwa [BitVec.add_assoc] at h,
      ⟨hRo, hBad, nm, hnm⟩, ⟨hRo, hBad, ty, hty⟩, ⟨lps, hlps⟩⟩
  cases ci with
  | axInfo av =>
    rcases hci with ⟨vP, hct0, cvP, hctV, hcv⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    have hb0 := rs_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 0, 8#32, _, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      fun _ => ⟨rfl, by simpa [BitVec.add_assoc] using hb0⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h))⟩
  | defnInfo dv =>
    rcases hci with ⟨vP, hct0, cvP, _, _, _, hctV, hcv, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    have hb0 := rs_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 1, 32#32, _, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)),
      fun _ => ⟨rfl, by simpa [BitVec.add_assoc] using hb0⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | thmInfo tv =>
    rcases hci with ⟨vP, hct0, cvP, _, _, hctV, hcv, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 2, 0#32, 0#8, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | opaqueInfo ov =>
    rcases hci with ⟨vP, hct0, cvP, _, _, hctV, hcv, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 3, 0#32, 0#8, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | quotInfo qv =>
    rcases hci with ⟨vP, hct0, cvP, hctV, hcv⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    have hb0 := rs_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 4, 8#32, _, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)),
      fun _ => ⟨rfl, by simpa [BitVec.add_assoc] using hb0⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h))⟩
  | inductInfo iv =>
    rcases hci with ⟨vP, hct0, _, cvP, npp, nip, ap, cp, nnp, hctV, hcv, _, _, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    have hb1 := rs_roBytes_at_cell8 (by simp) hscV 1 (by simp)
    have hsc1 : RoCell8 mOk (vP + 8#64 + 49#64)
        (if iv.isUnsafe then (1 : UInt8) else 0).toBitVec := by
      simpa only [List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        show vP + 8#64 + BitVec.ofNat 64 (6 * 8) + BitVec.ofNat 64 1 = vP + 8#64 + 49#64 by
          rw [BitVec.add_assoc]; rfl] using hb1
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 5, 49#32, _, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), fun _ => ⟨rfl, hsc1⟩,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h))⟩
  | ctorInfo cv =>
    rcases hci with ⟨vP, hct0, cvP, _, _, _, _, hctV, hcv, _, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    have hb0 := rs_roBytes_at_cell8 (by simp) hscV 0 (by simp)
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 6, 40#32, _, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h)),
      fun _ => ⟨rfl, by simpa [BitVec.add_assoc] using hb0⟩,
      (fun h => False.elim (by cases h))⟩
  | recInfo rv =>
    rcases hci with ⟨vP, hct0, cvP, a1, a2, a3, a4, a5, a6, hctV, hcv, _, _, _, _, _, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct0)
    obtain ⟨_, hvne, hvev, _, _, _, harrV, hscV, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctV)
    obtain ⟨nmP, lpsP, tyP, hcne, hcev, hcn, hcl, hcty, hnm, hty, hlps⟩ := mkCv hcv
    have hb1 := rs_roBytes_at_cell8 (by simp) hscV 1 (by simp)
    have hc57 : RoCell8 mOk (vP + 8#64 + 57#64)
        (if rv.isUnsafe then (1 : UInt8) else 0).toBitVec := by
      simpa only [List.length_cons, List.length_nil, List.getElem_cons_succ, List.getElem_cons_zero,
        show vP + 8#64 + BitVec.ofNat 64 (7 * 8) + BitVec.ofNat 64 1 = vP + 8#64 + 57#64 by
          rw [BitVec.add_assoc]; rfl] using hb1
    exact ⟨hdr, vP, cvP, nmP, lpsP, tyP, 7, 57#32, _, by decide, hne, hev, htg, hvne, hvev, hcne,
      hcev, hcH, rs_roArr0 harr0, rs_roArr0 harrV, hcn, hcl, hcty, hnm, hty, hlps,
      (fun h => False.elim (by cases h)), (fun h => False.elim (by cases h)), (fun h =>
        False.elim (by cases h)), (fun h => False.elim (by cases h)),
      (fun h => False.elim (by cases h)), fun _ => ⟨rfl, hc57⟩⟩

private theorem lk_ro_cinfo_is_safe_decl_safe_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hGet8 : Γ.Has "lk_ro_ctor_get_u8" lkRoCtorGetU8Spec)
    (hQt : Γ.Has "lk_ro_std_quot_tag" lkRoStdQuotTagSafeSpec)
    (hStdAx : Γ.Has "lk_ro_name_is_std3_axiom" lkRoNameIsStd3AxSafeSpec) :
    ∀ xs m Q X, lkRoCinfoIsSafeDeclSafeSpec xs m Q X →
      Func.wp Γ lk_ro_cinfo_is_safe_decl.body xs m Q X := by
  dsimp [lk_ro_cinfo_is_safe_decl]
  rintro ⟨ciP, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, ci, R, hRo, hBad, hci, hm, hQ⟩
  unfold Func.wp lk_ro_cinfo_is_safe_decl_body; dsimp only
  obtain ⟨ciHdr, vP, cvP, nmP, _, _, t, _, u8B, htLe, hne, hev, htg, hvne, hvev, hcne, hcev,
    hcH, hcV, hcCv, hcNm, _, _, hNm, _, _, hU0, hU1, hU4, hU5, hU6, hU7⟩ :=
    rs_cinfo_hdr_v_cval hRo hBad hci
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  have hNotGt7 : ¬ (7#32 : BitVec 32).ult (BitVec.ofNat 32 t) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      show (7#32 : BitVec 32).toNat = 7 from rfl, Nat.mod_eq_of_lt (by omega : t < 2 ^ 32)]; omega
  sym =>
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
    fsteps_nogrp
    ftactic =>
      refine wp_call_ro_ctor_get hGet (by simpa using hcV) hmOk ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hvne, hvev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcCv) hmOk ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hcne, hcev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    fsteps_nogrp
    ftactic => refine wp_call_ro_ctor_get hGet (by simpa using hcNm) hmOk ?_
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec; apply hQt
      refine Or.inr ⟨H, mOk, mBad, R, hNm, hm, fun qtag => ?_⟩
      by_cases ht4 : BitVec.ofNat 32 t = 4#32
      · have ht4n : t = 4 := by
          have := congrArg BitVec.toNat ht4
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this
        obtain ⟨_, hc8⟩ := hU4 ht4n
        c0_hsteps
        refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hc8) hmOk ?_
        c0_hsteps
        all_goals first | exact hQ0 | exact hQ1
      · by_cases hq0 : qtag = 0#32
        · subst hq0
          have hT : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by
            have hne4 : t ≠ 4 := fun h => ht4 (h ▸ rfl); omega
          rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, hc8⟩ := hU0 rfl
            c0_hsteps
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hc8) hmOk ?_
            c0_hsteps
            · exact hQ0
            · apply wp_call_of_spec; apply hStdAx
              exact ⟨H, mOk, mBad, R, hNm, hm, fun r hr => hQ r hr⟩
          · obtain ⟨_, hc8⟩ := hU1 rfl
            c0_hsteps
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hc8) hmOk ?_
            c0_hsteps
            all_goals first | exact hQ0 | exact hQ1
          · c0_hsteps; exact hQ1
          · c0_hsteps; exact hQ0
          · obtain ⟨_, hc8⟩ := hU5 rfl
            c0_hsteps
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hc8) hmOk ?_
            c0_hsteps
            all_goals first | exact hQ0 | exact hQ1
          · obtain ⟨_, hc8⟩ := hU6 rfl
            c0_hsteps
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hc8) hmOk ?_
            c0_hsteps
            all_goals first | exact hQ0 | exact hQ1
          · obtain ⟨_, hc8⟩ := hU7 rfl
            c0_hsteps
            refine wp_call_ro_ctor_get_u8 hGet8 (by simpa using hc8) hmOk ?_
            c0_hsteps
            all_goals first | exact hQ0 | exact hQ1
        · c0_hsteps; exact hQ0

/-! ## 2. Safe-Miss `lk_sf_check_canon_std3_axiom` over `LiveCInfoIn H` (ZERO `goodMpz`!) -/

public section

/-- Total-safety MR 128 spec for `lk_sf_check_canon_std3_axiom` over `LiveCInfoIn H`
(ZERO `LkMpzAllocClosedOn` required!). -/
@[expose] def lkSfCheckCanonStd3AxSafeSpec : Spec [i64] [i32] :=
  fun (ciP, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mObjOk mObjBad : Mem 64) (ci : LkConstInfo) (R : Mem 64 → Prop),
      LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk ∧ LkBadMpzRo H mObjBad ∧
      LiveCInfoIn H ciP ci ∧ (Eq mObjOk ⋆ Eq mObjBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

theorem lkSfCheckCanonStd3AxSafeSpec_mono : SpecMono lkSfCheckCanonStd3AxSafeSpec :=
  fun _ _ _ _ _ _ ⟨H, mOk, mBad, ci, R, h1, h2, h3, hm, hQ⟩ hi =>
    ⟨H, mOk, mBad, ci, R, h1, h2, h3, hm, fun r hr => hi _ _ (hQ r hr)⟩

end

private def rsNameStr1SafeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (nm, _, _, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mOk mBad nm ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsNameStr2SafeSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (nm, _, _, _, _, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoName H mOk mBad nm ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsLvl1SafeSpec : Spec [i64] [i32] :=
  fun (lv, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk : Mem 64) (R : Mem 64 → Prop),
      PlugRoLevel H mOk lv ∧ (Eq mOk ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsLvlParamSafeSpec : Spec [i64, i64] [i32] :=
  fun (lv, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoLevel H mOk lv ∧ PlugRoName H mOk mBad uNm ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsExprBvarSafeSpec : Spec [i64, i64] [i32] :=
  fun (e, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad e ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsExprSort0SafeSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad e ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsExprSortPSafeSpec : Spec [i64, i64] [i32] :=
  fun (e, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad e ∧ PlugRoName H mOk mBad uNm ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsExprConst0SafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (e, _, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad e ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsExprConst1SafeSpec : Spec [i64, i64, i64, i32, i64] [i32] :=
  fun (e, _, _, k, uNm, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad e ∧ (k ≠ 0#32 → PlugRoName H mOk mBad uNm) ∧
      (Eq mOk ⋆ Eq mBad ⋆ R) m ∧ ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private def rsExprQuotMkSafeSpec : Spec [i64, i64, i64] [i32] :=
  fun (e, uNm, _, ()) m Q _ =>
    ∃ (H : LkHeapMap) (mOk mBad : Mem 64) (R : Mem 64 → Prop),
      PlugRoExpr H mOk mBad e ∧ PlugRoName H mOk mBad uNm ∧ (Eq mOk ⋆ Eq mBad ⋆ R) m ∧
      ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → Q (r, ()) m

private theorem rs_name_is_str1_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec) :
    ∀ xs m Q X, rsNameStr1SafeSpec xs m Q X → Func.wp Γ lk_sf_name_is_str1.body xs m Q X := by
  dsimp [lk_sf_name_is_str1]
  rintro ⟨nm, sz, w0, w1, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, hnm, hm, hQ⟩
  unfold Func.wp lk_sf_name_is_str1_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ01 : ∀ b : Bool, Q (if b then 1#32 else 0#32, ()) m := fun b => by
    cases b; exact hQ0; exact hQ 1#32 (Or.inr rfl)
  rcases rs_plugRoName_cases hnm with rfl |
      ⟨hdr, preP, strP, _, s, hne, hev, htg, hcH, hc0, hc1, _, hStr, _⟩ |
      ⟨hdr, _, _, _, hne, hev, htg, hcH, _, _, _, _⟩
  · sym =>
      ftactic => apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
      fsteps; tactic => exact hQ0
  · apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    c0_hsteps
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    c0_hsteps
    · exact hQ0
    · refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
      apply wp_call_of_spec; apply hStrP
      exact ⟨mOk, s ++ [0], Eq mBad ⋆ R, hStr, hmOk, by
        split
        · exact hQ 1#32 (Or.inr rfl)
        · exact hQ0⟩
  · sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
      fsteps; tactic => exact hQ0

private theorem rs_name_is_str2_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hStrP : Γ.Has "lk_ro_str_eq_packed" lkRoStrEqPackedSpec)
    (hS1 : Γ.Has "lk_sf_name_is_str1" rsNameStr1SafeSpec) :
    ∀ xs m Q X, rsNameStr2SafeSpec xs m Q X → Func.wp Γ lk_sf_name_is_str2.body xs m Q X := by
  dsimp [lk_sf_name_is_str2]
  rintro ⟨nm, psz, pw0, pw1, ssz, sw0, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, hnm, hm, hQ⟩
  unfold Func.wp lk_sf_name_is_str2_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ01 : ∀ b : Bool, Q (if b then 1#32 else 0#32, ()) m := fun b => by
    cases b; exact hQ0; exact hQ 1#32 (Or.inr rfl)
  rcases rs_plugRoName_cases hnm with rfl |
      ⟨hdr, preP, strP, _, s, hne, hev, htg, hcH, hc0, hc1, _, hStr, hPre⟩ |
      ⟨hdr, _, _, _, hne, hev, htg, hcH, _, _, _, _⟩
  · sym =>
      ftactic => apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
      fsteps; tactic => exact hQ0
  · apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    c0_hsteps
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    apply wp_call_of_spec; apply hS1
    refine ⟨H, mOk, mBad, R, hPre, hm, fun r _ => ?_⟩
    c0_hsteps
    · exact hQ0
    · refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
      apply wp_call_of_spec; apply hStrP
      exact ⟨mOk, s ++ [0], Eq mBad ⋆ R, hStr, hmOk, by
        split
        · exact hQ 1#32 (Or.inr rfl)
        · exact hQ0⟩
  · sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
      fsteps; tactic => exact hQ0

private theorem rs_lvl_is_one_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, rsLvl1SafeSpec xs m Q X → Func.wp Γ lk_sf_lvl_is_one.body xs m Q X := by
  dsimp [lk_sf_lvl_is_one]
  rintro ⟨lv, ⟨⟩⟩ m Q X ⟨H, mOk, R, ⟨hRo, u, hu⟩, hm, hQ⟩
  unfold Func.wp lk_sf_lvl_is_one_body; dsimp only
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  cases u with
  | zero =>
    rw [hu]; sym =>
      ftactic => apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]
      fsteps; tactic => exact hQ0
  | succ u0 =>
    rcases hu with ⟨p0, hct, _⟩
    obtain ⟨hdr, hne, hev, htg, _, hcH, harr, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct)
    have hc0 := rs_roArr0 harr
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    c0_hsteps
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htg]
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hm ?_
    c0_hsteps
    all_goals first | exact hQ0 | exact hQ1
  | max _ _ | imax _ _ | param _ | mvar _ =>
    have ⟨hdr, hne, hev, htg, hcH⟩ :
        ∃ hdr, lv ≠ 0#64 ∧ (lv &&& 1#64) = 0#64 ∧ hdrTag hdr ≠ 1#32 ∧ RoCell64 mOk lv hdr := by
      first
      | (rcases hu with ⟨_, _, hct, _, _⟩;
         obtain ⟨hdr, hne, hev, htg, _, hcH, _, _, _⟩ :=
           lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct);
         exact ⟨hdr, hne, hev, by rw [htg]; decide, hcH⟩)
      | (rcases hu with ⟨_, hct, _⟩;
         obtain ⟨hdr, hne, hev, htg, _, hcH, _, _, _⟩ :=
           lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hct);
         exact ⟨hdr, hne, hev, by rw [htg]; decide, hcH⟩)
    sym =>
      ftactic =>
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      fsteps_nogrp
      ftactic => refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_
      fsteps; tactic => exact hQ0

private theorem rs_lvl_is_param_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNeq : Γ.Has "lk_ro_name_eq" lkRoNameEqSafeSpec) :
    ∀ xs m Q X, rsLvlParamSafeSpec xs m Q X → Func.wp Γ lk_sf_lvl_is_param.body xs m Q X := by
  dsimp [lk_sf_lvl_is_param]
  rintro ⟨lv, uNm, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, ⟨hRo, hl⟩, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_lvl_is_param_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  rcases rs_liveLevel_cases hRo huNm.2.1 hl with rfl |
      ⟨hdr, t, objs, htLe, hne, hev, htg, hcH, harr, _, _, h4⟩
  · apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]; c0_hsteps; exact hQ0
  · apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    c0_hsteps
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
    by_cases ht4 : t = 4
    · subst ht4; obtain ⟨nmp, rfl, hNp⟩ := h4 rfl
      have hc0 := rs_roArr0 harr
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
      apply wp_call_of_spec; apply hNeq
      exact ⟨H, mOk, mBad, R, hNp, huNm, hm, fun r hr => hQ r hr⟩
    · have hne4 : BitVec.ofNat 32 t ≠ 4#32 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht4 this
      c0_hsteps; exact hQ0

private theorem rs_lvl_is_max_one_param_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hL1 : Γ.Has "lk_sf_lvl_is_one" rsLvl1SafeSpec)
    (hLP : Γ.Has "lk_sf_lvl_is_param" rsLvlParamSafeSpec) :
    ∀ xs m Q X, rsLvlParamSafeSpec xs m Q X →
      Func.wp Γ lk_sf_lvl_is_max_one_param.body xs m Q X := by
  dsimp [lk_sf_lvl_is_max_one_param]
  rintro ⟨lv, uNm, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, ⟨hRo, hl⟩, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_lvl_is_max_one_param_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  rcases rs_liveLevel_cases hRo huNm.2.1 hl with rfl |
      ⟨hdr, t, objs, htLe, hne, hev, htg, hcH, harr, _, h2, _⟩
  · apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]; c0_hsteps; exact hQ0
  · apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    c0_hsteps
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
    by_cases ht2 : t = 2
    · subst ht2; obtain ⟨u0, u1, rfl, h0, h1⟩ := h2 rfl
      have hc0 := rs_roArr0 harr; have hc1 := rs_roArr1 harr
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
      apply wp_call_of_spec; apply hL1
      refine ⟨H, mOk, Eq mBad ⋆ R, ⟨hRo, h0⟩, hmOk, fun r _ => ?_⟩
      c0_hsteps
      · exact hQ0
      · refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hc1)) hmOk ?_
        apply wp_call_of_spec; apply hLP
        exact ⟨H, mOk, mBad, R, ⟨hRo, h1⟩, huNm, hm, fun r2 hr2 => hQ r2 hr2⟩
    · have hne2 : BitVec.ofNat 32 t ≠ 2#32 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht2 this
      c0_hsteps; exact hQ0

private theorem rs_expr_is_bvar_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, rsExprBvarSafeSpec xs m Q X → Func.wp Γ lk_sf_expr_is_bvar.body xs m Q X := by
  dsimp [lk_sf_expr_is_bvar]
  rintro ⟨e, idx, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, he, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_bvar_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, h0, _, _, _, _⟩ :=
    rs_ctor_tag_of_liveExpr he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht0 : t = 0
  · subst ht0; obtain ⟨bp, rfl⟩ := h0 rfl
    have hc0 := rs_roArr0 harr
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    c0_hsteps; all_goals first | exact hQ0 | exact hQ1
  · have hne0 : BitVec.ofNat 32 t ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht0 this
    c0_hsteps; exact hQ0

private theorem rs_expr_is_sort_zero_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec) :
    ∀ xs m Q X, rsExprSort0SafeSpec xs m Q X → Func.wp Γ lk_sf_expr_is_sort_zero.body xs m Q X := by
  dsimp [lk_sf_expr_is_sort_zero]
  rintro ⟨e, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, he, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_sort_zero_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, h3, _, _, _⟩ :=
    rs_ctor_tag_of_liveExpr he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht3 : t = 3
  · subst ht3; obtain ⟨lp, rfl, _⟩ := h3 rfl
    have hc0 := rs_roArr0 harr
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    c0_hsteps; all_goals first | exact hQ0 | exact hQ1
  · have hne3 : BitVec.ofNat 32 t ≠ 3#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht3 this
    c0_hsteps; exact hQ0

private theorem rs_expr_is_sort_param_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hLP : Γ.Has "lk_sf_lvl_is_param" rsLvlParamSafeSpec) :
    ∀ xs m Q X, rsExprSortPSafeSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_sort_param.body xs m Q X := by
  dsimp [lk_sf_expr_is_sort_param]
  rintro ⟨e, uNm, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, he, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_sort_param_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, h3, _, _, _⟩ :=
    rs_ctor_tag_of_liveExpr he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht3 : t = 3
  · subst ht3; obtain ⟨lp, rfl, hLp⟩ := h3 rfl
    have hc0 := rs_roArr0 harr
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    apply wp_call_of_spec; apply hLP
    exact ⟨H, mOk, mBad, R, hLp, huNm, hm, fun r hr => hQ r hr⟩
  · have hne3 : BitVec.ofNat 32 t ≠ 3#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht3 this
    c0_hsteps; exact hQ0

private theorem rs_expr_is_const0_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hS1 : Γ.Has "lk_sf_name_is_str1" rsNameStr1SafeSpec) :
    ∀ xs m Q X, rsExprConst0SafeSpec xs m Q X → Func.wp Γ lk_sf_expr_is_const0.body xs m Q X := by
  dsimp [lk_sf_expr_is_const0]
  rintro ⟨e, sz, w0, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, he, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_const0_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hQ1 : Q (1#32, ()) m := hQ 1#32 (Or.inr rfl)
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, _, h4, _, _⟩ :=
    rs_ctor_tag_of_liveExpr he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht4 : t = 4
  · subst ht4; obtain ⟨np, lsp, rfl, hNp, _⟩ := h4 rfl
    have hc0 := rs_roArr0 harr; have hc1 := rs_roArr1 harr
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    apply wp_call_of_spec; apply hS1
    refine ⟨H, mOk, mBad, R, hNp, hm, fun r _ => ?_⟩
    c0_hsteps
    · exact hQ0
    · refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hc1)) hmOk ?_
      c0_hsteps; all_goals first | exact hQ0 | exact hQ1
  · have hne4 : BitVec.ofNat 32 t ≠ 4#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht4 this
    c0_hsteps; exact hQ0

private theorem rs_expr_is_const1_lvl_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hS1 : Γ.Has "lk_sf_name_is_str1" rsNameStr1SafeSpec)
    (hL1 : Γ.Has "lk_sf_lvl_is_one" rsLvl1SafeSpec)
    (hLP : Γ.Has "lk_sf_lvl_is_param" rsLvlParamSafeSpec)
    (hLM : Γ.Has "lk_sf_lvl_is_max_one_param" rsLvlParamSafeSpec) :
    ∀ xs m Q X, rsExprConst1SafeSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_const1_lvl.body xs m Q X := by
  dsimp [lk_sf_expr_is_const1_lvl]
  rintro ⟨e, sz, w0, k, uNm, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, he, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_const1_lvl_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, _, h4, _, _⟩ :=
    rs_ctor_tag_of_liveExpr he
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht4 : t = 4
  · subst ht4; obtain ⟨np, lsp, rfl, hNp, ⟨hRoL, us, hus⟩⟩ := h4 rfl
    have hc0 := rs_roArr0 harr; have hc1 := rs_roArr1 harr
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
    apply wp_call_of_spec; apply hS1
    refine ⟨H, mOk, mBad, R, hNp, hm, fun r _ => ?_⟩
    c0_hsteps
    · exact hQ0
    · refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hc1)) hmOk ?_
      cases us with
      | nil =>
        rw [LkListRealizes] at hus; subst hus
        apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]; c0_hsteps; exact hQ0
      | cons u0 us' =>
        rcases hus with ⟨lvP, tlP, hctL, hu0, _⟩
        obtain ⟨lhdr, lhne, lhev, lhtg, _, lhcH, lharr, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRoL (rs_liveCtor_good hctL)
        have lhc0 := rs_roArr0 lharr; have lhc1 := rs_roArr1 lharr
        apply wp_call_ro_is_ptr hIsPtr
        simp only [Arg.val, bne_iff_ne.mpr lhne, lhev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        c0_hsteps
        refine wp_call_ro_obj_tag_ptr hTag lhne lhev lhcH hmOk ?_; rw [lhtg]
        c0_hsteps
        refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at lhc1)) hmOk ?_
        c0_hsteps
        · exact hQ0
        · refine wp_call_ro_ctor_get hGet (by simpa using lhc0) hmOk ?_
          by_cases hk0 : k = 0#32
          · subst hk0; c0_hsteps
            apply wp_call_of_spec; apply hL1
            exact ⟨H, mOk, Eq mBad ⋆ R, ⟨hRoL, u0, hu0⟩, hmOk, fun r hr => hQ r hr⟩
          · by_cases hk1 : k = 1#32
            · subst hk1; c0_hsteps
              apply wp_call_of_spec; apply hLP
              exact ⟨H, mOk, mBad, R, ⟨hRoL, u0, hu0⟩, huNm hk0, hm, fun r hr => hQ r hr⟩
            · by_cases hk2 : k = 2#32
              · subst hk2; c0_hsteps
                apply wp_call_of_spec; apply hLM
                exact ⟨H, mOk, mBad, R, ⟨hRoL, u0, hu0⟩, huNm hk0, hm, fun r hr => hQ r hr⟩
              · c0_hsteps; exact hQ0
  · have hne4 : BitVec.ofNat 32 t ≠ 4#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht4 this
    c0_hsteps; exact hQ0

private theorem rs_expr_is_quot_mk_app_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" rsExprBvarSafeSpec)
    (hS2 : Γ.Has "lk_sf_name_is_str2" rsNameStr2SafeSpec)
    (hLP : Γ.Has "lk_sf_lvl_is_param" rsLvlParamSafeSpec) :
    ∀ xs m Q X, rsExprQuotMkSafeSpec xs m Q X →
      Func.wp Γ lk_sf_expr_is_quot_mk_app.body xs m Q X := by
  dsimp [lk_sf_expr_is_quot_mk_app]
  rintro ⟨e, uNm, abv, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, he, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_expr_is_quot_mk_app_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hGuardApp : ∀ {x : BitVec 64} {k : Expr Val Cont [i32]}, PlugRoExpr H mOk mBad x →
      (∀ fp ap, PlugRoExpr H mOk mBad fp → PlugRoExpr H mOk mBad ap →
        RoCell64 mOk (x + 8#64) fp → RoCell64 mOk (x + 16#64) ap → wp Γ Q X k m) →
      wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_ro_is_ptr" (Arg.var x, ()) fun p =>
        .let_ (op2 (OpCode.cmp CmpOp.eq i32 .bool) (Arg.var p.1) (Arg.imm 0)) fun c =>
        .jnz (Arg.var c.1) (.ret (Arg.imm 0, ()))
          (.call (as := [i64]) (bs := [i32]) "lk_ro_obj_tag" (Arg.var x, ()) fun p2 =>
            .let_ (op2 (OpCode.cmp CmpOp.ne i32 .bool) (Arg.var p2.1) (Arg.imm 5)) fun c2 =>
            .jnz (Arg.var c2.1) (.ret (Arg.imm 0, ())) k)) m := by
    intro x k hx hCont
    obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, _, _, h5, _⟩ :=
      rs_ctor_tag_of_liveExpr hx
    apply wp_call_ro_is_ptr hIsPtr
    simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    c0_hsteps
    refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
    by_cases ht5 : t = 5
    · subst ht5; obtain ⟨fp, ap, rfl, hfp, hap⟩ := h5 rfl
      have hc0 := rs_roArr0 harr; have hc1 := rs_roArr1 harr
      c0_hsteps; exact hCont fp ap hfp hap hc0 (by rwa [BitVec.add_assoc] at hc1)
    · have hne5 : BitVec.ofNat 32 t ≠ 5#32 := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht5 this
      c0_hsteps; exact hQ0
  refine hGuardApp he fun f1 a1 hf1 ha1 hc0 hc1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off hc1) hmOk ?_
  apply wp_call_of_spec; apply hBvar
  refine ⟨H, mOk, mBad, R, ha1, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using hc0) hmOk ?_
  refine hGuardApp hf1 fun f2 a2 hf2 ha2 hc0' hc1' => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off hc1') hmOk ?_
  apply wp_call_of_spec; apply hBvar
  refine ⟨H, mOk, mBad, R, ha2, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using hc0') hmOk ?_
  refine hGuardApp hf2 fun hd a3 hhd ha3 hc0'' hc1'' => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off hc1'') hmOk ?_
  apply wp_call_of_spec; apply hBvar
  refine ⟨H, mOk, mBad, R, ha3, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using hc0'') hmOk ?_
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, _, h4, _, _⟩ :=
    rs_ctor_tag_of_liveExpr hhd
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht4 : t = 4
  · subst ht4; obtain ⟨np, lsp, rfl, hNp, ⟨hRoL, us, hus⟩⟩ := h4 rfl
    have hcH0 := rs_roArr0 harr; have hcH1 := rs_roArr1 harr
    c0_hsteps
    refine wp_call_ro_ctor_get hGet (by simpa using hcH0) hmOk ?_
    apply wp_call_of_spec; apply hS2
    refine ⟨H, mOk, mBad, R, hNp, hm, fun _ _ => ?_⟩
    c0_hsteps; · exact hQ0
    refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at hcH1)) hmOk ?_
    cases us with
    | nil =>
      rw [LkListRealizes] at hus; subst hus
      apply wp_call_ro_is_ptr hIsPtr; simp [Arg.val]; c0_hsteps; exact hQ0
    | cons u0 _ =>
      rcases hus with ⟨lvP, _, hctL, hu0, _⟩
      obtain ⟨lhdr, lhne, lhev, lhtg, _, lhcH, lharr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRoL (rs_liveCtor_good hctL)
      have lhc0 := rs_roArr0 lharr; have lhc1 := rs_roArr1 lharr
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr lhne, lhev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      c0_hsteps
      refine wp_call_ro_obj_tag_ptr hTag lhne lhev lhcH hmOk ?_; rw [lhtg]
      c0_hsteps
      refine wp_call_ro_ctor_get hGet (roCell64_off (by rwa [BitVec.add_assoc] at lhc1)) hmOk ?_
      c0_hsteps; · exact hQ0
      refine wp_call_ro_ctor_get hGet (by simpa using lhc0) hmOk ?_
      apply wp_call_of_spec; apply hLP
      exact ⟨H, mOk, mBad, R, ⟨hRoL, u0, hu0⟩, huNm, hm, fun r hr => hQ r hr⟩
  · have hne4 : BitVec.ofNat 32 t ≠ 4#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht4 this
    c0_hsteps; exact hQ0

private theorem rs_guard_forallE {Γ : Env} {Q : Post [i32]} {X : XPost}
    {H : LkHeapMap} {mOk mBad m : Mem 64} {R : Mem 64 → Prop} {x : BitVec 64}
    {k : Expr Val Cont [i32]}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hx : PlugRoExpr H mOk mBad x) (hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m)
    (hQ0 : Q (0#32, ()) m)
    (hCont : ∀ dp bp, PlugRoExpr H mOk mBad dp → PlugRoExpr H mOk mBad bp →
      RoCell64 mOk (x + 16#64) dp → RoCell64 mOk (x + 24#64) bp → wp Γ Q X k m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_ro_is_ptr" (Arg.var x, ()) fun p =>
      .let_ (op2 (OpCode.cmp CmpOp.eq i32 .bool) (Arg.var p.1) (Arg.imm 0)) fun c =>
      .jnz (Arg.var c.1) (.ret (Arg.imm 0, ()))
        (.call (as := [i64]) (bs := [i32]) "lk_ro_obj_tag" (Arg.var x, ()) fun p2 =>
          .let_ (op2 (OpCode.cmp CmpOp.ne i32 .bool) (Arg.var p2.1) (Arg.imm 7)) fun c2 =>
          .jnz (Arg.var c2.1) (.ret (Arg.imm 0, ())) k)) m := by
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, _, _, _, h7⟩ :=
    rs_ctor_tag_of_liveExpr hx
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht7 : t = 7
  · subst ht7; obtain ⟨_, dp, bp, rfl, _, hdp, hbp⟩ := h7 rfl
    have hc1 := rs_roArr1 harr; have hc2 := rs_roArr2 harr
    c0_hsteps
    exact hCont dp bp hdp hbp (by rwa [BitVec.add_assoc] at hc1) (by rwa [BitVec.add_assoc] at hc2)
  · have hne7 : BitVec.ofNat 32 t ≠ 7#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht7 this
    c0_hsteps; exact hQ0

private theorem rs_guard_app {Γ : Env} {Q : Post [i32]} {X : XPost}
    {H : LkHeapMap} {mOk mBad m : Mem 64} {R : Mem 64 → Prop} {x : BitVec 64}
    {k : Expr Val Cont [i32]}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hx : PlugRoExpr H mOk mBad x) (hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m)
    (hQ0 : Q (0#32, ()) m)
    (hCont : ∀ fp ap, PlugRoExpr H mOk mBad fp → PlugRoExpr H mOk mBad ap →
      RoCell64 mOk (x + 8#64) fp → RoCell64 mOk (x + 16#64) ap → wp Γ Q X k m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_ro_is_ptr" (Arg.var x, ()) fun p =>
      .let_ (op2 (OpCode.cmp CmpOp.eq i32 .bool) (Arg.var p.1) (Arg.imm 0)) fun c =>
      .jnz (Arg.var c.1) (.ret (Arg.imm 0, ()))
        (.call (as := [i64]) (bs := [i32]) "lk_ro_obj_tag" (Arg.var x, ()) fun p2 =>
          .let_ (op2 (OpCode.cmp CmpOp.ne i32 .bool) (Arg.var p2.1) (Arg.imm 5)) fun c2 =>
          .jnz (Arg.var c2.1) (.ret (Arg.imm 0, ())) k)) m := by
  obtain ⟨hdr, t, objs, _, htLe, hne, hev, htg, hcH, harr, _, _, _, _, h5, _⟩ :=
    rs_ctor_tag_of_liveExpr hx
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  c0_hsteps
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hmOk ?_; rw [htg]
  by_cases ht5 : t = 5
  · subst ht5; obtain ⟨fp, ap, rfl, hfp, hap⟩ := h5 rfl
    have hc0 := rs_roArr0 harr; have hc1 := rs_roArr1 harr
    c0_hsteps; exact hCont fp ap hfp hap hc0 (by rwa [BitVec.add_assoc] at hc1)
  · have hne5 : BitVec.ofNat 32 t ≠ 5#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht5 this
    c0_hsteps; exact hQ0

private theorem rs_check_propext_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" rsExprBvarSafeSpec)
    (hSort0 : Γ.Has "lk_sf_expr_is_sort_zero" rsExprSort0SafeSpec)
    (hConst0 : Γ.Has "lk_sf_expr_is_const0" rsExprConst0SafeSpec)
    (hConst1 : Γ.Has "lk_sf_expr_is_const1_lvl" rsExprConst1SafeSpec) :
    ∀ xs m Q X, rsExprSort0SafeSpec xs m Q X →
      Func.wp Γ lk_sf_check_propext_type.body xs m Q X := by
  dsimp [lk_sf_check_propext_type]
  rintro ⟨ty, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, hty, hm, hQ⟩
  unfold Func.wp lk_sf_check_propext_type_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  refine rs_guard_forallE hIsPtr hTag hty hmOk hQ0 fun d0 b1 hd0 hb1 c01 c02 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c01) hmOk ?_
  apply wp_call_of_spec; apply hSort0; refine ⟨H, mOk, mBad, R, hd0, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c02) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb1 hmOk hQ0 fun d1 b2 hd1 hb2 c11 c12 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c11) hmOk ?_
  apply wp_call_of_spec; apply hSort0; refine ⟨H, mOk, mBad, R, hd1, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c12) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb2 hmOk hQ0 fun dIff ret hdIff hret c21 c22 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c21) hmOk ?_
  refine rs_guard_app hIsPtr hTag hdIff hmOk hQ0 fun iff1 aIff hiff1 haIff ci0 ci1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ci1) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, haIff, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ci0) hmOk ?_
  refine rs_guard_app hIsPtr hTag hiff1 hmOk hQ0 fun iff0 aIff1 hiff0 haIff1 ci0' ci1' => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ci1') hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, haIff1, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ci0') hmOk ?_
  apply wp_call_of_spec; apply hConst0; refine ⟨H, mOk, mBad, R, hiff0, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c22) hmOk ?_
  refine rs_guard_app hIsPtr hTag hret hmOk hQ0 fun eq2 rArg heq2 hrArg cr0 cr1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off cr1) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hrArg, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using cr0) hmOk ?_
  refine rs_guard_app hIsPtr hTag heq2 hmOk hQ0 fun eq1 e2Arg heq1 he2Arg ce0 ce1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ce1) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, he2Arg, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ce0) hmOk ?_
  refine rs_guard_app hIsPtr hTag heq1 hmOk hQ0 fun eq0 e1Arg heq0 he1Arg ce0' ce1' => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ce1') hmOk ?_
  apply wp_call_of_spec; apply hSort0; refine ⟨H, mOk, mBad, R, he1Arg, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ce0') hmOk ?_
  apply wp_call_of_spec; apply hConst1
  exact ⟨H, mOk, mBad, R, heq0, fun h => False.elim (h rfl), hm, fun r hr => hQ r hr⟩

private theorem rs_check_choice_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" rsExprBvarSafeSpec)
    (hSortP : Γ.Has "lk_sf_expr_is_sort_param" rsExprSortPSafeSpec)
    (hConst1 : Γ.Has "lk_sf_expr_is_const1_lvl" rsExprConst1SafeSpec) :
    ∀ xs m Q X, rsExprSortPSafeSpec xs m Q X → Func.wp Γ lk_sf_check_choice_type.body xs m Q X := by
  dsimp [lk_sf_check_choice_type]
  rintro ⟨ty, uNm, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, hty, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_check_choice_type_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  refine rs_guard_forallE hIsPtr hTag hty hmOk hQ0 fun d0 b1 hd0 hb1 c01 c02 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c01) hmOk ?_
  apply wp_call_of_spec; apply hSortP; refine ⟨H, mOk, mBad, R, hd0, huNm, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c02) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb1 hmOk hQ0 fun dNe ret hdNe hret c11 c12 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c12) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hret, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c11) hmOk ?_
  refine rs_guard_app hIsPtr hTag hdNe hmOk hQ0 fun ne0 neA hne0 hneA cn0 cn1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off cn1) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hneA, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using cn0) hmOk ?_
  apply wp_call_of_spec; apply hConst1
  exact ⟨H, mOk, mBad, R, hne0, fun _ => huNm, hm, fun r hr => hQ r hr⟩

private theorem rs_check_quot_sound_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hBvar : Γ.Has "lk_sf_expr_is_bvar" rsExprBvarSafeSpec)
    (hSort0 : Γ.Has "lk_sf_expr_is_sort_zero" rsExprSort0SafeSpec)
    (hSortP : Γ.Has "lk_sf_expr_is_sort_param" rsExprSortPSafeSpec)
    (hConst1 : Γ.Has "lk_sf_expr_is_const1_lvl" rsExprConst1SafeSpec)
    (hQmk : Γ.Has "lk_sf_expr_is_quot_mk_app" rsExprQuotMkSafeSpec) :
    ∀ xs m Q X, rsExprSortPSafeSpec xs m Q X →
      Func.wp Γ lk_sf_check_quot_sound_type.body xs m Q X := by
  dsimp [lk_sf_check_quot_sound_type]
  rintro ⟨ty, uNm, ⟨⟩⟩ m Q X ⟨H, mOk, mBad, R, hty, huNm, hm, hQ⟩
  unfold Func.wp lk_sf_check_quot_sound_type_body; dsimp only
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  refine rs_guard_forallE hIsPtr hTag hty hmOk hQ0 fun d0 b1 hd0 hb1 c01 c02 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c01) hmOk ?_
  apply wp_call_of_spec; apply hSortP; refine ⟨H, mOk, mBad, R, hd0, huNm, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c02) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb1 hmOk hQ0 fun r1 b2 hr1 hb2 c11 c12 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c11) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hr1 hmOk hQ0 fun r1d r2 hr1d hr2 cr11 cr12 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off cr11) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hr1d, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off cr12) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hr2 hmOk hQ0 fun r2d r2b hr2d hr2b cr21 cr22 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off cr21) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hr2d, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off cr22) hmOk ?_
  apply wp_call_of_spec; apply hSort0; refine ⟨H, mOk, mBad, R, hr2b, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c12) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb2 hmOk hQ0 fun d2 b3 hd2 hb3 c21 c22 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c21) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hd2, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c22) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb3 hmOk hQ0 fun d3 b4 hd3 hb4 c31 c32 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c31) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hd3, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c32) hmOk ?_
  refine rs_guard_forallE hIsPtr hTag hb4 hmOk hQ0 fun hTy ret hhTy hret c41 c42 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off c41) hmOk ?_
  refine rs_guard_app hIsPtr hTag hhTy hmOk hQ0 fun h1 hA hh1 hhA ch0 ch1 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ch1) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hhA, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ch0) hmOk ?_
  refine rs_guard_app hIsPtr hTag hh1 hmOk hQ0 fun h0 hA1 hh0 hhA1 ch0' ch1' => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ch1') hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hhA1, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ch0') hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hh0, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (roCell64_off c42) hmOk ?_
  refine rs_guard_app hIsPtr hTag hret hmOk hQ0 fun eq2 rA heq2 hrA ce20 ce21 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ce21) hmOk ?_
  apply wp_call_of_spec; apply hQmk; refine ⟨H, mOk, mBad, R, hrA, huNm, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ce20) hmOk ?_
  refine rs_guard_app hIsPtr hTag heq2 hmOk hQ0 fun eq1 e2A heq1 he2A ce10 ce11 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ce11) hmOk ?_
  apply wp_call_of_spec; apply hQmk; refine ⟨H, mOk, mBad, R, he2A, huNm, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ce10) hmOk ?_
  refine rs_guard_app hIsPtr hTag heq1 hmOk hQ0 fun eq0 qt heq0 hqt ce00 ce01 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off ce01) hmOk ?_
  refine rs_guard_app hIsPtr hTag hqt hmOk hQ0 fun qt1 qA hqt1 hqA cq10 cq11 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off cq11) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hqA, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using cq10) hmOk ?_
  refine rs_guard_app hIsPtr hTag hqt1 hmOk hQ0 fun qt0 qA1 hqt0 hqA1 cq00 cq01 => ?_
  refine wp_call_ro_ctor_get hGet (roCell64_off cq01) hmOk ?_
  apply wp_call_of_spec; apply hBvar; refine ⟨H, mOk, mBad, R, hqA1, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using cq00) hmOk ?_
  apply wp_call_of_spec; apply hConst1
  refine ⟨H, mOk, mBad, R, hqt0, fun _ => huNm, hm, fun _ _ => ?_⟩
  c0_hsteps; · exact hQ0
  refine wp_call_ro_ctor_get hGet (by simpa using ce00) hmOk ?_
  apply wp_call_of_spec; apply hConst1
  exact ⟨H, mOk, mBad, R, heq0, fun _ => huNm, hm, fun r hr => hQ r hr⟩

private def rsCanonAxSpecsSafe : LkSfCanonAxSpecs where
  S_isPtr := lkRoIsPtrSpec
  S_tag := lkRoObjTagSpec
  S_cget := lkRoCtorGetSpec
  S_u8 := lkRoCtorGetU8Spec
  S_str1 := rsNameStr1SafeSpec
  S_str2 := rsNameStr2SafeSpec
  S_propext := rsExprSort0SafeSpec
  S_quot := rsExprSortPSafeSpec
  S_choice := rsExprSortPSafeSpec

private theorem rs_canonAxSafe_implies_cps {ciP : BitVec 64} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (h : lkSfCheckCanonStd3AxSafeSpec (ciP, ()) m Q X) :
    lkSfCheckCanonStd3AxiomSpec rsCanonAxSpecsSafe (ciP, ()) m Q X := by
  rcases h with ⟨H, mOk, mBad, ci, R, hRo, hBad, hci, hm, hQ⟩
  obtain ⟨ciHdr, vP, cvP, nmP, lpsP, tyP, t, _, u8B, htLe, hne, hev, htg, hvne, hvev, hcne, hcev,
    hcH, hcV, hcCv, hcNm, hcLps, hcTy, hNm, hTy, ⟨lps, hlps⟩, hU0, _, _, _, _, _⟩ :=
    rs_cinfo_hdr_v_cval hRo hBad hci
  have hmOk : (Eq mOk ⋆ (Eq mBad ⋆ R)) m := by fperm hm
  have hQ0 : Q (0#32, ()) m := hQ 0#32 (Or.inl rfl)
  have hLift : ∀ {a v}, RoCell64 mOk a v → ∃ Rf, (cell64 a v ⋆ Rf) m := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ (Eq mBad ⋆ R), by have h1 := sep_mono (P := Eq mOk) (fun _ hx => hx ▸ hmc) hmOk; fperm h1⟩
  dsimp only [lkSfCheckCanonStd3AxiomSpec, rsCanonAxSpecsSafe, lkCps, lkRoIsPtrSpec]
  simp only [bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
  obtain ⟨Rh, hmH⟩ := hLift hcH
  refine Or.inr (Or.inr ⟨ciHdr, Rh, hne, hev, hmH, ?_⟩)
  dsimp only; rw [htg]
  by_cases ht0 : t = 0
  · subst ht0
    rw [ite_eq_right (by decide)]
    obtain ⟨Rv, hmV⟩ := hLift hcV
    refine ⟨vP, Rv, by simpa using hmV, ?_⟩
    simp only [bne_iff_ne.mpr hvne, hvev, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
    obtain ⟨_, hc8⟩ := hU0 rfl
    rcases hc8 with ⟨R8, hm8⟩
    have hm8' : (cell (t := i8) (vP + 8#64 + 8#64) u8B ⋆ (R8 ⋆ (Eq mBad ⋆ R))) m := by
      have h1 := sep_mono (P := Eq mOk) (fun _ hx => hx ▸ hm8) hmOk; fperm h1
    refine ⟨u8B, _, by simpa using hm8', ?_⟩
    dsimp only
    by_cases hiu : u8B.setWidth 32 ≠ 0#32
    · rw [ite_eq_left hiu]; exact hQ0
    rw [ite_eq_right hiu]
    obtain ⟨Rcv, hmCv⟩ := hLift hcCv
    refine ⟨cvP, Rcv, by simpa using hmCv, ?_⟩
    simp only [bne_iff_ne.mpr hcne, hcev, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
    obtain ⟨Rnm, hmNm⟩ := hLift hcNm
    obtain ⟨Rlps, hmLps⟩ := hLift hcLps
    obtain ⟨Rty, hmTy⟩ := hLift hcTy
    refine ⟨nmP, Rnm, by simpa using hmNm, lpsP, Rlps, by simpa [BitVec.add_assoc] using hmLps,
      tyP, Rty, by simpa [BitVec.add_assoc] using hmTy, ?_⟩
    refine ⟨H, mOk, mBad, R, hNm, hm, fun r1 _ => ?_⟩
    dsimp only
    by_cases hr1 : r1 ≠ 0#32
    · rw [ite_eq_left hr1]
      by_cases hl1 : lpsP ≠ 1#64
      · rw [ite_eq_left hl1]; exact hQ0
      · rw [ite_eq_right hl1]; exact ⟨H, mOk, mBad, R, hTy, hm, fun r hr => hQ r hr⟩
    rw [ite_eq_right hr1]
    cases lps with
    | nil =>
      rw [LiveLpsIn, LkListRealizes] at hlps; subst hlps
      simp only [show (1#64 != 0#64 && (1#64 &&& 1#64) == 0#64) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact hQ0
    | cons u0 us =>
      rcases hlps with ⟨u0P, tlP, hctL, hu0, _⟩
      obtain ⟨lhdr, lhne, lhev, lhtg, _, lhcH, lharr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (rs_liveCtor_good hctL)
      have lhc0 := rs_roArr0 lharr; have lhc1 := rs_roArr1 lharr
      simp only [bne_iff_ne.mpr lhne, lhev, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
      obtain ⟨Rlh, hmlh⟩ := hLift lhcH
      refine Or.inr (Or.inr ⟨lhdr, Rlh, lhne, lhev, hmlh, ?_⟩)
      dsimp only; rw [lhtg, ite_eq_right (by decide)]
      obtain ⟨Rlt, hmlt⟩ := hLift (by rwa [BitVec.add_assoc] at lhc1)
      refine ⟨tlP, Rlt, by simpa [BitVec.add_assoc] using hmlt, ?_⟩
      dsimp only
      by_cases htl1 : tlP ≠ 1#64
      · rw [ite_eq_left htl1]; exact hQ0
      rw [ite_eq_right htl1]
      obtain ⟨Rlu, hmlu⟩ := hLift lhc0
      refine ⟨u0P, Rlu, by simpa using hmlu, ?_⟩
      dsimp only
      by_cases hu0p : (u0P != 0#64 && (u0P &&& 1#64) == 0#64) = false
      · rw [hu0p]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hQ0
      have hu0pT : (u0P != 0#64 && (u0P &&& 1#64) == 0#64) = true := by
        cases h : (u0P != 0#64 && (u0P &&& 1#64) == 0#64) <;> simp_all
      rw [hu0pT]; simp only [↓reduceIte, show ¬ ((1#32 : BitVec 32) = 0#32) by decide]
      refine ⟨H, mOk, mBad, R, hNm, hm, fun r2 _ => ?_⟩
      dsimp only
      by_cases hr2 : r2 ≠ 0#32
      · rw [ite_eq_left hr2]
        exact ⟨H, mOk, mBad, R, hTy, ⟨hRo, hBad, u0, hu0⟩, hm, fun r hr => hQ r hr⟩
      rw [ite_eq_right hr2]
      refine ⟨H, mOk, mBad, R, hNm, hm, fun r3 _ => ?_⟩
      dsimp only
      by_cases hr3 : r3 ≠ 0#32
      · rw [ite_eq_left hr3]
        exact ⟨H, mOk, mBad, R, hTy, ⟨hRo, hBad, u0, hu0⟩, hm, fun r hr => hQ r hr⟩
      rw [ite_eq_right hr3]; exact hQ0
  · have hne0 : BitVec.ofNat 32 t ≠ 0#32 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact ht0 this
    rw [ite_eq_left hne0]; exact hQ0

/-! ## 3. Zero-`hEnvSub` `LkSfStd3Specs` & `sfCanonΓL1` Lifter -/

private theorem rs_sub_filt {xs : List Fn} (p : Fn → Bool) {ys : List Fn}
    (h : xs.filter p = ys) : List.Sublist ys xs :=
  h ▸ List.filter_sublist

private theorem rs_wpHook_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (f : Fn) (S : Spec f.as f.rs) (hf : f ∈ lkWpHookMod.fns)
    (hspec : (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs)
    (hlive : sfIsLiveName f.name = true) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S :=
  fun xs m Q X hs => sfCanonΓL1_embeds_wpHook ro hnd f hf hlive xs m Q X X
    (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hspec rfl xs m Q X hs)

private theorem rs_wpHook_sub_rtCoreEnv {fs : List Fn} (h : List.Sublist fs lkWpHookMod.fns) :
    List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact ((List.nil_sublist _).append h).trans (List.sublist_append_left _ _)

private theorem rs_axSub {ws dec : List Fn} (hw : List.Sublist ws lkWpHookMod.fns)
    (hd : List.Sublist dec lkSfCanonAxiomSrc_fns) :
    List.Sublist (ws ++ dec) lkSfRtCoreEnv_fns := by
  have hD : List.Sublist dec lkSfDecodeLayer1_fns :=
    (hd.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
      |>.trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  dsimp only [lkSfRtCoreEnv_fns]
  have h1 : List.Sublist ([] ++ ws) ((Core.Abstract.lkCoreFullMod.fns ++ lkDecl_fns ++
      lkSfEnvLocalCore_fns ++ lkSfEnvLocalRt_fns ++ lkStd3CleanCache_fns ++ lkWhnfCore_fns ++
      lkC0pp1Util_fns ++ Runtime.RbMap.lkRbMap_fns ++ lkSfBufferCore_fns ++ lkExprMap_fns ++
      lkLocalCtx_fns ++ lkQuot_fns) ++ lkWpHookMod.fns) :=
    (List.nil_sublist _).append hw
  simpa only [List.nil_append, List.append_assoc] using h1.append hD

private theorem rs_axSub2 (ws dec1 : List Fn) {f : Fn} (hw : List.Sublist ws lkWpHookMod.fns)
    (hd : List.Sublist (dec1 ++ [f]) lkSfCanonAxiomSrc_fns) :
    List.Sublist ((ws ++ dec1) ++ [f]) lkSfRtCoreEnv_fns := by
  simpa only [List.append_assoc] using rs_axSub hw hd

private theorem rs_wpHook_mem {f : Fn} (h : List.Sublist [f] lkWpHookMod.fns) :
    f ∈ lkWpHookMod.fns := h.subset List.mem_cons_self

private theorem rs_memCodec {s : SpecEntry} (h : s ∈ lkHookCodecSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_left _ h))))

private theorem rs_memEnv {s : SpecEntry} (h : s ∈ lkHookEnvSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_append_right _ h))))

private theorem rs_memPG {s : SpecEntry} (h : s ∈ lkHookProofGateSpecs) :
    s ∈ lkWpHookFullSpecs :=
  List.mem_append_left _ (List.mem_append_right _ h)

local macro "rs_mem_spec" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]
             repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

public section

/-- Lift zero-`hEnvSub` `lk_ro_cinfo_is_safe_decl` (`lkRoCinfoIsSafeDeclSafeSpec`) AND
`lk_sf_check_canon_std3_axiom` (`lkSfCheckCanonStd3AxSafeSpec`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro`! -/
theorem sfCanonΓL1_has_cinfo_safe_and_canon_ax (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_cinfo_is_safe_decl" lkRoCinfoIsSafeDeclSafeSpec ∧
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_canon_std3_axiom"
      lkSfCheckCanonStd3AxSafeSpec := by
  have hIsPtr := rs_wpHook_has ro hnd lk_ro_is_ptr lkRoIsPtrSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_is_ptr") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hIsSc := rs_wpHook_has ro hnd lk_ro_is_scalar lkRoIsScalarSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_is_scalar") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hTag := rs_wpHook_has ro hnd lk_ro_obj_tag lkRoObjTagSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_obj_tag") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hGet := rs_wpHook_has ro hnd lk_ro_ctor_get lkRoCtorGetSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_ctor_get") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hGet8 := rs_wpHook_has ro hnd lk_ro_ctor_get_u8 lkRoCtorGetU8Spec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_ctor_get_u8") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hMv := rs_wpHook_has ro hnd lk_ro_mpz_valid lkRoMpzValidSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_mpz_valid") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hStrEq := rs_wpHook_has ro hnd lk_ro_string_eq lkRoStringEqSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_string_eq") (by t_kernel_rfl)))
    (rs_memCodec (by rs_mem_spec lkHookCodecSpecs)) (by t_kernel_rfl)
  have hHash := rs_wpHook_has ro hnd lk_ro_name_hash lkRoNameHashSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_name_hash") (by t_kernel_rfl)))
    (rs_memEnv (by rs_mem_spec lkHookEnvSpecs)) (by t_kernel_rfl)
  have hStrP := rs_wpHook_has ro hnd lk_ro_str_eq_packed lkRoStrEqPackedSpec
    (rs_wpHook_mem (rs_sub_filt (·.name == "lk_ro_str_eq_packed") (by t_kernel_rfl)))
    (rs_memPG (by rs_mem_spec lkHookProofGateSpecs)) (by t_kernel_rfl)
  have hNatEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_nat_eq" lkRoNatEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_scalar, lk_ro_mpz_valid]) (f := lk_ro_nat_eq)
      (rs_wpHook_sub_rtCoreEnv (rs_sub_filt (fun f => f.name == "lk_ro_is_scalar" ||
        f.name == "lk_ro_mpz_valid" || f.name == "lk_ro_nat_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_nat_eq_wf (by t_kernel_rfl) (by t_kernel_rfl) lkRoNatEqSafeSpec_xfree
      (fun xs m Q hs => lk_ro_nat_eq_safe_wp _ hIsSc hMv xs m Q _ hs)
  have hLpe : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_last_part_eq"
      lkRoNameLastPartEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_eq, lk_ro_string_eq])
      (f := lk_ro_name_last_part_eq)
      (rs_wpHook_sub_rtCoreEnv (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_nat_eq" ||
        f.name == "lk_ro_string_eq" || f.name == "lk_ro_name_last_part_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_last_part_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameLastPartEqSafeSpec_xfree
      (fun xs m Q hs =>
        lk_ro_name_last_part_eq_safe_wp _ hIsPtr hTag hGet hNatEq hStrEq xs m Q _ hs)
  have hNeq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_ctor_get, lk_ro_name_hash, lk_ro_name_last_part_eq])
      (f := lk_ro_name_eq)
      (rs_wpHook_sub_rtCoreEnv (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_hash" ||
        f.name == "lk_ro_name_last_part_eq" || f.name == "lk_ro_name_eq") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_eq_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoNameEqSafeSpec_xfree
      (fun xs m Q hs => lk_ro_name_eq_safe_wp _ hIsPtr hGet hHash hLpe xs m Q _ hs)
  have hQtag : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_std_quot_tag" lkRoStdQuotTagSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed])
      (f := lk_ro_std_quot_tag)
      (rs_wpHook_sub_rtCoreEnv (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_str_eq_packed"
          ||
        f.name == "lk_ro_std_quot_tag") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_std_quot_tag_wf (by t_kernel_rfl) (by t_kernel_rfl)
      lkRoStdQuotTagSafeSpec_xfree
      (fun xs m Q hs => lk_ro_std_quot_tag_safe_wp _ hIsPtr hTag hGet hStrP xs m Q _ hs)
  have hStdAxNm : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_is_std3_axiom"
      lkRoNameIsStd3AxSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed])
      (f := lk_ro_name_is_std3_axiom)
      (rs_wpHook_sub_rtCoreEnv (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_str_eq_packed"
          ||
        f.name == "lk_ro_name_is_std3_axiom") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_name_is_std3_axiom_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ro_name_is_std3_axiom_safe_wp _ hIsPtr hTag hGet hStrP xs m Q _ hs)
  have hSafe : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_cinfo_is_safe_decl"
      lkRoCinfoIsSafeDeclSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_ctor_get_u8,
        lk_ro_name_is_std3_axiom, lk_ro_std_quot_tag])
      (f := lk_ro_cinfo_is_safe_decl)
      (rs_wpHook_sub_rtCoreEnv (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" ||
        f.name == "lk_ro_obj_tag" || f.name == "lk_ro_ctor_get" || f.name == "lk_ro_ctor_get_u8" ||
        f.name == "lk_ro_name_is_std3_axiom" || f.name == "lk_ro_std_quot_tag" ||
        f.name == "lk_ro_cinfo_is_safe_decl") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_ro_cinfo_is_safe_decl_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ro_cinfo_is_safe_decl_safe_wp _ hIsPtr hTag hGet hGet8 hQtag hStdAxNm
        xs m Q _ hs)
  -- Lift `lkSfCanonAxiomSrc` safe-miss helpers into `sfCanonΓL1`
  have hStr1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_name_is_str1" rsNameStr1SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed])
      (f := lk_sf_name_is_str1)
      (rs_axSub (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_str_eq_packed") (by t_kernel_rfl))
        (rs_sub_filt (·.name == "lk_sf_name_is_str1") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_name_is_str1_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) (fun xs m Q hs =>
        rs_name_is_str1_wp _ hIsPtr hTag hGet hStrP xs m Q _ hs)
  have hStr2 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_name_is_str2" rsNameStr2SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed,
        lk_sf_name_is_str1])
      (f := lk_sf_name_is_str2)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_str_eq_packed]
        [lk_sf_name_is_str1]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get" || f.name == "lk_ro_str_eq_packed") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_name_is_str1" || f.name == "lk_sf_name_is_str2")
          (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_name_is_str2_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_name_is_str2_wp _ hIsPtr hTag hGet hStrP hStr1 xs m Q _ hs)
  have hLvl1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_lvl_is_one" rsLvl1SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get])
      (f := lk_sf_lvl_is_one)
      (rs_axSub (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (·.name == "lk_sf_lvl_is_one") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_lvl_is_one_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) (fun xs m Q hs => rs_lvl_is_one_wp _ hIsPtr hTag hGet xs m Q _ hs)
  have hLvlP : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_lvl_is_param" rsLvlParamSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_name_eq])
      (f := lk_sf_lvl_is_param)
      (rs_axSub (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get" || f.name == "lk_ro_name_eq") (by t_kernel_rfl))
        (rs_sub_filt (·.name == "lk_sf_lvl_is_param") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_lvl_is_param_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_lvl_is_param_wp _ hIsPtr hTag hGet hNeq xs m Q _ hs)
  have hLvlM : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_lvl_is_max_one_param" rsLvlParamSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_lvl_is_one,
        lk_sf_lvl_is_param])
      (f := lk_sf_lvl_is_max_one_param)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get]
        [lk_sf_lvl_is_one, lk_sf_lvl_is_param]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_lvl_is_one" || f.name == "lk_sf_lvl_is_param" ||
          f.name == "lk_sf_lvl_is_max_one_param") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_lvl_is_max_one_param_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_lvl_is_max_one_param_wp _ hIsPtr hTag hGet hLvl1 hLvlP xs m Q _ hs)
  have hBvar : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_expr_is_bvar" rsExprBvarSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get])
      (f := lk_sf_expr_is_bvar)
      (rs_axSub (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (·.name == "lk_sf_expr_is_bvar") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_expr_is_bvar_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h) (fun xs m Q hs => rs_expr_is_bvar_wp _ hIsPtr hTag hGet xs m Q _ hs)
  have hSort0 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_expr_is_sort_zero" rsExprSort0SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get])
      (f := lk_sf_expr_is_sort_zero)
      (rs_axSub (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
        f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (·.name == "lk_sf_expr_is_sort_zero") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_expr_is_sort_zero_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_expr_is_sort_zero_wp _ hIsPtr hTag hGet xs m Q _ hs)
  have hSortP : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_expr_is_sort_param" rsExprSortPSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_lvl_is_param])
      (f := lk_sf_expr_is_sort_param)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get] [lk_sf_lvl_is_param]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_lvl_is_param" ||
          f.name == "lk_sf_expr_is_sort_param") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_expr_is_sort_param_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_expr_is_sort_param_wp _ hIsPtr hTag hGet hLvlP xs m Q _ hs)
  have hConst0 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_expr_is_const0" rsExprConst0SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_name_is_str1])
      (f := lk_sf_expr_is_const0)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get] [lk_sf_name_is_str1]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_name_is_str1" || f.name == "lk_sf_expr_is_const0")
          (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_expr_is_const0_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_expr_is_const0_wp _ hIsPtr hTag hGet hStr1 xs m Q _ hs)
  have hConst1 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_expr_is_const1_lvl"
      rsExprConst1SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_name_is_str1,
        lk_sf_lvl_is_one, lk_sf_lvl_is_param, lk_sf_lvl_is_max_one_param])
      (f := lk_sf_expr_is_const1_lvl)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get]
        [lk_sf_name_is_str1, lk_sf_lvl_is_one, lk_sf_lvl_is_param, lk_sf_lvl_is_max_one_param]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_name_is_str1" || f.name == "lk_sf_lvl_is_one" ||
          f.name == "lk_sf_lvl_is_param" || f.name == "lk_sf_lvl_is_max_one_param" ||
          f.name == "lk_sf_expr_is_const1_lvl") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_expr_is_const1_lvl_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_expr_is_const1_lvl_wp _ hIsPtr hTag hGet hStr1 hLvl1 hLvlP hLvlM
        xs m Q _ hs)
  have hQmk : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_expr_is_quot_mk_app"
      rsExprQuotMkSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_name_is_str2,
        lk_sf_lvl_is_param, lk_sf_expr_is_bvar])
      (f := lk_sf_expr_is_quot_mk_app)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get]
        [lk_sf_name_is_str2, lk_sf_lvl_is_param, lk_sf_expr_is_bvar]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_name_is_str2" || f.name == "lk_sf_lvl_is_param" ||
          f.name == "lk_sf_expr_is_bvar" || f.name == "lk_sf_expr_is_quot_mk_app")
            (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_expr_is_quot_mk_app_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_expr_is_quot_mk_app_wp _ hIsPtr hTag hGet hBvar hStr2 hLvlP xs m Q _ hs)
  have hProp : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_propext_type"
      rsExprSort0SafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_expr_is_bvar,
        lk_sf_expr_is_sort_zero, lk_sf_expr_is_const0, lk_sf_expr_is_const1_lvl])
      (f := lk_sf_check_propext_type)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get]
        [lk_sf_expr_is_bvar, lk_sf_expr_is_sort_zero, lk_sf_expr_is_const0,
         lk_sf_expr_is_const1_lvl]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_expr_is_bvar" ||
          f.name == "lk_sf_expr_is_sort_zero" || f.name == "lk_sf_expr_is_const0" ||
          f.name == "lk_sf_expr_is_const1_lvl" || f.name == "lk_sf_check_propext_type")
          (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_check_propext_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_check_propext_wp _ hIsPtr hTag hGet hBvar hSort0 hConst0 hConst1
        xs m Q _ hs)
  have hChoice : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_choice_type"
      rsExprSortPSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_expr_is_bvar,
        lk_sf_expr_is_sort_param, lk_sf_expr_is_const1_lvl])
      (f := lk_sf_check_choice_type)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get]
        [lk_sf_expr_is_bvar, lk_sf_expr_is_sort_param, lk_sf_expr_is_const1_lvl]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_expr_is_bvar" ||
          f.name == "lk_sf_expr_is_sort_param" || f.name == "lk_sf_expr_is_const1_lvl" ||
          f.name == "lk_sf_check_choice_type") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_check_choice_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_check_choice_wp _ hIsPtr hTag hGet hBvar hSortP hConst1 xs m Q _ hs)
  have hQsound : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_quot_sound_type"
      rsExprSortPSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_sf_expr_is_bvar,
        lk_sf_expr_is_sort_zero, lk_sf_expr_is_sort_param, lk_sf_expr_is_const1_lvl,
        lk_sf_expr_is_quot_mk_app])
      (f := lk_sf_check_quot_sound_type)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get]
        [lk_sf_expr_is_bvar, lk_sf_expr_is_sort_zero, lk_sf_expr_is_sort_param,
         lk_sf_expr_is_const1_lvl, lk_sf_expr_is_quot_mk_app]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_expr_is_bvar" ||
          f.name == "lk_sf_expr_is_sort_zero" || f.name == "lk_sf_expr_is_sort_param" ||
          f.name == "lk_sf_expr_is_const1_lvl" || f.name == "lk_sf_expr_is_quot_mk_app" ||
          f.name == "lk_sf_check_quot_sound_type") (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_check_quot_sound_type_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => rs_check_quot_sound_wp _ hIsPtr hTag hGet hBvar hSort0 hSortP hConst1 hQmk
        xs m Q _ hs)
  have hCanonAx : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_check_canon_std3_axiom"
      lkSfCheckCanonStd3AxSafeSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_ctor_get_u8,
        lk_sf_name_is_str1, lk_sf_name_is_str2, lk_sf_check_propext_type,
        lk_sf_check_choice_type, lk_sf_check_quot_sound_type])
      (f := lk_sf_check_canon_std3_axiom)
      (rs_axSub2 [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_ctor_get_u8]
        [lk_sf_name_is_str1, lk_sf_name_is_str2, lk_sf_check_propext_type,
         lk_sf_check_choice_type, lk_sf_check_quot_sound_type]
        (rs_sub_filt (fun f => f.name == "lk_ro_is_ptr" || f.name == "lk_ro_obj_tag" ||
          f.name == "lk_ro_ctor_get" || f.name == "lk_ro_ctor_get_u8") (by t_kernel_rfl))
        (rs_sub_filt (fun f => f.name == "lk_sf_name_is_str1" || f.name == "lk_sf_name_is_str2" ||
          f.name == "lk_sf_check_propext_type" || f.name == "lk_sf_check_choice_type" ||
          f.name == "lk_sf_check_quot_sound_type" || f.name == "lk_sf_check_canon_std3_axiom")
          (by t_kernel_rfl)))
      (by t_kernel_rfl) lk_sf_check_canon_std3_axiom_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_sf_check_canon_std3_axiom_wp _ rsCanonAxSpecsSafe
        (fun _ _ _ _ _ _ h hi => hi _ _ h)
        (fun _ _ _ _ _ _ h hi => by
          rcases h with ⟨a, hq⟩ | ⟨a, hq⟩ | ⟨a, b, c, d, e, hq⟩
          · exact Or.inl ⟨a, hi _ _ hq⟩
          · exact Or.inr (Or.inl ⟨a, hi _ _ hq⟩)
          · exact Or.inr (Or.inr ⟨a, b, c, d, e, hi _ _ hq⟩))
        (fun _ _ _ _ _ _ ⟨v, R, hm, hq⟩ hi => ⟨v, R, hm, hi _ _ hq⟩)
        (fun _ _ _ _ _ _ ⟨b, R, hm, hq⟩ hi => ⟨b, R, hm, hi _ _ hq⟩)
        (fun _ _ _ _ _ _ ⟨a, b, c, d, e, f, hq⟩ hi => ⟨a, b, c, d, e, f, fun r hr =>
          hi _ _ (hq r hr)⟩)
        (fun _ _ _ _ _ _ ⟨a, b, c, d, e, f, hq⟩ hi => ⟨a, b, c, d, e, f, fun r hr =>
          hi _ _ (hq r hr)⟩)
        (fun _ _ _ _ _ _ ⟨a, b, c, d, e, f, hq⟩ hi => ⟨a, b, c, d, e, f, fun r hr =>
          hi _ _ (hq r hr)⟩)
        (fun _ _ _ _ _ _ ⟨a, b, c, d, e, f, g, hq⟩ hi => ⟨a, b, c, d, e, f, g, fun r hr =>
          hi _ _ (hq r hr)⟩)
        (fun _ _ _ _ _ _ ⟨a, b, c, d, e, f, g, hq⟩ hi => ⟨a, b, c, d, e, f, g, fun r hr =>
          hi _ _ (hq r hr)⟩)
        hIsPtr hTag hGet hGet8 hStr1 hStr2 hProp hQsound hChoice xs m Q _
        (rs_canonAxSafe_implies_cps hs))
  exact ⟨hSafe, hCanonAx⟩

end

#assert_std3 lkRoNameIsStd3AxSafeSpec
#assert_std3 lkRoNameIsStd3AxSafeSpec_mono
#assert_std3 lkRoCinfoIsSafeDeclSafeSpec
#assert_std3 lkRoCinfoIsSafeDeclSafeSpec_mono
#assert_std3 lkSfCheckCanonStd3AxSafeSpec
#assert_std3 lkSfCheckCanonStd3AxSafeSpec_mono
#assert_std3 sfCanonΓL1_has_cinfo_safe_and_canon_ax

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoStd3
