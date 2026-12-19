/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 `lk_lctx_mk_pi` & `lk_lctx_mk_lambda` on `SfAlgLctxInvAt`
(`SingleFile/UnivAlgLctxWpBind`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of Targets 4 & 5
(`lk_lctx_mk_pi`, `lk_lctx_mk_lambda`) on `SfAlgLctxInvAt` (`LkTwoZoneExtInv` + exact `LkRcInv` +
`LiveVLCtxChainWfCastB` + `lkNameGenMem`), consumed by the closed zero-mock compiled environment
`sfAlgLctxCompiledEnv Ψ` in `UnivAlgLctxWpEnv.lean`:

1. **Pure Binding Semantics (`LkBindingDecl`, `lkLctxMkBindingFold`):** exact reverse-loop fold
   proved equal to `lkMkPiLamPure` (`remDead = false`), `lkMkPiLetPure` (`remDead = true`), and
   `VExpr.lams` (`isLam = true`, `VLCtxPushFVars`) via `trExprS_abstract_fvars`.
2. **Minimal Real-C0 Callee Contract (`LkAlgExprBindCallees`) & Zero-Assumption Fast-Path Instance
   (`lkAlgExprBindCallees_fast`):** parameterized by domain predicate `Dom`; `Dom := fun _ => True`
   gives the full general contract, while `Dom := LkExprBindFastOk` discharges ALL THREE Core
   callees (`lk_expr_abstract`, `lk_expr_has_loose_bvar`, `lk_expr_lower_loose_bvars`) with ZERO
   external assumptions directly from their real compiled C0 fast-path WPs!
3. **Target 4 (`lk_lctx_mk_pi`):** `sfa_mkPi_ok`, `sfa_mkPi_wp`, `sfa_mkPiLam_ok` (exact
   `lkMkPiLamPure`), `sfa_mkPiLet_ok` (exact `lkMkPiLetPure`).
4. **Target 5 (`lk_lctx_mk_lambda`):** `sfa_mkLambda_ok`, `sfa_mkLambda_wp`,
   `sfa_lctxMkLambda_defEq_ok` (`VLCtxPushFVars` → `TrExprS ... (VExpr.lams doms r')` + `lkExprLC`
   + `.proj`-free `denVOfHC`).
5. **Closed Zero-Mock Compiled Environment:** packaged in companion module `UnivAlgLctxWpEnv.lean`
   (`sfAlgLctxCompiledEnv Ψ` & `sfAlgLctxCompiledEnv_sound` over all 20 LocalCtx/Core fns in
   `lkSfRtLiveMod.fns` and `lkSfFullMod.fns`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs hiding u64VecMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding
  LkLiveObjAtH LkHeapNoDanglingH LkHeapMpzWf LiveFootprint liveExprIn_liveObjAtH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase hiding lkExprLC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLctxWpBind leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers -/

private theorem rcAdd1_comm_b (R : BitVec 64 → Nat) (a b : BitVec 64) :
    rcAdd1 (rcAdd1 R a) b = rcAdd1 (rcAdd1 R b) a := by
  funext q; unfold rcAdd1; omega

private theorem rcAdd1_rot3_b (R : BitVec 64 → Nat) (a b c : BitVec 64) :
    rcAdd1 (rcAdd1 (rcAdd1 R a) b) c = rcAdd1 (rcAdd1 (rcAdd1 R c) b) a := by
  funext q; unfold rcAdd1; omega

private theorem rcAdd1_rot4_b (R : BitVec 64 → Nat) (a b c d : BitVec 64) :
    rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R a) b) c) d =
      rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R d) b) c) a := by
  funext q; unfold rcAdd1; omega

private theorem closed_ctor_child_b {H : LkHeapMap} {S : BitVec 64 → Prop} {p q : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hcl : HeapClosed H S) (hS : S p) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : q ∈ objs) : S q :=
  hcl p q hS (Or.inl ⟨tag, objs, sc, hc, hm⟩)

private theorem listRel_getElem_b {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys →
      ∃ (_ : xs.length = ys.length), ∀ (i : Nat) (hi : i < xs.length), R xs[i] (ys[i]'(by omega))
  | [], [], .nil => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | _ :: _, _ :: _, .cons h1 hr => by
    obtain ⟨hl, hget⟩ := listRel_getElem_b hr
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact h1
    | succ j => exact hget j (Nat.lt_of_succ_lt_succ hi)

private theorem listRel_of_getElem_b {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} (hlen : xs.length = ys.length),
      (∀ (i : Nat) (hi : i < xs.length), R xs[i] (ys[i]'(by omega))) → ListRel R xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hlen, hget =>
    .cons (hget 0 (Nat.zero_lt_succ _))
      (listRel_of_getElem_b (Nat.succ.inj hlen) fun i hi => hget (i + 1) (Nat.succ_lt_succ hi))

private theorem cell64_agree_b {a v1 v2 : BitVec 64} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ R1) m) (h2 : (cell64 a v2 ⋆ R2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem cell_i8_agree_b {a : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i8) a v1 ⋆ R1) m) (h2 : (cell (t := i8) a v2 ⋆ R2) m) :
    v1 = v2 :=
  Option.some.inj ((loadVal_cell (by decide) h1).symm.trans (loadVal_cell (by decide) h2))

private theorem hdr_agree_b {a : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr a h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr a h2 ⋆ R2) m) : h1 = h2 := by
  change (cell64 a h1.toWord ⋆ R1) m at hm1
  change (cell64 a h2.toWord ⋆ R2) m at hm2
  have hw := cell64_agree_b hm1 hm2
  rw [← LeanObjHdr.fromWord_toWord h1, ← LeanObjHdr.fromWord_toWord h2, hw]

private theorem lkStringMemAt_unique_b {o : BitVec 64} {s1 s2 : List UInt8} {m : Mem 64}
    (h1 : lkStringMemAt o s1 m) (h2 : lkStringMemAt o s2 m) : s1 = s2 := by
  rcases h1 with ⟨hlt1, F1, hm1⟩; rcases h2 with ⟨hlt2, F2, hm2⟩
  have hlenBv : BitVec.ofNat 64 (s1.length + 1) = BitVec.ofNat 64 (s2.length + 1) :=
    cell64_agree_b (by fperm hm1) (by fperm hm2)
  have hlen : s1.length = s2.length := by
    have := congrArg BitVec.toNat hlenBv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
    omega
  apply List.ext_getElem hlen; intro i hi1 hi2
  obtain ⟨R1, hc1⟩ := bytes_get_cell hi1 (by omega) (by fperm hm1)
  obtain ⟨R2, hc2⟩ := bytes_get_cell hi2 (by omega) (by fperm hm2)
  have hbv := cell_i8_agree_b hc1 hc2
  exact UInt8.eq_of_toBitVec_eq hbv

private theorem lkNameMemAt_unique_b {H : LkHeapMap} (hwf : LkHeapWf H) {m : Mem 64} :
    ∀ {n1 n2 : LkName} {p : BitVec 64},
      lkNameMemAt (LiveNatIn H) m n1 p → lkNameMemAt (LiveNatIn H) m n2 p → n1 = n2
  | .anonymous, .anonymous, _, _, _ => rfl
  | .anonymous, .str _ _, _, h1, h2 => by
    dsimp only [lkNameMemAt] at h1 h2; subst h1; exact absurd h2.1 (by decide)
  | .anonymous, .num _ _, _, h1, h2 => by
    dsimp only [lkNameMemAt] at h1 h2; subst h1; exact absurd h2.1 (by decide)
  | .str _ _, .anonymous, _, h1, h2 => by
    dsimp only [lkNameMemAt] at h1 h2; subst h2; exact absurd h1.1 (by decide)
  | .num _ _, .anonymous, _, h1, h2 => by
    dsimp only [lkNameMemAt] at h1 h2; subst h2; exact absurd h1.1 (by decide)
  | .str p1 s1, .num p2 k2, p, ⟨_, h1, _, _, _, ht1, hm1, _, _⟩,
      ⟨_, h2, _, _, _, ht2, hm2, _, _⟩ => by
    have hEq := hdr_agree_b (by fperm hm1) (by fperm hm2); rw [hEq, ht2] at ht1; cases ht1
  | .num p1 k1, .str p2 s2, p, ⟨_, h1, _, _, _, ht1, hm1, _, _⟩,
      ⟨_, h2, _, _, _, ht2, hm2, _, _⟩ => by
    have hEq := hdr_agree_b (by fperm hm1) (by fperm hm2); rw [hEq, ht2] at ht1; cases ht1
  | .str pre1 s1, .str pre2 s2, p, ⟨_, _, pp1, sp1, _, _, hm1, hp1, hs1⟩,
      ⟨_, _, pp2, sp2, _, _, hm2, hp2, hs2⟩ => by
    have hpp := cell64_agree_b (a := p + 8#64) (by fperm hm1) (by fperm hm2); subst hpp
    have hsp := cell64_agree_b (a := p + 16#64) (by fperm hm1) (by fperm hm2); subst hsp
    rw [lkNameMemAt_unique_b hwf hp1 hp2, lkStringMemAt_unique_b hs1 hs2]
  | .num pre1 k1, .num pre2 k2, p, ⟨_, _, pp1, np1, _, _, hm1, hp1, hn1⟩,
      ⟨_, _, pp2, np2, _, _, hm2, hp2, hn2⟩ => by
    have hpp := cell64_agree_b (a := p + 8#64) (by fperm hm1) (by fperm hm2); subst hpp
    have hnp := cell64_agree_b (a := p + 16#64) (by fperm hm1) (by fperm hm2); subst hnp
    rw [lkNameMemAt_unique_b hwf hp1 hp2, liveNatIn_func hwf hn1 hn2]

private theorem vLCtxLookupFVar_none_of_fresh_b {fid : LkName} :
    ∀ {es : List (Option LkName × VLocalDecl)},
      (∀ entry ∈ es, entry.1 ≠ some fid) → vLCtxLookupFVar es fid = none
  | [], _ => rfl
  | (fv?, d) :: rest, hfr => by
    have hhd : fv? ≠ some fid := hfr (fv?, d) List.mem_cons_self
    have htl := vLCtxLookupFVar_none_of_fresh_b (fun e he => hfr e (List.mem_cons_of_mem _ he))
    cases fv? with
    | none => cases d <;> simp [vLCtxLookupFVar, htl]
    | some f0 =>
      have hne : (f0 == fid) = false := beq_eq_false_iff_ne.mpr fun h => hhd (h ▸ rfl)
      cases d <;> simp [vLCtxLookupFVar, hne, htl]

private theorem array64_cell_get_b (base : BitVec 64) :
    ∀ (xs : List (BitVec 64)) (k : Nat) (hk : k < xs.length) (R : Mem 64 → Prop) (m : Mem 64),
      xs.length * 8 < 2 ^ 64 → (array64 base xs ⋆ R) m →
      ∃ Rf, (cell64 (base + BitVec.ofNat 64 k * 8#64) xs[k] ⋆ Rf) m := by
  intro xs k hk R m hfit hm
  have hmul : BitVec.ofNat 64 k * 8#64 = BitVec.ofNat 64 (8 * k) := by
    apply BitVec.eq_of_toNat_eq
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_mul, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  rw [array64_focus base xs hk, ← hmul, sep_assoc] at hm
  exact ⟨_, hm⟩

private theorem u64VecMem_to_array64_b {fd fs fc : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P) m) :
    fs.toNat = fvPtrs.length ∧ fvPtrs.length * 8 < 2 ^ 64 ∧
      (fs ≠ 0#64 → fd ≠ 0#64) ∧ ∃ Rf, (array64 fd fvPtrs ⋆ Rf) m := by
  rcases sep_iff.mp h with ⟨m1, m2, rfl, hdisj, hu, hp⟩
  by_cases hc0 : fc = 0#64
  · rw [UnivTcInferCoreWpDefs.u64VecMem, ite_eq_left hc0] at hu
    rcases hu with ⟨rfl, rfl, rfl, hemp⟩
    refine ⟨rfl, by decide, fun h0 => absurd rfl h0, P, ?_⟩
    rw [array64_nil]
    exact sep_iff.mpr ⟨m1, m2, rfl, hdisj, hemp, hp⟩
  · rw [UnivTcInferCoreWpDefs.u64VecMem, ite_eq_right hc0] at hu
    rcases hu with ⟨hfd0, _, hlen, hszLe, hcapMax, _, _, hcapB, hfit, hmem⟩
    refine ⟨hlen.symm, by omega, fun _ => hfd0,
      region (fd + fs * 8#64) (fCapB - fs.toNat * 8) ⋆ P, ?_⟩
    have h1 : ((array64 fd fvPtrs ⋆ region (fd + fs * 8#64) (fCapB - fs.toNat * 8)) ⋆ P)
        (m1 ∪ m2) := sep_iff.mpr ⟨m1, m2, rfl, hdisj, hmem, hp⟩
    fperm h1

private theorem nodup_reverse_b {α : Type} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | a :: rest, h => by
    simp only [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact List.nodup_append.mpr ⟨nodup_reverse_b h.2, by simp, fun x hx y hy hxy => by
      rw [List.mem_singleton] at hy; subst hy; subst hxy
      exact h.1 (List.mem_reverse.mp hx)⟩

private theorem list_find?_of_nodup_rev_b {α : Type} (xs : List (LkName × α))
    (hnd : (xs.map Prod.fst).Nodup) :
    ∀ (i : Nat) (hi : i < xs.length),
      xs.reverse.find? (fun c => c.1 == xs[i].1) = some xs[i] := by
  have haux : ∀ (ys : List (LkName × α)), (ys.map Prod.fst).Nodup →
      ∀ (j : Nat) (hj : j < ys.length), ys.find? (fun c => c.1 == ys[j].1) = some ys[j] := by
    intro ys; induction ys with
    | nil => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | cons a rest ih =>
      intro hn j hj; simp only [List.map_cons, List.nodup_cons] at hn
      cases j with
      | zero => simp [List.find?]
      | succ j' =>
        have hj' := Nat.lt_of_succ_lt_succ hj
        have hne : (a.1 == rest[j'].1) = false := beq_eq_false_iff_ne.mpr fun heq =>
          hn.1 (heq ▸ List.mem_map.mpr ⟨rest[j'], List.getElem_mem hj', rfl⟩)
        simp [List.find?, hne, ih hn.2 j' hj']
  intro i hi
  have hndR : (xs.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse]; exact nodup_reverse_b hnd
  have hj : xs.length - 1 - i < xs.reverse.length := by simp; omega
  have hget : xs.reverse[xs.length - 1 - i]'hj = xs[i] := by
    simp only [List.getElem_reverse, show xs.length - 1 - (xs.length - 1 - i) = i by omega]
  have h := haux xs.reverse hndR (xs.length - 1 - i) hj
  rwa [hget] at h

private theorem lkExprNoProj_abstractPure_b {e : LkExpr} {off : Nat} {subst : List LkExpr}
    (hnp : lkExprNoProj e) : lkExprNoProj (e.abstractPure off subst) := by
  by_cases hem : subst.isEmpty = true
  · unfold LkExpr.abstractPure; rw [ite_eq_left hem]; exact hnp
  · induction e generalizing off with
    | fvar id =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      cases lkAbstractScan off subst.length (.fvar id) subst 0 <;> trivial
    | mvar id =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      cases lkAbstractScan off subst.length (.mvar id) subst 0 <;> trivial
    | bvar _ | sort _ | const _ _ | lit _ =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; trivial
    | app _ _ ih1 ih2 | lam _ _ _ _ ih1 ih2 | forallE _ _ _ _ ih1 ih2 =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; exact ⟨ih1 hnp.1, ih2 hnp.2⟩
    | letE _ _ _ _ _ ih1 ih2 ih3 =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]
      exact ⟨ih1 hnp.1, ih2 hnp.2.1, ih3 hnp.2.2⟩
    | mdata _ _ ih =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; exact ih hnp
    | proj _ _ _ => exact False.elim hnp

private theorem lkExpr_abstractPure_bvr_zero_b {e : LkExpr} {fvs : List LkExpr}
    (hb : e.structLooseBVarRange = 0) :
    (e.abstractPure 0 fvs).structLooseBVarRange ≤ fvs.length := by
  have := lkExpr_abstractPure_bvr_le (e := e) (off := 0) (fvs := fvs) (by omega)
  simpa using this

public section

/-! ## 1. Pure Binding Semantics & Fast-Path Invariance Lemmas -/

/-- Resolved local-context declaration entry for `lk_lctx_mk_binding`. -/
inductive LkBindingDecl where
  | cdecl (un : LkName) (ty : LkExpr) (bi : LkBinderInfo)
  | ldecl (un : LkName) (ty : LkExpr) (val : LkExpr)

/-- Exact pure model of `lk_lctx_mk_binding`'s reverse binding fold (`LocalCtx.lean:658-718`)
over `ds = [d_0, ..., d_{n-1}]` matching `fvs = [fv_0, ..., fv_{n-1}]` (index `0` outermost). -/
@[expose] def lkLctxMkBindingFold (isLam remDead : Bool) (fvs : List LkExpr) :
    List LkBindingDecl → LkExpr → LkExpr
  | [], acc => acc
  | d :: rest, acc =>
    let restRes := lkLctxMkBindingFold isLam remDead fvs rest acc
    let i := fvs.length - (rest.length + 1)
    match d with
    | .cdecl un ty bi =>
      if isLam then .lam un (ty.abstractPure 0 (fvs.take i)) restRes bi
      else .forallE un (ty.abstractPure 0 (fvs.take i)) restRes bi
    | .ldecl un ty val =>
      if remDead && !(restRes.hasLooseBVar 0) then restRes.lowerLooseBVarsPure 1 1
      else .letE un (ty.abstractPure 0 (fvs.take i)) (val.abstractPure 0 (fvs.take i)) restRes false

theorem lkLctxMkBindingFold_eq_mkPiLamPure (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (decls : List (LkName × LkExpr × LkBinderInfo)) (acc : LkExpr),
      lkLctxMkBindingFold false false fvs
        (decls.map fun x => LkBindingDecl.cdecl x.1 x.2.1 x.2.2) acc =
        lkMkPiLamPure r1E fvs decls acc
  | [], _ => rfl
  | (_, _, _) :: rest, acc => by
    simp only [List.map_cons, lkLctxMkBindingFold, lkMkPiLamPure, List.length_map,
      Bool.false_eq_true, ↓reduceIte, lkLctxMkBindingFold_eq_mkPiLamPure r1E fvs rest acc]

theorem lkLctxMkBindingFold_eq_mkPiLetPure (r1E : LkExpr) (fvs : List LkExpr) :
    ∀ (decls : List (LkName × LkExpr × LkExpr)) (acc : LkExpr),
      lkLctxMkBindingFold false true fvs
        (decls.map fun x => LkBindingDecl.ldecl x.1 x.2.1 x.2.2) acc =
        lkMkPiLetPure r1E fvs decls acc
  | [], _ => rfl
  | (_, _, _) :: rest, acc => by
    simp only [List.map_cons, lkLctxMkBindingFold, lkMkPiLetPure, List.length_map, Bool.true_and,
      lkLctxMkBindingFold_eq_mkPiLetPure r1E fvs rest acc]
    cases (lkMkPiLetPure r1E fvs rest acc).hasLooseBVar 0 <;> rfl

/-- Inductively closed fast-path domain for `lk_expr_abstract`, `lk_expr_has_loose_bvar`, and
`lk_expr_lower_loose_bvars` (closed, FVar-free, ExprMVar-free expressions such as `Sort u`,
closed `Const`/`Lit`, and any `.lam`/`.forallE`/`.letE` built from them!). -/
@[expose] def LkExprBindFastOk (e : LkExpr) : Prop :=
  lkDataHasFVar e.data = false ∧ lkDataHasExprMVar e.data = false ∧
    lkDataLooseBVarRange e.data = 0 ∧ e.structHasFVar = false ∧
    e.structHasExprMVar = false ∧ e.structLooseBVarRange = 0

theorem lkExprBindFastOk_sort (u : LkLevel) : LkExprBindFastOk (.sort u) := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · unfold LkExpr.data; exact lkDataHasFVar_mkData _ _ _ _ _ _ _
  · unfold LkExpr.data; exact lkDataHasExprMVar_mkData _ _ _ _ _ _ _
  · unfold LkExpr.data; exact lkDataLooseBVarRange_mkData _ 0 _ _ _ _ _ (by decide)

theorem lkExprBindFastOk_lam {nm : LkName} {ty bd : LkExpr} {bi : LkBinderInfo}
    (ht : LkExprBindFastOk ty) (hb : LkExprBindFastOk bd) :
    LkExprBindFastOk (.lam nm ty bd bi) := by
  refine ⟨?_, ?_, ?_, by simp [LkExpr.structHasFVar, ht.2.2.2.1, hb.2.2.2.1],
    by simp [LkExpr.structHasExprMVar, ht.2.2.2.2.1, hb.2.2.2.2.1],
    by simp [LkExpr.structLooseBVarRange, ht.2.2.2.2.2, hb.2.2.2.2.2]⟩
  · unfold LkExpr.data; dsimp only; rw [lkDataHasFVar_mkData, ht.1, hb.1]; rfl
  · unfold LkExpr.data; dsimp only; rw [lkDataHasExprMVar_mkData, ht.2.1, hb.2.1]; rfl
  · unfold LkExpr.data; dsimp only
    have hz : Nat.max (lkDataLooseBVarRange ty.data) (lkDataLooseBVarRange bd.data - 1) = 0 := by
      rw [ht.2.2.1, hb.2.2.1]; rfl
    rw [hz]; exact lkDataLooseBVarRange_mkData _ 0 _ _ _ _ _ (by decide)

theorem lkExprBindFastOk_forallE {nm : LkName} {ty bd : LkExpr} {bi : LkBinderInfo}
    (ht : LkExprBindFastOk ty) (hb : LkExprBindFastOk bd) :
    LkExprBindFastOk (.forallE nm ty bd bi) := by
  refine ⟨?_, ?_, ?_, by simp [LkExpr.structHasFVar, ht.2.2.2.1, hb.2.2.2.1],
    by simp [LkExpr.structHasExprMVar, ht.2.2.2.2.1, hb.2.2.2.2.1],
    by simp [LkExpr.structLooseBVarRange, ht.2.2.2.2.2, hb.2.2.2.2.2]⟩
  · unfold LkExpr.data; dsimp only; rw [lkDataHasFVar_mkData, ht.1, hb.1]; rfl
  · unfold LkExpr.data; dsimp only; rw [lkDataHasExprMVar_mkData, ht.2.1, hb.2.1]; rfl
  · unfold LkExpr.data; dsimp only
    have hz : Nat.max (lkDataLooseBVarRange ty.data) (lkDataLooseBVarRange bd.data - 1) = 0 := by
      rw [ht.2.2.1, hb.2.2.1]; rfl
    rw [hz]; exact lkDataLooseBVarRange_mkData _ 0 _ _ _ _ _ (by decide)

theorem lkExprBindFastOk_letE {nm : LkName} {ty val bd : LkExpr} {nd : Bool}
    (ht : LkExprBindFastOk ty) (hv : LkExprBindFastOk val) (hb : LkExprBindFastOk bd) :
    LkExprBindFastOk (.letE nm ty val bd nd) := by
  refine ⟨?_, ?_, ?_, by simp [LkExpr.structHasFVar, ht.2.2.2.1, hv.2.2.2.1, hb.2.2.2.1],
    by simp [LkExpr.structHasExprMVar, ht.2.2.2.2.1, hv.2.2.2.2.1, hb.2.2.2.2.1],
    by simp [LkExpr.structLooseBVarRange, ht.2.2.2.2.2, hv.2.2.2.2.2, hb.2.2.2.2.2]⟩
  · unfold LkExpr.data; dsimp only; rw [lkDataHasFVar_mkData, ht.1, hv.1, hb.1]; rfl
  · unfold LkExpr.data; dsimp only; rw [lkDataHasExprMVar_mkData, ht.2.1, hv.2.1, hb.2.1]; rfl
  · unfold LkExpr.data; dsimp only
    have hz : Nat.max (Nat.max (lkDataLooseBVarRange ty.data) (lkDataLooseBVarRange val.data))
        (lkDataLooseBVarRange bd.data - 1) = 0 := by
      rw [ht.2.2.1, hv.2.2.1, hb.2.2.1]; rfl
    rw [hz]; exact lkDataLooseBVarRange_mkData _ 0 _ _ _ _ _ (by decide)

theorem lkExpr_abstractPure_eq_of_noFVar {e : LkExpr} {off : Nat} {subst : List LkExpr}
    (hfv : e.structHasFVar = false) (hmv : e.structHasExprMVar = false) :
    e.abstractPure off subst = e := by
  by_cases hem : subst.isEmpty = true
  · unfold LkExpr.abstractPure; rw [ite_eq_left hem]
  · induction e generalizing off with
    | fvar _ => simp [LkExpr.structHasFVar] at hfv
    | mvar _ => simp [LkExpr.structHasExprMVar] at hmv
    | bvar _ | sort _ | const _ _ | lit _ => unfold LkExpr.abstractPure; rw [ite_eq_right hem]
    | app f a ihf iha =>
      simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hfv hmv
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      rw [ihf hfv.1 hmv.1, iha hfv.2 hmv.2]
    | lam n t b bi iht ihb =>
      simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hfv hmv
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      rw [iht hfv.1 hmv.1, ihb hfv.2 hmv.2]
    | forallE n t b bi iht ihb =>
      simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hfv hmv
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      rw [iht hfv.1 hmv.1, ihb hfv.2 hmv.2]
    | letE n t v b nd iht ihv ihb =>
      simp only [LkExpr.structHasFVar, LkExpr.structHasExprMVar, Bool.or_eq_false_iff] at hfv hmv
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only
      rw [iht hfv.1.1 hmv.1.1, ihv hfv.1.2 hmv.1.2, ihb hfv.2 hmv.2]
    | mdata md ch ih =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only; rw [ih hfv hmv]
    | proj sn i ch ih =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only; rw [ih hfv hmv]

theorem lkExpr_hasLooseBVar_false_of_bvr_le {e : LkExpr} {idx : Nat}
    (hle : e.structLooseBVarRange ≤ idx) : e.hasLooseBVar idx = false := by
  induction e generalizing idx with
  | bvar n =>
    simp only [LkExpr.structLooseBVarRange] at hle
    simp [LkExpr.hasLooseBVar, show n ≠ idx by omega]
  | app f a ihf iha =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
    simp [LkExpr.hasLooseBVar, ihf hle.1, iha hle.2]
  | lam _ t b _ iht ihb =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
    simp [LkExpr.hasLooseBVar, iht hle.1, ihb (Nat.sub_le_iff_le_add.mp hle.2)]
  | forallE _ t b _ iht ihb =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
    simp [LkExpr.hasLooseBVar, iht hle.1, ihb (Nat.sub_le_iff_le_add.mp hle.2)]
  | letE _ t v b _ iht ihv ihb =>
    simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
    simp [LkExpr.hasLooseBVar, iht hle.1.1, ihv hle.1.2, ihb (Nat.sub_le_iff_le_add.mp hle.2)]
  | mdata _ ch ih | proj _ _ ch ih => exact ih hle
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ => rfl

theorem lkExpr_lowerLooseBVarsPure_eq_of_bvr_le {e : LkExpr} {s d : Nat}
    (hle : e.structLooseBVarRange ≤ s) : e.lowerLooseBVarsPure s d = e := by
  induction e generalizing s with
  | bvar i =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · simp only [LkExpr.structLooseBVarRange] at hle
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only
      rw [ite_eq_right (by omega)]
  | app f a ihf iha =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only
      rw [ihf hle.1, iha hle.2]
  | lam n t b bi iht ihb =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only
      rw [iht hle.1, ihb (Nat.sub_le_iff_le_add.mp hle.2)]
  | forallE n t b bi iht ihb =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only
      rw [iht hle.1, ihb (Nat.sub_le_iff_le_add.mp hle.2)]
  | letE n t v b nd iht ihv ihb =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · simp only [LkExpr.structLooseBVarRange, Nat.max_le] at hle
      unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only
      rw [iht hle.1.1, ihv hle.1.2, ihb (Nat.sub_le_iff_le_add.mp hle.2)]
  | mdata md ch ih =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only; rw [ih hle]
  | proj sn i ch ih =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]; dsimp only; rw [ih hle]
  | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    by_cases htriv : d = 0 ∨ s < d
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_left htriv]
    · unfold LkExpr.lowerLooseBVarsPure; rw [ite_eq_right htriv]

/-! ## 2. Head-Preserving Reachability (`sfAlgReach`), `sfaSt_dec_head_spec`, & Callees -/

/-- Reachability closure of caller roots `R` + env roots `cfg.R_env` + live LocalCtx head `head`,
ensuring every node/decl/uname/type/val in `tc->lctx.head` survives across dead-let `lk_dec`! -/
@[expose] def sfAlgReach {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV)
    (H : LkHeapMap) (head : BitVec 64) (R : BitVec 64 → Nat) : BitVec 64 → Prop :=
  HeapReach H (fun q => q = head ∨ rcSupp (rcFull cfg.R_env R) q)

theorem sfAlgReach_of_rcReach {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {H head R p}
    (hp : sfRcReach cfg H R p) : sfAlgReach cfg H head R p :=
  heapReach_mono_root (fun _ h => Or.inr h) p hp

theorem sfAlgReach_head {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {H head R} :
    sfAlgReach cfg H head R head :=
  TwoZoneReach.root (Or.inl rfl)

theorem sfAlgReach_mono_add1 {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {H head R x p}
    (hp : sfAlgReach cfg H head R p) : sfAlgReach cfg H head (rcAdd1 R x) p :=
  heapReach_mono_root (fun q hq => hq.elim Or.inl fun h => Or.inr (by
    unfold rcSupp rcFull at h; unfold rcSupp rcFull rcAdd1; omega)) p hp

theorem sfAlgReach_trans_leOn {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {H H1 H2 head R}
    (h1 : LkHeapLeOn (sfAlgReach cfg H head R) H H1)
    (h2 : LkHeapLeOn (sfAlgReach cfg H1 head R) H1 H2) :
    LkHeapLeOn (sfAlgReach cfg H head R) H H2 :=
  h1.trans (h2.anti fun _ hp => heapReach_fwd_of_leOn h1 (fun _ x => x) hp)

/-- Exact `lk_dec` step on `SfAlgLctxStateAt` exposing preservation of `sfAlgReach cfg H dyn.head R`
(so both caller roots AND the entire `tc->lctx.head` chain survive dead-let drops!). -/
theorem sfaSt_dec_head_spec {InBound bud env oc lkenv v okV cfg Ψ fvSt ng dyn cs R_pin ngPfx
    ngIdx H R A F Δ lps k o m} {Q : Post [i32]} {X : XPost}
    (hm : SfAlgLctxStateAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
      H (rcAdd1 R o) A F Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' →
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q X := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q
  have hsum : (fun q => (rcUnit dyn.head q + rcUnit ngPfx q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env (rcAdd1 R o) q) = rcAdd1 R_tot o := by
    funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
  rw [hsum] at hrc hRlive
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      Frest) m := by dsimp only [Frest]; fperm hmem
  have hRtotLive : ∀ p, rcSupp R_tot p → LkLiveObjAtH H p := fun p hp =>
    hRlive p (rcSupp_sub_add1 R_tot o p hp)
  have hRepack : ∀ {H' : LkHeapMap} {m' : Mem 64},
      LkHeapWf H' → LkHeapNoDanglingH H' → LkRcInv H' R_tot →
      (∀ p o', H' p = some o' → ∃ o0, H p = some o0 ∧ o'.pay = o0.pay ∧
        o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
        o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap) →
      LkHeapLeOn (HeapReach H (rcSupp R_tot)) H H' →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m' →
      LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' ∧
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m' := by
    intro H' m' hwf' hnd' hrc' hsub' hleTot hm'
    have hleBack : H' ⊆_heap H := fun p op' _ hp' =>
      let ⟨o0, ho0, hp1, ht1, ho1, hcs1, _⟩ := hsub' p op' hp'
      ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
    have hleAlg : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        rcases hq with rfl | hrc0
        · simp only [rcSupp, R_tot, rcUnit, ↓reduceIte]; omega
        · simp only [rcSupp, R_tot] at hrc0 ⊢; omega) hleTot
    have hlePE : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot, rcFull] at hq ⊢; omega) hleTot
    have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot, rcFull] at hq ⊢; omega) hleTot
    have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
      LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
        simp only [rcSupp, R_tot, rcFull] at hq ⊢; omega) hleTot
    have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
      TwoZoneReach.root (by simp only [rcSupp, R_tot, rcUnit, ↓reduceIte]; omega)
    have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
      TwoZoneReach.root (by simp only [rcSupp, R_tot, rcUnit, ↓reduceIte]; omega)
    have hfpPE : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
      liveFootprint_reach hndH fun p hp =>
        hRtotLive p (by simp only [rcSupp, R_tot, rcFull] at hp ⊢; omega)
    have hRlive' : ∀ p, rcSupp R_tot p → LkLiveObjAtH H' p := fun p hp =>
      match hRtotLive p hp with
      | Or.inl h0 => Or.inl h0
      | Or.inr (Or.inl hsc) => Or.inr (Or.inl hsc)
      | Or.inr (Or.inr ⟨op, hop⟩) =>
        let ⟨op', hop', _⟩ := hleTot p op (TwoZoneReach.root hp) hop
        Or.inr (Or.inr ⟨op', hop'⟩)
    have hlp' : LiveLpsIn H' dyn.lpP lps := by
      rcases hrlp with h1 | hhr
      · cases lps with
        | nil => exact hlp
        | cons _ _ =>
          rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
      · exact liveLpsIn_mono_on hlePE (heapClosed_reach H _) hhr hlp
    have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRtotLive p (by simp only [rcSupp, R_tot, rcFull] at hp ⊢; omega))
      hleEnv hx) (by dsimp only [Frest] at hm'; fperm hm' :
        (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
    refine ⟨hleAlg, hFr, hdisj, hwf', hnd',
      ⟨fun p op' a s d ls c hp' hpay => let ⟨o0, ho0, hp1, _⟩ := hsub' p op' hp'
        htc.1 p o0 a s d ls c ho0 (hp1 ▸ hpay),
       hnd', fun p e he => htc.2.2 p e (liveExprIn_mono hleBack he)⟩,
      fun p op a s d ls c hp hpay =>
        let ⟨o0, ho0, hp0, _⟩ := hsub' p op hp; hmpz p o0 a s d ls c ho0 (hp0 ▸ hpay),
      fun p op a s d ls c hp hpay =>
        let ⟨o0, ho0, hp0, _⟩ := hsub' p op hp; hmpzB p o0 a s d ls c ho0 (hp0 ▸ hpay),
      fun p op' hp' objs sc hpay =>
        let ⟨o0, ho0, hp1, _, _, hcs1, hcap1⟩ := hsub' p op' hp'
        by rw [hcs1, hcap1]; exact hcs0 p o0 ho0 objs sc (hp1 ▸ hpay),
      hrc', hRlive',
      sfUnifiedCachesWf_mono_on hndH
        (fun q hq => hRtotLive q (by simp only [rcSupp, R_tot, rcFull] at hq ⊢; omega))
        hleCs hcs,
      hfl, hcompat, hpref, hndV,
      liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch, hlp',
      hrlp.imp id (fun hhr => heapReach_of_heapLeOn hfpPE hlePE (fun _ h => TwoZoneReach.root h)
        dyn.lpP hhr),
      liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hngPfx,
      hngIdx, hngLe, lkHeapFVarsFreshForGen_of_sub hfvFr (fun _ _ he => liveExprIn_mono hleBack he),
      hvlFr, hstFr, by fperm hmEnv⟩
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnf : LkDecNonFreeAt H o := hskip.elim Or.inl (Or.inr ∘ Or.inl)
    have hEq : H.decSharedAt o = H := by
      unfold LkHeapMap.decSharedAt; cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hwfH 0#64 eo ho).1 rfl)
        · rw [(hwfH o eo ho).2] at hsc; cases hsc
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ hnf fun m' hm' => ?_
    rw [hEq] at hm'
    obtain ⟨hleAlg, hInv'⟩ := hRepack hwfH hndH (lkRcInv_weaken_R (rc_le_add1 R_tot o) hrc)
      (fun _ o0 ho => ⟨o0, ho, rfl, rfl, rfl, rfl, rfl⟩) (LkHeapLeOn.refl _ H) hm'
    exact hQ 0#32 H m' hleAlg hInv'
  · have hoLive : LkLiveObjAtH H o := hRlive o (rcAdd1_self_pos R_tot o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hrc
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdrop := lkRcAcc_drop_oom_safe hwfH hndH hacc heo hlast
      refine lkTwoZoneExt_dec_free_step hExtFr hmTZ heo hlast hdrop
        fun H' m' ⟨hwf', hnd', hrc', hsub', hleTot⟩ hm' => ?_
      obtain ⟨hleAlg, hInv'⟩ := hRepack hwf' hnd' hrc' hsub' hleTot hm'
      exact hQ 1#32 H' m' hleAlg hInv'
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      have hsubD : ∀ p o', (H.decSharedAt o) p = some o' → ∃ o0, H p = some o0 ∧
          o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
          o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
        unfold LkHeapMap.decSharedAt at hp'; rw [heo] at hp'
        by_cases hpo : p = o
        · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
          exact ⟨eo, heo, rfl, (lkDecRc1_fields_f eo.hdr).1, (lkDecRc1_fields_f eo.hdr).2.1,
            (lkDecRc1_fields_f eo.hdr).2.2, rfl⟩
        · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'
          exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
      have hwfD : LkHeapWf (H.decSharedAt o) := fun p o' hp' =>
        let ⟨o0, ho0, _⟩ := hsubD p o' hp'; hwfH p o0 ho0
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.decSharedAt o) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hndD : LkHeapNoDanglingH (H.decSharedAt o) := fun p o' hp' c hc =>
        let ⟨o0, ho0, hpay, _⟩ := hsubD p o' hp'; hup c (hndH p o0 ho0 c (hpay ▸ hc))
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
        fun m' hm' => ?_
      obtain ⟨hleAlg, hInv'⟩ := hRepack hwfD hndD ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩
        hsubD hle.to_on hm'
      exact hQ 0#32 (H.decSharedAt o) m' hleAlg hInv'

/-- Minimal real-C0 callee contract for the three Core expression transformers called by
`lk_lctx_mk_binding` (`lk_expr_abstract`, `lk_expr_has_loose_bvar`, `lk_expr_lower_loose_bvars`)
on `SfAlgLctxStateAt`. Parameterized by a closed domain `Dom : LkExpr → Prop`:
- `Dom := fun _ => True` gives the full general binding contract;
- `Dom := LkExprBindFastOk` is discharged with **ZERO external assumptions** in
  `lkAlgExprBindCallees_fast` directly from real compiled
  `lk_expr_{abstract,has_loose_bvar,lower_loose_bvars}.body`! -/
structure LkAlgExprBindCallees {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (Dom : LkExpr → Prop)
    (absSpec : Spec [i64, i64, i64, i64, i64] [i64])
    (hasBVarSpec : Spec [i64, i64, i64] [i32])
    (lowSpec : Spec [i64, i64, i64, i64] [i64]) : Prop where
  absMono : ∀ xs m Q1 Q2 X1 X2, absSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
    absSpec xs m Q2 X2
  hasMono : ∀ xs m Q1 Q2 X1 X2, hasBVarSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
    hasBVarSpec xs m Q2 X2
  lowMono : ∀ xs m Q1 Q2 X1 X2, lowSpec xs m Q1 X1 → (∀ r m', Q1 r m' → Q2 r m') →
    lowSpec xs m Q2 X2
  dom_abs : ∀ e xs, Dom e → (∀ x ∈ xs, ∃ id, x = .fvar id) → Dom (e.abstractPure 0 xs)
  dom_low : ∀ e, Dom e → Dom (e.lowerLooseBVarsPure 1 1)
  dom_lam : ∀ nm ty bd bi, Dom ty → Dom bd → Dom (.lam nm ty bd bi)
  dom_forallE : ∀ nm ty bd bi, Dom ty → Dom bd → Dom (.forallE nm ty bd bi)
  dom_letE : ∀ nm ty val bd nd, Dom ty → Dom val → Dom bd → Dom (.letE nm ty val bd nd)
  abs_ok : ∀ {fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m}
      {e n fvars : BitVec 64} {eE : LkExpr} {fvPtrs : List (BitVec 64)} {fvEs : List LkExpr}
      {Q : Post [i64]} {X : XPost},
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LiveExprIn H e eE → Dom eE →
      (∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m') →
      ListRel (LiveExprIn H) fvPtrs fvEs → (∀ x ∈ fvEs, ∃ id, x = .fvar id) →
      n.toNat ≤ fvPtrs.length →
      (∀ res H' m', LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' →
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
          (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k m' →
        (res ≠ 0#64 → LiveExprIn H' res (eE.abstractPure 0 (fvEs.take n.toNat))) →
        Q (res, ()) m') →
      absSpec (cfg.base.rt, cfg.base.pool, e, n, fvars, ()) m Q X
  hasBVar_ok : ∀ {fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m}
      {e idx : BitVec 64} {eE : LkExpr} {Q : Post [i32]} {X : XPost},
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LiveExprIn H e eE → Dom eE →
      (∀ r H' m', LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' →
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H' R A F Δ lps k m' →
        (r = 0#32 ∨ r = 1#32 ∨ r = 2#32) →
        (r ≠ 2#32 → (r ≠ 0#32 ↔ eE.hasLooseBVar idx.toNat = true)) →
        Q (r, ()) m') →
      hasBVarSpec (cfg.base.rt, e, idx, ()) m Q X
  low_ok : ∀ {fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m}
      {e s d : BitVec 64} {eE : LkExpr} {Q : Post [i64]} {X : XPost},
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LiveExprIn H e eE → Dom eE → d ≠ 0#64 → d.toNat ≤ s.toNat →
      (∀ res H' m', LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' →
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
          (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k m' →
        (res ≠ 0#64 → LiveExprIn H' res (eE.lowerLooseBVarsPure s.toNat d.toNat)) →
        Q (res, ()) m') →
      lowSpec (cfg.base.rt, e, s, d, ()) m Q X

/-- **ZERO-ASSUMPTION Real-C0 Fast-Path Instance (`lkAlgExprBindCallees_fast`):**
discharges `LkAlgExprBindCallees` for `LkExprBindFastOk` directly from the real compiled C0
fast-path WPs `lkExprAbstractFastSpec`, `lkExprHasLooseBVarFastSpec`, and
`lkExprLowerLooseBVarsFastSpec`! -/
theorem lkAlgExprBindCallees_fast {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    LkAlgExprBindCallees cfg Ψ LkExprBindFastOk
      lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec lkExprLowerLooseBVarsFastSpec where
  absMono := fun _ _ _ _ _ _ h hi => lkExprAbstractFastSpec_mono h hi
  hasMono := fun _ _ _ _ _ _ h hi => lkExprHasLooseBVarFastSpec_mono h hi
  lowMono := fun _ _ _ _ _ _ h hi => lkExprLowerLooseBVarsFastSpec_mono h hi
  dom_abs := fun e xs hD _ => by
    rwa [lkExpr_abstractPure_eq_of_noFVar hD.2.2.2.1 hD.2.2.2.2.1]
  dom_low := fun e hD => by
    rwa [lkExpr_lowerLooseBVarsPure_eq_of_bvr_le (by rw [hD.2.2.2.2.2]; omega)]
  dom_lam := fun _ _ _ _ ht hb => lkExprBindFastOk_lam ht hb
  dom_forallE := fun _ _ _ _ ht hb => lkExprBindFastOk_forallE ht hb
  dom_letE := fun _ _ _ _ _ ht hv hb => lkExprBindFastOk_letE ht hv hb
  abs_ok := by
    intro fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m e n fvars eE fvPtrs fvEs Q X
      hm he hD _ _ _ _ hQ
    have hinv := hm.pack.to_liveHeapInv
    obtain ⟨hdr, hdata⟩ := lkExprObjDataAt_of_liveExpr hinv he
    refine ⟨Or.inr ⟨hdr, eE.data, hdata, hD.1, hD.2.1⟩, ?_⟩
    exact sfaSt_inc_spec hm (liveExprIn_liveObjAtH he) fun m' hext hSt' =>
      hQ e (H.incAtN e 1) m' hext.1.to_on
        (by rw [ite_eq_right (liveExprIn_ne_zero he)]; exact hSt') fun _ => by
          rw [lkExpr_abstractPure_eq_of_noFVar hD.2.2.2.1 hD.2.2.2.2.1]
          exact liveExprIn_mono hext.1 he
  hasBVar_ok := by
    intro fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m e idx eE Q X hm he hD hQ
    have hinv := hm.pack.to_liveHeapInv
    obtain ⟨hdr, hdata⟩ := lkExprObjDataAt_of_liveExpr hinv he
    refine ⟨hdr, eE.data, hdata, by rw [hD.2.2.1]; exact Nat.zero_le _, ?_⟩
    refine hQ 0#32 H m (LkHeapLeOn.refl _ H) hm (Or.inl rfl) fun _ => ?_
    rw [lkExpr_hasLooseBVar_false_of_bvr_le (by rw [hD.2.2.2.2.2]; exact Nat.zero_le _)]
    simp
  low_ok := by
    intro fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m e s d eE Q X hm he hD _ _ hQ
    have hinv := hm.pack.to_liveHeapInv
    obtain ⟨hdr, hdata⟩ := lkExprObjDataAt_of_liveExpr hinv he
    refine ⟨Or.inr (Or.inr ⟨hdr, eE.data, hdata, by rw [hD.2.2.1]; exact Nat.zero_le _⟩), ?_⟩
    exact sfaSt_inc_spec hm (liveExprIn_liveObjAtH he) fun m' hext hSt' =>
      hQ e (H.incAtN e 1) m' hext.1.to_on
        (by rw [ite_eq_right (liveExprIn_ne_zero he)]; exact hSt') fun _ => by
          rw [lkExpr_lowerLooseBVarsPure_eq_of_bvr_le (by rw [hD.2.2.2.2.2]; exact Nat.zero_le _)]
          exact liveExprIn_mono hext.1 he

/-! ## 3. Pure Heap-Level Chain Prefix (`LkChainPrefixH`) & Bridges -/

/-- Purely heap-level LocalCtx prefix predicate recording mixed `cdecl`/`ldecl` bindings at
`head` (closed under `LkHeapLeOn S H H'` for any `HeapClosed` `S` containing `head`!). -/
@[expose] def LkChainPrefixH (H : LkHeapMap) :
    BitVec 64 → List (LkName × LkBindingDecl) → Prop
  | _, [] => True
  | p, (fid, d) :: rest =>
    ∃ (dp np idxp fidp unp typ : BitVec 64),
      LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] (scalarToBytes i64 fid.hash) ∧
      LiveNameIn H fidp fid ∧
      (match d with
       | .cdecl un ty bi =>
         LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, typ]
           [bi.toU8.toNat.toUInt8] ∧ LiveNameIn H unp un ∧ LiveExprIn H typ ty
       | .ldecl un ty val =>
         ∃ valp, LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] ∧
           LiveNameIn H unp un ∧ LiveExprIn H typ ty ∧ LiveExprIn H valp val) ∧
      LkChainPrefixH H np rest

theorem lkChainPrefixH_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') (hcl : HeapClosed H S) :
    ∀ {head : BitVec 64} {chain : List (LkName × LkBindingDecl)},
      S head → LkChainPrefixH H head chain → LkChainPrefixH H' head chain
  | _, [], _, _ => trivial
  | hd, (fid, d) :: rest, hS, ⟨dp, np, idxp, fidp, unp, typ, hc, hfid, hdBody, hrest⟩ => by
    have hdp : S dp := closed_ctor_child_b hcl hS hc (by simp)
    have hnp : S np := closed_ctor_child_b hcl hS hc (by simp)
    refine ⟨dp, np, idxp, fidp, unp, typ, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hS hc, ?_, ?_,
      lkChainPrefixH_mono_on hle hcl hnp hrest⟩
    · cases d with
      | cdecl un ty bi =>
        exact liveNameIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdBody.1 (by simp)) hfid
      | ldecl un ty val =>
        rcases hdBody with ⟨valp, hdc, _⟩
        exact liveNameIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdc (by simp)) hfid
    · cases d with
      | cdecl un ty bi =>
        rcases hdBody with ⟨hdc, hun, hty⟩
        exact ⟨lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdp hdc,
          liveNameIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdc (by simp)) hun,
          liveExprIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdc (by simp)) hty⟩
      | ldecl un ty val =>
        rcases hdBody with ⟨valp, hdc, hun, hty, hval⟩
        exact ⟨valp, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hdp hdc,
          liveNameIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdc (by simp)) hun,
          liveExprIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdc (by simp)) hty,
          liveExprIn_mono_on hle hcl (closed_ctor_child_b hcl hdp hdc (by simp)) hval⟩

/-- Exact lookup + `S`-reachability correspondence: any `fid` matching `(fid, d)` in
`LkChainPrefixH H head chain` resolves via `lkLctxChainLookup` to the exact live `cdecl`/`ldecl`
object in `H` and `m`, with `dp`, `unp`, `typ` (and `valp`) all in `S`! -/
theorem lkChainPrefixH_lookup_eq {rt : BitVec 64} {H : LkHeapMap} {S : BitVec 64 → Prop}
    {m : Mem 64} (hwf : LkHeapWf H) (hinv : LkLiveHeapInv rt H m) (hcl : HeapClosed H S) :
    ∀ {head : BitVec 64} {chain : List (LkName × LkBindingDecl)} {nodes : List LkLctxNode}
      {fid : LkName} {d : LkBindingDecl},
      S head → LkChainPrefixH H head chain →
      lkLctxChainAt (LiveNatIn H) m nodes head →
      chain.find? (fun c => c.1 == fid) = some (fid, d) →
      ∃ (dp : BitVec 64) (hdr : LeanObjHdr) (unp typ : BitVec 64),
        lkLctxChainLookup fid.hash fid nodes = dp ∧ dp ≠ 0#64 ∧ isTaggedScalar dp = false ∧
        S dp ∧ S unp ∧ S typ ∧
        (∃ R, (LeanObjHdr.bytesRep.atPtr dp hdr ⋆ R) m) ∧
        (∃ R, (cell64 (dp + 24#64) unp ⋆ R) m) ∧
        (∃ R, (cell64 (dp + 32#64) typ ⋆ R) m) ∧
        match d with
        | .cdecl un ty bi =>
          hdr.tag = 0#8 ∧ LiveNameIn H unp un ∧ LiveExprIn H typ ty ∧
          ∃ idxp fidp, LkTwoZoneCtor H LkPersistMap.empty dp 0
            [idxp, fidp, unp, typ] [bi.toU8.toNat.toUInt8]
        | .ldecl un ty val =>
          hdr.tag = 1#8 ∧ ∃ valp, S valp ∧ LiveNameIn H unp un ∧ LiveExprIn H typ ty ∧
            LiveExprIn H valp val ∧
            ∃ idxp fidp, LkTwoZoneCtor H LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] []
  | _, [], _, _, _, _, _, _, hf => by simp [List.find?] at hf
  | hd, (fid0, d0) :: rest, nodes, fid, d,
      hS, ⟨dp, np, idxp, fidp, unp, typ, hc, hfid0, hdBody, hrest⟩, hnodes, hfind => by
    have hdpS : S dp := closed_ctor_child_b hcl hS hc (by simp)
    have hnpS : S np := closed_ctor_child_b hcl hS hc (by simp)
    cases nodes with
    | nil =>
      rcases hnodes with h0 | h1
      · exact absurd h0 hc.1
      · exact absurd h1 (by rw [hc.2.1]; decide)
    | cons nd nodes' =>
      rcases hnodes with ⟨_, _, ⟨F1, hcell1⟩, ⟨F2, hcell2⟩, ⟨F3, hcell3⟩, hnmAt, np',
        F4, hcell4, hrestN⟩
      obtain ⟨chdr, Fc, _, _, _, hmNode⟩ := liveCtor_sep hinv hc
      rw [array64_cons, array64_cons, array64_nil,
        show hd + 8#64 + 8 = hd + 16#64 by rw [BitVec.add_assoc]; rfl,
        show [dp, np].length = 2 from rfl,
        show bytes (hd + BitVec.ofNat 64 (8 + 2 * 8)) (scalarToBytes i64 fid0.hash) =
          cell64 (hd + 24#64) fid0.hash from rfl] at hmNode
      have hhhEq : nd.hashVal = fid0.hash := cell64_agree_b hcell1 (by fperm hmNode)
      have hdpEq : nd.declPtr = dp := cell64_agree_b hcell2 (by fperm hmNode)
      have hnpEq : np' = np := cell64_agree_b hcell4 (by fperm hmNode)
      have hfidpEq : nd.fvarIdPtr = fidp := by
        rw [hdpEq] at hcell3
        cases d0 with
        | cdecl un ty bi =>
          obtain ⟨dhdr, Fd, _, _, _, hmDecl⟩ := liveCtor_sep hinv hdBody.1
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
            show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
          exact cell64_agree_b hcell3 (by fperm hmDecl)
        | ldecl un ty val =>
          rcases hdBody with ⟨valp, hdc, _⟩
          obtain ⟨dhdr, Fd, _, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
            array64_nil,
            show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
          exact cell64_agree_b hcell3 (by fperm hmDecl)
      have hfidValEq : nd.fvarName = fid0 :=
        lkNameMemAt_unique_b hwf (hfidpEq ▸ hnmAt) (liveNameIn_to_lkNameMemAt hinv hfid0)
      by_cases hEq : fid0 = fid
      · subst hEq
        simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
          true_and] at hfind
        subst hfind
        have hlu : lkLctxChainLookup fid0.hash fid0 (nd :: nodes') = dp := by
          simp [lkLctxChainLookup, hhhEq, hfidValEq, hdpEq]
        cases d0 with
        | cdecl un ty bi =>
          rcases hdBody with ⟨hdc, hun, hty⟩
          obtain ⟨dhdr, Fd, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
            show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
          exact ⟨dp, dhdr, unp, typ, hlu, hdc.1, hdc.2.1, hdpS,
            closed_ctor_child_b hcl hdpS hdc (by simp),
            closed_ctor_child_b hcl hdpS hdc (by simp),
            ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩,
            BitVec.eq_of_toNat_eq hdtag, hun, hty, idxp, fidp, hdc⟩
        | ldecl un ty val =>
          rcases hdBody with ⟨valp, hdc, hun, hty, hval⟩
          obtain ⟨dhdr, Fd, hdtag, _, _, hmDecl⟩ := liveCtor_sep hinv hdc
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
            array64_nil,
            show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl] at hmDecl
          exact ⟨dp, dhdr, unp, typ, hlu, hdc.1, hdc.2.1, hdpS,
            closed_ctor_child_b hcl hdpS hdc (by simp),
            closed_ctor_child_b hcl hdpS hdc (by simp),
            ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩, ⟨_, by fperm hmDecl⟩,
            BitVec.eq_of_toNat_eq hdtag, valp, closed_ctor_child_b hcl hdpS hdc (by simp),
            hun, hty, hval, idxp, fidp, hdc⟩
      · have hneB : (fid0 == fid) = false := beq_eq_false_iff_ne.mpr hEq
        simp only [List.find?, hneB] at hfind
        obtain ⟨dp', hdr', unp', typ', hlu', hrestOut⟩ :=
          lkChainPrefixH_lookup_eq hwf hinv hcl hnpS hrest (hnpEq ▸ hrestN) hfind
        have hluEq : lkLctxChainLookup fid.hash fid (nd :: nodes') =
            lkLctxChainLookup fid.hash fid nodes' := by
          conv => lhs; unfold lkLctxChainLookup
          rw [hhhEq, hfidValEq]
          by_cases hh : fid0.hash = fid.hash
          · rw [ite_eq_left hh, ite_eq_right (by simp [hneB])]
          · rw [ite_eq_right hh]
        exact ⟨dp', hdr', unp', typ', hluEq.trans hlu', hrestOut⟩

theorem lkChainPrefixH_of_liveLamBindersIn {H : LkHeapMap} {sh : BitVec 64} :
    ∀ {bsRec : List (LkName × LkName × LkExpr × LkBinderInfo)} {head : BitVec 64},
      LiveLamBindersIn LiveExprIn H sh bsRec head →
      LkChainPrefixH H head (bsRec.map fun x => (x.1, LkBindingDecl.cdecl x.2.1 x.2.2.1 x.2.2.2))
  | [], _, _ => trivial
  | (_, _, _, _) :: _, _, ⟨dp, np, idxp, fidp, unp, typ, _, hc, hdc, _, hfid, hun, hty, hrest⟩ =>
    ⟨dp, np, idxp, fidp, unp, typ, hc, hfid, ⟨hdc, hun, hty⟩,
      lkChainPrefixH_of_liveLamBindersIn hrest⟩

theorem lkChainPrefixH_of_liveLetBindersIn {H : LkHeapMap} {sh : BitVec 64} :
    ∀ {bsRec : List (LkName × LkName × LkExpr × LkExpr)} {head : BitVec 64},
      LiveLetBindersIn LiveExprIn H sh bsRec head →
      LkChainPrefixH H head (bsRec.map fun x => (x.1, LkBindingDecl.ldecl x.2.1 x.2.2.1 x.2.2.2))
  | [], _, _ => trivial
  | (_, _, _, _) :: _, _, ⟨dp, np, idxp, fidp, unp, typ, valp, _, hc, hdc, _, hfid, hun, hty,
      hval, hrest⟩ =>
    ⟨dp, np, idxp, fidp, unp, typ, hc, hfid, ⟨valp, hdc, hun, hty, hval⟩,
      lkChainPrefixH_of_liveLetBindersIn hrest⟩

/-- Extract `LkChainPrefixH` + exact per-binder `TrExprS` / `lkExprLC` / `VLCtx` alignment from
`VLCtxPushFVars Δ fids doms Δn` + `LiveVLCtxChainWfCastB ... H head Δn.entries`! -/
theorem lkChainPrefixH_of_vLCtxPushFVars {InBound bud env oc lkenv lps v}
    {H : LkHeapMap} {Δ Δn : VLCtx} {fids : List LkName} {doms : List VExpr}
    (hpush : VLCtxPushFVars Δ fids doms Δn) :
    ∀ {head : BitVec 64},
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H head Δn.entries →
      ∃ (decls : List (LkName × LkExpr × LkBinderInfo))
        (hdl : decls.length = fids.length) (hfl : fids.length = doms.length),
        fids.Nodup ∧
        Δn.entries = vLCtxOfBinders (List.zipWith (fun f d => (f, VLocalDecl.vlam d)) fids doms) ++
          Δ.entries ∧
        LkChainPrefixH H head
          (List.zipWith (fun f d => (f, LkBindingDecl.cdecl d.1 d.2.1 d.2.2))
            fids decls).reverse ∧
        (∀ (i : Nat) (hi : i < fids.length),
          vLCtxLookupFVar Δn.entries fids[i] ≠ none ∧
          lkExprLC (decls[i]'(by omega)).2.1 ∧
          TrExprS env lkenv lps
            ⟨vLCtxOfBinders ((List.zipWith (fun f d => (f, VLocalDecl.vlam d)) fids doms).take i) ++
              Δ.entries⟩
            (decls[i]'(by omega)).2.1 (doms[i]'(by omega))) := by
  induction hpush with
  | nil =>
    intro head _
    exact ⟨[], rfl, rfl, .nil, rfl, trivial, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | @snoc fids0 doms0 Δ1 fid dom hpush0 hfr ih =>
    intro head hch
    rcases hch with ⟨dp, np, idxp, fidp, unp, typ, idx, fid', un, tyE, bi, u,
      hc, hdc, _, hfid, hun, hty, hEqF, hlc, _, htr, _, _, hch1⟩
    cases hEqF
    obtain ⟨decls0, hdl0, hfl0, hnd0, hΔ1, hpref0, hper0⟩ := ih hch1
    have hnotMem : fid ∉ fids0 := by
      intro hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact (hper0 i hi).1 (vLCtxLookupFVar_none_of_fresh_b hfr)
    have hnd' : (fids0 ++ [fid]).Nodup :=
      List.nodup_append.mpr ⟨hnd0, by simp, fun x hx y hy hxy => by
        rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hnotMem hx⟩
    have hzip : List.zipWith (fun f d => (f, VLocalDecl.vlam d)) (fids0 ++ [fid]) (doms0 ++ [dom]) =
        List.zipWith (fun f d => (f, VLocalDecl.vlam d)) fids0 doms0 ++ [(fid, .vlam dom)] := by
      rw [List.zipWith_append (by omega)]; rfl
    have hΔn : (Δ1.pushLam (some fid) dom).entries =
        vLCtxOfBinders (List.zipWith (fun f d => (f, VLocalDecl.vlam d))
          (fids0 ++ [fid]) (doms0 ++ [dom])) ++ Δ.entries := by
      simp only [VLCtx.pushLam, hΔ1, hzip, vLCtxOfBinders, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons]
      rfl
    have hzipD : List.zipWith (fun f d => (f, LkBindingDecl.cdecl d.1 d.2.1 d.2.2))
        (fids0 ++ [fid]) (decls0 ++ [(un, tyE, bi)]) =
        List.zipWith (fun f d => (f, LkBindingDecl.cdecl d.1 d.2.1 d.2.2)) fids0 decls0 ++
          [(fid, .cdecl un tyE bi)] := by
      rw [List.zipWith_append (by omega)]; rfl
    refine ⟨decls0 ++ [(un, tyE, bi)], by simp [hdl0], by simp [hfl0], hnd', hΔn, ?_, ?_⟩
    · rw [hzipD, List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact ⟨dp, np, idxp, fidp, unp, typ, hc, hfid, ⟨hdc, hun, hty⟩, hpref0⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < fids0.length
      · have hfi : (fids0 ++ [fid])[i]'(by simp; omega) = fids0[i] :=
          List.getElem_append_left hlt
        have hdi : (decls0 ++ [(un, tyE, bi)])[i]'(by simp [hdl0]; omega) = decls0[i] :=
          List.getElem_append_left (by omega)
        have hmi : (doms0 ++ [dom])[i]'(by simp; omega) = doms0[i] :=
          List.getElem_append_left (by omega)
        have htake : (List.zipWith (fun f d => (f, VLocalDecl.vlam d))
            (fids0 ++ [fid]) (doms0 ++ [dom])).take i =
            (List.zipWith (fun f d => (f, VLocalDecl.vlam d)) fids0 doms0).take i := by
          rw [hzip, List.take_append_of_le_length (by simp [hfl0]; omega)]
        have hneF : (fid == fids0[i]) = false := beq_eq_false_iff_ne.mpr fun h =>
          hnotMem (h ▸ List.getElem_mem hlt)
        obtain ⟨hlu0, hlc0, htr0⟩ := hper0 i hlt
        rw [hfi, hdi, hmi, htake]
        refine ⟨?_, hlc0, htr0⟩
        simp only [VLCtx.pushLam, vLCtxLookupFVar, hneF, Bool.false_eq_true, ↓reduceIte]
        cases hlu1 : vLCtxLookupFVar Δ1.entries fids0[i] with
        | none => exact absurd hlu1 hlu0
        | some _ => simp
      · have hiEq : i = fids0.length := by omega
        subst hiEq
        have hfi : (fids0 ++ [fid])[fids0.length]'(by simp) = fid := by simp
        have hdi : (decls0 ++ [(un, tyE, bi)])[fids0.length]'(by simp [hdl0]) = (un, tyE, bi) := by
          rw [List.getElem_append_right (by omega)]; simp [hdl0]
        have hmi : (doms0 ++ [dom])[fids0.length]'(by simp [hfl0]) = dom := by
          rw [List.getElem_append_right (by omega)]; simp [hfl0]
        have htake : (List.zipWith (fun f d => (f, VLocalDecl.vlam d))
            (fids0 ++ [fid]) (doms0 ++ [dom])).take fids0.length =
            List.zipWith (fun f d => (f, VLocalDecl.vlam d)) fids0 doms0 := by
          rw [hzip, List.take_append_of_le_length (by simp [hfl0]),
            List.take_of_length_le (by simp [hfl0])]
        rw [hfi, hdi, hmi, htake, ← hΔ1]
        exact ⟨by simp [VLCtx.pushLam, vLCtxLookupFVar], hlc, htr⟩

/-! ## 4. General `sfa_mkBinding_ok` + Targets 4 (`lk_lctx_mk_pi`) & 5 (`lk_lctx_mk_lambda`) -/

theorem sfRcReach_trans_leOn {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {H H1 H2 R}
    (h1 : LkHeapLeOn (sfRcReach cfg H R) H H1)
    (h2 : LkHeapLeOn (sfRcReach cfg H1 R) H1 H2) :
    LkHeapLeOn (sfRcReach cfg H R) H H2 :=
  h1.trans (h2.anti fun _ hp => heapReach_fwd_of_leOn h1 (fun _ x => x) hp)

private theorem sfaSt_mkBindingLoop_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng dyn cs R_pin ngPfx ngIdx A F Δ lps k0}
    {fvars : BitVec 64} {fvPtrs : List (BitVec 64)} {fids : List LkName}
    {ds : List LkBindingDecl} {chain : List (LkName × LkBindingDecl)}
    {isLam remDead : Bool} {r0E : LkExpr} {R : BitVec 64 → Nat}
    {Q : Post [i64]}
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m')
    (hlenF : fvPtrs.length = fids.length) (hlenD : fids.length = ds.length)
    (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hfind : ∀ (i : Nat) (hi : i < fids.length),
      chain.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)))
    (hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val) :
    ∀ (rem : Nat), rem ≤ fids.length → ∀ (curR : BitVec 64) (H : LkHeapMap) (m : Mem 64),
      let curE := lkLctxMkBindingFold isLam remDead (fids.map LkExpr.fvar) (ds.drop rem) r0E
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H (rcAdd1 R curR) A F Δ lps k0 m →
      LkChainPrefixH H dyn.head chain →
      ListRel (LiveExprIn H) fvPtrs (fids.map LkExpr.fvar) →
      (∀ p ∈ fvPtrs, sfAlgReach cfg H dyn.head R p) →
      LiveExprIn H curR curE → Dom curE →
      (∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
        SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
          (if res = 0#64 then R else rcAdd1 R res) A F Δ lps k0 m' →
        (res ≠ 0#64 → LiveExprIn H' res
          (lkLctxMkBindingFold isLam remDead (fids.map LkExpr.fvar) ds r0E)) →
        Q (res, ()) m') →
      lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec cfg.base.rt (cfg.base.tc + 8#64)
        cfg.base.pool fvars isLam remDead rem curR m Q := by
  let fvs := fids.map LkExpr.fvar
  have hfvsE : ∀ x ∈ fvs, ∃ id, x = .fvar id := fun x hx => by
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp hx; exact ⟨id, rfl⟩
  intro rem; induction rem with
  | zero =>
    intro _ curR H m curE hm _ _ _ hcurE _ hQ
    have hcur0 : curE = lkLctxMkBindingFold isLam remDead fvs ds r0E := by simp [curE, fvs]
    have hcurNe : curR ≠ 0#64 := liveExprIn_ne_zero hcurE
    exact hQ curR H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_right hcurNe]; exact hm)
      fun _ => hcur0 ▸ hcurE
  | succ k ih =>
    intro hkLe curR H m curE hm hpref hrel hfvReach hcurE hcurDom hQ
    have hkLtF : k < fids.length := by omega
    have hkLtP : k < fvPtrs.length := by omega
    have hkLtD : k < ds.length := by omega
    have hinv := hm.pack.to_liveHeapInv
    have hwfH := hm.pack.to_heapWf
    have hndV := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hch := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hmem := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨Rf, hfvCell⟩ :
        ∃ Rf, (cell64 (fvars + BitVec.ofNat 64 k * 8#64) fvPtrs[k] ⋆ Rf) m := by
      have hmem' := hmem; rw [sep_comm] at hmem'
      rcases sep_iff.mp hmem' with ⟨mF, mR, rfl, hdisj, hmF, hmR⟩
      obtain ⟨Rf0, hRf0⟩ := harr mF hmF
      exact array64_cell_get_b fvars fvPtrs k hkLtP (Rf0 ⋆ _) (mF ∪ mR) hfit
        (by
          have h1 : ((array64 fvars fvPtrs ⋆ Rf0) ⋆ _) (mF ∪ mR) :=
            sep_iff.mpr ⟨mF, mR, rfl, hdisj, hRf0, hmR⟩
          fperm h1)
    let fv := fvPtrs[k]'hkLtP
    have hfvLive : LiveExprIn H fv (.fvar fids[k]) := by
      have h := (listRel_getElem_b hrel).2 k hkLtP
      simpa only [List.getElem_map] using h
    rcases hfvLive with ⟨fidpFv, hfvCtor, hfidFv⟩
    obtain ⟨fvHdr, Rfv, hfvTag, _, _, hfvSep⟩ := liveCtor_sep hinv hfvCtor
    rw [array64_cons, array64_nil, sep_emp] at hfvSep
    have hfvTag1 : fvHdr.tag = 1#8 := BitVec.eq_of_toNat_eq hfvTag
    refine ⟨fv, Rf, hfvCell, ?_⟩
    rw [ite_eq_right (fun h => h.elim hfvCtor.1 (by rw [hfvCtor.2.1]; decide))]
    dsimp only [lkObjTagSpec]
    rw [ite_eq_right (by rw [hfvCtor.2.1]; decide)]
    refine ⟨fvHdr, _, by fperm hfvSep, ?_⟩
    rw [ite_eq_right (by rw [hfvTag1]; decide)]
    refine ⟨fidpFv, _, by
      rw [show fv + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) = fv + 8#64 by
        change fv + 8#64 + 0#64 = fv + 8#64; rw [BitVec.add_zero]]
      fperm hfvSep, ?_⟩
    obtain ⟨nodes, hchNodes, _⟩ := liveVLCtxChainWfCastB_to_chainAt_full hinv hndV hch
    have hclR := heapClosed_reach H (fun q => q = dyn.head ∨ rcSupp (rcFull cfg.R_env R) q)
    obtain ⟨dp, dHdr, unp, typ, hluEq, hdp0, hdpNs, hdpS, hunpS, _, ⟨RdH, hmDH⟩, ⟨RdU, hmDU⟩,
      ⟨RdT, hmDT⟩, hdSpec⟩ :=
      lkChainPrefixH_lookup_eq hwfH hinv hclR sfAlgReach_head hpref hchNodes (hfind k hkLtF)
    obtain ⟨Rlc, htcLctx⟩ :
        ∃ Rlc, (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rlc) m :=
      ⟨_, by unfold lkTypeCheckerMem at hmem; fperm hmem⟩
    dsimp only [lkLctxFindDeclSpec]
    rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne (liveNameIn_ne_zero_f hfidFv))]
    refine ⟨LiveNatIn H, fids[k], dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rlc,
      lkNatPairCompat_of_liveHeapInv hinv hm.2.2.2.2.1.1, lkNameMemAt_det_of_wf (m := m) hwfH,
      liveNameIn_to_lkNameMemAt hinv hfidFv, htcLctx, hchNodes, ?_⟩
    rw [hluEq, ite_eq_right hdp0]
    refine ⟨unp, RdU, by rw [show dp + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) = dp + 24#64 by
      rw [BitVec.add_assoc]; rfl]; exact hmDU, ?_⟩
    refine ⟨typ, RdT, by rw [show dp + 8#64 + ((3#32 : BitVec 32).setWidth 64 <<< 3) = dp + 32#64 by
      rw [BitVec.add_assoc]; rfl]; exact hmDT, ?_⟩
    dsimp only [lkObjTagSpec]
    rw [ite_eq_right (by rw [hdpNs]; decide)]
    refine ⟨dHdr, RdH, hmDH, ?_⟩
    have hdropStep : ds.drop k = ds[k] :: ds.drop (k + 1) := List.drop_eq_getElem_cons hkLtD
    have hidxEq : fvs.length - ((ds.drop (k + 1)).length + 1) = k := by
      simp [fvs, hlenD]; omega
    have hbvNat : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNextRel : ∀ {H' : LkHeapMap}, LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' →
        LkChainPrefixH H' dyn.head chain ∧
        ListRel (LiveExprIn H') fvPtrs fvs ∧
        (∀ p ∈ fvPtrs, sfAlgReach cfg H' dyn.head R p) := by
      intro H' hle
      refine ⟨lkChainPrefixH_mono_on hle hclR sfAlgReach_head hpref, ?_, fun p hp =>
        heapReach_fwd_of_leOn hle (fun _ x => x) (hfvReach p hp)⟩
      exact listRel_of_getElem_b (by simp [fvs, hlenF]) fun i hi => by
        have h0 := (listRel_getElem_b hrel).2 i hi
        exact liveExprIn_mono_on hle hclR (hfvReach fvPtrs[i] (List.getElem_mem hi)) h0
    have hnextE : lkLctxMkBindingFold isLam remDead fvs (ds.drop k) r0E =
        match ds[k] with
        | .cdecl un ty bi =>
          if isLam then .lam un (ty.abstractPure 0 (fvs.take k)) curE bi
          else .forallE un (ty.abstractPure 0 (fvs.take k)) curE bi
        | .ldecl un ty val =>
          if remDead && !(curE.hasLooseBVar 0) then curE.lowerLooseBVarsPure 1 1
          else .letE un (ty.abstractPure 0 (fvs.take k)) (val.abstractPure 0 (fvs.take k))
            curE false := by rw [hdropStep]; unfold lkLctxMkBindingFold; rw [hidxEq]
    have hclCur := heapClosed_reach H
      (fun q => q = dyn.head ∨ rcSupp (rcFull cfg.R_env (rcAdd1 R curR)) q)
    cases hdK : ds[k] with
    | cdecl un ty bi =>
      rw [hdK] at hdSpec hnextE
      obtain ⟨hdTag0, hun, hty, idxp, fidp, hdc⟩ := hdSpec
      have hdomTy : Dom ty := by have h := hdomD k hkLtD; rwa [hdK] at h
      rw [ite_eq_right (by rw [hdTag0]; decide)]
      refine hc.abs_ok (e := typ) (n := BitVec.ofNat 64 k) (fvars := fvars) hm hty hdomTy harr
        hrel hfvsE (by rw [hbvNat]; omega) fun atype H1 m1 hle1 hm1 hatE => ?_
      have hle1R : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H1 :=
        hle1.anti fun _ hp => sfAlgReach_mono_add1 hp
      by_cases ha0 : atype = 0#64
      · rw [ite_eq_left ha0] at hm1 ⊢
        exact sfaSt_dec_head_spec hm1 fun _ H2 m2 hle2 hm2 =>
          hQ 0#64 H2 m2 ((sfAlgReach_trans_leOn hle1R hle2).anti fun _ => sfAlgReach_of_rcReach)
            (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
      · rw [ite_eq_right ha0] at hm1 ⊢
        have hatLive : LiveExprIn H1 atype (ty.abstractPure 0 (fvs.take k)) := by
          have := hatE ha0; rwa [hbvNat] at this
        have hdomAt : Dom (ty.abstractPure 0 (fvs.take k)) :=
          hc.dom_abs ty (fvs.take k) hdomTy fun x hx => hfvsE x (List.mem_of_mem_take hx)
        have hcur1 : LiveExprIn H1 curR curE := liveExprIn_mono_on hle1 hclCur
          (TwoZoneReach.root (Or.inr (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)))
          hcurE
        have hun1 : LiveNameIn H1 unp un := liveNameIn_mono_on hle1R hclR hunpS hun
        have hdc1 : LkTwoZoneCtor H1 LkPersistMap.empty dp 0 [idxp, fidp, unp, typ]
            [bi.toU8.toNat.toUInt8] := lkTwoZoneCtor_monoOn hle1R.to_lkHeapMonoOn hdpS hdc
        obtain ⟨_, _, _, _, _, hmD1⟩ := liveCtor_sep hm1.pack.to_liveHeapInv hdc1
        rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil,
          show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
          show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
          show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
          show dp + BitVec.ofNat 64 (8 + [idxp, fidp, unp, typ].length * 8) = dp + 40#64 from rfl,
          cell_i8_eq_bytes_f] at hmD1
        refine ⟨bi.toU8, _, by rw [show dp + 8#64 + (32#32).setWidth 64 = dp + 40#64 by
          rw [BitVec.add_assoc]; rfl]; fperm hmD1, ?_⟩
        refine sfaSt_inc_spec hm1 (liveNameIn_liveObjAtH hun1) fun m2 hext2 hm2 => ?_
        have hle2 : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H (H1.incAtN unp 1) :=
          hle1R.trans (hext2.1.to_on.anti fun _ _ => trivial)
        have hle2Rc : LkHeapLeOn (sfRcReach cfg H R) H (H1.incAtN unp 1) :=
          hle2.anti fun _ => sfAlgReach_of_rcReach
        have hm2Rot : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
            (H1.incAtN unp 1) (rcAdd1 (rcAdd1 (rcAdd1 R unp) atype) curR) A F Δ lps k0 m2 := by
          rwa [rcAdd1_rot3_b R curR atype unp] at hm2
        have hun2 := liveNameIn_mono hext2.1 hun1
        have hat2 := liveExprIn_mono hext2.1 hatLive
        have hcur2 := liveExprIn_mono hext2.1 hcur1
        have hcont : ∀ (nextR : BitVec 64) (H3 : LkHeapMap) (m3 : Mem 64),
            LkHeapLeOn (sfRcReach cfg (H1.incAtN unp 1) R) (H1.incAtN unp 1) H3 →
            SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H3
              (if nextR = 0#64 then R else rcAdd1 R nextR) A F Δ lps k0 m3 →
            (nextR ≠ 0#64 → LkHeapExt (H1.incAtN unp 1) H3 ∧
              LiveExprIn H3 nextR
                (if isLam then .lam un (ty.abstractPure 0 (fvs.take k)) curE bi
                 else .forallE un (ty.abstractPure 0 (fvs.take k)) curE bi)) →
            if nextR = 0#64 then Q (0#64, ()) m3
            else lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec cfg.base.rt
              (cfg.base.tc + 8#64) cfg.base.pool fvars isLam remDead k nextR m3 Q := by
          intro nextR H3 m3 hle3 hm3 hok3
          by_cases hn0 : nextR = 0#64
          · rw [ite_eq_left hn0] at hm3 ⊢
            exact hQ 0#64 H3 m3 (sfRcReach_trans_leOn hle2Rc hle3)
              (by rw [ite_eq_left rfl]; exact hm3) (fun h => absurd rfl h)
          · rw [ite_eq_right hn0] at hm3 ⊢
            obtain ⟨hext3, hlive3⟩ := hok3 hn0
            have hle3Alg : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H3 :=
              hle2.trans (hext3.1.to_on.anti fun _ _ => trivial)
            obtain ⟨hpref3, hrel3, hreach3⟩ := hNextRel hle3Alg
            have hdom3 : Dom (lkLctxMkBindingFold isLam remDead fvs (ds.drop k) r0E) := by
              rw [hnextE]; cases isLam
              · exact hc.dom_forallE _ _ _ _ hdomAt hcurDom
              · exact hc.dom_lam _ _ _ _ hdomAt hcurDom
            exact ih (by omega) nextR H3 m3 hm3 hpref3 hrel3 hreach3 (hnextE.symm ▸ hlive3) hdom3
              fun res H4 m4 hle4 hm4 hres =>
                hQ res H4 m4 (sfRcReach_trans_leOn
                  (hle3Alg.anti fun _ => sfAlgReach_of_rcReach) hle4) hm4 hres
        cases isLam
        · exact sfaSt_exprMkForall_spec hm2Rot hun2 hat2 hcur2 rfl fun nr H3 m3 hle3 hm3 hok3 =>
            hcont nr H3 m3 hle3 hm3 (fun h => let ⟨_, he, hl⟩ := hok3 h; ⟨he, hl⟩)
        · exact sfaSt_exprMkLam_spec hm2Rot hun2 hat2 hcur2 rfl fun nr H3 m3 hle3 hm3 hok3 =>
            hcont nr H3 m3 hle3 hm3 (fun h => let ⟨_, he, hl⟩ := hok3 h; ⟨he, hl⟩)
    | ldecl un ty val =>
      rw [hdK] at hdSpec hnextE
      obtain ⟨hdTag1, valp, hvalpS, hun, hty, hval, idxp, fidp, hdc⟩ := hdSpec
      have hdomTV : Dom ty ∧ Dom val := by have h := hdomD k hkLtD; rwa [hdK] at h
      rw [ite_eq_left (by rw [hdTag1]; rfl)]
      have hkeepCont : ∀ (Hk : LkHeapMap) (mk : Mem 64),
          LkHeapLeOn (sfAlgReach cfg H dyn.head R) H Hk →
          SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx Hk (rcAdd1 R curR) A F
            Δ lps k0 mk →
          LiveExprIn Hk curR curE →
          (remDead = false ∨ curE.hasLooseBVar 0 = true) →
          absSpec (cfg.base.rt, cfg.base.pool, typ, BitVec.ofNat 64 k, fvars, ()) mk
            (fun (at0, ()) m8 =>
              if at0 = 0#64 then
                lkDecExtCoreSpec (cfg.base.rt, curR, ()) m8 (fun _ m1 => Q (0#64, ()) m1)
                  (fun _ _ _ _ => False)
              else
                lkCtorGetSpec (dp, 4#32, ()) m8
                  (fun (dv, ()) m9 =>
                    absSpec (cfg.base.rt, cfg.base.pool, dv, BitVec.ofNat 64 k, fvars, ()) m9
                      (fun (av, ()) m10 =>
                        if av = 0#64 then
                          lkDecExtCoreSpec (cfg.base.rt, at0, ()) m10
                            (fun _ m11 => lkDecExtCoreSpec (cfg.base.rt, curR, ()) m11
                              (fun _ m1 => Q (0#64, ()) m1) (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False)
                        else
                          lkIncSpec (unp, ()) m10
                            (fun () m11 => lkExprMkLetExtSpec
                              (cfg.base.rt, unp, at0, av, curR, 0#32, ()) m11
                              (fun (nr, ()) m12 =>
                                if nr = 0#64 then Q (0#64, ()) m12
                                else lkLctxMkBindingLoopExtSpec absSpec hasBVarSpec lowSpec
                                  cfg.base.rt (cfg.base.tc + 8#64) cfg.base.pool fvars isLam
                                  remDead k nr m12 Q)
                              (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
            (fun _ _ _ _ => False) := by
        intro Hk mk hleK hmK hcurK hkeepWhy
        obtain ⟨_, hrelK, _⟩ := hNextRel hleK
        have htyK : LiveExprIn Hk typ ty :=
          liveExprIn_mono_on hleK hclR (closed_ctor_child_b hclR hdpS hdc (by simp)) hty
        have hclKCur := heapClosed_reach Hk
          (fun q => q = dyn.head ∨ rcSupp (rcFull cfg.R_env (rcAdd1 R curR)) q)
        refine hc.abs_ok (e := typ) (n := BitVec.ofNat 64 k) (fvars := fvars) hmK htyK hdomTV.1
          harr hrelK hfvsE (by rw [hbvNat]; omega) fun at0 H1 m1 hle1 hm1 hatE => ?_
        have hle1R : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H1 :=
          sfAlgReach_trans_leOn hleK (hle1.anti fun _ hp => sfAlgReach_mono_add1 hp)
        dsimp only
        by_cases ha0 : at0 = 0#64
        · rw [ite_eq_left ha0] at hm1 ⊢
          exact sfaSt_dec_head_spec hm1 fun _ H2 m2 hle2 hm2 =>
            hQ 0#64 H2 m2 ((sfAlgReach_trans_leOn hle1R hle2).anti fun _ => sfAlgReach_of_rcReach)
              (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
        · rw [ite_eq_right ha0] at hm1 ⊢
          have hatLive : LiveExprIn H1 at0 (ty.abstractPure 0 (fvs.take k)) := by
            have := hatE ha0; rwa [hbvNat] at this
          have hdomAt : Dom (ty.abstractPure 0 (fvs.take k)) :=
            hc.dom_abs ty (fvs.take k) hdomTV.1 fun x hx => hfvsE x (List.mem_of_mem_take hx)
          have hcur1 : LiveExprIn H1 curR curE := liveExprIn_mono_on hle1 hclKCur
            (TwoZoneReach.root (Or.inr (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)))
            hcurK
          have hdc1 : LkTwoZoneCtor H1 LkPersistMap.empty dp 1 [idxp, fidp, unp, typ, valp] [] :=
            lkTwoZoneCtor_monoOn hle1R.to_lkHeapMonoOn hdpS hdc
          obtain ⟨_, _, _, _, _, hmD1⟩ := liveCtor_sep hm1.pack.to_liveHeapInv hdc1
          rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_cons,
            array64_nil,
            show dp + 8#64 + 8 = dp + 16#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 16#64 + 8 = dp + 24#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 24#64 + 8 = dp + 32#64 by rw [BitVec.add_assoc]; rfl,
            show dp + 32#64 + 8 = dp + 40#64 by rw [BitVec.add_assoc]; rfl] at hmD1
          refine ⟨valp, _, by
            rw [show dp + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) = dp + 40#64 by
              rw [BitVec.add_assoc]; rfl]; fperm hmD1, ?_⟩
          obtain ⟨_, hrel1, _⟩ := hNextRel hle1R
          have hval1 : LiveExprIn H1 valp val := liveExprIn_mono_on hle1R hclR hvalpS hval
          have hcl1At := heapClosed_reach H1
            (fun q => q = dyn.head ∨ rcSupp (rcFull cfg.R_env (rcAdd1 (rcAdd1 R curR) at0)) q)
          refine hc.abs_ok (e := valp) (n := BitVec.ofNat 64 k) (fvars := fvars) hm1 hval1 hdomTV.2
            harr hrel1 hfvsE (by rw [hbvNat]; omega) fun av H2 m2 hle2 hm2 havE => ?_
          have hle2R : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H2 :=
            sfAlgReach_trans_leOn hle1R (hle2.anti fun _ hp =>
              sfAlgReach_mono_add1 (sfAlgReach_mono_add1 hp))
          dsimp only
          by_cases hv0 : av = 0#64
          · rw [ite_eq_left hv0] at hm2 ⊢
            exact sfaSt_dec_head_spec hm2 fun _ H3 m3 hle3 hm3 =>
              sfaSt_dec_head_spec hm3 fun _ H4 m4 hle4 hm4 =>
                hQ 0#64 H4 m4
                  ((sfAlgReach_trans_leOn hle2R (sfAlgReach_trans_leOn
                    (hle3.anti fun _ hp => sfAlgReach_mono_add1 hp) hle4)).anti fun _ =>
                    sfAlgReach_of_rcReach)
                  (by rw [ite_eq_left rfl]; exact hm4) (fun h => absurd rfl h)
          · rw [ite_eq_right hv0] at hm2 ⊢
            have havLive : LiveExprIn H2 av (val.abstractPure 0 (fvs.take k)) := by
              have := havE hv0; rwa [hbvNat] at this
            have hdomAv : Dom (val.abstractPure 0 (fvs.take k)) :=
              hc.dom_abs val (fvs.take k) hdomTV.2 fun x hx => hfvsE x (List.mem_of_mem_take hx)
            have hat2 : LiveExprIn H2 at0 (ty.abstractPure 0 (fvs.take k)) :=
              liveExprIn_mono_on hle2 hcl1At
                (TwoZoneReach.root (Or.inr
                  (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))) hatLive
            have hcur2 : LiveExprIn H2 curR curE := liveExprIn_mono_on hle2 hcl1At
              (TwoZoneReach.root (Or.inr
                (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))) hcur1
            have hun2 : LiveNameIn H2 unp un := liveNameIn_mono_on hle2R hclR hunpS hun
            refine sfaSt_inc_spec hm2 (liveNameIn_liveObjAtH hun2) fun m3 hext3 hm3 => ?_
            have hle3 : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H (H2.incAtN unp 1) :=
              hle2R.trans (hext3.1.to_on.anti fun _ _ => trivial)
            have hle3Rc : LkHeapLeOn (sfRcReach cfg H R) H (H2.incAtN unp 1) :=
              hle3.anti fun _ => sfAlgReach_of_rcReach
            have hm3Rot : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
                (H2.incAtN unp 1) (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R unp) at0) av) curR)
                A F Δ lps k0 m3 := by
              rwa [rcAdd1_rot4_b R curR at0 av unp] at hm3
            refine sfaSt_exprMkLet_spec hm3Rot (liveNameIn_mono hext3.1 hun2)
              (liveExprIn_mono hext3.1 hat2) (liveExprIn_mono hext3.1 havLive)
              (liveExprIn_mono hext3.1 hcur2) fun nr H4 m4 hle4 hm4 hok4 => ?_
            dsimp only
            by_cases hn0 : nr = 0#64
            · rw [ite_eq_left hn0] at hm4 ⊢
              exact hQ 0#64 H4 m4 (sfRcReach_trans_leOn hle3Rc hle4)
                (by rw [ite_eq_left rfl]; exact hm4) (fun h => absurd rfl h)
            · rw [ite_eq_right hn0] at hm4 ⊢
              obtain ⟨_, hext4, hlive4⟩ := hok4 hn0
              have hle4Alg : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H4 :=
                hle3.trans (hext4.1.to_on.anti fun _ _ => trivial)
              obtain ⟨hpref4, hrel4, hreach4⟩ := hNextRel hle4Alg
              have hletEq : lkLctxMkBindingFold isLam remDead fvs (ds.drop k) r0E =
                  .letE un (ty.abstractPure 0 (fvs.take k)) (val.abstractPure 0 (fvs.take k))
                    curE false := by
                rw [hnextE]
                rcases hkeepWhy with rfl | hbT
                · rfl
                · rw [hbT]; simp
              have hdom4 : Dom (lkLctxMkBindingFold isLam remDead fvs (ds.drop k) r0E) := by
                rw [hletEq]; exact hc.dom_letE _ _ _ _ _ hdomAt hdomAv hcurDom
              exact ih (by omega) nr H4 m4 hm4 hpref4 hrel4 hreach4 (hletEq.symm ▸ hlive4) hdom4
                fun res H5 m5 hle5 hm5 hres =>
                  hQ res H5 m5 (sfRcReach_trans_leOn
                    (hle4Alg.anti fun _ => sfAlgReach_of_rcReach) hle5) hm5 hres
      by_cases hremD : remDead = true
      · rw [ite_eq_left hremD]
        refine hc.hasBVar_ok (e := curR) (idx := 0#64) hm hcurE hcurDom
          fun has0 H1 m1 hle1 hm1 hvals hsem => ?_
        have hle1R : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H1 :=
          hle1.anti fun _ hp => sfAlgReach_mono_add1 hp
        have hcur1 : LiveExprIn H1 curR curE := liveExprIn_mono_on hle1 hclCur
          (TwoZoneReach.root (Or.inr (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)))
          hcurE
        by_cases hoom : has0 = 2#32
        · rw [ite_eq_left hoom]
          exact sfaSt_dec_head_spec hm1 fun _ H2 m2 hle2 hm2 =>
            hQ 0#64 H2 m2 ((sfAlgReach_trans_leOn hle1R hle2).anti fun _ => sfAlgReach_of_rcReach)
              (by rw [ite_eq_left rfl]; exact hm2) (fun h => absurd rfl h)
        · rw [ite_eq_right hoom]
          by_cases hkp : has0 ≠ 0#32
          · rw [ite_eq_left hkp]
            exact hkeepCont H1 m1 hle1R hm1 hcur1 (Or.inr ((hsem hoom).mp hkp))
          · rw [ite_eq_right hkp]
            have hhasF : curE.hasLooseBVar 0 = false :=
              Bool.eq_false_iff.mpr fun ht => hkp ((hsem hoom).mpr ht)
            refine hc.low_ok (e := curR) (s := 1#64) (d := 1#64) hm1 hcur1 hcurDom (by decide)
              (by decide) fun nr H2 m2 hle2 hm2 hlowE => ?_
            have hle2R : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H2 :=
              sfAlgReach_trans_leOn hle1R (hle2.anti fun _ hp => sfAlgReach_mono_add1 hp)
            by_cases hn0 : nr = 0#64
            · rw [ite_eq_left hn0] at hm2 ⊢
              exact sfaSt_dec_head_spec hm2 fun _ H3 m3 hle3 hm3 =>
                hQ 0#64 H3 m3
                  ((sfAlgReach_trans_leOn hle2R hle3).anti fun _ => sfAlgReach_of_rcReach)
                  (by rw [ite_eq_left rfl]; exact hm3) (fun h => absurd rfl h)
            · rw [ite_eq_right hn0] at hm2 ⊢
              have hnrLive : LiveExprIn H2 nr (curE.lowerLooseBVarsPure 1 1) := hlowE hn0
              have hm2Sw : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H2
                  (rcAdd1 (rcAdd1 R nr) curR) A F Δ lps k0 m2 := by
                rwa [rcAdd1_comm_b R curR nr] at hm2
              have hcl2Nr := heapClosed_reach H2
                (fun q => q = dyn.head ∨ rcSupp (rcFull cfg.R_env (rcAdd1 R nr)) q)
              exact sfaSt_dec_head_spec hm2Sw fun _ H3 m3 hle3 hm3 => by
                have hle3R : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H3 :=
                  sfAlgReach_trans_leOn hle2R (hle3.anti fun _ hp => sfAlgReach_mono_add1 hp)
                obtain ⟨hpref3, hrel3, hreach3⟩ := hNextRel hle3R
                have hnr3 : LiveExprIn H3 nr (curE.lowerLooseBVarsPure 1 1) :=
                  liveExprIn_mono_on hle3 hcl2Nr
                    (TwoZoneReach.root (Or.inr
                      (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega))) hnrLive
                have hlowEq : lkLctxMkBindingFold isLam remDead fvs (ds.drop k) r0E =
                    curE.lowerLooseBVarsPure 1 1 := by
                  rw [hnextE, hremD, hhasF]; rfl
                exact ih (by omega) nr H3 m3 hm3 hpref3 hrel3 hreach3 (hlowEq.symm ▸ hnr3)
                  (hlowEq.symm ▸ hc.dom_low curE hcurDom) fun res H4 m4 hle4 hm4 hres =>
                    hQ res H4 m4 (sfRcReach_trans_leOn
                      (hle3R.anti fun _ => sfAlgReach_of_rcReach) hle4) hm4 hres
      · have hremF : remDead = false := Bool.eq_false_iff.mpr hremD
        rw [ite_eq_right hremD, ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
        exact hkeepCont H m (LkHeapLeOn.refl _ H) hm hcurE (Or.inl hremF)

/-- General `lk_lctx_mk_binding` specification discharge on `SfAlgLctxInvAt` with exact `LkRcInv`
(`R ↦ if res = 0#64 then R else rcAdd1 R res`), exact OOM safety, and exact `lkLctxMkBindingFold`
semantics! -/
theorem sfa_mkBinding_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng H R A F Δ lps k m} {num fvars body : BitVec 64} {flags : BitVec 32}
    {fvPtrs : List (BitVec 64)} {fids : List LkName} {ds : List LkBindingDecl}
    {chain : List (LkName × LkBindingDecl)} {bodyE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hhead : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LkChainPrefixH H dyn.head chain)
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64)
    (hlenN : fvPtrs.length = num.toNat) (hlenF : fvPtrs.length = fids.length)
    (hlenD : fids.length = ds.length) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hrel : ListRel (LiveExprIn H) fvPtrs (fids.map LkExpr.fvar))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hvalFids : ∀ fid ∈ fids, ∃ e', vLCtxLookupFVar Δ.entries fid = some e')
    (hfind : ∀ (i : Nat) (hi : i < fids.length),
      chain.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)))
    (hbody : LiveExprIn H body bodyE) (hdomB : Dom bodyE)
    (hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkLctxMkBindingFold (decide ((flags &&& 1#32) ≠ 0#32))
          (decide ((flags &&& 2#32) ≠ 0#32)) (fids.map LkExpr.fvar) ds
          (bodyE.abstractPure 0 (fids.map LkExpr.fvar)))) →
      Q (res, ()) m') :
    lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, body, flags, ()) m Q X := by
  dsimp only [lkLctxMkBindingExtSpec]
  have hb0 : body ≠ 0#64 := liveExprIn_ne_zero hbody
  rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hb0)]
  obtain ⟨dyn, cs, R_pin, ngPfx, ngIdx, hSt⟩ := SfAlgLctxInvAt.unpack hm
  have hpref := hhead dyn cs R_pin ngPfx ngIdx hSt
  have hmem := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hFarr : ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m := by
    have hmem' := hmem; rw [sep_comm] at hmem'
    rcases sep_iff.mp hmem' with ⟨mF, mR, rfl, hdisj, hmF, hmR⟩
    obtain ⟨Rf0, hRf0⟩ := harr mF hmF
    exact ⟨Rf0 ⋆ _, by
      have h1 : ((array64 fvars fvPtrs ⋆ Rf0) ⋆ _) (mF ∪ mR) :=
        sep_iff.mpr ⟨mF, mR, rfl, hdisj, hRf0, hmR⟩
      fperm h1⟩
  obtain ⟨Rf0, hRf0⟩ := hFarr
  refine sfa_validateFvars_ok hm (fun _ _ => ⟨hlenN, hfit, hRf0, hrel⟩)
    fun ok hokV hnumEq0 hfvEq0 hokSem => ?_
  have hok1 : ok = 1#32 := by
    by_cases hn0 : num = 0#64
    · exact hnumEq0 hn0
    · exact (hokSem hn0 (hnum0 hn0)).mpr fun e he => by
        obtain ⟨fid, hfidM, rfl⟩ := List.mem_map.mp he
        obtain ⟨e', he'⟩ := hvalFids fid hfidM
        exact ⟨fid, e', rfl, he'⟩
  rw [hok1, ite_eq_right (by decide)]
  obtain ⟨Rp0, hpoolCell⟩ : ∃ Rp0, (cell64 (cfg.base.tc + 8#64 + 16#64) cfg.base.pool ⋆ Rp0) m :=
    ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem⟩
  refine ⟨cfg.base.pool, Rp0, hpoolCell, ?_⟩
  let fvs := fids.map LkExpr.fvar
  have hfvsE : ∀ x ∈ fvs, ∃ id, x = .fvar id := fun x hx => by
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp hx; exact ⟨id, rfl⟩
  refine hc.abs_ok (e := body) (n := num) (fvars := fvars) hSt hbody hdomB harr hrel hfvsE
    (by omega) fun r0 H1 m1 hle1 hm1 hr0E => ?_
  have hle1Rc : LkHeapLeOn (sfRcReach cfg H R) H H1 := hle1.anti fun _ => sfAlgReach_of_rcReach
  by_cases hr0 : r0 = 0#64
  · rw [ite_eq_left hr0] at hm1 ⊢
    exact hQ 0#64 H1 m1 hle1Rc (by rw [ite_eq_left rfl]; exact hm1.pack) (fun h => absurd rfl h)
  · rw [ite_eq_right hr0] at hm1 ⊢
    have hr0Live : LiveExprIn H1 r0 (bodyE.abstractPure 0 fvs) := by
      have h := hr0E hr0
      rw [show fvs.take num.toNat = fvs from List.take_of_length_le (by simp [fvs]; omega)] at h
      exact h
    have hclR := heapClosed_reach H (fun q => q = dyn.head ∨ rcSupp (rcFull cfg.R_env R) q)
    have hpref1 : LkChainPrefixH H1 dyn.head chain :=
      lkChainPrefixH_mono_on hle1 hclR sfAlgReach_head hpref
    have hrel1 : ListRel (LiveExprIn H1) fvPtrs fvs :=
      listRel_of_getElem_b (by simp [fvs, hlenF]) fun i hi => by
        have h0 := (listRel_getElem_b hrel).2 i hi
        exact liveExprIn_mono_on hle1 hclR
          (sfAlgReach_of_rcReach (hfvReach fvPtrs[i] (List.getElem_mem hi))) h0
    have hreach1 : ∀ p ∈ fvPtrs, sfAlgReach cfg H1 dyn.head R p := fun p hp =>
      heapReach_fwd_of_leOn hle1 (fun _ x => x) (sfAlgReach_of_rcReach (hfvReach p hp))
    have hdropNil : ds.drop num.toNat = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hdomR0 : Dom (bodyE.abstractPure 0 fvs) := hc.dom_abs bodyE fvs hdomB hfvsE
    exact sfaSt_mkBindingLoop_ok hc harr hlenF hlenD hfit hfind hdomD num.toNat (by omega)
      r0 H1 m1 hm1 hpref1 hrel1 hreach1
      (by simp only [hdropNil, lkLctxMkBindingFold]; exact hr0Live)
      (by simp only [hdropNil, lkLctxMkBindingFold]; exact hdomR0)
      fun res H2 m2 hle2 hm2 hres =>
        hQ res H2 m2 (sfRcReach_trans_leOn hle1Rc hle2) hm2.pack hres

/-- **Target 4 (`sfa_mkPi_ok`):** Full `lk_lctx_mk_pi` specification discharge on `SfAlgLctxInvAt`
with exact `LkRcInv` and `lkLctxMkBindingFold false (remDead ≠ 0#32)`. -/
theorem sfa_mkPi_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng H R A F Δ lps k m} {num fvars body : BitVec 64} {remDead : BitVec 32}
    {fvPtrs : List (BitVec 64)} {fids : List LkName} {ds : List LkBindingDecl}
    {chain : List (LkName × LkBindingDecl)} {bodyE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hhead : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LkChainPrefixH H dyn.head chain)
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64)
    (hlenN : fvPtrs.length = num.toNat) (hlenF : fvPtrs.length = fids.length)
    (hlenD : fids.length = ds.length) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hrel : ListRel (LiveExprIn H) fvPtrs (fids.map LkExpr.fvar))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hvalFids : ∀ fid ∈ fids, ∃ e', vLCtxLookupFVar Δ.entries fid = some e')
    (hfind : ∀ (i : Nat) (hi : i < fids.length),
      chain.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)))
    (hbody : LiveExprIn H body bodyE) (hdomB : Dom bodyE)
    (hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkLctxMkBindingFold false (decide (remDead ≠ 0#32)) (fids.map LkExpr.fvar) ds
          (bodyE.abstractPure 0 (fids.map LkExpr.fvar)))) →
      Q (res, ()) m') :
    lkLctxMkPiExtSpec absSpec hasBVarSpec lowSpec
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, body, remDead, ()) m Q X := by
  dsimp only [lkLctxMkPiExtSpec]
  have hfl1 : decide (((if remDead ≠ 0#32 then 2#32 else 0#32) &&& 1#32) ≠ 0#32) = false := by
    by_cases h : remDead ≠ 0#32 <;> simp [h]
  have hfl2 : decide (((if remDead ≠ 0#32 then 2#32 else 0#32) &&& 2#32) ≠ 0#32) =
      decide (remDead ≠ 0#32) := by
    by_cases h : remDead ≠ 0#32 <;> simp [h]
  exact sfa_mkBinding_ok hc hm hhead harr hnum0 hlenN hlenF hlenD hfit hrel hfvReach hvalFids
    hfind hbody hdomB hdomD fun res H' m' hle hm' hres =>
      hQ res H' m' hle hm' (fun h => by rw [hfl1, hfl2] at hres; exact hres h)

/-- **Target 4 Direct Compiled C0 WP (`sfa_mkPi_wp`):** executes REAL `lk_lctx_mk_pi.body` directly
on `SfAlgLctxInvAt`! -/
theorem sfa_mkPi_wp (Γ : Env) {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    (hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec))
    {fvSt ng H R A F Δ lps k m} {num fvars body : BitVec 64} {remDead : BitVec 32}
    {fvPtrs : List (BitVec 64)} {fids : List LkName} {ds : List LkBindingDecl}
    {chain : List (LkName × LkBindingDecl)} {bodyE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hhead : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LkChainPrefixH H dyn.head chain)
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64)
    (hlenN : fvPtrs.length = num.toNat) (hlenF : fvPtrs.length = fids.length)
    (hlenD : fids.length = ds.length) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hrel : ListRel (LiveExprIn H) fvPtrs (fids.map LkExpr.fvar))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hvalFids : ∀ fid ∈ fids, ∃ e', vLCtxLookupFVar Δ.entries fid = some e')
    (hfind : ∀ (i : Nat) (hi : i < fids.length),
      chain.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)))
    (hbody : LiveExprIn H body bodyE) (hdomB : Dom bodyE)
    (hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkLctxMkBindingFold false (decide (remDead ≠ 0#32)) (fids.map LkExpr.fvar) ds
          (bodyE.abstractPure 0 (fids.map LkExpr.fvar)))) →
      Q (res, ()) m') :
    Func.wp Γ lk_lctx_mk_pi.body
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, body, remDead, ()) m Q X :=
  lk_lctx_mk_pi_ext_wp Γ hc.absMono hc.hasMono hc.lowMono hBind _ m Q X
    (sfa_mkPi_ok hc hm hhead harr hnum0 hlenN hlenF hlenD hfit hrel hfvReach hvalFids hfind
      hbody hdomB hdomD hQ)

/-- **Target 4 (`sfa_mkPiLam_ok`, `SF-D4a` `mkPiLam_ok` match):** `lk_lctx_mk_pi(..., remDead = 0)`
over `LiveLamBindersIn` + `u64VecMem`, returning exact `lkMkPiLamPure` with exact `LkRcInv`! -/
theorem sfa_mkPiLam_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng H R A P sh} {Δ0 : VLCtx} {lps k m} {fd fs fc r1 : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {r1E : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr)} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H
      (R, A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
      ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩ lps k m)
    (hlb : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩
        lps k m →
      LiveLamBindersIn LiveExprIn H sh
        (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) dyn.head)
    (hnd : (bs.map Prod.fst).Nodup)
    (hr1 : LiveExprIn H r1 r1E) (hdomR : Dom r1E)
    (hdomBs : ∀ x ∈ bs, Dom x.2.2.1)
    (hrel : ListRel (LiveExprIn H) fvPtrs (bs.map fun x => LkExpr.fvar x.1))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A,
          UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩
        lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
          (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1)))) →
      Q (res, ()) m') :
    lkLctxMkPiExtSpec absSpec hasBVarSpec lowSpec
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 0#32, ()) m Q X := by
  let fids := bs.map Prod.fst
  let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
  let ds := decls.map fun x => LkBindingDecl.cdecl x.1 x.2.1 x.2.2
  let pairs := bs.map fun x => (x.1, LkBindingDecl.cdecl x.2.1 x.2.2.1 x.2.2.2.1)
  have hmemU : ∃ mF, (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P) mF := by
    obtain ⟨_, _, _, _, _, hSt⟩ := SfAlgLctxInvAt.unpack hm
    have hF := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [sep_comm] at hF
    rcases sep_iff.mp hF with ⟨mF, _, _, _, hmF, _⟩; exact ⟨mF, hmF⟩
  obtain ⟨mF0, hmF0⟩ := hmemU
  obtain ⟨hlenN, hfit, hnum0, _⟩ := u64VecMem_to_array64_b hmF0
  have hrelLen := (listRel_getElem_b hrel).1
  have hlenF : fvPtrs.length = fids.length := by simpa [fids] using hrelLen
  have hchainEq : pairs.reverse =
      (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)).map
        fun x => (x.1, LkBindingDecl.cdecl x.2.1 x.2.2.1 x.2.2.2) := by
    simp [pairs, List.map_reverse, List.map_map, Function.comp_def]
  have hvalFids : ∀ fid ∈ fids, ∃ e',
      vLCtxLookupFVar (vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++
        Δ0.entries) fid = some e' := by
    have haux : ∀ (ys : List (LkName × VLocalDecl)) (fid : LkName), fid ∈ ys.map Prod.fst →
        ∃ e', vLCtxLookupFVar ((ys.map fun p => (some p.1, p.2)) ++ Δ0.entries) fid = some e' := by
      intro ys; induction ys with
      | nil => intro _ h; simp at h
      | cons hd tl ih =>
        intro fid h; rcases hd with ⟨fid0, d⟩
        by_cases hEq : fid0 = fid
        · subst hEq; cases d <;> simp [vLCtxLookupFVar]
        · simp only [List.map_cons, List.mem_cons] at h
          obtain ⟨e', he'⟩ := ih fid (h.resolve_left (Ne.symm hEq))
          have hne : (fid0 == fid) = false := beq_eq_false_iff_ne.mpr hEq
          cases d <;> simp [vLCtxLookupFVar, hne, he']
    intro fid hfid
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hfid
    refine haux (bs.map fun y => (y.1, VLocalDecl.vlam y.2.2.2.2)).reverse x.1 ?_
    rw [List.map_reverse]; exact List.mem_reverse.mpr (List.mem_map.mpr
      ⟨(x.1, .vlam x.2.2.2.2), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
  have hndP : (pairs.map Prod.fst).Nodup := by
    simpa [pairs, List.map_map, Function.comp_def] using hnd
  have hlenFD : fids.length = ds.length := by simp [fids, ds, decls]
  have hfind : ∀ (i : Nat) (hi : i < fids.length),
      pairs.reverse.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)) := by
    intro i hi
    have hiB : i < bs.length := by simpa [fids] using hi
    have h0 := list_find?_of_nodup_rev_b pairs hndP i (by simpa [pairs] using hiB)
    simpa [pairs, fids, ds, decls] using h0
  refine sfa_mkPi_ok hc hm
    (fun dyn cs R_pin ngPfx ngIdx hSt =>
      hchainEq ▸ lkChainPrefixH_of_liveLamBindersIn (hlb dyn cs R_pin ngPfx ngIdx hSt))
    (fun m' hm' => (u64VecMem_to_array64_b hm').2.2.2) hnum0 hlenN.symm hlenF hlenFD
    hfit (by simpa [fids, List.map_map, Function.comp_def] using hrel)
    hfvReach hvalFids hfind hr1 hdomR
    (fun i hi => by
      have hiB : i < bs.length := by simpa [ds, decls] using hi
      have hget : ds[i]'hi = LkBindingDecl.cdecl bs[i].2.1 bs[i].2.2.1 bs[i].2.2.2.1 := by
        simp [ds, decls]
      rw [hget]; exact hdomBs bs[i] (List.getElem_mem hiB))
    fun res H' m' hle hm' hres => hQ res H' m' hle hm' fun hne => by
      have h := hres hne
      simp only [ne_eq, not_true_eq_false, decide_false] at h
      have hfold := lkLctxMkBindingFold_eq_mkPiLamPure r1E (fids.map LkExpr.fvar) decls
        (r1E.abstractPure 0 (fids.map LkExpr.fvar))
      rw [hfold] at h
      simpa [fids, decls, List.map_map, Function.comp_def] using h

/-- **Target 4 (`sfa_mkPiLet_ok`, `SF-D4a` `mkPiLet_ok` match):** `lk_lctx_mk_pi(..., remDead = 1)`
over `LiveLetBindersIn` + `u64VecMem`, returning exact `lkMkPiLetPure` with exact `LkRcInv`! -/
theorem sfa_mkPiLet_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng H R A P sh} {Δ0 : VLCtx} {lps k m} {fd fs fc r1 : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {r1E : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr)} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H
      (R, A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
      ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
        Δ0.entries⟩ lps k m)
    (hlb : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
          Δ0.entries⟩ lps k m →
      LiveLetBindersIn LiveExprIn H sh
        (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) dyn.head)
    (hnd : (bs.map Prod.fst).Nodup)
    (hr1 : LiveExprIn H r1 r1E) (hdomR : Dom r1E)
    (hdomBs : ∀ x ∈ bs, Dom x.2.2.1 ∧ Dom x.2.2.2.1)
    (hrel : ListRel (LiveExprIn H) fvPtrs (bs.map fun x => LkExpr.fvar x.1))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A,
          UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
          Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkMkPiLetPure r1E (bs.map fun x => LkExpr.fvar x.1)
          (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1)))) →
      Q (res, ()) m') :
    lkLctxMkPiExtSpec absSpec hasBVarSpec lowSpec
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 1#32, ()) m Q X := by
  let fids := bs.map Prod.fst
  let decls := bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1)
  let ds := decls.map fun x => LkBindingDecl.ldecl x.1 x.2.1 x.2.2
  let pairs := bs.map fun x => (x.1, LkBindingDecl.ldecl x.2.1 x.2.2.1 x.2.2.2.1)
  have hmemU : ∃ mF, (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P) mF := by
    obtain ⟨_, _, _, _, _, hSt⟩ := SfAlgLctxInvAt.unpack hm
    have hF := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [sep_comm] at hF
    rcases sep_iff.mp hF with ⟨mF, _, _, _, hmF, _⟩; exact ⟨mF, hmF⟩
  obtain ⟨mF0, hmF0⟩ := hmemU
  obtain ⟨hlenN, hfit, hnum0, _⟩ := u64VecMem_to_array64_b hmF0
  have hrelLen := (listRel_getElem_b hrel).1
  have hlenF : fvPtrs.length = fids.length := by simpa [fids] using hrelLen
  have hchainEq : pairs.reverse =
      (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)).map
        fun x => (x.1, LkBindingDecl.ldecl x.2.1 x.2.2.1 x.2.2.2) := by
    simp [pairs, List.map_reverse, List.map_map, Function.comp_def]
  have hvalFids : ∀ fid ∈ fids, ∃ e',
      vLCtxLookupFVar (vLCtxOfBinders
        (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++ Δ0.entries) fid =
        some e' := by
    have haux : ∀ (ys : List (LkName × VLocalDecl)) (fid : LkName), fid ∈ ys.map Prod.fst →
        ∃ e', vLCtxLookupFVar ((ys.map fun p => (some p.1, p.2)) ++ Δ0.entries) fid = some e' := by
      intro ys; induction ys with
      | nil => intro _ h; simp at h
      | cons hd tl ih =>
        intro fid h; rcases hd with ⟨fid0, d⟩
        by_cases hEq : fid0 = fid
        · subst hEq; cases d <;> simp [vLCtxLookupFVar]
        · simp only [List.map_cons, List.mem_cons] at h
          obtain ⟨e', he'⟩ := ih fid (h.resolve_left (Ne.symm hEq))
          have hne : (fid0 == fid) = false := beq_eq_false_iff_ne.mpr hEq
          cases d <;> simp [vLCtxLookupFVar, hne, he']
    intro fid hfid
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hfid
    refine haux (bs.map fun y => (y.1, VLocalDecl.vlet y.2.2.2.2.1 y.2.2.2.2.2)).reverse x.1 ?_
    rw [List.map_reverse]; exact List.mem_reverse.mpr (List.mem_map.mpr
      ⟨(x.1, .vlet x.2.2.2.2.1 x.2.2.2.2.2), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
  have hndP : (pairs.map Prod.fst).Nodup := by
    simpa [pairs, List.map_map, Function.comp_def] using hnd
  have hlenFD : fids.length = ds.length := by simp [fids, ds, decls]
  have hfind : ∀ (i : Nat) (hi : i < fids.length),
      pairs.reverse.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)) := by
    intro i hi
    have hiB : i < bs.length := by simpa [fids] using hi
    have h0 := list_find?_of_nodup_rev_b pairs hndP i (by simpa [pairs] using hiB)
    simpa [pairs, fids, ds, decls] using h0
  refine sfa_mkPi_ok hc hm
    (fun dyn cs R_pin ngPfx ngIdx hSt =>
      hchainEq ▸ lkChainPrefixH_of_liveLetBindersIn (hlb dyn cs R_pin ngPfx ngIdx hSt))
    (fun m' hm' => (u64VecMem_to_array64_b hm').2.2.2) hnum0 hlenN.symm hlenF hlenFD
    hfit (by simpa [fids, List.map_map, Function.comp_def] using hrel)
    hfvReach hvalFids hfind hr1 hdomR
    (fun i hi => by
      have hiB : i < bs.length := by simpa [ds, decls] using hi
      have hget : ds[i]'hi = LkBindingDecl.ldecl bs[i].2.1 bs[i].2.2.1 bs[i].2.2.2.1 := by
        simp [ds, decls]
      rw [hget]; exact hdomBs bs[i] (List.getElem_mem hiB))
    fun res H' m' hle hm' hres => hQ res H' m' hle hm' fun hne => by
      have h := hres hne
      rw [show decide ((1#32 : BitVec 32) ≠ 0#32) = true by decide] at h
      have hfold := lkLctxMkBindingFold_eq_mkPiLetPure r1E (fids.map LkExpr.fvar) decls
        (r1E.abstractPure 0 (fids.map LkExpr.fvar))
      rw [hfold] at h
      simpa [fids, decls, List.map_map, Function.comp_def] using h

/-- **Target 5 (`sfa_mkLambda_ok`):** Full `lk_lctx_mk_lambda` specification discharge on
`SfAlgLctxInvAt` with exact `LkRcInv` and `lkLctxMkBindingFold true (remDead ≠ 0#32)`. -/
theorem sfa_mkLambda_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng H R A F Δ lps k m} {num fvars body : BitVec 64} {remDead : BitVec 32}
    {fvPtrs : List (BitVec 64)} {fids : List LkName} {ds : List LkBindingDecl}
    {chain : List (LkName × LkBindingDecl)} {bodyE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hhead : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LkChainPrefixH H dyn.head chain)
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64)
    (hlenN : fvPtrs.length = num.toNat) (hlenF : fvPtrs.length = fids.length)
    (hlenD : fids.length = ds.length) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hrel : ListRel (LiveExprIn H) fvPtrs (fids.map LkExpr.fvar))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hvalFids : ∀ fid ∈ fids, ∃ e', vLCtxLookupFVar Δ.entries fid = some e')
    (hfind : ∀ (i : Nat) (hi : i < fids.length),
      chain.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)))
    (hbody : LiveExprIn H body bodyE) (hdomB : Dom bodyE)
    (hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkLctxMkBindingFold true (decide (remDead ≠ 0#32)) (fids.map LkExpr.fvar) ds
          (bodyE.abstractPure 0 (fids.map LkExpr.fvar)))) →
      Q (res, ()) m') :
    lkLctxMkLambdaExtSpec absSpec hasBVarSpec lowSpec
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, body, remDead, ()) m Q X := by
  dsimp only [lkLctxMkLambdaExtSpec]
  have hfl1 : decide (((if remDead ≠ 0#32 then 3#32 else 1#32) &&& 1#32) ≠ 0#32) =
      true := by by_cases h : remDead ≠ 0#32 <;> simp [h]
  have hfl2 : decide (((if remDead ≠ 0#32 then 3#32 else 1#32) &&& 2#32) ≠ 0#32) =
      decide (remDead ≠ 0#32) := by by_cases h : remDead ≠ 0#32 <;> simp [h]
  exact sfa_mkBinding_ok hc hm hhead harr hnum0 hlenN hlenF hlenD hfit hrel hfvReach hvalFids
    hfind hbody hdomB hdomD fun res H' m' hle hm' hres =>
      hQ res H' m' hle hm' (fun h => by rw [hfl1, hfl2] at hres; exact hres h)

/-- **Target 5 Direct Compiled C0 WP (`sfa_mkLambda_wp`):** executes REAL `lk_lctx_mk_lambda.body`
directly on `SfAlgLctxInvAt`! -/
theorem sfa_mkLambda_wp (Γ : Env) {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    (hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec))
    {fvSt ng H R A F Δ lps k m} {num fvars body : BitVec 64} {remDead : BitVec 32}
    {fvPtrs : List (BitVec 64)} {fids : List LkName} {ds : List LkBindingDecl}
    {chain : List (LkName × LkBindingDecl)} {bodyE : LkExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δ lps k m)
    (hhead : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m →
      LkChainPrefixH H dyn.head chain)
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars fvPtrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64)
    (hlenN : fvPtrs.length = num.toNat) (hlenF : fvPtrs.length = fids.length)
    (hlenD : fids.length = ds.length) (hfit : fvPtrs.length * 8 < 2 ^ 64)
    (hrel : ListRel (LiveExprIn H) fvPtrs (fids.map LkExpr.fvar))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hvalFids : ∀ fid ∈ fids, ∃ e', vLCtxLookupFVar Δ.entries fid = some e')
    (hfind : ∀ (i : Nat) (hi : i < fids.length),
      chain.find? (fun c => c.1 == fids[i]) = some (fids[i], ds[i]'(by omega)))
    (hbody : LiveExprIn H body bodyE) (hdomB : Dom bodyE)
    (hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkLctxMkBindingFold true (decide (remDead ≠ 0#32)) (fids.map LkExpr.fvar) ds
          (bodyE.abstractPure 0 (fids.map LkExpr.fvar)))) →
      Q (res, ()) m') :
    Func.wp Γ lk_lctx_mk_lambda.body
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, body, remDead, ()) m Q X :=
  lk_lctx_mk_lambda_ext_wp Γ hc.absMono hc.hasMono hc.lowMono hBind _ m Q X
    (sfa_mkLambda_ok hc hm hhead harr hnum0 hlenN hlenF hlenD hfit hrel hfvReach hvalFids hfind
      hbody hdomB hdomD hQ)

/-- **Target 5 (`sfa_lctxMkLambda_defEq_ok`, `SF-D4b` `lctxMkLambda_ok` semantic bridge):**
from `VLCtxPushFVars Δ fids doms Δn` + `TrExprS env lkenv lps Δn rE r'` + `lkExprLC rE`, proves
that `lk_lctx_mk_lambda(..., 0#32)` returns a live locally-closed lambda `lamE` satisfying
`TrExprS env lkenv lps Δ lamE (VExpr.lams doms r')` (AND full `denVOfHC` whenever `rE` and the
pushed domains are `.proj`-free!), with exact `LkRcInv`! -/
theorem sfa_lctxMkLambda_defEq_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    {fvSt ng H R A F} {Δ Δn : VLCtx} {lps k m} {num fvars r : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {doms : List VExpr}
    {rE : LkExpr} {r' : VExpr} {Q : Post [i64]} {X : XPost}
    (hm : SfAlgLctxInvAt cfg Ψ fvSt ng H (R, A, F) Δn lps k m)
    (harr : ∀ m', F m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64)
    (hnum : num.toNat = ptrs.length) (hfit : ptrs.length * 8 < 2 ^ 64)
    (hlen : ptrs.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length),
      LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega))))
    (hfvReach : ∀ p ∈ ptrs, sfRcReach cfg H R p)
    (hpush : VLCtxPushFVars Δ fids doms Δn)
    (hr : LiveExprIn H r rE) (hlc : lkExprLC rE) (hdomR : Dom rE)
    (hdomAll : ∀ p e, LiveExprIn H p e →
      (∃ dp idxp fidp unp bi fid, fid ∈ fids ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp fid) → Dom e)
    (htr : TrExprS env lkenv lps Δn rE r')
    (hQ : ∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAlgLctxInvAt cfg Ψ fvSt ng H'
        (if lam = 0#64 then R else rcAdd1 R lam, A, F) Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') :
    lkLctxMkLambdaExtSpec absSpec hasBVarSpec lowSpec
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q X := by
  obtain ⟨dyn0, cs0, R_pin0, ngPfx0, ngIdx0, hSt0⟩ := SfAlgLctxInvAt.unpack hm
  obtain ⟨decls, hdl, hfl, hnd, hΔn, hpref0, hper⟩ :=
    lkChainPrefixH_of_vLCtxPushFVars hpush hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let bs := List.zipWith (fun f d => (f, VLocalDecl.vlam d)) fids doms
  let fvs := fids.map LkExpr.fvar
  let ds := decls.map fun d => LkBindingDecl.cdecl d.1 d.2.1 d.2.2
  let pairs := List.zipWith (fun f d => (f, LkBindingDecl.cdecl d.1 d.2.1 d.2.2)) fids decls
  have hhead : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δn lps k m →
      LkChainPrefixH H dyn.head pairs.reverse := by
    intro dyn cs R_pin ngPfx ngIdx hSt
    have hmem0 := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hmem1 := hSt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨R0, hc0⟩ : ∃ R0, (cell64 (cfg.base.tc + 8#64) dyn0.head ⋆ R0) m :=
      ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem0; fperm hmem0⟩
    obtain ⟨R1, hc1⟩ : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m :=
      ⟨_, by unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; fperm hmem1⟩
    have hEq : dyn.head = dyn0.head := cell64_agree_b hc1 hc0
    rw [hEq]; exact hpref0
  have hrelL : ListRel (LiveExprIn H) ptrs fvs :=
    listRel_of_getElem_b (by simp [fvs, hlen]) fun i hi => by
      simpa only [fvs, List.getElem_map] using hrel i hi
  have hndP : (pairs.map Prod.fst).Nodup := by
    have hEq : pairs.map Prod.fst = fids := by
      apply List.ext_getElem (by simp [pairs, hdl])
      intro i h1 h2; simp [pairs]
    rw [hEq]; exact hnd
  have hfind : ∀ (i : Nat) (hi : i < fids.length),
      pairs.reverse.find? (fun c => c.1 == fids[i]) =
        some (fids[i], ds[i]'(by simp [ds, hdl]; exact hi)) := by
    intro i hi
    have h0 := list_find?_of_nodup_rev_b pairs hndP i (by simp [pairs, hdl]; exact hi)
    have hpI : pairs[i]'(by simp [pairs, hdl]; exact hi) =
        (fids[i], ds[i]'(by simp [ds, hdl]; exact hi)) := by simp [pairs, ds]
    simpa [hpI] using h0
  have hvalFids : ∀ fid ∈ fids, ∃ e', vLCtxLookupFVar Δn.entries fid = some e' := by
    intro fid hfid
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfid
    cases hlu : vLCtxLookupFVar Δn.entries fids[i] with
    | none => exact absurd hlu (hper i hi).1
    | some e' => exact ⟨e', rfl⟩
  have hliveDecl : ∀ (i : Nat) (hi : i < decls.length),
      ∃ p dp idxp fidp unp bi,
        LiveExprIn H p decls[i].2.1 ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp (fids[i]'(by omega)) := by
    have haux : ∀ (ch : List (LkName × LkBindingDecl)) (hd : BitVec 64),
        LkChainPrefixH H hd ch → ∀ x ∈ ch, match x.2 with
          | .cdecl _ ty _ => ∃ p dp idxp fidp unp bi,
              LiveExprIn H p ty ∧
              LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
              LiveNameIn H fidp x.1
          | .ldecl _ ty _ => ∃ p, LiveExprIn H p ty := by
      intro ch; induction ch with
      | nil => intro _ _ _ hx; cases hx
      | cons a rest ih =>
        intro hd ⟨dp, np, idxp, fidp, unp, typ, _, hfid, hdB, hr⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rcases x with ⟨xf, xd⟩; cases xd with
          | cdecl _ _ bi =>
            exact ⟨typ, dp, idxp, fidp, unp, bi.toU8.toNat.toUInt8, hdB.2.2, hdB.1, hfid⟩
          | ldecl _ _ _ => rcases hdB with ⟨_, _, _, hty, _⟩; exact ⟨typ, hty⟩
        · exact ih np hr x hx'
    intro i hi
    have hmemP : (fids[i]'(by omega), LkBindingDecl.cdecl decls[i].1 decls[i].2.1 decls[i].2.2) ∈
        pairs.reverse := by
      apply List.mem_reverse.mpr
      exact List.mem_iff_getElem.mpr ⟨i, by simp [pairs, hdl]; omega, by simp [pairs]⟩
    exact haux pairs.reverse dyn0.head hpref0 _ hmemP
  have hdomD : ∀ (i : Nat) (hi : i < ds.length),
      match ds[i] with | .cdecl _ ty _ => Dom ty | .ldecl _ ty val => Dom ty ∧ Dom val := by
    intro i hi
    have hiD : i < decls.length := by simpa [ds] using hi
    have hget : ds[i]'hi = LkBindingDecl.cdecl decls[i].1 decls[i].2.1 decls[i].2.2 := by
      simp [ds]
    rw [hget]
    obtain ⟨p, dp, idxp, fidp, unp, bi, hp, hcd, hfid⟩ := hliveDecl i hiD
    exact hdomAll p _ hp ⟨dp, idxp, fidp, unp, bi, fids[i]'(by omega),
      List.getElem_mem (by omega), hcd, hfid⟩
  refine sfa_mkLambda_ok hc hm hhead harr hnum0 hnum.symm hlen (by simp [ds, hdl]) hfit hrelL
    hfvReach hvalFids hfind hr hdomR hdomD fun lam H' m' hle hm' hres => ?_
  refine hQ lam H' m' hle hm' fun hne => ?_
  have hlive := hres hne
  simp only [ne_eq, not_true_eq_false, decide_false] at hlive
  let lamE := lkLctxMkBindingFold true false fvs ds (rE.abstractPure 0 fvs)
  -- Reverse induction from `j = fids.length` down to `0` (`rem = fids.length - j`):
  have hstep : ∀ (rem : Nat) (hrem : rem ≤ fids.length),
      let k := fids.length - rem
      let eK := lkLctxMkBindingFold true false fvs (ds.drop k) (rE.abstractPure 0 fvs)
      TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (bs.take k) ++ Δ.entries⟩ eK
        (VExpr.lams (doms.drop k) r') ∧
      eK.structLooseBVarRange ≤ k ∧
      ((∀ p e, LiveExprIn H p e → lkExprNoProj e) → lkExprNoProj eK) := by
    intro rem; induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hdsNil : ds.drop fids.length = [] := List.drop_eq_nil_iff.mpr (by simp [ds, hdl])
      have hdomNil : doms.drop fids.length = [] := List.drop_eq_nil_iff.mpr (by omega)
      have hbsAll : bs.take fids.length = bs := List.take_of_length_le (by simp [bs, hfl])
      have hfvsEq : bs.map (fun p => LkExpr.fvar p.1) = fvs := by
        apply List.ext_getElem (by simp [bs, fvs, hfl])
        intro i h1 h2; simp [bs, fvs]
      have hndB : (bs.map Prod.fst).Nodup := by
        have hEq : bs.map Prod.fst = fids := by
          apply List.ext_getElem (by simp [bs, hfl])
          intro i h1 h2; simp [bs]
        rw [hEq]; exact hnd
      have htr0 : TrExprS env lkenv lps ⟨vLCtxOfBinders bs ++ Δ.entries⟩ rE r' := by
        cases Δn; simp only at hΔn; rw [hΔn] at htr; exact htr
      refine ⟨?_, ?_, fun hnp => ?_⟩
      · rw [hdsNil, hdomNil, hbsAll, lkLctxMkBindingFold, VExpr.lams, List.foldr_nil, ← hfvsEq]
        exact trExprS_abstract_fvars hndB hlc htr0
      · rw [hdsNil, lkLctxMkBindingFold]
        have := lkExpr_abstractPure_bvr_zero_b (fvs := fvs) hlc
        simpa [fvs] using this
      · rw [hdsNil, lkLctxMkBindingFold]
        exact lkExprNoProj_abstractPure_b (hnp r rE hr)
    | succ rem' ih =>
      intro hremLe
      have hrem'Le : rem' ≤ fids.length := by omega
      obtain ⟨htrNext, hbvrNext, hnpNext⟩ := ih hrem'Le
      let k := fids.length - (rem' + 1)
      have hk1 : fids.length - rem' = k + 1 := by omega
      have hkLt : k < fids.length := by omega
      have hdsCons : ds.drop k =
          LkBindingDecl.cdecl (decls[k]'(by omega)).1 (decls[k]'(by omega)).2.1
            (decls[k]'(by omega)).2.2 :: ds.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [ds, hdl]; exact hkLt)]; simp [ds]
      have hdomCons : doms.drop k = doms[k]'(by omega) :: doms.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hidxEq : fvs.length - ((ds.drop (k + 1)).length + 1) = k := by
        simp [fvs, ds, hdl]; omega
      have heKEq : lkLctxMkBindingFold true false fvs (ds.drop k) (rE.abstractPure 0 fvs) =
          .lam (decls[k]'(by omega)).1
            ((decls[k]'(by omega)).2.1.abstractPure 0 (fvs.take k))
            (lkLctxMkBindingFold true false fvs (ds.drop (k + 1)) (rE.abstractPure 0 fvs))
            (decls[k]'(by omega)).2.2 := by
        rw [hdsCons, lkLctxMkBindingFold, hidxEq]; rfl
      have htakeSucc : bs.take (k + 1) =
          bs.take k ++ [(fids[k], VLocalDecl.vlam (doms[k]'(by omega)))] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [bs, hfl]; omega)]
        simp [bs]
      have hanonCons : vLCtxAnonOfBinders (bs.take (k + 1)) ++ Δ.entries =
          (none, VLocalDecl.vlam (doms[k]'(by omega))) ::
            (vLCtxAnonOfBinders (bs.take k) ++ Δ.entries) := by
        rw [htakeSucc, vLCtxAnonOfBinders, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.cons_append]; rfl
      have hndTk : ((bs.take k).map Prod.fst).Nodup := by
        have hEq : (bs.take k).map Prod.fst = fids.take k := by
          apply List.ext_getElem (by simp [bs, hfl])
          intro i h1 h2; simp [bs]
        rw [hEq]; exact hnd.sublist (List.take_sublist k fids)
      have hfvsTk : (bs.take k).map (fun p => LkExpr.fvar p.1) = fvs.take k := by
        apply List.ext_getElem (by simp [bs, fvs, hfl])
        intro i h1 h2; simp [bs, fvs]
      obtain ⟨_, hlcK, htrK⟩ := hper k hkLt
      have htrDom : TrExprS env lkenv lps ⟨vLCtxAnonOfBinders (bs.take k) ++ Δ.entries⟩
          ((decls[k]'(by omega)).2.1.abstractPure 0 (fvs.take k)) (doms[k]'(by omega)) := by
        rw [← hfvsTk]; exact trExprS_abstract_fvars hndTk hlcK htrK
      have htrBody : TrExprS env lkenv lps
          (VLCtx.pushLam ⟨vLCtxAnonOfBinders (bs.take k) ++ Δ.entries⟩ none (doms[k]'(by omega)))
          (lkLctxMkBindingFold true false fvs (ds.drop (k + 1)) (rE.abstractPure 0 fvs))
          (VExpr.lams (doms.drop (k + 1)) r') := by
        rw [VLCtx.pushLam, ← hanonCons, ← hk1]; exact htrNext
      refine ⟨?_, ?_, fun hnp => ?_⟩
      · rw [heKEq, hdomCons, VExpr.lams, List.foldr_cons]
        exact .lam htrDom htrBody
      · rw [heKEq, LkExpr.structLooseBVarRange]
        have h1 := lkExpr_abstractPure_bvr_zero_b (fvs := fvs.take k) hlcK
        have h1' : ((decls[k]'(by omega)).2.1.abstractPure 0 (fvs.take k)).structLooseBVarRange ≤
            k := by have hlenTk : (fvs.take k).length = k := by simp [fvs]; omega
                    omega
        rw [hk1] at hbvrNext
        exact Nat.max_le.mpr ⟨h1', by omega⟩
      · rw [heKEq]
        obtain ⟨pK, _, _, _, _, _, hpK, _, _⟩ := hliveDecl k (by omega)
        exact ⟨lkExprNoProj_abstractPure_b (hnp pK _ hpK), by rw [← hk1]; exact hnpNext hnp⟩
  obtain ⟨htr0, hbvr0, hnp0⟩ := hstep fids.length (Nat.le_refl _)
  simp only [Nat.sub_self, List.drop_zero, List.take_zero, vLCtxAnonOfBinders, List.reverse_nil,
    List.map_nil, List.nil_append] at htr0 hbvr0 hnp0
  have hlcLam : lkExprLC lamE := Nat.eq_zero_of_le_zero hbvr0
  refine ⟨lamE, hlive, hlcLam, by cases Δ; exact htr0, fun hnp => ?_⟩
  exact ⟨lamE, hlive, hlcLam, trExprCohSub_of_noProj (hnp0 hnp), by cases Δ; exact htr0⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkBindingDecl
#assert_std3 lkLctxMkBindingFold
#assert_std3 lkLctxMkBindingFold_eq_mkPiLamPure
#assert_std3 lkLctxMkBindingFold_eq_mkPiLetPure
#assert_std3 LkExprBindFastOk
#assert_std3 lkExprBindFastOk_sort
#assert_std3 lkExprBindFastOk_lam
#assert_std3 lkExprBindFastOk_forallE
#assert_std3 lkExprBindFastOk_letE
#assert_std3 lkExpr_abstractPure_eq_of_noFVar
#assert_std3 lkExpr_hasLooseBVar_false_of_bvr_le
#assert_std3 lkExpr_lowerLooseBVarsPure_eq_of_bvr_le
#assert_std3 sfAlgReach
#assert_std3 sfAlgReach_of_rcReach
#assert_std3 sfAlgReach_head
#assert_std3 sfAlgReach_mono_add1
#assert_std3 sfAlgReach_trans_leOn
#assert_std3 sfRcReach_trans_leOn
#assert_std3 sfaSt_dec_head_spec
#assert_std3 LkAlgExprBindCallees
#assert_std3 lkAlgExprBindCallees_fast
#assert_std3 LkChainPrefixH
#assert_std3 lkChainPrefixH_mono_on
#assert_std3 lkChainPrefixH_lookup_eq
#assert_std3 lkChainPrefixH_of_liveLamBindersIn
#assert_std3 lkChainPrefixH_of_liveLetBindersIn
#assert_std3 lkChainPrefixH_of_vLCtxPushFVars
#assert_std3 sfa_mkBinding_ok
#assert_std3 sfa_mkPi_ok
#assert_std3 sfa_mkPi_wp
#assert_std3 sfa_mkPiLam_ok
#assert_std3 sfa_mkPiLet_ok
#assert_std3 sfa_mkLambda_ok
#assert_std3 sfa_mkLambda_wp
#assert_std3 sfa_lctxMkLambda_defEq_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
