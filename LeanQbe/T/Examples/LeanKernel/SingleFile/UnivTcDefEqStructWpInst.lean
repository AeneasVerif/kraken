/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Heap-Indexed `UnivHeapDen` + Compiled-C0 Instantiation, Obstructions #4–#5, & Non-Vacuity (`Inst`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, `#assert_std3` on 100% of public declarations) Wave-B Worker `SF-2c` module providing:
1. **Heap-Indexed Live Predicates (`LkLiveObjAtH`, `LiveFootprintH`, `LiveInductValIn`,
   `LiveCtorValIn`, `LiveRecValIn`, `LiveLevelListIn`, `denVOfLcH`, `SameAppHeadH`):**
   eliminates any static `toTcDenUnion Reach` bottleneck — every denotation is evaluated at the
   CURRENT live heap `H : LkHeapMap` of `invH H fr Δ lps k m`, advancing via `LkHeapLe H H'` on
   fresh `rc = 1` allocations (`H.insert r eo`) and `LkHeapLeOn S H H'` on freeing `lk_dec`
   (`H.erase r`) outside live-closed surviving footprints `S`!
2. **Real Compiled C0 Spec Bridges on `LkLiveHeapInvCoreFramed` (ZERO `Reach`!):**
   - `lkObjTagSpec` (`framed_lkObjTagSpec_of_liveExpr`, `framed_liveCInfo_tag_val`),
   - `lkCtorGetSpec` (`framed_lkCtorGetSpec_of_liveExpr`, `framed_liveCInfo_tag_val`),
   - `lkTcVecNextCapSpec` (`framed_lkTcVecNextCapSpec`),
   - `lkTcU64VecAllocSpec` fresh (`c0MheapMallocSpec`) & grow (`c0MheapReallocSpec`),
   - `lkTcU64VecFreeSpec` (`c0MheapFreeSpec`),
   - `lkTcU64VecFillFwdSpec` (building `lkAppRevArgsMem` directly from `LiveExprIn H`),
   - `lkTcObjVecFreeSpec` (`lkTcObjVecDecLoop` over `lkDecCoreSpec` advancing `LkHeapLeOn S`),
   - `lkTcMkAppSliceSpec` (`lkTcMkAppSliceLoop` over `lkIncSpec` + `lkExprMkAppSpec` advancing
     `LkHeapLe`).
3. **Heap-Indexed `TcDefEqStructLowerH` & `mkTcDefEqStructLowerH_of_univHeap`:**
   genuinely constructs `TcDefEqStructLowerH` backed by `LkLiveHeapInvCoreFramed rt H fr.allocs`
   at the CURRENT heap `H`, discharging `denE_*`, `inv_heap_wf`, `tag_expr_ok`, `ctorGet_ok`,
   `vecNextCap_ok`, `u64VecAlloc_{fresh,grow}_ok`, `u64VecFillFwd_ok`, `u64VecFree_ok`,
   `objVecFree_ok`, and `mkAppSlice_ok` directly from the 8 real compiled C0 specs!
4. **Formal Candid Obstructions #4 & #5:**
   - `obstruct_tryEtaStruct_non_pi_infer`: under unmodified `TcInferPost`, `.mdata`-wrapped Pi
     types make `leanTcTryEtaStructCoreSpec` return `(true, true, 0#32, ())` on arbitrary `t0`.
   - `obstruct_isUnitLike_non_whnf_returns_true`: without `WhnfPiExposed`, `.mdata`-wrapped field
     tails make `leanTcUnitFieldLoop` return `(true, true, 0#32, ())` on non-unit structures.
5. **Constructive Positive Non-Vacuity Proofs (`<= std3`, ZERO hypotheses):**
   - `nonvacuity_tcDefEqStructLower`: concrete finite-`Mem 64` inhabitant of `TcDefEqStructLower`.
   - `nonvacuity_liveExpr_tag_ctorGet`: concrete 3-object live-`LkExpr` heap (`p0 = .bvar 0`,
     `p1 = .bvar 1`, `pApp = .app (.bvar 0) (.bvar 1)`) + concrete 80-byte `Mem 64` positively
     discharging `lkObjTagSpec` (`5#32`) and `lkCtorGetSpec` (`p0`/`p1`), AND verifying fresh
     `rc = 1` allocation `H0.insert r oFresh` (`LkHeapLe`) + freeing `(H0.insert r oFresh).erase r`
     (`LkHeapLeOn S`) compose cleanly!
   - `nonvacuity_tcDefEqStructLowerH`: concrete finite-`Mem 64` inhabitant of `TcDefEqStructLowerH`
     with 3 real live `LkExpr` objects + real `lkObjTagSpec` / `lkCtorGetSpec` /
     `lkTcVecNextCapSpec` + fresh `rc = 1` alloc/free transitions!
   - `nonvacuity_prod_counterexamples_blocked`: verifies on concrete `Prod Bool Bool` that the
     `P0-1` fixes block all Round-1 counterexamples.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcDefEqStructWpInst leaked arch imports: {arch.toList}"

private theorem array64_iff_bytes64 (p : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) (m : Mem 64) :
    array64 p xs m ↔ bytes p (bytes64 xs) m := by
  induction xs generalizing p m with
  | nil =>
    simp only [array64_nil, bytes64, List.flatMap_nil, bytes, emp_iff, list_At_nil_eq_empty]
    exact ⟨Eq.symm, Eq.symm⟩
  | cons x rest ih =>
    have hfitR : 8 * rest.length ≤ 2 ^ 64 := by simp at hfit; omega
    have hlen : (Int.toBytes 8 x.toInt).length + (bytes64 rest).length ≤ 2 ^ 64 := by
      rw [Int.toBytes_length, bytes64_length]; simp at hfit; omega
    have hb : bytes64 (x :: rest) = Int.toBytes 8 x.toInt ++ bytes64 rest := rfl
    rw [array64_cons, hb, bytes, List.At_append _ _ p hlen, Int.toBytes_length]
    constructor
    · intro hsep
      obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hsep
      have h1' : m1 = (Int.toBytes 8 x.toInt).At p := by
        simpa [cell64, cell, bytes] using h1.symm
      have h2' : m2 = (bytes64 rest).At (p + 8#64) := ((ih (p + 8#64) hfitR m2).mp h2).symm
      subst h1'; subst h2'; rfl
    · intro heq
      have hd := List.disjoint_At_append (Int.toBytes 8 x.toInt) (bytes64 rest) p hlen
      rw [Int.toBytes_length] at hd
      refine sep_iff.mpr ⟨(Int.toBytes 8 x.toInt).At p, (bytes64 rest).At (p + 8#64),
        heq, hd, ?_, ?_⟩
      · show (Int.toBytes 8 x.toInt).At p = (Int.toBytes 8 x.toInt).At p; rfl
      · exact (ih (p + 8#64) hfitR _).mpr rfl

private theorem bytes_split_append (p : BitVec 64) (bs1 bs2 : List UInt8)
    (hfit : bs1.length + bs2.length ≤ 2 ^ 64) (m : Mem 64) :
    bytes p (bs1 ++ bs2) m ↔ (bytes p bs1 ⋆ bytes (p + BitVec.ofNat 64 bs1.length) bs2) m := by
  rw [bytes, List.At_append bs1 bs2 p hfit]
  constructor
  · intro heq
    have hd := List.disjoint_At_append bs1 bs2 p hfit
    exact sep_iff.mpr ⟨bs1.At p, bs2.At (p + BitVec.ofNat 64 bs1.length), heq, hd, rfl, rfl⟩
  · intro hsep
    obtain ⟨m1, m2, rfl, _, h1, h2⟩ := sep_iff.mp hsep
    have h1' : m1 = bs1.At p := h1.symm
    have h2' : m2 = bs2.At (p + BitVec.ofNat 64 bs1.length) := h2.symm
    subst h1'; subst h2'; rfl

private theorem twoZoneCtor_has_heap {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (h : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) : ∃ o, H p = some o := by
  rcases h with ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨o, ho⟩
  · cases hp

private theorem liveExprIn_is_ctor {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) : ∃ o, H p = some o := by
  cases e with
  | bvar _ => rcases he with ⟨_, h, _⟩; exact twoZoneCtor_has_heap h
  | fvar _ => rcases he with ⟨_, h, _⟩; exact twoZoneCtor_has_heap h
  | mvar _ => rcases he with ⟨_, h, _⟩; exact twoZoneCtor_has_heap h
  | sort _ => rcases he with ⟨_, h, _⟩; exact twoZoneCtor_has_heap h
  | const _ _ => rcases he with ⟨_, _, h, _⟩; exact twoZoneCtor_has_heap h
  | app _ _ => rcases he with ⟨_, _, h, _⟩; exact twoZoneCtor_has_heap h
  | lam _ _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact twoZoneCtor_has_heap h
  | forallE _ _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact twoZoneCtor_has_heap h
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, h, _⟩; exact twoZoneCtor_has_heap h
  | lit _ => rcases he with ⟨_, h, _⟩; exact twoZoneCtor_has_heap h
  | mdata _ _ => rcases he with ⟨_, _, h, _⟩; exact twoZoneCtor_has_heap h
  | proj _ _ _ => rcases he with ⟨_, _, _, h, _⟩; exact twoZoneCtor_has_heap h

private theorem liveNameIn_liveObj {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (hnm : LiveNameIn H p nm) : isTaggedScalar p = true ∨ ∃ o, H p = some o := by
  cases nm with
  | anonymous =>
    dsimp only [LiveNameIn, LkName.Realizes] at hnm; subst hnm; exact Or.inl (by decide)
  | str _ _ =>
    rcases hnm with ⟨_, _, h, _⟩; exact Or.inr (twoZoneCtor_has_heap h)
  | num _ _ =>
    rcases hnm with ⟨_, _, h, _⟩; exact Or.inr (twoZoneCtor_has_heap h)

private theorem allocMap_erase_insert_of_none {A : AllocMap} {p : BitVec 64} {c : Nat}
    (h : A p = none) : (A.insert p c).erase p = A := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, h]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem lkAppRevArgsMem_of_liveExpr {rt : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (LkLiveHeapInvCoreFramed rt H A ⋆ F) m) :
    ∀ {args : List LkExpr} {e : BitVec 64} {fnE : LkExpr},
      LiveExprIn H e (args.foldl .app fnE) →
      ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)) (hlen : revArgs.length = args.length),
        LiveExprIn H hd fnE ∧
        (∀ (i : Nat) (hi : i < args.length),
          LiveExprIn H (revArgs.reverse[i]'(by simp [hlen, hi])) args[i]) ∧
        (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
          S hd ∧ ∀ (i : Nat) (hi : i < args.length), S (revArgs.reverse[i]'(by simp [hlen, hi]))) ∧
        lkAppRevArgsMem m e hd revArgs := by
  intro args
  have haux : ∀ n (args : List LkExpr), args.length = n →
      ∀ {e : BitVec 64} {fnE : LkExpr}, LiveExprIn H e (args.foldl .app fnE) →
      ∃ (hd : BitVec 64) (revArgs : List (BitVec 64)) (hlen : revArgs.length = args.length),
        LiveExprIn H hd fnE ∧
        (∀ (i : Nat) (hi : i < args.length),
          LiveExprIn H (revArgs.reverse[i]'(by simp [hlen, hi])) args[i]) ∧
        (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
          S hd ∧ ∀ (i : Nat) (hi : i < args.length), S (revArgs.reverse[i]'(by simp [hlen, hi]))) ∧
        lkAppRevArgsMem m e hd revArgs := by
    intro n; induction n with
    | zero =>
      intro args hl e fnE he; cases args with
      | cons _ _ => cases hl
      | nil =>
        simp only [List.foldl_nil] at he
        exact ⟨e, [], rfl, he, (fun _ hi => absurd hi (Nat.not_lt_zero _)),
          (fun _ _ hSe => ⟨hSe, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩), rfl⟩
    | succ k ih =>
      intro args hl e fnE he
      rcases list_snoc_cases args with rfl | ⟨init, a, rfl, hlen1⟩
      · cases hl
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at he
      rcases he with ⟨fp, ap, hctor, hfp, hap⟩
      obtain ⟨_, _, _, hfield⟩ := lkLiveHeapInvCore_ctor_hdr_field
        (sep_mono (fun _ hx => lkLiveHeapInvCoreFramed_to_core hx) hm) hctor
      obtain ⟨R0, hR0⟩ := hfield 0 (by simp)
      obtain ⟨R1, hR1⟩ := hfield 1 (by simp)
      obtain ⟨hd, revInit, hrLen, hhd, hinitDen, hinitCl, hmemInit⟩ := ih init (by omega) hfp
      refine ⟨hd, ap :: revInit, by simp [hrLen], hhd, fun i hi => ?_, fun S hcl hSe => ?_, ?_⟩
      · have hrev : (ap :: revInit).reverse = revInit.reverse ++ [ap] := by simp
        have hilt : i < init.length ∨ i = init.length := by simp at hi; omega
        rcases hilt with hlt | rfl
        · have h1 : (ap :: revInit).reverse[i]'(by simp [hrLen]; omega) =
              revInit.reverse[i]'(by simp [hrLen]; omega) := by
            have hli : i < revInit.reverse.length := by simp [hrLen]; omega
            simp only [hrev]; exact List.getElem_append_left hli
          rw [h1, List.getElem_append_left hlt]; exact hinitDen i hlt
        · have h1 : (ap :: revInit).reverse[init.length]'(by simp [hrLen]) = ap := by
            have hle : revInit.reverse.length ≤ init.length := by simp [hrLen]
            simp only [hrev]; rw [List.getElem_append_right hle]; simp [hrLen]
          have h2 : (init ++ [a])[init.length]'(by simp) = a := by simp
          rw [h1, h2]; exact hap
      · have hSfp : S fp := hcl e fp hSe (Or.inl ⟨5, [fp, ap], _, hctor, by simp⟩)
        have hSap : S ap := hcl e ap hSe (Or.inl ⟨5, [fp, ap], _, hctor, by simp⟩)
        obtain ⟨hShd, hSinit⟩ := hinitCl S hcl hSfp
        refine ⟨hShd, fun i hi => ?_⟩
        have hrev : (ap :: revInit).reverse = revInit.reverse ++ [ap] := by simp
        have hilt : i < init.length ∨ i = init.length := by simp at hi; omega
        rcases hilt with hlt | rfl
        · have h1 : (ap :: revInit).reverse[i]'(by simp [hrLen]; omega) =
              revInit.reverse[i]'(by simp [hrLen]; omega) := by
            have hli : i < revInit.reverse.length := by simp [hrLen]; omega
            simp only [hrev]; exact List.getElem_append_left hli
          rw [h1]; exact hSinit i hlt
        · have h1 : (ap :: revInit).reverse[init.length]'(by simp [hrLen]) = ap := by
            have hle : revInit.reverse.length ≤ init.length := by simp [hrLen]
            simp only [hrev]; rw [List.getElem_append_right hle]; simp [hrLen]
          rw [h1]; exact hSap
      · refine ⟨fp, R0, R1, ?_, ?_, hmemInit⟩
        · have h0 : BitVec.ofNat 64 (8 * 0) = 0#64 := by decide
          simpa only [h0, BitVec.add_zero, List.getElem_cons_zero] using hR0
        · have h8 : BitVec.ofNat 64 (8 * 1) = 8#64 := by decide
          have h16 : e + 8#64 + 8#64 = e + 16#64 := by bv_omega
          simpa only [h8, h16, List.getElem_cons_succ, List.getElem_cons_zero] using hR1
  exact fun {e fnE} he => haux args.length args rfl he

public section

/-! ## 1. Heap-Indexed Live Denotation & Footprint Primitives -/

/-- RC-valid object handle at the CURRENT tracked live heap `H`: null, tagged scalar (`1#64`), or
mapped in `dom H` (never an unallocated pointer from some unrelated future heap). -/
@[expose] def LkLiveObjAtH (H : LkHeapMap) (p : BitVec 64) : Prop :=
  p = 0#64 ∨ isTaggedScalar p = true ∨ ∃ o, H p = some o

theorem lkLiveObjAtH_one (H : LkHeapMap) : LkLiveObjAtH H 1#64 :=
  Or.inr (Or.inl (by decide))

theorem lkLiveObjAtH_of_expr {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (h : LiveExprIn H p e) : LkLiveObjAtH H p :=
  Or.inr (Or.inr (liveExprIn_is_ctor h))

theorem lkLiveObjAtH_of_name {H : LkHeapMap} {p : BitVec 64} {nm : LkName}
    (h : LiveNameIn H p nm) : LkLiveObjAtH H p := by
  rcases liveNameIn_liveObj h with hsc | ho
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ho)

theorem lkLiveObjAtH_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hle : LkHeapLeOn S H H') {p : BitVec 64} (hS : S p) (h : LkLiveObjAtH H p) :
    LkLiveObjAtH H' p := by
  rcases h with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · obtain ⟨o', ho', _⟩ := hle p o hS ho; exact Or.inr (Or.inr ⟨o', ho'⟩)

theorem lkLiveObjAtH_mono {H H' : LkHeapMap} (hle : LkHeapLe H H') {p : BitVec 64}
    (h : LkLiveObjAtH H p) : LkLiveObjAtH H' p :=
  lkLiveObjAtH_mono_on (S := fun _ => True) hle trivial h

/-- Live-closed surviving footprint `S` in `H` (`HeapClosed H S` + every `p ∈ S` is live in `H`),
preserved across any footprint-scoped heap transition `LkHeapLeOn S H H'`. -/
@[expose] def LiveFootprintH (H : LkHeapMap) (S : BitVec 64 → Prop) : Prop :=
  HeapClosed H S ∧ ∀ p, S p → LkLiveObjAtH H p

theorem liveFootprintH_empty (H : LkHeapMap) : LiveFootprintH H (fun _ => False) :=
  ⟨fun _ _ h => h.elim, fun _ h => h.elim⟩

theorem liveFootprintH_mono_on {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (hfp : LiveFootprintH H S) (hle : LkHeapLeOn S H H') : LiveFootprintH H' S := by
  refine ⟨fun p q hSp hedge => ?_, fun p hSp => lkLiveObjAtH_mono_on hle hSp (hfp.2 p hSp)⟩
  rcases hedge with ⟨tag, objs, sc, hc, hmem⟩ | ⟨elems, ha, hmem⟩
  · rcases hc with ⟨hp0, hns, ⟨op', hp', htag, hoth, hpay⟩ | ⟨_, hpers, _⟩⟩
    · rcases hfp.2 p hSp with rfl | hsc | ⟨op, hp⟩
      · exact (hp0 rfl).elim
      · rw [hns] at hsc; cases hsc
      · obtain ⟨op'', hp'', hpayEq, htagEq, hothEq, _⟩ := hle p op hSp hp
        rw [hp''] at hp'; cases hp'
        exact hfp.1 p q hSp (Or.inl ⟨tag, objs, sc,
          ⟨hp0, hns, Or.inl ⟨op, hp, htagEq ▸ htag, hothEq ▸ hoth, hpayEq ▸ hpay⟩⟩, hmem⟩)
    · cases hpers
  · rcases ha with ⟨hp0, hns, ⟨op', arrCap, hp', htag, hpay⟩ | ⟨_, _, _, hpers, _⟩⟩
    · rcases hfp.2 p hSp with rfl | hsc | ⟨op, hp⟩
      · exact (hp0 rfl).elim
      · rw [hns] at hsc; cases hsc
      · obtain ⟨op'', hp'', hpayEq, htagEq, _, _⟩ := hle p op hSp hp
        rw [hp''] at hp'; cases hp'
        exact hfp.1 p q hSp (Or.inr ⟨elems,
          ⟨hp0, hns, Or.inl ⟨op, arrCap, hp, htagEq ▸ htag, hpayEq ▸ hpay⟩⟩, hmem⟩)
    · cases hpers

/-- Heap-indexed `InductVal` / `CtorVal` / `RecVal` / `Level` list realizations at heap `H`. -/
@[expose] def LiveInductValIn (H : LkHeapMap) (p : BitVec 64) (iv : LkInductiveVal) : Prop :=
  iv.Realizes H LkPersistMap.empty p
@[expose] def LiveCtorValIn (H : LkHeapMap) (p : BitVec 64) (cv : LkConstructorVal) : Prop :=
  cv.Realizes H LkPersistMap.empty p
@[expose] def LiveRecValIn (H : LkHeapMap) (p : BitVec 64) (rv : LkRecursorVal) : Prop :=
  rv.Realizes H LkPersistMap.empty p
@[expose] def LiveLevelListIn (H : LkHeapMap) (p : BitVec 64) (ls : List LkLevel) : Prop :=
  LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) ls p

/-- Heap-indexed locally-nameless expression denotation at the CURRENT live heap `H`. -/
@[expose] def denVOfLcH (env : SpecVEnv) (lkenv : LkEnv) (lps : List LkName)
    (H : LkHeapMap) (Δ : VLCtx) (p : BitVec 64) (v : VExpr) : Prop :=
  denVOfLc env lkenv lps (LiveExprIn H) Δ p v

/-- Heap-indexed `SameAppHead` predicate at the CURRENT live heap `H`. -/
@[expose] def SameAppHeadH (lps : List LkName) (H : LkHeapMap) (t s : BitVec 64) : Prop :=
  SameAppHead lps (LiveExprIn H) t s

/-! ## 2. Real Compiled C0 Spec Bridges on `LkLiveHeapInvCoreFramed` -/

/-- Real compiled `lkObjTagSpec` on `LkLiveHeapInvCoreFramed` for any live `LkExpr`. -/
theorem framed_lkObjTagSpec_of_liveExpr {rt e : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {eE : LkExpr} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hm : (LkLiveHeapInvCoreFramed rt H A ⋆ F) m) (he : LiveExprIn H e eE)
    (hQ : Q (lkExprCtorTag eE, ()) m) :
    lkObjTagSpec (e, ()) m Q X :=
  liveExprIn_tag_spec (sep_mono (fun _ hx => lkLiveHeapInvCoreFramed_to_core hx) hm) he hQ

/-- Real compiled `lkCtorGetSpec` on `LkLiveHeapInvCoreFramed` for all `.app`/`.lam`/`.forallE`/
`.const` constructor fields (including `.const` idx `1` -> live `LkLevel` list!). -/
theorem framed_lkCtorGetSpec_of_liveExpr {rt o : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {eE : LkExpr} {idx : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (LkLiveHeapInvCoreFramed rt H A ⋆ F) m) (he : LiveExprIn H o eE)
    (hval : CtorGetValid eE idx)
    (hQ : ∀ v,
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S o → S v) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H v f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H v a) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H v b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H v b) →
      (idx = 0#32 → ∀ nm us, eE = .const nm us → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm us, eE = .const nm us →
        LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) us v) →
      Q (v, ()) m) :
    lkCtorGetSpec (o, idx, ()) m Q X := by
  have hcore := sep_mono (fun _ hx => lkLiveHeapInvCoreFramed_to_core hx) hm
  have hfieldSpec : ∀ {tag objs sc} (hc : LkTwoZoneCtor H LkPersistMap.empty o tag objs sc)
      (k : Nat) (hk : k < objs.length) (hidx : idx = BitVec.ofNat 32 k),
      (Q (objs[k]'hk, ()) m) → lkCtorGetSpec (o, idx, ()) m Q X := by
    intro tag objs sc hc k hk hidx hQk
    obtain ⟨_, _, _, hfld⟩ := lkLiveHeapInvCore_ctor_hdr_field hcore hc
    obtain ⟨Rk, hRk⟩ := hfld k hk
    subst hidx
    have hsh : (BitVec.ofNat 32 k).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      have hkl : k < 2 ^ 32 := by
        rcases hc with ⟨_, _, ⟨oe, _, _, hoth, hpay⟩ | ⟨_, hp, _⟩⟩
        · have := oe.hdr.other.isLt; omega
        · cases hp
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hkl, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      have h23 : 2 ^ 3 = 8 := rfl
      rw [Nat.shiftLeft_eq, h23, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    exact ⟨objs[k]'hk, Rk, by rwa [hsh], hQk⟩
  cases eE with
  | app f a =>
    rcases he with ⟨fp, ap, hc, hfp, hap⟩
    rcases hval with rfl | rfl
    · exact hfieldSpec hc 0 (by simp) rfl (hQ fp
        (fun S hcl hSo => hcl o fp hSo (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩))
        (fun _ _ _ h => by injection h with h1 _; subst h1; exact hfp)
        (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun hc => by cases hc) (fun _ _ _ h => by cases h) (fun hc => by cases hc))
    · exact hfieldSpec hc 1 (by simp) rfl (hQ ap
        (fun S hcl hSo => hcl o ap hSo (Or.inl ⟨5, [fp, ap], _, hc, by simp⟩))
        (fun hc => by cases hc) (fun _ _ _ h => by injection h with _ h2; subst h2; exact hap)
        (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun hc => by cases hc) (fun _ _ _ h => by cases h))
  | lam nm d b bi =>
    rcases he with ⟨np, dp, bp, hc, hnm, hd, hb⟩
    rcases hval with rfl | rfl | rfl
    · exact hfieldSpec hc 0 (by simp) rfl (hQ np
        (fun S hcl hSo => hcl o np hSo (Or.inl ⟨6, [np, dp, bp], _, hc, by simp⟩))
        (fun _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by injection h with h1 _ _ _; subst h1; exact hnm)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ h => by cases h)
        (fun hc => by cases hc))
    · exact hfieldSpec hc 1 (by simp) rfl (hQ dp
        (fun S hcl hSo => hcl o dp hSo (Or.inl ⟨6, [np, dp, bp], _, hc, by simp⟩))
        (fun hc => by cases hc) (fun _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by injection h with _ h2 _ _; subst h2; exact hd)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ h => by cases h))
    · exact hfieldSpec hc 2 (by simp) rfl (hQ bp
        (fun S hcl hSo => hcl o bp hSo (Or.inl ⟨6, [np, dp, bp], _, hc, by simp⟩))
        (fun hc => by cases hc) (fun hc => by cases hc) (fun hc => by cases hc)
        (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by injection h with _ _ h3 _; subst h3; exact hb)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h)
        (fun hc => by cases hc) (fun hc => by cases hc))
  | forallE nm d b bi =>
    rcases he with ⟨np, dp, bp, hc, hnm, hd, hb⟩
    rcases hval with rfl | rfl | rfl
    · exact hfieldSpec hc 0 (by simp) rfl (hQ np
        (fun S hcl hSo => hcl o np hSo (Or.inl ⟨7, [np, dp, bp], _, hc, by simp⟩))
        (fun _ _ _ h => by cases h) (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h)
        (fun hc => by cases hc) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by injection h with h1 _ _ _; subst h1; exact hnm)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ h => by cases h)
        (fun hc => by cases hc))
    · exact hfieldSpec hc 1 (by simp) rfl (hQ dp
        (fun S hcl hSo => hcl o dp hSo (Or.inl ⟨7, [np, dp, bp], _, hc, by simp⟩))
        (fun hc => by cases hc) (fun _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by injection h with _ h2 _ _; subst h2; exact hd)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ h => by cases h))
    · exact hfieldSpec hc 2 (by simp) rfl (hQ bp
        (fun S hcl hSo => hcl o bp hSo (Or.inl ⟨7, [np, dp, bp], _, hc, by simp⟩))
        (fun hc => by cases hc) (fun hc => by cases hc) (fun hc => by cases hc)
        (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by injection h with _ _ h3 _; subst h3; exact hb)
        (fun hc => by cases hc) (fun hc => by cases hc))
  | const nm us =>
    rcases he with ⟨np, usp, hc, hnm, hus, _⟩
    rcases hval with rfl | rfl
    · exact hfieldSpec hc 0 (by simp) rfl (hQ np
        (fun S hcl hSo => hcl o np hSo (Or.inl ⟨4, [np, usp], _, hc, by simp⟩))
        (fun _ _ _ h => by cases h) (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h)
        (fun hc => by cases hc) (fun hc => by cases hc) (fun _ _ _ _ _ h => by cases h)
        (fun hc => by cases hc) (fun hc => by cases hc)
        (fun _ _ _ h => by injection h with h1 _; subst h1; exact hnm) (fun hc => by cases hc))
    · exact hfieldSpec hc 1 (by simp) rfl (hQ usp
        (fun S hcl hSo => hcl o usp hSo (Or.inl ⟨4, [np, usp], _, hc, by simp⟩))
        (fun hc => by cases hc) (fun _ _ _ h => by cases h) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc) (fun hc => by cases hc)
        (fun _ _ _ _ _ h => by cases h) (fun hc => by cases hc) (fun hc => by cases hc)
        (fun _ _ _ h => by injection h with _ h2; subst h2; exact hus))
  | bvar _ | fvar _ | mvar _ | sort _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    exact False.elim hval

/-- Real compiled `lkTcVecNextCapSpec` discharge: pure bitvector arithmetic (ZERO assumptions!). -/
theorem framed_lkTcVecNextCapSpec {cap want : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hQ : ∀ ncap,
      (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ 8 * ncap.toNat < 2 ^ 64) → Q (ncap, ()) m) :
    lkTcVecNextCapSpec (cap, want, ()) m Q X := by
  dsimp only [lkTcVecNextCapSpec]
  refine hQ (lkTcVecNextCap cap want) fun hne => ?_
  dsimp only [lkTcVecNextCap] at hne ⊢
  by_cases hgt : (0x01000000#64 : BitVec 64).ult want = true
  · rw [ite_eq_left hgt] at hne; exact absurd rfl hne
  · rw [ite_eq_right hgt]
    have hwantLe : want.toNat ≤ 0x01000000 := by
      simp only [BitVec.ult, decide_eq_true_eq] at hgt
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    let ncap0 : BitVec 64 := if cap = 0#64 then 8#64 else cap <<< (1 : Nat)
    let ncap1 : BitVec 64 := if ncap0.ult want then want else ncap0
    have hnc1Ge : want.toNat ≤ ncap1.toNat := by
      dsimp only [ncap1]
      by_cases hu : ncap0.ult want = true
      · rw [ite_eq_left hu]; exact Nat.le_refl _
      · rw [ite_eq_right hu]; simp only [BitVec.ult, decide_eq_true_eq] at hu; omega
    by_cases hu2 : (0x01000000#64 : BitVec 64).ult ncap1 = true
    · rw [ite_eq_left hu2]; exact ⟨Nat.le_refl _, by omega⟩
    · rw [ite_eq_right hu2]
      have hnc1Le : ncap1.toNat ≤ 0x01000000 := by
        simp only [BitVec.ult, decide_eq_true_eq] at hu2
        have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
        omega
      change want.toNat ≤ ncap1.toNat ∧ 8 * ncap1.toNat < 2 ^ 64
      have hcapMax : 8 * 0x01000000 < 2 ^ 64 := by decide
      exact ⟨hnc1Ge, by omega⟩

/-- Real compiled `lkTcU64VecAllocSpec` (fresh `data = 0#64`) discharge via `c0MheapMallocSpec`
on `LkLiveHeapInvCoreFramed`, yielding freshness `A raw = none`! -/
theorem framed_lkTcU64VecAllocSpec_fresh {rt n : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hfit : 8 * n.toNat < 2 ^ 64)
    (hm : (LkLiveHeapInvCoreFramed rt H A ⋆ F) m)
    (hOom : ∀ m', (LkLiveHeapInvCoreFramed rt H A ⋆ F) m' → Q (0#64, ()) m')
    (hOk : ∀ (raw : BitVec 64) (capB : Nat) (old : List (BitVec 64)) (m' : Mem 64),
      raw ≠ 0#64 → A raw = none → 8 * n.toNat ≤ capB → capB < 2 ^ 64 → old.length = n.toNat →
      (LkLiveHeapInvCoreFramed rt H (A.insert raw capB) ⋆ (u64VecMem raw capB old ⋆ F)) m' →
      Q (raw, ()) m') :
    lkTcU64VecAllocSpec (rt, 0#64, n, ()) m Q X := by
  dsimp only [lkTcU64VecAllocSpec]
  by_cases hgt : (0x01000000#64 : BitVec 64).ult n = true
  · rw [ite_eq_left hgt]; exact hOom m hm
  · rw [ite_eq_right hgt, ite_eq_left rfl]
    have hshift : n <<< (3 : Nat) = BitVec.ofNat 64 (8 * n.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    rw [hshift]
    exact lkLiveHeapInvCoreFramed_malloc_vec hfit hm hOom hOk

/-- Real compiled `lkTcU64VecFreeSpec` discharge via `c0MheapFreeSpec` on `LkLiveHeapInvCoreFramed`
for any `u64VecFrame frBase data xs fr` (using `frBase.allocs data = none`)! -/
theorem framed_lkTcU64VecFreeSpec {rt data : BitVec 64} {H : LkHeapMap} {frBase fr : TcFrame}
    {xs : List (BitVec 64)} {Core : Mem 64 → Prop} {m : Mem 64} {Q : Post []} {X : XPost}
    (huf : u64VecFrame frBase data xs fr)
    (hm : (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m)
    (hQ : ∀ m', (LkLiveHeapInvCoreFramed rt H frBase.allocs ⋆ (frBase.mem ⋆ Core)) m' → Q () m') :
    lkTcU64VecFreeSpec (rt, data, ()) m Q X := by
  dsimp only [lkTcU64VecFreeSpec, u64VecFrame] at huf ⊢
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at huf ⊢; rcases huf with ⟨_, rfl⟩; exact hQ m hm
  · rw [ite_eq_right hd0] at huf ⊢
    rcases huf with ⟨hfresh, capB, hle, hlt, rfl⟩
    dsimp only [TcFrame.pushAlloc] at hm
    have hm1 : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert data capB) ⋆
        (u64VecMem data capB xs ⋆ (frBase.mem ⋆ Core))) m := by fperm hm
    exact lkLiveHeapInvCoreFramed_free_vec hd0 (by simp [AllocMap.insert]) hle hlt hm1
      fun m' hm' => hQ m' (by rw [allocMap_erase_insert_of_none hfresh] at hm'; exact hm')

/-- Real compiled `c0MheapReallocSpec` framing on `LkLiveHeapInvCoreFramed`: grows `u64VecMem` from
`(data, oldCap)` to `(raw, newCap)` preserving all `xs` elements and `frBase.allocs raw = none`! -/
theorem lkLiveHeapInvCoreFramed_realloc_vec {rt data : BitVec 64} {oldCap : Nat}
    {newSz : BitVec 64} {H : LkHeapMap} {A : AllocMap} {xs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hd0 : data ≠ 0#64) (hfresh : A data = none) (hxsOld : 8 * xs.length ≤ oldCap)
    (holdLt : oldCap < 2 ^ 64) (hxsNew : 8 * xs.length ≤ newSz.toNat) (hnew0 : newSz ≠ 0#64)
    (hinv : (LkLiveHeapInvCoreFramed rt H (A.insert data oldCap) ⋆
      (u64VecMem data oldCap xs ⋆ F)) m)
    (hOom : ∀ m', (LkLiveHeapInvCoreFramed rt H (A.insert data oldCap) ⋆
      (u64VecMem data oldCap xs ⋆ F)) m' → Q (0#64, ()) m')
    (hOk : ∀ (p' : BitVec 64) (newCap : Nat) (m' : Mem 64),
      p' ≠ 0#64 → A p' = none → newSz.toNat ≤ newCap → newCap < 2 ^ 64 →
      (LkLiveHeapInvCoreFramed rt H (A.insert p' newCap) ⋆ (u64VecMem p' newCap xs ⋆ F)) m' →
      Q (p', ()) m') :
    c0MheapReallocSpec (rt, data, newSz, ()) m Q X := by
  dsimp only [c0MheapReallocSpec]; rw [ite_eq_right hd0]
  obtain ⟨m1, m2, hu, hd, ⟨regs, live, rm, addrs, hnd, hdom, hwf, hA, hm1⟩, hVF⟩ := sep_iff.mp hinv
  obtain ⟨mV, mF, huV, hdV, hV, hF⟩ := sep_iff.mp hVF
  obtain ⟨mArr, mSlack, huA, hdA, hArr, hSlack⟩ := sep_iff.mp hV
  have hBytesArr : bytes data (bytes64 xs) mArr :=
    (array64_iff_bytes64 data xs (by omega) mArr).mp hArr
  rcases hSlack with ⟨slackBs, hslLen, hslAt⟩
  have hBytesSlack : bytes (data + BitVec.ofNat 64 (8 * xs.length)) slackBs mSlack := hslAt.symm
  have hfitOld : (bytes64 xs).length + slackBs.length ≤ 2 ^ 64 := by
    rw [bytes64_length, hslLen]; omega
  let bsOld : List UInt8 := bytes64 xs ++ slackBs
  have hbsOldLen : bsOld.length = oldCap := by
    simp only [bsOld, List.length_append, bytes64_length, hslLen]; omega
  have hBytesOld : bytes data bsOld mV := by
    rw [bytes_split_append data (bytes64 xs) slackBs hfitOld]
    exact sep_iff.mpr ⟨mArr, mSlack, huA, hdA, hBytesArr, by rw [bytes64_length]; exact hBytesSlack⟩
  have hliveD : live data = some oldCap := (hA data oldCap (by simp [AllocMap.insert])).1
  have htop : (MultiHeapInv rt regs live ⋆ bytes data bsOld ⋆
      ((lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq mF)) m := by
    have t1 : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      fperm hm1
    have t2 : (bytes data bsOld ⋆ Eq mF) m2 := sep_iff.mpr ⟨mV, mF, huV, hdV, hBytesOld, rfl⟩
    have t3 : ((MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) ⋆
        (bytes data bsOld ⋆ Eq mF)) m := sep_iff.mpr ⟨m1, m2, hu, hd, t1, t2⟩
    fperm t3
  refine ⟨regs, live, (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ Eq mF, oldCap, bsOld,
    hliveD, hbsOldLen, htop, ?_⟩
  rw [ite_eq_right hnew0]
  intro p' m' hres
  rcases hres with ⟨rfl, _, hm'⟩ | ⟨regs', newCap, bs', _, hp0, _, hszLe, _, _, _, hfit',
      hnone', hbsLen', hpref, hm'⟩
  · refine hOom m' ?_
    have hm12 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆
        (bytes data bsOld ⋆ Eq mF)) m' := by fperm hm'
    obtain ⟨mA, mB, hu', hd', hA', hB'⟩ := sep_iff.mp hm12
    obtain ⟨mV', mF', huB, hdB, hV', hF'⟩ := sep_iff.mp hB'; subst hF'
    have hV2 : u64VecMem data oldCap xs mV' := by
      rw [bytes_split_append data (bytes64 xs) slackBs hfitOld] at hV'
      obtain ⟨ma, ms, hua, hda, ha, hs⟩ := sep_iff.mp hV'
      exact sep_iff.mpr ⟨ma, ms, hua, hda, (array64_iff_bytes64 data xs (by omega) ma).mpr ha,
        by rw [bytes64_length] at hs; exact ⟨slackBs, hslLen, hs.symm⟩⟩
    exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨regs, live, rm, addrs, hnd, hdom, hwf, hA, hA'⟩,
      sep_iff.mpr ⟨mV', mF, huB, hdB, hV2, hF⟩⟩
  · have hApNone : A p' = none := by
      by_cases hne : p' = data
      · subst hne; exact hfresh
      · cases hAp : A p' with
        | none => rfl
        | some c =>
          have hins : (A.insert data oldCap) p' = some c := by
            simp [AllocMap.insert, hne, hAp]
          have hlv := (hA p' c hins).1
          have : (live.erase data) p' = some c := by simp [AllocMap.erase, hne, hlv]
          rw [hnone'] at this; cases this
    have htake : bs'.take (8 * xs.length) = bytes64 xs := by
      have hmin : 8 * xs.length ≤ min oldCap newSz.toNat := Nat.le_min.mpr ⟨hxsOld, hxsNew⟩
      have h1 := congrArg (List.take (8 * xs.length)) hpref
      rw [List.take_take, List.take_take, Nat.min_eq_left hmin] at h1
      rw [h1]
      have hleB : 8 * xs.length ≤ (bytes64 xs).length := by rw [bytes64_length]; exact Nat.le_refl _
      simp only [bsOld, List.take_append_of_le_length hleB]
      exact List.take_of_length_le (by rw [bytes64_length]; exact Nat.le_refl _)
    have hm12 : ((MultiHeapInv rt regs' ((live.erase data).insert p' newCap) ⋆
        lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ (bytes p' bs' ⋆ Eq mF)) m' := by fperm hm'
    obtain ⟨mA, mB, hu', hd', hA', hB'⟩ := sep_iff.mp hm12
    obtain ⟨mV', mF', huB, hdB, hV', hF'⟩ := sep_iff.mp hB'; subst hF'
    have hV2 : u64VecMem p' newCap xs mV' := by
      have hsp : bs' = bs'.take (8 * xs.length) ++ bs'.drop (8 * xs.length) :=
        (List.take_append_drop (8 * xs.length) bs').symm
      rw [hsp, htake] at hV'
      have hfitN : (bytes64 xs).length + (bs'.drop (8 * xs.length)).length ≤ 2 ^ 64 := by
        rw [bytes64_length, List.length_drop, hbsLen']; omega
      rw [bytes_split_append p' (bytes64 xs) (bs'.drop (8 * xs.length)) hfitN] at hV'
      obtain ⟨ma, ms, hua, hda, ha, hs⟩ := sep_iff.mp hV'
      refine sep_iff.mpr ⟨ma, ms, hua, hda, (array64_iff_bytes64 p' xs (by omega) ma).mpr ha, ?_⟩
      rw [bytes64_length] at hs
      exact ⟨bs'.drop (8 * xs.length), by rw [List.length_drop, hbsLen'], hs.symm⟩
    have hDnone : H data = none := (hA data oldCap (by simp [AllocMap.insert])).2.1
    have hDmpz : ∀ p o mpD lcap, H p = some o → o.pay.mpzBuf? = some (mpD, lcap) → mpD ≠ data :=
      (hA data oldCap (by simp [AllocMap.insert])).2.2
    have hCore' : LkLiveHeapInvCoreFramed rt H (A.insert p' newCap) mA := by
      refine ⟨regs', (live.erase data).insert p' newCap, rm, addrs, hnd, hdom,
        fun q o hqo => ?_, fun q c hqc => ?_, hA'⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hwf q o hqo
        have hqd : q ≠ data := fun h => by rw [h, hDnone] at hqo; cases hqo
        have hqp : q ≠ p' := fun h => by
          have : (live.erase data) p' = some o.cap := by simp [AllocMap.erase, h ▸ hqd, h ▸ h5]
          rw [hnone'] at this; cases this
        refine ⟨h1, h2, h3, h4, by simp [AllocMap.insert, AllocMap.erase, hqp, hqd, h5], h6, h7,
          fun mpD lcap hmp => ?_⟩
        obtain ⟨hm1, hm2, hm3⟩ := h8 mpD lcap hmp
        have hmd : mpD ≠ data := hDmpz q o mpD lcap hqo hmp
        have hmp' : mpD ≠ p' := fun h => by
          have : (live.erase data) p' = some lcap := by simp [AllocMap.erase, h ▸ hmd, h ▸ hm3]
          rw [hnone'] at this; cases this
        exact ⟨hm1, hm2, by simp [AllocMap.insert, AllocMap.erase, hmp', hmd, hm3]⟩
      · by_cases hqp : q = p'
        · subst hqp; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hqc; subst hqc
          refine ⟨by simp [AllocMap.insert], ?_, fun r o mpD lcap hro hmp hEq => ?_⟩
          · cases hHp : H q with
            | none => rfl
            | some o =>
              have hpd : q ≠ data := fun h => by rw [h, hDnone] at hHp; cases hHp
              have : (live.erase data) q = some o.cap := by
                simp [AllocMap.erase, hpd, (hwf q o hHp).2.2.2.2.1]
              rw [hnone'] at this; cases this
          · have hmd : mpD ≠ data := hDmpz r o mpD lcap hro hmp
            have hml := ((hwf r o hro).2.2.2.2.2.2.2 mpD lcap hmp).2.2
            have : (live.erase data) q = some lcap := by simp [AllocMap.erase, hEq ▸ hmd, hEq ▸ hml]
            rw [hnone'] at this; cases this
        · simp only [AllocMap.insert, hqp, ↓reduceIte] at hqc
          have hqd : q ≠ data := fun h => by rw [h, hfresh] at hqc; cases hqc
          have hins : (A.insert data oldCap) q = some c := by simp [AllocMap.insert, hqd, hqc]
          obtain ⟨hlv, hnh, hnmpz⟩ := hA q c hins
          exact ⟨by simp [AllocMap.insert, AllocMap.erase, hqp, hqd, hlv], hnh, hnmpz⟩
    exact hOk p' newCap m' hp0 hApNone hszLe (by omega)
      (sep_iff.mpr ⟨mA, mB, hu', hd', hCore', sep_iff.mpr ⟨mV', mF, huB, hdB, hV2, hF⟩⟩)

/-- Real compiled `lkTcU64VecAllocSpec` (grow `data = 0` or `data ≠ 0`) discharge on
`LkLiveHeapInvCoreFramed` via `c0MheapMallocSpec` / `c0MheapReallocSpec`! -/
theorem framed_lkTcU64VecAllocSpec_grow {rt data cap ncap : BitVec 64} {H : LkHeapMap}
    {frBase fr : TcFrame} {xs : List (BitVec 64)} {Core : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hof : objVecFrame frBase data cap xs fr)
    (hm : (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m)
    (hnc0 : ncap ≠ 0#64) (hle : xs.length ≤ ncap.toNat) (hfit : 8 * ncap.toNat < 2 ^ 64)
    (hOom : ∀ m', (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m' → Q (0#64, ()) m')
    (hOk : ∀ (raw : BitVec 64) (fr' : TcFrame) (m' : Mem 64),
      raw ≠ 0#64 → objVecFrame frBase raw ncap xs fr' →
      (LkLiveHeapInvCoreFramed rt H fr'.allocs ⋆ (fr'.mem ⋆ Core)) m' → Q (raw, ()) m') :
    lkTcU64VecAllocSpec (rt, data, ncap, ()) m Q X := by
  dsimp only [lkTcU64VecAllocSpec]
  by_cases hgt : (0x01000000#64 : BitVec 64).ult ncap = true
  · rw [ite_eq_left hgt]; exact hOom m hm
  · rw [ite_eq_right hgt]
    have hshift : ncap <<< (3 : Nat) = BitVec.ofNat 64 (8 * ncap.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0, hshift]
      dsimp only [objVecFrame] at hof; rw [ite_eq_left hd0] at hof
      rcases hof with ⟨rfl, rfl, hfrEq⟩; rw [hfrEq] at hm hOom
      refine lkLiveHeapInvCoreFramed_malloc_vec hfit hm hOom
        fun raw capB old m' hraw0 hfreshR hcapLe hcapLt holdLen hm' => ?_
      have hU0 : ∀ mv, u64VecMem raw capB old mv → u64VecMem raw capB [] mv := fun mv hmv => by
        dsimp only [u64VecMem] at hmv ⊢
        have hr : (region raw (8 * old.length) ⋆
            region (raw + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length)) mv :=
          sep_mono (fun _ hx => array64_to_region (by omega) hx) hmv
        have hmerge : (region raw (8 * old.length) ⋆
            region (raw + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length)) =
            region raw capB := region_merge_eq (by omega) (by omega)
        rw [hmerge] at hr
        simp only [array64_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
          emp_sep]
        exact hr
      have hm'' : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
          ((u64VecMem raw capB [] ⋆ frBase.mem) ⋆ Core)) m' := by
        have h1 : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
            (u64VecMem raw capB [] ⋆ (frBase.mem ⋆ Core))) m' :=
          sep_mono_r (fun _ => sep_mono hU0) hm'
        fperm h1
      have hof' : objVecFrame frBase raw ncap []
          (frBase.pushAlloc raw capB (u64VecMem raw capB [])) := by
        dsimp only [objVecFrame]; rw [ite_eq_right hraw0]
        exact ⟨hfreshR, capB, hcapLe, hcapLt, Nat.zero_le _, rfl⟩
      exact hOk raw _ m' hraw0 hof' hm''
    · rw [ite_eq_right hd0, hshift]
      dsimp only [objVecFrame] at hof; rw [ite_eq_right hd0] at hof
      rcases hof with ⟨hfreshD, oldCap, holdLe, holdLt, hxsCap, rfl⟩
      dsimp only [TcFrame.pushAlloc] at hm
      have hm1 : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert data oldCap) ⋆
          (u64VecMem data oldCap xs ⋆ (frBase.mem ⋆ Core))) m := by fperm hm
      have hnewNe : BitVec.ofNat 64 (8 * ncap.toNat) ≠ 0#64 := by
        intro h0; have h1 := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at h1
        have : ncap.toNat = 0 := by omega
        exact hnc0 (BitVec.eq_of_toNat_eq this)
      have hnewNat : (BitVec.ofNat 64 (8 * ncap.toNat)).toNat = 8 * ncap.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      have hxsOld : 8 * xs.length ≤ oldCap :=
        Nat.le_trans (Nat.mul_le_mul_left 8 hxsCap) holdLe
      have hxsNew : 8 * xs.length ≤ (BitVec.ofNat 64 (8 * ncap.toNat)).toNat := by
        rw [hnewNat]; omega
      refine lkLiveHeapInvCoreFramed_realloc_vec hd0 hfreshD hxsOld holdLt hxsNew hnewNe hm1
        (fun m' hm' => hOom m' (by dsimp only [TcFrame.pushAlloc]; fperm hm'))
        fun raw newCap m' hraw0 hfreshR hcapLe hcapLt hm' => ?_
      have hof' : objVecFrame frBase raw ncap xs
          (frBase.pushAlloc raw newCap (u64VecMem raw newCap xs)) := by
        dsimp only [objVecFrame]; rw [ite_eq_right hraw0]
        exact ⟨hfreshR, newCap, by rw [hnewNat] at hcapLe; exact hcapLe, hcapLt, hle, rfl⟩
      exact hOk raw _ m' hraw0 hof' (by dsimp only [TcFrame.pushAlloc]; fperm hm')

/-- Real compiled `lkTcU64VecFillFwdSpec` discharge on `LkLiveHeapInvCoreFramed`! -/
theorem framed_lkTcU64VecFillFwdSpec {rt e raw n : BitVec 64} {H : LkHeapMap} {frBase : TcFrame}
    {fnE : LkExpr} {args : List LkExpr} {capB : Nat} {old : List (BitVec 64)}
    {Core : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hm : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
      (u64VecMem raw capB old ⋆ (frBase.mem ⋆ Core))) m)
    (he : LiveExprIn H e (args.foldl .app fnE)) (hnoApp : ∀ f a, fnE ≠ .app f a)
    (hnLen : n.toNat = args.length) (holdLen : old.length = n.toNat)
    (hcapLe : 8 * n.toNat ≤ capB) (hcapLt : capB < 2 ^ 64)
    (hQ : ∀ (hd : BitVec 64) (argPtrs : List (BitVec 64)) (m' : Mem 64),
      LiveExprIn H hd fnE → ∀ (hlen : argPtrs.length = args.length),
      (∀ (i : Nat) (hi : i < args.length), LiveExprIn H (argPtrs[i]'(by omega)) args[i]) →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
        S hd ∧ ∀ (i : Nat) (hi : i < args.length), S (argPtrs[i]'(by omega))) →
      (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
        (u64VecMem raw capB argPtrs ⋆ (frBase.mem ⋆ Core))) m' →
      Q (hd, ()) m') :
    lkTcU64VecFillFwdSpec (e, raw, n, ()) m Q X := by
  have hmArr : (array64 raw old ⋆
      (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
       region (raw + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length) ⋆
       (frBase.mem ⋆ Core))) m := by
    dsimp only [u64VecMem] at hm; fperm hm
  obtain ⟨mArr, mSp, hu, hd, hArr, hSp⟩ := sep_iff.mp hmArr
  have hSp' : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
      (region (raw + BitVec.ofNat 64 (8 * old.length)) (capB - 8 * old.length) ⋆
       (frBase.mem ⋆ Core))) mSp := by fperm hSp
  obtain ⟨hdPtr, revArgs, hrLen, hhd, hrevDen, hrevCl, hmemSp⟩ :=
    lkAppRevArgsMem_of_liveExpr hSp' he
  have _ := hnoApp
  refine ⟨hdPtr, revArgs, old, mSp, fun _ => True, by omega, holdLen, by omega, hmemSp, trivial,
    sep_iff.mpr ⟨mArr, mSp, hu, hd, hArr, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mArr', mSp', hu', hd', hArr', hSpEq⟩ := sep_iff.mp hm'; subst hSpEq
  have hmOut : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
      (u64VecMem raw capB revArgs.reverse ⋆ (frBase.mem ⋆ Core))) m' := by
    have hlenEq : revArgs.reverse.length = old.length := by simp [hrLen, holdLen, hnLen]
    have h1 : (array64 raw revArgs.reverse ⋆
        (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
         region (raw + BitVec.ofNat 64 (8 * revArgs.reverse.length))
           (capB - 8 * revArgs.reverse.length) ⋆
         (frBase.mem ⋆ Core))) m' := by
      rw [hlenEq]; exact sep_iff.mpr ⟨mArr', mSp, hu', hd', hArr', hSp⟩
    dsimp only [u64VecMem]; fperm h1
  exact hQ hdPtr revArgs.reverse m' hhd (by simp [hrLen]) (fun i hi => hrevDen i hi) hrevCl hmOut

/-- Real compiled `lkTcObjVecFreeSpec` discharge on `LkLiveHeapInvCoreFramed` (`lkTcObjVecDecLoop`
over `lkDecCoreSpec` + `c0MheapFreeSpec`), fully heap-indexed over surviving footprint `S` (ZERO
static `Reach` union — freeing `rc = 1` temporaries outside `S` composes cleanly)! -/
theorem framed_lkTcObjVecFreeSpec {rt data cap sz : BitVec 64} {S : BitVec 64 → Prop}
    {H0 : LkHeapMap} {frBase fr : TcFrame} {xs : List (BitVec 64)} {Core : Mem 64 → Prop}
    {m : Mem 64} {Q : Post []} {X : XPost}
    (hof : objVecFrame frBase data cap xs fr) (hsz : sz.toNat = xs.length)
    (hwf0 : LkHeapWf H0) (hS0 : LiveFootprintH H0 S)
    (hxs0 : ∀ (j : Nat) (hj : j < xs.length), LkLiveObjAtH H0 xs[j])
    (hm : (LkLiveHeapInvCoreFramed rt H0 fr.allocs ⋆ (fr.mem ⋆ Core)) m)
    (hDecStep : ∀ (i : Nat) (hi : i < xs.length) (H : LkHeapMap) (m0 : Mem 64) (k : Post [i32]),
      LkHeapWf H → LiveFootprintH H S → LkLiveObjAtH H xs[i] →
      (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H xs[j]) →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m0 →
      (∀ r H' m1, LkHeapWf H' → LkHeapLeOn S H H' →
        (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H' xs[j]) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m1 → k r m1) →
      lkDecCoreSpec (rt, xs[i], ()) m0 k (fun _ _ _ _ => False))
    (hQ : ∀ H' m', LkHeapWf H' → LkHeapLeOn S H0 H' →
      (LkLiveHeapInvCoreFramed rt H' frBase.allocs ⋆ (frBase.mem ⋆ Core)) m' → Q () m') :
    lkTcObjVecFreeSpec (rt, data, sz, ()) m Q X := by
  dsimp only [lkTcObjVecFreeSpec, objVecFrame] at hof ⊢
  by_cases hd0 : data = 0#64
  · rw [ite_eq_left hd0] at hof ⊢; rcases hof with ⟨_, _, rfl⟩
    exact hQ H0 m hwf0 (LkHeapLeOn.refl S H0) hm
  · rw [ite_eq_right hd0] at hof ⊢
    rcases hof with ⟨hfresh, capB, hcapLe, hcapLt, hxsCap, rfl⟩
    refine ⟨by omega, ?_⟩
    have hloop : ∀ (rem i : Nat) (H : LkHeapMap) (mC : Mem 64),
        i + rem = xs.length → LkHeapWf H → LkHeapLeOn S H0 H →
        (∀ (j : Nat) (hj : j < xs.length), i ≤ j → LkLiveObjAtH H xs[j]) →
        (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert data capB) ⋆
          (u64VecMem data capB xs ⋆ (frBase.mem ⋆ Core))) mC →
        lkTcObjVecDecLoop rt data i rem (fun m1 =>
          lkCps c0MheapFreeSpec (rt, data, ()) Q m1) mC := by
      intro rem; induction rem with
      | zero =>
        intro _ H mC _ hwfH hle0 _ hmC
        exact lkLiveHeapInvCoreFramed_free_vec (X := fun _ _ _ _ => False)
          hd0 (by simp [AllocMap.insert]) (by omega) hcapLt hmC
          fun m' hm' => hQ H m' hwfH hle0
            (by rw [allocMap_erase_insert_of_none hfresh] at hm'; exact hm')
      | succ rem' ih =>
        intro i H mC hi hwfH hle0 hremLive hmC
        dsimp only [lkTcObjVecDecLoop]
        have hiLt : i < xs.length := by omega
        have hsep : (u64VecMem data capB xs ⋆
            (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert data capB) ⋆
             (frBase.mem ⋆ Core))) mC := by fperm hmC
        have hcell : ∃ R, (cell64 (data + BitVec.ofNat 64 (i * 8)) xs[i] ⋆ R) mC := by
          dsimp only [u64VecMem] at hsep
          have ha : (array64 data xs ⋆
              (region (data + BitVec.ofNat 64 (8 * xs.length)) (capB - 8 * xs.length) ⋆
               LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert data capB) ⋆
               (frBase.mem ⋆ Core))) mC := by fperm hsep
          rw [array64_focus data xs hiLt, sep_assoc] at ha
          rw [Nat.mul_comm] at ha
          exact ⟨_, ha⟩
        obtain ⟨R, hR⟩ := hcell
        refine ⟨xs[i], R, hR, ?_⟩
        refine hDecStep i hiLt H mC _ hwfH (liveFootprintH_mono_on hS0 hle0)
          (hremLive i hiLt (Nat.le_refl _)) (fun j hj hlt => hremLive j hj (by omega))
          (by dsimp only [TcFrame.pushAlloc]; fperm hmC)
          fun _ H' m1 hwf' hle' hrem' hm1 => ih (i + 1) H' m1 (by omega) hwf'
            (LkHeapLeOn.trans hle0 hle') (fun j hj hge => hrem' j hj (by omega))
            (by dsimp only [TcFrame.pushAlloc] at hm1; fperm hm1)
    rw [hsz]
    exact hloop xs.length 0 H0 m (by omega) hwf0 (LkHeapLeOn.refl S H0)
      (fun j hj _ => hxs0 j hj) (by dsimp only [TcFrame.pushAlloc] at hm; fperm hm)

/-- Real compiled `lkTcMkAppSliceSpec` discharge on `LkLiveHeapInvCoreFramed` (`lkTcMkAppSliceLoop`
over `lkIncSpec` + `lkExprMkAppSpec`), fully heap-indexed advancing `LkHeapLe H0 H'` across fresh
`rc = 1` `.app` allocations (ZERO static `Reach` union)! -/
theorem framed_lkTcMkAppSliceSpec {rt fn data cap sz : BitVec 64}
    {H0 : LkHeapMap} {frBase fr : TcFrame} {ptrs : List (BitVec 64)} {fnE : LkExpr}
    {argEs : List LkExpr} {Core : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hof : objVecFrame frBase data cap ptrs fr) (hsz : sz.toNat = ptrs.length)
    (hlen : ptrs.length = argEs.length) (hwf0 : LkHeapWf H0)
    (hm : (LkLiveHeapInvCoreFramed rt H0 fr.allocs ⋆ (fr.mem ⋆ Core)) m)
    (hfn : LiveExprIn H0 fn fnE)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H0 ptrs[i] (argEs[i]'(by omega)))
    (hIncStep : ∀ (H : LkHeapMap) (a : BitVec 64) (aE : LkExpr) (m0 : Mem 64) (k : Post []),
      LkHeapWf H → LiveExprIn H a aE →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m0 →
      (∀ H' m1, LkHeapWf H' → LkHeapLe H H' →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m1 → k () m1) →
      lkIncSpec (a, ()) m0 k (fun _ _ _ _ => False))
    (hMkAppStep : ∀ (H : LkHeapMap) (f a : BitVec 64) (fE aE : LkExpr) (m0 : Mem 64)
      (k : Post [i64]),
      LkHeapWf H → LiveExprIn H f fE → LiveExprIn H a aE →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m0 →
      (∀ r H' m1, LkHeapWf H' → LkHeapLe H H' →
        (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m1 → k (r, ()) m1) →
      lkExprMkAppSpec (rt, f, a, ()) m0 k (fun _ _ _ _ => False))
    (hQ : ∀ r H' m', LkHeapWf H' → LkHeapLe H0 H' →
      (r ≠ 0#64 → LiveExprIn H' r (argEs.foldl .app fnE)) →
      (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → Q (r, ()) m') :
    lkTcMkAppSliceSpec (rt, fn, data, 0#64, sz, ()) m Q X := by
  dsimp only [lkTcMkAppSliceSpec]
  have hfit : 8 * ptrs.length < 2 ^ 64 := by
    dsimp only [objVecFrame] at hof
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0] at hof; rcases hof with ⟨rfl, _, _⟩; decide
    · rw [ite_eq_right hd0] at hof; rcases hof with ⟨_, capB, h1, h2, h3, _⟩; omega
  refine ⟨by omega, ?_⟩
  have hloop : ∀ (rem i : Nat) (cur : BitVec 64) (H : LkHeapMap) (mC : Mem 64),
      i + rem = ptrs.length → LkHeapWf H → LkHeapLe H0 H →
      LiveExprIn H cur ((argEs.take i).foldl .app fnE) →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) mC →
      lkTcMkAppSliceLoop rt data 0#64 i rem cur Q mC := by
    intro rem; induction rem with
    | zero =>
      intro i cur H mC hi hwfH hle hcur hmC
      have hiEq : argEs.take i = argEs := List.take_of_length_le (by omega)
      rw [hiEq] at hcur
      exact hQ cur H mC hwfH hle (fun _ => hcur) hmC
    | succ rem' ih =>
      intro i cur H mC hi hwfH hle hcur hmC
      dsimp only [lkTcMkAppSliceLoop]
      have hiLt : i < ptrs.length := by omega
      have hd0 : data ≠ 0#64 := fun h0 => by
        dsimp only [objVecFrame] at hof; rw [ite_eq_left h0] at hof
        rcases hof with ⟨rfl, _, _⟩; cases hiLt
      dsimp only [objVecFrame] at hof; rw [ite_eq_right hd0] at hof
      rcases hof with ⟨_, capB, hcapLe, hcapLt, hlenCap, hfrEq⟩
      have hcell : ∃ R, (cell64 (data + (0#64 + BitVec.ofNat 64 i) * 8#64) ptrs[i] ⋆ R) mC := by
        rw [hfrEq] at hmC; dsimp only [TcFrame.pushAlloc, u64VecMem] at hmC
        have ha : (array64 data ptrs ⋆
            (region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆
             LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert data capB) ⋆
             (frBase.mem ⋆ Core))) mC := by fperm hmC
        rw [array64_focus data ptrs hiLt, sep_assoc] at ha
        have haddr : (0#64 + BitVec.ofNat 64 i) * 8#64 = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq
          have hi64 : i < 2 ^ 64 := by omega
          simp only [BitVec.zero_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt hi64, Nat.mul_comm]
        rw [haddr]; exact ⟨_, ha⟩
      obtain ⟨R, hR⟩ := hcell
      have haLive : LiveExprIn H ptrs[i] (argEs[i]'(by omega)) :=
        liveExprIn_mono hle (hargs i hiLt)
      refine ⟨ptrs[i], R, hR, ?_⟩
      refine hIncStep H ptrs[i] (argEs[i]'(by omega)) mC _ hwfH haLive hmC
        fun H1 m1 hwf1 hle1 hm1 => ?_
      refine hMkAppStep H1 cur ptrs[i] ((argEs.take i).foldl .app fnE) (argEs[i]'(by omega)) m1 _
        hwf1 (liveExprIn_mono hle1 hcur) (liveExprIn_mono hle1 haLive) hm1
        fun nxt H2 m2 hwf2 hle2 hnxt hm2 => ?_
      by_cases h0 : nxt = 0#64
      · rw [ite_eq_left h0]
        exact hQ 0#64 H2 m2 hwf2 (hle.trans (hle1.trans hle2)) (fun hc => absurd rfl hc) hm2
      · rw [ite_eq_right h0]
        have htake : (argEs.take (i + 1)).foldl .app fnE =
            .app ((argEs.take i).foldl .app fnE) (argEs[i]'(by omega)) := by
          rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
            List.foldl_nil]
        exact ih (i + 1) nxt H2 m2 (by omega) hwf2 (hle.trans (hle1.trans hle2))
          (htake ▸ hnxt h0) hm2
  rw [hsz]
  have hfn0 : LiveExprIn H0 fn ((argEs.take 0).foldl .app fnE) := by
    change LiveExprIn H0 fn fnE; exact hfn
  exact hloop ptrs.length 0 fn H0 m (by omega) hwf0 (LkHeapLeOn.refl _ H0) hfn0 hm

/-- Real compiled `lkObjTagSpec` & `lkCtorGetSpec` bridges on `LiveCInfoIn H ci cval`! -/
theorem framed_liveCInfo_tag_val {rt ci : BitVec 64} {H : LkHeapMap} {A : AllocMap}
    {cval : LkConstInfo} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkLiveHeapInvCoreFramed rt H A ⋆ F) m) (hci : LiveCInfoIn H ci cval) :
    (∀ {Q : Post [i32]} {X : XPost},
      Q (BitVec.ofNat 32 cval.kind, ()) m → lkObjTagSpec (ci, ()) m Q X) ∧
    (∀ {Q : Post [i64]} {X : XPost},
      (∀ v,
        (∀ iv, cval = .inductInfo iv → iv.Realizes H LkPersistMap.empty v) →
        (∀ cv, cval = .ctorInfo cv → cv.Realizes H LkPersistMap.empty v) →
        (∀ rv, cval = .recInfo rv → rv.Realizes H LkPersistMap.empty v) → Q (v, ()) m) →
      lkCtorGetSpec (ci, 0#32, ()) m Q X) := by
  have hcore := sep_mono (fun _ hx => lkLiveHeapInvCoreFramed_to_core hx) hm
  have hCtor : ∃ vp, LkTwoZoneCtor H LkPersistMap.empty ci cval.kind [vp] [] ∧
      (∀ iv, cval = .inductInfo iv → iv.Realizes H LkPersistMap.empty vp) ∧
      (∀ cv, cval = .ctorInfo cv → cv.Realizes H LkPersistMap.empty vp) ∧
      (∀ rv, cval = .recInfo rv → rv.Realizes H LkPersistMap.empty vp) := by
    cases cval with
    | axInfo _ =>
      rcases hci with ⟨vp, hc, _⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | defnInfo _ =>
      rcases hci with ⟨vp, hc, _⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | thmInfo _ =>
      rcases hci with ⟨vp, hc, _⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | opaqueInfo _ =>
      rcases hci with ⟨vp, hc, _⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | quotInfo _ =>
      rcases hci with ⟨vp, hc, _⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | inductInfo _ =>
      rcases hci with ⟨vp, hc, hv⟩
      exact ⟨vp, hc, (fun _ h => by cases h; exact hv), (fun _ h => by cases h),
        (fun _ h => by cases h)⟩
    | ctorInfo _ =>
      rcases hci with ⟨vp, hc, hv⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h; exact hv),
        (fun _ h => by cases h)⟩
    | recInfo _ =>
      rcases hci with ⟨vp, hc, hv⟩
      exact ⟨vp, hc, (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h; exact hv)⟩
  obtain ⟨vp, hctor, hiv, hcv, hrv⟩ := hCtor
  obtain ⟨hci0, hnotSc, ⟨hdr, R, hR, htag⟩, hfield⟩ := lkLiveHeapInvCore_ctor_hdr_field hcore hctor
  have hkindLt : cval.kind < 256 := by cases cval <;> simp [LkConstInfo.kind]
  refine ⟨fun {Q X} hQ => ?_, fun {Q X} hQ => ?_⟩
  · dsimp only [lkObjTagSpec]
    rw [hnotSc]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hdr, R, hR, ?_⟩
    have htagEq : BitVec.setWidth 32 hdr.tag = BitVec.ofNat 32 cval.kind := by
      apply BitVec.eq_of_toNat_eq; simp [htag, Nat.mod_eq_of_lt (by omega : cval.kind < 2 ^ 32)]
    rw [htagEq]; exact hQ
  · dsimp only [lkCtorGetSpec]
    obtain ⟨Rf, hRf⟩ := hfield 0 (by simp)
    refine ⟨vp, Rf, ?_, hQ vp hiv hcv hrv⟩
    have h0 : BitVec.ofNat 64 (8 * 0) = 0#64 := by decide
    have h0s : (0#32 : BitVec 32).setWidth 64 <<< 3 = 0#64 := by decide
    have hadd0 : ci + 8#64 + 0#64 = ci + 8#64 := by bv_omega
    rw [h0s, hadd0]
    simpa only [h0, hadd0, List.getElem_cons_zero] using hRf

/-! ## 3. Formal Candid Obstructions #4 & #5 (Closing `[P0-4]`!) -/

/-- **Candid Obstruction #4 (`obstruct_tryEtaStruct_non_pi_infer`):**
Under unmodified `EngineWpFullCic3.TcLowerDefEqInv.try_eta_struct_realizes` (`TcInferPost` alone,
without syntactic Pi-arity exposure on under-applied structure constructors), `lk_tc_infer` is
permitted to return a `.mdata`-wrapped Pi type (`tag = 10#32 ≠ 7#32`, since `TrExprS` strips
`.mdata`). On ANY `t0` and under-applied `hasEta = true` structure constructor `s0` (`nArgs = 0`,
`nparams = 0`, `nfields = 2`), `leanTcEtaStructPiLoop` exits after `0` iterations (`fvars = []`),
`leanTcEtaStructFieldLoop` checks `0 < 0` (`false`), and `leanTcTryEtaStructCoreSpec`
unconditionally returns `(true, true, 0#32, ())`! -/
theorem obstruct_tryEtaStruct_non_pi_infer
    {rt tc st sh sn t0 s0 sfNm sfInfo cv indNm sTy : BitVec 64} {m0 : Mem 64}
    {R : Mem 64 → Prop} (hs0 : s0 ≠ 0#64) (ht0 : t0 ≠ 0#64) (hci0 : sfInfo ≠ 0#64)
    (hsTy0 : sTy ≠ 0#64)
    (hm : (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆
           cell64 (st + 16#64) 1#64 ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
           cell (t := i32) (tc + 72#64) 0#32 ⋆ R) m0) :
    let Γ : Env := fun f as bs xs m Q _ =>
      match f, as, bs, xs with
      | "lk_inc", [Ty.bits 64], [], _ => Q () m
      | "lk_dec", [Ty.bits 64, Ty.bits 64], [Ty.bits 32], _ => Q (0#32, ()) m
      | "lk_expr_get_app_fn", [Ty.bits 64], [Ty.bits 64], _ => Q (s0, ()) m
      | "lk_expr_get_app_num_args", [Ty.bits 64], [Ty.bits 64], _ => Q (0#64, ()) m
      | "lk_obj_tag", [Ty.bits 64], [Ty.bits 32], (e, ()) =>
          Q (if e = s0 then 4#32 else 10#32, ()) m
      | "lk_ctor_get", [Ty.bits 64, Ty.bits 32], [Ty.bits 64], _ => Q (sfNm, ()) m
      | "lk_env_find_rt", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _ =>
          Q (sfInfo, ()) m
      | "lk_cinfo_is_ctor", [Ty.bits 64], [Ty.bits 32], _ => Q (1#32, ()) m
      | "lk_cinfo_is_induct", [Ty.bits 64], [Ty.bits 32], _ => Q (1#32, ()) m
      | "lk_cinfo_val", [Ty.bits 64], [Ty.bits 64], _ => Q (cv, ()) m
      | "lk_ctor_val_induct", [Ty.bits 64], [Ty.bits 64], _ => Q (indNm, ()) m
      | "lk_induct_val_has_eta", [Ty.bits 64], [Ty.bits 32], _ => Q (1#32, ()) m
      | "lk_ctor_val_nparams", [Ty.bits 64], [Ty.bits 64], _ => Q (0#64, ()) m
      | "lk_ctor_val_nfields", [Ty.bits 64], [Ty.bits 64], _ => Q (2#64, ()) m
      | "lk_nat_to_u64_sat", [Ty.bits 64], [Ty.bits 64], (x, ()) => Q (x, ()) m
      | "lk_tc_infer", [Ty.bits 64, Ty.bits 64], [Ty.bits 64], _ => Q (sTy, ()) m
      | "lean__tc_is_def_eq", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
          [Ty.bool, Ty.bool, Ty.bits 32], _ => Q (true, true, 0#32, ()) m
      | "lk_tc_mk_app_slice", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
          [Ty.bits 64], (_, fn, _, _, _, ()) => Q (fn, ()) m
      | "lk_tc_obj_vec_free", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [], _ => Q () m
      | "lk_tc_u64_vec_free", [Ty.bits 64, Ty.bits 64], [], _ => Q () m
      | _, _, _, _ => False
    sTy ≠ s0 →
    leanTcTryEtaStructCoreSpec Γ (rt, tc, t0, s0, ()) m0
      (fun res _ => res = (true, true, 0#32, ())) (fun _ _ _ _ => False) := by
  intro Γ hne
  dsimp only [leanTcTryEtaStructCoreSpec]
  have hAppFn : ∀ k, k s0 m0 → cCall1 Γ "lk_expr_get_app_fn" t1 i64 (s0, ()) k m0 :=
    fun _ h => cCall_intro h
  have hTag : ∀ e m k, k (if e = s0 then 4#32 else 10#32) m → cTag Γ e k m :=
    fun _ _ _ h => cCall_intro h
  refine hAppFn _ (hTag s0 m0 _ ?_); simp only [↓reduceIte]
  rw [ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
  have hst : (cell64 tc st ⋆ (cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆
      cell64 (st + 16#64) 1#64 ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      cell (t := i32) (tc + 72#64) 0#32 ⋆ R)) m0 := by fperm hm
  have henv : (cell64 (st + 16#64) 1#64 ⋆ (cell64 tc st ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) 0#64 ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      cell (t := i32) (tc + 72#64) 0#32 ⋆ R)) m0 := by fperm hm
  have hrt : (cell64 st rt ⋆ (cell64 tc st ⋆ cell64 (st + 8#64) 0#64 ⋆
      cell64 (st + 16#64) 1#64 ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      cell (t := i32) (tc + 72#64) 0#32 ⋆ R)) m0 := by fperm hm
  have hpool : (cell64 (st + 8#64) 0#64 ⋆ (cell64 tc st ⋆ cell64 st rt ⋆
      cell64 (st + 16#64) 1#64 ⋆ cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      cell (t := i32) (tc + 72#64) 0#32 ⋆ R)) m0 := by fperm hm
  have herr : (cell (t := i32) (tc + 72#64) 0#32 ⋆ (cell64 tc st ⋆ cell64 st rt ⋆
      cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) 1#64 ⋆ cell64 (tc + 8#64) sh ⋆
      cell64 (tc + 16#64) sn ⋆ R)) m0 := by fperm hm
  have hlctx : (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆
      (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) 1#64 ⋆
       cell (t := i32) (tc + 72#64) 0#32 ⋆ R)) m0 := by fperm hm
  have hInc : ∀ o m k, k m → cInc Γ o k m := fun _ _ _ h => cCall_intro h
  have hDec : ∀ o m k, k m → cDec Γ rt o k m := fun _ _ _ h => cCall_intro h
  have hGet : ∀ o i m k, k sfNm m → cGet Γ o i k m := fun _ _ _ _ h => cCall_intro h
  have hFind : ∀ nm m k, k sfInfo m →
      cCall1 Γ "lk_env_find_rt" t4 i64 (rt, 0#64, 1#64, nm, ()) k m := fun _ _ _ h => cCall_intro h
  have hIsC : ∀ m k, k 1#32 m → cCall1 Γ "lk_cinfo_is_ctor" t1 i32 (sfInfo, ()) k m :=
    fun _ _ h => cCall_intro h
  have hIsI : ∀ m k, k 1#32 m → cCall1 Γ "lk_cinfo_is_induct" t1 i32 (sfInfo, ()) k m :=
    fun _ _ h => cCall_intro h
  have hVal : ∀ m k, k cv m → cCall1 Γ "lk_cinfo_val" t1 i64 (sfInfo, ()) k m :=
    fun _ _ h => cCall_intro h
  have hInd : ∀ m k, k indNm m → cCall1 Γ "lk_ctor_val_induct" t1 i64 (cv, ()) k m :=
    fun _ _ h => cCall_intro h
  have hEta : ∀ m k, k 1#32 m → cCall1 Γ "lk_induct_val_has_eta" t1 i32 (cv, ()) k m :=
    fun _ _ h => cCall_intro h
  have hNp : ∀ m k, k 0#64 m → cCall1 Γ "lk_ctor_val_nparams" t1 i64 (cv, ()) k m :=
    fun _ _ h => cCall_intro h
  have hNf : ∀ m k, k 2#64 m → cCall1 Γ "lk_ctor_val_nfields" t1 i64 (cv, ()) k m :=
    fun _ _ h => cCall_intro h
  have hSat : ∀ x m k, k x m → cCall1 Γ "lk_nat_to_u64_sat" t1 i64 (x, ()) k m :=
    fun _ _ _ h => cCall_intro h
  have hNum : ∀ o m k, k 0#64 m → cCall1 Γ "lk_expr_get_app_num_args" t1 i64 (o, ()) k m :=
    fun _ _ _ h => cCall_intro h
  have hInf : ∀ o m k, k sTy m → cCall1 Γ "lk_tc_infer" t2 i64 (tc, o, ()) k m :=
    fun _ _ _ h => cCall_intro h
  have hDeq : ∀ a b m k, k (true, true, 0#32, ()) m →
      cCall Γ "lean__tc_is_def_eq" t4 tExpB (rt, tc, a, b, ()) k m := fun _ _ _ _ h => cCall_intro h
  have hSlice : ∀ fn m k, k fn m →
      cCall1 Γ "lk_tc_mk_app_slice" t5 i64 (rt, fn, 0#64, 0#64, 0#64, ()) k m :=
    fun _ _ _ h => cCall_intro h
  have hFreeO : ∀ m k, k m → cCall0 Γ "lk_tc_obj_vec_free" t3 (rt, 0#64, 0#64, ()) k m :=
    fun _ _ h => cCall_intro h
  have hFreeU : ∀ m k, k m → cCall0 Γ "lk_tc_u64_vec_free" t2 (rt, 0#64, ()) k m :=
    fun _ _ h => cCall_intro h
  refine ⟨st, _, hst, hGet s0 0#32 m0 _ ?_⟩
  dsimp only [mTcFindCinfo]
  refine ⟨st, _, hst, 1#64, _, henv, ?_⟩; dsimp only
  rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
  refine ⟨rt, _, hrt, 0#64, _, hpool, hFind sfNm m0 _ ?_⟩
  rw [ite_eq_right hci0]
  refine hIsC m0 _ ?_; rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine hVal m0 _ (hInd m0 _ ?_)
  dsimp only [mTcHasEta, mTcGetCinfo, mTcFindCinfo]
  refine ⟨st, _, hst, 1#64, _, henv, ?_⟩; dsimp only
  rw [ite_eq_right (by decide : (1#64 : BitVec 64) ≠ 0#64)]
  refine ⟨rt, _, hrt, 0#64, _, hpool, hFind indNm m0 _ ?_⟩
  rw [ite_eq_right hci0]
  refine hIsI m0 _ ?_; rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  refine hVal m0 _ (hEta m0 _ ?_)
  rw [decide_eq_true (by decide : (1#32 : BitVec 32) ≠ 0#32)]
  simp only [Bool.true_eq_false, ↓reduceIte]
  refine hInf t0 m0 _ ?_; dsimp only [mAdoptTcRes]
  refine ⟨0#32, _, herr, ?_⟩; dsimp only
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32), ite_eq_right hsTy0]
  refine hInf s0 m0 _ ?_; dsimp only [mAdoptTcRes]
  refine ⟨0#32, _, herr, ?_⟩; dsimp only
  rw [ite_eq_right (by decide : ¬ (0#32 : BitVec 32) ≠ 0#32), ite_eq_right hsTy0]
  refine hDeq sTy sTy m0 _ ?_; simp only [Bool.true_eq_false, ↓reduceIte]
  refine ⟨sh, sn, _, hlctx, hInc sh m0 _ (hNp m0 _ (hSat 0#64 m0 _ (hNf m0 _ (hSat 2#64 m0 _
    (hInc t0 m0 _ (hInc s0 m0 _ (hNum s0 m0 _ ?_)))))))⟩
  have hlt : (0#64 : BitVec 64).ult (0#64 + 2#64) = true := by decide
  rw [ite_eq_left hlt]
  refine ⟨1, ?_⟩
  dsimp only [leanTcEtaStructPiLoop]
  refine hTag sTy m0 _ ?_
  rw [ite_eq_right hne, ite_eq_right (by decide : ¬ (10#32 : BitVec 32) = 7#32)]
  refine hSlice t0 m0 _ ?_; dsimp only [mAdoptExpr]; rw [ite_eq_right ht0]
  refine hDec 1#64 m0 _ (hSlice s0 m0 _ ?_); dsimp only [mAdoptExpr]; rw [ite_eq_right hs0]
  refine hDec 1#64 m0 _ (hFreeO m0 _ ?_)
  dsimp only [leanTcEtaStructPost, collectAppArgsSpec]
  refine hNum s0 m0 _ ?_; rw [ite_eq_left rfl, ite_eq_right hs0]
  refine ⟨1, ?_⟩
  dsimp only [leanTcEtaStructFieldLoop]
  rw [ite_eq_right (by decide : ¬ (0#64 : BitVec 64).ult 0#64 = true)]
  refine hFreeU m0 _ ?_
  dsimp only [leanTcEtaStructClean]
  refine hDec s0 m0 _ (hDec t0 m0 _ ?_)
  dsimp only [mScopedLctxExit]
  exact ⟨sh, sn, _, hlctx, fun _ _ => hDec sh _ _ (hDec sTy _ _ (hDec sTy _ _ rfl))⟩

/-- **Candid Obstruction #5 (`obstruct_isUnitLike_non_whnf_returns_true`):**
In `leanTcUnitFieldLoop` (`is_unit_like` Loop 3), if `lk_tc_whnf` is NOT required to satisfy
`WhnfPiExposed` (returning a `.mdata`-wrapped Pi `tag = 10#32 ≠ 7#32` for the second field tail
`Bool → Prod Unit Bool`), then `leanTcUnitFieldLoop` exits immediately and returns
`(true, true, 0#32, ())` — proving `WhnfPiExposed` on `is_unit_like`'s `hWhnf` is necessary! -/
theorem obstruct_isUnitLike_non_whnf_returns_true
    {rt tc st sh sn ind aData cTy : BitVec 64} {m0 : Mem 64} {R : Mem 64 → Prop}
    (hm : (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m0) :
    let Γ : Env := fun f as bs _ m Q _ =>
      match f, as, bs with
      | "lk_obj_tag", [Ty.bits 64], [Ty.bits 32] => Q (10#32, ()) m
      | "lk_dec", [Ty.bits 64, Ty.bits 64], [Ty.bits 32] => Q (0#32, ()) m
      | "lk_tc_u64_vec_free", [Ty.bits 64, Ty.bits 64], [] => Q () m
      | _, _, _ => False
    leanTcUnitFieldLoop Γ rt tc st sh sn ind aData
      (fun res _ => res = (true, true, 0#32, ())) 1 cTy m0 := by
  intro Γ; dsimp only [leanTcUnitFieldLoop]
  have hTag : ∀ k, k 10#32 m0 → cTag Γ cTy k m0 := fun _ h => cCall_intro h
  have hDec : ∀ o m k, k m → cDec Γ rt o k m := fun _ _ _ h => cCall_intro h
  have hFree : ∀ m k, k m → cCall0 Γ "lk_tc_u64_vec_free" t2 (rt, aData, ()) k m :=
    fun _ _ h => cCall_intro h
  refine hTag _ ?_; rw [ite_eq_left (by decide : (10#32 : BitVec 32) ≠ 7#32)]
  refine hDec cTy m0 _ ?_; dsimp only [leanTcUnitClean]
  refine hFree m0 _ (hDec ind m0 _ ?_)
  dsimp only [mScopedLctxExit]
  exact ⟨sh, sn, R, hm, fun _ _ => hDec sh _ _ rfl⟩

/-! ## 4. Heap-Indexed `TcDefEqStructLowerH` & Genuine Compiled-C0 Instantiation -/

/-- **Heap-Indexed Concrete Lower-Layer Contract (`TcDefEqStructLowerH`):**
Indexed directly by the CURRENT live tracked heap `H : LkHeapMap` of `invH H fr Δ lps k m`
(ZERO static `toTcDenUnion Reach` union!). All denotations are live at `H` (`LiveExprIn H`,
`LiveNameIn H`, `LiveLpsIn H`, `LiveNatIn H`, `LiveCInfoIn H`, `LiveInductValIn H`,
`LiveCtorValIn H`, `LiveRecValIn H`, `LiveLevelListIn H`, `LkLiveObjAtH H`); allocating ops
advance `LkHeapLe H H'` (`H ⊆_heap H'`, supporting fresh `rc = 1` allocations `H.insert r eo`)
and freeing ops (`dec_ok`, `objVecFree_ok`, `inv_lctx_save`) advance footprint-scoped
`LkHeapLeOn S H H'` (supporting `H.erase r` outside live-closed surviving footprints `S`)! -/
structure TcDefEqStructLowerH (env : SpecVEnv) (lkenv : LkEnv)
    (tc rt st pool envP : BitVec 64)
    (invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  denE_func : ∀ {H p e1 e2}, LkHeapWf H → LiveExprIn H p e1 → LiveExprIn H p e2 → e1 = e2
  denE_ne_zero : ∀ {H p e}, LkHeapWf H → LiveExprIn H p e → p ≠ 0#64
  denE_app_inv : ∀ {H p f a}, LiveExprIn H p (.app f a) →
    (∃ pf, LiveExprIn H pf f) ∧ (∃ pa, LiveExprIn H pa a)
  inv_heap_wf : ∀ {H fr Δ lps k m}, invH H fr Δ lps k m → LkHeapWf H
  inv_mono : ∀ {H fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H fr Δ lps k1 m → invH H fr Δ lps k2 m
  inv_ctx_wf : ∀ H fr Δ lps k m, invH H fr Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_frame_sep : ∀ {H fr Δ lps k m}, invH H fr Δ lps k m →
    ∃ Core, (Core ⋆ fr.mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', (Core ⋆ F') m' → invH H ⟨fr.allocs, F'⟩ Δ lps k m'
  inv_ptrs : ∀ H fr Δ lps k m, invH H fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧ (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m)
  inv_err : ∀ H fr Δ lps k m, invH H fr Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_lctx_save : ∀ H fr Δ lps k m, invH H fr Δ lps k m →
    ∃ sh sn R, LkLiveObjAtH H sh ∧
      (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ H' fr' Δ' k' m', LkHeapLeOn (fun p => p = sh) H H' → invH H' fr' Δ' lps k' m' →
        ∃ cur oldN R', LkLiveObjAtH H' cur ∧
          (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' fr' Δ lps k' m''
  -- Runtime & Core read-only/RC externs at CURRENT heap `H`
  inc_ok : ∀ H fr Δ lps k o m (Q : Post []), invH H fr Δ lps k m → LkLiveObjAtH H o →
    (∀ H' m', LkHeapLe H H' → invH H' fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H (S : BitVec 64 → Prop) fr Δ lps k o m (Q : Post [i32]),
    invH H fr Δ lps k m → LiveFootprintH H S → LkLiveObjAtH H o →
    (∀ r H' m', LkHeapLeOn S H H' → invH H' fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H fr Δ lps k c e1 e2 nm m (Q : Post []), invH H fr Δ lps k m →
    (∀ m', invH H fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  tag_expr_ok : ∀ H fr Δ lps k e eE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H e eE → (∀ m', invH H fr Δ lps k m' → Q (lkExprCtorTag eE, ()) m') →
    Γext "lk_obj_tag" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  ctorGet_ok : ∀ H fr Δ lps k o eE idx m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H o eE → CtorGetValid eE idx →
    (∀ v m', invH H fr Δ lps k m' →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S o → S v) →
      (idx = 0#32 → ∀ f a, eE = .app f a → LiveExprIn H v f) →
      (idx = 1#32 → ∀ f a, eE = .app f a → LiveExprIn H v a) →
      (idx = 0#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .lam nm d b bi → LiveExprIn H v b) →
      (idx = 0#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H v d) →
      (idx = 2#32 → ∀ nm d b bi, eE = .forallE nm d b bi → LiveExprIn H v b) →
      (idx = 0#32 → ∀ nm us, eE = .const nm us → LiveNameIn H v nm) →
      (idx = 1#32 → ∀ nm us, eE = .const nm us → LiveLevelListIn H v us) →
      Q (v, ()) m') →
    Γext "lk_ctor_get" [i64, i32] t1 (o, idx, ()) m Q (fun _ _ _ _ => False)
  binderInfo_ok : ∀ H fr Δ lps k e eE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H e eE → IsBinderExpr eE →
    (∀ bi m', invH H fr Δ lps k m' →
      (∀ nm d b biE, eE = .forallE nm d b biE → bi = biE.toU8.setWidth 32) →
      (∀ nm d b biE, eE = .lam nm d b biE → bi = biE.toU8.setWidth 32) → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H fr Δ lps k e eE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H fr Δ lps k m' → (r = 0#32 → lkExprLC eE) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H fr Δ lps k a b aE bE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  -- Core expression constructors & boxed nat (advancing `LkHeapLe H H'`!)
  box_ok : ∀ H fr Δ lps k n m (Q : Post t1), invH H fr Δ lps k m → n.toNat < 2 ^ 63 →
    (∀ bx m', invH H fr Δ lps k m' → LiveNatIn H bx n.toNat → Q (bx, ()) m') →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  mkBvar_ok : ∀ H fr Δ lps k bx n m (Q : Post t1), invH H fr Δ lps k m → LiveNatIn H bx n →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    Γext "lk_expr_mk_bvar" t2 t1 (rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ H fr Δ lps k f a fE aE m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  mkLam_ok : ∀ H fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H bn nm → LiveExprIn H bd dE → LiveExprIn H body bE → bi = biE.toU8.setWidth 32 →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 (rt, bn, bd, body, bi, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ H fr Δ lps k sn bx e snN idx eE m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H sn snN → LiveNatIn H bx idx → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, sn, bx, e, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H fr Δ lps k m (Q : Post t1), invH H fr Δ lps k m →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → ∃ dcE, LiveExprIn H' r dcE ∧ lkExprLC dcE) → Q (r, ()) m') →
    Γext "lk_tc_mk_dont_care" t1 t1 (rt, ()) m Q (fun _ _ _ _ => False)
  -- Spine & scratch-vector externs backed by `LkLiveHeapInvCoreFramed` + compiled C0 specs
  getAppFn_ok : ∀ H fr Δ lps k e eE m (Q : Post t1), invH H fr Δ lps k m → LiveExprIn H e eE →
    (∀ sf m', invH H fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H sf fnE) → Q (sf, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H fr Δ lps k e eE m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ n m', invH H fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ n.toNat = args.length ∧ 8 * args.length < 2 ^ 64) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  vecNextCap_ok : ∀ H fr Δ lps k cap want m (Q : Post t1), invH H fr Δ lps k m →
    (∀ ncap m', invH H fr Δ lps k m' →
      (ncap ≠ 0#64 → want.toNat ≤ ncap.toNat ∧ 8 * ncap.toNat < 2 ^ 64) → Q (ncap, ()) m') →
    Γext "lk_tc_vec_next_cap" t2 t1 (cap, want, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_fresh_ok : ∀ H fr Δ lps k n m (Q : Post t1), invH H fr Δ lps k m →
    8 * n.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ invH H fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ fr.allocs raw = none ∧ ∃ capB old, 8 * n.toNat ≤ capB ∧ capB < 2 ^ 64 ∧
         old.length = n.toNat ∧
         invH H (fr.pushAlloc raw capB (u64VecMem raw capB old)) Δ lps k m')) →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, 0#64, n, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H frBase fr Δ lps k data cap ncap xs m (Q : Post t1),
    objVecFrame frBase data cap xs fr → invH H fr Δ lps k m →
    ncap ≠ 0#64 → xs.length ≤ ncap.toNat → 8 * ncap.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ invH H fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ fr', objVecFrame frBase raw ncap xs fr' ∧ invH H fr' Δ lps k m')) →
      Q (raw, ()) m') →
    Γext "lk_tc_u64_vec_alloc" t3 t1 (rt, data, ncap, ()) m Q (fun _ _ _ _ => False)
  u64VecFillFwd_ok : ∀ H (frBase : TcFrame) Δ lps k e eE fnE (args : List LkExpr) raw capB
      (old : List (BitVec 64)) n m (Q : Post t1),
    frBase.allocs raw = none →
    invH H (frBase.pushAlloc raw capB (u64VecMem raw capB old)) Δ lps k m →
    LiveExprIn H e eE → eE = args.foldl .app fnE → (∀ f a, fnE ≠ .app f a) →
    n.toNat = args.length → old.length = n.toNat → 8 * n.toNat ≤ capB → capB < 2 ^ 64 →
    raw ≠ 0#64 →
    (∀ hd (argPtrs : List (BitVec 64)) m',
      hd ≠ 0#64 → LiveExprIn H hd fnE → ∀ (hlen : argPtrs.length = args.length),
      (∀ (i : Nat) (hi : i < args.length), LiveExprIn H (argPtrs[i]'(by omega)) args[i]) →
      (∀ (S : BitVec 64 → Prop), HeapClosed H S → S e →
        S hd ∧ ∀ (i : Nat) (hi : i < args.length), S (argPtrs[i]'(by omega))) →
      invH H (frBase.pushAlloc raw capB (u64VecMem raw capB argPtrs)) Δ lps k m' →
      Q (hd, ()) m') →
    Γext "lk_tc_u64_vec_fill_fwd" t3 t1 (e, raw, n, ()) m Q (fun _ _ _ _ => False)
  u64VecFree_ok : ∀ H frBase fr Δ lps k data xs m (Q : Post []),
    u64VecFrame frBase data xs fr → invH H fr Δ lps k m →
    (∀ m', invH H frBase Δ lps k m' → Q () m') →
    Γext "lk_tc_u64_vec_free" t2 [] (rt, data, ()) m Q (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H (S : BitVec 64 → Prop) frBase fr Δ lps k data cap sz (xs : List (BitVec 64))
      m (Q : Post []),
    objVecFrame frBase data cap xs fr → sz.toNat = xs.length →
    LiveFootprintH H S → (∀ (j : Nat) (hj : j < xs.length), LkLiveObjAtH H xs[j]) →
    invH H fr Δ lps k m →
    (∀ H' m', LkHeapLeOn S H H' → invH H' frBase Δ lps k m' → Q () m') →
    Γext "lk_tc_obj_vec_free" t3 [] (rt, data, sz, ()) m Q (fun _ _ _ _ => False)
  -- LocalCtx, instantiation, & app-slice externs (advancing `LkHeapLe H H'`!)
  mkCdeclFresh_ok : ∀ H fr Δ lps k bn nmN bd bi dE d' u m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H bn nmN → LiveExprIn H bd dE → lkExprLC dE →
    TrExprS env lkenv lps Δ dE d' → env.HasType lps.length Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', LkHeapLe H H' →
      ((fv = 0#64 ∧ invH H' fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ ∃ fid, vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
         invH H' fr (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H fr Δ lps k e a eE aE m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H e eE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, e, a, ()) m Q (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H frBase fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    objVecFrame frBase data cap ptrs fr → invH H fr Δ lps k m →
    LiveExprIn H e eE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H frBase fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    u64VecFrame frBase data ptrs fr → invH H fr Δ lps k m →
    LiveExprIn H e eE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H frBase fr Δ lps k fn fnE data cap sz (ptrs : List (BitVec 64))
      (argEs : List LkExpr) m (Q : Post t1),
    objVecFrame frBase data cap ptrs fr → invH H fr Δ lps k m →
    LiveExprIn H fn fnE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = argEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(by omega))) →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (argEs.foldl .app fnE)) → Q (r, ()) m') →
    Γext "lk_tc_mk_app_slice" t5 t1 (rt, fn, data, 0#64, sz, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ H frBase fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post t1),
    objVecFrame frBase fvars cap ptrs fr → invH H fr Δn lps k m →
    num.toNat = ptrs.length → ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn →
    LiveExprIn H r rE → lkExprLC rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', LkHeapLe H H' → invH H' fr Δn lps k m' →
      (lam ≠ 0#64 → denVOfLcH env lkenv lps H' Δ lam (VExpr.lams doms r')) → Q (lam, ()) m') →
    Γext "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ H frBase fr Δ lps k num fvars cap (ptrs : List (BitVec 64)) m
      (Q : Post [i32]),
    objVecFrame frBase fvars cap ptrs fr → num.toNat = ptrs.length → invH H fr Δ lps k m →
    (∀ ok m', invH H fr Δ lps k m' → Q (ok, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  -- Environment / ConstInfo / InductVal / CtorVal / RecVal externs at CURRENT heap `H`
  envFind_ok : ∀ H fr Δ lps k nm nmN m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H nm nmN →
    (∀ ci H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ LiveCInfoIn H' ci cval) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H fr Δ lps k ci cval m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ iv, cval = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ H fr Δ lps k ci cval m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ cv, cval = .ctorInfo cv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ H fr Δ lps k ci cval m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ rv, cval = .recInfo rv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H fr Δ lps k ci cval m (Q : Post t1), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ v m', invH H fr Δ lps k m' →
      (∀ iv, cval = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ cv, cval = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ rv, cval = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ H fr Δ lps k ci cval m (Q : Post t1), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ ty m', invH H fr Δ lps k m' → LiveExprIn H ty cval.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H fr Δ lps k ci cval m (Q : Post t1), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ lp m', invH H fr Δ lps k m' → LiveLpsIn H lp cval.toConstantVal.levelParams →
      Q (lp, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  inductHasEta_ok : ∀ H fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post [i32]),
    invH H fr Δ lps k m → LiveInductValIn H iv ivV →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ivV.hasEta = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_eta" t1 [i32] (iv, ()) m Q (fun _ _ _ _ => False)
  inductCtors_ok : ∀ H fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveInductValIn H iv ivV →
    (∀ ctors m', invH H fr Δ lps k m' → LiveLpsIn H ctors ivV.ctors →
      (ctors ≠ 0#64 → (ctors &&& 1#64) = 0#64 → ivV.ctors ≠ []) → Q (ctors, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (iv, ()) m Q (fun _ _ _ _ => False)
  listHead_ctor_ok : ∀ H fr Δ lps k ctors (nms : List LkName) m (Q : Post t1),
    invH H fr Δ lps k m → LiveLpsIn H ctors nms → nms ≠ [] →
    (∀ nm m', invH H fr Δ lps k m' →
      (∃ c0, nms = c0 :: nms.tail ∧ LiveNameIn H nm c0) → Q (nm, ()) m') →
    Γext "lk_list_head" t1 t1 (ctors, ()) m Q (fun _ _ _ _ => False)
  ctorInduct_ok : ∀ H fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveCtorValIn H cv cvV →
    (∀ indNm m', invH H fr Δ lps k m' → LiveNameIn H indNm cvV.induct → Q (indNm, ()) m') →
    Γext "lk_ctor_val_induct" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNparams_ok : ∀ H fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ npRaw m', invH H fr Δ lps k m' → LiveNatIn H npRaw cvV.numParams → Q (npRaw, ()) m') →
    Γext "lk_ctor_val_nparams" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNfields_ok : ∀ H fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ nfRaw m', invH H fr Δ lps k m' → LiveNatIn H nfRaw cvV.numFields → Q (nfRaw, ()) m') →
    Γext "lk_ctor_val_nfields" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H fr Δ lps k nRaw n m (Q : Post t1), invH H fr Δ lps k m →
    LiveNatIn H nRaw n →
    (∀ v m', invH H fr Δ lps k m' → v.toNat = min n (2 ^ 64 - 1) → Q (v, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (nRaw, ()) m Q (fun _ _ _ _ => False)
  recMajIdx_ok : ∀ H fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  recIsK_ok : ∀ H fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_k" t1 [i32] (rv, ()) m Q (fun _ _ _ _ => False)
  recMajInd_ok : ∀ H fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveRecValIn H rv rvV →
    (∀ indNm m', invH H fr Δ lps k m' → (∃ nmN, LiveNameIn H indNm nmN) → Q (indNm, ()) m') →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ H fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post t1),
    invH H fr Δ lps k m → LiveExprIn H cTy0 cTyE → LiveLpsIn H cLps lpsN →
    LiveLevelListIn H hLvls ls →
    (∀ ct H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (ct ≠ 0#64 → LiveExprIn H' ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cTy0, cLps, hLvls, ()) m Q
      (fun _ _ _ _ => False)

/-- Remaining heap-indexed `Core`/`Env`/`LocalCtx` externs NOT directly discharged by the 8 real
compiled C0 specs wired in `mkTcDefEqStructLowerH_of_univHeap` (`lkObjTagSpec`, `lkCtorGetSpec`,
`lkTcVecNextCapSpec`, `lkTcU64VecAllocSpec` fresh + grow, `lkTcU64VecFillFwdSpec`,
`lkTcU64VecFreeSpec`, `lkTcObjVecFreeSpec`, `lkTcMkAppSliceSpec`). -/
structure UnivHeapTcExtraExternsH (env : SpecVEnv) (lkenv : LkEnv)
    (tc rt st pool envP : BitVec 64)
    (invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
    (Γext : Env) : Prop where
  inv_mono : ∀ {H fr Δ lps k1 k2 m}, k1 ≤ k2 → invH H fr Δ lps k1 m → invH H fr Δ lps k2 m
  inv_ctx_wf : ∀ H fr Δ lps k m, invH H fr Δ lps k m → env.CtxWF lps.length Δ.toVCtx
  inv_frame_sep : ∀ {H fr Δ lps k m}, invH H fr Δ lps k m →
    ∃ Core, (Core ⋆ fr.mem) m ∧
      ∀ (F' : Mem 64 → Prop) m', (Core ⋆ F') m' → invH H ⟨fr.allocs, F'⟩ Δ lps k m'
  inv_ptrs : ∀ H fr Δ lps k m, invH H fr Δ lps k m →
    (∃ R1, (cell64 tc st ⋆ R1) m) ∧ (∃ R2, (cell64 st rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (st + 8#64) pool ⋆ R3) m) ∧ (∃ R4, (cell64 (st + 16#64) envP ⋆ R4) m)
  inv_err : ∀ H fr Δ lps k m, invH H fr Δ lps k m →
    ∃ err R, (cell (t := i32) (tc + 72#64) err ⋆ R) m
  inv_lctx_save : ∀ H fr Δ lps k m, invH H fr Δ lps k m →
    ∃ sh sn R, LkLiveObjAtH H sh ∧
      (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R) m ∧
      ∀ H' fr' Δ' k' m', LkHeapLeOn (fun p => p = sh) H H' → invH H' fr' Δ' lps k' m' →
        ∃ cur oldN R', LkLiveObjAtH H' cur ∧
          (cell64 (tc + 8#64) cur ⋆ cell64 (tc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (tc + 8#64) sh ⋆ cell64 (tc + 16#64) sn ⋆ R') m'' →
            invH H' fr' Δ lps k' m''
  inc_ok : ∀ H fr Δ lps k o m (Q : Post []), invH H fr Δ lps k m → LkLiveObjAtH H o →
    (∀ H' m', LkHeapLe H H' → invH H' fr Δ lps k m' → Q () m') →
    Γext "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_ok : ∀ H (S : BitVec 64 → Prop) fr Δ lps k o m (Q : Post [i32]),
    invH H fr Δ lps k m → LiveFootprintH H S → LkLiveObjAtH H o →
    (∀ r H' m', LkHeapLeOn S H H' → invH H' fr Δ lps k m' → Q r m') →
    Γext "lk_dec" t2 [i32] (rt, o, ()) m Q (fun _ _ _ _ => False)
  setErr_ok : ∀ H fr Δ lps k c e1 e2 nm m (Q : Post []), invH H fr Δ lps k m →
    (∀ m', invH H fr Δ lps k m' → Q () m') →
    Γext "lk_tc_set_err" [i64, i32, i64, i64, i64] [] (tc, c, e1, e2, nm, ()) m Q
      (fun _ _ _ _ => False)
  binderInfo_ok : ∀ H fr Δ lps k e eE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H e eE → IsBinderExpr eE →
    (∀ bi m', invH H fr Δ lps k m' →
      (∀ nm d b biE, eE = .forallE nm d b biE → bi = biE.toU8.setWidth 32) →
      (∀ nm d b biE, eE = .lam nm d b biE → bi = biE.toU8.setWidth 32) → Q (bi, ()) m') →
    Γext "lk_expr_binder_info" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  hasLooseBvars_ok : ∀ H fr Δ lps k e eE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ r m', invH H fr Δ lps k m' → (r = 0#32 → lkExprLC eE) → Q (r, ()) m') →
    Γext "lk_expr_has_loose_bvars" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  exprEqv_ok : ∀ H fr Δ lps k a b aE bE m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveExprIn H a aE → LiveExprIn H b bE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → aE.eqv bE = true) → Q (r, ()) m') →
    Γext "lk_expr_eqv" t4 [i32] (rt, pool, a, b, ()) m Q (fun _ _ _ _ => False)
  box_ok : ∀ H fr Δ lps k n m (Q : Post t1), invH H fr Δ lps k m → n.toNat < 2 ^ 63 →
    (∀ bx m', invH H fr Δ lps k m' → LiveNatIn H bx n.toNat → Q (bx, ()) m') →
    Γext "lk_box" t1 t1 (n, ()) m Q (fun _ _ _ _ => False)
  mkBvar_ok : ∀ H fr Δ lps k bx n m (Q : Post t1), invH H fr Δ lps k m → LiveNatIn H bx n →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    Γext "lk_expr_mk_bvar" t2 t1 (rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ H fr Δ lps k f a fE aE m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_app" t3 t1 (rt, f, a, ()) m Q (fun _ _ _ _ => False)
  mkLam_ok : ∀ H fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H bn nm → LiveExprIn H bd dE → LiveExprIn H body bE → bi = biE.toU8.setWidth 32 →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1 (rt, bn, bd, body, bi, ()) m Q
      (fun _ _ _ _ => False)
  mkProj_ok : ∀ H fr Δ lps k sn bx e snN idx eE m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H sn snN → LiveNatIn H bx idx → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.proj snN idx eE)) → Q (r, ()) m') →
    Γext "lk_expr_mk_proj" t4 t1 (rt, sn, bx, e, ()) m Q (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H fr Δ lps k m (Q : Post t1), invH H fr Δ lps k m →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → ∃ dcE, LiveExprIn H' r dcE ∧ lkExprLC dcE) → Q (r, ()) m') →
    Γext "lk_tc_mk_dont_care" t1 t1 (rt, ()) m Q (fun _ _ _ _ => False)
  getAppFn_ok : ∀ H fr Δ lps k e eE m (Q : Post t1), invH H fr Δ lps k m → LiveExprIn H e eE →
    (∀ sf m', invH H fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ LiveExprIn H sf fnE) → Q (sf, ()) m') →
    Γext "lk_expr_get_app_fn" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  getAppNumArgs_ok : ∀ H fr Δ lps k e eE m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H e eE →
    (∀ n m', invH H fr Δ lps k m' →
      (∃ (fnE : LkExpr) (args : List LkExpr), eE = args.foldl .app fnE ∧
        (∀ f a, fnE ≠ .app f a) ∧ n.toNat = args.length ∧ 8 * args.length < 2 ^ 64) →
      Q (n, ()) m') →
    Γext "lk_expr_get_app_num_args" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ H fr Δ lps k bn nmN bd bi dE d' u m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H bn nmN → LiveExprIn H bd dE → lkExprLC dE →
    TrExprS env lkenv lps Δ dE d' → env.HasType lps.length Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', LkHeapLe H H' →
      ((fv = 0#64 ∧ invH H' fr Δ lps k m') ∨
       (fv ≠ 0#64 ∧ ∃ fid, vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
         invH H' fr (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    Γext "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, st + 24#64, bn, bd, bi, ()) m Q (fun _ _ _ _ => False)
  inst1_ok : ∀ H fr Δ lps k e a eE aE m (Q : Post t1), invH H fr Δ lps k m →
    LiveExprIn H e eE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [aE] false)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate1" t3 t1 (rt, e, a, ()) m Q (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H frBase fr Δ lps k e eE sz data cap (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    objVecFrame frBase data cap ptrs fr → invH H fr Δ lps k m →
    LiveExprIn H e eE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H frBase fr Δ lps k e eE sz data (ptrs : List (BitVec 64))
      (substEs : List LkExpr) m (Q : Post t1),
    u64VecFrame frBase data ptrs fr → invH H fr Δ lps k m →
    LiveExprIn H e eE → sz.toNat = ptrs.length → ∀ (hlen : ptrs.length = substEs.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (substEs[i]'(by omega))) →
    (∀ r H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    Γext "lk_expr_instantiate_rev" t4 t1 (rt, e, sz, data, ()) m Q (fun _ _ _ _ => False)
  lctxMkLambda_ok : ∀ H frBase fr Δ Δn lps k num fvars cap (ptrs : List (BitVec 64))
      (fids : List LkName) (doms : List VExpr) r rE r' m (Q : Post t1),
    objVecFrame frBase fvars cap ptrs fr → invH H fr Δn lps k m →
    num.toNat = ptrs.length → ∀ (hlen : ptrs.length = fids.length),
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    VLCtxPushFVars Δ fids doms Δn →
    LiveExprIn H r rE → lkExprLC rE → TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', LkHeapLe H H' → invH H' fr Δn lps k m' →
      (lam ≠ 0#64 → denVOfLcH env lkenv lps H' Δ lam (VExpr.lams doms r')) → Q (lam, ()) m') →
    Γext "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (rt, tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ H frBase fr Δ lps k num fvars cap (ptrs : List (BitVec 64)) m
      (Q : Post [i32]),
    objVecFrame frBase fvars cap ptrs fr → num.toNat = ptrs.length → invH H fr Δ lps k m →
    (∀ ok m', invH H fr Δ lps k m' → Q (ok, ()) m') →
    Γext "lk_lctx_validate_fvars" t3 [i32] (tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  envFind_ok : ∀ H fr Δ lps k nm nmN m (Q : Post t1), invH H fr Δ lps k m →
    LiveNameIn H nm nmN →
    (∀ ci H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (ci ≠ 0#64 → ∃ cval, lkenv.find? nmN = some cval ∧ LiveCInfoIn H' ci cval) → Q (ci, ()) m') →
    Γext "lk_env_find_rt" t4 t1 (rt, pool, envP, nm, ()) m Q (fun _ _ _ _ => False)
  cinfoIsInduct_ok : ∀ H fr Δ lps k ci cval m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ iv, cval = .inductInfo iv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_induct" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsCtor_ok : ∀ H fr Δ lps k ci cval m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ cv, cval = .ctorInfo cv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_ctor" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoIsRec_ok : ∀ H fr Δ lps k ci cval m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ∃ rv, cval = .recInfo rv) → Q (r, ()) m') →
    Γext "lk_cinfo_is_rec" t1 [i32] (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoVal_ok : ∀ H fr Δ lps k ci cval m (Q : Post t1), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ v m', invH H fr Δ lps k m' →
      (∀ iv, cval = .inductInfo iv → LiveInductValIn H v iv) →
      (∀ cv, cval = .ctorInfo cv → LiveCtorValIn H v cv) →
      (∀ rv, cval = .recInfo rv → LiveRecValIn H v rv) → Q (v, ()) m') →
    Γext "lk_cinfo_val" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoType_ok : ∀ H fr Δ lps k ci cval m (Q : Post t1), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ ty m', invH H fr Δ lps k m' → LiveExprIn H ty cval.toConstantVal.type → Q (ty, ()) m') →
    Γext "lk_cinfo_type" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  cinfoLparams_ok : ∀ H fr Δ lps k ci cval m (Q : Post t1), invH H fr Δ lps k m →
    LiveCInfoIn H ci cval →
    (∀ lp m', invH H fr Δ lps k m' → LiveLpsIn H lp cval.toConstantVal.levelParams →
      Q (lp, ()) m') →
    Γext "lk_cinfo_lparams" t1 t1 (ci, ()) m Q (fun _ _ _ _ => False)
  inductHasEta_ok : ∀ H fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post [i32]),
    invH H fr Δ lps k m → LiveInductValIn H iv ivV →
    (∀ r m', invH H fr Δ lps k m' → (r ≠ 0#32 ↔ ivV.hasEta = true) → Q (r, ()) m') →
    Γext "lk_induct_val_has_eta" t1 [i32] (iv, ()) m Q (fun _ _ _ _ => False)
  inductCtors_ok : ∀ H fr Δ lps k iv (ivV : LkInductiveVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveInductValIn H iv ivV →
    (∀ ctors m', invH H fr Δ lps k m' → LiveLpsIn H ctors ivV.ctors →
      (ctors ≠ 0#64 → (ctors &&& 1#64) = 0#64 → ivV.ctors ≠ []) → Q (ctors, ()) m') →
    Γext "lk_induct_val_ctors" t1 t1 (iv, ()) m Q (fun _ _ _ _ => False)
  listHead_ctor_ok : ∀ H fr Δ lps k ctors (nms : List LkName) m (Q : Post t1),
    invH H fr Δ lps k m → LiveLpsIn H ctors nms → nms ≠ [] →
    (∀ nm m', invH H fr Δ lps k m' →
      (∃ c0, nms = c0 :: nms.tail ∧ LiveNameIn H nm c0) → Q (nm, ()) m') →
    Γext "lk_list_head" t1 t1 (ctors, ()) m Q (fun _ _ _ _ => False)
  ctorInduct_ok : ∀ H fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveCtorValIn H cv cvV →
    (∀ indNm m', invH H fr Δ lps k m' → LiveNameIn H indNm cvV.induct → Q (indNm, ()) m') →
    Γext "lk_ctor_val_induct" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNparams_ok : ∀ H fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ npRaw m', invH H fr Δ lps k m' → LiveNatIn H npRaw cvV.numParams → Q (npRaw, ()) m') →
    Γext "lk_ctor_val_nparams" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  ctorNfields_ok : ∀ H fr Δ lps k cv (cvV : LkConstructorVal) m (Q : Post t1),
    invH H fr Δ lps k m → LiveCtorValIn H cv cvV →
    (∀ nfRaw m', invH H fr Δ lps k m' → LiveNatIn H nfRaw cvV.numFields → Q (nfRaw, ()) m') →
    Γext "lk_ctor_val_nfields" t1 t1 (cv, ()) m Q (fun _ _ _ _ => False)
  natToU64Sat_ok : ∀ H fr Δ lps k nRaw n m (Q : Post t1), invH H fr Δ lps k m →
    LiveNatIn H nRaw n →
    (∀ v m', invH H fr Δ lps k m' → v.toNat = min n (2 ^ 64 - 1) → Q (v, ()) m') →
    Γext "lk_nat_to_u64_sat" t1 t1 (nRaw, ()) m Q (fun _ _ _ _ => False)
  recMajIdx_ok : ∀ H fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_get_major_idx" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  recIsK_ok : ∀ H fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post [i32]), invH H fr Δ lps k m →
    LiveRecValIn H rv rvV → (∀ v m', invH H fr Δ lps k m' → Q (v, ()) m') →
    Γext "lk_rec_val_k" t1 [i32] (rv, ()) m Q (fun _ _ _ _ => False)
  recMajInd_ok : ∀ H fr Δ lps k rv (rvV : LkRecursorVal) m (Q : Post t1), invH H fr Δ lps k m →
    LiveRecValIn H rv rvV →
    (∀ indNm m', invH H fr Δ lps k m' → (∃ nmN, LiveNameIn H indNm nmN) → Q (indNm, ()) m') →
    Γext "lk_rec_val_get_major_induct" t1 t1 (rv, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ H fr Δ lps k cTy0 cTyE cLps lpsN hLvls ls m (Q : Post t1),
    invH H fr Δ lps k m → LiveExprIn H cTy0 cTyE → LiveLpsIn H cLps lpsN →
    LiveLevelListIn H hLvls ls →
    (∀ ct H' m', LkHeapLe H H' → invH H' fr Δ lps k m' →
      (ct ≠ 0#64 → LiveExprIn H' ct (cTyE.instantiateLParamsPure lpsN ls)) → Q (ct, ()) m') →
    Γext "lk_expr_instantiate_lparams" t5 t1 (rt, pool, cTy0, cLps, hLvls, ()) m Q
      (fun _ _ _ _ => False)

/-- **Heap-Indexed `UnivHeapDen` + Compiled-C0 Constructor (`mkTcDefEqStructLowerH_of_univHeap`):**
Discharges `denE_func`, `denE_ne_zero`, `denE_app_inv`, `inv_heap_wf`, `tag_expr_ok`, `ctorGet_ok`,
`vecNextCap_ok`, `u64VecAlloc_fresh_ok`, `u64VecAlloc_grow_ok`, `u64VecFillFwd_ok`,
`u64VecFree_ok`, `objVecFree_ok`, and `mkAppSlice_ok` DIRECTLY from `LkLiveHeapInvCoreFramed` at
the CURRENT live heap `H` + the 8 real compiled C0 specs (`lkObjTagSpec`, `lkCtorGetSpec`,
`lkTcVecNextCapSpec`, `lkTcU64VecAllocSpec` fresh + grow, `lkTcU64VecFillFwdSpec`,
`lkTcU64VecFreeSpec`, `lkTcObjVecFreeSpec`, `lkTcMkAppSliceSpec`), with ZERO static `Reach`
union and full support for fresh `rc = 1` allocations & frees! -/
theorem mkTcDefEqStructLowerH_of_univHeap {env lkenv tc rt st pool envP}
    {invH : LkHeapMap → TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop} {Γext : Env}
    (hInvHeap : ∀ {H fr Δ lps k m}, invH H fr Δ lps k m →
      LkHeapWf H ∧ ∃ Core,
        (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m ∧
        ∀ fr' H' m', LkHeapWf H' →
          (LkLiveHeapInvCoreFramed rt H' fr'.allocs ⋆ (fr'.mem ⋆ Core)) m' →
          invH H' fr' Δ lps k m')
    (hTagC0 : ∀ xs m Q X, lkObjTagSpec xs m Q X → Γext "lk_obj_tag" t1 [i32] xs m Q X)
    (hGetC0 : ∀ xs m Q X, lkCtorGetSpec xs m Q X → Γext "lk_ctor_get" [i64, i32] t1 xs m Q X)
    (hNextCapC0 : ∀ xs m Q X, lkTcVecNextCapSpec xs m Q X →
      Γext "lk_tc_vec_next_cap" t2 t1 xs m Q X)
    (hAllocC0 : ∀ xs m Q X, lkTcU64VecAllocSpec xs m Q X →
      Γext "lk_tc_u64_vec_alloc" t3 t1 xs m Q X)
    (hFillC0 : ∀ xs m Q X, lkTcU64VecFillFwdSpec xs m Q X →
      Γext "lk_tc_u64_vec_fill_fwd" t3 t1 xs m Q X)
    (hFreeU64C0 : ∀ xs m Q X, lkTcU64VecFreeSpec xs m Q X →
      Γext "lk_tc_u64_vec_free" t2 [] xs m Q X)
    (hFreeObjC0 : ∀ xs m Q X, lkTcObjVecFreeSpec xs m Q X →
      Γext "lk_tc_obj_vec_free" t3 [] xs m Q X)
    (hMkAppSliceC0 : ∀ xs m Q X, lkTcMkAppSliceSpec xs m Q X →
      Γext "lk_tc_mk_app_slice" t5 t1 xs m Q X)
    (hDecC0 : ∀ {fr : TcFrame} {S : BitVec 64 → Prop} {xs : List (BitVec 64)} {i : Nat}
      (hi : i < xs.length) {H Core m k},
      LkHeapWf H → LiveFootprintH H S → LkLiveObjAtH H xs[i] →
      (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H xs[j]) →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → LkHeapLeOn S H H' →
        (∀ (j : Nat) (hj : j < xs.length), i < j → LkLiveObjAtH H' xs[j]) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k r m') →
      lkDecCoreSpec (rt, xs[i], ()) m k (fun _ _ _ _ => False))
    (hIncC0 : ∀ {fr : TcFrame} {H Core m a aE k}, LkHeapWf H → LiveExprIn H a aE →
      (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ H' m', LkHeapWf H' → LkHeapLe H H' →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k () m') →
      lkIncSpec (a, ()) m k (fun _ _ _ _ => False))
    (hMkAppC0 : ∀ {fr : TcFrame} {H Core m f a fE aE k}, LkHeapWf H → LiveExprIn H f fE →
      LiveExprIn H a aE → (LkLiveHeapInvCoreFramed rt H fr.allocs ⋆ (fr.mem ⋆ Core)) m →
      (∀ r H' m', LkHeapWf H' → LkHeapLe H H' → (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) →
        (LkLiveHeapInvCoreFramed rt H' fr.allocs ⋆ (fr.mem ⋆ Core)) m' → k (r, ()) m') →
      lkExprMkAppSpec (rt, f, a, ()) m k (fun _ _ _ _ => False))
    (hex : UnivHeapTcExtraExternsH env lkenv tc rt st pool envP invH Γext) :
    TcDefEqStructLowerH env lkenv tc rt st pool envP invH Γext where
  denE_func := fun hwf h1 h2 => liveExprIn_func hwf h1 h2
  denE_ne_zero := fun hwf he => by obtain ⟨o, ho⟩ := liveExprIn_is_ctor he; exact (hwf _ o ho).1
  denE_app_inv := fun ⟨fp, ap, _, hfp, hap⟩ => ⟨⟨fp, hfp⟩, ⟨ap, hap⟩⟩
  inv_heap_wf := fun hm => (hInvHeap hm).1
  inv_mono := hex.inv_mono
  inv_ctx_wf := hex.inv_ctx_wf
  inv_frame_sep := hex.inv_frame_sep
  inv_ptrs := hex.inv_ptrs
  inv_err := hex.inv_err
  inv_lctx_save := hex.inv_lctx_save
  inc_ok := hex.inc_ok
  dec_ok := hex.dec_ok
  setErr_ok := hex.setErr_ok
  tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm he hQ => by
    obtain ⟨_, Core, hMem, _⟩ := hInvHeap hm
    exact hTagC0 _ _ _ _ (framed_lkObjTagSpec_of_liveExpr hMem he (hQ _ hm))
  ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ hm ho hval hQ => by
    obtain ⟨_, Core, hMem, _⟩ := hInvHeap hm
    exact hGetC0 _ _ _ _ (framed_lkCtorGetSpec_of_liveExpr hMem ho hval
      fun v hcl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => hQ v _ hm hcl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
  binderInfo_ok := hex.binderInfo_ok
  hasLooseBvars_ok := hex.hasLooseBvars_ok
  exprEqv_ok := hex.exprEqv_ok
  box_ok := hex.box_ok
  mkBvar_ok := hex.mkBvar_ok
  mkApp_ok := hex.mkApp_ok
  mkLam_ok := hex.mkLam_ok
  mkProj_ok := hex.mkProj_ok
  mkDontCare_ok := hex.mkDontCare_ok
  getAppFn_ok := hex.getAppFn_ok
  getAppNumArgs_ok := hex.getAppNumArgs_ok
  vecNextCap_ok := fun _ _ _ _ _ _ _ _ _ hm hQ =>
    hNextCapC0 _ _ _ _ (framed_lkTcVecNextCapSpec fun ncap hn => hQ ncap _ hm hn)
  u64VecAlloc_fresh_ok := fun H fr _ _ _ _ _ _ hm hfit hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hAllocC0 _ _ _ _ (framed_lkTcU64VecAllocSpec_fresh hfit hMem
      (fun m' hm' => hQ 0#64 m' (Or.inl ⟨rfl, hRe fr H m' hwf hm'⟩))
      fun raw capB old m' hraw0 hfresh hcapLe hcapLt holdLen hm' =>
        hQ raw m' (Or.inr ⟨hraw0, hfresh, capB, old, hcapLe, hcapLt, holdLen,
          hRe (fr.pushAlloc raw capB (u64VecMem raw capB old)) H m' hwf
            (by dsimp only [TcFrame.pushAlloc]; fperm hm')⟩))
  u64VecAlloc_grow_ok := fun H _ fr _ _ _ _ _ _ _ _ _ hof hm hnc0 hle hfit hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    refine hAllocC0 _ _ _ _ (framed_lkTcU64VecAllocSpec_grow hof hMem hnc0 hle hfit
      (fun m' hm' => hQ 0#64 m' (Or.inl ⟨rfl, hRe fr H m' hwf hm'⟩))
      fun raw fr' m' hraw0 hof' hm' =>
        hQ raw m' (Or.inr ⟨hraw0, fr', hof', hRe fr' H m' hwf hm'⟩))
  u64VecFillFwd_ok := fun H frBase _ _ _ e eE fnE args raw capB old n m Q _ hm he heEq hnoApp hnLen
      holdLen hcapLe hcapLt _ hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    have hm1 : (LkLiveHeapInvCoreFramed rt H (frBase.allocs.insert raw capB) ⋆
        (u64VecMem raw capB old ⋆ (frBase.mem ⋆ Core))) m := by
      dsimp only [TcFrame.pushAlloc] at hMem; fperm hMem
    refine hFillC0 _ _ _ _ (framed_lkTcU64VecFillFwdSpec hm1 (heEq ▸ he) hnoApp hnLen
      holdLen hcapLe hcapLt fun hd argPtrs m' hhd hlen hargDen hcl hm' => ?_)
    have hhd0 : hd ≠ 0#64 := by obtain ⟨o, ho⟩ := liveExprIn_is_ctor hhd; exact (hwf hd o ho).1
    exact hQ hd argPtrs m' hhd0 hhd hlen hargDen hcl
      (hRe (frBase.pushAlloc raw capB (u64VecMem raw capB argPtrs)) H m' hwf
        (by dsimp only [TcFrame.pushAlloc]; fperm hm'))
  u64VecFree_ok := fun H frBase _ _ _ _ _ _ _ _ huf hm hQ => by
    obtain ⟨hwf, Core, hMem, hRe⟩ := hInvHeap hm
    exact hFreeU64C0 _ _ _ _ (framed_lkTcU64VecFreeSpec huf hMem
      fun m' hm' => hQ m' (hRe frBase H m' hwf hm'))
  objVecFree_ok := fun H S frBase _ _ _ _ _ _ _ xs _ _ hof hsz hS hLive hm hQ => by
    obtain ⟨hwf0, Core, hMem, hRe⟩ := hInvHeap hm
    exact hFreeObjC0 _ _ _ _ (framed_lkTcObjVecFreeSpec hof hsz hwf0 hS hLive hMem
      (fun i hi Hc m0 k hwfC hSC hxi hrem hm0 hk => hDecC0 hi hwfC hSC hxi hrem hm0 hk)
      fun H' m' hwf' hle' hm' => hQ H' m' hle' (hRe frBase H' m' hwf' hm'))
  mkCdeclFresh_ok := hex.mkCdeclFresh_ok
  inst1_ok := hex.inst1_ok
  instRev_objVec_ok := hex.instRev_objVec_ok
  instRev_u64Vec_ok := hex.instRev_u64Vec_ok
  mkAppSlice_ok := fun H _ fr _ _ _ fn fnE _ _ _ _ _ _ _ hof hm hfn hsz hlen hargs hQ => by
    obtain ⟨hwf0, Core, hMem, hRe⟩ := hInvHeap hm
    exact hMkAppSliceC0 _ _ _ _ (framed_lkTcMkAppSliceSpec hof hsz hlen hwf0 hMem hfn hargs
      (fun Hc a aE m0 k hwfC ha hm0 hk => hIncC0 hwfC ha hm0 hk)
      (fun Hc f a fE aE m0 k hwfC hf ha hm0 hk => hMkAppC0 hwfC hf ha hm0 hk)
      fun r H' m' hwf' hle' hr hm' => hQ r H' m' hle' (hRe fr H' m' hwf' hm') hr)
  lctxMkLambda_ok := hex.lctxMkLambda_ok
  lctxValidateFvars_ok := hex.lctxValidateFvars_ok
  envFind_ok := hex.envFind_ok
  cinfoIsInduct_ok := hex.cinfoIsInduct_ok
  cinfoIsCtor_ok := hex.cinfoIsCtor_ok
  cinfoIsRec_ok := hex.cinfoIsRec_ok
  cinfoVal_ok := hex.cinfoVal_ok
  cinfoType_ok := hex.cinfoType_ok
  cinfoLparams_ok := hex.cinfoLparams_ok
  inductHasEta_ok := hex.inductHasEta_ok
  inductCtors_ok := hex.inductCtors_ok
  listHead_ctor_ok := hex.listHead_ctor_ok
  ctorInduct_ok := hex.ctorInduct_ok
  ctorNparams_ok := hex.ctorNparams_ok
  ctorNfields_ok := hex.ctorNfields_ok
  natToU64Sat_ok := hex.natToU64Sat_ok
  recMajIdx_ok := hex.recMajIdx_ok
  recIsK_ok := hex.recIsK_ok
  recMajInd_ok := hex.recMajInd_ok
  instLparams_ok := hex.instLparams_ok

/-! ## 5. Constructive Positive Non-Vacuity Proofs (`<= std3`, ZERO Hypotheses!) -/

/-- **Constructive Positive Non-Vacuity (`nonvacuity_tcDefEqStructLower`):**
Exhibits an ACTUAL concrete finite-`Mem 64` inhabitant of `TcDefEqStructLower` on a contiguous
104-byte layout (`tc = 0x1000`, `st = 0x1050`, `rt = 0x3000`, `pool = 0x4000`, `envP = 0x5000`)
with `TcFrame`-polymorphic `inv` and real `lkTcVecNextCapSpec` — proving
`TcDefEqStructLower → False` is **MATHEMATICALLY IMPOSSIBLE**! -/
theorem nonvacuity_tcDefEqStructLower (env : SpecVEnv) (lkenv : LkEnv) :
    ∃ (tc rt st pool envP : BitVec 64)
      (inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop)
      (den : TcDen) (sden : TcStructDen) (Γext : Env) (m0 : Mem 64),
      TcDefEqStructLower env lkenv tc rt st pool envP inv den sden Γext ∧
      inv TcFrame.empty ⟨[]⟩ [] 0 m0 := by
  let tc : BitVec 64 := 0x1000#64
  let st : BitVec 64 := 0x1050#64
  let rt : BitVec 64 := 0x3000#64
  let pool : BitVec 64 := 0x4000#64
  let envP : BitVec 64 := 0x5000#64
  let b1 : List UInt8 := Int.toBytes 8 st.toInt
  let b2 : List UInt8 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let b3 : List UInt8 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let bPad1 : List UInt8 := List.replicate 48 0
  let b4 : List UInt8 := Int.toBytes 4 (0#32 : BitVec 32).toInt
  let bPad2 : List UInt8 := List.replicate 4 0
  let b5 : List UInt8 := Int.toBytes 8 rt.toInt
  let b6 : List UInt8 := Int.toBytes 8 pool.toInt
  let b7 : List UInt8 := Int.toBytes 8 envP.toInt
  let bsAll : List UInt8 := b1 ++ (b2 ++ (b3 ++ (bPad1 ++ (b4 ++ (bPad2 ++ (b5 ++ (b6 ++ b7)))))))
  let Core0 : Mem 64 → Prop :=
    cell64 tc st ⋆ cell64 (tc + 8#64) 1#64 ⋆ cell64 (tc + 16#64) 0#64 ⋆
    bytes (tc + 24#64) bPad1 ⋆ cell (t := i32) (tc + 72#64) 0#32 ⋆
    bytes (tc + 76#64) bPad2 ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP
  have hCore0 : Core0 (bsAll.At tc) := by
    have hstep : ∀ {p : BitVec 64} {a b : List UInt8} {P : Mem 64 → Prop} {m : Mem 64},
        a.length + b.length ≤ 2 ^ 64 → bytes p (a ++ b) m →
        (∀ m', bytes (p + BitVec.ofNat 64 a.length) b m' → P m') → (bytes p a ⋆ P) m :=
      fun hfit h1 h2 => sep_mono_r h2 ((bytes_split_append _ _ _ hfit _).mp h1)
    have h0 : bytes tc bsAll (bsAll.At tc) := rfl
    have hcell64 : ∀ (a v : BitVec 64) m, bytes a (Int.toBytes 8 v.toInt) m → cell64 a v m :=
      fun _ _ _ h => h
    have hcell32 : ∀ (a : BitVec 64) m, bytes a (Int.toBytes 4 (0#32 : BitVec 32).toInt) m →
        cell (t := i32) a 0#32 m := fun _ _ h => h
    have ha1 : tc + BitVec.ofNat 64 b1.length = tc + 8#64 := by decide
    have ha2 : tc + 8#64 + BitVec.ofNat 64 b2.length = tc + 16#64 := by decide
    have ha3 : tc + 16#64 + BitVec.ofNat 64 b3.length = tc + 24#64 := by decide
    have ha4 : tc + 24#64 + BitVec.ofNat 64 bPad1.length = tc + 72#64 := by decide
    have ha5 : tc + 72#64 + BitVec.ofNat 64 b4.length = tc + 76#64 := by decide
    have ha6 : tc + 76#64 + BitVec.ofNat 64 bPad2.length = st := by decide
    have ha7 : st + BitVec.ofNat 64 b5.length = st + 8#64 := by decide
    have ha8 : st + 8#64 + BitVec.ofNat 64 b6.length = st + 16#64 := by decide
    have hR : (cell64 tc st ⋆ (cell64 (tc + 8#64) 1#64 ⋆ (cell64 (tc + 16#64) 0#64 ⋆
        (bytes (tc + 24#64) bPad1 ⋆ (cell (t := i32) (tc + 72#64) 0#32 ⋆
        (bytes (tc + 76#64) bPad2 ⋆ (cell64 st rt ⋆ (cell64 (st + 8#64) pool ⋆
        cell64 (st + 16#64) envP)))))))) (bsAll.At tc) := by
      refine sep_mono (hcell64 tc st) (hstep (by decide) h0 fun m1 hm1 => ?_)
      rw [ha1] at hm1
      refine sep_mono (hcell64 _ 1#64) (hstep (by decide) hm1 fun m2 hm2 => ?_)
      rw [ha2] at hm2
      refine sep_mono (hcell64 _ 0#64) (hstep (by decide) hm2 fun m3 hm3 => ?_)
      rw [ha3] at hm3
      refine hstep (by decide) hm3 fun m4 hm4 => ?_
      rw [ha4] at hm4
      refine sep_mono (hcell32 _) (hstep (by decide) hm4 fun m5 hm5 => ?_)
      rw [ha5] at hm5
      refine hstep (by decide) hm5 fun m6 hm6 => ?_
      rw [ha6] at hm6
      refine sep_mono (hcell64 _ rt) (hstep (by decide) hm6 fun m7 hm7 => ?_)
      rw [ha7] at hm7
      refine sep_mono (hcell64 _ pool) (hstep (by decide) hm7 fun m8 hm8 => ?_)
      rw [ha8] at hm8; exact hcell64 _ envP m8 hm8
    dsimp only [Core0]; fperm hR
  let inv : TcFrame → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun fr Δ lps _ m => Δ = ⟨[]⟩ ∧ lps = [] ∧ fr.allocs = AllocMap.empty ∧ (Core0 ⋆ fr.mem) m
  let den : TcDen :=
    { expr := fun _ _ => False, level := fun _ _ => False, lit := fun _ _ => False
    , lps := fun _ _ => False, name := fun _ _ => False
    , nat := fun bx n => n < 2 ^ 63 ∧ bx = BitVec.ofNat 64 (2 * n + 1) }
  let sden : TcStructDen :=
    { cinfo := fun _ _ => False, inductVal := fun _ _ => False, ctorVal := fun _ _ => False
    , recVal := fun _ _ => False, levelList := fun _ _ => False
    , liveObj := fun o => o = 1#64 }
  let Γext : Env := fun f as bs xs m Q X =>
    match f, as, bs, xs with
    | "lk_tc_vec_next_cap", [Ty.bits 64, Ty.bits 64], [Ty.bits 64], p =>
        lkTcVecNextCapSpec p m Q X
    | "lk_inc", [Ty.bits 64], [], _ => Q () m
    | "lk_dec", [Ty.bits 64, Ty.bits 64], [Ty.bits 32], _ => Q (0#32, ()) m
    | "lk_tc_set_err", [Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 64, Ty.bits 64], [], _ => Q () m
    | "lk_box", [Ty.bits 64], [Ty.bits 64], (n, ()) =>
        Q (BitVec.ofNat 64 (2 * n.toNat + 1), ()) m
    | "lk_expr_mk_bvar", [Ty.bits 64, Ty.bits 64], [Ty.bits 64], _ => Q (0#64, ()) m
    | "lk_nat_to_u64_sat", [Ty.bits 64], [Ty.bits 64], (bx, ()) => Q (bx >>> (1 : Nat), ()) m
    | "lk_tc_mk_dont_care", [Ty.bits 64], [Ty.bits 64], _ => Q (0#64, ()) m
    | "lk_tc_u64_vec_alloc", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64], _ => Q (0#64, ()) m
    | "lk_tc_u64_vec_free", [Ty.bits 64, Ty.bits 64], [], _ => Q () m
    | "lk_tc_obj_vec_free", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [], _ => Q () m
    | "lk_lctx_validate_fvars", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32], _ =>
        Q (0#32, ()) m
    | _, _, _, _ => False
  refine ⟨tc, rt, st, pool, envP, inv, den, sden, Γext, bsAll.At tc,
    ?_, rfl, rfl, rfl, by simpa [TcFrame.empty, sep_emp] using hCore0⟩
  exact
    { denE_func := fun _ _ _ h => False.elim h
    , denE_ne_zero := fun _ _ h => False.elim h
    , denE_app_inv := fun _ _ _ h => False.elim h
    , liveObj_one := rfl
    , liveObj_of_expr := fun _ _ h => False.elim h
    , liveObj_of_name := fun _ _ h => False.elim h
    , inv_mono := fun _ hm => hm
    , inv_ctx_wf := fun _ Δ lps _ _ ⟨hΔ, hlps, _, _⟩ => by subst hΔ; subst hlps; exact .nil
    , inv_frame_sep := fun {fr Δ lps _ _} ⟨hΔ, hlps, ha, hm⟩ =>
        ⟨Core0, hm, fun _ _ hm' => ⟨hΔ, hlps, ha, hm'⟩⟩
    , inv_ptrs := fun _ _ _ _ _ ⟨_, _, _, hm⟩ => by
        dsimp only [Core0] at hm
        exact ⟨⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩, ⟨_, by fperm hm⟩⟩
    , inv_err := fun _ _ _ _ _ ⟨_, _, _, hm⟩ => by
        dsimp only [Core0] at hm; exact ⟨0#32, _, by fperm hm⟩
    , inv_lctx_save := fun _ Δ lps _ _ ⟨hΔ, hlps, ha, hm⟩ => by
        dsimp only [Core0] at hm
        refine ⟨1#64, 0#64, _, rfl, by fperm hm, fun fr' Δ' _ m' ⟨hΔ', hlps', ha', hm'⟩ => ?_⟩
        dsimp only [Core0] at hm'
        refine ⟨1#64, 0#64, _, rfl, by fperm hm', fun m'' hm'' =>
          ⟨hΔ, hlps', ha', by dsimp only [Core0]; fperm hm''⟩⟩
    , inc_ok := fun _ _ _ _ _ _ _ hm _ hQ => hQ _ hm
    , dec_ok := fun _ _ _ _ _ _ _ hm _ hQ => hQ (0#32, ()) _ hm
    , setErr_ok := fun _ _ _ _ _ _ _ _ _ _ hm hQ => hQ _ hm
    , tag_expr_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , ctorGet_ok := fun _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , binderInfo_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , hasLooseBvars_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , exprEqv_ok := fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , box_ok := fun _ _ _ _ n _ _ hm hlt hQ => hQ _ _ hm ⟨hlt, rfl⟩
    , mkBvar_ok := fun _ _ _ _ _ _ _ _ hm _ hQ => hQ 0#64 _ hm (fun hc => absurd rfl hc)
    , mkApp_ok := fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , mkLam_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , mkProj_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , mkDontCare_ok := fun _ _ _ _ _ _ hm hQ => hQ 0#64 _ hm (fun hc => absurd rfl hc)
    , getAppFn_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , getAppNumArgs_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , vecNextCap_ok := fun _ _ _ _ _ _ _ _ hm hQ =>
        framed_lkTcVecNextCapSpec fun ncap hn => hQ ncap _ hm hn
    , u64VecAlloc_fresh_ok := fun _ _ _ _ _ _ _ hm _ hQ => hQ 0#64 _ (Or.inl ⟨rfl, hm⟩)
    , u64VecAlloc_grow_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ _ hQ => hQ 0#64 _ (Or.inl ⟨rfl, hm⟩)
    , u64VecFillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , u64VecFree_ok := fun frBase _ Δ lps _ data _ _ _ huf ⟨hΔ, hlps, ha, hm⟩ hQ => (by
        dsimp only [u64VecFrame] at huf; by_cases hd0 : data = 0#64
        · rw [ite_eq_left hd0] at huf; rcases huf with ⟨_, rfl⟩; exact hQ _ ⟨hΔ, hlps, ha, hm⟩
        · rw [ite_eq_right hd0] at huf; rcases huf with ⟨_, capB, _, _, rfl⟩
          dsimp only [TcFrame.pushAlloc] at ha
          have h1 : (frBase.allocs.insert data capB) data = some capB := by simp [AllocMap.insert]
          rw [ha] at h1; cases h1)
    , objVecFree_ok := fun frBase _ Δ lps _ data _ _ _ _ _ hof _ _ ⟨hΔ, hlps, ha, hm⟩ hQ => (by
        dsimp only [objVecFrame] at hof; by_cases hd0 : data = 0#64
        · rw [ite_eq_left hd0] at hof; rcases hof with ⟨_, _, rfl⟩; exact hQ _ ⟨hΔ, hlps, ha, hm⟩
        · rw [ite_eq_right hd0] at hof; rcases hof with ⟨_, capB, _, _, _, rfl⟩
          dsimp only [TcFrame.pushAlloc] at ha
          have h1 : (frBase.allocs.insert data capB) data = some capB := by simp [AllocMap.insert]
          rw [ha] at h1; cases h1)
    , mkCdeclFresh_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , inst1_ok := fun _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , instRev_objVec_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , instRev_u64Vec_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , mkAppSlice_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , lctxMkLambda_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h
    , lctxValidateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hm hQ => hQ 0#32 _ hm
    , envFind_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , cinfoIsCtor_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , cinfoIsRec_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , cinfoType_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , inductHasEta_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , inductCtors_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , listHead_ctor_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , ctorInduct_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , ctorNparams_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , ctorNfields_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , natToU64Sat_ok := fun _ _ _ _ _ n _ _ hm ⟨hlt, hbx⟩ hQ => (by
        refine hQ _ _ hm ?_
        rw [hbx, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega)
    , recMajIdx_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , recIsK_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , recMajInd_ok := fun _ _ _ _ _ _ _ _ _ h => False.elim h
    , instLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h }

/-- **Concrete `P0-1` Sanity Check (`nonvacuity_prod_counterexamples_blocked`):**
Verifies mechanically that:
1. On `Prod Bool Bool` (`numParams = 2, numFields = 2`), `stripPiN 2` of `Prod.mk`'s type gives
   `Bool → Bool → Prod Bool Bool` (NEVER `Prod Bool Bool`!), blocking `cty' := ind'`.
2. `fields = []` fails `fields.length = 2` (`0 ≠ 2`), blocking `struct_eta_defeq` with
   `fields := []`.
3. Generalized `UnitFieldTele.nil` IS inhabited when `cur ≠ ind'` are β-defeq
   (`(fun x => x) Prop ≡ Prop`), blocking `refute_instLparams_R`! -/
theorem nonvacuity_prod_counterexamples_blocked :
    let boolE : LkExpr := .const (.str .anonymous "Bool".toUTF8.toList) []
    let prodNm : LkName := .str .anonymous "Prod".toUTF8.toList
    let prodMkTy : LkExpr :=
      .forallE .anonymous (.sort (.succ .zero))
        (.forallE .anonymous (.sort (.succ .zero))
          (.forallE .anonymous (.bvar 1)
            (.forallE .anonymous (.bvar 1)
              (.app (.app (.const prodNm []) (.bvar 3)) (.bvar 2)) .default)
            .default)
          .default)
        .default
    (∃ bodyE, stripPiN 2 (prodMkTy.instantiateLParamsPure [] []) = some bodyE ∧
      bodyE.instantiatePure 0 [boolE, boolE] true ≠
        ([boolE, boolE].foldl .app (.const prodNm []))) ∧
    (([] : List LkExpr).length ≠ 2) ∧
    (∃ cur ind' : VExpr, cur ≠ ind' ∧ UnitFieldTele VEnv.empty 0 [] cur ind') := by
  refine ⟨⟨_, rfl, fun h => by
    unfold LkExpr.instantiatePure at h
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
      List.foldl_nil] at h
    cases h⟩, by decide,
    .app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero), .sort .zero, ?_, ?_⟩
  · intro h; cases h
  · have hS1 : VEnv.empty.HasType 0 [] (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
      .sortDF trivial trivial (fun _ => rfl)
    have hS0 : VEnv.empty.HasType 0 [] (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (fun _ => rfl)
    have hbeta : VEnv.empty.IsDefEq 0 []
        (.app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero)) (.sort .zero)
        (.sort (.succ .zero)) :=
      .beta hS1 (.bvar .zero) hS0
    exact .nil hbeta

private theorem ctorObj_atPtr_of_bytes {p : BitVec 64} {hdr : LeanObjHdr}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hfit : 8 + objs.length * 8 + sc.length ≤ 2 ^ 64) :
    let o : LkHeapObj :=
      { hdr := hdr, cap := 8 + objs.length * 8 + sc.length, pay := .ctor objs sc }
    let bs : List UInt8 := LeanObjHdr.bytesRep.toBytes hdr ++ (bytes64 objs ++ sc)
    o.atPtr p (bs.At p) := by
  intro o bs
  have h1 : (LeanObjHdr.bytesRep.toBytes hdr).length = 8 := LeanObjHdr.bytesRep.toBytes_length hdr
  have h2 : (bytes64 objs).length = 8 * objs.length := bytes64_length objs
  have hfit1 : (LeanObjHdr.bytesRep.toBytes hdr).length + (bytes64 objs ++ sc).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h1, h2]; omega
  have hfit2 : (bytes64 objs).length + sc.length ≤ 2 ^ 64 := by rw [h2]; omega
  have hsp1 := (bytes_split_append p (LeanObjHdr.bytesRep.toBytes hdr) (bytes64 objs ++ sc) hfit1
    (bs.At p)).mp rfl
  rw [h1] at hsp1
  have hsp2 : (bytes p (LeanObjHdr.bytesRep.toBytes hdr) ⋆
      (bytes (p + 8#64) (bytes64 objs) ⋆ bytes (p + 8#64 + BitVec.ofNat 64 (8 * objs.length)) sc))
      (bs.At p) :=
    sep_mono_r (fun m' hm' => by
      have h := (bytes_split_append (p + 8#64) (bytes64 objs) sc hfit2 m').mp hm'
      rwa [h2] at h) hsp1
  have haddr : p + 8#64 + BitVec.ofNat 64 (8 * objs.length) =
      p + BitVec.ofNat 64 (8 + objs.length * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : BitVec 64).toNat = 8 from rfl]
    omega
  have hstep : (LeanObjHdr.bytesRep.atPtr p hdr ⋆
      (array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc))
      (bs.At p) := by
    refine sep_mono (fun _ h => by rwa [LeanObjHdr.bytesRep.atPtr_eq_bytes]) (sep_mono_r ?_ hsp2)
    intro m' hm'
    refine sep_mono (fun _ h => (array64_iff_bytes64 (p + 8#64) objs (by omega) _).mpr h) ?_
    rwa [haddr] at hm'
  dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
  rw [Nat.sub_self, region_zero, sep_emp]
  fperm hstep

private theorem lkHeapObjsMem_focus {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (hp : H p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      p ∈ addrs → (lkHeapObjsMem H addrs ⋆ F) m → ∃ R, (o.atPtr p ⋆ R) m := by
  intro addrs; induction addrs with
  | nil => intro _ _ h; cases h
  | cons q qs ih =>
    intro F m hmem hm
    dsimp only [lkHeapObjsMem] at hm
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hp] at hm; exact ⟨lkHeapObjsMem H qs ⋆ F, by fperm hm⟩
    · refine ih _ m hmem' (by fperm hm)

private theorem lkHeapObjsMem_tag_ctorGet {H : LkHeapMap} {addrs : List (BitVec 64)}
    {p : BitVec 64} {o : LkHeapObj} {objs : List (BitVec 64)} {sc : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hmem : p ∈ addrs) (hp : H p = some o) (hns : isTaggedScalar p = false)
    (hpay : o.pay = .ctor objs sc) (hm : (lkHeapObjsMem H addrs ⋆ F) m) :
    (∀ {Q : Post [i32]} {X : XPost},
      Q (o.hdr.tag.setWidth 32, ()) m → lkObjTagSpec (p, ()) m Q X) ∧
    (∀ (idx : BitVec 32) (hi : idx.toNat < objs.length) {Q : Post t1} {X : XPost},
      Q (objs[idx.toNat]'hi, ()) m → lkCtorGetSpec (p, idx, ()) m Q X) := by
  obtain ⟨R, hR⟩ := lkHeapObjsMem_focus hp addrs F m hmem hm
  dsimp only [LkHeapObj.atPtr] at hR; rw [hpay] at hR; dsimp only [LkObjPayload.atPtr] at hR
  refine ⟨fun {Q X} hQ => ?_, fun idx hi {Q X} hQ => ?_⟩
  · dsimp only [lkObjTagSpec]; rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨o.hdr, _, by fperm hR, hQ⟩
  · dsimp only [lkCtorGetSpec]
    have ha : (array64 (p + 8#64) objs ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
        bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
        region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
          (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ R)) m := by fperm hR
    rw [array64_focus (p + 8#64) objs hi, sep_assoc] at ha
    have hsh : idx.setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * idx.toNat) := by
      apply BitVec.eq_of_toNat_eq
      have hlt := idx.isLt
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx.toNat < 2 ^ 64)]
      have h23 : 2 ^ 3 = 8 := rfl
      rw [Nat.shiftLeft_eq, h23, Nat.mul_comm]
    rw [hsh]; exact ⟨objs[idx.toNat]'hi, _, ha, hQ⟩

/-- **Concrete `P2-1` Live-`LkExpr` Non-Vacuity & Fresh-Allocation Sanity Check
(`nonvacuity_liveExpr_tag_ctorGet`):**
Constructs a concrete 3-object live `LkExpr` heap `H0` (`p0 := .bvar 0`, `p1 := .bvar 1`,
`pApp := .app (.bvar 0) (.bvar 1)`) and concrete `Mem 64` `mObjs` (`lkHeapObjsMem H0`), positively
exercising BOTH `lkObjTagSpec` (`5#32`) AND `lkCtorGetSpec` (`0#32 ↦ p0`, `1#32 ↦ p1`) on `mObjs`
and via `framed_lkObjTagSpec_of_liveExpr` / `framed_lkCtorGetSpec_of_liveExpr` on any
`LkLiveHeapInvCoreFramed`, AND verifying fresh `rc = 1` allocation `H1 := H0.insert r oFresh`
(`LkHeapLe H0 H1`) + freeing `H2 := H1.erase r` (`LkHeapLeOn S H1 H2`) compose cleanly! -/
theorem nonvacuity_liveExpr_tag_ctorGet :
    let p0 : BitVec 64 := 0x2000#64
    let p1 : BitVec 64 := 0x2020#64
    let pApp : BitVec 64 := 0x2040#64
    let rFresh : BitVec 64 := 0x2080#64
    let o0 : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24,
        pay := .ctor [lkBox 0#64] (scalarToBytes i64 (LkExpr.bvar 0).data) }
    let o1 : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24,
        pay := .ctor [lkBox 1#64] (scalarToBytes i64 (LkExpr.bvar 1).data) }
    let oApp : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := 32,
        pay := .ctor [p0, p1] (scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data) }
    let oFresh : LkHeapObj :=
      { hdr := lkMkCtorHdr 0 1 8, cap := 24,
        pay := .ctor [lkBox 2#64] (scalarToBytes i64 (LkExpr.bvar 2).data) }
    let H0 : LkHeapMap := ((LkHeapMap.empty.insert p0 o0).insert p1 o1).insert pApp oApp
    let H1 : LkHeapMap := H0.insert rFresh oFresh
    let H2 : LkHeapMap := H1.erase rFresh
    let S : BitVec 64 → Prop := HeapReach H0 (fun p => p = pApp)
    LkHeapWf H0 ∧ LiveExprIn H0 p0 (.bvar 0) ∧ LiveExprIn H0 p1 (.bvar 1) ∧
    LiveExprIn H0 pApp (.app (.bvar 0) (.bvar 1)) ∧
    (∃ mObjs : Mem 64, lkHeapObjsMem H0 [p0, p1, pApp] mObjs ∧
      lkObjTagSpec (pApp, ()) mObjs (fun r _ => r = (5#32, ())) (fun _ _ _ _ => False) ∧
      lkCtorGetSpec (pApp, 0#32, ()) mObjs (fun r _ => r = (p0, ())) (fun _ _ _ _ => False) ∧
      lkCtorGetSpec (pApp, 1#32, ()) mObjs (fun r _ => r = (p1, ())) (fun _ _ _ _ => False)) ∧
    (∀ rt m, LkLiveHeapInvCoreFramed rt H0 AllocMap.empty m →
      lkObjTagSpec (pApp, ()) m (fun r _ => r = (5#32, ())) (fun _ _ _ _ => False) ∧
      lkCtorGetSpec (pApp, 0#32, ()) m (fun r _ => LiveExprIn H0 r.1 (.bvar 0))
        (fun _ _ _ _ => False) ∧
      lkCtorGetSpec (pApp, 1#32, ()) m (fun r _ => LiveExprIn H0 r.1 (.bvar 1))
        (fun _ _ _ _ => False)) ∧
    (H0 rFresh = none ∧ LkHeapWf H1 ∧ LkHeapLe H0 H1 ∧
      LiveExprIn H1 rFresh (.bvar 2) ∧ LiveExprIn H1 pApp (.app (.bvar 0) (.bvar 1))) ∧
    (LiveFootprintH H0 S ∧ ¬ S rFresh ∧ LkHeapWf H2 ∧ LkHeapLeOn S H1 H2 ∧
      LiveExprIn H2 pApp (.app (.bvar 0) (.bvar 1))) := by
  intro p0 p1 pApp rFresh o0 o1 oApp oFresh H0 H1 H2 S
  have hwf0 : LkHeapWf H0 := by
    intro p o hp
    dsimp only [H0, LkHeapMap.insert, LkHeapMap.empty] at hp
    split at hp
    · subst_vars; exact ⟨by decide, by decide⟩
    · split at hp
      · subst_vars; exact ⟨by decide, by decide⟩
      · split at hp
        · subst_vars; exact ⟨by decide, by decide⟩
        · cases hp
  have h0e : H0 p0 = some o0 := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have h1e : H0 p1 = some o1 := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have hAe : H0 pApp = some oApp := by simp [H0, LkHeapMap.insert, p0, p1, pApp]
  have hnone : H0 rFresh = none := by
    simp [H0, LkHeapMap.insert, LkHeapMap.empty, p0, p1, pApp, rFresh]
  have hp0 : LiveExprIn H0 p0 (.bvar 0) :=
    ⟨lkBox 0#64, ⟨by decide, by decide, Or.inl ⟨o0, h0e, by decide, by decide, rfl⟩⟩,
      Or.inl (Or.inl ⟨by decide, rfl⟩), by decide⟩
  have hp1 : LiveExprIn H0 p1 (.bvar 1) :=
    ⟨lkBox 1#64, ⟨by decide, by decide, Or.inl ⟨o1, h1e, by decide, by decide, rfl⟩⟩,
      Or.inl (Or.inl ⟨by decide, rfl⟩), by decide⟩
  have hpApp : LiveExprIn H0 pApp (.app (.bvar 0) (.bvar 1)) :=
    ⟨p0, p1, ⟨by decide, by decide, Or.inl ⟨oApp, hAe, by decide, by decide, rfl⟩⟩, hp0, hp1⟩
  have hle01 : LkHeapLe H0 H1 := lkHeapLe_of_alloc hnone
  have hwf1 : LkHeapWf H1 := by
    intro p o hp
    dsimp only [H1, LkHeapMap.insert] at hp
    split at hp
    · subst_vars; exact ⟨by decide, by decide⟩
    · exact hwf0 p o hp
  have hrLive : LiveExprIn H1 rFresh (.bvar 2) :=
    ⟨lkBox 2#64, ⟨by decide, by decide, Or.inl ⟨oFresh, by simp [H1, LkHeapMap.insert],
      by decide, by decide, rfl⟩⟩, Or.inl (Or.inl ⟨by decide, rfl⟩), by decide⟩
  have hSmem : ∀ q, S q → q = pApp ∨ q = p0 ∨ q = p1 ∨ q = lkBox 0#64 ∨ q = lkBox 1#64 := by
    intro q hq
    induction hq with
    | root hr => exact Or.inl hr
    | @step a b _ hedge ih =>
      rcases hedge with ⟨tag, objs, sc, ⟨_, hns, ⟨oa, ha, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨elems, ⟨_, hns, ⟨oa, _, ha, htag, _⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
      · rcases ih with rfl | rfl | rfl | rfl | rfl
        · rw [hAe] at ha; cases ha; cases hpay
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [h0e] at ha; cases ha; cases hpay
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [h1e] at ha; cases ha; cases hpay
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          subst hmem; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        · exact absurd hns (by decide)
        · exact absurd hns (by decide)
      · cases hp
      · rcases ih with rfl | rfl | rfl | rfl | rfl
        · rw [hAe] at ha; cases ha; exact absurd htag (by decide)
        · rw [h0e] at ha; cases ha; exact absurd htag (by decide)
        · rw [h1e] at ha; cases ha; exact absurd htag (by decide)
        · exact absurd hns (by decide)
        · exact absurd hns (by decide)
      · cases hp
  have hSfp : LiveFootprintH H0 S := by
    refine ⟨heapClosed_reach H0 _, fun q hq => ?_⟩
    rcases hSmem q hq with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨oApp, hAe⟩)
    · exact Or.inr (Or.inr ⟨o0, h0e⟩)
    · exact Or.inr (Or.inr ⟨o1, h1e⟩)
    · exact Or.inr (Or.inl (by decide))
    · exact Or.inr (Or.inl (by decide))
  have hnotS : ¬ S rFresh := fun h => by
    rcases hSmem rFresh h with h1 | h1 | h1 | h1 | h1 <;> exact absurd h1 (by decide)
  have hH2Eq : H2 = H0 := by
    funext q; dsimp only [H2, H1, LkHeapMap.erase, LkHeapMap.insert]
    by_cases hqr : q = rFresh
    · subst hqr; simp [hnone]
    · simp [hqr]
  have hle12 : LkHeapLeOn S H1 H2 := lkHeapLeOn_of_free hnotS
  let bs0 : List UInt8 :=
    LeanObjHdr.bytesRep.toBytes o0.hdr ++
      (bytes64 [lkBox 0#64] ++ scalarToBytes i64 (LkExpr.bvar 0).data)
  let bs1 : List UInt8 :=
    LeanObjHdr.bytesRep.toBytes o1.hdr ++
      (bytes64 [lkBox 1#64] ++ scalarToBytes i64 (LkExpr.bvar 1).data)
  let bsApp : List UInt8 :=
    LeanObjHdr.bytesRep.toBytes oApp.hdr ++
      (bytes64 [p0, p1] ++ scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data)
  let pad8 : List UInt8 := List.replicate 8 0
  let bsAll : List UInt8 := bs0 ++ (pad8 ++ (bs1 ++ (pad8 ++ bsApp)))
  have hmObjsEx : ∃ mObjs : Mem 64, lkHeapObjsMem H0 [p0, p1, pApp] mObjs := by
    have hstep : ∀ {p : BitVec 64} {a b : List UInt8} {P : Mem 64 → Prop} {m : Mem 64},
        a.length + b.length ≤ 2 ^ 64 → bytes p (a ++ b) m →
        (∀ m', bytes (p + BitVec.ofNat 64 a.length) b m' → P m') → (bytes p a ⋆ P) m :=
      fun hfit h1 h2 => sep_mono_r h2 ((bytes_split_append _ _ _ hfit _).mp h1)
    have ho0 : o0.atPtr p0 (bs0.At p0) := ctorObj_atPtr_of_bytes (by decide)
    have ho1 : o1.atPtr p1 (bs1.At p1) := ctorObj_atPtr_of_bytes (by decide)
    have hoA : oApp.atPtr pApp (bsApp.At pApp) := ctorObj_atPtr_of_bytes (by decide)
    have hb0 : bs0.length = 24 := by
      simp [bs0, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
        Int.toBytes_length]; rfl
    have hb1 : bs1.length = 24 := by
      simp [bs1, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
        Int.toBytes_length]; rfl
    have hbA : bsApp.length = 32 := by
      simp [bsApp, LeanObjHdr.bytesRep.toBytes_length, bytes64_length, scalarToBytes,
        Int.toBytes_length]; rfl
    have ha1 : p0 + BitVec.ofNat 64 bs0.length = p0 + 24#64 := by rw [hb0]
    have ha2 : p0 + 24#64 + BitVec.ofNat 64 pad8.length = p1 := by decide
    have ha3 : p1 + BitVec.ofNat 64 bs1.length = p1 + 24#64 := by rw [hb1]
    have ha4 : p1 + 24#64 + BitVec.ofNat 64 pad8.length = pApp := by decide
    have hsep : (o0.atPtr p0 ⋆ (bytes (p0 + 24#64) pad8 ⋆
        (o1.atPtr p1 ⋆ (bytes (p1 + 24#64) pad8 ⋆ oApp.atPtr pApp)))) (bsAll.At p0) := by
      refine sep_mono (fun _ h => by simpa [bytes] using h.symm ▸ ho0)
        (hstep (by simp [hb0, hb1, hbA, pad8]) rfl fun m1 hm1 => ?_)
      rw [ha1] at hm1
      refine hstep (by simp [hb1, hbA, pad8]) hm1 fun m2 hm2 => ?_
      rw [ha2] at hm2
      refine sep_mono (fun _ h => by simpa [bytes] using h.symm ▸ ho1)
        (hstep (by simp [hb1, hbA, pad8]) hm2 fun m3 hm3 => ?_)
      rw [ha3] at hm3
      refine hstep (by simp [hbA, pad8]) hm3 fun m4 hm4 => ?_
      rw [ha4] at hm4; simpa [bytes] using hm4.symm ▸ hoA
    obtain ⟨mA, _, _, _, hA, _⟩ := sep_iff.mp (show
      (lkHeapObjsMem H0 [p0, p1, pApp] ⋆ (bytes (p0 + 24#64) pad8 ⋆ bytes (p1 + 24#64) pad8))
        (bsAll.At p0) by
      dsimp only [lkHeapObjsMem]
      rw [h0e, h1e, hAe, sep_emp]; fperm hsep)
    exact ⟨mA, hA⟩
  obtain ⟨mObjs, hmObjs⟩ := hmObjsEx
  have htc := lkHeapObjsMem_tag_ctorGet (H := H0) (addrs := [p0, p1, pApp]) (p := pApp)
    (o := oApp) (objs := [p0, p1]) (sc := scalarToBytes i64 (LkExpr.app (.bvar 0) (.bvar 1)).data)
    (F := emp) (by simp) hAe (by decide) rfl (by simpa [sep_emp] using hmObjs)
  refine ⟨hwf0, hp0, hp1, hpApp, ?_, ?_, ⟨hnone, hwf1, hle01, hrLive, liveExprIn_mono hle01 hpApp⟩,
    ⟨hSfp, hnotS, hH2Eq ▸ hwf0, hle12, hH2Eq ▸ hpApp⟩⟩
  · exact ⟨mObjs, hmObjs, htc.1 rfl, htc.2 0#32 (by decide) rfl, htc.2 1#32 (by decide) rfl⟩
  · intro rt m hmF
    have hmSep : (LkLiveHeapInvCoreFramed rt H0 AllocMap.empty ⋆ emp) m := by
      simpa [sep_emp] using hmF
    refine ⟨framed_lkObjTagSpec_of_liveExpr hmSep hpApp rfl,
      framed_lkCtorGetSpec_of_liveExpr hmSep hpApp (Or.inl rfl)
        (fun v _ h0 _ _ _ _ _ _ _ _ _ => h0 rfl _ _ rfl),
      framed_lkCtorGetSpec_of_liveExpr hmSep hpApp (Or.inr rfl)
        (fun v _ _ h1 _ _ _ _ _ _ _ _ => h1 rfl _ _ rfl)⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkLiveObjAtH
#assert_std3 lkLiveObjAtH_one
#assert_std3 lkLiveObjAtH_of_expr
#assert_std3 lkLiveObjAtH_of_name
#assert_std3 lkLiveObjAtH_mono_on
#assert_std3 lkLiveObjAtH_mono
#assert_std3 LiveFootprintH
#assert_std3 liveFootprintH_empty
#assert_std3 liveFootprintH_mono_on
#assert_std3 LiveInductValIn
#assert_std3 LiveCtorValIn
#assert_std3 LiveRecValIn
#assert_std3 LiveLevelListIn
#assert_std3 denVOfLcH
#assert_std3 SameAppHeadH
#assert_std3 framed_lkObjTagSpec_of_liveExpr
#assert_std3 framed_lkCtorGetSpec_of_liveExpr
#assert_std3 framed_lkTcVecNextCapSpec
#assert_std3 framed_lkTcU64VecAllocSpec_fresh
#assert_std3 framed_lkTcU64VecFreeSpec
#assert_std3 lkLiveHeapInvCoreFramed_realloc_vec
#assert_std3 framed_lkTcU64VecAllocSpec_grow
#assert_std3 framed_lkTcU64VecFillFwdSpec
#assert_std3 framed_lkTcObjVecFreeSpec
#assert_std3 framed_lkTcMkAppSliceSpec
#assert_std3 framed_liveCInfo_tag_val
#assert_std3 obstruct_tryEtaStruct_non_pi_infer
#assert_std3 obstruct_isUnitLike_non_whnf_returns_true
#assert_std3 TcDefEqStructLowerH
#assert_std3 UnivHeapTcExtraExternsH
#assert_std3 mkTcDefEqStructLowerH_of_univHeap
#assert_std3 nonvacuity_tcDefEqStructLower
#assert_std3 nonvacuity_prod_counterexamples_blocked
#assert_std3 nonvacuity_liveExpr_tag_ctorGet

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpInst
